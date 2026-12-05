module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérémy Lavollée, Konrad Swanepoel, "A Tight
   Bound for the Number of Edges of Matchstick Graphs", arXiv:2209.09800,
   https://arxiv.org/abs/2209.09800, DOI: https://doi.org/10.1007/s00454-023-00530-z. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SmallUnitDistance.PlanarObstruction
public import PaperLib.Geometry.Polygon.OrientedArea
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic

/-!
# Matchstick Graphs, Penny Graphs, Planar Bridges, and Concave Edge Bounds

Foundational definitions, planar-drawing and unit-distance bridges, subgraph/isometry permanence,
concave edge-deficit helper $\phi(x) = \sqrt{12x - 3} - 3$, and small-$n$ base cases ($1 \le n \le
4$) for Jérémy Lavollée and Konrad Swanepoel, *A tight bound for the number of edges of matchstick
graphs* (`arXiv:2209.09800`, `main.tex`), proved under standard Lean
axioms.

## Main declarations

- **Affine structure of planar isometries**: `isometryLinearMap`, `isometryAffineMap`,
  `image_openSegment_of_isometry`.
- **Matchstick and penny drawings**: `IsMatchstickDrawing`, `IsMatchstickGraph`,
  `IsMatchstickDrawing.segment_inter_subset`, `IsMatchstickDrawing.segment_inter_eq`,
  `isMatchstickGraph_iff_exists_segment_inter`, `IsPennyDrawing`, `IsPennyGraph`,
  `isPennyDrawing_iff_disjoint_ball`, `IsPennyDrawing.of_dist_eq_one_of_pairwise_one_le_dist`.
- **Planar-drawing bridge, permanence, and $K_4$-freeness**: `straightLineArc`,
  `IsMatchstickDrawing.isPlanarDrawing`, `IsMatchstickDrawing.isTopologicallyPlanar`,
  `IsMatchstickDrawing.mono`, `IsMatchstickDrawing.comap_copy`, `IsMatchstickDrawing.induce`,
  `IsMatchstickDrawing.comp_isometry`, `IsMatchstickGraph.cliqueFree_four`.
- **Concave helper $\phi$ and base cases $1 \le n \le 4$**: `matchstickPhi`,
  `matchstickPhi_sq_div_six`, `matchstickPhi_add_lt`,
  `IsMatchstickGraph.natCard_edgeSet_le_of_card_le_four`,
  `IsMatchstickGraph.card_edgeFinset_le_of_card_le_four`.

## Source correspondence

Citing `main.tex` (`arXiv:2209.09800`):
- Abstract & Section 1 (`main.tex:41, 48, 54`): matchstick/penny drawings, segment-intersection
  equivalence, disjoint radius-`1/2` open-disk characterization, planar-drawing bridge.
- Section 1.2 (`main.tex:124`) & Lemma `\label{concave}` (`main.tex:127`): `matchstickPhi`,
  `matchstickPhi_sq_div_six`, `matchstickPhi_add_lt`.
- Section 2.1 (`main.tex:137`): $K_4$-freeness (`cliqueFree_four`) and $1 \le n \le 4$ bounds.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_09800

open Function Set SimpleGraph
open scoped RealInnerProductSpace

/-! ### 1. Affine structure of real inner-product metric isometries -/

/-- Linear part `u ↦ f u - f 0` extracted from a metric isometry `f` between real inner product
spaces. -/
noncomputable def isometryLinearMap {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : E → F} (hf : Isometry f) : E →ₗ[ℝ] F := by
  let g : E → F := fun u ↦ f u - f 0
  have hg_dist : ∀ u v : E, ‖g u - g v‖ = ‖u - v‖ := fun u v ↦ by
    dsimp [g]; rw [sub_sub_sub_cancel_right, ← dist_eq_norm, hf.dist_eq, dist_eq_norm]
  have hg_norm : ∀ u : E, ‖g u‖ = ‖u‖ := fun u ↦ by simpa [g] using hg_dist u 0
  have hg_inner : ∀ u v : E, ⟪g u, g v⟫ = ⟪u, v⟫ := fun u v ↦ by
    have h1 := norm_sub_sq_real (g u) (g v)
    have h2 := norm_sub_sq_real u v
    rw [hg_dist u v, hg_norm u, hg_norm v] at h1; linarith
  refine ⟨⟨g, fun u v ↦ ?_⟩, fun r u ↦ ?_⟩
  · apply sub_eq_zero.mp; rw [← norm_eq_zero]
    have hsq : ‖g (u + v) - (g u + g v)‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, norm_add_sq_real, inner_add_right, hg_norm (u + v), hg_norm u,
        hg_norm v, hg_inner (u + v) u, hg_inner (u + v) v, hg_inner u v, norm_add_sq_real,
        inner_add_left, inner_add_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        real_inner_comm v u]; ring
    nlinarith [norm_nonneg (g (u + v) - (g u + g v))]
  · dsimp; apply sub_eq_zero.mp; rw [← norm_eq_zero]
    have hsq : ‖g (r • u) - r • g u‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right,
        hg_norm (r • u), hg_norm u, hg_inner (r • u) u, norm_smul, Real.norm_eq_abs, mul_pow,
        sq_abs, inner_smul_left, real_inner_self_eq_norm_sq, RCLike.conj_to_real]; ring
    nlinarith [norm_nonneg (g (r • u) - r • g u)]

/-- Evaluation of `isometryLinearMap` on a vector `u`. -/
@[simp, grind =]
theorem isometryLinearMap_apply {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : E → F} (hf : Isometry f) (u : E) : isometryLinearMap hf u = f u - f 0 := by rfl

/-- `isometryLinearMap hf` preserves Euclidean norms. -/
theorem norm_isometryLinearMap {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : E → F} (hf : Isometry f) (u : E) : ‖isometryLinearMap hf u‖ = ‖u‖ := by
  rw [isometryLinearMap_apply, ← dist_eq_norm, hf.dist_eq, dist_zero_right]

/-- `isometryLinearMap hf` preserves real inner products. -/
theorem inner_isometryLinearMap {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : E → F} (hf : Isometry f) (u v : E) :
    ⟪isometryLinearMap hf u, isometryLinearMap hf v⟫ = ⟪u, v⟫ := by
  have h1 := norm_sub_sq_real (isometryLinearMap hf u) (isometryLinearMap hf v)
  have h2 := norm_sub_sq_real u v
  rw [← map_sub, norm_isometryLinearMap hf (u - v), norm_isometryLinearMap hf u,
    norm_isometryLinearMap hf v] at h1
  linarith

/-- Affine map upgrading a metric isometry `f` between real inner product spaces. -/
noncomputable def isometryAffineMap {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : E → F} (hf : Isometry f) : E →ᵃ[ℝ] F where
  toFun := f
  linear := isometryLinearMap hf
  map_vadd' p v := by
    have hv := map_add (isometryLinearMap hf) v p
    simp only [isometryLinearMap_apply] at hv
    change f (v + p) = isometryLinearMap hf v + f p
    rw [isometryLinearMap_apply]
    have hsub := congrArg (· + f 0) hv
    abel_nf at hsub ⊢; exact hsub

/-- Evaluation of `isometryAffineMap` at `x`. -/
@[simp, grind =]
theorem isometryAffineMap_apply {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : E → F} (hf : Isometry f) (x : E) : isometryAffineMap hf x = f x := by rfl

/-- Any metric isometry between real inner product spaces maps open segments to open segments. -/
theorem image_openSegment_of_isometry {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : E → F} (hf : Isometry f) (x y : E) :
    f '' openSegment ℝ x y = openSegment ℝ (f x) (f y) :=
  image_openSegment ℝ (isometryAffineMap hf) x y

/-! ### 2. Matchstick and penny graph drawings -/

section MatchstickAndPenny

variable {V : Type*}

/-- A **matchstick drawing** of a simple graph `G` in `EuclideanSpace ℝ (Fin 2)` is an injective
vertex placement `p` such that every edge has Euclidean length `1`, no placed vertex lies on the
open segment of any edge, and distinct unoriented edges have disjoint open segments. -/
structure IsMatchstickDrawing (G : SimpleGraph V)
    (p : V → EuclideanSpace ℝ (Fin 2)) : Prop where
  /-- Distinct vertices map to distinct points in the plane. -/
  injective : Function.Injective p
  /-- Adjacent vertices lie at Euclidean distance `1`. -/
  dist_eq_one : ∀ ⦃u v : V⦄, G.Adj u v → Dist.dist (p u) (p v) = 1
  /-- No placed vertex lies in the open interior of any edge segment. -/
  vertex_notMem_openSegment : ∀ ⦃u v : V⦄, G.Adj u v → ∀ w : V,
    p w ∉ openSegment ℝ (p u) (p v)
  /-- Distinct unoriented edges have disjoint open interiors. -/
  disjoint_openSegment : ∀ ⦃u v u' v' : V⦄, G.Adj u v → G.Adj u' v' →
    s(u, v) ≠ s(u', v') → Disjoint (openSegment ℝ (p u) (p v)) (openSegment ℝ (p u') (p v'))

/-- Explicit unfolding of `IsMatchstickDrawing`. -/
theorem isMatchstickDrawing_def (G : SimpleGraph V) (p : V → EuclideanSpace ℝ (Fin 2)) :
    IsMatchstickDrawing G p ↔
      Function.Injective p ∧
        (∀ ⦃u v : V⦄, G.Adj u v → Dist.dist (p u) (p v) = 1) ∧
        (∀ ⦃u v : V⦄, G.Adj u v → ∀ w : V, p w ∉ openSegment ℝ (p u) (p v)) ∧
        ∀ ⦃u v u' v' : V⦄, G.Adj u v → G.Adj u' v' → s(u, v) ≠ s(u', v') →
          Disjoint (openSegment ℝ (p u) (p v)) (openSegment ℝ (p u') (p v')) :=
  ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Characterization of `IsMatchstickDrawing` by its four defining conditions. -/
@[simp, grind =]
theorem isMatchstickDrawing_iff {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin 2)} :
    IsMatchstickDrawing G p ↔
      Function.Injective p ∧
        (∀ ⦃u v : V⦄, G.Adj u v → Dist.dist (p u) (p v) = 1) ∧
        (∀ ⦃u v : V⦄, G.Adj u v → ∀ w : V, p w ∉ openSegment ℝ (p u) (p v)) ∧
        ∀ ⦃u v u' v' : V⦄, G.Adj u v → G.Adj u' v' → s(u, v) ≠ s(u', v') →
          Disjoint (openSegment ℝ (p u) (p v)) (openSegment ℝ (p u') (p v')) :=
  isMatchstickDrawing_def G p

/-- A simple graph `G` is a **matchstick graph** if it admits a matchstick drawing in the Euclidean
plane `EuclideanSpace ℝ (Fin 2)`. -/
def IsMatchstickGraph (G : SimpleGraph V) : Prop :=
  ∃ p : V → EuclideanSpace ℝ (Fin 2), IsMatchstickDrawing G p

/-- Explicit unfolding of `IsMatchstickGraph`. -/
theorem isMatchstickGraph_def (G : SimpleGraph V) :
    IsMatchstickGraph G ↔ ∃ p : V → EuclideanSpace ℝ (Fin 2), IsMatchstickDrawing G p := Iff.rfl

/-- Existential characterization of `IsMatchstickGraph`. -/
@[simp, grind =]
theorem isMatchstickGraph_iff {G : SimpleGraph V} :
    IsMatchstickGraph G ↔ ∃ p : V → EuclideanSpace ℝ (Fin 2), IsMatchstickDrawing G p := Iff.rfl

/-- Every matchstick drawing witnesses `IsMatchstickGraph`. -/
theorem IsMatchstickDrawing.isMatchstickGraph {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin 2)} (h : IsMatchstickDrawing G p) : IsMatchstickGraph G :=
  ⟨p, h⟩

/-- In any matchstick drawing, the closed segments of two distinct edges intersect only in the
image of their shared endpoint set. -/
theorem IsMatchstickDrawing.segment_inter_subset {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin 2)} (h : IsMatchstickDrawing G p)
    {u v u' v' : V} (hadj : G.Adj u v) (hadj' : G.Adj u' v') (hne : s(u, v) ≠ s(u', v')) :
    segment ℝ (p u) (p v) ∩ segment ℝ (p u') (p v') ⊆ p '' (({u, v} : Set V) ∩ {u', v'}) := by
  rintro z ⟨hz, hz'⟩
  rw [← insert_endpoints_openSegment, mem_insert_iff, mem_insert_iff] at hz hz'
  rcases hz with rfl | rfl | hopen
  · rcases hz' with heq | heq | hopen'
    · exact ⟨u, ⟨Or.inl rfl, Or.inl (h.injective heq)⟩, rfl⟩
    · exact ⟨u, ⟨Or.inl rfl, Or.inr (mem_singleton_iff.mpr (h.injective heq))⟩, rfl⟩
    · exact (h.vertex_notMem_openSegment hadj' u hopen').elim
  · rcases hz' with heq | heq | hopen'
    · exact ⟨v, ⟨Or.inr (mem_singleton_iff.mpr rfl), Or.inl (h.injective heq)⟩, rfl⟩
    · exact ⟨v, ⟨Or.inr (mem_singleton_iff.mpr rfl),
        Or.inr (mem_singleton_iff.mpr (h.injective heq))⟩, rfl⟩
    · exact (h.vertex_notMem_openSegment hadj' v hopen').elim
  · rcases hz' with rfl | rfl | hopen'
    · exact (h.vertex_notMem_openSegment hadj u' hopen).elim
    · exact (h.vertex_notMem_openSegment hadj v' hopen).elim
    · exact (Set.disjoint_left.mp (h.disjoint_openSegment hadj hadj' hne) hopen hopen').elim

/-- Exact closed-segment intersection formula for distinct edges in a matchstick drawing. -/
theorem IsMatchstickDrawing.segment_inter_eq {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin 2)} (h : IsMatchstickDrawing G p)
    {u v u' v' : V} (hadj : G.Adj u v) (hadj' : G.Adj u' v') (hne : s(u, v) ≠ s(u', v')) :
    segment ℝ (p u) (p v) ∩ segment ℝ (p u') (p v') = p '' (({u, v} : Set V) ∩ {u', v'}) := by
  refine Subset.antisymm (h.segment_inter_subset hadj hadj' hne) ?_
  rintro _ ⟨w, ⟨rfl | rfl, rfl | rfl⟩, rfl⟩
  · exact ⟨left_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩
  · exact ⟨left_mem_segment ℝ _ _, right_mem_segment ℝ _ _⟩
  · exact ⟨right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩
  · exact ⟨right_mem_segment ℝ _ _, right_mem_segment ℝ _ _⟩

private lemma ne_endpoints_of_mem_openSegment {x y z : EuclideanSpace ℝ (Fin 2)}
    (hxy : x ≠ y) (hz : z ∈ openSegment ℝ x y) : z ≠ x ∧ z ≠ y := by
  rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
  refine ⟨fun hzx ↦ hxy ?_, fun hzy ↦ hxy ?_⟩
  · have hsub : b • (y - x) = 0 := by
      have h1 : a • x + b • y - (a + b) • x = 0 := by rw [hzx, hab, one_smul, sub_self]
      rw [add_smul] at h1; rw [smul_sub]; abel_nf at h1 ⊢; exact h1
    exact (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left hb.ne')).symm
  · have hsub : a • (x - y) = 0 := by
      have h1 : a • x + b • y - (a + b) • y = 0 := by rw [hzy, hab, one_smul, sub_self]
      rw [add_smul] at h1; rw [smul_sub]; abel_nf at h1 ⊢; exact h1
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left ha.ne')

/-- Equivalence between `IsMatchstickGraph` on a finite vertex type and the literal introduction
definition (`main.tex:48`) requiring unit-length edges whose closed segments meet solely at common
endpoints. -/
theorem isMatchstickGraph_iff_exists_segment_inter [Finite V] {G : SimpleGraph V} :
    IsMatchstickGraph G ↔
      ∃ p : V → EuclideanSpace ℝ (Fin 2),
        (∀ ⦃u v : V⦄, G.Adj u v → Dist.dist (p u) (p v) = 1) ∧
        ∀ ⦃u v u' v' : V⦄, G.Adj u v → G.Adj u' v' → s(u, v) ≠ s(u', v') →
          segment ℝ (p u) (p v) ∩ segment ℝ (p u') (p v') ⊆
            p '' (({u, v} : Set V) ∩ {u', v'}) := by
  refine ⟨fun ⟨p, hp⟩ ↦ ⟨p, hp.dist_eq_one, fun _ _ _ _ h1 h2 hne ↦
    hp.segment_inter_subset h1 h2 hne⟩, ?_⟩
  rintro ⟨p, hdist, hinter⟩
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let M : ℝ := 1 + ∑ v : V, ‖p v‖
  have hM_gt : ∀ v : V, ‖p v‖ < M := fun v ↦ by
    have hle : ‖p v‖ ≤ ∑ x : V, ‖p x‖ :=
      Finset.single_le_sum (fun x _ ↦ norm_nonneg (p x)) (Finset.mem_univ v)
    dsimp [M]; linarith
  have hseg_lt : ∀ {u v : V} {z : EuclideanSpace ℝ (Fin 2)},
      z ∈ segment ℝ (p u) (p v) → ‖z‖ < M := fun {u v z} hz ↦ by
    rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
    calc ‖a • p u + b • p v‖
        ≤ ‖a • p u‖ + ‖b • p v‖ := norm_add_le _ _
      _ = a * ‖p u‖ + b * ‖p v‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ < a * M + b * M := by
          have h1 := hM_gt u; have h2 := hM_gt v
          rcases ha.eq_or_lt with rfl | ha_pos
          · simp only [zero_add] at hab; subst hab; simp [h2]
          · nlinarith
      _ = M := by rw [← add_mul, hab, one_mul]
  let act : V → Prop := fun v ↦ ∃ w : V, G.Adj v w
  let q : V → EuclideanSpace ℝ (Fin 2) := fun v ↦
    if act v then p v else !₂[M + ((e v : ℕ) : ℝ), 0]
  have hq_act : ∀ {v : V}, act v → q v = p v := fun hv ↦ by simp [q, hv]
  have hq_iso : ∀ {v : V}, ¬ act v → q v = !₂[M + ((e v : ℕ) : ℝ), 0] := fun hv ↦ by simp [q, hv]
  have hq_iso_norm : ∀ {v : V}, ¬ act v → M ≤ ‖q v‖ := fun {v} hv ↦ by
    rw [hq_iso hv]
    have hsum_nonneg : 0 ≤ ∑ x : V, ‖p x‖ := Finset.sum_nonneg fun x _ ↦ norm_nonneg _
    have hcoord : 0 ≤ M + ((e v : ℕ) : ℝ) := by dsimp [M]; positivity
    have hsq : ‖(!₂[M + ((e v : ℕ) : ℝ), (0 : ℝ)] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
        (M + ((e v : ℕ) : ℝ)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    have hn : ‖(!₂[M + ((e v : ℕ) : ℝ), (0 : ℝ)] : EuclideanSpace ℝ (Fin 2))‖ =
        M + ((e v : ℕ) : ℝ) := by
      nlinarith [norm_nonneg (!₂[M + ((e v : ℕ) : ℝ), (0 : ℝ)] : EuclideanSpace ℝ (Fin 2))]
    rw [hn]; linarith [Nat.cast_nonneg (α := ℝ) (e v : ℕ)]
  have hp_ne_of_adj : ∀ {u v : V}, G.Adj u v → p u ≠ p v := fun hadj heq ↦ by
    have hd := hdist hadj; rw [heq, _root_.dist_self] at hd; norm_num at hd
  have hact_inj : ∀ {v₁ v₂ : V}, act v₁ → act v₂ → p v₁ = p v₂ → v₁ = v₂ := by
    rintro v₁ v₂ ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ hp_eq
    by_contra hne
    by_cases hedge : s(v₁, w₁) = s(v₂, w₂)
    · rcases Sym2.eq_iff.mp hedge with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
      · exact hne rfl
      · exact hp_ne_of_adj hw₁ hp_eq
    · rcases hinter hw₁ hw₂ hedge ⟨left_mem_segment ℝ _ _, hp_eq.symm ▸ left_mem_segment ℝ _ _⟩
        with ⟨x, ⟨rfl | rfl, hx2⟩, hpx⟩
      · rcases hx2 with rfl | rfl
        · exact hne rfl
        · exact hp_ne_of_adj hw₂.symm hp_eq
      · exact hp_ne_of_adj hw₁ hpx.symm
  refine ⟨q, ?_, ?_, ?_, ?_⟩
  · intro v₁ v₂ hq_eq
    by_cases hv₁ : act v₁ <;> by_cases hv₂ : act v₂
    · rw [hq_act hv₁, hq_act hv₂] at hq_eq; exact hact_inj hv₁ hv₂ hq_eq
    · exfalso; have h1 : ‖q v₁‖ < M := by rw [hq_act hv₁]; exact hM_gt v₁
      rw [hq_eq] at h1; linarith [hq_iso_norm hv₂]
    · exfalso; have h2 : ‖q v₂‖ < M := by rw [hq_act hv₂]; exact hM_gt v₂
      rw [← hq_eq] at h2; linarith [hq_iso_norm hv₁]
    · rw [hq_iso hv₁, hq_iso hv₂] at hq_eq
      have hc0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hq_eq
      simp only [Matrix.cons_val_zero] at hc0
      have hev : (e v₁ : ℕ) = (e v₂ : ℕ) := by exact_mod_cast (by linarith :
        ((e v₁ : ℕ) : ℝ) = ((e v₂ : ℕ) : ℝ))
      exact e.injective (Fin.ext hev)
  · intro u v hadj; rw [hq_act ⟨v, hadj⟩, hq_act ⟨u, hadj.symm⟩]; exact hdist hadj
  · intro u v hadj w hmem
    rw [hq_act ⟨v, hadj⟩, hq_act ⟨u, hadj.symm⟩] at hmem
    by_cases hw : act w
    · rw [hq_act hw] at hmem; obtain ⟨z, hwz⟩ := hw
      obtain ⟨hne_u, hne_v⟩ := ne_endpoints_of_mem_openSegment (hp_ne_of_adj hadj) hmem
      have hedge : s(u, v) ≠ s(w, z) := fun heq ↦ by
        rcases Sym2.mem_iff.mp (heq ▸ Sym2.mem_mk_left w z) with rfl | rfl
        · exact hne_u rfl
        · exact hne_v rfl
      rcases hinter hadj hwz hedge
        ⟨openSegment_subset_segment ℝ _ _ hmem, left_mem_segment ℝ _ _⟩ with
        ⟨x, ⟨rfl | rfl, _⟩, hpx⟩
      · exact hne_u hpx.symm
      · exact hne_v hpx.symm
    · linarith [hseg_lt (openSegment_subset_segment ℝ _ _ hmem), hq_iso_norm hw]
  · intro u v u' v' hadj hadj' hne
    rw [hq_act ⟨v, hadj⟩, hq_act ⟨u, hadj.symm⟩, hq_act ⟨v', hadj'⟩, hq_act ⟨u', hadj'.symm⟩]
    refine Set.disjoint_left.mpr fun z hz hz' ↦ ?_
    obtain ⟨hne_u, hne_v⟩ := ne_endpoints_of_mem_openSegment (hp_ne_of_adj hadj) hz
    rcases hinter hadj hadj' hne
      ⟨openSegment_subset_segment ℝ _ _ hz, openSegment_subset_segment ℝ _ _ hz'⟩ with
      ⟨x, ⟨rfl | rfl, _⟩, hpx⟩
    · exact hne_u hpx.symm
    · exact hne_v hpx.symm

/-- A **penny drawing** of a simple graph `G` in `EuclideanSpace ℝ (Fin 2)` is a matchstick drawing
in which distinct vertices have pairwise Euclidean distance at least `1` (equivalently, open disks
of radius `1 / 2` centered at the vertices are pairwise disjoint). -/
def IsPennyDrawing (G : SimpleGraph V) (p : V → EuclideanSpace ℝ (Fin 2)) : Prop :=
  IsMatchstickDrawing G p ∧ Pairwise fun u v ↦ 1 ≤ Dist.dist (p u) (p v)

/-- Explicit unfolding of `IsPennyDrawing`. -/
theorem isPennyDrawing_def (G : SimpleGraph V) (p : V → EuclideanSpace ℝ (Fin 2)) :
    IsPennyDrawing G p ↔
      IsMatchstickDrawing G p ∧ Pairwise fun u v ↦ 1 ≤ Dist.dist (p u) (p v) := Iff.rfl

/-- Characterization of `IsPennyDrawing`. -/
@[simp, grind =]
theorem isPennyDrawing_iff {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin 2)} :
    IsPennyDrawing G p ↔
      IsMatchstickDrawing G p ∧ Pairwise fun u v ↦ 1 ≤ Dist.dist (p u) (p v) := Iff.rfl

/-- Every penny drawing is a matchstick drawing. -/
theorem IsPennyDrawing.isMatchstickDrawing {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin 2)} (h : IsPennyDrawing G p) : IsMatchstickDrawing G p := h.1

/-- Distinct vertices in a penny drawing lie at distance at least `1`. -/
theorem IsPennyDrawing.one_le_dist {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin 2)} (h : IsPennyDrawing G p) {u v : V} (huv : u ≠ v) :
    1 ≤ Dist.dist (p u) (p v) := h.2 huv

/-- A simple graph `G` is a **penny graph** if it admits a penny drawing in the Euclidean plane. -/
def IsPennyGraph (G : SimpleGraph V) : Prop :=
  ∃ p : V → EuclideanSpace ℝ (Fin 2), IsPennyDrawing G p

/-- Explicit unfolding of `IsPennyGraph`. -/
theorem isPennyGraph_def (G : SimpleGraph V) :
    IsPennyGraph G ↔ ∃ p : V → EuclideanSpace ℝ (Fin 2), IsPennyDrawing G p := Iff.rfl

/-- Existential characterization of `IsPennyGraph`. -/
@[simp, grind =]
theorem isPennyGraph_iff {G : SimpleGraph V} :
    IsPennyGraph G ↔ ∃ p : V → EuclideanSpace ℝ (Fin 2), IsPennyDrawing G p := Iff.rfl

/-- Every penny drawing witnesses `IsPennyGraph`. -/
theorem IsPennyDrawing.isPennyGraph {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin 2)} (h : IsPennyDrawing G p) : IsPennyGraph G := ⟨p, h⟩

/-- Every penny graph is a matchstick graph. -/
theorem IsPennyGraph.isMatchstickGraph {G : SimpleGraph V} (h : IsPennyGraph G) :
    IsMatchstickGraph G := let ⟨p, hp⟩ := h; ⟨p, hp.isMatchstickDrawing⟩

/-- Equivalence between `IsPennyDrawing` and pairwise disjointness of open disks of radius `1 / 2`
around the placed vertices (`main.tex:54` vs `main.tex:57`). -/
theorem isPennyDrawing_iff_disjoint_ball {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin 2)} :
    IsPennyDrawing G p ↔
      IsMatchstickDrawing G p ∧
        Pairwise fun u v ↦ Disjoint (Metric.ball (p u) (1 / 2)) (Metric.ball (p v) (1 / 2)) := by
  rw [isPennyDrawing_iff]
  refine and_congr_right' (forall_congr' fun u ↦ forall_congr' fun v ↦ imp_congr_right fun _ ↦ ?_)
  constructor
  · intro h1
    refine Set.disjoint_left.mpr fun z hzu hzv ↦ ?_
    rw [Metric.mem_ball] at hzu hzv
    linarith [dist_triangle_left (p u) (p v) z]
  · intro hdisj
    by_contra hlt; push Not at hlt
    let m : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • (p u + p v)
    have hmu : Dist.dist m (p u) < 1 / 2 := by
      have hm_eq : m - p u = (1 / 2 : ℝ) • (p v - p u) := by dsimp [m]; ext i; simp; ring
      rw [dist_eq_norm, hm_eq, norm_smul, Real.norm_of_nonneg (by norm_num), ← dist_eq_norm,
        _root_.dist_comm]; linarith
    have hmv : Dist.dist m (p v) < 1 / 2 := by
      have hm_eq : m - p v = (1 / 2 : ℝ) • (p u - p v) := by dsimp [m]; ext i; simp; ring
      rw [dist_eq_norm, hm_eq, norm_smul, Real.norm_of_nonneg (by norm_num), ← dist_eq_norm]
      linarith
    exact Set.disjoint_left.mp hdisj hmu hmv

private lemma norm_sub_eq_of_convexComb {x y z : EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (hb : 0 ≤ b) (hab : a + b = 1) (hd : Dist.dist x y = 1) (hz : a • x + b • y = z) :
    ‖x - z‖ = b := by
  have heq : x - z = b • (x - y) := by
    have hx : x = a • x + b • x := by rw [← add_smul, hab, one_smul]
    rw [← hz, smul_sub]; nth_rw 1 [hx]; abel
  rw [heq, norm_smul, Real.norm_of_nonneg hb, ← dist_eq_norm, hd, mul_one]

private lemma eq_of_convexComb_shared_endpoint {x y y' z : EuclideanSpace ℝ (Fin 2)}
    {a b c d : ℝ} (hb : 0 < b) (hd : 0 < d) (hab : a + b = 1)
    (hcd : c + d = 1) (h1 : Dist.dist x y = 1) (h2 : Dist.dist x y' = 1)
    (hz1 : a • x + b • y = z) (hz2 : c • x + d • y' = z) : y = y' := by
  have hbd : b = d :=
    (norm_sub_eq_of_convexComb hb.le hab h1 hz1).symm.trans
      (norm_sub_eq_of_convexComb hd.le hcd h2 hz2)
  have hac : a = c := by linarith
  have hdiff : b • (y - y') = 0 := by
    have h := hz1.trans hz2.symm; rw [hac, hbd] at h; rw [smul_sub]
    have h' : (c • x + d • y) - (c • x + d • y') = 0 := sub_eq_zero.mpr h
    rw [← hbd] at h'; abel_nf at h' ⊢; exact h'
  exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_left hb.ne')

/-- Any planar vertex placement in which adjacent vertices have distance `1` and all distinct
vertices have pairwise distance at least `1` automatically satisfies the vertex-avoidance and
non-crossing conditions of `IsMatchstickDrawing`, hence forms a penny drawing. -/
theorem IsPennyDrawing.of_dist_eq_one_of_pairwise_one_le_dist {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin 2)}
    (hdist : ∀ ⦃u v : V⦄, G.Adj u v → Dist.dist (p u) (p v) = 1)
    (hpair : Pairwise fun u v ↦ 1 ≤ Dist.dist (p u) (p v)) :
    IsPennyDrawing G p := by
  have hinj : Function.Injective p := fun u v hp ↦ by
    by_contra huv
    have h1 : 1 ≤ Dist.dist (p u) (p v) := hpair huv
    rw [hp, _root_.dist_self] at h1; norm_num at h1
  refine ⟨⟨hinj, hdist, ?_, ?_⟩, hpair⟩
  · intro u v hadj w ⟨a, b, ha, hb, hab, hw⟩
    have hwu : Dist.dist (p u) (p w) = b := by
      rw [dist_eq_norm]; exact norm_sub_eq_of_convexComb hb.le hab (hdist hadj) hw
    by_cases hwu_eq : u = w
    · subst hwu_eq; rw [_root_.dist_self] at hwu; linarith
    · linarith [hpair hwu_eq]
  · intro u v u' v' hadj hadj' hne
    refine Set.disjoint_left.mpr fun z ⟨a, b, ha, hb, hab, hz1⟩ ⟨c, d, hc, hd, hcd, hz2⟩ ↦ ?_
    have hz1_rev : b • p v + a • p u = z := by rw [add_comm]; exact hz1
    have hz2_rev : d • p v' + c • p u' = z := by rw [add_comm]; exact hz2
    by_cases hshare : u = u' ∨ u = v' ∨ v = u' ∨ v = v'
    · rcases hshare with rfl | rfl | rfl | rfl
      · exact hne (by rw [hinj (eq_of_convexComb_shared_endpoint hb hd hab hcd
          (hdist hadj) (hdist hadj') hz1 hz2)])
      · exact hne (by rw [hinj (eq_of_convexComb_shared_endpoint hb hc hab
          (by linarith) (hdist hadj) (hdist hadj'.symm) hz1 hz2_rev), Sym2.eq_swap])
      · exact hne (by rw [hinj (eq_of_convexComb_shared_endpoint ha hd (by linarith) hcd
          (hdist hadj.symm) (hdist hadj') hz1_rev hz2), Sym2.eq_swap])
      · exact hne (by rw [hinj (eq_of_convexComb_shared_endpoint ha hc (by linarith)
          (by linarith) (hdist hadj.symm) (hdist hadj'.symm) hz1_rev hz2_rev)])
    · push Not at hshare; obtain ⟨huu', huv', hvu', hvv'⟩ := hshare
      have hsq_ge : ∀ {x y : V}, x ≠ y → 1 ≤ ‖p x - p y‖ ^ 2 := fun hxy ↦ by
        rw [← dist_eq_norm]; nlinarith [hpair hxy]
      have hdu := norm_sub_eq_of_convexComb hb.le hab (hdist hadj) hz1
      have hdv := norm_sub_eq_of_convexComb ha.le (by linarith) (hdist hadj.symm) hz1_rev
      have hdu' := norm_sub_eq_of_convexComb hd.le hcd (hdist hadj') hz2
      have hdv' := norm_sub_eq_of_convexComb hc.le (by linarith) (hdist hadj'.symm) hz2_rev
      have hz1' : a • (p u - z) + b • (p v - z) = 0 := by
        rw [smul_sub, smul_sub, sub_add_sub_comm, hz1, ← add_smul, hab, one_smul, sub_self]
      have hz2' : c • (p u' - z) + d • (p v' - z) = 0 := by
        rw [smul_sub, smul_sub, sub_add_sub_comm, hz2, ← add_smul, hcd, one_smul, sub_self]
      have hinner_zero :
          ⟪a • (p u - z) + b • (p v - z), c • (p u' - z) + d • (p v' - z)⟫ = 0 := by
        rw [hz1', inner_zero_left]
      have hcross : a * c * ⟪p u - z, p u' - z⟫ + a * d * ⟪p u - z, p v' - z⟫ +
          b * c * ⟪p v - z, p u' - z⟫ + b * d * ⟪p v - z, p v' - z⟫ = 0 := by
        simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real] at hinner_zero
        linarith
      have hsub_sq : ∀ x y : EuclideanSpace ℝ (Fin 2),
          ‖x - y‖ ^ 2 = ‖x - z‖ ^ 2 - 2 * ⟪x - z, y - z⟫ + ‖y - z‖ ^ 2 := fun x y ↦ by
        have h := norm_sub_sq_real (x - z) (y - z)
        rwa [sub_sub_sub_cancel_right] at h
      have hid : a * c * ‖p u - p u'‖ ^ 2 + a * d * ‖p u - p v'‖ ^ 2 +
          b * c * ‖p v - p u'‖ ^ 2 + b * d * ‖p v - p v'‖ ^ 2 = a * b + c * d := by
        rw [hsub_sq (p u) (p u'), hsub_sq (p u) (p v'), hsub_sq (p v) (p u'),
          hsub_sq (p v) (p v'), hdu, hdv, hdu', hdv']
        linear_combination (a * b ^ 2 + b * a ^ 2) * hcd + (c * d ^ 2 + d * c ^ 2) * hab -
          2 * hcross + a * b * hab + c * d * hcd
      have hlow : 1 ≤ a * c * ‖p u - p u'‖ ^ 2 + a * d * ‖p u - p v'‖ ^ 2 +
          b * c * ‖p v - p u'‖ ^ 2 + b * d * ‖p v - p v'‖ ^ 2 := by
        have h1 := le_mul_of_one_le_right (mul_nonneg ha.le hc.le) (hsq_ge huu')
        have h2 := le_mul_of_one_le_right (mul_nonneg ha.le hd.le) (hsq_ge huv')
        have h3 := le_mul_of_one_le_right (mul_nonneg hb.le hc.le) (hsq_ge hvu')
        have h4 := le_mul_of_one_le_right (mul_nonneg hb.le hd.le) (hsq_ge hvv')
        have hsum : a * c + a * d + b * c + b * d = 1 := by
          calc a * c + a * d + b * c + b * d = (a + b) * (c + d) := by ring
            _ = 1 := by rw [hab, hcd, mul_one]
        linarith
      nlinarith [sq_nonneg (a - b), sq_nonneg (c - d), hab, hcd]

end MatchstickAndPenny

/-! ### 3. Straight-line planar arcs, `IsPlanarDrawing` bridge, and permanence -/

section PlanarBridgeAndPermanence

variable {V W : Type*}

/-- Canonical straight-line path in `ℂ` from `planeToComplexL2 (p u)` to `planeToComplexL2 (p v)`
obtained by pushing `AffineMap.lineMap (p u) (p v)` along `EuclideanGeometry.planeToComplexL2`. -/
noncomputable def straightLineArc (p : V → EuclideanSpace ℝ (Fin 2)) (u v : V) :
    _root_.Path (EuclideanGeometry.planeToComplexL2 (p u))
      (EuclideanGeometry.planeToComplexL2 (p v)) where
  toFun t := EuclideanGeometry.planeToComplexL2 (AffineMap.lineMap (p u) (p v) (t : ℝ))
  continuous_toFun := by
    have hlin : (fun t : unitInterval ↦ AffineMap.lineMap (p u) (p v) (t : ℝ)) =
        fun t : unitInterval ↦ (1 - (t : ℝ)) • p u + (t : ℝ) • p v :=
      funext fun t ↦ AffineMap.lineMap_apply_module (p u) (p v) (t : ℝ)
    exact EuclideanGeometry.planeToComplexL2.continuous.comp (by rw [hlin]; fun_prop)
  source' := by simp
  target' := by simp

/-- Explicit unfolding of `straightLineArc`. -/
theorem straightLineArc_def (p : V → EuclideanSpace ℝ (Fin 2)) (u v : V) :
    (straightLineArc p u v : unitInterval → ℂ) =
      fun t : unitInterval ↦
        EuclideanGeometry.planeToComplexL2 (AffineMap.lineMap (p u) (p v) (t : ℝ)) := by rfl

/-- Evaluation of `straightLineArc` at `t : unitInterval`. -/
@[simp, grind =]
theorem straightLineArc_apply (p : V → EuclideanSpace ℝ (Fin 2)) (u v : V) (t : unitInterval) :
    straightLineArc p u v t =
      EuclideanGeometry.planeToComplexL2 (AffineMap.lineMap (p u) (p v) (t : ℝ)) := by rfl

/-- `straightLineArc p u v` agrees with `Path.segment` in `ℂ`. -/
theorem straightLineArc_eq_pathSegment (p : V → EuclideanSpace ℝ (Fin 2)) (u v : V) :
    straightLineArc p u v =
      _root_.Path.segment (EuclideanGeometry.planeToComplexL2 (p u))
        (EuclideanGeometry.planeToComplexL2 (p v)) := by
  ext t
  simp [straightLineArc_apply, _root_.Path.segment_apply, AffineMap.lineMap_apply_module]

/-- `straightLineArc p u v` is injective on `unitInterval` whenever `p u ≠ p v`. -/
theorem injective_straightLineArc {p : V → EuclideanSpace ℝ (Fin 2)} {u v : V}
    (huv : p u ≠ p v) : Function.Injective (straightLineArc p u v) := by
  intro s t hst
  have hlin := EuclideanGeometry.planeToComplexL2.injective hst
  rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module] at hlin
  have hdiff : ((s : ℝ) - (t : ℝ)) • (p v - p u) = 0 := by
    have h1 : ((1 - (s : ℝ)) • p u + (s : ℝ) • p v) -
        ((1 - (t : ℝ)) • p u + (t : ℝ) • p v) = 0 := sub_eq_zero.mpr hlin
    rw [sub_smul, sub_smul, one_smul] at h1
    rw [sub_smul, smul_sub, smul_sub]
    abel_nf at h1 ⊢; exact h1
  exact Subtype.ext (sub_eq_zero.mp
    ((smul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr huv.symm)))

/-- The trace `Set.range (straightLineArc p u v)` is the `planeToComplexL2` image of the closed
Euclidean segment `segment ℝ (p u) (p v)`. -/
@[simp, grind =]
theorem range_straightLineArc (p : V → EuclideanSpace ℝ (Fin 2)) (u v : V) :
    Set.range (straightLineArc p u v) =
      EuclideanGeometry.planeToComplexL2 '' segment ℝ (p u) (p v) := by
  ext z; rw [segment_eq_image_lineMap, Set.image_image]
  simp only [Set.mem_range, straightLineArc_apply, Set.mem_image]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨(t : ℝ), t.2, ht⟩, fun ⟨r, hr, hz⟩ ↦ ⟨⟨r, hr⟩, hz⟩⟩

/-- The open-interval image `straightLineArc p u v '' Set.Ioo 0 1` is the `planeToComplexL2` image
of `openSegment ℝ (p u) (p v)`. -/
theorem image_Ioo_straightLineArc (p : V → EuclideanSpace ℝ (Fin 2)) (u v : V) :
    straightLineArc p u v '' Set.Ioo (0 : unitInterval) 1 =
      EuclideanGeometry.planeToComplexL2 '' openSegment ℝ (p u) (p v) := by
  ext z; rw [openSegment_eq_image_lineMap, Set.image_image]
  simp only [Set.mem_image, straightLineArc_apply, Set.mem_Ioo]
  exact ⟨fun ⟨t, ht, hz⟩ ↦ ⟨(t : ℝ), ht, hz⟩,
    fun ⟨r, hr, hz⟩ ↦ ⟨⟨r, ⟨hr.1.le, hr.2.le⟩⟩, hr, hz⟩⟩

/-- Every matchstick drawing `(G, p)` induces a topological planar drawing
`G.IsPlanarDrawing (planeToComplexL2 ∘ p) (fun u v _ ↦ straightLineArc p u v)` in `ℂ`. -/
theorem IsMatchstickDrawing.isPlanarDrawing {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin 2)} (h : IsMatchstickDrawing G p) :
    G.IsPlanarDrawing (EuclideanGeometry.planeToComplexL2 ∘ p)
      (fun u v _ ↦ straightLineArc p u v) := by
  rw [SimpleGraph.isPlanarDrawing_iff]
  refine ⟨EuclideanGeometry.planeToComplexL2.injective.comp h.injective,
    fun _ _ hadj ↦ injective_straightLineArc (h.injective.ne hadj.ne),
    fun _ _ _ ↦ by rw [range_straightLineArc, range_straightLineArc, segment_symm],
    fun _ _ hadj w ↦ ?_, fun _ _ _ _ hadj hadj' hne ↦ ?_⟩
  · rw [image_Ioo_straightLineArc, Function.comp_apply,
      EuclideanGeometry.planeToComplexL2.injective.mem_set_image]
    exact h.vertex_notMem_openSegment hadj w
  · rw [image_Ioo_straightLineArc, image_Ioo_straightLineArc]
    exact Set.disjoint_image_of_injective EuclideanGeometry.planeToComplexL2.injective
      (h.disjoint_openSegment hadj hadj' hne)

/-- Every matchstick drawing certifies topological planarity of `G`. -/
theorem IsMatchstickDrawing.isTopologicallyPlanar {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin 2)} (h : IsMatchstickDrawing G p) :
    G.IsTopologicallyPlanar := h.isPlanarDrawing.isTopologicallyPlanar

/-- Every matchstick graph is topologically planar. -/
theorem IsMatchstickGraph.isTopologicallyPlanar {G : SimpleGraph V} (h : IsMatchstickGraph G) :
    G.IsTopologicallyPlanar := let ⟨_, hp⟩ := h; hp.isTopologicallyPlanar

/-- Restricting a matchstick drawing of `G` to a spanning subgraph `H ≤ G` yields a matchstick
drawing of `H`. -/
theorem IsMatchstickDrawing.mono {H G : SimpleGraph V} (hle : H ≤ G)
    {p : V → EuclideanSpace ℝ (Fin 2)} (h : IsMatchstickDrawing G p) :
    IsMatchstickDrawing H p :=
  ⟨h.injective, fun _ _ hadj ↦ h.dist_eq_one (hle hadj),
    fun _ _ hadj w ↦ h.vertex_notMem_openSegment (hle hadj) w,
    fun _ _ _ _ h1 h2 hne ↦ h.disjoint_openSegment (hle h1) (hle h2) hne⟩

/-- Pulling a matchstick drawing back along a subgraph copy `f : Copy H G` yields a matchstick
drawing of `H`. -/
theorem IsMatchstickDrawing.comap_copy {H : SimpleGraph W} {G : SimpleGraph V} (f : Copy H G)
    {p : V → EuclideanSpace ℝ (Fin 2)} (h : IsMatchstickDrawing G p) :
    IsMatchstickDrawing H (p ∘ f) := by
  refine ⟨h.injective.comp f.injective, fun _ _ hadj ↦ h.dist_eq_one (f.toHom.map_adj hadj),
    fun _ _ hadj w ↦ h.vertex_notMem_openSegment (f.toHom.map_adj hadj) (f w), ?_⟩
  intro u v u' v' hadj hadj' hne
  refine h.disjoint_openSegment (f.toHom.map_adj hadj) (f.toHom.map_adj hadj') fun heq ↦ hne ?_
  rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [f.injective h1, f.injective h2]
  · rw [f.injective h1, f.injective h2, Sym2.eq_swap]

/-- Restricting a matchstick drawing of `G` to an induced subgraph `G.induce s` yields a matchstick
drawing via `p ∘ Subtype.val`. -/
theorem IsMatchstickDrawing.induce {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin 2)}
    (h : IsMatchstickDrawing G p) (s : Set V) :
    IsMatchstickDrawing (G.induce s) (p ∘ Subtype.val) := h.comap_copy (Copy.induce G s)

/-- Post-composing a matchstick drawing with any planar metric isometry produces a matchstick
drawing. -/
theorem IsMatchstickDrawing.comp_isometry {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin 2)}
    (h : IsMatchstickDrawing G p) {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : Isometry f) : IsMatchstickDrawing G (f ∘ p) := by
  refine ⟨hf.injective.comp h.injective,
    fun _ _ hadj ↦ by
      rw [Function.comp_apply, Function.comp_apply, hf.dist_eq]; exact h.dist_eq_one hadj,
    fun _ _ hadj w ↦ ?_, fun _ _ _ _ hadj hadj' hne ↦ ?_⟩
  · rw [Function.comp_apply, Function.comp_apply, Function.comp_apply,
      ← image_openSegment_of_isometry hf, hf.injective.mem_set_image]
    exact h.vertex_notMem_openSegment hadj w
  · rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, Function.comp_apply,
      ← image_openSegment_of_isometry hf, ← image_openSegment_of_isometry hf]
    exact Set.disjoint_image_of_injective hf.injective (h.disjoint_openSegment hadj hadj' hne)

/-- `IsMatchstickGraph` is downward-closed under spanning subgraphs. -/
theorem IsMatchstickGraph.mono {H G : SimpleGraph V} (hle : H ≤ G) (hG : IsMatchstickGraph G) :
    IsMatchstickGraph H := let ⟨p, hp⟩ := hG; ⟨p, hp.mono hle⟩

/-- `IsMatchstickGraph` pulls back along subgraph copies `Copy H G`. -/
theorem IsMatchstickGraph.of_copy {H : SimpleGraph W} {G : SimpleGraph V} (f : Copy H G)
    (hG : IsMatchstickGraph G) : IsMatchstickGraph H :=
  let ⟨p, hp⟩ := hG; ⟨p ∘ f, hp.comap_copy f⟩

/-- Every induced subgraph of a matchstick graph is a matchstick graph. -/
theorem IsMatchstickGraph.induce {G : SimpleGraph V} (hG : IsMatchstickGraph G) (s : Set V) :
    IsMatchstickGraph (G.induce s) := hG.of_copy (Copy.induce G s)

/-- Graph isomorphisms preserve and reflect `IsMatchstickGraph`. -/
theorem isMatchstickGraph_iff_of_iso {H : SimpleGraph W} {G : SimpleGraph V} (e : H ≃g G) :
    IsMatchstickGraph H ↔ IsMatchstickGraph G :=
  ⟨fun h ↦ h.of_copy e.symm.toCopy, fun h ↦ h.of_copy e.toCopy⟩

/-- Restricting a penny drawing of `G` to a spanning subgraph `H ≤ G` yields a penny drawing of
`H`. -/
theorem IsPennyDrawing.mono {H G : SimpleGraph V} (hle : H ≤ G)
    {p : V → EuclideanSpace ℝ (Fin 2)} (h : IsPennyDrawing G p) : IsPennyDrawing H p :=
  ⟨h.isMatchstickDrawing.mono hle, h.2⟩

/-- Pulling a penny drawing back along a subgraph copy `f : Copy H G` yields a penny drawing of
`H`. -/
theorem IsPennyDrawing.comap_copy {H : SimpleGraph W} {G : SimpleGraph V} (f : Copy H G)
    {p : V → EuclideanSpace ℝ (Fin 2)} (h : IsPennyDrawing G p) : IsPennyDrawing H (p ∘ f) :=
  ⟨h.isMatchstickDrawing.comap_copy f, fun _ _ huv ↦ h.one_le_dist (f.injective.ne huv)⟩

/-- Restricting a penny drawing of `G` to an induced subgraph `G.induce s` yields a penny drawing.
-/
theorem IsPennyDrawing.induce {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin 2)}
    (h : IsPennyDrawing G p) (s : Set V) :
    IsPennyDrawing (G.induce s) (p ∘ Subtype.val) := h.comap_copy (Copy.induce G s)

/-- Post-composing a penny drawing with any planar metric isometry produces a penny drawing. -/
theorem IsPennyDrawing.comp_isometry {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin 2)}
    (h : IsPennyDrawing G p) {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : Isometry f) : IsPennyDrawing G (f ∘ p) :=
  ⟨h.isMatchstickDrawing.comp_isometry hf,
    fun _ _ huv ↦ by
      dsimp only; rw [Function.comp_apply, Function.comp_apply, hf.dist_eq]
      exact h.one_le_dist huv⟩

/-- `IsPennyGraph` is downward-closed under spanning subgraphs. -/
theorem IsPennyGraph.mono {H G : SimpleGraph V} (hle : H ≤ G) (hG : IsPennyGraph G) :
    IsPennyGraph H := let ⟨p, hp⟩ := hG; ⟨p, hp.mono hle⟩

/-- `IsPennyGraph` pulls back along subgraph copies `Copy H G`. -/
theorem IsPennyGraph.of_copy {H : SimpleGraph W} {G : SimpleGraph V} (f : Copy H G)
    (hG : IsPennyGraph G) : IsPennyGraph H :=
  let ⟨p, hp⟩ := hG; ⟨p ∘ f, hp.comap_copy f⟩

/-- Every induced subgraph of a penny graph is a penny graph. -/
theorem IsPennyGraph.induce {G : SimpleGraph V} (hG : IsPennyGraph G) (s : Set V) :
    IsPennyGraph (G.induce s) := hG.of_copy (Copy.induce G s)

/-- Graph isomorphisms preserve and reflect `IsPennyGraph`. -/
theorem isPennyGraph_iff_of_iso {H : SimpleGraph W} {G : SimpleGraph V} (e : H ≃g G) :
    IsPennyGraph H ↔ IsPennyGraph G :=
  ⟨fun h ↦ h.of_copy e.symm.toCopy, fun h ↦ h.of_copy e.toCopy⟩

/-- Underlying unit-distance embedding `G.UnitDistEmbedding (EuclideanSpace ℝ (Fin 2))` extracted
from a matchstick drawing `h : IsMatchstickDrawing G p`. -/
def IsMatchstickDrawing.toUnitDistEmbedding {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin 2)} (h : IsMatchstickDrawing G p) :
    G.UnitDistEmbedding (EuclideanSpace ℝ (Fin 2)) where
  p := ⟨p, h.injective⟩
  unit_dist hadj := h.dist_eq_one hadj

/-- Vertex evaluation of `IsMatchstickDrawing.toUnitDistEmbedding`. -/
@[simp, grind =]
theorem IsMatchstickDrawing.toUnitDistEmbedding_p_apply {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin 2)} (h : IsMatchstickDrawing G p) (v : V) :
    h.toUnitDistEmbedding.p v = p v := by rfl

/-- Every matchstick drawing certifies planar unit-distance realizability of `G`. -/
theorem IsMatchstickDrawing.isUnitDistRealizable {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin 2)} (h : IsMatchstickDrawing G p) :
    G.IsUnitDistRealizable (EuclideanSpace ℝ (Fin 2)) :=
  isUnitDistRealizable_iff.mpr ⟨h.toUnitDistEmbedding⟩

/-- Every matchstick graph is unit-distance realizable in `EuclideanSpace ℝ (Fin 2)`. -/
theorem IsMatchstickGraph.isUnitDistRealizable {G : SimpleGraph V} (h : IsMatchstickGraph G) :
    G.IsUnitDistRealizable (EuclideanSpace ℝ (Fin 2)) := let ⟨_, hp⟩ := h; hp.isUnitDistRealizable

/-- Every matchstick graph is $K_4$-free (`main.tex:137`). -/
theorem IsMatchstickGraph.cliqueFree_four {G : SimpleGraph V} (h : IsMatchstickGraph G) :
    G.CliqueFree 4 := h.isUnitDistRealizable.cliqueFree_four_plane

end PlanarBridgeAndPermanence

/-! ### 4. Concave helper $\phi(x) = \sqrt{12x - 3} - 3$, Lemma 4, and $1 \le n \le 4$ base cases -/

/-- The concave helper function `φ(x) = √(12x - 3) - 3` (`main.tex:124`) governing the boundary
length and edge deficit of extremal matchstick graphs. -/
noncomputable def matchstickPhi (x : ℝ) : ℝ := Real.sqrt (12 * x - 3) - 3

/-- Function-level unfolding of `matchstickPhi`. -/
theorem matchstickPhi_def : matchstickPhi = fun x : ℝ ↦ Real.sqrt (12 * x - 3) - 3 := by rfl

/-- Pointwise formula for `matchstickPhi x`. -/
theorem matchstickPhi_eq (x : ℝ) : matchstickPhi x = Real.sqrt (12 * x - 3) - 3 := by rfl

/-- `matchstickPhi 1 = 0`. -/
@[simp, grind =]
theorem matchstickPhi_one : matchstickPhi 1 = 0 := by
  rw [matchstickPhi_eq, show (12 : ℝ) * 1 - 3 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
    sub_self]

/-- `matchstickPhi x ≥ 0` for all `x ≥ 1` (`main.tex:124`). -/
theorem matchstickPhi_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ matchstickPhi x := by
  rw [matchstickPhi_eq, sub_nonneg, Real.le_sqrt (by norm_num) (by linarith)]; linarith

/-- `matchstickPhi x > 0` for all `x > 1`. -/
theorem matchstickPhi_pos {x : ℝ} (hx : 1 < x) : 0 < matchstickPhi x := by
  rw [matchstickPhi_eq, sub_pos, Real.lt_sqrt (by norm_num)]; linarith

/-- `matchstickPhi` is strictly increasing on `[1 / 4, ∞)`. -/
theorem strictMonoOn_matchstickPhi : StrictMonoOn matchstickPhi (Set.Ici (1 / 4)) := by
  intro x hx y _ hxy
  rw [Set.mem_Ici] at hx
  rw [matchstickPhi_eq, matchstickPhi_eq, sub_lt_sub_iff_right]
  exact Real.sqrt_lt_sqrt (by linarith) (by linarith)

/-- Algebraic quadratic identity `φ(x)² / 6 = 2x + 1 - √(12x - 3)` for `x ≥ 1 / 4`
(`main.tex:205`). -/
theorem matchstickPhi_sq_div_six {x : ℝ} (hx : 1 / 4 ≤ x) :
    matchstickPhi x ^ 2 / 6 = 2 * x + 1 - Real.sqrt (12 * x - 3) := by
  rw [matchstickPhi_eq]
  nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 12 * x - 3)]

/-- **Strict concavity inequality for `matchstickPhi` (`\label{concave}`, `main.tex:127`)**:
`φ(a) + φ(b) < φ(a - c) + φ(b + c)` whenever `b + c < a`, `1 ≤ b`, and `0 < c`. -/
theorem matchstickPhi_add_lt {a b c : ℝ} (habc : b + c < a) (hb : 1 ≤ b) (hc : 0 < c) :
    matchstickPhi a + matchstickPhi b < matchstickPhi (a - c) + matchstickPhi (b + c) := by
  simp only [matchstickPhi_eq]
  set A : ℝ := 12 * a - 3; set B : ℝ := 12 * b - 3
  set A' : ℝ := 12 * (a - c) - 3; set B' : ℝ := 12 * (b + c) - 3
  have hB_pos : 0 < B := by dsimp [B]; linarith
  have hA_pos : 0 < A := by dsimp [A]; linarith
  have hA'_pos : 0 < A' := by dsimp [A']; linarith
  have hB'_pos : 0 < B' := by dsimp [B']; linarith
  have hprod : A * B < A' * B' := by
    have hdiff : A' * B' - A * B = 144 * c * (a - b - c) := by dsimp [A, B, A', B']; ring
    nlinarith
  have hsqrt_prod : Real.sqrt (A * B) < Real.sqrt (A' * B') :=
    Real.sqrt_lt_sqrt (mul_pos hA_pos hB_pos).le hprod
  rw [Real.sqrt_mul hA_pos.le, Real.sqrt_mul hA'_pos.le] at hsqrt_prod
  have hsq_lt : (Real.sqrt A + Real.sqrt B) ^ 2 < (Real.sqrt A' + Real.sqrt B') ^ 2 := by
    have hsum : A + B = A' + B' := by dsimp [A, B, A', B']; ring
    nlinarith [Real.sq_sqrt hA_pos.le, Real.sq_sqrt hB_pos.le,
      Real.sq_sqrt hA'_pos.le, Real.sq_sqrt hB'_pos.le, hsqrt_prod]
  have hlt : Real.sqrt A + Real.sqrt B < Real.sqrt A' + Real.sqrt B' := by
    nlinarith [Real.sqrt_nonneg A, Real.sqrt_nonneg B, Real.sqrt_nonneg A', Real.sqrt_nonneg B']
  linarith

/-- **Harborth's bound for small matchstick graphs (`1 ≤ |V| ≤ 4`, `Nat.card` form,
`main.tex:137`)**: every nonempty finite matchstick graph on at most `4` vertices satisfies
`|E(G)| ≤ 3 |V| - √(12 |V| - 3)`. -/
theorem IsMatchstickGraph.natCard_edgeSet_le_of_card_le_four {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} (hG : IsMatchstickGraph G) (hn : Fintype.card V ≤ 4) :
    (Nat.card G.edgeSet : ℝ) ≤
      3 * (Fintype.card V : ℝ) - Real.sqrt (12 * (Fintype.card V : ℝ) - 3) := by
  classical
  rw [Nat.card_eq_fintype_card, G.card_edgeSet]
  have hn_pos : 1 ≤ Fintype.card V := Fintype.card_pos
  have hchoose := G.card_edgeFinset_le_card_choose_two
  rcases (by omega : Fintype.card V = 1 ∨ Fintype.card V = 2 ∨
      Fintype.card V = 3 ∨ Fintype.card V = 4) with h1 | h2 | h3 | h4
  · rw [h1] at hchoose ⊢
    have he0 : G.edgeFinset.card = 0 := Nat.eq_zero_of_le_zero (by simpa using hchoose)
    rw [he0, Nat.cast_zero, Nat.cast_one, show (12 : ℝ) * 1 - 3 = 3 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]; norm_num
  · rw [h2] at hchoose ⊢
    have he_real : (G.edgeFinset.card : ℝ) ≤ 1 := by exact_mod_cast (by simpa using hchoose :
      G.edgeFinset.card ≤ 1)
    have hsqrt : Real.sqrt (12 * (2 : ℝ) - 3) < 5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    push_cast; linarith
  · rw [h3] at hchoose ⊢
    have he_real : (G.edgeFinset.card : ℝ) ≤ 3 := by exact_mod_cast (by simpa using hchoose :
      G.edgeFinset.card ≤ 3)
    have hsqrt : Real.sqrt (12 * (3 : ℝ) - 3) < 6 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    push_cast; linarith
  · have he5 : G.edgeFinset.card ≤ 5 := by
      by_contra hgt
      have htop_card : (⊤ : SimpleGraph V).edgeFinset.card = 6 := by
        rw [card_edgeFinset_top_eq_card_choose_two, h4]; decide
      have heq : G.edgeFinset = (⊤ : SimpleGraph V).edgeFinset :=
        Finset.eq_of_subset_of_card_le (edgeFinset_mono le_top) (by omega)
      have hclique : G.IsNClique 4 Finset.univ := by
        refine ⟨fun u _ v _ huv ↦ ?_, by simp [h4]⟩
        have hmem : s(u, v) ∈ G.edgeFinset := by rw [heq]; simp [huv]
        exact mem_edgeFinset.mp hmem
      exact hG.cliqueFree_four Finset.univ hclique
    rw [h4]
    have he_real : (G.edgeFinset.card : ℝ) ≤ 5 := by exact_mod_cast he5
    have hsqrt : Real.sqrt (12 * (4 : ℝ) - 3) < 7 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    push_cast; linarith

/-- **Harborth's bound for small matchstick graphs (`1 ≤ |V| ≤ 4`, `edgeFinset` form,
`main.tex:137`)**: every nonempty finite matchstick graph on at most `4` vertices satisfies
`(G.edgeFinset.card : ℝ) ≤ 3 * (Fintype.card V : ℝ) - √(12 * (Fintype.card V : ℝ) - 3)`. -/
theorem IsMatchstickGraph.card_edgeFinset_le_of_card_le_four {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMatchstickGraph G)
    (hn : Fintype.card V ≤ 4) :
    (G.edgeFinset.card : ℝ) ≤
      3 * (Fintype.card V : ℝ) - Real.sqrt (12 * (Fintype.card V : ℝ) - 3) := by
  have h := hG.natCard_edgeSet_le_of_card_le_four hn
  rwa [Nat.card_eq_fintype_card, G.card_edgeSet] at h

end Papers.arxiv_2209_09800

end
