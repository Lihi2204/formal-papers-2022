module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xu Xu, Chao Zheng, "A new proof for global rigidity of vertex scaling on polyhedral surfaces",
arXiv:2204.08172 (arXiv:2204.08172v1), https://arxiv.org/abs/2204.08172. Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Geometry.DiscreteConformal.Surface
public import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# Polyhedral Surface Metrics, Combinatorial Curvature, and Vertex Scaling

This module formalizes the geometric definitions of Section 1 of Xu and Zheng (`arXiv:2204.08172v1`)
on closed connected triangulated surfaces `(M, T)` represented by
`DiscreteConformal.TriangulatedSurface V`: discrete metrics (positive edge lengths satisfying strict
face triangle inequalities), piecewise linear (PL) and piecewise hyperbolic (PH) corner angles and
combinatorial curvatures, discrete Gauss--Bonnet relations, Euclidean and hyperbolic vertex scaling,
and exact bridges to the unified single-triangle discrete conformal framework
(`DiscreteConformal.euclidEdgeLen`, `DiscreteConformal.euclidAngle`,
`DiscreteConformal.hyperCoshEdgeLen`, `DiscreteConformal.hyperEdgeLen`,
`DiscreteConformal.hyperAngle`).

## Main declarations

* `Papers.arxiv_2204_08172.IsStrictTriangleIneq`,
  `Papers.arxiv_2204_08172.isStrictTriangleIneq_iff_triEdge`,
  `Papers.arxiv_2204_08172.isStrictTriangleIneq_iff_triEdge_triNext`: strict triangle inequalities
  on a face and equivalence with single-triangle `triEdge` inequalities along any face embedding
  `g : Fin 3 ↪ V`.
* `Papers.arxiv_2204_08172.IsEdgePositive`, `Papers.arxiv_2204_08172.IsDiscreteMetric`,
  `Papers.arxiv_2204_08172.isDiscreteMetric_of_forall_triIneq`: edge positivity and discrete
  polyhedral metrics on `TriangulatedSurface V`.
* `Papers.arxiv_2204_08172.euclidScalingEta`, `Papers.arxiv_2204_08172.hyperScalingEta`,
  `Papers.arxiv_2204_08172.euclidScaleEdge`, `Papers.arxiv_2204_08172.hyperScaleEdge`,
  `Papers.arxiv_2204_08172.IsEdgePositive.isVertexScaling_euclidScalingEta`,
  `Papers.arxiv_2204_08172.IsEdgePositive.isVertexScaling_hyperScalingEta`: edge-weight maps
  $\eta_e^E = l_0(e)^2 / 2$ and $\eta_e^H = 2 \sinh^2(l_0(e) / 2)$, conformal edge-scaling maps, and
  `IsVertexScaling` / `IsStructCond` bridges.
* `Papers.arxiv_2204_08172.IsEuclidVertexScaling`,
  `Papers.arxiv_2204_08172.IsHyperVertexScaling`,
  `Papers.arxiv_2204_08172.isEuclidVertexScaling_euclidScaleEdge_iff`,
  `Papers.arxiv_2204_08172.isHyperVertexScaling_hyperScaleEdge_iff`: Euclidean and hyperbolic
  vertex scaling relations between two discrete metrics via a vertex conformal factor
  $u : V \to \mathbb{R}$, and characterization of global admissibility via face-wise single-triangle
  admissibility.
* `Papers.arxiv_2204_08172.euclidEdgeLen_triEdge_euclidScalingEta`,
  `Papers.arxiv_2204_08172.isEuclidTriAdmissible_triEdge_euclidScalingEta_iff`,
  `Papers.arxiv_2204_08172.hyperCoshEdgeLen_triEdge_hyperScalingEta`,
  `Papers.arxiv_2204_08172.hyperEdgeLen_triEdge_hyperScalingEta`,
  `Papers.arxiv_2204_08172.isHyperTriAdmissible_triEdge_hyperScalingEta_iff`: single-triangle
  edge-length and admissibility bridges on every face embedding.
* `Papers.arxiv_2204_08172.euclidCornerAngle`, `Papers.arxiv_2204_08172.hyperCornerAngle`,
  `Papers.arxiv_2204_08172.plCurvature`, `Papers.arxiv_2204_08172.phCurvature`,
  `Papers.arxiv_2204_08172.euclidAngle_triEdge_euclidScalingEta`,
  `Papers.arxiv_2204_08172.hyperAngle_triEdge_hyperScalingEta`,
  `Papers.arxiv_2204_08172.plCurvature_eq_two_pi_sub_sum_euclidAngle`,
  `Papers.arxiv_2204_08172.phCurvature_eq_two_pi_sub_sum_hyperAngle`,
  `Papers.arxiv_2204_08172.plCurvature_euclidScaleEdge_add_const`,
  `Papers.arxiv_2204_08172.sum_plCurvature_eq_two_pi_eulerChar`,
  `Papers.arxiv_2204_08172.two_pi_eulerChar_lt_sum_phCurvature`: PL and PH corner angles,
  combinatorial curvatures, single-triangle angle and surface curvature bridges, uniform conformal
  shift invariance of `plCurvature`, Euclidean discrete Gauss--Bonnet identity, and strict
  hyperbolic discrete Gauss--Bonnet inequality.
* `Papers.arxiv_2204_08172.isDiscreteMetric_tetrahedron_one`,
  `Papers.arxiv_2204_08172.isEuclidVertexScaling_tetrahedron_witness`,
  `Papers.arxiv_2204_08172.isHyperVertexScaling_tetrahedron_witness`,
  `Papers.arxiv_2204_08172.not_isDiscreteMetric_tetrahedronDegenerateLength`: concrete positive
  and negative witnesses on `tetrahedronSurface`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2204.08172v1`), Section 1
(lines 62--89):
* Discrete metrics, PL/PH corner angles, and combinatorial curvature (`main.tex`, lines 62--71):
  `IsEdgePositive`, `IsStrictTriangleIneq`, `IsDiscreteMetric`, `euclidCornerAngle`,
  `hyperCornerAngle`, `plCurvature`, `phCurvature`, `sum_plCurvature_eq_two_pi_eulerChar`,
  `two_pi_eulerChar_lt_sum_phCurvature`.
* Definition 1.1 (`main.tex`, lines 72--89), Equation  and
  Equation : `IsEuclidVertexScaling`,
  `IsHyperVertexScaling`, `euclidScaleEdge`, `hyperScaleEdge`, `euclidScalingEta`,
  `hyperScalingEta`, and single-triangle `DiscreteConformal` bridges.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2204_08172

open DiscreteConformal

/-! ### Face Strict Triangle Inequalities and Discrete Surface Metrics -/

section TriangleInequality

variable {V : Type*}

/-- Strict triangle inequalities on a face `f : Finset V` for an unoriented edge-length map
`l : Sym2 V → ℝ`: for any pairwise distinct vertices $i, j, k \in f$,
$l(\{j, k\}) < l(\{i, j\}) + l(\{i, k\})$. -/
def IsStrictTriangleIneq (l : Sym2 V → ℝ) (f : Finset V) : Prop :=
  ∀ i ∈ f, ∀ j ∈ f, ∀ k ∈ f, i ≠ j → i ≠ k → j ≠ k → l s(j, k) < l s(i, j) + l s(i, k)

lemma isStrictTriangleIneq_def (l : Sym2 V → ℝ) (f : Finset V) :
    IsStrictTriangleIneq l f =
      (∀ i ∈ f, ∀ j ∈ f, ∀ k ∈ f, i ≠ j → i ≠ k → j ≠ k →
        l s(j, k) < l s(i, j) + l s(i, k)) := rfl

@[simp, grind =] lemma isStrictTriangleIneq_iff {l : Sym2 V → ℝ} {f : Finset V} :
    IsStrictTriangleIneq l f ↔
      ∀ i ∈ f, ∀ j ∈ f, ∀ k ∈ f, i ≠ j → i ≠ k → j ≠ k →
        l s(j, k) < l s(i, j) + l s(i, k) := Iff.rfl

/-- Applying `IsStrictTriangleIneq` to three pairwise distinct vertices of a face. -/
lemma IsStrictTriangleIneq.lt_add {l : Sym2 V → ℝ} {f : Finset V}
    (h : IsStrictTriangleIneq l f) {i j k : V} (hi : i ∈ f) (hj : j ∈ f) (hk : k ∈ f)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    l s(j, k) < l s(i, j) + l s(i, k) :=
  h i hi j hj k hk hij hik hjk

/-- On any three pairwise distinct vertices of a face satisfying `IsStrictTriangleIneq`, every edge
length is automatically strictly positive. -/
lemma IsStrictTriangleIneq.edge_pos_of_mem {l : Sym2 V → ℝ} {f : Finset V}
    (h : IsStrictTriangleIneq l f) {i j k : V} (hi : i ∈ f) (hj : j ∈ f) (hk : k ∈ f)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    0 < l s(i, j) := by
  have h1 : l s(j, k) < l s(i, j) + l s(i, k) := h i hi j hj k hk hij hik hjk
  have h2 : l s(i, k) < l s(j, i) + l s(j, k) := h j hj i hi k hk hij.symm hjk hik
  have hji : s(j, i) = s(i, j) := Sym2.eq_swap
  rw [hji] at h2; linarith

private lemma fin3_ne_add_one (k : Fin 3) : k ≠ k + 1 := by fin_cases k <;> decide
private lemma fin3_ne_add_two (k : Fin 3) : k ≠ k + 2 := by fin_cases k <;> decide
private lemma fin3_add_one_ne_add_two (k : Fin 3) : k + 1 ≠ k + 2 := by fin_cases k <;> decide
private lemma fin3_add_one_add_one (k : Fin 3) : k + 1 + 1 = k + 2 := by fin_cases k <;> rfl
private lemma fin3_add_one_add_two (k : Fin 3) : k + 1 + 2 = k := by fin_cases k <;> rfl
private lemma fin3_add_two_add_one (k : Fin 3) : k + 2 + 1 = k := by fin_cases k <;> rfl
private lemma fin3_add_two_add_two (k : Fin 3) : k + 2 + 2 = k + 1 := by fin_cases k <;> rfl
private lemma triNext_eq_add_one (k : Fin 3) : triNext k = k + 1 := by fin_cases k <;> rfl
private lemma triPrev_eq_add_two (k : Fin 3) : triPrev k = k + 2 := by fin_cases k <;> rfl

private lemma fin3_distinct_cases {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (b = a + 1 ∧ c = a + 2) ∨ (b = a + 2 ∧ c = a + 1) := by
  revert a b c hab hac hbc; decide

/-- For any triangle-indexing embedding `g : Fin 3 ↪ V` with image `f`, `IsStrictTriangleIneq l f`
is equivalent to the three cyclic strict triangle inequalities on `triEdge g l`. -/
theorem isStrictTriangleIneq_iff_triEdge [DecidableEq V] {l : Sym2 V → ℝ} {f : Finset V}
    (g : Fin 3 ↪ V) (hg : Finset.univ.image g = f) :
    IsStrictTriangleIneq l f ↔
      ∀ k : Fin 3, triEdge g l k < triEdge g l (k + 1) + triEdge g l (k + 2) := by
  have hmem : ∀ k : Fin 3, g k ∈ f := fun k ↦ hg ▸ Finset.mem_image_of_mem g (Finset.mem_univ k)
  constructor
  · intro h k
    have hk := h (g k) (hmem k) (g (k + 1)) (hmem (k + 1)) (g (k + 2)) (hmem (k + 2))
      (fun heq ↦ fin3_ne_add_one k (g.injective heq))
      (fun heq ↦ fin3_ne_add_two k (g.injective heq))
      (fun heq ↦ fin3_add_one_ne_add_two k (g.injective heq))
    simp only [triEdge_apply, fin3_add_one_add_one, fin3_add_one_add_two, fin3_add_two_add_one,
      fin3_add_two_add_two]
    have hswap : s(g (k + 2), g k) = s(g k, g (k + 2)) := Sym2.eq_swap
    rw [hswap]; linarith
  · intro h i hi j hj k hk hij hik hjk
    rw [← hg, Finset.mem_image] at hi hj hk
    obtain ⟨a, -, rfl⟩ := hi; obtain ⟨b, -, rfl⟩ := hj; obtain ⟨c, -, rfl⟩ := hk
    have ha := h a
    simp only [triEdge_apply, fin3_add_one_add_one, fin3_add_one_add_two, fin3_add_two_add_one,
      fin3_add_two_add_two] at ha
    have hswap_a : s(g (a + 2), g a) = s(g a, g (a + 2)) := Sym2.eq_swap
    rw [hswap_a] at ha
    rcases fin3_distinct_cases (fun h1 ↦ hij (congrArg g h1))
        (fun h1 ↦ hik (congrArg g h1)) (fun h1 ↦ hjk (congrArg g h1)) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · linarith
    · have hswap_bc : s(g (a + 2), g (a + 1)) = s(g (a + 1), g (a + 2)) := Sym2.eq_swap
      rw [hswap_bc]; exact ha

/-- Variant of `isStrictTriangleIneq_iff_triEdge` written with `triNext` and `triPrev` to match
`IsHyperTriAdmissible`. -/
theorem isStrictTriangleIneq_iff_triEdge_triNext [DecidableEq V] {l : Sym2 V → ℝ} {f : Finset V}
    (g : Fin 3 ↪ V) (hg : Finset.univ.image g = f) :
    IsStrictTriangleIneq l f ↔
      ∀ k : Fin 3, triEdge g l k < triEdge g l (triNext k) + triEdge g l (triPrev k) := by
  rw [isStrictTriangleIneq_iff_triEdge g hg]
  exact forall_congr' fun k ↦ by rw [triNext_eq_add_one, triPrev_eq_add_two]

end TriangleInequality

section SurfaceMetrics

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Edge positivity of an edge-length assignment `l : Sym2 V → ℝ` on a triangulated surface `T`:
$l(e) > 0$ for every edge $e \in E$. -/
def IsEdgePositive (T : TriangulatedSurface V) (l : Sym2 V → ℝ) : Prop :=
  ∀ e ∈ T.edges, 0 < l e

lemma isEdgePositive_def (T : TriangulatedSurface V) (l : Sym2 V → ℝ) :
    IsEdgePositive T l = ∀ e ∈ T.edges, 0 < l e := rfl

@[simp, grind =] lemma isEdgePositive_iff {T : TriangulatedSurface V} {l : Sym2 V → ℝ} :
    IsEdgePositive T l ↔ ∀ e ∈ T.edges, 0 < l e := Iff.rfl

/-- Accessor for positivity of `l` on an edge `e ∈ T.edges`. -/
lemma IsEdgePositive.edge_pos {T : TriangulatedSurface V} {l : Sym2 V → ℝ}
    (hl : IsEdgePositive T l) {e : Sym2 V} (he : e ∈ T.edges) : 0 < l e :=
  hl e he

/-- Positivity of `l` on the edge joining any two distinct vertices of a face `f ∈ T.faces`. -/
lemma IsEdgePositive.pos_of_mem_face {T : TriangulatedSurface V} {l : Sym2 V → ℝ}
    (hl : IsEdgePositive T l) {f : Finset V} (hf : f ∈ T.faces) {i j : V}
    (hi : i ∈ f) (hj : j ∈ f) (hij : i ≠ j) : 0 < l s(i, j) :=
  hl s(i, j) (T.edge_mem_of_face f hf i hi j hj hij)

/-- A discrete metric on a closed triangulated surface `T` is a positive edge-length assignment
`l : Sym2 V → ℝ` satisfying the strict triangle inequalities on every face `f ∈ T.faces`. -/
def IsDiscreteMetric (T : TriangulatedSurface V) (l : Sym2 V → ℝ) : Prop :=
  IsEdgePositive T l ∧ ∀ f ∈ T.faces, IsStrictTriangleIneq l f

lemma isDiscreteMetric_def (T : TriangulatedSurface V) (l : Sym2 V → ℝ) :
    IsDiscreteMetric T l = (IsEdgePositive T l ∧ ∀ f ∈ T.faces, IsStrictTriangleIneq l f) := rfl

@[simp, grind =] lemma isDiscreteMetric_iff {T : TriangulatedSurface V} {l : Sym2 V → ℝ} :
    IsDiscreteMetric T l ↔ IsEdgePositive T l ∧ ∀ f ∈ T.faces, IsStrictTriangleIneq l f :=
  Iff.rfl

/-- Projection from `IsDiscreteMetric` to `IsEdgePositive`. -/
lemma IsDiscreteMetric.isEdgePositive {T : TriangulatedSurface V} {l : Sym2 V → ℝ}
    (hl : IsDiscreteMetric T l) : IsEdgePositive T l := hl.1

/-- Every edge of `T` has strictly positive length under a discrete metric. -/
lemma IsDiscreteMetric.edge_pos {T : TriangulatedSurface V} {l : Sym2 V → ℝ}
    (hl : IsDiscreteMetric T l) {e : Sym2 V} (he : e ∈ T.edges) : 0 < l e := hl.1 e he

/-- Every face of `T` satisfies `IsStrictTriangleIneq` under a discrete metric. -/
lemma IsDiscreteMetric.triIneq {T : TriangulatedSurface V} {l : Sym2 V → ℝ}
    (hl : IsDiscreteMetric T l) {f : Finset V} (hf : f ∈ T.faces) :
    IsStrictTriangleIneq l f := hl.2 f hf

/-- Rescaling a discrete metric by a positive constant preserves `IsDiscreteMetric`. -/
lemma IsDiscreteMetric.const_mul {T : TriangulatedSurface V} {l : Sym2 V → ℝ}
    (hl : IsDiscreteMetric T l) {c : ℝ} (hc : 0 < c) :
    IsDiscreteMetric T (fun e ↦ c * l e) :=
  ⟨fun e he ↦ mul_pos hc (hl.1 e he), fun f hf i hi j hj k hk hij hik hjk ↦ by
    linarith [mul_lt_mul_of_pos_left (hl.2 f hf i hi j hj k hk hij hik hjk) hc]⟩

/-- On a closed triangulated surface, strict triangle inequalities on all faces automatically imply
edge positivity and hence `IsDiscreteMetric`. -/
theorem isDiscreteMetric_of_forall_triIneq {T : TriangulatedSurface V} {l : Sym2 V → ℝ}
    (htri : ∀ f ∈ T.faces, IsStrictTriangleIneq l f) :
    IsDiscreteMetric T l := by
  refine ⟨fun e he ↦ ?_, htri⟩
  induction e using Sym2.ind with
  | _ i j =>
    have hij : i ≠ j := T.ne_of_mem_edges he
    obtain ⟨k, -, -, hki, hkj, -, -, hfk, -, -⟩ := T.exists_opposite_vertices he
    exact (htri {i, j, k} hfk).edge_pos_of_mem (by simp) (by simp) (by simp)
      hij hki.symm hkj.symm

end SurfaceMetrics

/-! ### Euclidean and Hyperbolic Vertex Scaling and Single-Triangle Bridges -/

section ScalingWeightsAndMaps

variable {V : Type*}

/-- Euclidean vertex-scaling edge weight $\eta_e^E = l_0(e)^2 / 2$, bridging an initial edge-length
map `l₀` to `DiscreteConformal.euclidEdgeLen` at vertex weight $\varepsilon \equiv 0$. -/
noncomputable def euclidScalingEta (l₀ : Sym2 V → ℝ) (e : Sym2 V) : ℝ :=
  l₀ e ^ 2 / 2

lemma euclidScalingEta_def (l₀ : Sym2 V → ℝ) : euclidScalingEta l₀ = fun e ↦ l₀ e ^ 2 / 2 := rfl

@[simp, grind =] lemma euclidScalingEta_apply (l₀ : Sym2 V → ℝ) (e : Sym2 V) :
    euclidScalingEta l₀ e = l₀ e ^ 2 / 2 := rfl

/-- Hyperbolic vertex-scaling edge weight $\eta_e^H = 2 \sinh^2(l_0(e) / 2)$, bridging an initial
edge-length map `l₀` to `DiscreteConformal.hyperCoshEdgeLen` at vertex weight
$\varepsilon \equiv 0$. -/
noncomputable def hyperScalingEta (l₀ : Sym2 V → ℝ) (e : Sym2 V) : ℝ :=
  2 * Real.sinh (l₀ e / 2) ^ 2

lemma hyperScalingEta_def (l₀ : Sym2 V → ℝ) :
    hyperScalingEta l₀ = fun e ↦ 2 * Real.sinh (l₀ e / 2) ^ 2 := rfl

@[simp, grind =] lemma hyperScalingEta_apply (l₀ : Sym2 V → ℝ) (e : Sym2 V) :
    hyperScalingEta l₀ e = 2 * Real.sinh (l₀ e / 2) ^ 2 := rfl

/-- Hyperbolic half-angle identity $\cosh x = 1 + 2 \sinh^2(x / 2)$. -/
lemma cosh_eq_one_add_two_sinh_half_sq (x : ℝ) :
    Real.cosh x = 1 + 2 * Real.sinh (x / 2) ^ 2 := by
  have hx : x = x / 2 + x / 2 := by ring
  conv_lhs => rw [hx, Real.cosh_add]
  linear_combination Real.cosh_sq_sub_sinh_sq (x / 2)

/-- Equivalent form $\eta_e^H = \cosh(l_0(e)) - 1$ for `hyperScalingEta`. -/
lemma hyperScalingEta_eq_cosh_sub_one (l₀ : Sym2 V → ℝ) (e : Sym2 V) :
    hyperScalingEta l₀ e = Real.cosh (l₀ e) - 1 := by
  rw [hyperScalingEta_apply, cosh_eq_one_add_two_sinh_half_sq]; ring

/-- Canonical Euclidean vertex-scaled edge-length map
$e = \{i, j\} \mapsto l_0(e) e^{(u_i + u_j) / 2}$. -/
noncomputable def euclidScaleEdge (l₀ : Sym2 V → ℝ) (u : V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun i j ↦ l₀ s(i, j) * Real.exp ((u i + u j) / 2), fun i j ↦ by
    dsimp only; rw [Sym2.eq_swap, add_comm (u i) (u j)]⟩

lemma euclidScaleEdge_def (l₀ : Sym2 V → ℝ) (u : V → ℝ) :
    euclidScaleEdge l₀ u =
      Sym2.lift ⟨fun i j ↦ l₀ s(i, j) * Real.exp ((u i + u j) / 2), fun i j ↦ by
        dsimp only; rw [Sym2.eq_swap, add_comm (u i) (u j)]⟩ := rfl

@[simp, grind =] lemma euclidScaleEdge_mk (l₀ : Sym2 V → ℝ) (u : V → ℝ) (i j : V) :
    euclidScaleEdge l₀ u s(i, j) = l₀ s(i, j) * Real.exp ((u i + u j) / 2) := rfl

/-- Uniform conformal shift $u \mapsto u + c \mathbf{1}$ rescales `euclidScaleEdge` by $e^c$. -/
lemma euclidScaleEdge_add_const (l₀ : Sym2 V → ℝ) (u : V → ℝ) (c : ℝ) :
    euclidScaleEdge l₀ (fun v ↦ u v + c) = fun e ↦ Real.exp c * euclidScaleEdge l₀ u e := by
  ext e; induction e using Sym2.ind with
  | _ i j =>
    rw [euclidScaleEdge_mk, euclidScaleEdge_mk,
      show (u i + c + (u j + c)) / 2 = c + (u i + u j) / 2 by ring, Real.exp_add]
    ring

/-- Canonical hyperbolic vertex-scaled edge-length map
$e = \{i, j\} \mapsto 2\,\mathrm{arsinh}(\sinh(l_0(e) / 2) e^{(u_i + u_j) / 2})$. -/
noncomputable def hyperScaleEdge (l₀ : Sym2 V → ℝ) (u : V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun i j ↦ 2 * Real.arsinh (Real.sinh (l₀ s(i, j) / 2) * Real.exp ((u i + u j) / 2)),
    fun i j ↦ by dsimp only; rw [Sym2.eq_swap, add_comm (u i) (u j)]⟩

lemma hyperScaleEdge_def (l₀ : Sym2 V → ℝ) (u : V → ℝ) :
    hyperScaleEdge l₀ u =
      Sym2.lift
        ⟨fun i j ↦ 2 * Real.arsinh (Real.sinh (l₀ s(i, j) / 2) * Real.exp ((u i + u j) / 2)),
          fun i j ↦ by dsimp only; rw [Sym2.eq_swap, add_comm (u i) (u j)]⟩ := rfl

@[simp, grind =] lemma hyperScaleEdge_mk (l₀ : Sym2 V → ℝ) (u : V → ℝ) (i j : V) :
    hyperScaleEdge l₀ u s(i, j) =
      2 * Real.arsinh (Real.sinh (l₀ s(i, j) / 2) * Real.exp ((u i + u j) / 2)) := rfl

@[grind =] lemma sinh_half_hyperScaleEdge_mk (l₀ : Sym2 V → ℝ) (u : V → ℝ) (i j : V) :
    Real.sinh (hyperScaleEdge l₀ u s(i, j) / 2) =
      Real.sinh (l₀ s(i, j) / 2) * Real.exp ((u i + u j) / 2) := by
  rw [hyperScaleEdge_mk, mul_div_cancel_left₀ _ two_ne_zero, Real.sinh_arsinh]

end ScalingWeightsAndMaps

section VertexScalingOnSurface

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Euclidean vertex scaling on a triangulated surface `T`: `l₀` and `l` are discrete metrics on
`T` related on every edge `{i, j} ∈ T.edges` by $l_{ij} = l_{0,ij} e^{(u_i + u_j) / 2}$. -/
def IsEuclidVertexScaling (T : TriangulatedSurface V) (l₀ l : Sym2 V → ℝ) (u : V → ℝ) : Prop :=
  IsDiscreteMetric T l₀ ∧ IsDiscreteMetric T l ∧
    ∀ i j : V, s(i, j) ∈ T.edges → l s(i, j) = l₀ s(i, j) * Real.exp ((u i + u j) / 2)

lemma isEuclidVertexScaling_def (T : TriangulatedSurface V) (l₀ l : Sym2 V → ℝ) (u : V → ℝ) :
    IsEuclidVertexScaling T l₀ l u =
      (IsDiscreteMetric T l₀ ∧ IsDiscreteMetric T l ∧
        ∀ i j : V, s(i, j) ∈ T.edges →
          l s(i, j) = l₀ s(i, j) * Real.exp ((u i + u j) / 2)) := rfl

@[simp, grind =] lemma isEuclidVertexScaling_iff {T : TriangulatedSurface V}
    {l₀ l : Sym2 V → ℝ} {u : V → ℝ} :
    IsEuclidVertexScaling T l₀ l u ↔
      IsDiscreteMetric T l₀ ∧ IsDiscreteMetric T l ∧
        ∀ i j : V, s(i, j) ∈ T.edges →
          l s(i, j) = l₀ s(i, j) * Real.exp ((u i + u j) / 2) := Iff.rfl

/-- Initial discrete metric projection from `IsEuclidVertexScaling`. -/
lemma IsEuclidVertexScaling.isDiscreteMetric_init {T : TriangulatedSurface V}
    {l₀ l : Sym2 V → ℝ} {u : V → ℝ} (h : IsEuclidVertexScaling T l₀ l u) :
    IsDiscreteMetric T l₀ := h.1

/-- Scaled discrete metric projection from `IsEuclidVertexScaling`. -/
lemma IsEuclidVertexScaling.isDiscreteMetric {T : TriangulatedSurface V}
    {l₀ l : Sym2 V → ℝ} {u : V → ℝ} (h : IsEuclidVertexScaling T l₀ l u) :
    IsDiscreteMetric T l := h.2.1

/-- Edge-scaling relation projection from `IsEuclidVertexScaling`. -/
lemma IsEuclidVertexScaling.edge_eq {T : TriangulatedSurface V}
    {l₀ l : Sym2 V → ℝ} {u : V → ℝ} (h : IsEuclidVertexScaling T l₀ l u)
    {i j : V} (he : s(i, j) ∈ T.edges) :
    l s(i, j) = l₀ s(i, j) * Real.exp ((u i + u j) / 2) := h.2.2 i j he

/-- Under `IsEuclidVertexScaling`, `l` agrees on `T.edges` with `euclidScaleEdge l₀ u`. -/
lemma IsEuclidVertexScaling.eq_euclidScaleEdge {T : TriangulatedSurface V}
    {l₀ l : Sym2 V → ℝ} {u : V → ℝ} (h : IsEuclidVertexScaling T l₀ l u)
    {e : Sym2 V} (he : e ∈ T.edges) : l e = euclidScaleEdge l₀ u e := by
  induction e using Sym2.ind with | _ i j => rw [euclidScaleEdge_mk]; exact h.edge_eq he

/-- Zero conformal factor gives the identity Euclidean vertex scaling on any discrete metric. -/
lemma IsDiscreteMetric.isEuclidVertexScaling_zero {T : TriangulatedSurface V} {l : Sym2 V → ℝ}
    (hl : IsDiscreteMetric T l) : IsEuclidVertexScaling T l l (fun _ ↦ 0) :=
  ⟨hl, hl, fun _ _ _ ↦ by simp⟩

/-- Symmetry of Euclidean vertex scaling under negating the conformal factor. -/
lemma IsEuclidVertexScaling.symm {T : TriangulatedSurface V} {l₀ l : Sym2 V → ℝ} {u : V → ℝ}
    (h : IsEuclidVertexScaling T l₀ l u) : IsEuclidVertexScaling T l l₀ (-u) := by
  refine ⟨h.2.1, h.1, fun i j he ↦ ?_⟩
  rw [h.edge_eq he, Pi.neg_apply, Pi.neg_apply, mul_assoc, ← Real.exp_add,
    show (u i + u j) / 2 + (-u i + -u j) / 2 = 0 by ring, Real.exp_zero, mul_one]

/-- Transitivity of Euclidean vertex scaling under adding conformal factors. -/
lemma IsEuclidVertexScaling.trans {T : TriangulatedSurface V} {l₀ l₁ l₂ : Sym2 V → ℝ}
    {u v : V → ℝ} (h₁ : IsEuclidVertexScaling T l₀ l₁ u)
    (h₂ : IsEuclidVertexScaling T l₁ l₂ v) : IsEuclidVertexScaling T l₀ l₂ (u + v) := by
  refine ⟨h₁.1, h₂.2.1, fun i j he ↦ ?_⟩
  rw [h₂.edge_eq he, h₁.edge_eq he, Pi.add_apply, Pi.add_apply, mul_assoc, ← Real.exp_add]
  congr 2; ring

/-- Shifting `u` by a constant `c` rescales a Euclidean vertex-scaled metric by $e^c$. -/
lemma IsEuclidVertexScaling.add_const {T : TriangulatedSurface V} {l₀ l : Sym2 V → ℝ}
    {u : V → ℝ} (h : IsEuclidVertexScaling T l₀ l u) (c : ℝ) :
    IsEuclidVertexScaling T l₀ (fun e ↦ Real.exp c * l e) (fun v ↦ u v + c) := by
  refine ⟨h.1, h.2.1.const_mul (Real.exp_pos c), fun i j he ↦ ?_⟩
  dsimp only
  rw [h.edge_eq he, show (u i + c + (u j + c)) / 2 = c + (u i + u j) / 2 by ring, Real.exp_add]
  ring

/-- Hyperbolic vertex scaling on a triangulated surface `T`: `l₀` and `l` are discrete metrics on
`T` related on every edge `{i, j} ∈ T.edges` by
$\sinh(l_{ij} / 2) = \sinh(l_{0,ij} / 2) e^{(u_i + u_j) / 2}$. -/
def IsHyperVertexScaling (T : TriangulatedSurface V) (l₀ l : Sym2 V → ℝ) (u : V → ℝ) : Prop :=
  IsDiscreteMetric T l₀ ∧ IsDiscreteMetric T l ∧
    ∀ i j : V, s(i, j) ∈ T.edges →
      Real.sinh (l s(i, j) / 2) = Real.sinh (l₀ s(i, j) / 2) * Real.exp ((u i + u j) / 2)

lemma isHyperVertexScaling_def (T : TriangulatedSurface V) (l₀ l : Sym2 V → ℝ) (u : V → ℝ) :
    IsHyperVertexScaling T l₀ l u =
      (IsDiscreteMetric T l₀ ∧ IsDiscreteMetric T l ∧
        ∀ i j : V, s(i, j) ∈ T.edges →
          Real.sinh (l s(i, j) / 2) =
            Real.sinh (l₀ s(i, j) / 2) * Real.exp ((u i + u j) / 2)) := rfl

@[simp, grind =] lemma isHyperVertexScaling_iff {T : TriangulatedSurface V}
    {l₀ l : Sym2 V → ℝ} {u : V → ℝ} :
    IsHyperVertexScaling T l₀ l u ↔
      IsDiscreteMetric T l₀ ∧ IsDiscreteMetric T l ∧
        ∀ i j : V, s(i, j) ∈ T.edges →
          Real.sinh (l s(i, j) / 2) =
            Real.sinh (l₀ s(i, j) / 2) * Real.exp ((u i + u j) / 2) := Iff.rfl

/-- Initial discrete metric projection from `IsHyperVertexScaling`. -/
lemma IsHyperVertexScaling.isDiscreteMetric_init {T : TriangulatedSurface V}
    {l₀ l : Sym2 V → ℝ} {u : V → ℝ} (h : IsHyperVertexScaling T l₀ l u) :
    IsDiscreteMetric T l₀ := h.1

/-- Scaled discrete metric projection from `IsHyperVertexScaling`. -/
lemma IsHyperVertexScaling.isDiscreteMetric {T : TriangulatedSurface V}
    {l₀ l : Sym2 V → ℝ} {u : V → ℝ} (h : IsHyperVertexScaling T l₀ l u) :
    IsDiscreteMetric T l := h.2.1

/-- Edge half-length hyperbolic sine scaling projection from `IsHyperVertexScaling`. -/
lemma IsHyperVertexScaling.sinh_half_eq {T : TriangulatedSurface V}
    {l₀ l : Sym2 V → ℝ} {u : V → ℝ} (h : IsHyperVertexScaling T l₀ l u)
    {i j : V} (he : s(i, j) ∈ T.edges) :
    Real.sinh (l s(i, j) / 2) = Real.sinh (l₀ s(i, j) / 2) * Real.exp ((u i + u j) / 2) :=
  h.2.2 i j he

/-- Under `IsHyperVertexScaling`, `l` agrees on `T.edges` with `hyperScaleEdge l₀ u`. -/
lemma IsHyperVertexScaling.eq_hyperScaleEdge {T : TriangulatedSurface V}
    {l₀ l : Sym2 V → ℝ} {u : V → ℝ} (h : IsHyperVertexScaling T l₀ l u)
    {e : Sym2 V} (he : e ∈ T.edges) : l e = hyperScaleEdge l₀ u e := by
  induction e using Sym2.ind with
  | _ i j =>
    have hinj := Real.sinh_injective
      ((h.sinh_half_eq he).trans (sinh_half_hyperScaleEdge_mk l₀ u i j).symm)
    linarith

/-- Zero conformal factor gives the identity hyperbolic vertex scaling on any discrete metric. -/
lemma IsDiscreteMetric.isHyperVertexScaling_zero {T : TriangulatedSurface V} {l : Sym2 V → ℝ}
    (hl : IsDiscreteMetric T l) : IsHyperVertexScaling T l l (fun _ ↦ 0) :=
  ⟨hl, hl, fun _ _ _ ↦ by simp⟩

/-- Symmetry of hyperbolic vertex scaling under negating the conformal factor. -/
lemma IsHyperVertexScaling.symm {T : TriangulatedSurface V} {l₀ l : Sym2 V → ℝ} {u : V → ℝ}
    (h : IsHyperVertexScaling T l₀ l u) : IsHyperVertexScaling T l l₀ (-u) := by
  refine ⟨h.2.1, h.1, fun i j he ↦ ?_⟩
  rw [h.sinh_half_eq he, Pi.neg_apply, Pi.neg_apply, mul_assoc, ← Real.exp_add,
    show (u i + u j) / 2 + (-u i + -u j) / 2 = 0 by ring, Real.exp_zero, mul_one]

/-- Transitivity of hyperbolic vertex scaling under adding conformal factors. -/
lemma IsHyperVertexScaling.trans {T : TriangulatedSurface V} {l₀ l₁ l₂ : Sym2 V → ℝ}
    {u v : V → ℝ} (h₁ : IsHyperVertexScaling T l₀ l₁ u)
    (h₂ : IsHyperVertexScaling T l₁ l₂ v) : IsHyperVertexScaling T l₀ l₂ (u + v) := by
  refine ⟨h₁.1, h₂.2.1, fun i j he ↦ ?_⟩
  rw [h₂.sinh_half_eq he, h₁.sinh_half_eq he, Pi.add_apply, Pi.add_apply, mul_assoc,
    ← Real.exp_add]
  congr 2; ring

/-! ### Weight, Edge-Length, and Admissibility Bridges to `DiscreteConformal` -/

/-- Under `IsEdgePositive T l₀`, `(fun _ ↦ 0, euclidScalingEta l₀)` satisfies `IsVertexScaling`. -/
theorem IsEdgePositive.isVertexScaling_euclidScalingEta {T : TriangulatedSurface V}
    {l₀ : Sym2 V → ℝ} (hl₀ : IsEdgePositive T l₀) :
    IsVertexScaling T (fun _ ↦ 0) (euclidScalingEta l₀) := by
  rw [isVertexScaling_iff]
  refine ⟨fun _ ↦ rfl, fun e he ↦ ?_⟩
  rw [euclidScalingEta_apply]; exact half_pos (sq_pos_of_pos (hl₀ e he))

/-- Under `IsEdgePositive T l₀`, `(fun _ ↦ 0, euclidScalingEta l₀)` satisfies `IsStructCond`. -/
theorem IsEdgePositive.isStructCond_euclidScalingEta {T : TriangulatedSurface V}
    {l₀ : Sym2 V → ℝ} (hl₀ : IsEdgePositive T l₀) :
    IsStructCond T (fun _ ↦ 0) (euclidScalingEta l₀) :=
  hl₀.isVertexScaling_euclidScalingEta.isStructCond

/-- Under `IsEdgePositive T l₀`, `(fun _ ↦ 0, hyperScalingEta l₀)` satisfies `IsVertexScaling`. -/
theorem IsEdgePositive.isVertexScaling_hyperScalingEta {T : TriangulatedSurface V}
    {l₀ : Sym2 V → ℝ} (hl₀ : IsEdgePositive T l₀) :
    IsVertexScaling T (fun _ ↦ 0) (hyperScalingEta l₀) := by
  rw [isVertexScaling_iff]
  refine ⟨fun _ ↦ rfl, fun e he ↦ ?_⟩
  rw [hyperScalingEta_apply]
  have hs : 0 < Real.sinh (l₀ e / 2) := Real.sinh_pos_iff.mpr (half_pos (hl₀ e he))
  positivity

/-- Under `IsEdgePositive T l₀`, `(fun _ ↦ 0, hyperScalingEta l₀)` satisfies `IsStructCond`. -/
theorem IsEdgePositive.isStructCond_hyperScalingEta {T : TriangulatedSurface V}
    {l₀ : Sym2 V → ℝ} (hl₀ : IsEdgePositive T l₀) :
    IsStructCond T (fun _ ↦ 0) (hyperScalingEta l₀) :=
  hl₀.isVertexScaling_hyperScalingEta.isStructCond

private lemma face_edge_mem_of_embedding (T : TriangulatedSurface V) {f : Finset V}
    (hf : f ∈ T.faces) (g : Fin 3 ↪ V) (hg : Finset.univ.image g = f) (k : Fin 3) :
    s(g (k + 1), g (k + 2)) ∈ T.edges := by
  have hmem : ∀ m : Fin 3, g m ∈ f := fun m ↦ hg ▸ Finset.mem_image_of_mem g (Finset.mem_univ m)
  exact T.edge_mem_of_face f hf (g (k + 1)) (hmem _) (g (k + 2)) (hmem _)
    (fun h ↦ fin3_add_one_ne_add_two k (g.injective h))

/-- Squared Euclidean single-triangle edge length on a face embedding `g` equals the squared
Euclidean vertex-scaled edge length $l(\{g(k+1), g(k+2)\})^2$. -/
lemma euclidEdgeLenSq_triEdge_euclidScalingEta {T : TriangulatedSurface V}
    {l₀ l : Sym2 V → ℝ} {u : V → ℝ}
    (hscale : ∀ i j : V, s(i, j) ∈ T.edges →
      l s(i, j) = l₀ s(i, j) * Real.exp ((u i + u j) / 2))
    {f : Finset V} (hf : f ∈ T.faces) (g : Fin 3 ↪ V) (hg : Finset.univ.image g = f)
    (k : Fin 3) :
    euclidEdgeLenSq (fun _ ↦ 0) (triEdge g (euclidScalingEta l₀)) (triVert g u) k =
      l s(g (k + 1), g (k + 2)) ^ 2 := by
  have he := face_edge_mem_of_embedding T hf g hg k
  rw [euclidEdgeLenSq_def, triEdge_apply, euclidScalingEta_apply, triVert_apply, triVert_apply,
    hscale (g (k + 1)) (g (k + 2)) he, mul_pow, ← Real.exp_nat_mul]
  ring_nf

/-- Under `IsEdgePositive T l₀` and the Euclidean vertex-scaling law on `T.edges`, `euclidEdgeLen`
on any face embedding `g : Fin 3 ↪ V` coincides with `l s(g (k + 1), g (k + 2))`. -/
theorem euclidEdgeLen_triEdge_euclidScalingEta {T : TriangulatedSurface V}
    {l₀ l : Sym2 V → ℝ} {u : V → ℝ} (hl₀ : IsEdgePositive T l₀)
    (hscale : ∀ i j : V, s(i, j) ∈ T.edges →
      l s(i, j) = l₀ s(i, j) * Real.exp ((u i + u j) / 2))
    {f : Finset V} (hf : f ∈ T.faces) (g : Fin 3 ↪ V) (hg : Finset.univ.image g = f)
    (k : Fin 3) :
    euclidEdgeLen (fun _ ↦ 0) (triEdge g (euclidScalingEta l₀)) (triVert g u) k =
      l s(g (k + 1), g (k + 2)) := by
  have he := face_edge_mem_of_embedding T hf g hg k
  have hl_pos : 0 < l s(g (k + 1), g (k + 2)) := by
    rw [hscale _ _ he]; exact mul_pos (hl₀ _ he) (Real.exp_pos _)
  rw [euclidEdgeLen_def, euclidEdgeLenSq_triEdge_euclidScalingEta hscale hf g hg k,
    Real.sqrt_sq hl_pos.le]

/-- Specialization of `euclidEdgeLen_triEdge_euclidScalingEta` to `IsEuclidVertexScaling`. -/
lemma IsEuclidVertexScaling.euclidEdgeLen_eq {T : TriangulatedSurface V}
    {l₀ l : Sym2 V → ℝ} {u : V → ℝ} (h : IsEuclidVertexScaling T l₀ l u)
    {f : Finset V} (hf : f ∈ T.faces) (g : Fin 3 ↪ V) (hg : Finset.univ.image g = f)
    (k : Fin 3) :
    euclidEdgeLen (fun _ ↦ 0) (triEdge g (euclidScalingEta l₀)) (triVert g u) k =
      l s(g (k + 1), g (k + 2)) :=
  euclidEdgeLen_triEdge_euclidScalingEta h.1.isEdgePositive h.2.2 hf g hg k

/-- Under `IsEdgePositive T l₀` and the Euclidean vertex-scaling law on `T.edges`, single-triangle
Euclidean admissibility on a face embedding `g` is equivalent to `IsStrictTriangleIneq l f`. -/
theorem isEuclidTriAdmissible_triEdge_euclidScalingEta_iff {T : TriangulatedSurface V}
    {l₀ l : Sym2 V → ℝ} {u : V → ℝ} (hl₀ : IsEdgePositive T l₀)
    (hscale : ∀ i j : V, s(i, j) ∈ T.edges →
      l s(i, j) = l₀ s(i, j) * Real.exp ((u i + u j) / 2))
    {f : Finset V} (hf : f ∈ T.faces) (g : Fin 3 ↪ V) (hg : Finset.univ.image g = f) :
    IsEuclidTriAdmissible (fun _ ↦ 0) (triEdge g (euclidScalingEta l₀)) (triVert g u) ↔
      IsStrictTriangleIneq l f := by
  have hS := (hl₀.isStructCond_euclidScalingEta).euclidTriStructCond hf g hg
  have hpos : ∀ k : Fin 3,
      0 < euclidEdgeLenSq (fun _ ↦ 0) (triEdge g (euclidScalingEta l₀)) (triVert g u) k :=
    fun k ↦ hS.edgeLenSq_pos (triVert g u) k
  rw [isEuclidTriAdmissible_iff, and_iff_right hpos, isStrictTriangleIneq_iff_triEdge g hg]
  exact forall_congr' fun k ↦ by
    simp only [euclidEdgeLen_triEdge_euclidScalingEta hl₀ hscale hf g hg, triEdge_apply]

/-- Every face embedding is `IsEuclidTriAdmissible` under `IsEuclidVertexScaling`. -/
lemma IsEuclidVertexScaling.isEuclidTriAdmissible {T : TriangulatedSurface V}
    {l₀ l : Sym2 V → ℝ} {u : V → ℝ} (h : IsEuclidVertexScaling T l₀ l u)
    {f : Finset V} (hf : f ∈ T.faces) (g : Fin 3 ↪ V) (hg : Finset.univ.image g = f) :
    IsEuclidTriAdmissible (fun _ ↦ 0) (triEdge g (euclidScalingEta l₀)) (triVert g u) :=
  (isEuclidTriAdmissible_triEdge_euclidScalingEta_iff h.1.isEdgePositive h.2.2 hf g hg).mpr
    (h.2.1.triIneq hf)

/-- For an initial discrete metric `l₀`, `u` defines a Euclidean vertex scaling via
`euclidScaleEdge l₀ u` if and only if `triVert (faceVerts f _) u` is `IsEuclidTriAdmissible` on
every face `f ∈ T.faces`. -/
theorem isEuclidVertexScaling_euclidScaleEdge_iff {T : TriangulatedSurface V}
    {l₀ : Sym2 V → ℝ} (hl₀ : IsDiscreteMetric T l₀) (u : V → ℝ) :
    IsEuclidVertexScaling T l₀ (euclidScaleEdge l₀ u) u ↔
      ∀ f (hf : f ∈ T.faces),
        IsEuclidTriAdmissible (fun _ ↦ 0)
          (triEdge (faceVerts f (T.face_card f hf)) (euclidScalingEta l₀))
          (triVert (faceVerts f (T.face_card f hf)) u) := by
  have hscale : ∀ i j : V, s(i, j) ∈ T.edges →
      euclidScaleEdge l₀ u s(i, j) = l₀ s(i, j) * Real.exp ((u i + u j) / 2) :=
    fun i j _ ↦ euclidScaleEdge_mk l₀ u i j
  constructor
  · exact fun h f hf ↦ h.isEuclidTriAdmissible hf _ (image_faceVerts f (T.face_card f hf))
  · intro hadm
    refine ⟨hl₀, isDiscreteMetric_of_forall_triIneq fun f hf ↦ ?_, hscale⟩
    exact (isEuclidTriAdmissible_triEdge_euclidScalingEta_iff hl₀.isEdgePositive hscale hf _
      (image_faceVerts f (T.face_card f hf))).mp (hadm f hf)

/-- Hyperbolic single-triangle edge cosine on any face embedding `g : Fin 3 ↪ V` equals
$\cosh(l(\{g(k+1), g(k+2)\}))$ whenever `l` satisfies the hyperbolic vertex-scaling law on
`T.edges`. -/
theorem hyperCoshEdgeLen_triEdge_hyperScalingEta {T : TriangulatedSurface V}
    {l₀ l : Sym2 V → ℝ} {u : V → ℝ}
    (hscale : ∀ i j : V, s(i, j) ∈ T.edges →
      Real.sinh (l s(i, j) / 2) = Real.sinh (l₀ s(i, j) / 2) * Real.exp ((u i + u j) / 2))
    {f : Finset V} (hf : f ∈ T.faces) (g : Fin 3 ↪ V) (hg : Finset.univ.image g = f)
    (k : Fin 3) :
    hyperCoshEdgeLen (fun _ ↦ 0) (triEdge g (hyperScalingEta l₀)) (triVert g u) k =
      Real.cosh (l s(g (k + 1), g (k + 2))) := by
  have he := face_edge_mem_of_embedding T hf g hg k
  rw [hyperCoshEdgeLen_def, triNext_eq_add_one, triPrev_eq_add_two, hyperVertexCosh_zero,
    hyperVertexCosh_zero, hyperVertexSinh_zero, hyperVertexSinh_zero, triEdge_apply,
    hyperScalingEta_apply, triVert_apply, triVert_apply, cosh_eq_one_add_two_sinh_half_sq,
    hscale (g (k + 1)) (g (k + 2)) he, mul_pow, ← Real.exp_nat_mul]
  have hexp : Real.exp ((2 : ℕ) * ((u (g (k + 1)) + u (g (k + 2))) / 2)) =
      Real.exp (u (g (k + 1))) * Real.exp (u (g (k + 2))) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  rw [hexp]; ring

/-- Specialization of `hyperCoshEdgeLen_triEdge_hyperScalingEta` to `IsHyperVertexScaling`. -/
lemma IsHyperVertexScaling.hyperCoshEdgeLen_eq {T : TriangulatedSurface V}
    {l₀ l : Sym2 V → ℝ} {u : V → ℝ} (h : IsHyperVertexScaling T l₀ l u)
    {f : Finset V} (hf : f ∈ T.faces) (g : Fin 3 ↪ V) (hg : Finset.univ.image g = f)
    (k : Fin 3) :
    hyperCoshEdgeLen (fun _ ↦ 0) (triEdge g (hyperScalingEta l₀)) (triVert g u) k =
      Real.cosh (l s(g (k + 1), g (k + 2))) :=
  hyperCoshEdgeLen_triEdge_hyperScalingEta h.2.2 hf g hg k

/-- Under `IsEdgePositive T l₀` and the hyperbolic vertex-scaling law on `T.edges`, `hyperEdgeLen`
on any face embedding `g : Fin 3 ↪ V` coincides with `l s(g (k + 1), g (k + 2))`. -/
theorem hyperEdgeLen_triEdge_hyperScalingEta {T : TriangulatedSurface V}
    {l₀ l : Sym2 V → ℝ} {u : V → ℝ} (hl₀ : IsEdgePositive T l₀)
    (hscale : ∀ i j : V, s(i, j) ∈ T.edges →
      Real.sinh (l s(i, j) / 2) = Real.sinh (l₀ s(i, j) / 2) * Real.exp ((u i + u j) / 2))
    {f : Finset V} (hf : f ∈ T.faces) (g : Fin 3 ↪ V) (hg : Finset.univ.image g = f)
    (k : Fin 3) :
    hyperEdgeLen (fun _ ↦ 0) (triEdge g (hyperScalingEta l₀)) (triVert g u) k =
      l s(g (k + 1), g (k + 2)) := by
  have he := face_edge_mem_of_embedding T hf g hg k
  have hs₀ : 0 < Real.sinh (l₀ s(g (k + 1), g (k + 2)) / 2) :=
    Real.sinh_pos_iff.mpr (half_pos (hl₀ _ he))
  have hs : 0 < Real.sinh (l s(g (k + 1), g (k + 2)) / 2) := by
    rw [hscale _ _ he]; exact mul_pos hs₀ (Real.exp_pos _)
  have hl_pos : 0 < l s(g (k + 1), g (k + 2)) := by linarith [Real.sinh_pos_iff.mp hs]
  rw [hyperEdgeLen_def, hyperCoshEdgeLen_triEdge_hyperScalingEta hscale hf g hg k,
    Real.arcosh_cosh hl_pos.le]

/-- Specialization of `hyperEdgeLen_triEdge_hyperScalingEta` to `IsHyperVertexScaling`. -/
lemma IsHyperVertexScaling.hyperEdgeLen_eq {T : TriangulatedSurface V}
    {l₀ l : Sym2 V → ℝ} {u : V → ℝ} (h : IsHyperVertexScaling T l₀ l u)
    {f : Finset V} (hf : f ∈ T.faces) (g : Fin 3 ↪ V) (hg : Finset.univ.image g = f)
    (k : Fin 3) :
    hyperEdgeLen (fun _ ↦ 0) (triEdge g (hyperScalingEta l₀)) (triVert g u) k =
      l s(g (k + 1), g (k + 2)) :=
  hyperEdgeLen_triEdge_hyperScalingEta h.1.isEdgePositive h.2.2 hf g hg k

/-- Under `IsEdgePositive T l₀` and the hyperbolic vertex-scaling law on `T.edges`, single-triangle
hyperbolic admissibility on a face embedding `g` is equivalent to `IsStrictTriangleIneq l f`. -/
theorem isHyperTriAdmissible_triEdge_hyperScalingEta_iff {T : TriangulatedSurface V}
    {l₀ l : Sym2 V → ℝ} {u : V → ℝ} (hl₀ : IsEdgePositive T l₀)
    (hscale : ∀ i j : V, s(i, j) ∈ T.edges →
      Real.sinh (l s(i, j) / 2) = Real.sinh (l₀ s(i, j) / 2) * Real.exp ((u i + u j) / 2))
    {f : Finset V} (hf : f ∈ T.faces) (g : Fin 3 ↪ V) (hg : Finset.univ.image g = f) :
    IsHyperTriAdmissible (fun _ ↦ 0) (triEdge g (hyperScalingEta l₀)) (triVert g u) ↔
      IsStrictTriangleIneq l f := by
  have hS := (hl₀.isStructCond_hyperScalingEta).hyperTriStructCond hf g hg
  have hv : HyperParamValid (triVert g (fun _ : V ↦ (0 : ℝ))) (triVert g u) := by
    simp [hyperParamValid_iff]
  have hc : ∀ k : Fin 3,
      1 < hyperCoshEdgeLen (fun _ ↦ 0) (triEdge g (hyperScalingEta l₀)) (triVert g u) k :=
    fun k ↦ hS.one_lt_hyperCoshEdgeLen hv k
  have hv0 : HyperParamValid (fun _ : Fin 3 ↦ (0 : ℝ)) (triVert g u) := hv
  rw [isHyperTriAdmissible_iff, and_iff_right hv0, and_iff_right hc,
    isStrictTriangleIneq_iff_triEdge_triNext g hg]
  exact forall_congr' fun k ↦ by
    simp only [hyperEdgeLen_triEdge_hyperScalingEta hl₀ hscale hf g hg, triEdge_apply]

/-- Every face embedding is `IsHyperTriAdmissible` under `IsHyperVertexScaling`. -/
lemma IsHyperVertexScaling.isHyperTriAdmissible {T : TriangulatedSurface V}
    {l₀ l : Sym2 V → ℝ} {u : V → ℝ} (h : IsHyperVertexScaling T l₀ l u)
    {f : Finset V} (hf : f ∈ T.faces) (g : Fin 3 ↪ V) (hg : Finset.univ.image g = f) :
    IsHyperTriAdmissible (fun _ ↦ 0) (triEdge g (hyperScalingEta l₀)) (triVert g u) :=
  (isHyperTriAdmissible_triEdge_hyperScalingEta_iff h.1.isEdgePositive h.2.2 hf g hg).mpr
    (h.2.1.triIneq hf)

/-- For an initial discrete metric `l₀`, `u` defines a hyperbolic vertex scaling via
`hyperScaleEdge l₀ u` if and only if `triVert (faceVerts f _) u` is `IsHyperTriAdmissible` on every
face `f ∈ T.faces`. -/
theorem isHyperVertexScaling_hyperScaleEdge_iff {T : TriangulatedSurface V}
    {l₀ : Sym2 V → ℝ} (hl₀ : IsDiscreteMetric T l₀) (u : V → ℝ) :
    IsHyperVertexScaling T l₀ (hyperScaleEdge l₀ u) u ↔
      ∀ f (hf : f ∈ T.faces),
        IsHyperTriAdmissible (fun _ ↦ 0)
          (triEdge (faceVerts f (T.face_card f hf)) (hyperScalingEta l₀))
          (triVert (faceVerts f (T.face_card f hf)) u) := by
  have hscale : ∀ i j : V, s(i, j) ∈ T.edges →
      Real.sinh (hyperScaleEdge l₀ u s(i, j) / 2) =
        Real.sinh (l₀ s(i, j) / 2) * Real.exp ((u i + u j) / 2) :=
    fun i j _ ↦ sinh_half_hyperScaleEdge_mk l₀ u i j
  constructor
  · exact fun h f hf ↦ h.isHyperTriAdmissible hf _ (image_faceVerts f (T.face_card f hf))
  · intro hadm
    refine ⟨hl₀, isDiscreteMetric_of_forall_triIneq fun f hf ↦ ?_, hscale⟩
    exact (isHyperTriAdmissible_triEdge_hyperScalingEta_iff hl₀.isEdgePositive hscale hf _
      (image_faceVerts f (T.face_card f hf))).mp (hadm f hf)

end VertexScalingOnSurface

/-! ### Corner Angles, Combinatorial Curvatures, Angle Bridges, and Discrete Gauss--Bonnet -/

section CornerAngles

variable {V : Type*}

/-- Inner Euclidean corner angle at vertex `i` in triangle `{i, j, k}` defined by the Euclidean law
of cosines:
$\arccos\big((l_{ij}^2 + l_{ik}^2 - l_{jk}^2) / (2 l_{ij} l_{ik})\big)$. -/
noncomputable def euclidCornerAngle (l : Sym2 V → ℝ) (i j k : V) : ℝ :=
  Real.arccos ((l s(i, j) ^ 2 + l s(i, k) ^ 2 - l s(j, k) ^ 2) / (2 * l s(i, j) * l s(i, k)))

lemma euclidCornerAngle_def (l : Sym2 V → ℝ) (i j k : V) :
    euclidCornerAngle l i j k =
      Real.arccos
        ((l s(i, j) ^ 2 + l s(i, k) ^ 2 - l s(j, k) ^ 2) / (2 * l s(i, j) * l s(i, k))) := rfl

/-- Permutation symmetry of `euclidCornerAngle` in its second and third vertex arguments. -/
theorem euclidCornerAngle_swap_23 (l : Sym2 V → ℝ) (i j k : V) :
    euclidCornerAngle l i j k = euclidCornerAngle l i k j := by
  rw [euclidCornerAngle_def, euclidCornerAngle_def]
  have hjk : s(k, j) = s(j, k) := Sym2.eq_swap
  rw [hjk]; congr 1; ring

/-- Scaling an edge-length map by a nonzero constant preserves `euclidCornerAngle`. -/
lemma euclidCornerAngle_const_mul {c : ℝ} (hc : c ≠ 0) (l : Sym2 V → ℝ) (i j k : V) :
    euclidCornerAngle (fun e ↦ c * l e) i j k = euclidCornerAngle l i j k := by
  rw [euclidCornerAngle_def, euclidCornerAngle_def]
  congr 1
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  calc
    ((c * l s(i, j)) ^ 2 + (c * l s(i, k)) ^ 2 - (c * l s(j, k)) ^ 2) /
        (2 * (c * l s(i, j)) * (c * l s(i, k)))
      = c ^ 2 * (l s(i, j) ^ 2 + l s(i, k) ^ 2 - l s(j, k) ^ 2) /
          (c ^ 2 * (2 * l s(i, j) * l s(i, k))) := by ring
    _ = (l s(i, j) ^ 2 + l s(i, k) ^ 2 - l s(j, k) ^ 2) / (2 * l s(i, j) * l s(i, k)) :=
        mul_div_mul_left _ _ hc2

/-- Inner hyperbolic corner angle at vertex `i` in triangle `{i, j, k}` defined by the hyperbolic
law of cosines:
$\arccos\big((\cosh l_{ij} \cosh l_{ik} - \cosh l_{jk}) / (\sinh l_{ij} \sinh l_{ik})\big)$. -/
noncomputable def hyperCornerAngle (l : Sym2 V → ℝ) (i j k : V) : ℝ :=
  Real.arccos
    ((Real.cosh (l s(i, j)) * Real.cosh (l s(i, k)) - Real.cosh (l s(j, k))) /
      (Real.sinh (l s(i, j)) * Real.sinh (l s(i, k))))

lemma hyperCornerAngle_def (l : Sym2 V → ℝ) (i j k : V) :
    hyperCornerAngle l i j k =
      Real.arccos
        ((Real.cosh (l s(i, j)) * Real.cosh (l s(i, k)) - Real.cosh (l s(j, k))) /
          (Real.sinh (l s(i, j)) * Real.sinh (l s(i, k)))) := rfl

/-- Permutation symmetry of `hyperCornerAngle` in its second and third vertex arguments. -/
theorem hyperCornerAngle_swap_23 (l : Sym2 V → ℝ) (i j k : V) :
    hyperCornerAngle l i j k = hyperCornerAngle l i k j := by
  rw [hyperCornerAngle_def, hyperCornerAngle_def]
  have hjk : s(k, j) = s(j, k) := Sym2.eq_swap
  rw [hjk]; congr 1; ring

end CornerAngles

section FaceEmbeddingHelpers

variable {V : Type*} [DecidableEq V]

private lemma face_eq_triple_of_embedding {f : Finset V} (g : Fin 3 ↪ V)
    (hg : Finset.univ.image g = f) (k : Fin 3) :
    f = {g k, g (k + 1), g (k + 2)} := by
  ext x; rw [← hg]
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  exact ⟨fun ⟨m, hm⟩ ↦ by subst hm; fin_cases k <;> fin_cases m <;> simp,
    fun h ↦ by rcases h with rfl | rfl | rfl <;> [exact ⟨k, rfl⟩; exact ⟨k + 1, rfl⟩;
      exact ⟨k + 2, rfl⟩]⟩

private lemma cornerAngle_embedding_eq {β : Type*} {α : V → V → V → β}
    (hsym : ∀ a b c : V, α a b c = α a c b) {f : Finset V} (g : Fin 3 ↪ V)
    (hg : Finset.univ.image g = f) (k : Fin 3) (hcard : f.card = 3) (hmem : g k ∈ f) :
    cornerAngle α f hcard (g k) hmem = α (g k) (g (k + 1)) (g (k + 2)) := by
  have hfeq := face_eq_triple_of_embedding g hg k
  subst hfeq
  exact cornerAngle_triple hsym
    (fun h ↦ fin3_ne_add_one k (g.injective h))
    (fun h ↦ fin3_ne_add_two k (g.injective h))
    (fun h ↦ fin3_add_one_ne_add_two k (g.injective h))
    hcard hmem

private lemma dite_mem_eq_sum_fin3 {f : Finset V} (g : Fin 3 ↪ V) (hg : Finset.univ.image g = f)
    (ψ : ∀ v ∈ f, ℝ) (φ : Fin 3 → ℝ)
    (hφ : ∀ k : Fin 3, ∀ hk : g k ∈ f, φ k = ψ (g k) hk) (i : V) :
    (if hi : i ∈ f then ψ i hi else 0) = ∑ k : Fin 3, if g k = i then φ k else 0 := by
  by_cases hi : i ∈ f
  · rw [dite_eq_left hi]
    have hmem_img : i ∈ Finset.univ.image g := hg.symm ▸ hi
    obtain ⟨k₀, -, rfl⟩ := Finset.mem_image.mp hmem_img
    rw [Finset.sum_eq_single k₀
      (fun k _ hk ↦ ite_eq_right (fun heq ↦ hk (g.injective heq)))
      (fun hk₀ ↦ absurd (Finset.mem_univ k₀) hk₀), ite_eq_left rfl, hφ k₀ hi]
  · rw [dite_eq_right hi]; symm
    refine Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun heq ↦ hi ?_
    rw [← heq, ← hg]; exact Finset.mem_image_of_mem g (Finset.mem_univ k)

end FaceEmbeddingHelpers

section CurvaturesAndAngleBridges

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Piecewise linear (PL) combinatorial curvature $K_i^E = 2\pi - \sum_{f \ni i} \theta_i^E(f)$ at
vertex `i` on a triangulated surface `T` with edge-length assignment `l`. -/
noncomputable def plCurvature (T : TriangulatedSurface V) (l : Sym2 V → ℝ) (i : V) : ℝ :=
  T.combinatorialCurvature
    (fun f hf v hv ↦ cornerAngle (euclidCornerAngle l) f (T.face_card f hf) v hv) i

lemma plCurvature_def (T : TriangulatedSurface V) (l : Sym2 V → ℝ) (i : V) :
    plCurvature T l i =
      T.combinatorialCurvature
        (fun f hf v hv ↦ cornerAngle (euclidCornerAngle l) f (T.face_card f hf) v hv) i := rfl

/-- Invariance of `plCurvature` under nonzero constant rescaling of edge lengths. -/
lemma plCurvature_const_mul {T : TriangulatedSurface V} {c : ℝ} (hc : c ≠ 0)
    (l : Sym2 V → ℝ) (i : V) :
    plCurvature T (fun e ↦ c * l e) i = plCurvature T l i := by
  have hfn : euclidCornerAngle (fun e ↦ c * l e) = euclidCornerAngle l := by
    ext a b d; exact euclidCornerAngle_const_mul hc l a b d
  rw [plCurvature_def, plCurvature_def, hfn]

/-- Invariance of `plCurvature` under uniform conformal shifts $u \mapsto u + c \mathbf{1}$ of
`euclidScaleEdge`. -/
theorem plCurvature_euclidScaleEdge_add_const (T : TriangulatedSurface V)
    (l₀ : Sym2 V → ℝ) (u : V → ℝ) (c : ℝ) (i : V) :
    plCurvature T (euclidScaleEdge l₀ (fun v ↦ u v + c)) i =
      plCurvature T (euclidScaleEdge l₀ u) i := by
  rw [euclidScaleEdge_add_const, plCurvature_const_mul (Real.exp_pos c).ne']

/-- Piecewise hyperbolic (PH) combinatorial curvature
$K_i^H = 2\pi - \sum_{f \ni i} \theta_i^H(f)$ at vertex `i` on a triangulated surface `T` with
edge-length assignment `l`. -/
noncomputable def phCurvature (T : TriangulatedSurface V) (l : Sym2 V → ℝ) (i : V) : ℝ :=
  T.combinatorialCurvature
    (fun f hf v hv ↦ cornerAngle (hyperCornerAngle l) f (T.face_card f hf) v hv) i

lemma phCurvature_def (T : TriangulatedSurface V) (l : Sym2 V → ℝ) (i : V) :
    phCurvature T l i =
      T.combinatorialCurvature
        (fun f hf v hv ↦ cornerAngle (hyperCornerAngle l) f (T.face_card f hf) v hv) i := rfl

private lemma euclidCosAngle_eq (ε η u : Fin 3 → ℝ) (k : Fin 3) :
    euclidCosAngle ε η u k =
      (euclidEdgeLenSq ε η u (k + 1) + euclidEdgeLenSq ε η u (k + 2) - euclidEdgeLenSq ε η u k) /
        (2 * euclidEdgeLen ε η u (k + 1) * euclidEdgeLen ε η u (k + 2)) := rfl

/-- Under `IsEdgePositive T l₀` and the Euclidean vertex-scaling law on `T.edges`, the
single-triangle angle `euclidAngle` on any face embedding `g` equals
`cornerAngle (euclidCornerAngle l)` at vertex `g k ∈ f`. -/
theorem euclidAngle_triEdge_euclidScalingEta {T : TriangulatedSurface V}
    {l₀ l : Sym2 V → ℝ} {u : V → ℝ} (hl₀ : IsEdgePositive T l₀)
    (hscale : ∀ i j : V, s(i, j) ∈ T.edges →
      l s(i, j) = l₀ s(i, j) * Real.exp ((u i + u j) / 2))
    {f : Finset V} (hf : f ∈ T.faces) (g : Fin 3 ↪ V) (hg : Finset.univ.image g = f)
    (k : Fin 3) (hcard : f.card = 3) (hmem : g k ∈ f) :
    euclidAngle (fun _ ↦ 0) (triEdge g (euclidScalingEta l₀)) (triVert g u) k =
      cornerAngle (euclidCornerAngle l) f hcard (g k) hmem := by
  rw [cornerAngle_embedding_eq (euclidCornerAngle_swap_23 l) g hg k hcard hmem,
    euclidCornerAngle_def, euclidAngle_def, euclidCosAngle_eq,
    euclidEdgeLenSq_triEdge_euclidScalingEta hscale hf g hg (k + 1),
    euclidEdgeLenSq_triEdge_euclidScalingEta hscale hf g hg (k + 2),
    euclidEdgeLenSq_triEdge_euclidScalingEta hscale hf g hg k,
    euclidEdgeLen_triEdge_euclidScalingEta hl₀ hscale hf g hg (k + 1),
    euclidEdgeLen_triEdge_euclidScalingEta hl₀ hscale hf g hg (k + 2)]
  simp only [fin3_add_one_add_one, fin3_add_one_add_two, fin3_add_two_add_one,
    fin3_add_two_add_two]
  have hswap : s(g (k + 2), g k) = s(g k, g (k + 2)) := Sym2.eq_swap
  rw [hswap]; congr 1; ring

/-- Specialization of `euclidAngle_triEdge_euclidScalingEta` to `IsEuclidVertexScaling`. -/
lemma IsEuclidVertexScaling.euclidAngle_eq {T : TriangulatedSurface V}
    {l₀ l : Sym2 V → ℝ} {u : V → ℝ} (h : IsEuclidVertexScaling T l₀ l u)
    {f : Finset V} (hf : f ∈ T.faces) (g : Fin 3 ↪ V) (hg : Finset.univ.image g = f)
    (k : Fin 3) (hcard : f.card = 3) (hmem : g k ∈ f) :
    euclidAngle (fun _ ↦ 0) (triEdge g (euclidScalingEta l₀)) (triVert g u) k =
      cornerAngle (euclidCornerAngle l) f hcard (g k) hmem :=
  euclidAngle_triEdge_euclidScalingEta h.1.isEdgePositive h.2.2 hf g hg k hcard hmem

/-- Under `IsEdgePositive T l₀` and the hyperbolic vertex-scaling law on `T.edges`, the
single-triangle angle `hyperAngle` on any face embedding `g` equals
`cornerAngle (hyperCornerAngle l)` at vertex `g k ∈ f`. -/
theorem hyperAngle_triEdge_hyperScalingEta {T : TriangulatedSurface V}
    {l₀ l : Sym2 V → ℝ} {u : V → ℝ} (hl₀ : IsEdgePositive T l₀)
    (hscale : ∀ i j : V, s(i, j) ∈ T.edges →
      Real.sinh (l s(i, j) / 2) = Real.sinh (l₀ s(i, j) / 2) * Real.exp ((u i + u j) / 2))
    {f : Finset V} (hf : f ∈ T.faces) (g : Fin 3 ↪ V) (hg : Finset.univ.image g = f)
    (k : Fin 3) (hcard : f.card = 3) (hmem : g k ∈ f) :
    hyperAngle (fun _ ↦ 0) (triEdge g (hyperScalingEta l₀)) (triVert g u) k =
      cornerAngle (hyperCornerAngle l) f hcard (g k) hmem := by
  rw [cornerAngle_embedding_eq (hyperCornerAngle_swap_23 l) g hg k hcard hmem,
    hyperCornerAngle_def, hyperAngle_def, hyperCosAngle_def,
    triNext_eq_add_one, triPrev_eq_add_two,
    hyperEdgeLen_triEdge_hyperScalingEta hl₀ hscale hf g hg (k + 1),
    hyperEdgeLen_triEdge_hyperScalingEta hl₀ hscale hf g hg (k + 2),
    hyperEdgeLen_triEdge_hyperScalingEta hl₀ hscale hf g hg k]
  simp only [fin3_add_one_add_one, fin3_add_one_add_two, fin3_add_two_add_one,
    fin3_add_two_add_two]
  have hswap : s(g (k + 2), g k) = s(g k, g (k + 2)) := Sym2.eq_swap
  rw [hswap]; congr 1; ring

/-- Specialization of `hyperAngle_triEdge_hyperScalingEta` to `IsHyperVertexScaling`. -/
lemma IsHyperVertexScaling.hyperAngle_eq {T : TriangulatedSurface V}
    {l₀ l : Sym2 V → ℝ} {u : V → ℝ} (h : IsHyperVertexScaling T l₀ l u)
    {f : Finset V} (hf : f ∈ T.faces) (g : Fin 3 ↪ V) (hg : Finset.univ.image g = f)
    (k : Fin 3) (hcard : f.card = 3) (hmem : g k ∈ f) :
    hyperAngle (fun _ ↦ 0) (triEdge g (hyperScalingEta l₀)) (triVert g u) k =
      cornerAngle (hyperCornerAngle l) f hcard (g k) hmem :=
  hyperAngle_triEdge_hyperScalingEta h.1.isEdgePositive h.2.2 hf g hg k hcard hmem

/-- Under `IsEdgePositive T l₀` and the Euclidean vertex-scaling law on `T.edges`, `plCurvature`
is expressed over `T.faces.attach` in terms of `euclidAngle` along `faceVerts`. -/
theorem plCurvature_eq_two_pi_sub_sum_euclidAngle {T : TriangulatedSurface V}
    {l₀ l : Sym2 V → ℝ} {u : V → ℝ} (hl₀ : IsEdgePositive T l₀)
    (hscale : ∀ a b : V, s(a, b) ∈ T.edges →
      l s(a, b) = l₀ s(a, b) * Real.exp ((u a + u b) / 2))
    (i : V) :
    plCurvature T l i =
      2 * Real.pi -
        ∑ f ∈ T.faces.attach, ∑ k : Fin 3,
          if faceVerts f.1 (T.face_card f.1 f.2) k = i then
            euclidAngle (fun _ ↦ 0)
              (triEdge (faceVerts f.1 (T.face_card f.1 f.2)) (euclidScalingEta l₀))
              (triVert (faceVerts f.1 (T.face_card f.1 f.2)) u) k
          else 0 := by
  rw [plCurvature_def, TriangulatedSurface.combinatorialCurvature_def,
    TriangulatedSurface.coneAngle_def]
  congr 1
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  let g := faceVerts f.1 (T.face_card f.1 f.2)
  exact dite_mem_eq_sum_fin3 g (image_faceVerts f.1 (T.face_card f.1 f.2))
    (fun v hv ↦ cornerAngle (euclidCornerAngle l) f.1 (T.face_card f.1 f.2) v hv)
    (fun k ↦ euclidAngle (fun _ ↦ 0) (triEdge g (euclidScalingEta l₀)) (triVert g u) k)
    (fun k hk ↦ euclidAngle_triEdge_euclidScalingEta hl₀ hscale f.2 g
      (image_faceVerts f.1 (T.face_card f.1 f.2)) k (T.face_card f.1 f.2) hk) i

/-- Specialization of `plCurvature_eq_two_pi_sub_sum_euclidAngle` to `IsEuclidVertexScaling`. -/
theorem IsEuclidVertexScaling.plCurvature_eq {T : TriangulatedSurface V}
    {l₀ l : Sym2 V → ℝ} {u : V → ℝ} (h : IsEuclidVertexScaling T l₀ l u) (i : V) :
    plCurvature T l i =
      2 * Real.pi -
        ∑ f ∈ T.faces.attach, ∑ k : Fin 3,
          if faceVerts f.1 (T.face_card f.1 f.2) k = i then
            euclidAngle (fun _ ↦ 0)
              (triEdge (faceVerts f.1 (T.face_card f.1 f.2)) (euclidScalingEta l₀))
              (triVert (faceVerts f.1 (T.face_card f.1 f.2)) u) k
          else 0 :=
  plCurvature_eq_two_pi_sub_sum_euclidAngle h.1.isEdgePositive h.2.2 i

/-- Under `IsEdgePositive T l₀` and the hyperbolic vertex-scaling law on `T.edges`, `phCurvature`
is expressed over `T.faces.attach` in terms of `hyperAngle` along `faceVerts`. -/
theorem phCurvature_eq_two_pi_sub_sum_hyperAngle {T : TriangulatedSurface V}
    {l₀ l : Sym2 V → ℝ} {u : V → ℝ} (hl₀ : IsEdgePositive T l₀)
    (hscale : ∀ a b : V, s(a, b) ∈ T.edges →
      Real.sinh (l s(a, b) / 2) = Real.sinh (l₀ s(a, b) / 2) * Real.exp ((u a + u b) / 2))
    (i : V) :
    phCurvature T l i =
      2 * Real.pi -
        ∑ f ∈ T.faces.attach, ∑ k : Fin 3,
          if faceVerts f.1 (T.face_card f.1 f.2) k = i then
            hyperAngle (fun _ ↦ 0)
              (triEdge (faceVerts f.1 (T.face_card f.1 f.2)) (hyperScalingEta l₀))
              (triVert (faceVerts f.1 (T.face_card f.1 f.2)) u) k
          else 0 := by
  rw [phCurvature_def, TriangulatedSurface.combinatorialCurvature_def,
    TriangulatedSurface.coneAngle_def]
  congr 1
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  let g := faceVerts f.1 (T.face_card f.1 f.2)
  exact dite_mem_eq_sum_fin3 g (image_faceVerts f.1 (T.face_card f.1 f.2))
    (fun v hv ↦ cornerAngle (hyperCornerAngle l) f.1 (T.face_card f.1 f.2) v hv)
    (fun k ↦ hyperAngle (fun _ ↦ 0) (triEdge g (hyperScalingEta l₀)) (triVert g u) k)
    (fun k hk ↦ hyperAngle_triEdge_hyperScalingEta hl₀ hscale f.2 g
      (image_faceVerts f.1 (T.face_card f.1 f.2)) k (T.face_card f.1 f.2) hk) i

/-- Specialization of `phCurvature_eq_two_pi_sub_sum_hyperAngle` to `IsHyperVertexScaling`. -/
theorem IsHyperVertexScaling.phCurvature_eq {T : TriangulatedSurface V}
    {l₀ l : Sym2 V → ℝ} {u : V → ℝ} (h : IsHyperVertexScaling T l₀ l u) (i : V) :
    phCurvature T l i =
      2 * Real.pi -
        ∑ f ∈ T.faces.attach, ∑ k : Fin 3,
          if faceVerts f.1 (T.face_card f.1 f.2) k = i then
            hyperAngle (fun _ ↦ 0)
              (triEdge (faceVerts f.1 (T.face_card f.1 f.2)) (hyperScalingEta l₀))
              (triVert (faceVerts f.1 (T.face_card f.1 f.2)) u) k
          else 0 :=
  phCurvature_eq_two_pi_sub_sum_hyperAngle h.1.isEdgePositive h.2.2 i

/-- Euclidean discrete Gauss--Bonnet theorem for a PL discrete metric `l` on a closed triangulated
surface `T`: $\sum_{i \in V} K_i^E(l) = 2\pi \chi(M)$. -/
theorem sum_plCurvature_eq_two_pi_eulerChar {T : TriangulatedSurface V} {l : Sym2 V → ℝ}
    (hl : IsDiscreteMetric T l) :
    ∑ i : V, plCurvature T l i = 2 * Real.pi * (T.eulerChar : ℝ) := by
  simp only [plCurvature_def]
  refine T.sum_combinatorialCurvature_eq_two_pi_eulerChar _ fun f hf ↦ ?_
  have hcard := T.face_card f hf
  let g := faceVerts f hcard
  have h0 := hl.isEuclidVertexScaling_zero
  rw [← sum_faceVerts_attach_eq f hcard
    (fun v hv ↦ cornerAngle (euclidCornerAngle l) f hcard v hv)]
  trans ∑ k : Fin 3, euclidAngle (fun _ ↦ 0) (triEdge g (euclidScalingEta l))
      (triVert g (fun _ ↦ 0)) k
  · exact Finset.sum_congr rfl fun k _ ↦
      (h0.euclidAngle_eq hf g (image_faceVerts f hcard) k hcard (faceVerts_mem f hcard k)).symm
  · exact euclidAngleSum_eq_pi (h0.isEuclidTriAdmissible hf g (image_faceVerts f hcard))

/-- Strict hyperbolic discrete Gauss--Bonnet inequality for a PH discrete metric `l` on a closed
triangulated surface `T`: $2\pi \chi(M) < \sum_{i \in V} K_i^H(l)$. -/
theorem two_pi_eulerChar_lt_sum_phCurvature {T : TriangulatedSurface V} {l : Sym2 V → ℝ}
    (hl : IsDiscreteMetric T l) :
    2 * Real.pi * (T.eulerChar : ℝ) < ∑ i : V, phCurvature T l i := by
  simp only [phCurvature_def]
  refine T.two_pi_eulerChar_lt_sum_combinatorialCurvature _ fun f hf ↦ ?_
  have hcard := T.face_card f hf
  let g := faceVerts f hcard
  have h0 := hl.isHyperVertexScaling_zero
  rw [← sum_faceVerts_attach_eq f hcard
    (fun v hv ↦ cornerAngle (hyperCornerAngle l) f hcard v hv)]
  have hsum_eq :
      ∑ k : Fin 3, cornerAngle (hyperCornerAngle l) f hcard (g k) (faceVerts_mem f hcard k) =
        ∑ k : Fin 3, hyperAngle (fun _ ↦ 0) (triEdge g (hyperScalingEta l))
          (triVert g (fun _ ↦ 0)) k :=
    Finset.sum_congr rfl fun k _ ↦
      (h0.hyperAngle_eq hf g (image_faceVerts f hcard) k hcard (faceVerts_mem f hcard k)).symm
  rw [hsum_eq]
  have harea := hyperArea_pos (h0.isHyperTriAdmissible hf g (image_faceVerts f hcard))
  rw [hyperArea_def] at harea; linarith

end CurvaturesAndAngleBridges

/-! ### Concrete Witnesses and Non-Metric Counterexamples on `tetrahedronSurface` -/

section ConcreteWitnesses

/-- Positive discrete metric witness: the unit equilateral edge-length assignment `fun _ ↦ 1` is a
discrete metric on `tetrahedronSurface`. -/
theorem isDiscreteMetric_tetrahedron_one : IsDiscreteMetric tetrahedronSurface (fun _ ↦ 1) :=
  ⟨fun _ _ ↦ zero_lt_one, fun _ _ _ _ _ _ _ _ _ _ _ ↦ by norm_num⟩

/-- Non-constant conformal factor on `Fin 4` taking value `2` at vertex `0` and `0` elsewhere. -/
noncomputable def tetrahedronScaleFactor : Fin 4 → ℝ := fun i ↦ if i = 0 then 2 else 0

lemma tetrahedronScaleFactor_zero : tetrahedronScaleFactor 0 = 2 := rfl

lemma tetrahedronScaleFactor_ne_zero {i : Fin 4} (hi : i ≠ 0) : tetrahedronScaleFactor i = 0 :=
  ite_eq_right hi

private lemma isDiscreteMetric_isosceles_tetrahedron {A B : ℝ} (hB : 0 < B) (hBA : B < A)
    {l : Sym2 (Fin 4) → ℝ}
    (hl0 : ∀ i : Fin 4, i ≠ 0 → l s(0, i) = A)
    (hlne : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → i ≠ j → l s(i, j) = B) :
    IsDiscreteMetric tetrahedronSurface l := by
  have hl_eval : ∀ x y : Fin 4, x ≠ y →
      (x = 0 ∧ l s(x, y) = A) ∨ (y = 0 ∧ l s(x, y) = A) ∨ (x ≠ 0 ∧ y ≠ 0 ∧ l s(x, y) = B) := by
    intro x y hxy
    by_cases hx : x = 0
    · subst hx; exact Or.inl ⟨rfl, hl0 y hxy.symm⟩
    · by_cases hy : y = 0
      · subst hy
        have hswap : s(x, (0 : Fin 4)) = s(0, x) := Sym2.eq_swap
        exact Or.inr (Or.inl ⟨rfl, (congrArg l hswap).trans (hl0 x hx)⟩)
      · exact Or.inr (Or.inr ⟨hx, hy, hlne x y hx hy hxy⟩)
  refine isDiscreteMetric_of_forall_triIneq fun f _ i _ j _ k _ hij hik hjk ↦ ?_
  rcases hl_eval i j hij with ⟨rfl, hijA⟩ | ⟨rfl, hijA⟩ | ⟨hi0, hj0, hijB⟩
  · rw [hijA, hl0 k hik.symm, hlne j k hij.symm hik.symm hjk]; linarith
  · rw [hijA, hl0 k hjk.symm, hlne i k hij hjk.symm hik]; linarith
  · by_cases hk0 : k = 0
    · subst hk0
      have hswap_j : s(j, (0 : Fin 4)) = s(0, j) := Sym2.eq_swap
      have hswap_i : s(i, (0 : Fin 4)) = s(0, i) := Sym2.eq_swap
      rw [hijB, (congrArg l hswap_j).trans (hl0 j hj0), (congrArg l hswap_i).trans (hl0 i hi0)]
      linarith
    · rw [hijB, hlne j k hj0 hk0 hjk, hlne i k hi0 hk0 hik]; linarith

/-- Positive non-constant `IsEuclidVertexScaling` witness on `tetrahedronSurface` scaling the unit
equilateral metric by `tetrahedronScaleFactor`. -/
theorem isEuclidVertexScaling_tetrahedron_witness :
    IsEuclidVertexScaling tetrahedronSurface (fun _ ↦ 1)
      (euclidScaleEdge (fun _ ↦ 1) tetrahedronScaleFactor) tetrahedronScaleFactor := by
  refine ⟨isDiscreteMetric_tetrahedron_one, ?_,
    fun i j _ ↦ euclidScaleEdge_mk (fun _ ↦ 1) tetrahedronScaleFactor i j⟩
  refine isDiscreteMetric_isosceles_tetrahedron (A := Real.exp 1) (B := 1) zero_lt_one
    (Real.one_lt_exp_iff.mpr zero_lt_one) (fun i hi ↦ ?_) (fun i j hi hj _ ↦ ?_)
  · rw [euclidScaleEdge_mk, tetrahedronScaleFactor_zero, tetrahedronScaleFactor_ne_zero hi]
    norm_num
  · rw [euclidScaleEdge_mk, tetrahedronScaleFactor_ne_zero hi, tetrahedronScaleFactor_ne_zero hj]
    norm_num

/-- Positive non-constant `IsHyperVertexScaling` witness on `tetrahedronSurface` scaling the unit
equilateral metric by `tetrahedronScaleFactor`. -/
theorem isHyperVertexScaling_tetrahedron_witness :
    IsHyperVertexScaling tetrahedronSurface (fun _ ↦ 1)
      (hyperScaleEdge (fun _ ↦ 1) tetrahedronScaleFactor) tetrahedronScaleFactor := by
  refine ⟨isDiscreteMetric_tetrahedron_one, ?_,
    fun i j _ ↦ sinh_half_hyperScaleEdge_mk (fun _ ↦ 1) tetrahedronScaleFactor i j⟩
  have hs_pos : 0 < Real.sinh ((1 : ℝ) / 2) := Real.sinh_pos_iff.mpr (by norm_num)
  have hexp_gt : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hlt : (1 : ℝ) < 2 * Real.arsinh (Real.sinh ((1 : ℝ) / 2) * Real.exp 1) := by
    have h1 : (1 : ℝ) = 2 * Real.arsinh (Real.sinh ((1 : ℝ) / 2)) := by
      rw [Real.arsinh_sinh]; ring
    have h2 := Real.arsinh_lt_arsinh.mpr (lt_mul_of_one_lt_right hs_pos hexp_gt)
    linarith
  refine isDiscreteMetric_isosceles_tetrahedron
    (A := 2 * Real.arsinh (Real.sinh ((1 : ℝ) / 2) * Real.exp 1)) (B := 1)
    zero_lt_one hlt (fun i hi ↦ ?_) (fun i j hi hj _ ↦ ?_)
  · rw [hyperScaleEdge_mk, tetrahedronScaleFactor_zero, tetrahedronScaleFactor_ne_zero hi,
      add_zero, div_self two_ne_zero]
  · rw [hyperScaleEdge_mk, tetrahedronScaleFactor_ne_zero hi, tetrahedronScaleFactor_ne_zero hj,
      add_zero, zero_div, Real.exp_zero, mul_one, Real.arsinh_sinh]
    ring

/-- Edge-positive non-metric edge-length assignment on `Fin 4`: edges incident to vertex `0` have
length `1 / 2` and opposite edges have length `1`, so face `{0, 1, 2}` degenerates
($1 = 1/2 + 1/2$). -/
noncomputable def tetrahedronDegenerateLength : Sym2 (Fin 4) → ℝ :=
  fun e ↦ if (0 : Fin 4) ∈ e then 1 / 2 else 1

@[simp, grind =] lemma tetrahedronDegenerateLength_apply (e : Sym2 (Fin 4)) :
    tetrahedronDegenerateLength e = if (0 : Fin 4) ∈ e then 1 / 2 else 1 := rfl

/-- `tetrahedronDegenerateLength` is strictly positive on every edge of `tetrahedronSurface`. -/
theorem isEdgePositive_tetrahedronDegenerateLength :
    IsEdgePositive tetrahedronSurface tetrahedronDegenerateLength := by
  intro e _; rw [tetrahedronDegenerateLength_apply]; split_ifs <;> norm_num

/-- Negative non-metric witness: although `tetrahedronDegenerateLength` is strictly positive on
every edge, it fails the strict triangle inequality on `{0, 1, 2}` and is not a discrete metric on
`tetrahedronSurface`. -/
theorem not_isDiscreteMetric_tetrahedronDegenerateLength :
    ¬ IsDiscreteMetric tetrahedronSurface tetrahedronDegenerateLength := by
  intro h
  have hf : ({0, 1, 2} : Finset (Fin 4)) ∈ tetrahedronSurface.faces := by decide
  have htri := (h.triIneq hf).lt_add (i := 0) (j := 1) (k := 2)
    (by simp) (by simp) (by simp) (by decide) (by decide) (by decide)
  simp only [tetrahedronDegenerateLength_apply, Sym2.mem_iff] at htri
  norm_num at htri

/-- Negative Euclidean vertex-scaling witness: scaling `fun _ ↦ 1` by the degenerate conformal
factor `i ↦ if i = 0 then -2 * log 2 else 0` produces `tetrahedronDegenerateLength`, which is not a
discrete metric. -/
theorem not_isEuclidVertexScaling_tetrahedron_degen :
    ¬ IsEuclidVertexScaling tetrahedronSurface (fun _ ↦ 1) tetrahedronDegenerateLength
      (fun i ↦ if i = 0 then -2 * Real.log 2 else 0) :=
  fun h ↦ not_isDiscreteMetric_tetrahedronDegenerateLength h.isDiscreteMetric

end ConcreteWitnesses

end Papers.arxiv_2204_08172
