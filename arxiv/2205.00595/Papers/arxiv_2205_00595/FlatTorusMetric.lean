module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Richard Evan Schwartz, "Trisecting the 9-vertex complex projective plane", arXiv:2205.00595 (v4),
https://arxiv.org/abs/2205.00595v4. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2205_00595.ComplexSubdivision
public import Mathlib.Analysis.Real.Sqrt

/-!
# Intrinsic Equilateral Flat Metric on $B_{147}$

This module constructs the intrinsic equilateral flat simplicial metric on the central torus
$B_{147} \subseteq |\mathrm{subdiv}(\mathbb{CP}^2_9)|$ (with all edges of length
$\sqrt{6 / 7}$), proved entirely under standard Lean axioms and purely in terms of the simplicial
complex structure of `B147` and `torus7`.

## Main declarations

* `FlatTorusIsometry.b147Vertex`: the $7$ vertices of `torus7` realized in `B147Set`.
* `FlatTorusIsometry.b147StepDist`: the equilateral Euclidean simplex step distance of edge length
  $\sqrt{6 / 7}$ on `B147Set`.
* `FlatTorusIsometry.B147SameSimplex`: predicate expressing that two points of `B147Set` lie in a
  common simplex of `B147`.
* `FlatTorusIsometry.B147SimplexChain`, `FlatTorusIsometry.b147FlatDist`: piecewise-simplicial
  chain metric on `B147Set`.
* `FlatTorusIsometry.instMetricSpaceB147Set`, `FlatTorusIsometry.dist_b147Set_eq`: metric space
  instance on `B147Set` whose induced topology coincides with the realization subspace topology.

## Source correspondence

* `CP2paper.tex` (`arXiv:2205.00595v4`), Section 5–6
  (lines 569–575).
-/

public section

namespace Papers.arxiv_2205_00595.FlatTorusIsometry

open Metric Set Function Topology TauCeti
open Papers.arxiv_2205_00595.CP2Nine

noncomputable section

/-! ### 1. Vertices and Equilateral Simplex Step Distance -/

/-- The `k`-th vertex of `torus7` realized inside `B147Set`. -/
@[expose] def b147Vertex (k : Fin 7) : B147Set :=
  torus7RealizationHomeomorphB147 (AbstractSimplicialComplex.vertex torus7 k)

/-- Pulling back `b147Vertex k` along `torus7RealizationHomeomorphB147` yields the `k`-th vertex of
`torus7`. -/
@[simp] theorem torus7RealizationHomeomorphB147_symm_b147Vertex (k : Fin 7) :
    torus7RealizationHomeomorphB147.symm (b147Vertex k) =
      AbstractSimplicialComplex.vertex torus7 k :=
  torus7RealizationHomeomorphB147.symm_apply_apply _

/-- Barycentric coordinate formula for `b147Vertex k`. -/
theorem b147Vertex_val (k : Fin 7) :
    (b147Vertex k).1.1 = Finsupp.single (b147VertexEmbed k) 1 := by
  rw [b147Vertex, torus7RealizationHomeomorphB147_apply, AbstractSimplicialComplex.vertex_val,
    Finsupp.mapDomain_single]

/-- Support of `b147Vertex k`. -/
theorem support_b147Vertex (k : Fin 7) :
    (b147Vertex k).1.1.support = {b147VertexEmbed k} := by
  rw [b147Vertex_val, Finsupp.support_single]
  simp

/-- Equilateral Euclidean step distance of edge length `√(6 / 7)` in barycentric coordinates on
`B147Set`. -/
@[expose] noncomputable def b147StepDist (x y : B147Set) : ℝ :=
  Real.sqrt ((3 / 7 : ℝ) * ∑ v : CP2SubdivVertex, (x.1.1 v - y.1.1 v) ^ 2)

/-- Definitional formula for `b147StepDist`. -/
theorem b147StepDist_def (x y : B147Set) :
    b147StepDist x y =
      Real.sqrt ((3 / 7 : ℝ) * ∑ v : CP2SubdivVertex, (x.1.1 v - y.1.1 v) ^ 2) :=
  rfl

/-- `b147StepDist` is nonnegative. -/
theorem b147StepDist_nonneg (x y : B147Set) : 0 ≤ b147StepDist x y :=
  Real.sqrt_nonneg _

/-- `b147StepDist` vanishes on the diagonal. -/
@[simp] theorem b147StepDist_self (x : B147Set) : b147StepDist x x = 0 := by
  simp [b147StepDist]

/-- `b147StepDist` is symmetric. -/
theorem b147StepDist_comm (x y : B147Set) : b147StepDist x y = b147StepDist y x := by
  simp only [b147StepDist]
  congr 2
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [sub_sq_comm]

/-- Triangle inequality for `b147StepDist`. -/
theorem b147StepDist_triangle (x y z : B147Set) :
    b147StepDist x z ≤ b147StepDist x y + b147StepDist y z := by
  let a : CP2SubdivVertex → ℝ := fun v => x.1.1 v - y.1.1 v
  let b : CP2SubdivVertex → ℝ := fun v => y.1.1 v - z.1.1 v
  let A : ℝ := ∑ v : CP2SubdivVertex, a v ^ 2
  let B : ℝ := ∑ v : CP2SubdivVertex, b v ^ 2
  let C : ℝ := ∑ v : CP2SubdivVertex, (a v + b v) ^ 2
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs : (∑ v : CP2SubdivVertex, a v * b v) ^ 2 ≤ A * B :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  have hprod : ∑ v : CP2SubdivVertex, a v * b v ≤ Real.sqrt A * Real.sqrt B := by
    rw [← Real.sqrt_mul hA]
    exact Real.le_sqrt_of_sq_le hcs
  have hC_eq : C = A + B + 2 * ∑ v : CP2SubdivVertex, a v * b v := by
    simp only [C, A, B]
    have hexp : ∀ v : CP2SubdivVertex,
        (a v + b v) ^ 2 = a v ^ 2 + b v ^ 2 + 2 * (a v * b v) := fun v => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.mul_sum]
  have hC_le : Real.sqrt C ≤ Real.sqrt A + Real.sqrt B := by
    refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
    calc C = A + B + 2 * ∑ v : CP2SubdivVertex, a v * b v := hC_eq
      _ ≤ A + B + 2 * (Real.sqrt A * Real.sqrt B) := by linarith
      _ = (Real.sqrt A + Real.sqrt B) ^ 2 := by
        rw [add_sq, Real.sq_sqrt hA, Real.sq_sqrt hB]; ring
  have hxz : ∑ v : CP2SubdivVertex, (x.1.1 v - z.1.1 v) ^ 2 = C := by
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [a, b, sub_add_sub_cancel]
  rw [b147StepDist_def, b147StepDist_def, b147StepDist_def, hxz,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3 / 7),
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3 / 7),
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3 / 7), ← mul_add]
  exact mul_le_mul_of_nonneg_left hC_le (Real.sqrt_nonneg _)

/-- Coordinatewise difference bound in terms of `b147StepDist`. -/
theorem abs_sub_le_b147StepDist (x y : B147Set) (v : CP2SubdivVertex) :
    |x.1.1 v - y.1.1 v| ≤ Real.sqrt (7 / 3) * b147StepDist x y := by
  rw [b147StepDist, ← Real.sqrt_mul (by norm_num), ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  have hle : (x.1.1 v - y.1.1 v) ^ 2 ≤
      ∑ w : CP2SubdivVertex, (x.1.1 w - y.1.1 w) ^ 2 :=
    Finset.single_le_sum (f := fun w => (x.1.1 w - y.1.1 w) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ v)
  linarith

private lemma b147_coord_eq_torus7 (x : B147Set) (k : Fin 7) :
    x.1.1 (b147VertexEmbed k) = (torus7RealizationHomeomorphB147.symm x).1 k := by
  have hx := torus7RealizationHomeomorphB147_apply (torus7RealizationHomeomorphB147.symm x)
  rw [Homeomorph.apply_symm_apply] at hx
  rw [hx, Finsupp.mapDomain_apply_of_injective b147VertexEmbed.injective]

private lemma b147_coord_eq_zero_of_not_mem (x : B147Set) {v : CP2SubdivVertex}
    (hv : v ∉ Set.range b147VertexEmbed) : x.1.1 v = 0 := by
  have hx := torus7RealizationHomeomorphB147_apply (torus7RealizationHomeomorphB147.symm x)
  rw [Homeomorph.apply_symm_apply] at hx
  rw [hx, Finsupp.mapDomain_of_notMem_range _ _ hv]

/-- Squared Euclidean coordinate difference on `B147Set` equals the corresponding `torus7`
coordinate sum. -/
theorem b147SumSq_eq_torus7 (x y : B147Set) :
    ∑ v : CP2SubdivVertex, (x.1.1 v - y.1.1 v) ^ 2 =
      ∑ k : Fin 7,
        ((torus7RealizationHomeomorphB147.symm x).1 k -
          (torus7RealizationHomeomorphB147.symm y).1 k) ^ 2 := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image b147VertexEmbed))]
  · rw [Finset.sum_image (fun a _ b _ h => b147VertexEmbed.injective h)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [b147_coord_eq_torus7, b147_coord_eq_torus7]
  · intro v _ hv
    have hvr : v ∉ Set.range b147VertexEmbed := fun ⟨k, hk⟩ =>
      hv (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
    rw [b147_coord_eq_zero_of_not_mem x hvr, b147_coord_eq_zero_of_not_mem y hvr]
    simp

/-- Expression for `b147StepDist` in `torus7` barycentric coordinates. -/
theorem b147StepDist_eq_torus7 (x y : B147Set) :
    b147StepDist x y =
      Real.sqrt ((3 / 7 : ℝ) * ∑ k : Fin 7,
        ((torus7RealizationHomeomorphB147.symm x).1 k -
          (torus7RealizationHomeomorphB147.symm y).1 k) ^ 2) := by
  rw [b147StepDist_def, b147SumSq_eq_torus7]

/-- Distinct vertices of `B147Set` have step distance `√(6 / 7)`. -/
theorem b147StepDist_b147Vertex_ne {u v : Fin 7} (huv : u ≠ v) :
    b147StepDist (b147Vertex u) (b147Vertex v) = Real.sqrt (6 / 7) := by
  rw [b147StepDist_eq_torus7, torus7RealizationHomeomorphB147_symm_b147Vertex,
    torus7RealizationHomeomorphB147_symm_b147Vertex]
  have hsum : ∑ k : Fin 7,
      ((AbstractSimplicialComplex.vertex torus7 u).1 k -
        (AbstractSimplicialComplex.vertex torus7 v).1 k) ^ 2 = 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset (Fin 7)))]
    · rw [Finset.sum_pair huv]
      simp [AbstractSimplicialComplex.vertex_val, huv, huv.symm]
      norm_num
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [AbstractSimplicialComplex.vertex_val, Ne.symm hk.1, Ne.symm hk.2]
  rw [hsum]
  norm_num

/-! ### 2. Same-Simplex Predicate and Simplex Chains -/

/-- Predicate asserting that two points of `B147Set` lie in a common simplex of `B147`. -/
@[expose] def B147SameSimplex (x y : B147Set) : Prop :=
  ∃ σ ∈ B147, (x.1.1.support : Set CP2SubdivVertex) ⊆ σ ∧
    (y.1.1.support : Set CP2SubdivVertex) ⊆ σ

/-- Definitional characterization of `B147SameSimplex`. -/
theorem b147SameSimplex_def (x y : B147Set) :
    B147SameSimplex x y ↔ ∃ σ ∈ B147, (x.1.1.support : Set CP2SubdivVertex) ⊆ σ ∧
      (y.1.1.support : Set CP2SubdivVertex) ⊆ σ :=
  Iff.rfl

/-- Reflexivity of `B147SameSimplex`. -/
theorem b147SameSimplex_refl (x : B147Set) : B147SameSimplex x x :=
  ⟨x.1.1.support, (mem_B147Set_iff).mp x.2, Subset.rfl, Subset.rfl⟩

/-- Symmetry of `B147SameSimplex`. -/
theorem b147SameSimplex_symm {x y : B147Set} (h : B147SameSimplex x y) : B147SameSimplex y x :=
  let ⟨σ, hσ, hx, hy⟩ := h
  ⟨σ, hσ, hy, hx⟩

private lemma support_torus7RealizationHomeomorphB147
    (x' : AbstractSimplicialComplex.Realization torus7) :
    (torus7RealizationHomeomorphB147 x').1.1.support =
      x'.1.support.image b147VertexEmbed := by
  rw [torus7RealizationHomeomorphB147_apply,
    Finsupp.mapDomain_support_of_injective b147VertexEmbed.injective]

/-- Points in `torus7` whose supports lie in a common face of `torus7` map to points in a common
simplex of `B147`. -/
theorem b147SameSimplex_of_torus7_subset
    {x' y' : AbstractSimplicialComplex.Realization torus7}
    {σ : Finset (Fin 7)} (hσ : σ ∈ torus7)
    (hx : x'.1.support ⊆ σ) (hy : y'.1.support ⊆ σ) :
    B147SameSimplex (torus7RealizationHomeomorphB147 x')
      (torus7RealizationHomeomorphB147 y') := by
  refine ⟨σ.image b147VertexEmbed, ?_, ?_, ?_⟩
  · rw [← torus7_map_eq_B147, PreAbstractSimplicialComplex.mem_map_iff]
    exact ⟨σ, hσ, rfl⟩
  · rw [Finset.coe_subset, support_torus7RealizationHomeomorphB147]
    exact Finset.image_subset_image hx
  · rw [Finset.coe_subset, support_torus7RealizationHomeomorphB147]
    exact Finset.image_subset_image hy

/-- Characterization of `B147SameSimplex` in terms of `torus7` faces. -/
theorem b147SameSimplex_iff_torus7 (x y : B147Set) :
    B147SameSimplex x y ↔
      ((torus7RealizationHomeomorphB147.symm x).1.support ∪
        (torus7RealizationHomeomorphB147.symm y).1.support) ∈ torus7 := by
  let x' := torus7RealizationHomeomorphB147.symm x
  let y' := torus7RealizationHomeomorphB147.symm y
  constructor
  · rintro ⟨τ, hτ, hxτ, hyτ⟩
    rw [← torus7_map_eq_B147, PreAbstractSimplicialComplex.mem_map_iff] at hτ
    obtain ⟨σ, hσ, rfl⟩ := hτ
    have hx_sub : x'.1.support ⊆ σ := by
      rw [← Finset.image_subset_image_iff b147VertexEmbed.injective,
        ← support_torus7RealizationHomeomorphB147]
      dsimp only [x']
      rw [Homeomorph.apply_symm_apply]
      exact Finset.coe_subset.mp hxτ
    have hy_sub : y'.1.support ⊆ σ := by
      rw [← Finset.image_subset_image_iff b147VertexEmbed.injective,
        ← support_torus7RealizationHomeomorphB147]
      dsimp only [y']
      rw [Homeomorph.apply_symm_apply]
      exact Finset.coe_subset.mp hyτ
    have hne : (x'.1.support ∪ y'.1.support).Nonempty := by
      have hxm : x'.1.support ∈ torus7 := AbstractSimplicialComplex.support_mem torus7 x'
      exact Finset.Nonempty.mono Finset.subset_union_left
        (torus7.isRelLowerSet_faces.prop_of_mem hxm)
    exact torus7.isRelLowerSet_faces.mem_of_le hσ (Finset.union_subset hx_sub hy_sub) hne
  · intro hmem
    have h := b147SameSimplex_of_torus7_subset hmem
      Finset.subset_union_left Finset.subset_union_right
    rwa [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply] at h

/-- A point of `B147Set` shares a simplex with any vertex in its `torus7` support. -/
theorem b147SameSimplex_vertex_of_mem_support {x : B147Set} {k : Fin 7}
    (hk : k ∈ (torus7RealizationHomeomorphB147.symm x).1.support) :
    B147SameSimplex x (b147Vertex k) := by
  rw [b147SameSimplex_iff_torus7, torus7RealizationHomeomorphB147_symm_b147Vertex,
    AbstractSimplicialComplex.support_vertex, Finset.union_singleton, Finset.insert_eq_of_mem hk]
  exact AbstractSimplicialComplex.support_mem torus7 _

/-- Every pair of vertices of `B147Set` shares a simplex of `B147`. -/
theorem b147SameSimplex_b147Vertex (u v : Fin 7) :
    B147SameSimplex (b147Vertex u) (b147Vertex v) := by
  have huv : ({u, v} : Finset (Fin 7)) ∈ torus7 := by
    rw [mem_torus7_iff]
    refine ⟨Finset.insert_nonempty _ _, ?_⟩
    revert u v
    decide
  refine b147SameSimplex_of_torus7_subset huv ?_ ?_ <;>
    rw [AbstractSimplicialComplex.support_vertex, Finset.singleton_subset_iff] <;> simp

/-- Finite piecewise-simplicial chains in `B147Set` whose consecutive steps lie in common
simplices of `B147`. -/
inductive B147SimplexChain : B147Set → B147Set → Type where
  | nil {x : B147Set} : B147SimplexChain x x
  | cons {x y z : B147Set} (h : B147SameSimplex x y) (c : B147SimplexChain y z) :
      B147SimplexChain x z

/-- Total length of a `B147SimplexChain` with respect to `b147StepDist`. -/
@[expose] noncomputable def B147SimplexChain.length {x y : B147Set} : B147SimplexChain x y → ℝ
  | .nil => 0
  | .cons (x := a) (y := b) _ c => b147StepDist a b + c.length

/-- Length of an empty chain is `0`. -/
@[simp] theorem B147SimplexChain.length_nil (x : B147Set) :
    (B147SimplexChain.nil (x := x)).length = 0 := rfl

/-- Length of a `cons` chain is the step length plus the tail length. -/
@[simp] theorem B147SimplexChain.length_cons {x y z : B147Set}
    (h : B147SameSimplex x y) (c : B147SimplexChain y z) :
    (B147SimplexChain.cons h c).length = b147StepDist x y + c.length := rfl

/-- Chain length is nonnegative. -/
theorem B147SimplexChain.length_nonneg {x y : B147Set} (c : B147SimplexChain x y) :
    0 ≤ c.length := by
  induction c with
  | nil => simp
  | cons _ _ ih => exact add_nonneg (b147StepDist_nonneg _ _) ih

/-- Concatenation of two `B147SimplexChain`s. -/
def B147SimplexChain.append {x y z : B147Set} :
    B147SimplexChain x y → B147SimplexChain y z → B147SimplexChain x z
  | .nil, c₂ => c₂
  | .cons h c₁, c₂ => .cons h (c₁.append c₂)

/-- Concatenation adds chain lengths. -/
theorem B147SimplexChain.length_append {x y z : B147Set}
    (c₁ : B147SimplexChain x y) (c₂ : B147SimplexChain y z) :
    (c₁.append c₂).length = c₁.length + c₂.length := by
  induction c₁ with
  | nil => simp [append]
  | cons h c₁ ih => simp [append, ih, add_assoc]

/-- Reversal of a `B147SimplexChain`. -/
def B147SimplexChain.reverse {x y : B147Set} :
    B147SimplexChain x y → B147SimplexChain y x
  | .nil => .nil
  | .cons h c => c.reverse.append (.cons (b147SameSimplex_symm h) .nil)

/-- Reversal preserves chain length. -/
theorem B147SimplexChain.length_reverse {x y : B147Set} (c : B147SimplexChain x y) :
    c.reverse.length = c.length := by
  induction c with
  | nil => simp [reverse]
  | cons h c ih =>
    simp [reverse, length_append, ih, b147StepDist_comm, add_comm]

/-- Any two points of `B147Set` can be joined by a `B147SimplexChain`. -/
theorem B147SimplexChain.exists (x y : B147Set) : Nonempty (B147SimplexChain x y) := by
  have hxne : (torus7RealizationHomeomorphB147.symm x).1.support.Nonempty :=
    torus7.isRelLowerSet_faces.prop_of_mem (AbstractSimplicialComplex.support_mem torus7 _)
  have hyne : (torus7RealizationHomeomorphB147.symm y).1.support.Nonempty :=
    torus7.isRelLowerSet_faces.prop_of_mem (AbstractSimplicialComplex.support_mem torus7 _)
  obtain ⟨u, hu⟩ := hxne
  obtain ⟨v, hv⟩ := hyne
  exact ⟨.cons (b147SameSimplex_vertex_of_mem_support hu)
    (.cons (b147SameSimplex_b147Vertex u v)
      (.cons (b147SameSimplex_symm (b147SameSimplex_vertex_of_mem_support hv)) .nil))⟩

/-! ### 3. Intrinsic Flat Simplicial Metric on `B147Set` -/

/-- Intrinsic equilateral flat simplicial distance on `B147Set` as the infimum of chain
lengths. -/
@[expose] noncomputable def b147FlatDist (x y : B147Set) : ℝ :=
  sInf {r : ℝ | ∃ c : B147SimplexChain x y, c.length = r}

/-- Definitional formula for `b147FlatDist`. -/
theorem b147FlatDist_def (x y : B147Set) :
    b147FlatDist x y = sInf {r : ℝ | ∃ c : B147SimplexChain x y, c.length = r} :=
  rfl

/-- Every `B147SimplexChain` length bounds `b147FlatDist` from above. -/
theorem b147FlatDist_le_length {x y : B147Set} (c : B147SimplexChain x y) :
    b147FlatDist x y ≤ c.length :=
  csInf_le ⟨0, fun _ ⟨_, hc⟩ => hc ▸ B147SimplexChain.length_nonneg _⟩ ⟨c, rfl⟩

/-- On a single simplex of `B147`, `b147FlatDist` is bounded above by `b147StepDist`. -/
theorem b147FlatDist_le_stepDist {x y : B147Set} (h : B147SameSimplex x y) :
    b147FlatDist x y ≤ b147StepDist x y := by
  have hlen := b147FlatDist_le_length (.cons h .nil)
  rwa [B147SimplexChain.length_cons, B147SimplexChain.length_nil, add_zero] at hlen

/-- Lower bound criterion for `b147FlatDist` over all chains. -/
theorem le_b147FlatDist_of_forall {x y : B147Set} {r : ℝ}
    (h : ∀ c : B147SimplexChain x y, r ≤ c.length) :
    r ≤ b147FlatDist x y := by
  obtain ⟨c₀⟩ := B147SimplexChain.exists x y
  exact le_csInf ⟨c₀.length, c₀, rfl⟩ fun _ ⟨c, hc⟩ => hc ▸ h c

/-- `b147FlatDist` is nonnegative. -/
theorem b147FlatDist_nonneg (x y : B147Set) : 0 ≤ b147FlatDist x y :=
  le_b147FlatDist_of_forall fun c => c.length_nonneg

/-- `b147FlatDist` vanishes on the diagonal. -/
@[simp] theorem b147FlatDist_self (x : B147Set) : b147FlatDist x x = 0 :=
  le_antisymm (b147FlatDist_le_length (.nil (x := x))) (b147FlatDist_nonneg x x)

/-- `b147FlatDist` is symmetric. -/
theorem b147FlatDist_comm (x y : B147Set) : b147FlatDist x y = b147FlatDist y x :=
  le_antisymm
    (le_b147FlatDist_of_forall fun c =>
      (b147FlatDist_le_length c.reverse).trans_eq c.length_reverse)
    (le_b147FlatDist_of_forall fun c =>
      (b147FlatDist_le_length c.reverse).trans_eq c.length_reverse)

/-- Triangle inequality for `b147FlatDist`. -/
theorem b147FlatDist_triangle (x y z : B147Set) :
    b147FlatDist x z ≤ b147FlatDist x y + b147FlatDist y z := by
  have hsub : ∀ c₂ : B147SimplexChain y z, b147FlatDist x z - c₂.length ≤ b147FlatDist x y :=
    fun c₂ => le_b147FlatDist_of_forall fun c₁ => by
      have h := b147FlatDist_le_length (c₁.append c₂)
      rw [B147SimplexChain.length_append] at h
      linarith
  have hsub' : b147FlatDist x z - b147FlatDist x y ≤ b147FlatDist y z :=
    le_b147FlatDist_of_forall fun c₂ => by linarith [hsub c₂]
  linarith

/-- The step distance is always bounded above by the flat chain distance. -/
theorem b147StepDist_le_b147FlatDist (x y : B147Set) :
    b147StepDist x y ≤ b147FlatDist x y := by
  refine le_b147FlatDist_of_forall fun c => ?_
  induction c with
  | nil => simp
  | cons h c ih =>
    rw [B147SimplexChain.length_cons]
    exact (b147StepDist_triangle _ _ _).trans (add_le_add le_rfl ih)

/-- Coordinatewise difference bound in terms of `b147FlatDist`. -/
theorem abs_sub_le_b147FlatDist (x y : B147Set) (v : CP2SubdivVertex) :
    |x.1.1 v - y.1.1 v| ≤ Real.sqrt (7 / 3) * b147FlatDist x y :=
  (abs_sub_le_b147StepDist x y v).trans
    (mul_le_mul_of_nonneg_left (b147StepDist_le_b147FlatDist x y) (Real.sqrt_nonneg _))

/-- Positive definiteness of `b147FlatDist`. -/
theorem b147FlatDist_eq_zero_iff {x y : B147Set} : b147FlatDist x y = 0 ↔ x = y := by
  refine ⟨fun h => ?_, fun h => h ▸ b147FlatDist_self x⟩
  apply Subtype.ext; apply Subtype.ext; ext v
  have habs := abs_sub_le_b147FlatDist x y v
  rw [h, mul_zero] at habs
  exact sub_eq_zero.mp (abs_nonpos_iff.mp habs)

/-! ### 4. Topology Coincidence and `MetricSpace` Instance on `B147Set` -/

/-- Unbundled intrinsic flat metric space structure on `B147Set` prior to topology alignment. -/
@[instance_reducible, expose] noncomputable def b147FlatMetric : MetricSpace B147Set where
  dist := b147FlatDist
  dist_self := b147FlatDist_self
  dist_comm := b147FlatDist_comm
  dist_triangle := b147FlatDist_triangle
  eq_of_dist_eq_zero h := b147FlatDist_eq_zero_iff.mp h

private lemma continuous_to_metric {β α : Type*} [TopologicalSpace β] [MetricSpace α]
    {f : β → α} (hf : ∀ a : β, ∀ ε > 0, ∀ᶠ x in 𝓝 a, dist (f x) (f a) < ε) :
    Continuous f :=
  Metric.continuous_iff'.mpr hf

private lemma t2Space_of_metricSpace {α : Type*} [MetricSpace α] : T2Space α :=
  inferInstance

private lemma topology_eq_of_continuous_id {α : Type*}
    (t₁ t₂ : TopologicalSpace α)
    (hc : @CompactSpace α t₁) (ht2 : @T2Space α t₂)
    (hid : @Continuous α α t₁ t₂ id) :
    t₁ = t₂ := by
  let h : @Homeomorph α α t₁ t₂ :=
    @Continuous.homeoOfEquivCompactToT2 (X := α) (Y := α) t₁ t₂ hc ht2 (Equiv.refl α) hid
  refine TopologicalSpace.ext_iff.mpr fun s => ?_
  have his := @Homeomorph.isOpen_preimage (X := α) (Y := α) t₁ t₂ h s
  have hpre : h ⁻¹' s = s := by ext x; rfl
  rwa [hpre] at his

private lemma continuous_id_of_comp {X Y : Type*} (tX : TopologicalSpace X)
    (tY₁ tY₂ : TopologicalSpace Y) {f : Y → X} {g : X → Y}
    (hf : @Continuous Y X tY₁ tX f) (hg : @Continuous X Y tX tY₂ g)
    (hfg : ∀ y, g (f y) = y) :
    @Continuous Y Y tY₁ tY₂ id := by
  refine (@continuous_def Y Y tY₁ tY₂ id).mpr fun s hs => ?_
  have h1 : @IsOpen X tX (g ⁻¹' s) := @IsOpen.preimage X Y tX tY₂ g hg s hs
  have h2 : @IsOpen Y tY₁ (f ⁻¹' (g ⁻¹' s)) := @IsOpen.preimage Y X tY₁ tX f hf _ h1
  have hpre : (id ⁻¹' s : Set Y) = f ⁻¹' (g ⁻¹' s) := by
    ext y; simp [hfg y]
  exact hpre ▸ h2

private lemma continuous_torus7_to_b147FlatMetric :
    @Continuous (AbstractSimplicialComplex.Realization torus7) B147Set inferInstance
      b147FlatMetric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      torus7RealizationHomeomorphB147 := by
  let tFlat : TopologicalSpace B147Set :=
    b147FlatMetric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  refine (@AbstractSimplicialComplex.continuous_iff_faceInclusion _ torus7 B147Set tFlat
    torus7RealizationHomeomorphB147).mpr fun σ => ?_
  let g : AbstractSimplicialComplex.StandardSimplex σ.1 → B147Set :=
    ⇑torus7RealizationHomeomorphB147 ∘ AbstractSimplicialComplex.faceInclusion torus7 σ
  refine @continuous_to_metric (AbstractSimplicialComplex.StandardSimplex σ.1) B147Set
    inferInstance b147FlatMetric g fun x₀ ε hε => ?_
  let ψ : AbstractSimplicialComplex.StandardSimplex σ.1 → ℝ := fun y =>
    Real.sqrt ((3 / 7 : ℝ) * ∑ k : Fin 7, (x₀.1 k - y.1 k) ^ 2)
  have hψ_cont : Continuous ψ := by
    refine Real.continuous_sqrt.comp (continuous_const.mul (continuous_finsetSum _ fun k _ => ?_))
    have hcoe : Continuous (fun y : AbstractSimplicialComplex.StandardSimplex σ.1 =>
        (y.1 : Fin 7 → ℝ)) :=
      continuous_induced_dom
    have hk : Continuous (fun y : AbstractSimplicialComplex.StandardSimplex σ.1 => y.1 k) :=
      (continuous_apply k).comp hcoe
    exact (continuous_const.sub hk).pow 2
  have hψ0 : ψ x₀ = 0 := by simp [ψ]
  have hnhds : ψ ⁻¹' Set.Iio ε ∈ 𝓝 x₀ :=
    (isOpen_Iio.preimage hψ_cont).mem_nhds (by simp [hψ0, hε])
  filter_upwards [hnhds] with y hy
  have hsame : B147SameSimplex (g y) (g x₀) := by
    refine b147SameSimplex_of_torus7_subset σ.2 ?_ ?_
    · rw [AbstractSimplicialComplex.faceInclusion_val]
      exact AbstractSimplicialComplex.StandardSimplex.support_subset y
    · rw [AbstractSimplicialComplex.faceInclusion_val]
      exact AbstractSimplicialComplex.StandardSimplex.support_subset x₀
  have hdist_le : @dist B147Set b147FlatMetric.toDist (g y) (g x₀) ≤ b147StepDist (g y) (g x₀) :=
    b147FlatDist_le_stepDist hsame
  have hstep_eq : b147StepDist (g y) (g x₀) = ψ y := by
    rw [b147StepDist_comm, b147StepDist_eq_torus7]
    simp only [g, comp_apply, Homeomorph.symm_apply_apply,
      AbstractSimplicialComplex.faceInclusion_val, ψ]
  exact (hdist_le.trans_eq hstep_eq).trans_lt hy

private lemma continuous_id_to_b147FlatMetric :
    @Continuous B147Set B147Set inferInstance
      b147FlatMetric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace id :=
  continuous_id_of_comp inferInstance inferInstance
    b147FlatMetric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    torus7RealizationHomeomorphB147.symm.continuous
    continuous_torus7_to_b147FlatMetric
    fun y => torus7RealizationHomeomorphB147.apply_symm_apply y

/-- The subspace topology on `B147Set` coincides with the flat metric topology. -/
theorem b147Set_topology_eq :
    (inferInstance : TopologicalSpace B147Set) =
      b147FlatMetric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace :=
  topology_eq_of_continuous_id
    (inferInstance : TopologicalSpace B147Set)
    b147FlatMetric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    torus7RealizationHomeomorphB147.compactSpace
    (@t2Space_of_metricSpace B147Set b147FlatMetric)
    continuous_id_to_b147FlatMetric

/-- Intrinsic equilateral flat simplicial metric on `B147Set` (edge length `√(6 / 7)`). -/
instance instMetricSpaceB147Set : MetricSpace B147Set :=
  MetricSpace.replaceTopology b147FlatMetric b147Set_topology_eq

/-- Definitional identification of `dist` on `B147Set` with `b147FlatDist`. -/
theorem dist_b147Set_eq (x y : B147Set) : dist x y = b147FlatDist x y := rfl

/-! ### 5. Non-Vacuity and Edge-Length Witnesses -/

/-- Distinct vertices of `B147Set` have intrinsic flat distance exactly `√(6 / 7)`. -/
theorem dist_b147Vertex_ne {u v : Fin 7} (huv : u ≠ v) :
    dist (b147Vertex u) (b147Vertex v) = Real.sqrt (6 / 7) := by
  rw [dist_b147Set_eq]
  refine le_antisymm ?_ ?_
  · exact (b147FlatDist_le_stepDist (b147SameSimplex_b147Vertex u v)).trans_eq
      (b147StepDist_b147Vertex_ne huv)
  · exact (b147StepDist_b147Vertex_ne huv).symm.trans_le
      (b147StepDist_le_b147FlatDist (b147Vertex u) (b147Vertex v))

/-- Any two vertices of `B147Set` are at intrinsic flat distance at most `√(6 / 7)`. -/
theorem dist_b147Vertex_le (u v : Fin 7) :
    dist (b147Vertex u) (b147Vertex v) ≤ Real.sqrt (6 / 7) := by
  by_cases huv : u = v
  · subst huv; rw [dist_self]; exact Real.sqrt_nonneg _
  · exact (dist_b147Vertex_ne huv).le

/-- Vertices `0` and `1` of `B147Set` are distinct. -/
theorem b147Vertex_zero_ne_one : b147Vertex 0 ≠ b147Vertex 1 := by
  intro h
  have hinj := torus7RealizationHomeomorphB147.injective h
  have hv := AbstractSimplicialComplex.vertex_injective torus7 hinj
  exact (by decide : (0 : Fin 7) ≠ 1) hv

/-- Vertices `0` and `1` of `B147Set` have strictly positive flat distance. -/
theorem dist_b147Vertex_zero_one_pos : 0 < dist (b147Vertex 0) (b147Vertex 1) := by
  rw [dist_b147Vertex_ne (by decide : (0 : Fin 7) ≠ 1)]
  exact Real.sqrt_pos.mpr (by norm_num)

example : b147Vertex 0 ≠ b147Vertex 1 ∧ 0 < dist (b147Vertex 0) (b147Vertex 1) ∧
    ∀ u v : Fin 7, dist (b147Vertex u) (b147Vertex v) ≤ Real.sqrt (6 / 7) :=
  ⟨b147Vertex_zero_ne_one, dist_b147Vertex_zero_one_pos, dist_b147Vertex_le⟩

end

end Papers.arxiv_2205_00595.FlatTorusIsometry
