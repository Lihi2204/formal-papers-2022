module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lei Zhang, Yaoping Hou, "Nodal domain theorems of signed hypergraphs", arXiv:2207.02664 (v1),
https://arxiv.org/abs/2207.02664. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.Combinatorics.Hypergraph.Component
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Signed Hypergraphs, Normalized Laplacians, and Courant–Fischer Min–Max Principle

This module formalizes finite simple signed hypergraphs `SignedHypergraph V` over a vertex type `V`,
bridging canonically to Mathlib's `Hypergraph V` and `PaperLib.Combinatorics.Hypergraph`. It
defines hyperedge signs, vertex degrees, the signed adjacency matrix `adjMatrix`, the degree matrix
`degMatrix`, the degree-weighted inner product `weightedInner`, the normalized Laplacian
`normLaplacian = I - D⁻¹ A`, the symmetrized normalized Laplacian `symmNormLaplacian`, the
Jost–Mulas normalized Laplacian `jostMulasLaplacian`, induced subhypergraphs, and weak vertex
deletion. It proves self-adjointness and similarity of `normLaplacian` with `symmNormLaplacian`,
ascending eigenvalues with a `weightedInner`-orthonormal eigenbasis, the Courant–Fischer variational
bounds and equality-characterization of eigenvectors, agreement of `jostMulasLaplacian` and
`normLaplacian` on `2`-uniform signed hypergraphs, and an explicit `3`-edge witness separating them
in higher rank.

## Main declarations

- `SignedHypergraph`, `SignedHypergraph.toHypergraph`, `SignedHypergraph.edgeSign`,
  `SignedHypergraph.degree`, `SignedHypergraph.IsConnected`, `SignedHypergraph.componentCount`,
  `SignedHypergraph.induceEdges`, `SignedHypergraph.induceHypergraph`: finite simple signed
  hypergraph carrier, Mathlib `Hypergraph` bridge, edge signs, degrees, connectivity, and induced
  subhypergraphs.
- `SignedHypergraph.adjMatrix`, `SignedHypergraph.degMatrix`, `SignedHypergraph.weightedInner`,
  `SignedHypergraph.normLaplacian`, `SignedHypergraph.symmNormLaplacian`,
  `SignedHypergraph.jostMulasLaplacian`: signed adjacency, degree, weighted inner product, and both
  normalized Laplacians.
- `SignedHypergraph.scaleToSymm`, `SignedHypergraph.scaleFromSymm`,
  `SignedHypergraph.weightedInner_normLaplacian_symm`, `SignedHypergraph.eigenvalues`,
  `SignedHypergraph.eigenvalues_mono`, `SignedHypergraph.exists_orthonormal_eigenbasis`,
  `SignedHypergraph.courantFischer_le_of_orthog`,
  `SignedHypergraph.isEigenvector_of_courantFischer_eq`: degree-scaling similarity, ascending
  eigenvalues, and the Courant–Fischer variational characterization for `normLaplacian`.
- `SignedHypergraph.jostMulasLaplacian_eq_normLaplacian_of_twoUniform`,
  `SignedHypergraph.singleThreeEdgePos`,
  `SignedHypergraph.singleThreeEdgePos_jostMulas_ne_normLaplacian`: agreement on `2`-uniform signed
  graphs and separation on a `3`-edge.

## Source correspondence

- `111.tex` (`arXiv:2207.02664v1`):
  - Definition 2.3: `SignedHypergraph.induceEdges`,
    `SignedHypergraph.induceHypergraph`.
  - Definition 2.1: `SignedHypergraph`, `SignedHypergraph.edgeSign`.
  - Definition 2.2: `SignedHypergraph.IsConnected`,
    `SignedHypergraph.componentCount`.
  - Definition 2.4: `SignedHypergraph.adjMatrix`.
  - Definition 2.5: `SignedHypergraph.degMatrix`.
  - Definition 2.6: `SignedHypergraph.weightedInner`,
    `SignedHypergraph.jostMulasLaplacian`.
  - Remark 2.13: `SignedHypergraph.normLaplacian`,
    `SignedHypergraph.jostMulasLaplacian_eq_normLaplacian_of_twoUniform`,
    `SignedHypergraph.singleThreeEdgePos_jostMulas_ne_normLaplacian`.
  - Theorem 2.9: `SignedHypergraph.eigenvalues`,
    `SignedHypergraph.exists_orthonormal_eigenbasis`,
    `SignedHypergraph.courantFischer_le_of_orthog`,
    `SignedHypergraph.isEigenvector_of_courantFischer_eq`.
  - Definition 5.5: `SignedHypergraph.weakDeleteEdges`.

## Formalization Notes

Remark 2.13 asserts that the Jost–Mulas normalized Laplacian of Definition 2.6 rewrites in matrix
form as `L = I - D⁻¹ A` with `A` from Definition 2.4; this identity holds for `2`-uniform signed
hypergraphs (`jostMulasLaplacian_eq_normLaplacian_of_twoUniform`) but fails already on a single
`3`-edge (`singleThreeEdgePos_jostMulas_ne_normLaplacian`). See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2207_02664

open scoped BigOperators Finset InnerProductSpace Matrix

/-- A finite simple *signed hypergraph* `Γ = (H, σ)` over a vertex type `V` consists of a finite
family `edges : Finset (Finset V)` of hyperedges together with a vertex–hyperedge incidence sign
`incidenceSign : V → Finset V → ℤ` taking values in `{+1, -1}` on incident pairs `(v, e)` and `0`
elsewhere. -/
@[ext]
structure SignedHypergraph (V : Type*) where
  /-- The finite family of hyperedges. -/
  edges : Finset (Finset V)
  /-- The vertex–hyperedge incidence sign `σ(v, e) ∈ {+1, -1}` for `e ∈ edges`, `v ∈ e`, and `0`
  otherwise. -/
  incidenceSign : V → Finset V → ℤ
  /-- Every incident pair `(v, e)` carries sign `+1` or `-1`. -/
  incidenceSign_mem : ∀ ⦃e⦄, e ∈ edges → ∀ ⦃v⦄, v ∈ e →
    incidenceSign v e = 1 ∨ incidenceSign v e = -1
  /-- Off-incidence entries are normalized to `0`. -/
  incidenceSign_eq_zero_of_notMem : ∀ ⦃e v⦄, ¬ (e ∈ edges ∧ v ∈ e) → incidenceSign v e = 0

namespace SignedHypergraph

/-! ### 1. Hypergraph Bridge, Edge Signs, Degrees, and Subhypergraphs -/

section Basic

variable {V : Type*}

/-- The underlying Mathlib `Hypergraph V` of a signed hypergraph `Γ`, with full vertex set
`Set.univ` and coerced hyperedges. -/
def toHypergraph (Γ : SignedHypergraph V) : Hypergraph V where
  vertexSet := Set.univ
  edgeSet := {s | ∃ e ∈ Γ.edges, (e : Set V) = s}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

/-- Definitional unfolding of `SignedHypergraph.toHypergraph`. -/
lemma toHypergraph_def (Γ : SignedHypergraph V) :
    Γ.toHypergraph =
      { vertexSet := Set.univ
        edgeSet := {s | ∃ e ∈ Γ.edges, (e : Set V) = s}
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := rfl

@[simp, grind =]
theorem toHypergraph_vertexSet (Γ : SignedHypergraph V) :
    Γ.toHypergraph.vertexSet = Set.univ := rfl

@[simp, grind =]
theorem coe_mem_toHypergraph_edgeSet_iff (Γ : SignedHypergraph V) (e : Finset V) :
    (e : Set V) ∈ Γ.toHypergraph.edgeSet ↔ e ∈ Γ.edges :=
  ⟨fun ⟨_, hf, hfe⟩ ↦ Finset.coe_injective hfe ▸ hf, fun he ↦ ⟨e, he, rfl⟩⟩

/-- Adjacency in `Γ.toHypergraph` expressed directly in terms of `Γ.edges`. -/
theorem toHypergraph_adj_iff (Γ : SignedHypergraph V) {u v : V} :
    Γ.toHypergraph.Adj u v ↔ ∃ e ∈ Γ.edges, u ∈ e ∧ v ∈ e := by
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, hu, hv⟩
    exact ⟨e, he, hu, hv⟩
  · rintro ⟨e, he, hu, hv⟩
    exact ⟨(e : Set V), ⟨e, he, rfl⟩, hu, hv⟩

/-- A signed hypergraph `Γ` is *connected* if its underlying hypergraph `Γ.toHypergraph` is
connected. -/
def IsConnected (Γ : SignedHypergraph V) : Prop :=
  Γ.toHypergraph.IsConnected

/-- Definitional unfolding of `SignedHypergraph.IsConnected`. -/
lemma isConnected_def (Γ : SignedHypergraph V) :
    Γ.IsConnected ↔ Γ.toHypergraph.IsConnected := Iff.rfl

/-- The number of connected components of `Γ`. -/
noncomputable def componentCount (Γ : SignedHypergraph V) : ℕ :=
  Γ.toHypergraph.componentCount

/-- Definitional unfolding of `SignedHypergraph.componentCount`. -/
lemma componentCount_def (Γ : SignedHypergraph V) :
    Γ.componentCount = Γ.toHypergraph.componentCount := rfl

/-- The sign of a hyperedge `e`: `(-1)^{|e| - 1} ∏_{v ∈ e} σ(v, e)` for `e ∈ Γ.edges`, and `0`
otherwise. -/
def edgeSign (Γ : SignedHypergraph V) [DecidableEq V] (e : Finset V) : ℝ :=
  if e ∈ Γ.edges then (-1 : ℝ) ^ (e.card - 1) * ∏ v ∈ e, (Γ.incidenceSign v e : ℝ) else 0

/-- Definitional unfolding of `SignedHypergraph.edgeSign`. -/
lemma edgeSign_def (Γ : SignedHypergraph V) [DecidableEq V] (e : Finset V) :
    Γ.edgeSign e =
      if e ∈ Γ.edges then (-1 : ℝ) ^ (e.card - 1) * ∏ v ∈ e, (Γ.incidenceSign v e : ℝ) else 0 :=
  rfl

/-- Every hyperedge `e ∈ Γ.edges` has edge sign `+1` or `-1`. -/
theorem edgeSign_eq_one_or_neg_one (Γ : SignedHypergraph V) [DecidableEq V] {e : Finset V}
    (he : e ∈ Γ.edges) : Γ.edgeSign e = 1 ∨ Γ.edgeSign e = -1 := by
  have hprod : ∏ v ∈ e, (Γ.incidenceSign v e : ℝ) = 1 ∨
      ∏ v ∈ e, (Γ.incidenceSign v e : ℝ) = -1 := by
    have hmem : ∀ v ∈ e, (Γ.incidenceSign v e : ℝ) = 1 ∨ (Γ.incidenceSign v e : ℝ) = -1 := by
      intro v hv
      rcases Γ.incidenceSign_mem he hv with h | h <;> simp [h]
    suffices h : ∀ (s : Finset V), (∀ v ∈ s, (Γ.incidenceSign v e : ℝ) = 1 ∨
        (Γ.incidenceSign v e : ℝ) = -1) →
        ∏ v ∈ s, (Γ.incidenceSign v e : ℝ) = 1 ∨
          ∏ v ∈ s, (Γ.incidenceSign v e : ℝ) = -1 from h e hmem
    intro s hs
    induction s using Finset.induction_on with
    | empty => left; simp
    | @insert a t ha ih =>
      rw [Finset.prod_insert ha]
      have ha1 := hs a (Finset.mem_insert_self a t)
      have ht1 := ih (fun v hv ↦ hs v (Finset.mem_insert_of_mem hv))
      rcases ha1 with h1 | h1 <;> rcases ht1 with h2 | h2 <;> simp [h1, h2]
  simp only [edgeSign_def, he, ↓reduceIte]
  rcases neg_one_pow_eq_or ℝ (e.card - 1) with hpow | hpow <;>
    rcases hprod with hp | hp <;> simp [hpow, hp]

/-- Every hyperedge `e ∈ Γ.edges` has nonzero edge sign. -/
theorem edgeSign_ne_zero (Γ : SignedHypergraph V) [DecidableEq V] {e : Finset V}
    (he : e ∈ Γ.edges) : Γ.edgeSign e ≠ 0 := by
  rcases Γ.edgeSign_eq_one_or_neg_one he with h | h <;> simp [h]

/-- The square of `Γ.edgeSign e` is `1` for every `e ∈ Γ.edges`. -/
@[simp]
theorem edgeSign_sq (Γ : SignedHypergraph V) [DecidableEq V] {e : Finset V} (he : e ∈ Γ.edges) :
    (Γ.edgeSign e) ^ 2 = 1 := by
  rcases Γ.edgeSign_eq_one_or_neg_one he with h | h <;> simp [h]

/-- The product `Γ.edgeSign e * Γ.edgeSign e` is `1` for every `e ∈ Γ.edges`. -/
@[simp]
theorem edgeSign_mul_self (Γ : SignedHypergraph V) [DecidableEq V] {e : Finset V}
    (he : e ∈ Γ.edges) : Γ.edgeSign e * Γ.edgeSign e = 1 := by
  rw [← sq, Γ.edgeSign_sq he]

/-- On a `2`-element hyperedge `{u, v}` (`u ≠ v`), the edge sign equals `-σ(u, e) σ(v, e)`. -/
theorem edgeSign_pair (Γ : SignedHypergraph V) [DecidableEq V] {u v : V} (huv : u ≠ v)
    (he : ({u, v} : Finset V) ∈ Γ.edges) :
    Γ.edgeSign {u, v} = -((Γ.incidenceSign u {u, v} : ℝ) * (Γ.incidenceSign v {u, v} : ℝ)) := by
  simp only [edgeSign_def, he, ↓reduceIte, Finset.card_pair huv, Finset.prod_pair huv]
  norm_num

/-- For `e ∉ Γ.edges`, `Γ.edgeSign e = 0`. -/
@[simp]
theorem edgeSign_of_notMem (Γ : SignedHypergraph V) [DecidableEq V] {e : Finset V}
    (he : e ∉ Γ.edges) : Γ.edgeSign e = 0 := by
  simp [edgeSign_def, he]

/-- The degree of a vertex `v` in `Γ`: the number of hyperedges `e ∈ Γ.edges` containing `v`. -/
noncomputable def degree (Γ : SignedHypergraph V) (v : V) : ℕ := by
  classical
  exact (Γ.edges.filter (v ∈ ·)).card

/-- Definitional unfolding of `SignedHypergraph.degree`. -/
lemma degree_def (Γ : SignedHypergraph V) (v : V) :
    Γ.degree v = by classical exact (Γ.edges.filter (v ∈ ·)).card := rfl

/-- `Γ.degree v` agrees with `Γ.toHypergraph.degree v`. -/
theorem degree_eq_toHypergraph_degree (Γ : SignedHypergraph V) (v : V) :
    Γ.degree v = Γ.toHypergraph.degree v := by
  classical
  rw [degree_def, Hypergraph.degree_def, Hypergraph.incEdges_def]
  have heq : {s ∈ Γ.toHypergraph.edgeSet | v ∈ s} =
      ((↑) : Finset V → Set V) '' ((Γ.edges.filter (v ∈ ·) : Finset (Finset V)) :
        Set (Finset V)) := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_filter]
    constructor
    · rintro ⟨⟨e, he, rfl⟩, hv⟩
      exact ⟨e, ⟨he, hv⟩, rfl⟩
    · rintro ⟨e, ⟨he, hv⟩, rfl⟩
      exact ⟨⟨e, he, rfl⟩, hv⟩
  rw [heq, Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset]

/-- The induced hyperedge family on a subset `A ⊆ V` (Definition 2.3):
`E_A = { e ∩ A : e ∈ E, e ∩ A ≠ ∅ }`. -/
def induceEdges (Γ : SignedHypergraph V) [DecidableEq V] (A : Finset V) : Finset (Finset V) :=
  (Γ.edges.image (· ∩ A)).filter Finset.Nonempty

/-- Definitional unfolding of `SignedHypergraph.induceEdges`. -/
lemma induceEdges_def (Γ : SignedHypergraph V) [DecidableEq V] (A : Finset V) :
    Γ.induceEdges A = (Γ.edges.image (· ∩ A)).filter Finset.Nonempty := rfl

/-- The induced subhypergraph of `Γ.toHypergraph` on `A` (Definition 2.3), with vertex set `A`
and edge set `Γ.induceEdges A`. -/
def induceHypergraph (Γ : SignedHypergraph V) [DecidableEq V] (A : Finset V) : Hypergraph V where
  vertexSet := (A : Set V)
  edgeSet := {s | ∃ e ∈ Γ.induceEdges A, (e : Set V) = s}
  subset_vertexSet_of_mem_edgeSet' := by
    rintro _ ⟨_, he, rfl⟩ x hx
    rw [induceEdges_def, Finset.mem_filter, Finset.mem_image] at he
    obtain ⟨⟨f, -, rfl⟩, -⟩ := he
    exact (Finset.mem_inter.mp hx).2

/-- Definitional unfolding of `SignedHypergraph.induceHypergraph`. -/
lemma induceHypergraph_def (Γ : SignedHypergraph V) [DecidableEq V] (A : Finset V) :
    Γ.induceHypergraph A =
      { vertexSet := (A : Set V)
        edgeSet := {s | ∃ e ∈ Γ.induceEdges A, (e : Set V) = s}
        subset_vertexSet_of_mem_edgeSet' := by
          rintro _ ⟨_, he, rfl⟩ x hx
          rw [induceEdges_def, Finset.mem_filter, Finset.mem_image] at he
          obtain ⟨⟨f, -, rfl⟩, -⟩ := he
          exact (Finset.mem_inter.mp hx).2 } := rfl

/-- Weak vertex deletion (Definition 5.5): removes a vertex `v` from every hyperedge (allowing
empty hyperedges in the resulting family). -/
def weakDeleteEdges (Γ : SignedHypergraph V) [DecidableEq V] (v : V) : Finset (Finset V) :=
  Γ.edges.image (·.erase v)

/-- Definitional unfolding of `SignedHypergraph.weakDeleteEdges`. -/
lemma weakDeleteEdges_def (Γ : SignedHypergraph V) [DecidableEq V] (v : V) :
    Γ.weakDeleteEdges v = Γ.edges.image (·.erase v) := rfl

end Basic

/-! ### 2. Adjacency Matrix, Degree Matrix, Weighted Inner Product, and Laplacians -/

section Scaling

variable {V : Type*}

/-- Degree square-root scaling `f ↦ D^{1/2} f`. -/
noncomputable def scaleToSymm (Γ : SignedHypergraph V) (f : V → ℝ) : V → ℝ :=
  fun v ↦ Real.sqrt (Γ.degree v) * f v

/-- Inverse degree square-root scaling `g ↦ D^{-1/2} g`. -/
noncomputable def scaleFromSymm (Γ : SignedHypergraph V) (g : V → ℝ) : V → ℝ :=
  fun v ↦ (Real.sqrt (Γ.degree v))⁻¹ * g v

lemma scaleToSymm_def (Γ : SignedHypergraph V) (f : V → ℝ) (v : V) :
    Γ.scaleToSymm f v = Real.sqrt (Γ.degree v) * f v := rfl

lemma scaleFromSymm_def (Γ : SignedHypergraph V) (g : V → ℝ) (v : V) :
    Γ.scaleFromSymm g v = (Real.sqrt (Γ.degree v))⁻¹ * g v := rfl

theorem scaleFromSymm_scaleToSymm (Γ : SignedHypergraph V) (hdeg : ∀ v : V, 0 < Γ.degree v)
    (f : V → ℝ) : Γ.scaleFromSymm (Γ.scaleToSymm f) = f := by
  ext v
  have hs : Real.sqrt (Γ.degree v) ≠ 0 :=
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg v))).ne'
  simp [scaleFromSymm_def, scaleToSymm_def, inv_mul_cancel_left₀ hs]

theorem scaleToSymm_scaleFromSymm (Γ : SignedHypergraph V) (hdeg : ∀ v : V, 0 < Γ.degree v)
    (g : V → ℝ) : Γ.scaleToSymm (Γ.scaleFromSymm g) = g := by
  ext v
  have hs : Real.sqrt (Γ.degree v) ≠ 0 :=
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg v))).ne'
  simp [scaleFromSymm_def, scaleToSymm_def, mul_inv_cancel_left₀ hs]

theorem scaleToSymm_smul (Γ : SignedHypergraph V) (c : ℝ) (f : V → ℝ) :
    Γ.scaleToSymm (c • f) = c • Γ.scaleToSymm f := by
  ext v; simp [scaleToSymm_def]; ring

theorem scaleFromSymm_smul (Γ : SignedHypergraph V) (c : ℝ) (g : V → ℝ) :
    Γ.scaleFromSymm (c • g) = c • Γ.scaleFromSymm g := by
  ext v; simp [scaleFromSymm_def]; ring

end Scaling

section WeightedInner

variable {V : Type*} [Fintype V]

/-- The degree-weighted scalar product `⟨f, g⟩ = ∑_{i ∈ V} deg(i) f(i) g(i)` (Definition 2.6). -/
noncomputable def weightedInner (Γ : SignedHypergraph V) (f g : V → ℝ) : ℝ :=
  ∑ v : V, (Γ.degree v : ℝ) * f v * g v

/-- Definitional unfolding of `SignedHypergraph.weightedInner`. -/
lemma weightedInner_def (Γ : SignedHypergraph V) (f g : V → ℝ) :
    Γ.weightedInner f g = ∑ v : V, (Γ.degree v : ℝ) * f v * g v := rfl

theorem weightedInner_comm (Γ : SignedHypergraph V) (f g : V → ℝ) :
    Γ.weightedInner f g = Γ.weightedInner g f := by
  simp only [weightedInner_def]
  refine Finset.sum_congr rfl fun v _ ↦ by ring

@[simp]
theorem weightedInner_zero_left (Γ : SignedHypergraph V) (g : V → ℝ) :
    Γ.weightedInner 0 g = 0 := by
  simp [weightedInner_def]

@[simp]
theorem weightedInner_zero_right (Γ : SignedHypergraph V) (f : V → ℝ) :
    Γ.weightedInner f 0 = 0 := by
  simp [weightedInner_def]

theorem weightedInner_add_left (Γ : SignedHypergraph V) (f₁ f₂ g : V → ℝ) :
    Γ.weightedInner (f₁ + f₂) g = Γ.weightedInner f₁ g + Γ.weightedInner f₂ g := by
  simp only [weightedInner_def, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ by ring

theorem weightedInner_add_right (Γ : SignedHypergraph V) (f g₁ g₂ : V → ℝ) :
    Γ.weightedInner f (g₁ + g₂) = Γ.weightedInner f g₁ + Γ.weightedInner f g₂ := by
  rw [Γ.weightedInner_comm, Γ.weightedInner_add_left, Γ.weightedInner_comm g₁ f,
    Γ.weightedInner_comm g₂ f]

theorem weightedInner_smul_left (Γ : SignedHypergraph V) (c : ℝ) (f g : V → ℝ) :
    Γ.weightedInner (c • f) g = c * Γ.weightedInner f g := by
  simp only [weightedInner_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ by ring

theorem weightedInner_smul_right (Γ : SignedHypergraph V) (c : ℝ) (f g : V → ℝ) :
    Γ.weightedInner f (c • g) = c * Γ.weightedInner f g := by
  rw [weightedInner_comm, weightedInner_smul_left, weightedInner_comm]

theorem weightedInner_self_nonneg (Γ : SignedHypergraph V) (f : V → ℝ) :
    0 ≤ Γ.weightedInner f f := by
  rw [weightedInner_def]
  refine Finset.sum_nonneg fun v _ ↦ ?_
  have : (Γ.degree v : ℝ) * f v * f v = (Γ.degree v : ℝ) * (f v) ^ 2 := by ring
  rw [this]
  positivity

theorem weightedInner_self_pos (Γ : SignedHypergraph V)
    (hdeg : ∀ v : V, 0 < Γ.degree v) {f : V → ℝ} (hf : f ≠ 0) :
    0 < Γ.weightedInner f f := by
  obtain ⟨v₀, hv₀⟩ : ∃ v : V, f v ≠ 0 := Function.ne_iff.mp hf
  rw [weightedInner_def]
  refine Finset.sum_pos' (fun v _ ↦ ?_) ⟨v₀, Finset.mem_univ v₀, ?_⟩
  · have : (Γ.degree v : ℝ) * f v * f v = (Γ.degree v : ℝ) * (f v) ^ 2 := by ring
    rw [this]; positivity
  · have hd : (0 : ℝ) < (Γ.degree v₀ : ℝ) := Nat.cast_pos.mpr (hdeg v₀)
    have hs : 0 < (f v₀) ^ 2 := sq_pos_of_ne_zero hv₀
    have : (Γ.degree v₀ : ℝ) * f v₀ * f v₀ = (Γ.degree v₀ : ℝ) * (f v₀) ^ 2 := by ring
    rw [this]; positivity

/-- `scaleToSymm` is an isometry from `(V → ℝ, weightedInner)` to `(V → ℝ, dotProduct)`. -/
theorem dotProduct_scaleToSymm (Γ : SignedHypergraph V) (f g : V → ℝ) :
    dotProduct (Γ.scaleToSymm f) (Γ.scaleToSymm g) = Γ.weightedInner f g := by
  simp only [dotProduct, scaleToSymm_def, weightedInner_def]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hsq : Real.sqrt (Γ.degree v) * Real.sqrt (Γ.degree v) = (Γ.degree v : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg _)
  calc
    Real.sqrt (Γ.degree v) * f v * (Real.sqrt (Γ.degree v) * g v)
        = (Real.sqrt (Γ.degree v) * Real.sqrt (Γ.degree v)) * f v * g v := by ring
    _ = (Γ.degree v : ℝ) * f v * g v := by rw [hsq]

end WeightedInner

section Operators

variable {V : Type*} [DecidableEq V]

/-- The signed adjacency matrix `A` (Definition 2.4): for `i ≠ j`,
`A_{ij} = ∑_{e ∈ E : i, j ∈ e} sgn(e)`, and `A_{ii} = 0`. -/
def adjMatrix (Γ : SignedHypergraph V) : Matrix V V ℝ :=
  Matrix.of fun i j ↦
    if i = j then 0
    else ∑ e ∈ Γ.edges.filter (fun e ↦ i ∈ e ∧ j ∈ e), Γ.edgeSign e

/-- Definitional unfolding of `SignedHypergraph.adjMatrix`. -/
lemma adjMatrix_def (Γ : SignedHypergraph V) (i j : V) :
    Γ.adjMatrix i j =
      if i = j then 0
      else ∑ e ∈ Γ.edges.filter (fun e ↦ i ∈ e ∧ j ∈ e), Γ.edgeSign e := rfl

@[simp, grind =]
theorem adjMatrix_apply_self (Γ : SignedHypergraph V) (i : V) : Γ.adjMatrix i i = 0 := by
  simp [adjMatrix_def]

theorem adjMatrix_apply_of_ne (Γ : SignedHypergraph V) {i j : V} (hij : i ≠ j) :
    Γ.adjMatrix i j = ∑ e ∈ Γ.edges.filter (fun e ↦ i ∈ e ∧ j ∈ e), Γ.edgeSign e := by
  simp [adjMatrix_def, hij]

/-- The signed adjacency matrix `Γ.adjMatrix` is symmetric. -/
theorem isSymm_adjMatrix (Γ : SignedHypergraph V) : Γ.adjMatrix.IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, adjMatrix_def]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext e
    simp [and_comm]

/-- The signed adjacency matrix `Γ.adjMatrix` is Hermitian. -/
theorem isHermitian_adjMatrix (Γ : SignedHypergraph V) : Γ.adjMatrix.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Γ.isSymm_adjMatrix

/-- The diagonal degree matrix `D` (Definition 2.5) with `D_{ii} = deg(i)`. -/
noncomputable def degMatrix (Γ : SignedHypergraph V) : Matrix V V ℝ :=
  Matrix.diagonal fun v ↦ (Γ.degree v : ℝ)

/-- Definitional unfolding of `SignedHypergraph.degMatrix`. -/
lemma degMatrix_def (Γ : SignedHypergraph V) :
    Γ.degMatrix = Matrix.diagonal fun v ↦ (Γ.degree v : ℝ) := rfl

@[simp, grind =]
theorem degMatrix_apply_self (Γ : SignedHypergraph V) (i : V) :
    Γ.degMatrix i i = (Γ.degree i : ℝ) := by
  simp [degMatrix_def]

@[simp, grind =]
theorem degMatrix_apply_of_ne (Γ : SignedHypergraph V) {i j : V} (hij : i ≠ j) :
    Γ.degMatrix i j = 0 := by
  simp [degMatrix_def, hij]

/-- The normalized Laplacian `L = I - D⁻¹ A` (Remark 2.13), with entry `1` on the diagonal and
`-A_{ij} / deg(i)` for `i ≠ j`. -/
noncomputable def normLaplacian (Γ : SignedHypergraph V) : Matrix V V ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1
    else -(Γ.adjMatrix i j) / (Γ.degree i : ℝ)

/-- Definitional unfolding of `SignedHypergraph.normLaplacian`. -/
lemma normLaplacian_def (Γ : SignedHypergraph V) (i j : V) :
    Γ.normLaplacian i j =
      if i = j then 1 else -(Γ.adjMatrix i j) / (Γ.degree i : ℝ) := rfl

@[simp, grind =]
theorem normLaplacian_apply_self (Γ : SignedHypergraph V) (i : V) :
    Γ.normLaplacian i i = 1 := by
  simp [normLaplacian_def]

theorem normLaplacian_apply_of_ne (Γ : SignedHypergraph V) {i j : V} (hij : i ≠ j) :
    Γ.normLaplacian i j = -(Γ.adjMatrix i j) / (Γ.degree i : ℝ) := by
  simp [normLaplacian_def, hij]

/-- Matrix factorization `L = I - D⁻¹ A` for `Γ.normLaplacian`. -/
theorem normLaplacian_eq_one_sub_inv_degMatrix_mul_adjMatrix [Fintype V] (Γ : SignedHypergraph V) :
    Γ.normLaplacian = 1 - Matrix.diagonal (fun v ↦ (Γ.degree v : ℝ)⁻¹) * Γ.adjMatrix := by
  ext i j
  simp only [normLaplacian_def, Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_mul]
  by_cases hij : i = j
  · subst hij; simp [adjMatrix_apply_self]
  · simp [hij, div_eq_inv_mul]

/-- Entrywise action of `Γ.normLaplacian` on a function `f : V → ℝ`. -/
theorem normLaplacian_mulVec_apply [Fintype V] (Γ : SignedHypergraph V) (f : V → ℝ) (i : V) :
    (Γ.normLaplacian *ᵥ f) i =
      f i - (Γ.degree i : ℝ)⁻¹ * ∑ j : V, Γ.adjMatrix i j * f j := by
  simp only [Matrix.mulVec, dotProduct, normLaplacian_def]
  have hsplit : ∑ j : V, (if i = j then (1 : ℝ) else -(Γ.adjMatrix i j) / (Γ.degree i : ℝ)) * f j =
      f i + ∑ j ∈ Finset.univ.erase i, (-(Γ.adjMatrix i j) / (Γ.degree i : ℝ)) * f j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [↓reduceIte, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    simp [hij]
  rw [hsplit]
  have hsum : ∑ j : V, Γ.adjMatrix i j * f j =
      ∑ j ∈ Finset.univ.erase i, Γ.adjMatrix i j * f j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), adjMatrix_apply_self, zero_mul, zero_add]
  rw [hsum, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- When every vertex has positive degree, `deg(i) * (-L_{ij}) = A_{ij}` for `i ≠ j`. -/
theorem degree_mul_neg_normLaplacian_of_ne (Γ : SignedHypergraph V)
    (hdeg : ∀ v : V, 0 < Γ.degree v) {i j : V} (hij : i ≠ j) :
    (Γ.degree i : ℝ) * (-Γ.normLaplacian i j) = Γ.adjMatrix i j := by
  have hd : (Γ.degree i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hdeg i).ne'
  rw [normLaplacian_apply_of_ne Γ hij]
  field_simp [hd]

/-- `Γ.normLaplacian` is self-adjoint with respect to `Γ.weightedInner` when every vertex has
positive degree. -/
theorem weightedInner_normLaplacian_symm [Fintype V] (Γ : SignedHypergraph V)
    (hdeg : ∀ v : V, 0 < Γ.degree v) (f g : V → ℝ) :
    Γ.weightedInner f (Γ.normLaplacian *ᵥ g) = Γ.weightedInner (Γ.normLaplacian *ᵥ f) g := by
  have hform : ∀ u w : V → ℝ,
      Γ.weightedInner u (Γ.normLaplacian *ᵥ w) =
        ∑ i : V, (Γ.degree i : ℝ) * u i * w i -
          ∑ i : V, ∑ j : V, Γ.adjMatrix i j * u i * w j := fun u w ↦ by
    simp only [weightedInner_def, normLaplacian_mulVec_apply]
    have hterm : ∀ i : V, (Γ.degree i : ℝ) * u i *
        (w i - (Γ.degree i : ℝ)⁻¹ * ∑ j : V, Γ.adjMatrix i j * w j) =
        (Γ.degree i : ℝ) * u i * w i - ∑ j : V, Γ.adjMatrix i j * u i * w j := fun i ↦ by
      have hd : (Γ.degree i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hdeg i).ne'
      have hmul : (Γ.degree i : ℝ) * u i *
          ((Γ.degree i : ℝ)⁻¹ * ∑ j : V, Γ.adjMatrix i j * w j) =
          u i * ((Γ.degree i : ℝ) * (Γ.degree i : ℝ)⁻¹ * ∑ j : V, Γ.adjMatrix i j * w j) := by
        ring
      rw [mul_sub, hmul, mul_inv_cancel₀ hd, one_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hterm, Finset.sum_sub_distrib]
  rw [hform f g, weightedInner_comm, hform g f]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ by ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hsym : Γ.adjMatrix j i = Γ.adjMatrix i j := congrFun (congrFun Γ.isSymm_adjMatrix.eq i) j
    rw [hsym]
    ring

/-- The symmetrized normalized Laplacian `M = I - D^{-1/2} A D^{-1/2}`. -/
noncomputable def symmNormLaplacian (Γ : SignedHypergraph V) : Matrix V V ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1
    else -(Γ.adjMatrix i j) / (Real.sqrt (Γ.degree i) * Real.sqrt (Γ.degree j))

/-- Definitional unfolding of `SignedHypergraph.symmNormLaplacian`. -/
lemma symmNormLaplacian_def (Γ : SignedHypergraph V) (i j : V) :
    Γ.symmNormLaplacian i j =
      if i = j then 1
      else -(Γ.adjMatrix i j) / (Real.sqrt (Γ.degree i) * Real.sqrt (Γ.degree j)) := rfl

/-- The symmetrized normalized Laplacian is symmetric. -/
theorem isSymm_symmNormLaplacian (Γ : SignedHypergraph V) : Γ.symmNormLaplacian.IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, symmNormLaplacian_def]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    have hsym : Γ.adjMatrix j i = Γ.adjMatrix i j := congrFun (congrFun Γ.isSymm_adjMatrix.eq i) j
    simp only [hij, hji, ↓reduceIte, hsym, mul_comm (Real.sqrt (Γ.degree j))]

/-- The symmetrized normalized Laplacian is Hermitian. -/
theorem isHermitian_symmNormLaplacian (Γ : SignedHypergraph V) :
    Γ.symmNormLaplacian.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Γ.isSymm_symmNormLaplacian

/-- Similarity intertwining `M (D^{1/2} f) = D^{1/2} (L f)`. -/
theorem symmNormLaplacian_mulVec_scaleToSymm [Fintype V] (Γ : SignedHypergraph V)
    (hdeg : ∀ v : V, 0 < Γ.degree v) (f : V → ℝ) :
    Γ.symmNormLaplacian *ᵥ (Γ.scaleToSymm f) = Γ.scaleToSymm (Γ.normLaplacian *ᵥ f) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, symmNormLaplacian_def, scaleToSymm_def, normLaplacian_def,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij; simp
  · simp only [hij, ↓reduceIte]
    have hsi : Real.sqrt (Γ.degree i) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg i))).ne'
    have hsj : Real.sqrt (Γ.degree j) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg j))).ne'
    have hsq : Real.sqrt (Γ.degree i) * Real.sqrt (Γ.degree i) = (Γ.degree i : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg _)
    calc
      -(Γ.adjMatrix i j) / (Real.sqrt (Γ.degree i) * Real.sqrt (Γ.degree j)) *
          (Real.sqrt (Γ.degree j) * f j)
          = -(Γ.adjMatrix i j) * Real.sqrt (Γ.degree i) /
              (Real.sqrt (Γ.degree i) * Real.sqrt (Γ.degree i)) * f j := by
                field_simp [hsi, hsj]
      _ = Real.sqrt (Γ.degree i) * (-(Γ.adjMatrix i j) / (Γ.degree i : ℝ) * f j) := by
            rw [hsq]; ring

/-- `f` is an eigenfunction of `Γ.normLaplacian` with eigenvalue `μ` if and only if
`Γ.scaleToSymm f` is an eigenfunction of `Γ.symmNormLaplacian` with eigenvalue `μ`. -/
theorem normLaplacian_mulVec_eq_smul_iff [Fintype V] (Γ : SignedHypergraph V)
    (hdeg : ∀ v : V, 0 < Γ.degree v) (f : V → ℝ) (μ : ℝ) :
    Γ.normLaplacian *ᵥ f = μ • f ↔
      Γ.symmNormLaplacian *ᵥ (Γ.scaleToSymm f) = μ • Γ.scaleToSymm f := by
  rw [symmNormLaplacian_mulVec_scaleToSymm Γ hdeg f, ← scaleToSymm_smul]
  constructor
  · intro h; rw [h]
  · intro h
    have := congrArg Γ.scaleFromSymm h
    rwa [scaleFromSymm_scaleToSymm Γ hdeg, scaleFromSymm_scaleToSymm Γ hdeg] at this

/-! ### 3. Jost–Mulas Normalized Laplacian (Definition 2.6) and Comparison with Remark 2.13 -/

/-- The Jost–Mulas normalized Laplacian (Definition 2.6):
`(L_{JM} f)(i) = deg(i)⁻¹ ∑_{h ∋ i} σ(i, h) ∑_{j ∈ h} σ(j, h) f(j)`. -/
noncomputable def jostMulasLaplacian (Γ : SignedHypergraph V) : Matrix V V ℝ :=
  Matrix.of fun i j ↦
    (Γ.degree i : ℝ)⁻¹ *
      ∑ e ∈ Γ.edges.filter (fun e ↦ i ∈ e ∧ j ∈ e),
        (Γ.incidenceSign i e : ℝ) * (Γ.incidenceSign j e : ℝ)

/-- Definitional unfolding of `SignedHypergraph.jostMulasLaplacian`. -/
lemma jostMulasLaplacian_def (Γ : SignedHypergraph V) (i j : V) :
    Γ.jostMulasLaplacian i j =
      (Γ.degree i : ℝ)⁻¹ *
        ∑ e ∈ Γ.edges.filter (fun e ↦ i ∈ e ∧ j ∈ e),
          (Γ.incidenceSign i e : ℝ) * (Γ.incidenceSign j e : ℝ) := rfl

/-- Action of `Γ.jostMulasLaplacian` matching the double sum in Definition 2.6. -/
theorem jostMulasLaplacian_mulVec_apply [Fintype V] (Γ : SignedHypergraph V) (f : V → ℝ) (i : V) :
    (Γ.jostMulasLaplacian *ᵥ f) i =
      (Γ.degree i : ℝ)⁻¹ *
        ∑ e ∈ Γ.edges.filter (i ∈ ·),
          (Γ.incidenceSign i e : ℝ) * ∑ j ∈ e, (Γ.incidenceSign j e : ℝ) * f j := by
  simp only [Matrix.mulVec, dotProduct, jostMulasLaplacian_def]
  have h1 : ∑ j : V, (Γ.degree i : ℝ)⁻¹ *
      (∑ e ∈ Γ.edges.filter (fun e ↦ i ∈ e ∧ j ∈ e),
        (Γ.incidenceSign i e : ℝ) * (Γ.incidenceSign j e : ℝ)) * f j =
      (Γ.degree i : ℝ)⁻¹ * ∑ j : V, ∑ e ∈ Γ.edges.filter (fun e ↦ i ∈ e ∧ j ∈ e),
        (Γ.incidenceSign i e : ℝ) * ((Γ.incidenceSign j e : ℝ) * f j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun e _ ↦ by ring
  rw [h1]
  congr 1
  simp_rw [Finset.mul_sum]
  trans (∑ j : V, ∑ e ∈ Γ.edges.filter (i ∈ ·),
      if j ∈ e then (Γ.incidenceSign i e : ℝ) * ((Γ.incidenceSign j e : ℝ) * f j) else 0)
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext e; simp [and_assoc]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j; simp

/-- On any `2`-uniform signed hypergraph (i.e., a simple signed graph) with positive vertex degrees,
the Jost–Mulas normalized Laplacian of Definition 2.6 equals `I - D⁻¹ A` of Remark 2.13. -/
theorem jostMulasLaplacian_eq_normLaplacian_of_twoUniform (Γ : SignedHypergraph V)
    (hdeg : ∀ v : V, 0 < Γ.degree v) (h2 : ∀ e ∈ Γ.edges, e.card = 2) :
    Γ.jostMulasLaplacian = Γ.normLaplacian := by
  ext i j
  rw [jostMulasLaplacian_def, normLaplacian_def]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hfilt : Γ.edges.filter (fun e ↦ i ∈ e ∧ i ∈ e) = Γ.edges.filter (i ∈ ·) := by
      ext e; simp
    rw [hfilt]
    have hones : ∀ e ∈ Γ.edges.filter (i ∈ ·),
        (Γ.incidenceSign i e : ℝ) * (Γ.incidenceSign i e : ℝ) = 1 := fun e he ↦ by
      rw [Finset.mem_filter] at he
      rcases Γ.incidenceSign_mem he.1 he.2 with h | h <;> simp [h]
    rw [Finset.sum_congr rfl hones, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hdeg_eq : (Γ.edges.filter (i ∈ ·)).card = Γ.degree i := by
      rw [degree_def]
      convert rfl
    rw [hdeg_eq]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (hdeg i).ne')
  · simp only [hij, ↓reduceIte, adjMatrix_apply_of_ne Γ hij, div_eq_inv_mul, mul_neg]
    rw [← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [Finset.mem_filter] at he
    have heq : e = {i, j} := by
      have hsub : ({i, j} : Finset V) ⊆ e := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        exact hx.elim (fun h ↦ h ▸ he.2.1) (fun h ↦ h ▸ he.2.2)
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [h2 e he.1, Finset.card_pair hij])).symm
    subst heq
    rw [Γ.edgeSign_pair hij he.1, neg_neg]

/-- A single `3`-edge `{0, 1, 2}` on `Fin 3` with all vertex–edge incidences signed `+1`. -/
def singleThreeEdgePos : SignedHypergraph (Fin 3) where
  edges := {Finset.univ}
  incidenceSign _ e := if e = Finset.univ then 1 else 0
  incidenceSign_mem := by
    intro e he v _
    rw [Finset.mem_singleton] at he
    left; simp [he]
  incidenceSign_eq_zero_of_notMem := by
    intro e v h
    by_cases he : e = Finset.univ
    · exfalso; apply h; exact ⟨Finset.mem_singleton.mpr he, he ▸ Finset.mem_univ v⟩
    · simp [he]

@[simp]
theorem singleThreeEdgePos_edges : singleThreeEdgePos.edges = {Finset.univ} := rfl

@[simp]
theorem singleThreeEdgePos_incidenceSign_univ (v : Fin 3) :
    singleThreeEdgePos.incidenceSign v Finset.univ = 1 := rfl

@[simp]
theorem singleThreeEdgePos_degree (v : Fin 3) : singleThreeEdgePos.degree v = 1 := by
  rw [degree_def]
  classical
  convert Finset.card_singleton (Finset.univ : Finset (Fin 3))
  ext e
  simp only [singleThreeEdgePos_edges, Finset.mem_filter, Finset.mem_singleton]
  exact ⟨fun h ↦ h.1, fun he ↦ ⟨he, he ▸ Finset.mem_univ _⟩⟩

@[simp]
theorem singleThreeEdgePos_edgeSign_univ : singleThreeEdgePos.edgeSign Finset.univ = 1 := by
  simp [edgeSign_def]

/-- Counterexample to Remark 2.13 in rank `3`: on `singleThreeEdgePos`, the Jost–Mulas normalized
Laplacian has `(0, 1)`-entry `+1`, whereas `I - D⁻¹ A` has `(0, 1)`-entry `-1`. -/
theorem singleThreeEdgePos_jostMulas_ne_normLaplacian :
    singleThreeEdgePos.jostMulasLaplacian ≠ singleThreeEdgePos.normLaplacian := by
  intro h
  have hentry := congrFun (congrFun h 0) 1
  have hdeg0 : singleThreeEdgePos.degree 0 = 1 := by
    rw [degree_def]
    classical
    convert Finset.card_singleton (Finset.univ : Finset (Fin 3))
    ext e
    simp only [singleThreeEdgePos, Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h ↦ h.1, fun he ↦ ⟨he, he ▸ Finset.mem_univ _⟩⟩
  have hsgn : singleThreeEdgePos.edgeSign Finset.univ = 1 := by
    simp [edgeSign_def, singleThreeEdgePos]
  have hjm : singleThreeEdgePos.jostMulasLaplacian 0 1 = 1 := by
    rw [jostMulasLaplacian_def, hdeg0]
    simp [singleThreeEdgePos]
  have hnl : singleThreeEdgePos.normLaplacian 0 1 = -1 := by
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    rw [normLaplacian_apply_of_ne _ h01, adjMatrix_apply_of_ne _ h01, hdeg0]
    have hfilt : singleThreeEdgePos.edges.filter (fun e ↦ (0 : Fin 3) ∈ e ∧ (1 : Fin 3) ∈ e) =
        {Finset.univ} := by
      ext e
      simp only [singleThreeEdgePos, Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h ↦ h.1, fun he ↦ ⟨he, he ▸ Finset.mem_univ _, he ▸ Finset.mem_univ _⟩⟩
    rw [hfilt, Finset.sum_singleton, hsgn]
    norm_num
  linarith

end Operators

/-! ### 4. Ascending Eigenvalues and Courant–Fischer Min–Max Principle (Theorem 2.9) -/

section Spectral

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The ascending eigenvalues `λ_0 ≤ λ_1 ≤ ⋯ ≤ λ_{n-1}` of `Γ.normLaplacian` (equivalently, of
`Γ.symmNormLaplacian`). -/
noncomputable def eigenvalues (Γ : SignedHypergraph V) : Fin (Fintype.card V) → ℝ :=
  Γ.isHermitian_symmNormLaplacian.eigenvaluesInc

/-- Definitional unfolding of `SignedHypergraph.eigenvalues`. -/
lemma eigenvalues_def (Γ : SignedHypergraph V) (i : Fin (Fintype.card V)) :
    Γ.eigenvalues i = Γ.isHermitian_symmNormLaplacian.eigenvaluesInc i := rfl

/-- The ascending eigenvalues of `Γ.normLaplacian` are nondecreasing. -/
theorem eigenvalues_mono (Γ : SignedHypergraph V) : Monotone Γ.eigenvalues :=
  Γ.isHermitian_symmNormLaplacian.eigenvaluesInc_mono

/-- Existence of a `weightedInner`-orthonormal eigenbasis of `Γ.normLaplacian` indexed in
ascending eigenvalue order `λ_0 ≤ ⋯ ≤ λ_{n-1}`. -/
theorem exists_orthonormal_eigenbasis (Γ : SignedHypergraph V)
    (hdeg : ∀ v : V, 0 < Γ.degree v) :
    ∃ φ : Fin (Fintype.card V) → (V → ℝ),
      (∀ i, Γ.normLaplacian *ᵥ φ i = Γ.eigenvalues i • φ i) ∧
      (∀ i j, Γ.weightedInner (φ i) (φ j) = if i = j then 1 else 0) := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr Γ.isHermitian_symmNormLaplacian
  let b := hT.eigenvectorBasis (finrank_euclideanSpace (𝕜 := ℝ) (ι := V))
  refine ⟨fun i ↦ Γ.scaleFromSymm (b i.rev).ofLp, fun i ↦ ?_, fun i j ↦ ?_⟩
  · rw [normLaplacian_mulVec_eq_smul_iff Γ hdeg, scaleToSymm_scaleFromSymm Γ hdeg]
    have hev := hT.apply_eigenvectorBasis (finrank_euclideanSpace (𝕜 := ℝ) (ι := V)) i.rev
    have hval : hT.eigenvalues (finrank_euclideanSpace (𝕜 := ℝ) (ι := V)) i.rev =
        Γ.eigenvalues i := rfl
    rw [hval] at hev
    ext v
    have hv := congrArg (fun x : EuclideanSpace ℝ V ↦ x.ofLp v) hev
    have hmul : (Matrix.toEuclideanLin Γ.symmNormLaplacian (b i.rev)).ofLp v =
        (Γ.symmNormLaplacian *ᵥ (b i.rev).ofLp) v := rfl
    rw [← hmul]
    exact hv
  · rw [← dotProduct_scaleToSymm, scaleToSymm_scaleFromSymm Γ hdeg,
      scaleToSymm_scaleFromSymm Γ hdeg]
    have hinner : dotProduct (b i.rev).ofLp (b j.rev).ofLp = ⟪b j.rev, b i.rev⟫_ℝ := by
      simp [EuclideanSpace.inner_eq_star_dotProduct]
    rw [hinner, orthonormal_iff_ite.mp b.orthonormal j.rev i.rev]
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j.rev ≠ i.rev := fun h ↦ hij (Fin.rev_injective h).symm
      simp [hij, hji]

end Spectral

section SpectralExpansion

variable {V : Type*} [Fintype V]

/-- Expansion of any function `g : V → ℝ` in a `weightedInner`-orthonormal basis
`φ : Fin |V| → (V → ℝ)`. -/
theorem eq_sum_weightedInner_of_orthonormal (Γ : SignedHypergraph V)
    (hdeg : ∀ v : V, 0 < Γ.degree v) {φ : Fin (Fintype.card V) → (V → ℝ)}
    (horth : ∀ i j, Γ.weightedInner (φ i) (φ j) = if i = j then 1 else 0) (g : V → ℝ) :
    g = ∑ i : Fin (Fintype.card V), Γ.weightedInner g (φ i) • φ i := by
  classical
  let ψ : Fin (Fintype.card V) → EuclideanSpace ℝ V :=
    fun i ↦ WithLp.toLp 2 (Γ.scaleToSymm (φ i))
  have hon : Orthonormal ℝ ψ := by
    rw [orthonormal_iff_ite]
    intro i j
    have hinner : ⟪ψ i, ψ j⟫_ℝ = Γ.weightedInner (φ j) (φ i) := by
      rw [← dotProduct_scaleToSymm]
      simp [ψ, EuclideanSpace.inner_eq_star_dotProduct]
    rw [hinner, horth j i]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  let ob : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V) :=
    OrthonormalBasis.mkOfOrthogonalEqBot hon (by
      have hli := hon.linearIndependent
      have hcard : Fintype.card (Fin (Fintype.card V)) =
          Module.finrank ℝ (EuclideanSpace ℝ V) := by
        simp [finrank_euclideanSpace]
      have htop : Submodule.span ℝ (Set.range ψ) = ⊤ :=
        Submodule.eq_top_of_finrank_eq
          (by rw [finrank_span_eq_card hli, hcard])
      rw [htop, Submodule.top_orthogonal_eq_bot])
  have hsum := ob.sum_repr' (WithLp.toLp 2 (Γ.scaleToSymm g))
  have hob_apply : ∀ i, ob i = ψ i := fun i ↦ by
    simp [ob]
  have hcoeff : ∀ i, ⟪ob i, WithLp.toLp 2 (Γ.scaleToSymm g)⟫_ℝ = Γ.weightedInner g (φ i) := by
    intro i
    rw [hob_apply i, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [ψ, star_trivial, dotProduct_scaleToSymm]
  have hscaled : Γ.scaleToSymm g =
      ∑ i : Fin (Fintype.card V), Γ.weightedInner g (φ i) • Γ.scaleToSymm (φ i) := by
    ext v
    have hv := congrArg (fun x : EuclideanSpace ℝ V ↦ x.ofLp v) hsum
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at hv
    calc
      Γ.scaleToSymm g v =
          ∑ x, ⟪ob x, WithLp.toLp 2 (Γ.scaleToSymm g)⟫_ℝ * (ob x).ofLp v := hv.symm
      _ = ∑ x, Γ.weightedInner g (φ x) * Γ.scaleToSymm (φ x) v := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hcoeff i, hob_apply i]
      _ = (∑ i, Γ.weightedInner g (φ i) • Γ.scaleToSymm (φ i)) v := by
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hscaled' : Γ.scaleToSymm g =
      Γ.scaleToSymm (∑ i : Fin (Fintype.card V), Γ.weightedInner g (φ i) • φ i) := by
    rw [hscaled]
    ext v
    simp only [scaleToSymm_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have := congrArg Γ.scaleFromSymm hscaled'
  rwa [scaleFromSymm_scaleToSymm Γ hdeg, scaleFromSymm_scaleToSymm Γ hdeg] at this

/-- Parseval identity for a `weightedInner`-orthonormal basis. -/
theorem weightedInner_self_eq_sum_sq (Γ : SignedHypergraph V)
    (hdeg : ∀ v : V, 0 < Γ.degree v) {φ : Fin (Fintype.card V) → (V → ℝ)}
    (horth : ∀ i j, Γ.weightedInner (φ i) (φ j) = if i = j then 1 else 0) (g : V → ℝ) :
    Γ.weightedInner g g = ∑ i : Fin (Fintype.card V), (Γ.weightedInner g (φ i)) ^ 2 := by
  have hlin : ∀ (s : Finset (Fin (Fintype.card V))) (c : Fin (Fintype.card V) → ℝ) (h : V → ℝ),
      Γ.weightedInner (∑ i ∈ s, c i • φ i) h = ∑ i ∈ s, c i * Γ.weightedInner (φ i) h := by
    intro s c h
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, weightedInner_add_left, weightedInner_smul_left, ih,
        Finset.sum_insert ha]
  conv_lhs =>
    arg 2
    rw [Γ.eq_sum_weightedInner_of_orthonormal hdeg horth g]
  rw [hlin]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [weightedInner_comm, sq]

end SpectralExpansion

section SpectralBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Diagonalization of the Rayleigh form `⟨g, L g⟩` in a `weightedInner`-orthonormal eigenbasis. -/
theorem weightedInner_normLaplacian_eq_sum_mul_sq (Γ : SignedHypergraph V)
    (hdeg : ∀ v : V, 0 < Γ.degree v) {φ : Fin (Fintype.card V) → (V → ℝ)}
    (heig : ∀ i, Γ.normLaplacian *ᵥ φ i = Γ.eigenvalues i • φ i)
    (horth : ∀ i j, Γ.weightedInner (φ i) (φ j) = if i = j then 1 else 0) (g : V → ℝ) :
    Γ.weightedInner g (Γ.normLaplacian *ᵥ g) =
      ∑ i : Fin (Fintype.card V), Γ.eigenvalues i * (Γ.weightedInner g (φ i)) ^ 2 := by
  have hLg : Γ.normLaplacian *ᵥ g =
      ∑ i : Fin (Fintype.card V), (Γ.eigenvalues i * Γ.weightedInner g (φ i)) • φ i := by
    conv_lhs => rw [Γ.eq_sum_weightedInner_of_orthonormal hdeg horth g]
    ext v
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := congrFun (heig i) v
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi
    calc
      ∑ j : V, Γ.normLaplacian v j * (Γ.weightedInner g (φ i) * φ i j)
          = Γ.weightedInner g (φ i) * ∑ j : V, Γ.normLaplacian v j * φ i j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = Γ.weightedInner g (φ i) * (Γ.eigenvalues i * φ i v) := by rw [hi]
      _ = Γ.eigenvalues i * Γ.weightedInner g (φ i) * φ i v := by ring
  rw [hLg]
  have hlin : ∀ (s : Finset (Fin (Fintype.card V))) (c : Fin (Fintype.card V) → ℝ) (h : V → ℝ),
      Γ.weightedInner h (∑ i ∈ s, c i • φ i) = ∑ i ∈ s, c i * Γ.weightedInner h (φ i) := by
    intro s c h
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, weightedInner_add_right, weightedInner_smul_right, ih,
        Finset.sum_insert ha]
  rw [hlin]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Courant–Fischer variational lower bound (Theorem 2.9)**: if `g` is `weightedInner`-orthogonal
to the first `m` eigenfunctions `φ 0, ..., φ (m - 1)`, then
`λ_m ⟨g, g⟩ ≤ ⟨g, L g⟩`. -/
theorem courantFischer_le_of_orthog (Γ : SignedHypergraph V)
    (hdeg : ∀ v : V, 0 < Γ.degree v) {φ : Fin (Fintype.card V) → (V → ℝ)}
    (heig : ∀ i, Γ.normLaplacian *ᵥ φ i = Γ.eigenvalues i • φ i)
    (horth : ∀ i j, Γ.weightedInner (φ i) (φ j) = if i = j then 1 else 0)
    (m : Fin (Fintype.card V)) {g : V → ℝ}
    (hg : ∀ i : Fin (Fintype.card V), i < m → Γ.weightedInner g (φ i) = 0) :
    Γ.eigenvalues m * Γ.weightedInner g g ≤ Γ.weightedInner g (Γ.normLaplacian *ᵥ g) := by
  rw [Γ.weightedInner_self_eq_sum_sq hdeg horth g,
    Γ.weightedInner_normLaplacian_eq_sum_mul_sq hdeg heig horth g, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases him : i < m
  · simp [hg i him]
  · exact mul_le_mul_of_nonneg_right (Γ.eigenvalues_mono (le_of_not_gt him)) (sq_nonneg _)

/-- **Courant–Fischer equality characterization (Theorem 2.9)**: if `g` is orthogonal to
`φ 0, ..., φ (m - 1)` and attains `⟨g, L g⟩ = λ_m ⟨g, g⟩`, then `L g = λ_m g`. -/
theorem isEigenvector_of_courantFischer_eq (Γ : SignedHypergraph V)
    (hdeg : ∀ v : V, 0 < Γ.degree v) {φ : Fin (Fintype.card V) → (V → ℝ)}
    (heig : ∀ i, Γ.normLaplacian *ᵥ φ i = Γ.eigenvalues i • φ i)
    (horth : ∀ i j, Γ.weightedInner (φ i) (φ j) = if i = j then 1 else 0)
    (m : Fin (Fintype.card V)) {g : V → ℝ}
    (hg : ∀ i : Fin (Fintype.card V), i < m → Γ.weightedInner g (φ i) = 0)
    (heq : Γ.weightedInner g (Γ.normLaplacian *ᵥ g) = Γ.eigenvalues m * Γ.weightedInner g g) :
    Γ.normLaplacian *ᵥ g = Γ.eigenvalues m • g := by
  have hdiff : ∑ i : Fin (Fintype.card V),
      (Γ.eigenvalues i - Γ.eigenvalues m) * (Γ.weightedInner g (φ i)) ^ 2 = 0 := by
    have h1 := Γ.weightedInner_normLaplacian_eq_sum_mul_sq hdeg heig horth g
    have h2 := Γ.weightedInner_self_eq_sum_sq hdeg horth g
    have : ∑ i : Fin (Fintype.card V),
        (Γ.eigenvalues i - Γ.eigenvalues m) * (Γ.weightedInner g (φ i)) ^ 2 =
        Γ.weightedInner g (Γ.normLaplacian *ᵥ g) - Γ.eigenvalues m * Γ.weightedInner g g := by
      rw [h1, h2, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin (Fintype.card V))),
      0 ≤ (Γ.eigenvalues i - Γ.eigenvalues m) * (Γ.weightedInner g (φ i)) ^ 2 := by
    intro i _
    by_cases him : i < m
    · simp [hg i him]
    · have hle : Γ.eigenvalues m ≤ Γ.eigenvalues i := Γ.eigenvalues_mono (le_of_not_gt him)
      exact mul_nonneg (sub_nonneg.mpr hle) (sq_nonneg _)
  have hzero : ∀ i : Fin (Fintype.card V),
      Γ.eigenvalues i * Γ.weightedInner g (φ i) = Γ.eigenvalues m * Γ.weightedInner g (φ i) := by
    intro i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hi with hsub | hsq
    · have : Γ.eigenvalues i = Γ.eigenvalues m := sub_eq_zero.mp hsub
      rw [this]
    · have h0 : Γ.weightedInner g (φ i) = 0 := sq_eq_zero_iff.mp hsq
      simp [h0]
  conv_lhs => rw [Γ.eq_sum_weightedInner_of_orthonormal hdeg horth g]
  conv_rhs => rw [Γ.eq_sum_weightedInner_of_orthonormal hdeg horth g]
  ext v
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi := congrFun (heig i) v
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi
  calc
    ∑ j : V, Γ.normLaplacian v j * (Γ.weightedInner g (φ i) * φ i j)
        = Γ.weightedInner g (φ i) * ∑ j : V, Γ.normLaplacian v j * φ i j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = Γ.weightedInner g (φ i) * (Γ.eigenvalues i * φ i v) := by rw [hi]
    _ = (Γ.eigenvalues i * Γ.weightedInner g (φ i)) * φ i v := by ring
    _ = (Γ.eigenvalues m * Γ.weightedInner g (φ i)) * φ i v := by rw [hzero i]
    _ = Γ.eigenvalues m * (Γ.weightedInner g (φ i) * φ i v) := by ring

/-- **Courant–Fischer variational upper bound (Theorem 2.9)**: if `g` is `weightedInner`-orthogonal
to all eigenfunctions `φ i` with `m < i`, then `⟨g, L g⟩ ≤ λ_m ⟨g, g⟩`. -/
theorem courantFischer_ge_of_orthog (Γ : SignedHypergraph V)
    (hdeg : ∀ v : V, 0 < Γ.degree v) {φ : Fin (Fintype.card V) → (V → ℝ)}
    (heig : ∀ i, Γ.normLaplacian *ᵥ φ i = Γ.eigenvalues i • φ i)
    (horth : ∀ i j, Γ.weightedInner (φ i) (φ j) = if i = j then 1 else 0)
    (m : Fin (Fintype.card V)) {g : V → ℝ}
    (hg : ∀ i : Fin (Fintype.card V), m < i → Γ.weightedInner g (φ i) = 0) :
    Γ.weightedInner g (Γ.normLaplacian *ᵥ g) ≤ Γ.eigenvalues m * Γ.weightedInner g g := by
  rw [Γ.weightedInner_self_eq_sum_sq hdeg horth g,
    Γ.weightedInner_normLaplacian_eq_sum_mul_sq hdeg heig horth g, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hmi : m < i
  · simp [hg i hmi]
  · exact mul_le_mul_of_nonneg_right (Γ.eigenvalues_mono (le_of_not_gt hmi)) (sq_nonneg _)

end SpectralBounds

end SignedHypergraph

end Papers.arxiv_2207_02664
