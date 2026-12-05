module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. A. Konidas, "Double algebraic genericity
   of universal harmonic functions on trees", arXiv:2201.00268,
   https://arxiv.org/abs/2201.00268. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_00268.DoubleGenericity

/-!
# Concrete Intended-Domain Witnesses and Non-Vacuity Verification

This module constructs concrete non-degenerate instances of all hypotheses of the main
formalization on the infinite binary rooted tree (`SimpleGraph.homogeneousTree 2`) with target space
$E = \mathbb{C}$:

1. **Infinite binary rooted tree with fair transition probabilities**: `BinaryTreeVertex`,
   `binaryTree`, `binaryRoot`, `binaryTree_isTree`, `binaryTree_childrenFinset_card` (uniform
   branching degree $2 \ge 2$ at every vertex), and `fairTransitionWeight` ($q(x, y) = 1 / 2 > 0$,
   summing to $1$).
2. **Non-real complex harmonic edge weights and explicit harmonic function**:
   `complexHarmonicWeight` assigning $1 + i$ and $-i$ to the two children of each vertex
   (nonzero complex weights summing to $1$) together with an explicit non-constant generalized
   harmonic function `sampleComplexHarmonic`.
3. **Joint non-vacuity of the main double algebraic genericity theorems**:
   `witness_double_algebraic_genericity_complex` and
   `witness_double_algebraic_genericity_complexWeights` instantiate the main theorems on the binary
   tree and verify that both resulting dense universal subspaces
   $F_1, F_2 \subseteq H(T, \mathbb{C})$ are strictly nontrivial ($F_1 \ne \bot$, $F_2 \ne \bot$)
   with trivial intersection.

## Main declarations

- `BinaryTreeVertex`, `binaryTree`, `binaryRoot`, `binaryTree_isTree`, `binaryChild₀`,
  `binaryChild₁`, `childrenFinset_binaryTree`, `binaryTree_childrenFinset_card`.
- `fairTransitionWeight`, `fairTransitionWeight_pos`, `fairTransitionWeight_sum`.
- `complexHarmonicWeight`, `complexHarmonicWeight_ne`, `complexHarmonicWeight_sum`,
  `sampleComplexHarmonic`, `isHarmonic_sampleComplexHarmonic`, `sampleComplexHarmonic_ne_zero`.
- `witness_double_algebraic_genericity_complex`,
  `witness_double_algebraic_genericity_complexWeights`.

## Source correspondence

Exercises the main theorems of `article.tex` (
and Section 3) on a concrete infinite uniformly branching rooted tree.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Filter Function MeasureTheory ProbabilityTheory Set Topology

namespace Papers.arxiv_2201_00268

/-- Vertex type of the infinite binary rooted tree. -/
abbrev BinaryTreeVertex : Type := SimpleGraph.SphericallySymmetricVertex (fun _ : ℕ ↦ 2)

/-- The infinite binary rooted tree `SimpleGraph.homogeneousTree 2`. -/
def binaryTree : SimpleGraph BinaryTreeVertex := SimpleGraph.homogeneousTree 2

/-- Root vertex of `binaryTree`. -/
def binaryRoot : BinaryTreeVertex :=
  SimpleGraph.SphericallySymmetricVertex.root (fun _ : ℕ ↦ 2)

/-- `binaryTree` is a tree. -/
theorem binaryTree_isTree : binaryTree.IsTree := SimpleGraph.isTree_homogeneousTree 2

/-- `binaryTree` is locally finite. -/
noncomputable instance instLocallyFiniteBinaryTree : binaryTree.LocallyFinite :=
  SimpleGraph.instLocallyFiniteHomogeneousTree 2

/-- Left child of a vertex in `binaryTree`. -/
def binaryChild₀ (x : BinaryTreeVertex) : BinaryTreeVertex := x.snoc 0 (by omega)

/-- Right child of a vertex in `binaryTree`. -/
def binaryChild₁ (x : BinaryTreeVertex) : BinaryTreeVertex := x.snoc 1 (by omega)

/-- The two children of any vertex `x` in `binaryTree` are distinct. -/
theorem binaryChild₀_ne_binaryChild₁ (x : BinaryTreeVertex) :
    binaryChild₀ x ≠ binaryChild₁ x := by
  intro h
  have hval := congrArg (fun z : BinaryTreeVertex ↦ z.1) h
  simp [binaryChild₀, binaryChild₁] at hval

/-- The child finset of `x` in `binaryTree` consists precisely of `binaryChild₀ x` and
`binaryChild₁ x`. -/
theorem childrenFinset_binaryTree (x : BinaryTreeVertex) :
    binaryTree_isTree.childrenFinset binaryRoot x = {binaryChild₀ x, binaryChild₁ x} := by
  ext y
  rw [binaryTree_isTree.mem_childrenFinset_iff]
  change (SimpleGraph.isTree_sphericallySymmetricTree (fun _ : ℕ ↦ 2)).IsChild
      (SimpleGraph.SphericallySymmetricVertex.root (fun _ : ℕ ↦ 2)) x y ↔
    y ∈ ({binaryChild₀ x, binaryChild₁ x} : Finset BinaryTreeVertex)
  rw [SimpleGraph.isChild_sphericallySymmetricTree_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton, binaryChild₀, binaryChild₁]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨0, by omega, rfl⟩
    · exact ⟨1, by omega, rfl⟩

/-- Every vertex in `binaryTree` has at least two children. -/
theorem binaryTree_childrenFinset_card (x : BinaryTreeVertex) :
    2 ≤ (binaryTree_isTree.childrenFinset binaryRoot x).card := by
  rw [childrenFinset_binaryTree x, Finset.card_pair (binaryChild₀_ne_binaryChild₁ x)]

/-- Fair transition probability $q(x, y) = 1 / 2$ on `binaryTree`. -/
noncomputable def fairTransitionWeight (_ _ : BinaryTreeVertex) : ℝ := 1 / 2

/-- Every child transition probability `fairTransitionWeight` is strictly positive. -/
theorem fairTransitionWeight_pos (x y : BinaryTreeVertex)
    (_ : y ∈ binaryTree_isTree.childrenFinset binaryRoot x) :
    0 < fairTransitionWeight x y := by
  norm_num [fairTransitionWeight]

/-- The child transition probabilities `fairTransitionWeight x y` sum to $1$ at every vertex. -/
theorem fairTransitionWeight_sum (x : BinaryTreeVertex) :
    ∑ y ∈ binaryTree_isTree.childrenFinset binaryRoot x, fairTransitionWeight x y = 1 := by
  rw [childrenFinset_binaryTree x, Finset.sum_pair (binaryChild₀_ne_binaryChild₁ x)]
  norm_num [fairTransitionWeight]

/-- Non-real complex harmonic edge weights assigning $1 + i$ to `binaryChild₀ x` and $-i$ to
`binaryChild₁ x`. -/
def complexHarmonicWeight (x y : BinaryTreeVertex) : ℂ :=
  if y = binaryChild₀ x then 1 + Complex.I else -Complex.I

/-- Every child harmonic weight `complexHarmonicWeight x y` is nonzero. -/
theorem complexHarmonicWeight_ne (x y : BinaryTreeVertex)
    (_ : y ∈ binaryTree_isTree.childrenFinset binaryRoot x) :
    complexHarmonicWeight x y ≠ 0 := by
  dsimp only [complexHarmonicWeight]
  split_ifs
  · intro h
    have hre := congrArg Complex.re h
    simp at hre
  · simp

/-- The complex harmonic weights `complexHarmonicWeight x y` sum to $1$ at every vertex. -/
theorem complexHarmonicWeight_sum (x : BinaryTreeVertex) :
    ∑ y ∈ binaryTree_isTree.childrenFinset binaryRoot x, complexHarmonicWeight x y = 1 := by
  rw [childrenFinset_binaryTree x, Finset.sum_pair (binaryChild₀_ne_binaryChild₁ x)]
  simp only [complexHarmonicWeight, ↓reduceIte, (binaryChild₀_ne_binaryChild₁ x).symm]
  ring

/-- An explicit non-constant $\mathbb{C}$-valued function on `binaryTree` that is generalized
harmonic with respect to `complexHarmonicWeight`. -/
def sampleComplexHarmonic (v : BinaryTreeVertex) : ℂ :=
  (v.1.map fun k : ℕ ↦ if k = 0 then Complex.I else (1 + Complex.I : ℂ)).sum

private lemma sampleComplexHarmonic_snoc (x : BinaryTreeVertex) (k : ℕ)
    (hk : k < (fun _ : ℕ ↦ 2) x.1.length) :
    sampleComplexHarmonic (x.snoc k hk) =
      sampleComplexHarmonic x + if k = 0 then Complex.I else (1 + Complex.I : ℂ) := by
  simp [sampleComplexHarmonic]

/-- `sampleComplexHarmonic` is generalized harmonic with respect to `complexHarmonicWeight`. -/
theorem isHarmonic_sampleComplexHarmonic :
    IsHarmonic binaryTree binaryTree_isTree binaryRoot complexHarmonicWeight
      sampleComplexHarmonic := by
  intro x
  rw [childrenFinset_binaryTree x, Finset.sum_pair (binaryChild₀_ne_binaryChild₁ x)]
  simp only [complexHarmonicWeight, ↓reduceIte, (binaryChild₀_ne_binaryChild₁ x).symm]
  simp only [binaryChild₀, binaryChild₁, sampleComplexHarmonic_snoc, ↓reduceIte, one_ne_zero,
    smul_eq_mul]
  ring

/-- `sampleComplexHarmonic` is non-vanishing on `binaryChild₀ binaryRoot`. -/
theorem sampleComplexHarmonic_ne_zero : sampleComplexHarmonic ≠ 0 := by
  intro h
  have hval := congrFun h (binaryChild₀ binaryRoot)
  simp [sampleComplexHarmonic, binaryChild₀, binaryRoot] at hval

private lemma dense_submodule_ne_bot {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) (hBranch : ∀ x : V, 2 ≤ (hT.childrenFinset x₀ x).card)
    (w : V → V → ℂ) (hw_sum : ∀ x, ∑ y ∈ hT.childrenFinset x₀ x, w x y = 1)
    {E : Type*} [MetricSpace E] [AddCommGroup E] [Module ℂ E] [ContinuousAdd E]
    [ContinuousSMul ℂ E] [Nontrivial E]
    (F : Submodule ℂ (harmonicSubmodule T hT x₀ w E))
    (hF : Dense (F : Set (harmonicSubmodule T hT x₀ w E))) :
    F ≠ ⊥ := by
  intro hbot
  obtain ⟨f, hne, _⟩ := exists_ne_dist_lt_harmonicSubmodule T hT x₀ hBranch w hw_sum
    (0 : harmonicSubmodule T hT x₀ w E) 1 zero_lt_one
  have hf_cl : f ∈ closure (F : Set (harmonicSubmodule T hT x₀ w E)) :=
    hF.closure_eq ▸ Set.mem_univ f
  rw [hbot] at hf_cl
  simp only [Submodule.bot_coe, closure_singleton, Set.mem_singleton_iff] at hf_cl
  exact hne hf_cl

/-- Joint non-vacuity witness on `binaryTree` with fair transition probabilities and target
space $\mathbb{C}$: produces two nontrivial dense $\mathbb{C}$-vector subspaces $F_1, F_2$
contained in $U(T) \cup \{0\}$ with $F_1 \cap F_2 = \{0\}$. -/
theorem witness_double_algebraic_genericity_complex :
    ∃ F₁ F₂ : Submodule ℂ
        (harmonicSubmodule binaryTree binaryTree_isTree binaryRoot
          (fun x y ↦ (fairTransitionWeight x y : ℂ)) ℂ),
      F₁ ≠ ⊥ ∧ F₂ ≠ ⊥ ∧
      Dense (F₁ : Set (harmonicSubmodule binaryTree binaryTree_isTree binaryRoot
        (fun x y ↦ (fairTransitionWeight x y : ℂ)) ℂ)) ∧
      Dense (F₂ : Set (harmonicSubmodule binaryTree binaryTree_isTree binaryRoot
        (fun x y ↦ (fairTransitionWeight x y : ℂ)) ℂ)) ∧
      (∀ f ∈ F₁, (f : BinaryTreeVertex → ℂ) = 0 ∨
        IsUniversal binaryTree binaryTree_isTree binaryRoot
          fairTransitionWeight fairTransitionWeight_pos fairTransitionWeight_sum
          (f : BinaryTreeVertex → ℂ)) ∧
      (∀ f ∈ F₂, (f : BinaryTreeVertex → ℂ) = 0 ∨
        IsUniversal binaryTree binaryTree_isTree binaryRoot
          fairTransitionWeight fairTransitionWeight_pos fairTransitionWeight_sum
          (f : BinaryTreeVertex → ℂ)) ∧
      F₁ ⊓ F₂ = ⊥ := by
  obtain ⟨F₁, F₂, hF₁_dense, hF₂_dense, hF₁_u, hF₂_u, hinf⟩ :=
    exists_two_dense_submodules_universal_complex binaryTree binaryTree_isTree binaryRoot
      binaryTree_childrenFinset_card fairTransitionWeight fairTransitionWeight_pos
      fairTransitionWeight_sum
  have hw_sum : ∀ x,
      ∑ y ∈ binaryTree_isTree.childrenFinset binaryRoot x,
        (fairTransitionWeight x y : ℂ) = 1 :=
    fun x ↦ by exact_mod_cast fairTransitionWeight_sum x
  exact ⟨F₁, F₂,
    dense_submodule_ne_bot binaryTree binaryTree_isTree binaryRoot binaryTree_childrenFinset_card
      _ hw_sum F₁ hF₁_dense,
    dense_submodule_ne_bot binaryTree binaryTree_isTree binaryRoot binaryTree_childrenFinset_card
      _ hw_sum F₂ hF₂_dense,
    hF₁_dense, hF₂_dense, hF₁_u, hF₂_u, hinf⟩

/-- Joint non-vacuity witness on `binaryTree` with fair transition probabilities, non-real complex
harmonic weights `complexHarmonicWeight`, and target space $\mathbb{C}$: produces two nontrivial
dense $\mathbb{C}$-vector subspaces $F_1, F_2$ contained in $U(T, \mathbb{C}) \cup \{0\}$ with
$F_1 \cap F_2 = \{0\}$. -/
theorem witness_double_algebraic_genericity_complexWeights :
    ∃ F₁ F₂ : Submodule ℂ
        (harmonicSubmodule binaryTree binaryTree_isTree binaryRoot complexHarmonicWeight ℂ),
      F₁ ≠ ⊥ ∧ F₂ ≠ ⊥ ∧
      Dense (F₁ : Set (harmonicSubmodule binaryTree binaryTree_isTree binaryRoot
        complexHarmonicWeight ℂ)) ∧
      Dense (F₂ : Set (harmonicSubmodule binaryTree binaryTree_isTree binaryRoot
        complexHarmonicWeight ℂ)) ∧
      (∀ f ∈ F₁, (f : BinaryTreeVertex → ℂ) = 0 ∨
        IsUniversal binaryTree binaryTree_isTree binaryRoot
          fairTransitionWeight fairTransitionWeight_pos fairTransitionWeight_sum
          (f : BinaryTreeVertex → ℂ)) ∧
      (∀ f ∈ F₂, (f : BinaryTreeVertex → ℂ) = 0 ∨
        IsUniversal binaryTree binaryTree_isTree binaryRoot
          fairTransitionWeight fairTransitionWeight_pos fairTransitionWeight_sum
          (f : BinaryTreeVertex → ℂ)) ∧
      F₁ ⊓ F₂ = ⊥ := by
  obtain ⟨F₁, F₂, hF₁_dense, hF₂_dense, hF₁_u, hF₂_u, hinf⟩ :=
    exists_two_dense_submodules_universal binaryTree binaryTree_isTree binaryRoot
      binaryTree_childrenFinset_card fairTransitionWeight fairTransitionWeight_pos
      fairTransitionWeight_sum complexHarmonicWeight complexHarmonicWeight_ne
      complexHarmonicWeight_sum (E := ℂ)
  exact ⟨F₁, F₂,
    dense_submodule_ne_bot binaryTree binaryTree_isTree binaryRoot binaryTree_childrenFinset_card
      complexHarmonicWeight complexHarmonicWeight_sum F₁ hF₁_dense,
    dense_submodule_ne_bot binaryTree binaryTree_isTree binaryRoot binaryTree_childrenFinset_card
      complexHarmonicWeight complexHarmonicWeight_sum F₂ hF₂_dense,
    hF₁_dense, hF₂_dense, hF₁_u, hF₂_u, hinf⟩

end Papers.arxiv_2201_00268
