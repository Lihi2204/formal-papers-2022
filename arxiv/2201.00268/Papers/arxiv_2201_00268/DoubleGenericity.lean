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

public import Papers.arxiv_2201_00268.FrequentUniversality
public import Papers.arxiv_2201_00268.UpperDensityClass

/-!
# Double Algebraic Genericity of Universal Harmonic Functions on Trees

This module proves the main theorems of Konidas on double algebraic genericity for universal
harmonic functions on a locally finite rooted tree $(T, x_0)$ with uniform branching
$\lvert S(x) \rvert \ge 2$ and positive transition weights $q(x, y) > 0$
($\sum_{y \in S(x)} q(x, y) = 1$):

1. **General normed-space theorem**: for any separable complex normed space $E$ and nonzero
   complex harmonic weights $w(x, y) \in \mathbb{C} \setminus \{0\}$
   ($\sum_{y \in S(x)} w(x, y) = 1$), the set $U(T, E) \cup \{0\}$ contains two dense
   $\mathbb{C}$-linear subspaces $F_1, F_2 \subseteq H(T, E)$ with $F_1 \cap F_2 = \{0\}$
   (`exists_two_dense_submodules_universal`).
2. **Classical complex-valued theorems**: specializing to $E = \mathbb{C}$ and $w(x, y) = q(x, y)$
   yields algebraic genericity of $U(T)$ (`exists_dense_submodule_universal_complex`) and double
   algebraic genericity of $U(T)$ (`exists_two_dense_submodules_universal_complex`).

## Main declarations

- `submodule_coe_inter_eq_singleton_zero_of_inf_eq_bot`: converts `F₁ ⊓ F₂ = ⊥` into the
  set-theoretic intersection identity `(F₁ : Set M) ∩ (F₂ : Set M) = {0}`.
- `exists_two_dense_submodules_universal`: double algebraic genericity for $U(T, E)$ when $E$ is a
  separable complex normed space.
- `exists_dense_submodule_universal_complex`: algebraic genericity for $U(T)$ when $E = \mathbb{C}$
  and $w = q$.
- `exists_two_dense_submodules_universal_complex`: double algebraic genericity for $U(T)$ when
  $E = \mathbb{C}$ and $w = q$.

## Source correspondence

Corresponds to `article.tex`:
- Section 1 (unnumbered theorem, algebraic genericity of $U(T)$):
  `exists_dense_submodule_universal_complex`.
- Section 1 (, double algebraic genericity of $U(T)$):
  `exists_two_dense_submodules_universal_complex`.
- Section 3 (final theorem, double algebraic genericity of $U(T, E)$):
  `exists_two_dense_submodules_universal`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set Topology TopologicalSpace

namespace Papers.arxiv_2201_00268

/-- Two submodules $F_1, F_2$ of a module $M$ satisfy $F_1 \sqcap F_2 = \bot$ if and only if
their underlying sets intersect solely at $\{0\}$. -/
theorem submodule_coe_inter_eq_singleton_zero_of_inf_eq_bot {R M : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] (F₁ F₂ : Submodule R M) :
    F₁ ⊓ F₂ = ⊥ ↔ (F₁ : Set M) ∩ (F₂ : Set M) = {0} := by
  rw [Submodule.eq_bot_iff, Set.ext_iff]
  simp only [Submodule.mem_inf, Set.mem_inter_iff, SetLike.mem_coe, Set.mem_singleton_iff]
  exact ⟨fun h x ↦ ⟨fun ⟨h₁, h₂⟩ ↦ h x ⟨h₁, h₂⟩, fun hx ↦ hx ▸ ⟨F₁.zero_mem, F₂.zero_mem⟩⟩,
    fun h x ⟨h₁, h₂⟩ ↦ (h x).mp ⟨h₁, h₂⟩⟩

/-- Double algebraic genericity for the set $U(T, E)$ of universal harmonic functions when $E$ is
a separable complex normed space: there exist two dense $\mathbb{C}$-vector subspaces
$F_1, F_2 \subseteq H(T, E)$ contained in $U(T, E) \cup \{0\}$ such that
$F_1 \cap F_2 = \{0\}$. -/
theorem exists_two_dense_submodules_universal
    {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) [T.LocallyFinite] (x₀ : V)
    (hBranch : ∀ x : V, 2 ≤ (hT.childrenFinset x₀ x).card)
    (q : V → V → ℝ) (hq_pos : ∀ x y, y ∈ hT.childrenFinset x₀ x → 0 < q x y)
    (hq_sum : ∀ x, ∑ y ∈ hT.childrenFinset x₀ x, q x y = 1)
    (w : V → V → ℂ) (hw_ne : ∀ x y, y ∈ hT.childrenFinset x₀ x → w x y ≠ 0)
    (hw_sum : ∀ x, ∑ y ∈ hT.childrenFinset x₀ x, w x y = 1)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [SeparableSpace E] :
    ∃ F₁ F₂ : Submodule ℂ (harmonicSubmodule T hT x₀ w E),
      Dense (F₁ : Set (harmonicSubmodule T hT x₀ w E)) ∧
      Dense (F₂ : Set (harmonicSubmodule T hT x₀ w E)) ∧
      (∀ f ∈ F₁, (f : V → E) = 0 ∨ IsUniversal T hT x₀ q hq_pos hq_sum (f : V → E)) ∧
      (∀ f ∈ F₂, (f : V → E) = 0 ∨ IsUniversal T hT x₀ q hq_pos hq_sum (f : V → E)) ∧
      F₁ ⊓ F₂ = ⊥ := by
  let _ := harmonicSubmoduleMetricSpace T hT x₀ hBranch w E
  by_cases hnt : Nontrivial E
  · obtain ⟨F₁, hF₁_dense, hF₁_fm⟩ :=
      exists_dense_submodule_frequentlyUniversal T hT x₀ hBranch q hq_pos hq_sum w hw_ne hw_sum
        (E := E)
    obtain ⟨F₂, hF₂_dense, hF₂_x⟩ :=
      exists_dense_submodule_upperDensityOne T hT x₀ hBranch q hq_pos hq_sum w hw_ne hw_sum E
    refine ⟨F₁, F₂, hF₁_dense, hF₂_dense, ?_, ?_, ?_⟩
    · intro f hf
      rcases hF₁_fm f hf with h0 | hfm
      · exact Or.inl h0
      · exact Or.inr hfm.isUniversal
    · intro f hf
      rcases hF₂_x f hf with h0 | hx
      · exact Or.inl h0
      · exact Or.inr hx.isUniversal
    · rw [Submodule.eq_bot_iff]
      intro f ⟨hf₁, hf₂⟩
      by_contra hf_ne
      have hcoe_ne : (f : V → E) ≠ 0 := fun h ↦ hf_ne (Subtype.ext h)
      have hfm : IsFrequentlyUniversal T hT x₀ q hq_pos hq_sum (f : V → E) :=
        (hF₁_fm f hf₁).resolve_left hcoe_ne
      have hx : IsUpperDensityOne T hT x₀ q hq_pos hq_sum (f : V → E) :=
        (hF₂_x f hf₂).resolve_left hcoe_ne
      exact Set.disjoint_left.mp
        (disjoint_isFrequentlyUniversal_isUpperDensityOne T hT x₀ q hq_pos hq_sum (E := E))
        hfm hx
  · have hsub : Subsingleton E := not_nontrivial_iff_subsingleton.mp hnt
    have hdense_bot :
        Dense ((⊥ : Submodule ℂ (harmonicSubmodule T hT x₀ w E)) :
          Set (harmonicSubmodule T hT x₀ w E)) := by
      rw [Metric.dense_iff]
      intro f r hr
      refine ⟨0, Metric.mem_ball.mpr ?_, Submodule.zero_mem _⟩
      rw [Subsingleton.elim f 0, dist_self]
      exact hr
    exact ⟨⊥, ⊥, hdense_bot, hdense_bot,
      fun f _ ↦ Or.inl (Subsingleton.elim _ _),
      fun f _ ↦ Or.inl (Subsingleton.elim _ _),
      inf_idem ⊥⟩

/-- Algebraic genericity for the set $U(T)$ of $\mathbb{C}$-valued universal harmonic functions on
a locally finite uniformly branching tree $(T, x_0)$ with positive transition weights $q$:
$U(T) \cup \{0\}$ contains a dense $\mathbb{C}$-vector subspace of $H(T)$. -/
theorem exists_dense_submodule_universal_complex
    {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) [T.LocallyFinite] (x₀ : V)
    (hBranch : ∀ x : V, 2 ≤ (hT.childrenFinset x₀ x).card)
    (q : V → V → ℝ) (hq_pos : ∀ x y, y ∈ hT.childrenFinset x₀ x → 0 < q x y)
    (hq_sum : ∀ x, ∑ y ∈ hT.childrenFinset x₀ x, q x y = 1) :
    ∃ F : Submodule ℂ (harmonicSubmodule T hT x₀ (fun x y ↦ (q x y : ℂ)) ℂ),
      Dense (F : Set (harmonicSubmodule T hT x₀ (fun x y ↦ (q x y : ℂ)) ℂ)) ∧
      ∀ f ∈ F, (f : V → ℂ) = 0 ∨ IsUniversal T hT x₀ q hq_pos hq_sum (f : V → ℂ) :=
  exists_dense_submodule_universal T hT x₀ hBranch q hq_pos hq_sum
    (fun x y ↦ (q x y : ℂ))
    (fun x y hy ↦ Complex.ofReal_ne_zero.mpr (hq_pos x y hy).ne')
    (fun x ↦ by exact_mod_cast hq_sum x)

/-- Double algebraic genericity for the set $U(T)$ of $\mathbb{C}$-valued universal harmonic
functions on a locally finite uniformly branching tree $(T, x_0)$ with positive transition
weights $q$: there exist two dense $\mathbb{C}$-vector subspaces $F_1, F_2 \subseteq H(T)$
contained in $U(T) \cup \{0\}$ such that $F_1 \cap F_2 = \{0\}$. -/
theorem exists_two_dense_submodules_universal_complex
    {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) [T.LocallyFinite] (x₀ : V)
    (hBranch : ∀ x : V, 2 ≤ (hT.childrenFinset x₀ x).card)
    (q : V → V → ℝ) (hq_pos : ∀ x y, y ∈ hT.childrenFinset x₀ x → 0 < q x y)
    (hq_sum : ∀ x, ∑ y ∈ hT.childrenFinset x₀ x, q x y = 1) :
    ∃ F₁ F₂ : Submodule ℂ (harmonicSubmodule T hT x₀ (fun x y ↦ (q x y : ℂ)) ℂ),
      Dense (F₁ : Set (harmonicSubmodule T hT x₀ (fun x y ↦ (q x y : ℂ)) ℂ)) ∧
      Dense (F₂ : Set (harmonicSubmodule T hT x₀ (fun x y ↦ (q x y : ℂ)) ℂ)) ∧
      (∀ f ∈ F₁, (f : V → ℂ) = 0 ∨ IsUniversal T hT x₀ q hq_pos hq_sum (f : V → ℂ)) ∧
      (∀ f ∈ F₂, (f : V → ℂ) = 0 ∨ IsUniversal T hT x₀ q hq_pos hq_sum (f : V → ℂ)) ∧
      F₁ ⊓ F₂ = ⊥ :=
  exists_two_dense_submodules_universal T hT x₀ hBranch q hq_pos hq_sum
    (fun x y ↦ (q x y : ℂ))
    (fun x y hy ↦ Complex.ofReal_ne_zero.mpr (hq_pos x y hy).ne')
    (fun x ↦ by exact_mod_cast hq_sum x)

end Papers.arxiv_2201_00268
