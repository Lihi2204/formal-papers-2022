module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Maullin-Sapey, Armin Schwartzman,
   Thomas E. Nichols, "Spatial Confidence Regions for Combinations of Excursion Sets in Image
   Analysis", arXiv:2201.02743 (v1), https://arxiv.org/abs/2201.02743. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Sets.RegularClosed
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Excursion Sets, Signed Set Combinations, and Boundary Partitions

This module formalizes Section 1 and Section 2.1 of Thomas Maullin-Sapey, Armin Schwartzman, and
Thomas E. Nichols, *"Spatial Confidence Regions for Combinations of Excursion Sets in Image
Analysis"* (`arXiv:2201.02743v1`), covering:

1. **Excursion sets and conjunction regions**: individual excursion sets
   $\mathcal{A}_c^i = \{s \in S : \mu^i(s) \geq c\}$, estimated excursion sets
   $\hat{\mathcal{A}}_c^i = \{s \in S : \hat{\mu}_n^i(s) \geq c\}$, their intersections
   $\mathcal{F}_c = \bigcap_{i \in \mathcal{M}} \mathcal{A}_c^i$ and
   $\hat{\mathcal{F}}_c = \bigcap_{i \in \mathcal{M}} \hat{\mathcal{A}}_c^i$, the minimum-field
   representation $\mathcal{F}_c = \{s \in S : \min_{i \in \mathcal{M}} \mu^i(s) \geq c\}$, and the
   condition-specific threshold translation $\mu^i(s) \geq c_i \iff \mu^i(s) - c_i + c \geq c$.
2. **Level sets, signed sets, and regular-closed De Morgan duality**: individual level sets
   $\partial \mathcal{A}_c^i = \{s \in S : \mu^i(s) = c\}$, the conjunction level set
   $\partial \mathcal{F}_c = \{s \in S : \min_{i \in \mathcal{M}} \mu^i(s) = c\}$, the signed set
   operator $B^\delta$ ($B^1 = B$ and $B^{-1} = \overline{B^c}$ for $\delta \in \{-1, 1\}$), and
   the regular-closed De Morgan identity
   $\left(\bigcap_{i \in \mathcal{M}} A_i^{-1}\right)^{-1} = \bigcup_{i \in \mathcal{M}} A_i$.
3. **Boundary partition into sub-manifold segments**: the non-empty power set
   $\mathcal{P}^+(\mathcal{M}) = \mathcal{P}(\mathcal{M}) \setminus \{\emptyset\}$, the active index
   set $\alpha(s) = \{i \in \mathcal{M} : \mu^i(s) = c\}$, the boundary segments
   $$\partial^\alpha \mathcal{F}_c = \partial \mathcal{F}_c \cap
     \left(\bigcap_{i \in \alpha} \partial \mathcal{A}_c^i\right) \cap
     \left(\bigcap_{j \in \mathcal{M} \setminus \alpha} (\partial \mathcal{A}_c^j)^c\right),$$
   their pointwise characterization, pairwise disjointness, and exact partition of
   $\partial \mathcal{F}_c$.
4. **Standardized target and estimator fields**: the standardized functions
   $g^i(s) = (\mu^i(s) - c) / \sigma^i(s)$ and
   $\hat{g}_n^i(s) = (\hat{\mu}_n^i(s) - c) / \sigma^i(s)$
   and their exact preservation of excursion sets, level sets, and boundary segments when
   $\sigma^i(s) > 0$.

## Main declarations

* `Papers.arxiv_2201_02743.nonemptyPowerset`: the set $\mathcal{P}^+(\mathcal{M})$ of non-empty
  subsets of $\mathcal{M}$.
* `Papers.arxiv_2201_02743.excursionSet`, `Papers.arxiv_2201_02743.conjExcursionSet`:
  individual excursion sets $\mathcal{A}_c^i$ and conjunction excursion set $\mathcal{F}_c$.
* `Papers.arxiv_2201_02743.excursionLevelSet`, `Papers.arxiv_2201_02743.conjLevelSet`:
  level sets $\partial \mathcal{A}_c^i$ and $\partial \mathcal{F}_c$.
* `Papers.arxiv_2201_02743.signedSet`: the signed set operation $B^\delta$ ($B^1 = B$,
  $B^{-1} = \overline{B^c}$).
* `Papers.arxiv_2201_02743.boundarySegment`, `Papers.arxiv_2201_02743.activeIndices`:
  boundary segment $\partial^\alpha \mathcal{F}_c$ and active index set at $s \in S$.
* `Papers.arxiv_2201_02743.stdField`, `Papers.arxiv_2201_02743.stdErrorField`:
  standardized field $g^i(s) = (\mu^i(s) - c) / \sigma^i(s)$ and CLT standardized error field
  $G_n^i(s) = (\hat{\mu}_n^i(s) - \mu^i(s)) / (\tau_n \sigma^i(s))$.

## Source correspondence

* Section 1 (, lines 118–129 of `JASA-template.tex`):
  `excursionSet`, `conjExcursionSet`, `conjExcursionSet_eq_setOf_inf_ge`,
  `excursionSet_translate_threshold`.
* Section 2.1 (, lines 146–155 of `JASA-template.tex`):
  `nonemptyPowerset`, `excursionLevelSet`, `conjLevelSet`, `signedSet`,
  `signedSet_neg_one_inter_eq_iUnion`, `boundarySegment`, `activeIndices`,
  `mem_boundarySegment_iff`, `pairwiseDisjoint_boundarySegment`,
  `biUnion_boundarySegment_eq_conjLevelSet`.
* Section 2.2 Remark (, lines 174–177 of `JASA-template.tex`):
  `stdField`, `stdErrorField`, `excursionSet_eq_stdField_ge_zero`,
  `conjExcursionSet_eq_stdField_ge_zero`, `conjLevelSet_eq_stdField_eq_zero`,
  `boundarySegment_eq_stdField`.

## Formalization notes

None in this module.
-/

@[expose] public section

open Filter Function Set Topology

namespace Papers.arxiv_2201_02743

/-! ### Non-empty power set $\mathcal{P}^+(\mathcal{M})$ -/

section NonemptyPowerset

/-- The family $\mathcal{P}^+(\mathcal{M}) = \mathcal{P}(\mathcal{M}) \setminus \{\emptyset\}$ of
non-empty finite subsets of the study-condition index set $\mathcal{M}$. -/
def nonemptyPowerset (ι : Type*) [Fintype ι] : Finset (Finset ι) :=
  Finset.univ.filter Finset.Nonempty

variable {ι : Type*} [Fintype ι]

/-- Definitional unfolding of `nonemptyPowerset`. -/
theorem nonemptyPowerset_def :
    nonemptyPowerset ι = Finset.univ.filter Finset.Nonempty := rfl

@[simp, grind =]
theorem mem_nonemptyPowerset_iff {α : Finset ι} :
    α ∈ nonemptyPowerset ι ↔ α.Nonempty := by
  simp [nonemptyPowerset]

/-- When the study-condition index type $\mathcal{M}$ is non-empty, $\mathcal{P}^+(\mathcal{M})$ is
non-empty. -/
theorem nonemptyPowerset_nonempty [Nonempty ι] : (nonemptyPowerset ι).Nonempty :=
  ⟨Finset.univ, mem_nonemptyPowerset_iff.2 Finset.univ_nonempty⟩

end NonemptyPowerset

/-! ### Excursion sets, level sets, and variable thresholds -/

section ExcursionAndLevelSets

variable {ι S : Type*}

/-- The $i$-th excursion set $\mathcal{A}_c^i = \{s \in S : \mu^i(s) \geq c\}$ of a family of
spatially varying functions $\mu : \mathcal{M} \to S \to \mathbb{R}$ at threshold
$c \in \mathbb{R}$. -/
def excursionSet (μ : ι → S → ℝ) (c : ℝ) (i : ι) : Set S :=
  {s : S | c ≤ μ i s}

/-- Definitional unfolding of `excursionSet`. -/
theorem excursionSet_def (μ : ι → S → ℝ) (c : ℝ) (i : ι) :
    excursionSet μ c i = {s : S | c ≤ μ i s} := rfl

@[simp, grind =]
theorem mem_excursionSet_iff {μ : ι → S → ℝ} {c : ℝ} {i : ι} {s : S} :
    s ∈ excursionSet μ c i ↔ c ≤ μ i s := Iff.rfl

/-- The conjunction excursion set $\mathcal{F}_c = \bigcap_{i \in \mathcal{M}} \mathcal{A}_c^i$
where all target functions simultaneously reach or exceed the threshold $c$. -/
def conjExcursionSet (μ : ι → S → ℝ) (c : ℝ) : Set S :=
  ⋂ i : ι, excursionSet μ c i

/-- Definitional unfolding of `conjExcursionSet`. -/
theorem conjExcursionSet_def (μ : ι → S → ℝ) (c : ℝ) :
    conjExcursionSet μ c = ⋂ i : ι, excursionSet μ c i := rfl

@[simp, grind =]
theorem mem_conjExcursionSet_iff {μ : ι → S → ℝ} {c : ℝ} {s : S} :
    s ∈ conjExcursionSet μ c ↔ ∀ i : ι, c ≤ μ i s := by
  simp [conjExcursionSet]

/-- For a finite non-empty index set $\mathcal{M}$, the conjunction excursion set $\mathcal{F}_c$
coincides with $\{s \in S : \min_{i \in \mathcal{M}} \mu^i(s) \geq c\}$. -/
theorem conjExcursionSet_eq_setOf_inf_ge [Fintype ι] [Nonempty ι] (μ : ι → S → ℝ) (c : ℝ) :
    conjExcursionSet μ c =
      {s : S | c ≤ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ μ i s)} := by
  ext s
  simp [mem_conjExcursionSet_iff, Finset.le_inf'_iff]

/-- Translating each field $\mu^i$ by $c - c_i$ reduces condition-specific thresholds
$\mu^i(s) \geq c_i$ to a common threshold $c$ (corresponding to Section 1, line 128, "substituting
$\{\mu^i\}$ for $\{\mu^i - c + c_i\}$", i.e. $\tilde{\mu}^i = \mu^i - c_i + c$). -/
theorem excursionSet_translate_threshold (μ : ι → S → ℝ) (c : ℝ) (ci : ι → ℝ) (i : ι) :
    excursionSet μ (ci i) i = excursionSet (fun j s ↦ μ j s - ci j + c) c i := by
  ext s
  simp only [mem_excursionSet_iff]
  constructor <;> intro h <;> linarith

/-- Conjunction across condition-specific thresholds $c_i$ is equal to `conjExcursionSet` at a
common threshold $c$ for the translated fields $\tilde{\mu}^i(s) = \mu^i(s) - c_i + c$. -/
theorem iInter_excursionSet_translate_threshold (μ : ι → S → ℝ) (c : ℝ) (ci : ι → ℝ) :
    (⋂ i : ι, excursionSet μ (ci i) i) =
      conjExcursionSet (fun j s ↦ μ j s - ci j + c) c := by
  ext s
  simp only [mem_iInter, mem_conjExcursionSet_iff,
    excursionSet_translate_threshold μ c ci, mem_excursionSet_iff]

/-- The $i$-th level set $\partial \mathcal{A}_c^i = \{s \in S : \mu^i(s) = c\}$. -/
def excursionLevelSet (μ : ι → S → ℝ) (c : ℝ) (i : ι) : Set S :=
  {s : S | μ i s = c}

/-- Definitional unfolding of `excursionLevelSet`. -/
theorem excursionLevelSet_def (μ : ι → S → ℝ) (c : ℝ) (i : ι) :
    excursionLevelSet μ c i = {s : S | μ i s = c} := rfl

@[simp, grind =]
theorem mem_excursionLevelSet_iff {μ : ι → S → ℝ} {c : ℝ} {i : ι} {s : S} :
    s ∈ excursionLevelSet μ c i ↔ μ i s = c := Iff.rfl

/-- Every level set $\partial \mathcal{A}_c^i$ is contained in its excursion set
$\mathcal{A}_c^i$. -/
theorem excursionLevelSet_subset_excursionSet (μ : ι → S → ℝ) (c : ℝ) (i : ι) :
    excursionLevelSet μ c i ⊆ excursionSet μ c i :=
  fun _ hs ↦ hs.symm.le

/-- The conjunction level set
$\partial \mathcal{F}_c = \{s \in S : \min_{i \in \mathcal{M}} \mu^i(s) = c\}$, characterized for
any index set $\mathcal{M}$ by
$(\forall i,\ \mu^i(s) \geq c) \wedge (\exists i,\ \mu^i(s) = c)$. -/
def conjLevelSet (μ : ι → S → ℝ) (c : ℝ) : Set S :=
  {s : S | (∀ i : ι, c ≤ μ i s) ∧ ∃ i : ι, μ i s = c}

/-- Definitional unfolding of `conjLevelSet`. -/
theorem conjLevelSet_def (μ : ι → S → ℝ) (c : ℝ) :
    conjLevelSet μ c = {s : S | (∀ i : ι, c ≤ μ i s) ∧ ∃ i : ι, μ i s = c} := rfl

@[simp, grind =]
theorem mem_conjLevelSet_iff {μ : ι → S → ℝ} {c : ℝ} {s : S} :
    s ∈ conjLevelSet μ c ↔ (∀ i : ι, c ≤ μ i s) ∧ ∃ i : ι, μ i s = c := Iff.rfl

/-- The conjunction level set $\partial \mathcal{F}_c$ is contained in the conjunction excursion
set $\mathcal{F}_c$. -/
theorem conjLevelSet_subset_conjExcursionSet (μ : ι → S → ℝ) (c : ℝ) :
    conjLevelSet μ c ⊆ conjExcursionSet μ c :=
  fun _ hs ↦ mem_conjExcursionSet_iff.2 hs.1

/-- For a finite non-empty index set $\mathcal{M}$, the conjunction level set
$\partial \mathcal{F}_c$ coincides with
$\{s \in S : \min_{i \in \mathcal{M}} \mu^i(s) = c\}$. -/
theorem conjLevelSet_eq_setOf_inf_eq [Fintype ι] [Nonempty ι] (μ : ι → S → ℝ) (c : ℝ) :
    conjLevelSet μ c = {s : S | Finset.univ.inf' Finset.univ_nonempty (fun i ↦ μ i s) = c} := by
  ext s
  simp only [mem_conjLevelSet_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hge, i, rfl⟩
    exact le_antisymm (Finset.inf'_le _ (Finset.mem_univ i))
      ((Finset.le_inf'_iff _ _).2 fun j _ ↦ hge j)
  · intro heq
    have hge : ∀ i : ι, c ≤ μ i s := fun i ↦ heq ▸ Finset.inf'_le _ (Finset.mem_univ i)
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j ↦ μ j s)
    exact ⟨hge, i, hi.symm.trans heq⟩

end ExcursionAndLevelSets

/-! ### Signed sets $B^\delta$ and regular-closed De Morgan duality -/

section SignedSets

variable {S : Type*} [TopologicalSpace S]

/-- For a spatial subset $B \subseteq S$ and a sign $\delta \in \mathbb{Z}$ (typically
$\delta \in \{-1, 1\}$), $B^\delta$ denotes $B$ when $\delta \geq 0$ (in particular $\delta = 1$)
and $\overline{B^c}$ when $\delta < 0$ (in particular $\delta = -1$). -/
def signedSet (B : Set S) (δ : ℤ) : Set S :=
  if 0 ≤ δ then B else closure (Bᶜ)

/-- Definitional unfolding of `signedSet`. -/
theorem signedSet_def (B : Set S) (δ : ℤ) :
    signedSet B δ = if 0 ≤ δ then B else closure (Bᶜ) := rfl

@[simp, grind =]
theorem signedSet_one (B : Set S) : signedSet B 1 = B := by
  simp [signedSet]

@[simp, grind =]
theorem signedSet_neg_one (B : Set S) : signedSet B (-1) = closure (Bᶜ) := by
  simp [signedSet]

/-- The negative signed set $B^{-1} = \overline{B^c}$ equals the complement of the interior
$(B^\circ)^c$. -/
theorem signedSet_neg_one_eq_compl_interior (B : Set S) :
    signedSet B (-1) = (interior B)ᶜ := by
  rw [signedSet_neg_one, closure_compl]

/-- The negative signed set operation $B \mapsto B^{-1} = \overline{B^c}$ reverses set
inclusion. -/
theorem signedSet_neg_one_anti {A B : Set S} (hAB : A ⊆ B) :
    signedSet B (-1) ⊆ signedSet A (-1) := by
  simp only [signedSet_neg_one]
  exact closure_mono (compl_subset_compl.2 hAB)

/-- For a regular closed set $B$ (satisfying $\overline{B^\circ} = B$), applying $(\cdot)^{-1}$
twice recovers $B$: $((B)^{-1})^{-1} = B$. -/
theorem signedSet_neg_one_involutive_of_closure_interior {B : Set S}
    (hB : closure (interior B) = B) :
    signedSet (signedSet B (-1)) (-1) = B := by
  rw [signedSet_neg_one_eq_compl_interior B, signedSet_neg_one, compl_compl, hB]

/-- For any finite family of subsets $\{A_i\}_{i \in \mathcal{M}}$, the double signed complement
$\left(\bigcap_{i \in \mathcal{M}} A_i^{-1}\right)^{-1}$ equals
$\bigcup_{i \in \mathcal{M}} \overline{A_i^\circ}$. -/
theorem signedSet_neg_one_iInter_signedSet_neg_one {ι : Type*} [Finite ι] (A : ι → Set S) :
    signedSet (⋂ i : ι, signedSet (A i) (-1)) (-1) = ⋃ i : ι, closure (interior (A i)) := by
  have heq : (⋂ i : ι, signedSet (A i) (-1)) = (⋃ i : ι, interior (A i))ᶜ := by
    simp only [signedSet_neg_one_eq_compl_interior, compl_iUnion]
  rw [heq, signedSet_neg_one, compl_compl, closure_iUnion_of_finite]

/-- **Regular-closed De Morgan law (Example 2.2).** For any finite family of regular closed sets
$\{A_i\}_{i \in \mathcal{M}}$ satisfying $\overline{A_i^\circ} = A_i$,
$\left(\bigcap_{i \in \mathcal{M}} A_i^{-1}\right)^{-1} = \bigcup_{i \in \mathcal{M}} A_i$. -/
theorem signedSet_neg_one_inter_eq_iUnion {ι : Type*} [Finite ι] (A : ι → Set S)
    (hreg : ∀ i : ι, closure (interior (A i)) = A i) :
    signedSet (⋂ i : ι, signedSet (A i) (-1)) (-1) = ⋃ i : ι, A i := by
  rw [signedSet_neg_one_iInter_signedSet_neg_one]
  exact iUnion_congr hreg

/-- For any sign $\delta \in \{-1, 1\}$ and any regular closed set $B \subseteq S$ satisfying
$\overline{B^\circ} = B$, applying $(\cdot)^{-1}$ to $B^{-\delta}$ yields $B^\delta$. -/
theorem signedSet_neg_one_signedSet_neg {B : Set S} {δ : ℤ}
    (hδ : δ = 1 ∨ δ = -1) (hreg : closure (interior B) = B) :
    signedSet (signedSet B (-δ)) (-1) = signedSet B δ := by
  rcases hδ with rfl | rfl
  · exact signedSet_neg_one_involutive_of_closure_interior hreg
  · simp

/-- For any closed set $B \subseteq S$, the negative signed set $B^{-1} = \overline{B^c}$ is
regular closed. -/
theorem isRegularClosed_signedSet_neg_one {B : Set S} (hB : IsClosed B) :
    TopologicalSpace.IsRegularClosed (signedSet B (-1)) := by
  rw [signedSet_neg_one]
  exact TopologicalSpace.isRegularClosed_closure_compl hB

/-- For any set $B \subseteq S$, the double negative signed set $(B^{-1})^{-1} =
\overline{B^\circ}$ is regular closed. -/
theorem isRegularClosed_signedSet_neg_one_twice (B : Set S) :
    TopologicalSpace.IsRegularClosed (signedSet (signedSet B (-1)) (-1)) := by
  rw [signedSet_neg_one_eq_compl_interior B, signedSet_neg_one, compl_compl]
  exact TopologicalSpace.isRegularClosed_closure_interior B

/-- Regular-closed De Morgan law formulated with `TopologicalSpace.IsRegularClosed`: for any
finite family of regular closed sets $\{A_i\}_{i \in \mathcal{M}}$,
$\left(\bigcap_{i \in \mathcal{M}} A_i^{-1}\right)^{-1} = \bigcup_{i \in \mathcal{M}} A_i$. -/
theorem signedSet_neg_one_inter_eq_iUnion_of_isRegularClosed {ι : Type*} [Finite ι]
    (A : ι → Set S) (hreg : ∀ i : ι, TopologicalSpace.IsRegularClosed (A i)) :
    signedSet (⋂ i : ι, signedSet (A i) (-1)) (-1) = ⋃ i : ι, A i :=
  signedSet_neg_one_inter_eq_iUnion A fun i ↦ TopologicalSpace.isRegularClosed_iff.1 (hreg i)

end SignedSets

/-! ### Boundary partition segments $\partial^\alpha \mathcal{F}_c$ -/

section BoundaryPartition

variable {ι S : Type*}

/-- For a subset $\alpha \subseteq \mathcal{M}$, the boundary segment
$$\partial^\alpha \mathcal{F}_c = \partial \mathcal{F}_c \cap
  \left(\bigcap_{i \in \alpha} \partial \mathcal{A}_c^i\right) \cap
  \left(\bigcap_{j \in \mathcal{M} \setminus \alpha} (\partial \mathcal{A}_c^j)^c\right)$$
consists of the points of $\partial \mathcal{F}_c$ where the threshold $c$ is attained by
$\mu^i(s)$ precisely for $i \in \alpha$. -/
def boundarySegment (μ : ι → S → ℝ) (c : ℝ) (α : Finset ι) : Set S :=
  conjLevelSet μ c ∩ (⋂ i ∈ α, excursionLevelSet μ c i) ∩
    (⋂ j ∉ α, (excursionLevelSet μ c j)ᶜ)

/-- Definitional unfolding of `boundarySegment`. -/
theorem boundarySegment_def (μ : ι → S → ℝ) (c : ℝ) (α : Finset ι) :
    boundarySegment μ c α =
      conjLevelSet μ c ∩ (⋂ i ∈ α, excursionLevelSet μ c i) ∩
        (⋂ j ∉ α, (excursionLevelSet μ c j)ᶜ) := rfl

/-- Every boundary segment $\partial^\alpha \mathcal{F}_c$ is contained in the conjunction level
set $\partial \mathcal{F}_c$. -/
theorem boundarySegment_subset_conjLevelSet (μ : ι → S → ℝ) (c : ℝ) (α : Finset ι) :
    boundarySegment μ c α ⊆ conjLevelSet μ c :=
  fun _ hs ↦ hs.1.1

/-- For $\alpha \in \mathcal{P}^+(\mathcal{M})$, a point $s \in S$ belongs to
$\partial^\alpha \mathcal{F}_c$ if and only if $\mu^i(s) = c$ for all $i \in \alpha$ and
$\mu^j(s) > c$ for all $j \notin \alpha$. -/
theorem mem_boundarySegment_iff {μ : ι → S → ℝ} {c : ℝ} {α : Finset ι} (hα : α.Nonempty) {s : S} :
    s ∈ boundarySegment μ c α ↔
      (∀ i ∈ α, μ i s = c) ∧ (∀ j ∉ α, c < μ j s) := by
  simp only [boundarySegment, mem_inter_iff, mem_conjLevelSet_iff, mem_iInter,
    mem_compl_iff, mem_excursionLevelSet_iff]
  constructor
  · rintro ⟨⟨⟨hge, _⟩, h_in⟩, h_out⟩
    refine ⟨h_in, fun j hj ↦ lt_of_le_of_ne (hge j) (Ne.symm (h_out j hj))⟩
  · rintro ⟨h_in, h_out⟩
    obtain ⟨i₀, hi₀⟩ := hα
    refine ⟨⟨⟨fun i ↦ ?_, ⟨i₀, h_in i₀ hi₀⟩⟩, h_in⟩, fun j hj ↦ (h_out j hj).ne'⟩
    by_cases hi : i ∈ α
    · exact (h_in i hi).symm.le
    · exact (h_out i hi).le

/-- Distinct boundary segments $\partial^\alpha \mathcal{F}_c$ and $\partial^\beta \mathcal{F}_c$
are disjoint. -/
theorem disjoint_boundarySegment {μ : ι → S → ℝ} {c : ℝ} {α β : Finset ι} (hαβ : α ≠ β) :
    Disjoint (boundarySegment μ c α) (boundarySegment μ c β) := by
  rw [Set.disjoint_left]
  intro s hsα hsβ
  apply hαβ
  ext i
  rcases hsα with ⟨⟨_, hα_in⟩, hα_out⟩
  rcases hsβ with ⟨⟨_, hβ_in⟩, hβ_out⟩
  simp only [mem_iInter, mem_compl_iff, mem_excursionLevelSet_iff] at hα_in hα_out hβ_in hβ_out
  exact ⟨fun hiα ↦ by_contra fun hiβ ↦ hβ_out i hiβ (hα_in i hiα),
    fun hiβ ↦ by_contra fun hiα ↦ hα_out i hiα (hβ_in i hiβ)⟩

variable [Fintype ι]

/-- The active index set $\alpha(s) = \{i \in \mathcal{M} : \mu^i(s) = c\}$ of study conditions
attaining the threshold $c$ at spatial location $s \in S$. -/
noncomputable def activeIndices (μ : ι → S → ℝ) (c : ℝ) (s : S) : Finset ι := by
  classical
  exact Finset.univ.filter (fun i ↦ μ i s = c)

@[simp, grind =]
theorem mem_activeIndices_iff {μ : ι → S → ℝ} {c : ℝ} {s : S} {i : ι} :
    i ∈ activeIndices μ c s ↔ μ i s = c := by
  classical
  simp [activeIndices]

/-- At any point $s \in \partial \mathcal{F}_c$, the active index set $\alpha(s)$ is non-empty and
belongs to $\mathcal{P}^+(\mathcal{M})$. -/
theorem activeIndices_mem_nonemptyPowerset {μ : ι → S → ℝ} {c : ℝ} {s : S}
    (hs : s ∈ conjLevelSet μ c) :
    activeIndices μ c s ∈ nonemptyPowerset ι := by
  rw [mem_nonemptyPowerset_iff]
  obtain ⟨_, i, hi⟩ := mem_conjLevelSet_iff.1 hs
  exact ⟨i, mem_activeIndices_iff.2 hi⟩

/-- For any $s \in \partial \mathcal{F}_c$ and $\alpha \subseteq \mathcal{M}$,
$s \in \partial^\alpha \mathcal{F}_c$ if and only if $\alpha = \alpha(s)$. -/
theorem mem_boundarySegment_iff_activeIndices_eq {μ : ι → S → ℝ} {c : ℝ} {s : S}
    (hs : s ∈ conjLevelSet μ c) {α : Finset ι} :
    s ∈ boundarySegment μ c α ↔ activeIndices μ c s = α := by
  simp only [boundarySegment, mem_inter_iff, hs, true_and, mem_iInter,
    mem_compl_iff, mem_excursionLevelSet_iff, Finset.ext_iff, mem_activeIndices_iff]
  constructor
  · rintro ⟨h1, h2⟩ i
    exact ⟨fun hi ↦ by_contra fun hni ↦ h2 i hni hi, fun hi ↦ h1 i hi⟩
  · intro heq
    exact ⟨fun i hi ↦ (heq i).2 hi, fun j hj ↦ (heq j).not.2 hj⟩

/-- Every point $s \in \partial \mathcal{F}_c$ belongs to the boundary segment
$\partial^{\alpha(s)} \mathcal{F}_c$ indexed by its active index set. -/
theorem mem_boundarySegment_activeIndices {μ : ι → S → ℝ} {c : ℝ} {s : S}
    (hs : s ∈ conjLevelSet μ c) :
    s ∈ boundarySegment μ c (activeIndices μ c s) :=
  (mem_boundarySegment_iff_activeIndices_eq hs).2 rfl

/-- The family of boundary segments
$\{\partial^\alpha \mathcal{F}_c\}_{\alpha \in \mathcal{P}^+(\mathcal{M})}$ is pairwise
disjoint. -/
theorem pairwiseDisjoint_boundarySegment (μ : ι → S → ℝ) (c : ℝ) :
    ((nonemptyPowerset ι : Finset (Finset ι)) : Set (Finset ι)).PairwiseDisjoint
      (boundarySegment μ c) :=
  fun _ _ _ _ hne ↦ disjoint_boundarySegment hne

/-- The boundary segments
$\{\partial^\alpha \mathcal{F}_c\}_{\alpha \in \mathcal{P}^+(\mathcal{M})}$ partition the
conjunction level set $\partial \mathcal{F}_c$. -/
theorem biUnion_boundarySegment_eq_conjLevelSet (μ : ι → S → ℝ) (c : ℝ) :
    (⋃ α ∈ nonemptyPowerset ι, boundarySegment μ c α) = conjLevelSet μ c := by
  ext s
  simp only [mem_iUnion, exists_prop]
  constructor
  · rintro ⟨α, _, hs⟩
    exact boundarySegment_subset_conjLevelSet μ c α hs
  · intro hs
    exact ⟨activeIndices μ c s, activeIndices_mem_nonemptyPowerset hs,
      mem_boundarySegment_activeIndices hs⟩

end BoundaryPartition

/-! ### Standardized target, estimator, and CLT error fields -/

section StandardizedFields

variable {ι S : Type*}

/-- The standardized field $g^i(s) = (\mu^i(s) - c) / \sigma^i(s)$ obtained by centering $\mu^i$
at threshold $c$ and scaling by $\sigma^i(s)$ (Remark after Assumption 2.2.1). -/
noncomputable def stdField (μ : ι → S → ℝ) (σ : ι → S → ℝ) (c : ℝ) (i : ι) (s : S) : ℝ :=
  (μ i s - c) / σ i s

/-- Definitional unfolding of `stdField`. -/
theorem stdField_def (μ : ι → S → ℝ) (σ : ι → S → ℝ) (c : ℝ) (i : ι) (s : S) :
    stdField μ σ c i s = (μ i s - c) / σ i s := rfl

/-- The standardized CLT error field
$G_n^i(s) = (\hat{\mu}_n^i(s) - \mu^i(s)) / (\tau_n \sigma^i(s))$ of Assumption 2.2.1. -/
noncomputable def stdErrorField (μHat : ι → S → ℝ) (μ : ι → S → ℝ) (σ : ι → S → ℝ)
    (τ : ℝ) (i : ι) (s : S) : ℝ :=
  (μHat i s - μ i s) / (τ * σ i s)

/-- Definitional unfolding of `stdErrorField`. -/
theorem stdErrorField_def (μHat : ι → S → ℝ) (μ : ι → S → ℝ) (σ : ι → S → ℝ)
    (τ : ℝ) (i : ι) (s : S) :
    stdErrorField μHat μ σ τ i s = (μHat i s - μ i s) / (τ * σ i s) := rfl

/-- The rescaled standardized estimator $\tau^{-1} \hat{g}_n^i(s)$ decomposes as
$\tau^{-1} g^i(s) + G_n^i(s)$. -/
theorem inv_mul_stdField_eq_add_stdErrorField (μHat μ σ : ι → S → ℝ) (c τ : ℝ)
    (i : ι) (s : S) :
    τ⁻¹ * stdField μHat σ c i s =
      τ⁻¹ * stdField μ σ c i s + stdErrorField μHat μ σ τ i s := by
  simp only [stdField, stdErrorField]
  have h1 : (μHat i s - μ i s) / (τ * σ i s) = τ⁻¹ * ((μHat i s - μ i s) / σ i s) := by
    rw [div_mul_eq_div_div_swap, div_eq_inv_mul]
  rw [h1, ← mul_add, ← add_div, sub_add_sub_cancel']

/-- When $\sigma^i(s) > 0$ on $S$, the excursion set $\mathcal{A}_c^i$ equals the zero-threshold
excursion set $\{s \in S : g^i(s) \geq 0\}$ of the standardized field $g^i$. -/
theorem excursionSet_eq_stdField_ge_zero (μ σ : ι → S → ℝ) (c : ℝ) (i : ι)
    (hσ : ∀ s : S, 0 < σ i s) :
    excursionSet μ c i = excursionSet (stdField μ σ c) 0 i := by
  ext s
  simp only [mem_excursionSet_iff, stdField, div_nonneg_iff]
  constructor
  · intro h
    exact Or.inl ⟨sub_nonneg.2 h, (hσ s).le⟩
  · rintro (⟨h, _⟩ | ⟨_, h⟩)
    · exact sub_nonneg.1 h
    · exact False.elim ((hσ s).not_ge h)

/-- When $\sigma^i(s) > 0$ on $S$, the conjunction excursion set $\mathcal{F}_c$ equals
$\{s \in S : \forall i,\ g^i(s) \geq 0\}$. -/
theorem conjExcursionSet_eq_stdField_ge_zero (μ σ : ι → S → ℝ) (c : ℝ)
    (hσ : ∀ i s, 0 < σ i s) :
    conjExcursionSet μ c = conjExcursionSet (stdField μ σ c) 0 := by
  simp only [conjExcursionSet, excursionSet_eq_stdField_ge_zero μ σ c _ (hσ _)]

/-- When $\sigma^i(s) > 0$ on $S$, the level set $\partial \mathcal{A}_c^i$ equals
$\{s \in S : g^i(s) = 0\}$. -/
theorem excursionLevelSet_eq_stdField_eq_zero (μ σ : ι → S → ℝ) (c : ℝ) (i : ι)
    (hσ : ∀ s : S, 0 < σ i s) :
    excursionLevelSet μ c i = excursionLevelSet (stdField μ σ c) 0 i := by
  ext s
  simp only [mem_excursionLevelSet_iff, stdField, div_eq_zero_iff, (hσ s).ne', or_false,
    sub_eq_zero]

/-- When $\sigma^i(s) > 0$ on $S$, the conjunction level set $\partial \mathcal{F}_c$ equals
$\{s \in S : \min_i g^i(s) = 0\}$. -/
theorem conjLevelSet_eq_stdField_eq_zero (μ σ : ι → S → ℝ) (c : ℝ)
    (hσ : ∀ i s, 0 < σ i s) :
    conjLevelSet μ c = conjLevelSet (stdField μ σ c) 0 := by
  ext s
  simp only [mem_conjLevelSet_iff]
  have hge (i : ι) : c ≤ μ i s ↔ 0 ≤ stdField μ σ c i s := by
    simpa using Set.ext_iff.1 (excursionSet_eq_stdField_ge_zero μ σ c i (hσ i)) s
  have heq (i : ι) : μ i s = c ↔ stdField μ σ c i s = 0 := by
    simpa using Set.ext_iff.1 (excursionLevelSet_eq_stdField_eq_zero μ σ c i (hσ i)) s
  simp only [hge, heq]

/-- When $\sigma^i(s) > 0$ on $S$, every boundary segment $\partial^\alpha \mathcal{F}_c$ coincides
with the zero-threshold boundary segment of the standardized field $g^i$. -/
theorem boundarySegment_eq_stdField (μ σ : ι → S → ℝ) (c : ℝ)
    (hσ : ∀ i s, 0 < σ i s) (α : Finset ι) :
    boundarySegment μ c α = boundarySegment (stdField μ σ c) 0 α := by
  simp only [boundarySegment, conjLevelSet_eq_stdField_eq_zero μ σ c hσ,
    excursionLevelSet_eq_stdField_eq_zero μ σ c _ (hσ _)]

end StandardizedFields

end Papers.arxiv_2201_02743
