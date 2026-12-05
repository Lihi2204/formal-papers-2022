module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangdong Wen, "A symmetric chain
   decomposition of $L(5,n)$", arXiv:2212.02700, https://arxiv.org/abs/2212.02700. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_02700.GenSeries1to3
public import Papers.arxiv_2212_02700.GenSeries4to6
public import Papers.arxiv_2212_02700.GenSeries7to9
public import Papers.arxiv_2212_02700.RationalIdentity

import Mathlib.Tactic.Linarith

/-!
# Symmetric Chain Decomposition of $L(5, n)$ and Stanley's Conjecture for $\min(m, n) = 5$

This module completes the formalization of Xiangdong Wen, *"A symmetric chain decomposition of
$L(5, n)$"* (`arXiv:2212.02700`):

1. **Generating function identity (`sum_famSeries_eq_generatingSeries`)**: Combines the closed-form
   generating series evaluations for $C_1, \dots, C_9$ (`toK6_fam1Series`..`toK6_fam9Series`) with
   the Section 4 rational identity (`sum_famRat_eq_generatingSeries_K6`) and injectivity of
   `toK6 : PS6 →+* K6` to prove
   $$\sum_{r=1}^9 \sum_{n=0}^\infty \sum_{\vec{a} \in C_r(n)} w(\vec{a}) = F(x_0, \dots, x_5).$$
2. **Exact partition of $L(5, n)$ and explicit SCD (`scdL5n`, `isSymmetricChainDecomp_scdL5n`)**:
   Extracts the coefficient of each monomial $w(\vec{a})$ to show that every $\vec{a} \in L(5, n)$
   belongs to the support of a unique rectangular chain grid across $C_1, \dots, C_9$, and assembles
   the peeled symmetric chains of all grids into an explicit `Order.IsSymmetricChainDecomp` of
   `YoungLattice 5 n` of top rank `5 * n`.
3. **Stanley's conjecture for $\min(m, n) = 5$ (`exists_isSymmetricChainDecomp_of_min_eq_five`)**:
   Constructs the rank-preserving transpose order isomorphism
   `YoungLattice.transposeIso : YoungLattice m n ≃o YoungLattice n m` via `YoungDiagram.transpose`
   and transports `scdL5n` along `Order.OrderIso.isSymmetricChainDecomp_map` to establish an SCD
   of $L(m, n)$ whenever $\min(m, n) = 5$.

## Main declarations

- `Papers.arxiv_2212_02700.sum_famSeries_eq_generatingSeries`.
- `Papers.arxiv_2212_02700.scdL5n` and `Papers.arxiv_2212_02700.isSymmetricChainDecomp_scdL5n`.
- `Papers.arxiv_2212_02700.YoungLattice.transposeIso` and
  `Papers.arxiv_2212_02700.YoungLattice.rank_transposeIso`.
- `Papers.arxiv_2212_02700.exists_isSymmetricChainDecomp_of_min_eq_five`.

## Source correspondence

Source file: `main.tex` (`arXiv:2212.02700`, Abstract and
Sections 1–4).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_02700

/-! ### Section 4 generating function identity in `PS6` -/

/-- The sum of the six-variable generating series of the nine parallel chain families
$C_1, \dots, C_9$ equals the full generating series `YoungLattice.generatingSeries 5` of
$\bigsqcup_{n \ge 0} L(5, n)$. -/
theorem sum_famSeries_eq_generatingSeries :
    fam1Series + fam2Series + fam3Series + fam4Series + fam5Series +
      fam6Series + fam7Series + fam8Series + fam9Series =
      YoungLattice.generatingSeries 5 := by
  apply toK6_injective
  simp only [map_add, toK6_fam1Series, toK6_fam2Series, toK6_fam3Series, toK6_fam4Series,
    toK6_fam5Series, toK6_fam6Series, toK6_fam7Series, toK6_fam8Series, toK6_fam9Series]
  rw [sum_famRat_eq_generatingSeries_K6, toK6_generatingSeries]

/-! ### Assembling a symmetric chain decomposition from a multiplicity-1 grid partition -/

/-- If a finite family of `RectChainGrid 5 n` grids covers every element of `YoungLattice 5 n`
with exact multiplicity `1`, then the union of their peeled chain sets is a symmetric chain
decomposition of `YoungLattice 5 n` of top rank `5 * n`. -/
private lemma isSymmetricChainDecomp_of_gridPartition {α : Type*} {n : ℕ}
    (grids : Finset α) (H M : α → ℕ)
    (G : ∀ g ∈ grids, RectChainGrid 5 n (H g) (M g))
    (hpart : ∀ a : YoungLattice 5 n,
      (grids.attach.filter fun g ↦ a ∈ (G g.1 g.2).support).card = 1) :
    Order.IsSymmetricChainDecomp YoungLattice.rank (5 * n)
      (grids.attach.biUnion fun g ↦ (G g.1 g.2).chains) := by
  classical
  rw [Order.isSymmetricChainDecomp_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro C hC
    rw [Finset.mem_biUnion] at hC
    rcases hC with ⟨g, _, hCg⟩
    exact (G g.1 g.2).isSymmetricChain_of_mem_chains hCg
  · intro C₁ hC₁ C₂ hC₂ hne
    rw [Finset.mem_coe, Finset.mem_biUnion] at hC₁ hC₂
    rcases hC₁ with ⟨g₁, _, hC₁g⟩
    rcases hC₂ with ⟨g₂, _, hC₂g⟩
    by_cases hg : g₁ = g₂
    · subst hg
      exact (G g₁.1 g₁.2).pairwiseDisjoint_chains hC₁g hC₂g hne
    · change Disjoint C₁ C₂
      rw [Finset.disjoint_left]
      intro a ha₁ ha₂
      have hsup₁ : a ∈ (G g₁.1 g₁.2).support := by
        rw [← (G g₁.1 g₁.2).biUnion_chains, Finset.mem_biUnion]
        exact ⟨C₁, hC₁g, ha₁⟩
      have hsup₂ : a ∈ (G g₂.1 g₂.2).support := by
        rw [← (G g₂.1 g₂.2).biUnion_chains, Finset.mem_biUnion]
        exact ⟨C₂, hC₂g, ha₂⟩
      let S := grids.attach.filter fun g ↦ a ∈ (G g.1 g.2).support
      have hsub : ({g₁, g₂} : Finset {x // x ∈ grids}) ⊆ S := by
        intro g hgm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hgm
        rcases hgm with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hsup₁⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hsup₂⟩
      have hcard : 2 ≤ S.card := by
        calc 2 = ({g₁, g₂} : Finset {x // x ∈ grids}).card := (Finset.card_pair hg).symm
          _ ≤ S.card := Finset.card_le_card hsub
      have h1 : S.card = 1 := hpart a
      omega
  · ext a
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    have hpos : 0 < (grids.attach.filter fun g ↦ a ∈ (G g.1 g.2).support).card := by
      rw [hpart a]; omega
    obtain ⟨g, hg⟩ := Finset.card_pos.mp hpos
    have hsup : a ∈ (G g.1 g.2).support := (Finset.mem_filter.mp hg).2
    rw [← (G g.1 g.2).biUnion_chains, Finset.mem_biUnion] at hsup
    rcases hsup with ⟨C, hC, haC⟩
    exact ⟨C, ⟨g, Finset.mem_attach _ _, hC⟩, haC⟩

/-! ### Unified grid collection across families $C_1, \dots, C_9$ -/

/-- Tagged parameter indexing a rectangular chain grid in one of the nine families
$C_1, \dots, C_9$ at size `n`. -/
inductive GridTag (n : ℕ) where
  | f1 : Fin (n + 1) × Fin (n + 1) × Fin (n + 1) → GridTag n
  | f2 : Fin (n + 1) × Fin (n + 1) × Fin (n + 1) → GridTag n
  | f3 : Fin 2 × Fin (n + 1) × Fin (n + 1) × Fin (n + 1) → GridTag n
  | f4 : Fin 2 × Fin (n + 1) × Fin (n + 1) × Fin (n + 1) → GridTag n
  | f5 : Fin 2 × Fin (n + 1) × Fin (n + 1) × Fin (n + 1) → GridTag n
  | f6 : Fin 2 × Fin (n + 1) × Fin (n + 1) × Fin (n + 1) → GridTag n
  | f7 : Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1) → GridTag n
  | f8 : Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1) → GridTag n
  | f9 : Fin (n + 1) × Fin (n + 1) × Fin (n + 1) → GridTag n
  deriving DecidableEq

/-- The finite set of all tagged rectangular chain grids across families $C_1, \dots, C_9$
for `YoungLattice 5 n`. -/
def allGridsFinset (n : ℕ) : Finset (GridTag n) :=
  (fam1GridSet n).image GridTag.f1 ∪
  (fam2GridSet n).image GridTag.f2 ∪
  (fam3GridSet n).image GridTag.f3 ∪
  (fam4GridSet n).image GridTag.f4 ∪
  (fam5GridSet n).image GridTag.f5 ∪
  (fam6GridSet n).image GridTag.f6 ∪
  (fam7GridSet n).image GridTag.f7 ∪
  (fam8GridSet n).image GridTag.f8 ∪
  (fam9GridSet n).image GridTag.f9

/-- Number of parallel chains (rows) in the rectangular grid indexed by `t : GridTag n`. -/
def allGridH (n : ℕ) : GridTag n → ℕ
  | .f1 g => g.2.2.val + 1
  | .f2 g => g.2.2.val + 1
  | .f3 g => 2 * g.2.2.2.val + g.1.val + 1
  | .f4 g => 2 * g.2.2.2.val + g.1.val + 1
  | .f5 g => 2 * g.2.2.2.val + g.1.val + 1
  | .f6 g => 2 * g.2.2.2.val + g.1.val + 1
  | .f7 g => 2 * (g.2.2.1.val - 2 * g.2.2.2.val) + 1
  | .f8 g => 2 * (g.2.2.1.val - 2 * g.2.2.2.val) + 1
  | .f9 g => 2 * (g.2.1.val - 2 * g.2.2.val) + 1

/-- Length (columns) of each parallel chain in the rectangular grid indexed by `t : GridTag n`. -/
def allGridM (n : ℕ) : GridTag n → ℕ
  | .f1 g => chain1Len n g.1.val g.2.1.val g.2.2.val
  | .f2 g => chain2Len n g.1.val g.2.1.val g.2.2.val
  | .f3 g => chain3Len n g.1.val g.2.1.val g.2.2.1.val g.2.2.2.val
  | .f4 g => chain4Len n g.1.val g.2.1.val g.2.2.1.val g.2.2.2.val
  | .f5 g => chain5Len n g.1.val g.2.1.val g.2.2.1.val g.2.2.2.val
  | .f6 g => chain6Len n g.1.val g.2.1.val g.2.2.1.val g.2.2.2.val
  | .f7 g => chain7Len n g.1.val g.2.1.val
  | .f8 g => chain8Len n g.1.val g.2.1.val
  | .f9 g => chain9Len n g.1.val

private lemma mem_fam_of_mem_allGrids {n : ℕ} {t : GridTag n} (ht : t ∈ allGridsFinset n) :
    match t with
    | .f1 g => g ∈ fam1GridSet n
    | .f2 g => g ∈ fam2GridSet n
    | .f3 g => g ∈ fam3GridSet n
    | .f4 g => g ∈ fam4GridSet n
    | .f5 g => g ∈ fam5GridSet n
    | .f6 g => g ∈ fam6GridSet n
    | .f7 g => g ∈ fam7GridSet n
    | .f8 g => g ∈ fam8GridSet n
    | .f9 g => g ∈ fam9GridSet n := by
  cases t <;> simp only [allGridsFinset, Finset.mem_union, Finset.mem_image,
    reduceCtorEq, and_false, exists_false, or_false, false_or, GridTag.f1.injEq,
    GridTag.f2.injEq, GridTag.f3.injEq, GridTag.f4.injEq, GridTag.f5.injEq,
    GridTag.f6.injEq, GridTag.f7.injEq, GridTag.f8.injEq, GridTag.f9.injEq,
    exists_eq_right] at ht ⊢ <;> exact ht

/-- The `RectChainGrid 5 n` associated to each tagged grid `t ∈ allGridsFinset n`. -/
def allGrid (n : ℕ) (t : GridTag n) (ht : t ∈ allGridsFinset n) :
    RectChainGrid 5 n (allGridH n t) (allGridM n t) :=
  match t with
  | .f1 g => fam1GridOf n g (mem_fam_of_mem_allGrids ht)
  | .f2 g => fam2GridOf n g (mem_fam_of_mem_allGrids ht)
  | .f3 g => fam3GridOf n g (mem_fam_of_mem_allGrids ht)
  | .f4 g => fam4GridOf n g (mem_fam_of_mem_allGrids ht)
  | .f5 g => fam5GridOf n g (mem_fam_of_mem_allGrids ht)
  | .f6 g => fam6GridOf n g (mem_fam_of_mem_allGrids ht)
  | .f7 g => fam7GridOf n g (mem_fam_of_mem_allGrids ht)
  | .f8 g => fam8GridOf n g (mem_fam_of_mem_allGrids ht)
  | .f9 g => fam9GridOf n g (mem_fam_of_mem_allGrids ht)

private lemma card_filter_attach_image {α β : Type*} [DecidableEq α]
    (s : Finset β) (S : Finset α) (f : β → α) (hf : Function.Injective f)
    (hsub : s.image f ⊆ S) (P : {x // x ∈ S} → Prop) [DecidablePred P]
    (Q : {y // y ∈ s} → Prop) [DecidablePred Q]
    (hPQ : ∀ y (hy : y ∈ s), P ⟨f y, hsub (Finset.mem_image_of_mem f hy)⟩ ↔ Q ⟨y, hy⟩) :
    (S.attach.filter fun x ↦ x.1 ∈ s.image f ∧ P x).card =
      (s.attach.filter Q).card := by
  symm
  refine Finset.card_bij
    (fun y _ ↦ ⟨f y.1, hsub (Finset.mem_image_of_mem f y.2)⟩) ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hy ⊢
    exact ⟨Finset.mem_image_of_mem f y.2, (hPQ y.1 y.2).mpr hy⟩
  · intro y₁ _ y₂ _ hEq
    exact Subtype.ext (hf (congrArg Subtype.val hEq))
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_image] at hx
    rcases hx with ⟨⟨y, hy, hfy⟩, hPx⟩
    refine ⟨⟨y, hy⟩, ?_, Subtype.ext hfy⟩
    simp only [Finset.mem_filter, Finset.mem_attach, true_and]
    rw [← hPQ y hy]
    have hsubEq : (⟨f y, hsub (Finset.mem_image_of_mem f hy)⟩ : {x // x ∈ S}) = x :=
      Subtype.ext hfy
    rwa [hsubEq]

private lemma card_filter_attach_union {α : Type*} [DecidableEq α]
    (A B S : Finset α) (hdisj : Disjoint A B)
    (P : {x // x ∈ S} → Prop) [DecidablePred P] :
    (S.attach.filter fun x ↦ x.1 ∈ A ∪ B ∧ P x).card =
      (S.attach.filter fun x ↦ x.1 ∈ A ∧ P x).card +
      (S.attach.filter fun x ↦ x.1 ∈ B ∧ P x).card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_attach, true_and]
    tauto
  · rw [Finset.disjoint_filter]
    intro x _ hA hB
    exact Finset.disjoint_left.mp hdisj hA.1 hB.1

private lemma card_filter_allGrids_eq_sum (n : ℕ) (a : YoungLattice 5 n) :
    ((allGridsFinset n).attach.filter fun g ↦ a ∈ (allGrid n g.1 g.2).support).card =
      ((fam1GridSet n).attach.filter fun g ↦ a ∈ (fam1GridOf n g.1 g.2).support).card +
      ((fam2GridSet n).attach.filter fun g ↦ a ∈ (fam2GridOf n g.1 g.2).support).card +
      ((fam3GridSet n).attach.filter fun g ↦ a ∈ (fam3GridOf n g.1 g.2).support).card +
      ((fam4GridSet n).attach.filter fun g ↦ a ∈ (fam4GridOf n g.1 g.2).support).card +
      ((fam5GridSet n).attach.filter fun g ↦ a ∈ (fam5GridOf n g.1 g.2).support).card +
      ((fam6GridSet n).attach.filter fun g ↦ a ∈ (fam6GridOf n g.1 g.2).support).card +
      ((fam7GridSet n).attach.filter fun g ↦ a ∈ (fam7GridOf n g.1 g.2).support).card +
      ((fam8GridSet n).attach.filter fun g ↦ a ∈ (fam8GridOf n g.1 g.2).support).card +
      ((fam9GridSet n).attach.filter fun g ↦ a ∈ (fam9GridOf n g.1 g.2).support).card := by
  let S := allGridsFinset n
  let P : {x // x ∈ S} → Prop := fun g ↦ a ∈ (allGrid n g.1 g.2).support
  have htop : (S.attach.filter P).card = (S.attach.filter fun g ↦ g.1 ∈ S ∧ P g).card := by
    congr 1; ext g; simp
  rw [htop]
  let S₁ := (fam1GridSet n).image GridTag.f1
  let S₂ := (fam2GridSet n).image GridTag.f2
  let S₃ := (fam3GridSet n).image GridTag.f3
  let S₄ := (fam4GridSet n).image GridTag.f4
  let S₅ := (fam5GridSet n).image GridTag.f5
  let S₆ := (fam6GridSet n).image GridTag.f6
  let S₇ := (fam7GridSet n).image GridTag.f7
  let S₈ := (fam8GridSet n).image GridTag.f8
  let S₉ := (fam9GridSet n).image GridTag.f9
  change (S.attach.filter fun g ↦ g.1 ∈ S₁ ∪ S₂ ∪ S₃ ∪ S₄ ∪ S₅ ∪ S₆ ∪ S₇ ∪ S₈ ∪ S₉ ∧ P g).card = _
  have hdisj : ∀ {A B : Finset (GridTag n)},
      (∀ x ∈ A, ∀ y ∈ B, x ≠ y) → Disjoint A B := fun h ↦
    Finset.disjoint_left.mpr fun x hxA hxB ↦ h x hxA x hxB rfl
  rw [card_filter_attach_union _ S₉ S (hdisj fun x hx y hy ↦ by
        simp only [S₁, S₂, S₃, S₄, S₅, S₆, S₇, S₈, S₉, Finset.mem_union, Finset.mem_image] at hx hy
        rcases hy with ⟨_, _, rfl⟩
        rcases hx with (((((((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) |
          ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) <;> simp)]
  rw [card_filter_attach_union _ S₈ S (hdisj fun x hx y hy ↦ by
        simp only [S₁, S₂, S₃, S₄, S₅, S₆, S₇, S₈, Finset.mem_union, Finset.mem_image] at hx hy
        rcases hy with ⟨_, _, rfl⟩
        rcases hx with ((((((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) |
          ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) <;> simp)]
  rw [card_filter_attach_union _ S₇ S (hdisj fun x hx y hy ↦ by
        simp only [S₁, S₂, S₃, S₄, S₅, S₆, S₇, Finset.mem_union, Finset.mem_image] at hx hy
        rcases hy with ⟨_, _, rfl⟩
        rcases hx with (((((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) |
          ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) <;> simp)]
  rw [card_filter_attach_union _ S₆ S (hdisj fun x hx y hy ↦ by
        simp only [S₁, S₂, S₃, S₄, S₅, S₆, Finset.mem_union, Finset.mem_image] at hx hy
        rcases hy with ⟨_, _, rfl⟩
        rcases hx with ((((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) |
          ⟨_, _, rfl⟩) <;> simp)]
  rw [card_filter_attach_union _ S₅ S (hdisj fun x hx y hy ↦ by
        simp only [S₁, S₂, S₃, S₄, S₅, Finset.mem_union, Finset.mem_image] at hx hy
        rcases hy with ⟨_, _, rfl⟩
        rcases hx with (((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) <;> simp)]
  rw [card_filter_attach_union _ S₄ S (hdisj fun x hx y hy ↦ by
        simp only [S₁, S₂, S₃, S₄, Finset.mem_union, Finset.mem_image] at hx hy
        rcases hy with ⟨_, _, rfl⟩
        rcases hx with ((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) <;> simp)]
  rw [card_filter_attach_union _ S₃ S (hdisj fun x hx y hy ↦ by
        simp only [S₁, S₂, S₃, Finset.mem_union, Finset.mem_image] at hx hy
        rcases hy with ⟨_, _, rfl⟩
        rcases hx with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) <;> simp)]
  rw [card_filter_attach_union S₁ S₂ S (hdisj fun x hx y hy ↦ by
        simp only [S₁, S₂, Finset.mem_image] at hx hy
        rcases hx with ⟨_, _, rfl⟩; rcases hy with ⟨_, _, rfl⟩; simp)]
  have h1 : (S.attach.filter fun g ↦ g.1 ∈ S₁ ∧ P g).card =
      ((fam1GridSet n).attach.filter fun g ↦ a ∈ (fam1GridOf n g.1 g.2).support).card :=
    card_filter_attach_image _ S GridTag.f1 (fun _ _ h ↦ GridTag.f1.inj h)
      (fun x hx ↦ by simp only [S, allGridsFinset, Finset.mem_union]; tauto) P _ (fun _ _ ↦ Iff.rfl)
  have h2 : (S.attach.filter fun g ↦ g.1 ∈ S₂ ∧ P g).card =
      ((fam2GridSet n).attach.filter fun g ↦ a ∈ (fam2GridOf n g.1 g.2).support).card :=
    card_filter_attach_image _ S GridTag.f2 (fun _ _ h ↦ GridTag.f2.inj h)
      (fun x hx ↦ by simp only [S, allGridsFinset, Finset.mem_union]; tauto) P _ (fun _ _ ↦ Iff.rfl)
  have h3 : (S.attach.filter fun g ↦ g.1 ∈ S₃ ∧ P g).card =
      ((fam3GridSet n).attach.filter fun g ↦ a ∈ (fam3GridOf n g.1 g.2).support).card :=
    card_filter_attach_image _ S GridTag.f3 (fun _ _ h ↦ GridTag.f3.inj h)
      (fun x hx ↦ by simp only [S, allGridsFinset, Finset.mem_union]; tauto) P _ (fun _ _ ↦ Iff.rfl)
  have h4 : (S.attach.filter fun g ↦ g.1 ∈ S₄ ∧ P g).card =
      ((fam4GridSet n).attach.filter fun g ↦ a ∈ (fam4GridOf n g.1 g.2).support).card :=
    card_filter_attach_image _ S GridTag.f4 (fun _ _ h ↦ GridTag.f4.inj h)
      (fun x hx ↦ by simp only [S, allGridsFinset, Finset.mem_union]; tauto) P _ (fun _ _ ↦ Iff.rfl)
  have h5 : (S.attach.filter fun g ↦ g.1 ∈ S₅ ∧ P g).card =
      ((fam5GridSet n).attach.filter fun g ↦ a ∈ (fam5GridOf n g.1 g.2).support).card :=
    card_filter_attach_image _ S GridTag.f5 (fun _ _ h ↦ GridTag.f5.inj h)
      (fun x hx ↦ by simp only [S, allGridsFinset, Finset.mem_union]; tauto) P _ (fun _ _ ↦ Iff.rfl)
  have h6 : (S.attach.filter fun g ↦ g.1 ∈ S₆ ∧ P g).card =
      ((fam6GridSet n).attach.filter fun g ↦ a ∈ (fam6GridOf n g.1 g.2).support).card :=
    card_filter_attach_image _ S GridTag.f6 (fun _ _ h ↦ GridTag.f6.inj h)
      (fun x hx ↦ by simp only [S, allGridsFinset, Finset.mem_union]; tauto) P _ (fun _ _ ↦ Iff.rfl)
  have h7 : (S.attach.filter fun g ↦ g.1 ∈ S₇ ∧ P g).card =
      ((fam7GridSet n).attach.filter fun g ↦ a ∈ (fam7GridOf n g.1 g.2).support).card :=
    card_filter_attach_image _ S GridTag.f7 (fun _ _ h ↦ GridTag.f7.inj h)
      (fun x hx ↦ by simp only [S, allGridsFinset, Finset.mem_union]; tauto) P _ (fun _ _ ↦ Iff.rfl)
  have h8 : (S.attach.filter fun g ↦ g.1 ∈ S₈ ∧ P g).card =
      ((fam8GridSet n).attach.filter fun g ↦ a ∈ (fam8GridOf n g.1 g.2).support).card :=
    card_filter_attach_image _ S GridTag.f8 (fun _ _ h ↦ GridTag.f8.inj h)
      (fun x hx ↦ by simp only [S, allGridsFinset, Finset.mem_union]; tauto) P _ (fun _ _ ↦ Iff.rfl)
  have h9 : (S.attach.filter fun g ↦ g.1 ∈ S₉ ∧ P g).card =
      ((fam9GridSet n).attach.filter fun g ↦ a ∈ (fam9GridOf n g.1 g.2).support).card :=
    card_filter_attach_image _ S GridTag.f9 (fun _ _ h ↦ GridTag.f9.inj h)
      (fun x hx ↦ by simp only [S, allGridsFinset, Finset.mem_union]; tauto) P _ (fun _ _ ↦ Iff.rfl)
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]

/-- Every element `a : YoungLattice 5 n` belongs to the support of a unique rectangular chain grid
across families $C_1, \dots, C_9$. -/
theorem card_filter_allGrids_eq_one (n : ℕ) (a : YoungLattice 5 n) :
    ((allGridsFinset n).attach.filter fun g ↦ a ∈ (allGrid n g.1 g.2).support).card = 1 := by
  have hcoeff := congrArg (MvPowerSeries.coeff (toExp a.gapTuple)) sum_famSeries_eq_generatingSeries
  simp only [map_add, coeff_fam1Series, coeff_fam2Series, coeff_fam3Series, coeff_fam4Series,
    coeff_fam5Series, coeff_fam6Series, coeff_fam7Series, coeff_fam8Series, coeff_fam9Series,
    YoungLattice.coeff_generatingSeries] at hcoeff
  rw [card_filter_allGrids_eq_sum]
  exact_mod_cast hcoeff

/-! ### Explicit symmetric chain decomposition of $L(5, n)$ -/

/-- Explicit symmetric chain decomposition of `YoungLattice 5 n` obtained by peeling all
rectangular parallel-chain grids across families $C_1, \dots, C_9$. -/
def scdL5n (n : ℕ) : Finset (Finset (YoungLattice 5 n)) :=
  (allGridsFinset n).attach.biUnion fun g ↦ (allGrid n g.1 g.2).chains

/-- **Main Theorem (Xiangdong Wen, `arXiv:2212.02700`)**: for every `n : ℕ`, `scdL5n n` is a
symmetric chain decomposition of Young's lattice `YoungLattice 5 n` of top rank `5 * n`. -/
theorem isSymmetricChainDecomp_scdL5n (n : ℕ) :
    Order.IsSymmetricChainDecomp YoungLattice.rank (5 * n) (scdL5n n) :=
  isSymmetricChainDecomp_of_gridPartition (allGridsFinset n) (allGridH n) (allGridM n)
    (allGrid n) (card_filter_allGrids_eq_one n)

/-! ### Transpose isomorphism and Stanley's conjecture for $\min(m, n) = 5$ -/

namespace YoungLattice

/-- Order isomorphism `YoungLattice m n ≃o YoungLattice n m` induced by Young-diagram
transposition. -/
def transposeIso (m n : ℕ) : YoungLattice m n ≃o YoungLattice n m :=
  (orderIsoYoungDiagram m n).trans <|
    ({ toFun := fun μ ↦
        ⟨μ.1.transpose, fun c hc ↦ by
          have hc' := μ.2 (c.2, c.1) (YoungDiagram.mem_transpose.mp hc)
          exact ⟨hc'.2, hc'.1⟩⟩
       invFun := fun ν ↦
        ⟨ν.1.transpose, fun c hc ↦ by
          have hc' := ν.2 (c.2, c.1) (YoungDiagram.mem_transpose.mp hc)
          exact ⟨hc'.2, hc'.1⟩⟩
       left_inv := fun μ ↦ Subtype.ext (YoungDiagram.transpose_transpose μ.1)
       right_inv := fun ν ↦ Subtype.ext (YoungDiagram.transpose_transpose ν.1)
       map_rel_iff' := fun {μ₁ μ₂} ↦ YoungDiagram.transpose_le_iff } :
      { μ : YoungDiagram // ∀ c ∈ μ, c.1 < m ∧ c.2 < n } ≃o
      { ν : YoungDiagram // ∀ c ∈ ν, c.1 < n ∧ c.2 < m }).trans
    (orderIsoYoungDiagram n m).symm

/-- Transposition preserves the rank function on `YoungLattice`. -/
theorem rank_transposeIso (m n : ℕ) (a : YoungLattice m n) :
    (transposeIso m n a).rank = a.rank := by
  rw [← card_toYoungDiagram, ← card_toYoungDiagram]
  have hEq : toYoungDiagram (transposeIso m n a) = (toYoungDiagram a).transpose := by
    have h := congrArg Subtype.val ((orderIsoYoungDiagram n m).apply_symm_apply
      ⟨(toYoungDiagram a).transpose, fun c hc ↦ by
        have hc' := toYoungDiagram_bounds a (c.2, c.1) (YoungDiagram.mem_transpose.mp hc)
        exact ⟨hc'.2, hc'.1⟩⟩)
    exact h
  rw [hEq, YoungDiagram.card_transpose]

end YoungLattice

/-- **Corollary (Abstract of `arXiv:2212.02700`)**: Stanley's symmetric chain decomposition
conjecture holds for `YoungLattice m n` whenever `min m n = 5`. -/
theorem exists_isSymmetricChainDecomp_of_min_eq_five (m n : ℕ) (h : min m n = 5) :
    ∃ 𝒞 : Finset (Finset (YoungLattice m n)),
      Order.IsSymmetricChainDecomp YoungLattice.rank (m * n) 𝒞 := by
  rcases min_choice m n with hm | hn
  · have hm5 : m = 5 := hm.symm.trans h
    subst hm5
    exact ⟨scdL5n n, isSymmetricChainDecomp_scdL5n n⟩
  · have hn5 : n = 5 := hn.symm.trans h
    subst hn5
    refine ⟨(scdL5n m).map
      (Finset.mapEmbedding (YoungLattice.transposeIso 5 m).toEquiv.toEmbedding).toEmbedding, ?_⟩
    rw [mul_comm]
    exact Order.OrderIso.isSymmetricChainDecomp_map (YoungLattice.transposeIso 5 m)
      (YoungLattice.rank_transposeIso 5 m) (isSymmetricChainDecomp_scdL5n m)

end Papers.arxiv_2212_02700
