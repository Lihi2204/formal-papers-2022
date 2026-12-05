module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Scott Dahlgren, Zachary Gershkoff,
   Leslie Hogben, Sara Motlaghian, Derek Young, "Inverse eigenvalue and related problems for
   hollow matrices described by graphs", arXiv:2202.02633 (v1),
   https://arxiv.org/abs/2202.02633, DOI: https://doi.org/10.13001/ela.2022.6941. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.MinimumRank
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Papers.arxiv_2202_02633.Spectrum

/-!
# Hollow Symmetric Pattern Classes and Graph Spectral Invariants

This module defines the graph-theoretic pattern classes, spectral invariants, and spectral
arbitrariness predicates of `arXiv:2202.02633v1` on canonical `SimpleGraph` carriers, reusing
`SimpleGraph.symmPattern` ($\mathcal{S}(G)$) and `SimpleGraph.minRank` ($\mathrm{mr}(G)$) from
`PaperLib.Combinatorics.SimpleGraph.MinimumRank`.

## Main declarations

- `Papers.«arxiv-2202.02633».hollowSymmPattern`: hollow symmetric pattern class $\mathcal{S}_0(G)$,
  with closure under negation, nonzero scaling, graph isomorphism, induced subgraphs, disjoint
  unions (`⊕g`), and complete joins (`SimpleGraph.join`).
- Graph spectral invariants: `maxMultiplicity` ($\mathrm{M}(G)$), `minHollowRank`
  ($\mathrm{mr}_0(G)$), `maxHollowNullity` ($\mathrm{M}_0(G)$), `maxHollowRank`
  ($\mathrm{MR}_0(G)$), `maxHollowMultiplicity` ($\mathrm{MM}_0(G)$), `maxPosSemidefNullity`
  ($\mathrm{M}_+(G)$), `minDistinctEigenvalues` ($q(G)$), `minHollowDistinctEigenvalues`
  ($q_0(G)$), `orderedMultiplicityLists` ($\mathbf{m}(G)$), and
  `hollowOrderedMultiplicityLists` ($\mathbf{m}_0(G)$).
- Spectral realization predicates: `IsHollowSpectrallyArbitrary`, `IsBipartiteSpectrallyArbitrary`,
  `bipartiteSymmMultiset`, and `IsPotentiallyHollowOrthogonal`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2202.02633v1`):
- Section 1 (`main.tex`, lines 190--231): $\mathcal{S}_0(G)$, $\mathrm{M}(G)$, $\mathrm{mr}_0(G)$,
  $\mathrm{M}_0(G)$, $\mathrm{MR}_0(G)$, $\mathrm{MM}_0(G)$, $q(G)$, $q_0(G)$, $\mathbf{m}(G)$,
  $\mathbf{m}_0(G)$, and hollow spectrally arbitrary multiplicity lists.
- Section 2 (`main.tex`, lines 288--290): $\mathrm{M}_+(G)$.
- Section 3 (`main.tex`, lines 504--532): bipartite spectrally arbitrary multiplicity lists and
  potentially hollow orthogonal graphs.
-/

public section

namespace Papers.arxiv_2202_02633

open Finset Matrix Polynomial SimpleGraph

/-! ### 1. Hollow Symmetric Matrix Pattern Class (`hollowSymmPattern`) -/

section HollowSymmPattern

/-- The set $\mathcal{S}_0(G)$ of hollow symmetric matrices described by `G`. -/
def hollowSymmPattern {V : Type*} (G : SimpleGraph V) (K : Type*) [Zero K] : Set (Matrix V V K) :=
  { A ∈ G.symmPattern K | IsHollow A }

theorem hollowSymmPattern_def {V : Type*} (G : SimpleGraph V) (K : Type*) [Zero K] :
    hollowSymmPattern G K = { A ∈ G.symmPattern K | IsHollow A } := by
  rfl

@[simp, grind =]
theorem mem_hollowSymmPattern_iff {V : Type*} {G : SimpleGraph V} {K : Type*} [Zero K]
    {A : Matrix V V K} : A ∈ hollowSymmPattern G K ↔ A ∈ G.symmPattern K ∧ IsHollow A := by
  rfl

theorem hollowSymmPattern_subset_symmPattern {V : Type*} (G : SimpleGraph V) (K : Type*)
    [Zero K] : hollowSymmPattern G K ⊆ G.symmPattern K :=
  fun _ h ↦ h.1

theorem adjMatrix_mem_hollowSymmPattern {V : Type*} (G : SimpleGraph V) (K : Type*)
    [DecidableRel G.Adj] [MulZeroOneClass K] [Nontrivial K] :
    G.adjMatrix K ∈ hollowSymmPattern G K :=
  ⟨G.adjMatrix_mem_symmPattern K, isHollow_iff.mpr fun i ↦ by simp⟩

theorem nonempty_hollowSymmPattern {V : Type*} (G : SimpleGraph V) (K : Type*)
    [MulZeroOneClass K] [Nontrivial K] : (hollowSymmPattern G K).Nonempty := by
  classical
  exact ⟨G.adjMatrix K, adjMatrix_mem_hollowSymmPattern G K⟩

theorem neg_mem_hollowSymmPattern_iff {V : Type*} (G : SimpleGraph V) (K : Type*) [AddGroup K]
    {A : Matrix V V K} : -A ∈ hollowSymmPattern G K ↔ A ∈ hollowSymmPattern G K :=
  ⟨fun ⟨hs, hh⟩ ↦ ⟨(G.neg_mem_symmPattern_iff K).mp hs, by simpa using hh.neg⟩,
    fun ⟨hs, hh⟩ ↦ ⟨G.neg_mem_symmPattern K hs, hh.neg⟩⟩

theorem neg_mem_hollowSymmPattern {V : Type*} (G : SimpleGraph V) (K : Type*) [AddGroup K]
    {A : Matrix V V K} (hA : A ∈ hollowSymmPattern G K) : -A ∈ hollowSymmPattern G K :=
  (neg_mem_hollowSymmPattern_iff G K).mpr hA

theorem smul_mem_hollowSymmPattern {V : Type*} (G : SimpleGraph V) (K : Type*)
    [MulZeroClass K] [NoZeroDivisors K] {c : K} (hc : c ≠ 0) {A : Matrix V V K}
    (hA : A ∈ hollowSymmPattern G K) : c • A ∈ hollowSymmPattern G K :=
  ⟨G.smul_mem_symmPattern K hc hA.1, hA.2.smul c⟩

theorem reindex_mem_hollowSymmPattern_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (K : Type*) [Zero K] (e : G ≃g H) {A : Matrix V V K} :
    A.reindex e e ∈ hollowSymmPattern H K ↔ A ∈ hollowSymmPattern G K := by
  rw [mem_hollowSymmPattern_iff, mem_hollowSymmPattern_iff, reindex_mem_symmPattern_iff K e]
  exact and_congr_right fun _ ↦ isHollow_reindex_iff (e : V ≃ W)

theorem mem_hollowSymmPattern_top_iff {V : Type*} (K : Type*) [Zero K] {A : Matrix V V K} :
    A ∈ hollowSymmPattern (⊤ : SimpleGraph V) K ↔
      A.IsSymm ∧ IsHollow A ∧ ∀ i j, i ≠ j → A i j ≠ 0 := by
  rw [mem_hollowSymmPattern_iff, mem_symmPattern_top_iff]; tauto

theorem mem_hollowSymmPattern_bot_iff {V : Type*} (K : Type*) [Zero K] {A : Matrix V V K} :
    A ∈ hollowSymmPattern (⊥ : SimpleGraph V) K ↔ A = 0 := by
  rw [mem_hollowSymmPattern_iff, mem_symmPattern_bot_iff]
  refine ⟨fun ⟨hoff, hdiag⟩ ↦ ?_, fun h ↦ h ▸ ⟨fun _ _ _ ↦ rfl, IsHollow.zero⟩⟩
  ext i j
  rcases eq_or_ne i j with rfl | hij <;> [exact isHollow_iff.mp hdiag i; exact hoff i j hij]

theorem submatrix_mem_symmPattern {V K : Type*} [Zero K] {G : SimpleGraph V}
    {A : Matrix V V K} (hA : A ∈ G.symmPattern K) (s : Set V) :
    A.submatrix Subtype.val Subtype.val ∈ (G.induce s).symmPattern K :=
  ⟨hA.1.submatrix Subtype.val, fun i j hij ↦ hA.2 i.1 j.1 (Subtype.coe_ne_coe.mpr hij)⟩

theorem submatrix_mem_hollowSymmPattern {V K : Type*} [Zero K] {G : SimpleGraph V}
    {A : Matrix V V K} (hA : A ∈ hollowSymmPattern G K) (s : Set V) :
    A.submatrix Subtype.val Subtype.val ∈ hollowSymmPattern (G.induce s) K :=
  ⟨submatrix_mem_symmPattern hA.1 s, hA.2.submatrix Subtype.val⟩

/-- Characterization of matrices in `hollowSymmPattern (G₁ ⊕g G₂) K` as block-diagonal pairs. -/
theorem mem_hollowSymmPattern_sum_iff {V W K : Type*} [Zero K] {G₁ : SimpleGraph V}
    {G₂ : SimpleGraph W} {A : Matrix (V ⊕ W) (V ⊕ W) K} :
    A ∈ hollowSymmPattern (G₁ ⊕g G₂) K ↔
      ∃ (A₁ : Matrix V V K) (A₂ : Matrix W W K),
        A₁ ∈ hollowSymmPattern G₁ K ∧ A₂ ∈ hollowSymmPattern G₂ K ∧
          A = Matrix.fromBlocks A₁ 0 0 A₂ := by
  constructor
  · rintro ⟨⟨hsym, hpat⟩, hhol⟩
    refine ⟨A.submatrix Sum.inl Sum.inl, A.submatrix Sum.inr Sum.inr,
      ⟨⟨hsym.submatrix Sum.inl, fun i j hij ↦ ?_⟩, hhol.submatrix Sum.inl⟩,
      ⟨⟨hsym.submatrix Sum.inr, fun i j hij ↦ ?_⟩, hhol.submatrix Sum.inr⟩, ?_⟩
    · simpa using hpat (.inl i) (.inl j) (Sum.inl_injective.ne hij)
    · simpa using hpat (.inr i) (.inr j) (Sum.inr_injective.ne hij)
    · ext (i | i) (j | j)
      · rfl
      · exact not_ne_iff.mp ((hpat (.inl i) (.inr j) Sum.inl_ne_inr).not.mpr (by simp))
      · exact not_ne_iff.mp ((hpat (.inr i) (.inl j) Sum.inr_ne_inl).not.mpr (by simp))
      · rfl
  · rintro ⟨A₁, A₂, ⟨⟨hs₁, hp₁⟩, hh₁⟩, ⟨⟨hs₂, hp₂⟩, hh₂⟩, rfl⟩
    refine ⟨⟨?_, ?_⟩, hh₁.fromBlocks 0 0 hh₂⟩
    · ext (i | i) (j | j) <;> simp [hs₁.apply, hs₂.apply]
    · rintro (i | i) (j | j) hij
      · simpa using hp₁ i j (fun h ↦ hij (congrArg Sum.inl h))
      · simp
      · simp
      · simpa using hp₂ i j (fun h ↦ hij (congrArg Sum.inr h))

/-- Block matrix construction in `hollowSymmPattern (G.join H) K`. -/
theorem fromBlocks_mem_hollowSymmPattern_join {V W K : Type*} [Zero K] {G : SimpleGraph V}
    {H : SimpleGraph W} {A : Matrix V V K} {D : Matrix W W K} {B : Matrix V W K}
    (hA : A ∈ hollowSymmPattern G K) (hD : D ∈ hollowSymmPattern H K)
    (hB : ∀ i j, B i j ≠ 0) :
    Matrix.fromBlocks A B Bᵀ D ∈ hollowSymmPattern (G.join H) K := by
  refine ⟨⟨?_, ?_⟩, hA.2.fromBlocks B Bᵀ hD.2⟩
  · ext (i | i) (j | j) <;> simp [hA.1.1.apply, hD.1.1.apply]
  · rintro (i | i) (j | j) hij
    · simpa using hA.1.2 i j (fun h ↦ hij (congrArg Sum.inl h))
    · simp [hB i j]
    · simp [hB j i]
    · simpa using hD.1.2 i j (fun h ↦ hij (congrArg Sum.inr h))

end HollowSymmPattern

/-! ### 2. Graph Spectral Invariants -/

section GraphInvariants

private lemma nat_le_sSup {s : Set ℕ} {B : ℕ} (hbdd : ∀ k ∈ s, k ≤ B) {k : ℕ} (hk : k ∈ s) :
    k ≤ sSup s :=
  le_csSup ⟨B, hbdd⟩ hk

private lemma pat_sSup_le_iff {α : Type*} {S : Set α} (hne : S.Nonempty) {f : α → ℕ} {B : ℕ}
    (hbdd : ∀ x ∈ S, f x ≤ B) {k : ℕ} :
    sSup { r : ℕ | ∃ x ∈ S, f x = r } ≤ k ↔ ∀ x ∈ S, f x ≤ k := by
  have hb : BddAbove { r : ℕ | ∃ x ∈ S, f x = r } := ⟨B, by rintro _ ⟨y, hy, rfl⟩; exact hbdd y hy⟩
  exact ⟨fun h x hx ↦ (le_csSup hb ⟨x, hx, rfl⟩).trans h,
    fun h ↦ csSup_le (let ⟨x, hx⟩ := hne; ⟨_, x, hx, rfl⟩) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)⟩

private lemma pat_sSup_mem {α : Type*} {S : Set α} (hne : S.Nonempty) {f : α → ℕ} {B : ℕ}
    (hbdd : ∀ x ∈ S, f x ≤ B) : ∃ x ∈ S, f x = sSup { r : ℕ | ∃ x ∈ S, f x = r } := by
  have hne' : { r : ℕ | ∃ x ∈ S, f x = r }.Nonempty := let ⟨x, hx⟩ := hne; ⟨_, x, hx, rfl⟩
  have hb : BddAbove { r : ℕ | ∃ x ∈ S, f x = r } := ⟨B, fun _ ⟨x, hx, hr⟩ ↦ hr ▸ hbdd x hx⟩
  exact Nat.sSup_mem hne' hb

private lemma le_pat_sSup_iff {α : Type*} {S : Set α} (hne : S.Nonempty) {f : α → ℕ} {B : ℕ}
    (hbdd : ∀ x ∈ S, f x ≤ B) {k : ℕ} :
    k ≤ sSup { r : ℕ | ∃ x ∈ S, f x = r } ↔ ∃ x ∈ S, k ≤ f x := by
  have hb : BddAbove { r : ℕ | ∃ x ∈ S, f x = r } := ⟨B, by rintro _ ⟨y, hy, rfl⟩; exact hbdd y hy⟩
  exact ⟨fun h ↦ let ⟨x, hx, hfx⟩ := pat_sSup_mem hne hbdd; ⟨x, hx, h.trans_eq hfx.symm⟩,
    fun ⟨x, hx, hkx⟩ ↦ hkx.trans (le_csSup hb ⟨x, hx, rfl⟩)⟩

private lemma pat_sInf_mem {α : Type*} {S : Set α} (hne : S.Nonempty) (f : α → ℕ) :
    ∃ x ∈ S, f x = sInf { r : ℕ | ∃ x ∈ S, f x = r } := by
  have hne' : { r : ℕ | ∃ x ∈ S, f x = r }.Nonempty := let ⟨x, hx⟩ := hne; ⟨_, x, hx, rfl⟩
  exact Nat.sInf_mem hne'

private lemma le_pat_sInf_iff {α : Type*} {S : Set α} (hne : S.Nonempty) {f : α → ℕ} {k : ℕ} :
    k ≤ sInf { r : ℕ | ∃ x ∈ S, f x = r } ↔ ∀ x ∈ S, k ≤ f x :=
  ⟨fun h x hx ↦ h.trans (Nat.sInf_le ⟨x, hx, rfl⟩),
    fun h ↦ le_csInf (let ⟨x, hx⟩ := hne; ⟨_, x, hx, rfl⟩) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)⟩

private lemma pat_sInf_le_iff {α : Type*} {S : Set α} (hne : S.Nonempty) {f : α → ℕ} {k : ℕ} :
    sInf { r : ℕ | ∃ x ∈ S, f x = r } ≤ k ↔ ∃ x ∈ S, f x ≤ k :=
  ⟨fun h ↦ let ⟨x, hx, hfx⟩ := pat_sInf_mem hne f; ⟨x, hx, hfx.symm ▸ h⟩,
    fun ⟨x, hx, hxk⟩ ↦ (Nat.sInf_le (s := { r : ℕ | ∃ y ∈ S, f y = r }) ⟨x, hx, rfl⟩).trans hxk⟩

private lemma pat2_sSup_le_iff {α β : Type*} {S : Set α} (hne : S.Nonempty) (b : β)
    {f : α → β → ℕ} {B : ℕ} (hbdd : ∀ x ∈ S, ∀ y, f x y ≤ B) {k : ℕ} :
    sSup { r : ℕ | ∃ x ∈ S, ∃ y, f x y = r } ≤ k ↔ ∀ x ∈ S, ∀ y, f x y ≤ k := by
  have hb : BddAbove { r : ℕ | ∃ x ∈ S, ∃ y, f x y = r } :=
    ⟨B, by rintro _ ⟨z, hz, w, rfl⟩; exact hbdd z hz w⟩
  exact ⟨fun h x hx y ↦ (le_csSup hb ⟨x, hx, y, rfl⟩).trans h,
    fun h ↦ csSup_le (let ⟨x, hx⟩ := hne; ⟨_, x, hx, b, rfl⟩)
      (by rintro _ ⟨x, hx, y, rfl⟩; exact h x hx y)⟩

private lemma pat2_sSup_mem {α β : Type*} {S : Set α} (hne : S.Nonempty) (b : β)
    {f : α → β → ℕ} {B : ℕ} (hbdd : ∀ x ∈ S, ∀ y, f x y ≤ B) :
    ∃ x ∈ S, ∃ y, f x y = sSup { r : ℕ | ∃ x ∈ S, ∃ y, f x y = r } := by
  have hne' : { r : ℕ | ∃ x ∈ S, ∃ y, f x y = r }.Nonempty :=
    let ⟨x, hx⟩ := hne; ⟨_, x, hx, b, rfl⟩
  have hb : BddAbove { r : ℕ | ∃ x ∈ S, ∃ y, f x y = r } :=
    ⟨B, fun _ ⟨x, hx, y, hr⟩ ↦ hr ▸ hbdd x hx y⟩
  exact Nat.sSup_mem hne' hb

private lemma le_pat2_sSup_iff {α β : Type*} {S : Set α} (hne : S.Nonempty) (b : β)
    {f : α → β → ℕ} {B : ℕ} (hbdd : ∀ x ∈ S, ∀ y, f x y ≤ B) {k : ℕ} :
    k ≤ sSup { r : ℕ | ∃ x ∈ S, ∃ y, f x y = r } ↔ ∃ x ∈ S, ∃ y, k ≤ f x y := by
  have hb : BddAbove { r : ℕ | ∃ x ∈ S, ∃ y, f x y = r } :=
    ⟨B, by rintro _ ⟨z, hz, w, rfl⟩; exact hbdd z hz w⟩
  exact ⟨fun h ↦ let ⟨x, hx, y, hxy⟩ := pat2_sSup_mem hne b hbdd; ⟨x, hx, y, h.trans_eq hxy.symm⟩,
    fun ⟨x, hx, y, hk⟩ ↦ hk.trans (le_csSup hb ⟨x, hx, y, rfl⟩)⟩

theorem nonempty_symmPattern_posSemidef {V : Type*} [Finite V] (G : SimpleGraph V) :
    { A ∈ G.symmPattern ℝ | A.PosSemidef }.Nonempty := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  exact ⟨G.lapMatrix ℝ, G.lapMatrix_mem_symmPattern ℝ, posSemidef_lapMatrix ℝ G⟩

variable {V W : Type*} [Fintype V] [Fintype W]

/-! #### 2.1 Maximum Multiplicity $\mathrm{M}(G)$ -/

/-- The **maximum multiplicity** $\mathrm{M}(G)$ across all `A ∈ G.symmPattern ℝ`. -/
noncomputable def maxMultiplicity (G : SimpleGraph V) : ℕ :=
  sSup { k : ℕ | ∃ A ∈ G.symmPattern ℝ, ∃ μ : ℝ, eigenvalueMultiplicity A μ = k }

theorem maxMultiplicity_def (G : SimpleGraph V) :
    maxMultiplicity G =
      sSup { k : ℕ | ∃ A ∈ G.symmPattern ℝ, ∃ μ : ℝ, eigenvalueMultiplicity A μ = k } := by
  rfl

theorem eigenvalueMultiplicity_le_maxMultiplicity {G : SimpleGraph V} {A : Matrix V V ℝ}
    (hA : A ∈ G.symmPattern ℝ) (μ : ℝ) : eigenvalueMultiplicity A μ ≤ maxMultiplicity G := by
  rw [maxMultiplicity_def]
  exact nat_le_sSup (by rintro _ ⟨A, hA, μ, rfl⟩; exact eigenvalueMultiplicity_le_card hA.1 μ)
    ⟨A, hA, μ, rfl⟩

theorem maxMultiplicity_le_iff {G : SimpleGraph V} {k : ℕ} :
    maxMultiplicity G ≤ k ↔ ∀ A ∈ G.symmPattern ℝ, ∀ μ : ℝ, eigenvalueMultiplicity A μ ≤ k := by
  rw [maxMultiplicity_def]
  exact pat2_sSup_le_iff (G.nonempty_symmPattern ℝ) (0 : ℝ)
    fun _ hA μ ↦ eigenvalueMultiplicity_le_card hA.1 μ

theorem le_maxMultiplicity_iff {G : SimpleGraph V} {k : ℕ} :
    k ≤ maxMultiplicity G ↔ ∃ A ∈ G.symmPattern ℝ, ∃ μ : ℝ, k ≤ eigenvalueMultiplicity A μ := by
  rw [maxMultiplicity_def]
  exact le_pat2_sSup_iff (G.nonempty_symmPattern ℝ) (0 : ℝ)
    fun _ hA μ ↦ eigenvalueMultiplicity_le_card hA.1 μ

theorem exists_mem_symmPattern_eigenvalueMultiplicity_eq (G : SimpleGraph V) :
    ∃ A ∈ G.symmPattern ℝ, ∃ μ : ℝ, eigenvalueMultiplicity A μ = maxMultiplicity G := by
  rw [maxMultiplicity_def]
  exact pat2_sSup_mem (G.nonempty_symmPattern ℝ) (0 : ℝ)
    fun _ hA μ ↦ eigenvalueMultiplicity_le_card hA.1 μ

theorem maxMultiplicity_le_card (G : SimpleGraph V) : maxMultiplicity G ≤ Fintype.card V :=
  maxMultiplicity_le_iff.mpr fun _ hA μ ↦ eigenvalueMultiplicity_le_card hA.1 μ

theorem maxMultiplicity_eq_sSup_nullity (G : SimpleGraph V) :
    maxMultiplicity G = sSup { k : ℕ | ∃ A ∈ G.symmPattern ℝ, Fintype.card V - A.rank = k } := by
  classical
  rw [maxMultiplicity_def]; congr 1; ext k
  refine ⟨?_, fun ⟨A, hA, hk⟩ ↦ ⟨A, hA, 0, (eigenvalueMultiplicity_zero hA.1).trans hk⟩⟩
  rintro ⟨A, hA, μ, rfl⟩
  refine ⟨A - μ • (1 : Matrix V V ℝ), ?_, (eigenvalueMultiplicity_eq_sub_rank hA.1 μ).symm⟩
  rw [Matrix.smul_one_eq_diagonal]; exact G.sub_diagonal_mem_symmPattern ℝ hA (fun _ ↦ μ)

theorem exists_mem_symmPattern_nullity_eq (G : SimpleGraph V) :
    ∃ A ∈ G.symmPattern ℝ, Fintype.card V - A.rank = maxMultiplicity G := by
  classical
  obtain ⟨A, hA, μ, hμ⟩ := exists_mem_symmPattern_eigenvalueMultiplicity_eq G
  refine ⟨A - μ • (1 : Matrix V V ℝ), ?_, ?_⟩
  · rw [Matrix.smul_one_eq_diagonal]; exact G.sub_diagonal_mem_symmPattern ℝ hA (fun _ ↦ μ)
  · rw [← eigenvalueMultiplicity_eq_sub_rank hA.1 μ, hμ]

/-- **Rank-nullity duality**: $\mathrm{mr}(G) + \mathrm{M}(G) = |V(G)|$. -/
theorem minRank_add_maxMultiplicity (G : SimpleGraph V) :
    G.minRank ℝ + maxMultiplicity G = Fintype.card V := by
  obtain ⟨A₀, hA₀, hrank₀⟩ := G.exists_mem_symmPattern_rank_eq ℝ
  obtain ⟨A₁, hA₁, _⟩ := exists_mem_symmPattern_nullity_eq G
  have hle₀ : Fintype.card V - G.minRank ℝ ≤ maxMultiplicity G := by
    rw [← hrank₀, ← eigenvalueMultiplicity_zero hA₀.1]
    exact eigenvalueMultiplicity_le_maxMultiplicity hA₀ 0
  have hle₁ := minRank_le hA₁; have hcard := G.minRank_le_card ℝ; omega

theorem maxMultiplicity_iso_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    maxMultiplicity G = maxMultiplicity H := by
  have hmr := minRank_iso_eq e ℝ; have hcard := Fintype.card_congr e.toEquiv
  have hG := minRank_add_maxMultiplicity G; have hH := minRank_add_maxMultiplicity H; omega

/-! #### 2.2 Minimum Hollow Rank $\mathrm{mr}_0(G)$, Hollow Nullity $\mathrm{M}_0(G)$,
and $\mathrm{MR}_0(G)$ -/

/-- The **minimum hollow rank** $\mathrm{mr}_0(G)$ across all `A ∈ hollowSymmPattern G ℝ`. -/
noncomputable def minHollowRank (G : SimpleGraph V) : ℕ :=
  sInf { r : ℕ | ∃ A ∈ hollowSymmPattern G ℝ, A.rank = r }

theorem minHollowRank_def (G : SimpleGraph V) :
    minHollowRank G = sInf { r : ℕ | ∃ A ∈ hollowSymmPattern G ℝ, A.rank = r } := by
  rfl

theorem minHollowRank_le {G : SimpleGraph V} {A : Matrix V V ℝ}
    (hA : A ∈ hollowSymmPattern G ℝ) : minHollowRank G ≤ A.rank := by
  rw [minHollowRank_def]; exact Nat.sInf_le ⟨A, hA, rfl⟩

theorem le_minHollowRank_iff {G : SimpleGraph V} {k : ℕ} :
    k ≤ minHollowRank G ↔ ∀ A ∈ hollowSymmPattern G ℝ, k ≤ A.rank := by
  rw [minHollowRank_def]; exact le_pat_sInf_iff (nonempty_hollowSymmPattern G ℝ)

theorem minHollowRank_le_iff {G : SimpleGraph V} {k : ℕ} :
    minHollowRank G ≤ k ↔ ∃ A ∈ hollowSymmPattern G ℝ, A.rank ≤ k := by
  rw [minHollowRank_def]; exact pat_sInf_le_iff (nonempty_hollowSymmPattern G ℝ)

theorem exists_mem_hollowSymmPattern_rank_eq_minHollowRank (G : SimpleGraph V) :
    ∃ A ∈ hollowSymmPattern G ℝ, A.rank = minHollowRank G := by
  rw [minHollowRank_def]; exact pat_sInf_mem (nonempty_hollowSymmPattern G ℝ) Matrix.rank

theorem minRank_le_minHollowRank (G : SimpleGraph V) : G.minRank ℝ ≤ minHollowRank G :=
  le_minHollowRank_iff.mpr fun _ hA ↦ minRank_le hA.1

theorem minHollowRank_le_card (G : SimpleGraph V) : minHollowRank G ≤ Fintype.card V := by
  obtain ⟨A, hA⟩ := nonempty_hollowSymmPattern G ℝ
  exact (minHollowRank_le hA).trans A.rank_le_card_width

theorem minHollowRank_iso_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    minHollowRank G = minHollowRank H := by
  refine le_antisymm (le_minHollowRank_iff.mpr fun B hB ↦ ?_)
    (le_minHollowRank_iff.mpr fun A hA ↦ ?_)
  · simpa [Matrix.rank_reindex] using
      minHollowRank_le ((reindex_mem_hollowSymmPattern_iff ℝ e.symm).mpr hB)
  · simpa [Matrix.rank_reindex] using
      minHollowRank_le ((reindex_mem_hollowSymmPattern_iff ℝ e).mpr hA)

/-- The **maximum hollow nullity** $\mathrm{M}_0(G)$ across all `A ∈ hollowSymmPattern G ℝ`. -/
noncomputable def maxHollowNullity (G : SimpleGraph V) : ℕ :=
  sSup { k : ℕ | ∃ A ∈ hollowSymmPattern G ℝ, Fintype.card V - A.rank = k }

theorem maxHollowNullity_def (G : SimpleGraph V) :
    maxHollowNullity G =
      sSup { k : ℕ | ∃ A ∈ hollowSymmPattern G ℝ, Fintype.card V - A.rank = k } := by
  rfl

theorem maxHollowNullity_eq_sSup_eigenvalueMultiplicity_zero (G : SimpleGraph V) :
    maxHollowNullity G =
      sSup { k : ℕ | ∃ A ∈ hollowSymmPattern G ℝ, eigenvalueMultiplicity A 0 = k } := by
  rw [maxHollowNullity_def]; congr 1; ext k
  exact ⟨fun ⟨A, hA, hk⟩ ↦ ⟨A, hA, (eigenvalueMultiplicity_zero hA.1.1).trans hk⟩,
    fun ⟨A, hA, hk⟩ ↦ ⟨A, hA, (eigenvalueMultiplicity_zero hA.1.1).symm.trans hk⟩⟩

theorem sub_rank_le_maxHollowNullity {G : SimpleGraph V} {A : Matrix V V ℝ}
    (hA : A ∈ hollowSymmPattern G ℝ) : Fintype.card V - A.rank ≤ maxHollowNullity G := by
  rw [maxHollowNullity_def]
  exact nat_le_sSup (by rintro _ ⟨_, _, rfl⟩; exact Nat.sub_le _ _) ⟨A, hA, rfl⟩

theorem eigenvalueMultiplicity_zero_le_maxHollowNullity {G : SimpleGraph V} {A : Matrix V V ℝ}
    (hA : A ∈ hollowSymmPattern G ℝ) : eigenvalueMultiplicity A 0 ≤ maxHollowNullity G := by
  rw [eigenvalueMultiplicity_zero hA.1.1]; exact sub_rank_le_maxHollowNullity hA

theorem maxHollowNullity_le_iff {G : SimpleGraph V} {k : ℕ} :
    maxHollowNullity G ≤ k ↔ ∀ A ∈ hollowSymmPattern G ℝ, Fintype.card V - A.rank ≤ k := by
  rw [maxHollowNullity_def]
  exact pat_sSup_le_iff (nonempty_hollowSymmPattern G ℝ) (fun _ _ ↦ Nat.sub_le _ _)

theorem le_maxHollowNullity_iff {G : SimpleGraph V} {k : ℕ} :
    k ≤ maxHollowNullity G ↔ ∃ A ∈ hollowSymmPattern G ℝ, k ≤ Fintype.card V - A.rank := by
  rw [maxHollowNullity_def]
  exact le_pat_sSup_iff (nonempty_hollowSymmPattern G ℝ) (fun _ _ ↦ Nat.sub_le _ _)

theorem exists_mem_hollowSymmPattern_nullity_eq (G : SimpleGraph V) :
    ∃ A ∈ hollowSymmPattern G ℝ, Fintype.card V - A.rank = maxHollowNullity G := by
  rw [maxHollowNullity_def]
  exact pat_sSup_mem (nonempty_hollowSymmPattern G ℝ) (fun _ _ ↦ Nat.sub_le _ _)

theorem exists_mem_hollowSymmPattern_eigenvalueMultiplicity_zero_eq (G : SimpleGraph V) :
    ∃ A ∈ hollowSymmPattern G ℝ, eigenvalueMultiplicity A 0 = maxHollowNullity G := by
  obtain ⟨A, hA, hnul⟩ := exists_mem_hollowSymmPattern_nullity_eq G
  exact ⟨A, hA, (eigenvalueMultiplicity_zero hA.1.1).trans hnul⟩

/-- **Hollow rank-nullity duality**: $\mathrm{mr}_0(G) + \mathrm{M}_0(G) = |V(G)|$. -/
theorem minHollowRank_add_maxHollowNullity (G : SimpleGraph V) :
    minHollowRank G + maxHollowNullity G = Fintype.card V := by
  obtain ⟨A₀, hA₀, hrank₀⟩ := exists_mem_hollowSymmPattern_rank_eq_minHollowRank G
  obtain ⟨A₁, hA₁, _⟩ := exists_mem_hollowSymmPattern_nullity_eq G
  have hle₀ : Fintype.card V - minHollowRank G ≤ maxHollowNullity G := by
    rw [← hrank₀]; exact sub_rank_le_maxHollowNullity hA₀
  have hle₁ := minHollowRank_le hA₁; have hcard := minHollowRank_le_card G; omega

theorem maxHollowNullity_le_card (G : SimpleGraph V) : maxHollowNullity G ≤ Fintype.card V := by
  have := minHollowRank_add_maxHollowNullity G; omega

theorem maxHollowNullity_iso_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    maxHollowNullity G = maxHollowNullity H := by
  have hmr := minHollowRank_iso_eq e; have hcard := Fintype.card_congr e.toEquiv
  have hG := minHollowRank_add_maxHollowNullity G
  have hH := minHollowRank_add_maxHollowNullity H; omega

/-- The **maximum hollow rank** $\mathrm{MR}_0(G)$ across all `A ∈ hollowSymmPattern G ℝ`. -/
noncomputable def maxHollowRank (G : SimpleGraph V) : ℕ :=
  sSup { r : ℕ | ∃ A ∈ hollowSymmPattern G ℝ, A.rank = r }

theorem maxHollowRank_def (G : SimpleGraph V) :
    maxHollowRank G = sSup { r : ℕ | ∃ A ∈ hollowSymmPattern G ℝ, A.rank = r } := by
  rfl

theorem rank_le_maxHollowRank {G : SimpleGraph V} {A : Matrix V V ℝ}
    (hA : A ∈ hollowSymmPattern G ℝ) : A.rank ≤ maxHollowRank G := by
  rw [maxHollowRank_def]
  exact nat_le_sSup (by rintro _ ⟨A, _, rfl⟩; exact A.rank_le_card_width) ⟨A, hA, rfl⟩

theorem maxHollowRank_le_iff {G : SimpleGraph V} {k : ℕ} :
    maxHollowRank G ≤ k ↔ ∀ A ∈ hollowSymmPattern G ℝ, A.rank ≤ k := by
  rw [maxHollowRank_def]
  exact pat_sSup_le_iff (nonempty_hollowSymmPattern G ℝ) (fun A _ ↦ A.rank_le_card_width)

theorem le_maxHollowRank_iff {G : SimpleGraph V} {k : ℕ} :
    k ≤ maxHollowRank G ↔ ∃ A ∈ hollowSymmPattern G ℝ, k ≤ A.rank := by
  rw [maxHollowRank_def]
  exact le_pat_sSup_iff (nonempty_hollowSymmPattern G ℝ) (fun A _ ↦ A.rank_le_card_width)

theorem exists_mem_hollowSymmPattern_rank_eq_maxHollowRank (G : SimpleGraph V) :
    ∃ A ∈ hollowSymmPattern G ℝ, A.rank = maxHollowRank G := by
  rw [maxHollowRank_def]
  exact pat_sSup_mem (nonempty_hollowSymmPattern G ℝ) (fun A _ ↦ A.rank_le_card_width)

theorem minHollowRank_le_maxHollowRank (G : SimpleGraph V) :
    minHollowRank G ≤ maxHollowRank G := by
  obtain ⟨A, hA⟩ := nonempty_hollowSymmPattern G ℝ
  exact (minHollowRank_le hA).trans (rank_le_maxHollowRank hA)

theorem maxHollowRank_le_card (G : SimpleGraph V) : maxHollowRank G ≤ Fintype.card V :=
  maxHollowRank_le_iff.mpr fun A _ ↦ A.rank_le_card_width

theorem maxHollowRank_iso_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    maxHollowRank G = maxHollowRank H := by
  refine le_antisymm (maxHollowRank_le_iff.mpr fun A hA ↦ ?_)
    (maxHollowRank_le_iff.mpr fun B hB ↦ ?_)
  · simpa [Matrix.rank_reindex] using
      rank_le_maxHollowRank ((reindex_mem_hollowSymmPattern_iff ℝ e).mpr hA)
  · simpa [Matrix.rank_reindex] using
      rank_le_maxHollowRank ((reindex_mem_hollowSymmPattern_iff ℝ e.symm).mpr hB)

/-! #### 2.3 Maximum Hollow Multiplicity $\mathrm{MM}_0(G)$ and PSD Nullity $\mathrm{M}_+(G)$ -/

/-- The **maximum hollow multiplicity** $\mathrm{MM}_0(G)$ across `hollowSymmPattern G ℝ`. -/
noncomputable def maxHollowMultiplicity (G : SimpleGraph V) : ℕ :=
  sSup { k : ℕ | ∃ A ∈ hollowSymmPattern G ℝ, ∃ μ : ℝ, eigenvalueMultiplicity A μ = k }

theorem maxHollowMultiplicity_def (G : SimpleGraph V) :
    maxHollowMultiplicity G =
      sSup { k : ℕ | ∃ A ∈ hollowSymmPattern G ℝ, ∃ μ : ℝ, eigenvalueMultiplicity A μ = k } := by
  rfl

theorem eigenvalueMultiplicity_le_maxHollowMultiplicity {G : SimpleGraph V} {A : Matrix V V ℝ}
    (hA : A ∈ hollowSymmPattern G ℝ) (μ : ℝ) :
    eigenvalueMultiplicity A μ ≤ maxHollowMultiplicity G := by
  rw [maxHollowMultiplicity_def]
  exact nat_le_sSup (by rintro _ ⟨A, hA, μ, rfl⟩; exact eigenvalueMultiplicity_le_card hA.1.1 μ)
    ⟨A, hA, μ, rfl⟩

theorem maxHollowMultiplicity_le_iff {G : SimpleGraph V} {k : ℕ} :
    maxHollowMultiplicity G ≤ k ↔
      ∀ A ∈ hollowSymmPattern G ℝ, ∀ μ : ℝ, eigenvalueMultiplicity A μ ≤ k := by
  rw [maxHollowMultiplicity_def]
  exact pat2_sSup_le_iff (nonempty_hollowSymmPattern G ℝ) (0 : ℝ)
    fun _ hA μ ↦ eigenvalueMultiplicity_le_card hA.1.1 μ

theorem le_maxHollowMultiplicity_iff {G : SimpleGraph V} {k : ℕ} :
    k ≤ maxHollowMultiplicity G ↔
      ∃ A ∈ hollowSymmPattern G ℝ, ∃ μ : ℝ, k ≤ eigenvalueMultiplicity A μ := by
  rw [maxHollowMultiplicity_def]
  exact le_pat2_sSup_iff (nonempty_hollowSymmPattern G ℝ) (0 : ℝ)
    fun _ hA μ ↦ eigenvalueMultiplicity_le_card hA.1.1 μ

theorem exists_mem_hollowSymmPattern_eigenvalueMultiplicity_eq (G : SimpleGraph V) :
    ∃ A ∈ hollowSymmPattern G ℝ, ∃ μ : ℝ,
      eigenvalueMultiplicity A μ = maxHollowMultiplicity G := by
  rw [maxHollowMultiplicity_def]
  exact pat2_sSup_mem (nonempty_hollowSymmPattern G ℝ) (0 : ℝ)
    fun _ hA μ ↦ eigenvalueMultiplicity_le_card hA.1.1 μ

theorem maxHollowNullity_le_maxHollowMultiplicity (G : SimpleGraph V) :
    maxHollowNullity G ≤ maxHollowMultiplicity G := by
  obtain ⟨A, hA, h0⟩ := exists_mem_hollowSymmPattern_eigenvalueMultiplicity_zero_eq G
  rw [← h0]; exact eigenvalueMultiplicity_le_maxHollowMultiplicity hA 0

theorem maxHollowMultiplicity_le_maxMultiplicity (G : SimpleGraph V) :
    maxHollowMultiplicity G ≤ maxMultiplicity G :=
  maxHollowMultiplicity_le_iff.mpr fun _ hA μ ↦ eigenvalueMultiplicity_le_maxMultiplicity hA.1 μ

theorem maxHollowMultiplicity_le_card (G : SimpleGraph V) :
    maxHollowMultiplicity G ≤ Fintype.card V :=
  (maxHollowMultiplicity_le_maxMultiplicity G).trans (maxMultiplicity_le_card G)

theorem maxHollowMultiplicity_iso_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    maxHollowMultiplicity G = maxHollowMultiplicity H := by
  refine le_antisymm (maxHollowMultiplicity_le_iff.mpr fun A hA μ ↦ ?_)
    (maxHollowMultiplicity_le_iff.mpr fun B hB μ ↦ ?_)
  · simpa using eigenvalueMultiplicity_le_maxHollowMultiplicity
      ((reindex_mem_hollowSymmPattern_iff ℝ e).mpr hA) μ
  · simpa using eigenvalueMultiplicity_le_maxHollowMultiplicity
      ((reindex_mem_hollowSymmPattern_iff ℝ e.symm).mpr hB) μ

/-- The **maximum positive semidefinite nullity** $\mathrm{M}_+(G)$. -/
noncomputable def maxPosSemidefNullity (G : SimpleGraph V) : ℕ :=
  sSup { k : ℕ | ∃ A ∈ G.symmPattern ℝ, A.PosSemidef ∧ Fintype.card V - A.rank = k }

theorem maxPosSemidefNullity_def (G : SimpleGraph V) :
    maxPosSemidefNullity G =
      sSup { k : ℕ | ∃ A ∈ G.symmPattern ℝ, A.PosSemidef ∧ Fintype.card V - A.rank = k } := by
  rfl

private lemma maxPosSemidefNullity_eq_sSup_set (G : SimpleGraph V) :
    maxPosSemidefNullity G = sSup { k : ℕ | ∃ A ∈ { A ∈ G.symmPattern ℝ | A.PosSemidef },
      Fintype.card V - A.rank = k } := by
  rw [maxPosSemidefNullity_def]; congr 1; ext k; simp [and_assoc]

theorem sub_rank_le_maxPosSemidefNullity {G : SimpleGraph V} {A : Matrix V V ℝ}
    (hA : A ∈ G.symmPattern ℝ) (hpsd : A.PosSemidef) :
    Fintype.card V - A.rank ≤ maxPosSemidefNullity G := by
  rw [maxPosSemidefNullity_def]
  exact nat_le_sSup (by rintro _ ⟨_, _, _, rfl⟩; exact Nat.sub_le _ _) ⟨A, hA, hpsd, rfl⟩

theorem maxPosSemidefNullity_le_iff {G : SimpleGraph V} {k : ℕ} :
    maxPosSemidefNullity G ≤ k ↔
      ∀ A ∈ G.symmPattern ℝ, A.PosSemidef → Fintype.card V - A.rank ≤ k := by
  rw [maxPosSemidefNullity_eq_sSup_set,
    pat_sSup_le_iff (nonempty_symmPattern_posSemidef G) (fun _ _ ↦ Nat.sub_le _ _)]
  exact ⟨fun h A hA hp ↦ h A ⟨hA, hp⟩, fun h A hA ↦ h A hA.1 hA.2⟩

theorem le_maxPosSemidefNullity_iff {G : SimpleGraph V} {k : ℕ} :
    k ≤ maxPosSemidefNullity G ↔
      ∃ A ∈ G.symmPattern ℝ, A.PosSemidef ∧ k ≤ Fintype.card V - A.rank := by
  rw [maxPosSemidefNullity_eq_sSup_set,
    le_pat_sSup_iff (nonempty_symmPattern_posSemidef G) (fun _ _ ↦ Nat.sub_le _ _)]
  exact ⟨fun ⟨A, hA, hk⟩ ↦ ⟨A, hA.1, hA.2, hk⟩, fun ⟨A, hA, hp, hk⟩ ↦ ⟨A, ⟨hA, hp⟩, hk⟩⟩

theorem exists_mem_symmPattern_posSemidef_nullity_eq (G : SimpleGraph V) :
    ∃ A ∈ G.symmPattern ℝ, A.PosSemidef ∧ Fintype.card V - A.rank = maxPosSemidefNullity G := by
  obtain ⟨A, hA, heq⟩ :=
    pat_sSup_mem (nonempty_symmPattern_posSemidef G) (fun _ _ ↦ Nat.sub_le _ _)
  exact ⟨A, hA.1, hA.2, heq.trans (maxPosSemidefNullity_eq_sSup_set G).symm⟩

theorem maxPosSemidefNullity_le_maxMultiplicity (G : SimpleGraph V) :
    maxPosSemidefNullity G ≤ maxMultiplicity G :=
  maxPosSemidefNullity_le_iff.mpr fun A hA _ ↦ by
    rw [← eigenvalueMultiplicity_zero hA.1]
    exact eigenvalueMultiplicity_le_maxMultiplicity hA 0

theorem maxPosSemidefNullity_le_card (G : SimpleGraph V) :
    maxPosSemidefNullity G ≤ Fintype.card V :=
  (maxPosSemidefNullity_le_maxMultiplicity G).trans (maxMultiplicity_le_card G)

theorem maxPosSemidefNullity_iso_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    maxPosSemidefNullity G = maxPosSemidefNullity H := by
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  refine le_antisymm (maxPosSemidefNullity_le_iff.mpr fun A hA hpsd ↦ ?_)
    (maxPosSemidefNullity_le_iff.mpr fun B hB hpsd ↦ ?_)
  · have hA' : A.reindex e e ∈ H.symmPattern ℝ := (reindex_mem_symmPattern_iff ℝ e).mpr hA
    have hpsd' : (A.reindex e.toEquiv e.toEquiv).PosSemidef := hpsd.submatrix e.toEquiv.symm
    simpa [hcard, Matrix.rank_reindex] using sub_rank_le_maxPosSemidefNullity hA' hpsd'
  · have hB' : B.reindex e.symm e.symm ∈ G.symmPattern ℝ :=
      (reindex_mem_symmPattern_iff ℝ e.symm).mpr hB
    have hpsd' : (B.reindex e.symm.toEquiv e.symm.toEquiv).PosSemidef :=
      hpsd.submatrix e.symm.toEquiv.symm
    simpa [hcard, Matrix.rank_reindex] using sub_rank_le_maxPosSemidefNullity hB' hpsd'

/-! #### 2.4 Minimum Distinct Eigenvalues $q(G)$ and $q_0(G)$ -/

/-- The **minimum number of distinct eigenvalues** $q(G)$ across all `A ∈ G.symmPattern ℝ`. -/
noncomputable def minDistinctEigenvalues (G : SimpleGraph V) : ℕ :=
  sInf { k : ℕ | ∃ A ∈ G.symmPattern ℝ, distinctEigenvalueCount A = k }

theorem minDistinctEigenvalues_def (G : SimpleGraph V) :
    minDistinctEigenvalues G =
      sInf { k : ℕ | ∃ A ∈ G.symmPattern ℝ, distinctEigenvalueCount A = k } := by
  rfl

theorem minDistinctEigenvalues_le {G : SimpleGraph V} {A : Matrix V V ℝ}
    (hA : A ∈ G.symmPattern ℝ) : minDistinctEigenvalues G ≤ distinctEigenvalueCount A := by
  rw [minDistinctEigenvalues_def]; exact Nat.sInf_le ⟨A, hA, rfl⟩

theorem le_minDistinctEigenvalues_iff {G : SimpleGraph V} {k : ℕ} :
    k ≤ minDistinctEigenvalues G ↔ ∀ A ∈ G.symmPattern ℝ, k ≤ distinctEigenvalueCount A := by
  rw [minDistinctEigenvalues_def]; exact le_pat_sInf_iff (G.nonempty_symmPattern ℝ)

theorem minDistinctEigenvalues_le_iff {G : SimpleGraph V} {k : ℕ} :
    minDistinctEigenvalues G ≤ k ↔ ∃ A ∈ G.symmPattern ℝ, distinctEigenvalueCount A ≤ k := by
  rw [minDistinctEigenvalues_def]; exact pat_sInf_le_iff (G.nonempty_symmPattern ℝ)

theorem exists_mem_symmPattern_distinctEigenvalueCount_eq (G : SimpleGraph V) :
    ∃ A ∈ G.symmPattern ℝ, distinctEigenvalueCount A = minDistinctEigenvalues G := by
  rw [minDistinctEigenvalues_def]
  exact pat_sInf_mem (G.nonempty_symmPattern ℝ) distinctEigenvalueCount

theorem minDistinctEigenvalues_le_card (G : SimpleGraph V) :
    minDistinctEigenvalues G ≤ Fintype.card V := by
  obtain ⟨A, hA⟩ := G.nonempty_symmPattern ℝ
  exact (minDistinctEigenvalues_le hA).trans (distinctEigenvalueCount_le_card hA.1)

theorem minDistinctEigenvalues_pos [Nonempty V] (G : SimpleGraph V) :
    0 < minDistinctEigenvalues G := by
  obtain ⟨A, hA, hq⟩ := exists_mem_symmPattern_distinctEigenvalueCount_eq G
  rw [← hq]; exact distinctEigenvalueCount_pos hA.1

theorem minDistinctEigenvalues_iso_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    minDistinctEigenvalues G = minDistinctEigenvalues H := by
  refine le_antisymm (le_minDistinctEigenvalues_iff.mpr fun B hB ↦ ?_)
    (le_minDistinctEigenvalues_iff.mpr fun A hA ↦ ?_)
  · simpa using minDistinctEigenvalues_le ((reindex_mem_symmPattern_iff ℝ e.symm).mpr hB)
  · simpa using minDistinctEigenvalues_le ((reindex_mem_symmPattern_iff ℝ e).mpr hA)

/-- The **minimum number of distinct hollow eigenvalues** $q_0(G)$. -/
noncomputable def minHollowDistinctEigenvalues (G : SimpleGraph V) : ℕ :=
  sInf { k : ℕ | ∃ A ∈ hollowSymmPattern G ℝ, distinctEigenvalueCount A = k }

theorem minHollowDistinctEigenvalues_def (G : SimpleGraph V) :
    minHollowDistinctEigenvalues G =
      sInf { k : ℕ | ∃ A ∈ hollowSymmPattern G ℝ, distinctEigenvalueCount A = k } := by
  rfl

theorem minHollowDistinctEigenvalues_le {G : SimpleGraph V} {A : Matrix V V ℝ}
    (hA : A ∈ hollowSymmPattern G ℝ) :
    minHollowDistinctEigenvalues G ≤ distinctEigenvalueCount A := by
  rw [minHollowDistinctEigenvalues_def]; exact Nat.sInf_le ⟨A, hA, rfl⟩

theorem le_minHollowDistinctEigenvalues_iff {G : SimpleGraph V} {k : ℕ} :
    k ≤ minHollowDistinctEigenvalues G ↔
      ∀ A ∈ hollowSymmPattern G ℝ, k ≤ distinctEigenvalueCount A := by
  rw [minHollowDistinctEigenvalues_def]; exact le_pat_sInf_iff (nonempty_hollowSymmPattern G ℝ)

theorem minHollowDistinctEigenvalues_le_iff {G : SimpleGraph V} {k : ℕ} :
    minHollowDistinctEigenvalues G ≤ k ↔
      ∃ A ∈ hollowSymmPattern G ℝ, distinctEigenvalueCount A ≤ k := by
  rw [minHollowDistinctEigenvalues_def]; exact pat_sInf_le_iff (nonempty_hollowSymmPattern G ℝ)

theorem exists_mem_hollowSymmPattern_distinctEigenvalueCount_eq (G : SimpleGraph V) :
    ∃ A ∈ hollowSymmPattern G ℝ,
      distinctEigenvalueCount A = minHollowDistinctEigenvalues G := by
  rw [minHollowDistinctEigenvalues_def]
  exact pat_sInf_mem (nonempty_hollowSymmPattern G ℝ) distinctEigenvalueCount

theorem minDistinctEigenvalues_le_minHollowDistinctEigenvalues (G : SimpleGraph V) :
    minDistinctEigenvalues G ≤ minHollowDistinctEigenvalues G :=
  le_minHollowDistinctEigenvalues_iff.mpr fun _ hA ↦ minDistinctEigenvalues_le hA.1

theorem minHollowDistinctEigenvalues_le_card (G : SimpleGraph V) :
    minHollowDistinctEigenvalues G ≤ Fintype.card V := by
  obtain ⟨A, hA⟩ := nonempty_hollowSymmPattern G ℝ
  exact (minHollowDistinctEigenvalues_le hA).trans (distinctEigenvalueCount_le_card hA.1.1)

theorem minHollowDistinctEigenvalues_pos [Nonempty V] (G : SimpleGraph V) :
    0 < minHollowDistinctEigenvalues G :=
  (minDistinctEigenvalues_pos G).trans_le
    (minDistinctEigenvalues_le_minHollowDistinctEigenvalues G)

theorem minHollowDistinctEigenvalues_iso_eq {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : minHollowDistinctEigenvalues G = minHollowDistinctEigenvalues H := by
  refine le_antisymm (le_minHollowDistinctEigenvalues_iff.mpr fun B hB ↦ ?_)
    (le_minHollowDistinctEigenvalues_iff.mpr fun A hA ↦ ?_)
  · simpa using
      minHollowDistinctEigenvalues_le ((reindex_mem_hollowSymmPattern_iff ℝ e.symm).mpr hB)
  · simpa using minHollowDistinctEigenvalues_le ((reindex_mem_hollowSymmPattern_iff ℝ e).mpr hA)

/-! #### 2.5 Ordered Multiplicity List Sets and Spectral Arbitrariness Predicates -/

/-- The set $\mathbf{m}(G)$ of ordered multiplicity lists realized in `G.symmPattern ℝ`. -/
noncomputable def orderedMultiplicityLists (G : SimpleGraph V) : Set (List ℕ) :=
  orderedMultiplicityList '' G.symmPattern ℝ

theorem orderedMultiplicityLists_def (G : SimpleGraph V) :
    orderedMultiplicityLists G = orderedMultiplicityList '' G.symmPattern ℝ := by
  rfl

@[simp, grind =]
theorem mem_orderedMultiplicityLists_iff {G : SimpleGraph V} {m : List ℕ} :
    m ∈ orderedMultiplicityLists G ↔ ∃ A ∈ G.symmPattern ℝ, orderedMultiplicityList A = m := by
  rfl

theorem nonempty_orderedMultiplicityLists (G : SimpleGraph V) :
    (orderedMultiplicityLists G).Nonempty := by
  rw [orderedMultiplicityLists_def]; exact (G.nonempty_symmPattern ℝ).image _

theorem reverse_mem_orderedMultiplicityLists {G : SimpleGraph V} {m : List ℕ}
    (hm : m ∈ orderedMultiplicityLists G) : m.reverse ∈ orderedMultiplicityLists G := by
  obtain ⟨A, hA, rfl⟩ := hm
  exact ⟨-A, G.neg_mem_symmPattern ℝ hA, orderedMultiplicityList_neg hA.1⟩

theorem orderedMultiplicityLists_iso_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    orderedMultiplicityLists G = orderedMultiplicityLists H := by
  ext m
  exact ⟨fun ⟨A, hA, hm⟩ ↦
      ⟨A.reindex e e, (reindex_mem_symmPattern_iff ℝ e).mpr hA, by simpa using hm⟩,
    fun ⟨B, hB, hm⟩ ↦
      ⟨B.reindex e.symm e.symm, (reindex_mem_symmPattern_iff ℝ e.symm).mpr hB, by simpa using hm⟩⟩

/-- The set $\mathbf{m}_0(G)$ of ordered multiplicity lists realized in `hollowSymmPattern G ℝ`. -/
noncomputable def hollowOrderedMultiplicityLists (G : SimpleGraph V) : Set (List ℕ) :=
  orderedMultiplicityList '' hollowSymmPattern G ℝ

theorem hollowOrderedMultiplicityLists_def (G : SimpleGraph V) :
    hollowOrderedMultiplicityLists G = orderedMultiplicityList '' hollowSymmPattern G ℝ := by
  rfl

@[simp, grind =]
theorem mem_hollowOrderedMultiplicityLists_iff {G : SimpleGraph V} {m : List ℕ} :
    m ∈ hollowOrderedMultiplicityLists G ↔
      ∃ A ∈ hollowSymmPattern G ℝ, orderedMultiplicityList A = m := by
  rfl

theorem hollowOrderedMultiplicityLists_subset_orderedMultiplicityLists (G : SimpleGraph V) :
    hollowOrderedMultiplicityLists G ⊆ orderedMultiplicityLists G := by
  rw [hollowOrderedMultiplicityLists_def, orderedMultiplicityLists_def]
  exact Set.image_mono (hollowSymmPattern_subset_symmPattern G ℝ)

theorem nonempty_hollowOrderedMultiplicityLists (G : SimpleGraph V) :
    (hollowOrderedMultiplicityLists G).Nonempty := by
  rw [hollowOrderedMultiplicityLists_def]; exact (nonempty_hollowSymmPattern G ℝ).image _

theorem reverse_mem_hollowOrderedMultiplicityLists {G : SimpleGraph V} {m : List ℕ}
    (hm : m ∈ hollowOrderedMultiplicityLists G) : m.reverse ∈ hollowOrderedMultiplicityLists G := by
  obtain ⟨A, hA, rfl⟩ := hm
  exact ⟨-A, neg_mem_hollowSymmPattern G ℝ hA, orderedMultiplicityList_neg hA.1.1⟩

theorem hollowOrderedMultiplicityLists_iso_eq {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : hollowOrderedMultiplicityLists G = hollowOrderedMultiplicityLists H := by
  ext m
  exact ⟨fun ⟨A, hA, hm⟩ ↦
      ⟨A.reindex e e, (reindex_mem_hollowSymmPattern_iff ℝ e).mpr hA, by simpa⟩,
    fun ⟨B, hB, hm⟩ ↦
      ⟨B.reindex e.symm e.symm, (reindex_mem_hollowSymmPattern_iff ℝ e.symm).mpr hB, by simpa⟩⟩

/-- An ordered multiplicity list `m` is **hollow spectrally arbitrary** for `G` if
`m ∈ hollowOrderedMultiplicityLists G` and every strictly increasing list `μ` of length
`m.length` satisfying $\sum_i m_i \mu_i = 0$ is realized as the spectrum of some
`A ∈ hollowSymmPattern G ℝ`. -/
def IsHollowSpectrallyArbitrary (G : SimpleGraph V) (m : List ℕ) : Prop :=
  m ∈ hollowOrderedMultiplicityLists G ∧
    ∀ μ : List ℝ, μ.length = m.length → μ.Pairwise (· < ·) →
      (List.zipWith (fun (k : ℕ) (x : ℝ) ↦ (k : ℝ) * x) m μ).sum = 0 →
      ∃ A ∈ hollowSymmPattern G ℝ,
        symmSpectrum A =
          Multiset.ofList (List.flatMap (fun p : ℕ × ℝ ↦ List.replicate p.1 p.2) (List.zip m μ))

theorem isHollowSpectrallyArbitrary_def (G : SimpleGraph V) (m : List ℕ) :
    IsHollowSpectrallyArbitrary G m ↔
      m ∈ hollowOrderedMultiplicityLists G ∧
        ∀ μ : List ℝ, μ.length = m.length → μ.Pairwise (· < ·) →
          (List.zipWith (fun (k : ℕ) (x : ℝ) ↦ (k : ℝ) * x) m μ).sum = 0 →
          ∃ A ∈ hollowSymmPattern G ℝ, symmSpectrum A = Multiset.ofList
            (List.flatMap (fun p : ℕ × ℝ ↦ List.replicate p.1 p.2) (List.zip m μ)) := by
  rfl

@[simp, grind =]
theorem isHollowSpectrallyArbitrary_iff {G : SimpleGraph V} {m : List ℕ} :
    IsHollowSpectrallyArbitrary G m ↔
      m ∈ hollowOrderedMultiplicityLists G ∧
        ∀ μ : List ℝ, μ.length = m.length → μ.Pairwise (· < ·) →
          (List.zipWith (fun (k : ℕ) (x : ℝ) ↦ (k : ℝ) * x) m μ).sum = 0 →
          ∃ A ∈ hollowSymmPattern G ℝ, symmSpectrum A = Multiset.ofList
            (List.flatMap (fun p : ℕ × ℝ ↦ List.replicate p.1 p.2) (List.zip m μ)) := by
  rfl

private lemma zipWith_sum_ofFn :
    ∀ (m : List ℕ) (μ : Fin m.length → ℝ),
      (List.zipWith (fun (k : ℕ) (x : ℝ) ↦ (k : ℝ) * x) m (List.ofFn μ)).sum =
        ∑ i : Fin m.length, (m[i.1] : ℝ) * μ i
  | [], _ => by simp
  | k :: ms, μ => by
    rw [List.ofFn_succ, List.zipWith_cons_cons, List.sum_cons,
      zipWith_sum_ofFn ms (fun i ↦ μ i.succ)]
    change (k : ℝ) * μ 0 + ∑ i : Fin ms.length, (ms[i.1] : ℝ) * μ i.succ =
      ∑ i : Fin (ms.length + 1), ((k :: ms)[i.1] : ℝ) * μ i
    rw [Fin.sum_univ_succ]; rfl

private lemma ofList_flatMap_zip_ofFn :
    ∀ (m : List ℕ) (μ : Fin m.length → ℝ),
      Multiset.ofList
          (List.flatMap (fun p : ℕ × ℝ ↦ List.replicate p.1 p.2) (List.zip m (List.ofFn μ))) =
        ∑ i : Fin m.length, Multiset.replicate m[i.1] (μ i)
  | [], _ => by simp
  | k :: ms, μ => by
    rw [List.ofFn_succ, List.zip_cons_cons, List.flatMap_cons]
    change Multiset.ofList (List.replicate k (μ 0) ++
        List.flatMap (fun p : ℕ × ℝ ↦ List.replicate p.1 p.2)
          (List.zip ms (List.ofFn fun i ↦ μ i.succ))) =
      ∑ i : Fin (ms.length + 1), Multiset.replicate ((k :: ms)[i.1]) (μ i)
    rw [← Multiset.coe_add, Multiset.coe_replicate,
      ofList_flatMap_zip_ofFn ms (fun i ↦ μ i.succ), Fin.sum_univ_succ]; rfl

theorem isHollowSpectrallyArbitrary_iff_strictMono {G : SimpleGraph V} {m : List ℕ} :
    IsHollowSpectrallyArbitrary G m ↔ m ∈ hollowOrderedMultiplicityLists G ∧
      ∀ μ : Fin m.length → ℝ, StrictMono μ → (∑ i : Fin m.length, (m[i.1] : ℝ) * μ i) = 0 →
        ∃ A ∈ hollowSymmPattern G ℝ,
          symmSpectrum A = ∑ i : Fin m.length, Multiset.replicate m[i.1] (μ i) := by
  rw [isHollowSpectrallyArbitrary_def]
  refine and_congr_right fun _ ↦ ⟨fun h μ hmono hsum ↦ ?_, fun h μ hlen hpair hsum ↦ ?_⟩
  · obtain ⟨A, hA, hspec⟩ := h (List.ofFn μ) List.length_ofFn
      (List.pairwise_ofFn.mpr fun i j hij ↦ hmono hij) (by rwa [zipWith_sum_ofFn])
    exact ⟨A, hA, hspec.trans (ofList_flatMap_zip_ofFn m μ)⟩
  · let f : Fin m.length → ℝ := fun i ↦ μ[i.1]'(by have := i.2; omega)
    have hofFn : List.ofFn f = μ := List.ext_getElem (by simp [hlen]) fun _ _ _ ↦ by simp [f]
    have hmono : StrictMono f := fun i j hij ↦ List.pairwise_iff_getElem.mp hpair i.1 j.1
      (by have := i.2; omega) (by have := j.2; omega) hij
    obtain ⟨A, hA, hspec⟩ := h f hmono (by rw [← zipWith_sum_ofFn m f, hofFn]; exact hsum)
    exact ⟨A, hA, hspec.trans (by rw [← ofList_flatMap_zip_ofFn m f, hofFn])⟩

theorem isHollowSpectrallyArbitrary_iso_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {m : List ℕ} :
    IsHollowSpectrallyArbitrary G m ↔ IsHollowSpectrallyArbitrary H m := by
  simp only [isHollowSpectrallyArbitrary_def, hollowOrderedMultiplicityLists_iso_eq e]
  refine and_congr_right fun _ ↦ forall_congr' fun μ ↦ imp_congr_right fun _ ↦
    imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ⟨fun ⟨A, hA, hspec⟩ ↦
      ⟨A.reindex e e, (reindex_mem_hollowSymmPattern_iff ℝ e).mpr hA, by simpa using hspec⟩,
      fun ⟨B, hB, hspec⟩ ↦ ⟨B.reindex e.symm e.symm,
        (reindex_mem_hollowSymmPattern_iff ℝ e.symm).mpr hB, by simpa using hspec⟩⟩

/-- An ordered multiplicity list `m` is **bipartite spectrally arbitrary** for `G` if
`m ∈ hollowOrderedMultiplicityLists G`, `m.reverse = m`, and every strictly increasing negative
tuple $\mu_1 < \dots < \mu_{\lfloor q/2 \rfloor} < 0$ is realized with origin-symmetric spectrum,
ordered multiplicity list `m`, and first $\lfloor q/2 \rfloor$ distinct eigenvalues given by
$\mu$. -/
def IsBipartiteSpectrallyArbitrary (G : SimpleGraph V) (m : List ℕ) : Prop :=
  m ∈ hollowOrderedMultiplicityLists G ∧ m.reverse = m ∧
    ∀ μ : Fin (m.length / 2) → ℝ, StrictMono μ → (∀ i, μ i < 0) →
      ∃ A ∈ hollowSymmPattern G ℝ, symmSpectrum A = (symmSpectrum A).map Neg.neg ∧
        orderedMultiplicityList A = m ∧
        ∀ i : Fin (m.length / 2), (distinctEigenvalues A)[i.1]? = some (μ i)

theorem isBipartiteSpectrallyArbitrary_def (G : SimpleGraph V) (m : List ℕ) :
    IsBipartiteSpectrallyArbitrary G m ↔
      m ∈ hollowOrderedMultiplicityLists G ∧ m.reverse = m ∧
        ∀ μ : Fin (m.length / 2) → ℝ, StrictMono μ → (∀ i, μ i < 0) →
          ∃ A ∈ hollowSymmPattern G ℝ, symmSpectrum A = (symmSpectrum A).map Neg.neg ∧
            orderedMultiplicityList A = m ∧
            ∀ i : Fin (m.length / 2), (distinctEigenvalues A)[i.1]? = some (μ i) := by
  rfl

theorem isBipartiteSpectrallyArbitrary_iff_of_symmSpectrum_neg {G : SimpleGraph V}
    (hsym : ∀ A ∈ hollowSymmPattern G ℝ, symmSpectrum A = (symmSpectrum A).map Neg.neg)
    {m : List ℕ} :
    IsBipartiteSpectrallyArbitrary G m ↔
      m ∈ hollowOrderedMultiplicityLists G ∧ m.reverse = m ∧
        ∀ μ : Fin (m.length / 2) → ℝ, StrictMono μ → (∀ i, μ i < 0) →
          ∃ A ∈ hollowSymmPattern G ℝ, orderedMultiplicityList A = m ∧
            ∀ i : Fin (m.length / 2), (distinctEigenvalues A)[i.1]? = some (μ i) := by
  rw [isBipartiteSpectrallyArbitrary_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun μ ↦
    imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
      ⟨fun ⟨A, hA, _, homl, hdist⟩ ↦ ⟨A, hA, homl, hdist⟩,
       fun ⟨A, hA, homl, hdist⟩ ↦ ⟨A, hA, hsym A hA, homl, hdist⟩⟩

/-- Explicit origin-symmetric eigenvalue multiset associated with a palindromic multiplicity list
`m` and strictly increasing negative eigenvalues `μ : Fin (m.length / 2) → ℝ`. -/
noncomputable def bipartiteSymmMultiset (m : List ℕ) (μ : Fin (m.length / 2) → ℝ) : Multiset ℝ :=
  (∑ i : Fin (m.length / 2), Multiset.replicate (m[i.1]'(by have := i.2; omega)) (μ i)) +
    (if h : m.length % 2 = 1 then Multiset.replicate (m[m.length / 2]'(by omega)) 0 else 0) +
    (∑ i : Fin (m.length / 2), Multiset.replicate (m[i.1]'(by have := i.2; omega)) (-μ i))

theorem bipartiteSymmMultiset_def (m : List ℕ) (μ : Fin (m.length / 2) → ℝ) :
    bipartiteSymmMultiset m μ =
      (∑ i : Fin (m.length / 2), Multiset.replicate (m[i.1]'(by have := i.2; omega)) (μ i)) +
        (if h : m.length % 2 = 1 then Multiset.replicate (m[m.length / 2]'(by omega)) 0 else 0) +
        (∑ i : Fin (m.length / 2), Multiset.replicate (m[i.1]'(by have := i.2; omega)) (-μ i)) := by
  rfl

private def bipartiteEigenvalueTuple (m : List ℕ) (μ : Fin (m.length / 2) → ℝ)
    (i : Fin m.length) : ℝ :=
  if hi : i.1 < m.length / 2 then μ ⟨i.1, hi⟩
  else if hmid : m.length % 2 = 1 ∧ i.1 = m.length / 2 then 0
  else -μ ⟨m.length - 1 - i.1, by
    have hi2 : i.1 < m.length := i.2; have hge := Nat.le_of_not_lt hi
    have hneq : m.length % 2 = 1 → i.1 ≠ m.length / 2 := fun ho he ↦ hmid ⟨ho, he⟩; omega⟩

private lemma strictMono_bipartiteEigenvalueTuple {m : List ℕ} {μ : Fin (m.length / 2) → ℝ}
    (hμ : StrictMono μ) (hneg : ∀ i, μ i < 0) : StrictMono (bipartiteEigenvalueTuple m μ) := by
  intro i j hij; have hi_lt := i.2; have hj_lt := j.2; have hij_val : i.1 < j.1 := hij
  dsimp only [bipartiteEigenvalueTuple]; split_ifs with hi hj hmid_j hmid_i hmid_j2
  · exact hμ (by simpa only [Fin.lt_def] using hij_val)
  · exact hneg ⟨i.1, hi⟩
  · exact (hneg ⟨i.1, hi⟩).trans (neg_pos.mpr (hneg _))
  · omega
  · omega
  · exact neg_pos.mpr (hneg _)
  · omega
  · omega
  · exact neg_lt_neg (hμ (by simp only [Fin.lt_def]; omega))

private lemma bipartiteEigenvalueTuple_left {m : List ℕ} (μ : Fin (m.length / 2) → ℝ)
    (i : Fin (m.length / 2)) :
    bipartiteEigenvalueTuple m μ ⟨i.1, by have := i.2; omega⟩ = μ i := by
  dsimp [bipartiteEigenvalueTuple]; exact dite_eq_left i.2

private lemma bipartiteEigenvalueTuple_right {m : List ℕ} (μ : Fin (m.length / 2) → ℝ)
    (i : Fin (m.length / 2)) :
    bipartiteEigenvalueTuple m μ ⟨m.length - 1 - i.1, by have := i.2; omega⟩ = -μ i := by
  have hi := i.2; dsimp [bipartiteEigenvalueTuple]
  rw [dite_eq_right (by omega), dite_eq_right (by omega)]; congr 2; ext; dsimp; omega

private lemma sum_bipartiteEigenvalueTuple_eq {m : List ℕ} (hrev : m.reverse = m)
    (μ : Fin (m.length / 2) → ℝ) :
    (∑ j : Fin m.length, Multiset.replicate (m[j.1]) (bipartiteEigenvalueTuple m μ j)) =
      bipartiteSymmMultiset m μ := by
  have hm_sym (j : Fin m.length) : m[m.length - 1 - j.1]'(by have := j.2; omega) = m[j.1] := by
    have h1 : m.reverse[j.1]'(by simp) = m[j.1] := by simp [hrev]
    rwa [List.getElem_reverse] at h1
  set f : Fin m.length → Multiset ℝ :=
    fun j ↦ Multiset.replicate (m[j.1]) (bipartiteEigenvalueTuple m μ j)
  let n := m.length / 2
  have hsumL (e : ∀ i : Fin n, Fin m.length) (he : ∀ i, (e i).1 = i.1) :
      (∑ i : Fin n, f (e i)) =
        ∑ i : Fin n, Multiset.replicate (m[i.1]'(by have := i.2; omega)) (μ i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfin : e i = ⟨i.1, by have := i.2; omega⟩ := Fin.ext (he i)
    rw [hfin]; dsimp [f]; rw [bipartiteEigenvalueTuple_left]
  have hsumR (e : ∀ i : Fin n, Fin m.length) (he : ∀ i, (e i).1 = m.length - 1 - i.1) :
      (∑ i : Fin n, f (e i)) =
        ∑ i : Fin n, Multiset.replicate (m[i.1]'(by have := i.2; omega)) (-μ i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfin : e i = ⟨m.length - 1 - i.1, by have := i.2; omega⟩ := Fin.ext (he i)
    rw [hfin]; dsimp [f]; rw [bipartiteEigenvalueTuple_right]; congr 1
    exact hm_sym ⟨i.1, by have := i.2; omega⟩
  by_cases hodd : m.length % 2 = 1
  · let e : Fin (n + (1 + n)) ≃ Fin m.length := finCongr (by omega)
    rw [← Equiv.sum_comp e, Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_one]
    have hL := hsumL (fun i ↦ e (Fin.castAdd (1 + n) i)) (fun _ ↦ rfl)
    have hM : f (e (Fin.natAdd n (Fin.castAdd n 0))) =
        Multiset.replicate (m[n]'(by omega)) 0 := by
      dsimp [f, bipartiteEigenvalueTuple]
      have hval : (e (Fin.natAdd n (Fin.castAdd n 0))).1 = n := rfl
      rw [dite_eq_right (by rw [hval]; omega), dite_eq_left ⟨hodd, hval⟩]; simp [hval]
    have hR : (∑ i : Fin n, f (e (Fin.natAdd n (Fin.natAdd 1 i)))) =
        ∑ i : Fin n, Multiset.replicate (m[i.1]'(by have := i.2; omega)) (-μ i) := by
      rw [← Equiv.sum_comp Fin.revPerm]
      exact hsumR (fun i ↦ e (Fin.natAdd n (Fin.natAdd 1 (Fin.revPerm i)))) fun i ↦ by
        have := i.2; dsimp [e, Fin.revPerm]; omega
    change (∑ i : Fin n, f (e (Fin.castAdd (1 + n) i))) +
        (f (e (Fin.natAdd n (Fin.castAdd n 0))) +
          ∑ i : Fin n, f (e (Fin.natAdd n (Fin.natAdd 1 i)))) =
      bipartiteSymmMultiset m μ
    rw [hL, hM, hR, bipartiteSymmMultiset_def, dite_eq_left hodd]; abel
  · let e : Fin (n + n) ≃ Fin m.length := finCongr (by omega)
    rw [← Equiv.sum_comp e, Fin.sum_univ_add]
    have hL := hsumL (fun i ↦ e (Fin.castAdd n i)) (fun _ ↦ rfl)
    have hR : (∑ i : Fin n, f (e (Fin.natAdd n i))) =
        ∑ i : Fin n, Multiset.replicate (m[i.1]'(by have := i.2; omega)) (-μ i) := by
      rw [← Equiv.sum_comp Fin.revPerm]
      exact hsumR (fun i ↦ e (Fin.natAdd n (Fin.revPerm i))) fun i ↦ by
        have := i.2; dsimp [e, Fin.revPerm]; omega
    rw [hL, hR, bipartiteSymmMultiset_def, dite_eq_right hodd, add_zero]

theorem isBipartiteSpectrallyArbitrary_iff_bipartiteSymmMultiset {G : SimpleGraph V}
    {m : List ℕ} :
    IsBipartiteSpectrallyArbitrary G m ↔
      m ∈ hollowOrderedMultiplicityLists G ∧ m.reverse = m ∧
        ∀ μ : Fin (m.length / 2) → ℝ, StrictMono μ → (∀ i, μ i < 0) →
          ∃ A ∈ hollowSymmPattern G ℝ, symmSpectrum A = bipartiteSymmMultiset m μ := by
  rw [isBipartiteSpectrallyArbitrary_def]
  refine and_congr_right fun ⟨A₀, _, hm₀⟩ ↦ and_congr_right fun hrev ↦
    forall_congr' fun μ ↦ imp_congr_right fun hμ ↦ imp_congr_right fun hneg ↦ ⟨?_, ?_⟩
  · rintro ⟨A, hA, hsym, homl, hhalf⟩; refine ⟨A, hA, ?_⟩
    have hlen : (distinctEigenvalues A).length = m.length := by
      rw [length_distinctEigenvalues, ← length_orderedMultiplicityList, homl]
    have hdist_neg : distinctEigenvalues A = (distinctEigenvalues A).reverse.map Neg.neg := by
      have hneg_spec : symmSpectrum (-A) = symmSpectrum A := by rw [symmSpectrum_neg hA.1.1, ← hsym]
      calc distinctEigenvalues A = distinctEigenvalues (-A) := by
              simp only [distinctEigenvalues_def, hneg_spec]
        _ = (distinctEigenvalues A).reverse.map Neg.neg := distinctEigenvalues_neg hA.1.1
    have hval (j : Fin m.length) :
        (distinctEigenvalues A)[j.1]'(by have := j.2; omega) = bipartiteEigenvalueTuple m μ j := by
      have hj := j.2
      have hj_sym : (distinctEigenvalues A)[j.1]'(by omega) =
          -((distinctEigenvalues A)[m.length - 1 - j.1]'(by omega)) := by
        have hc := congrArg (fun l : List ℝ ↦ l[j.1]?) hdist_neg
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_map,
          List.getElem?_eq_getElem (by simp [hlen]), List.getElem_reverse] at hc
        simpa [hlen] using hc
      dsimp only [bipartiteEigenvalueTuple]; split_ifs with hj1 hj2
      · have hsome := hhalf ⟨j.1, hj1⟩
        rw [List.getElem?_eq_getElem (by omega)] at hsome; exact Option.some.inj hsome
      · rcases hj2 with ⟨_, heq⟩
        have hself : m.length - 1 - m.length / 2 = m.length / 2 := by omega
        have hj_mid : (distinctEigenvalues A)[m.length / 2]'(by omega) =
            -((distinctEigenvalues A)[m.length / 2]'(by omega)) := by
          simpa [heq, hself] using hj_sym
        have hzero : (distinctEigenvalues A)[m.length / 2]'(by omega) = 0 := by linarith
        simpa [heq] using hzero
      · have hidx : m.length - 1 - j.1 < m.length / 2 := by
          have hge := Nat.le_of_not_lt hj1
          have hneq : m.length % 2 = 1 → j.1 ≠ m.length / 2 := fun ho he ↦ hj2 ⟨ho, he⟩; omega
        have hsome := hhalf ⟨m.length - 1 - j.1, hidx⟩
        rw [List.getElem?_eq_getElem (by omega)] at hsome; rw [hj_sym, Option.some.inj hsome]
    rw [symmSpectrum_eq_flatMap_orderedMultiplicityList A, homl,
      ← sum_bipartiteEigenvalueTuple_eq hrev μ]
    have hdist_eq : distinctEigenvalues A = List.ofFn (bipartiteEigenvalueTuple m μ) :=
      List.ext_getElem (by simp [hlen]) fun j _ hj2 ↦ by
        rw [List.getElem_ofFn]; exact hval ⟨j, by simpa using hj2⟩
    rw [hdist_eq, ofList_flatMap_zip_ofFn]
  · rintro ⟨A, hA, hspec⟩
    have hm_pos : ∀ i : Fin m.length, 0 < m[i.1] := fun i ↦ by
      apply pos_of_mem_orderedMultiplicityList (A := A₀); rw [hm₀]; exact List.getElem_mem _
    obtain ⟨hdist, homl⟩ := orderedMultiplicityList_eq_of_symmSpectrum_eq
      (strictMono_bipartiteEigenvalueTuple hμ hneg) hm_pos
      (by rw [hspec, sum_bipartiteEigenvalueTuple_eq hrev μ])
    have homl' : orderedMultiplicityList A = m :=
      homl.trans (List.ext_getElem (by simp) fun _ _ _ ↦ by simp)
    have hmap_sum (g : Fin (m.length / 2) → Multiset ℝ) :
        (∑ i, g i).map Neg.neg = ∑ i, (g i).map Neg.neg :=
      map_sum (Multiset.mapAddMonoidHom Neg.neg) g Finset.univ
    have hsym : symmSpectrum A = (symmSpectrum A).map Neg.neg := by
      rw [hspec, bipartiteSymmMultiset_def, Multiset.map_add, Multiset.map_add, hmap_sum, hmap_sum]
      simp only [Multiset.map_replicate, neg_neg]
      split_ifs <;> simp only [Multiset.map_replicate, neg_zero, Multiset.map_zero] <;> abel
    refine ⟨A, hA, hsym, homl', fun i ↦ ?_⟩
    have hi := i.2; rw [hdist, List.getElem?_eq_getElem (by simp; omega), List.getElem_ofFn]
    dsimp [bipartiteEigenvalueTuple]; rw [dite_eq_left hi]

theorem isBipartiteSpectrallyArbitrary_iso_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {m : List ℕ} :
    IsBipartiteSpectrallyArbitrary G m ↔ IsBipartiteSpectrallyArbitrary H m := by
  simp only [isBipartiteSpectrallyArbitrary_iff_bipartiteSymmMultiset,
    hollowOrderedMultiplicityLists_iso_eq e]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun μ ↦
    imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ⟨fun ⟨A, hA, hspec⟩ ↦
      ⟨A.reindex e e, (reindex_mem_hollowSymmPattern_iff ℝ e).mpr hA, by simpa using hspec⟩,
      fun ⟨B, hB, hspec⟩ ↦ ⟨B.reindex e.symm e.symm,
        (reindex_mem_hollowSymmPattern_iff ℝ e.symm).mpr hB, by simpa using hspec⟩⟩

/-- A finite simple graph `G` is **potentially hollow orthogonal** if there exists an orthogonal
matrix `U ∈ hollowSymmPattern G ℝ` (`Uᵀ * U = 1`). -/
def IsPotentiallyHollowOrthogonal (G : SimpleGraph V) : Prop :=
  let _ : DecidableEq V := Classical.decEq V; ∃ U ∈ hollowSymmPattern G ℝ, Uᵀ * U = 1

theorem isPotentiallyHollowOrthogonal_def (G : SimpleGraph V) :
    IsPotentiallyHollowOrthogonal G ↔
      (let _ : DecidableEq V := Classical.decEq V; ∃ U ∈ hollowSymmPattern G ℝ, Uᵀ * U = 1) := by
  rfl

theorem isPotentiallyHollowOrthogonal_iff_mul_eq_one [DecidableEq V] {G : SimpleGraph V} :
    IsPotentiallyHollowOrthogonal G ↔ ∃ U ∈ hollowSymmPattern G ℝ, Uᵀ * U = 1 := by
  have h : Classical.decEq V = ‹DecidableEq V› := Subsingleton.elim _ _
  rw [isPotentiallyHollowOrthogonal_def]; dsimp only; rw [h]

theorem isPotentiallyHollowOrthogonal_iso_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsPotentiallyHollowOrthogonal G ↔ IsPotentiallyHollowOrthogonal H := by
  classical
  simp only [isPotentiallyHollowOrthogonal_iff_mul_eq_one]
  refine ⟨fun ⟨U, hU, horth⟩ ↦ ⟨U.reindex e e,
      (reindex_mem_hollowSymmPattern_iff ℝ e).mpr hU, ?_⟩,
    fun ⟨U, hU, horth⟩ ↦ ⟨U.reindex e.symm e.symm,
      (reindex_mem_hollowSymmPattern_iff ℝ e.symm).mpr hU, ?_⟩⟩
  · rw [Matrix.reindex_apply, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, horth,
      Matrix.submatrix_one_equiv]
  · rw [Matrix.reindex_apply, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, horth,
      Matrix.submatrix_one_equiv]

end GraphInvariants

end Papers.arxiv_2202_02633
