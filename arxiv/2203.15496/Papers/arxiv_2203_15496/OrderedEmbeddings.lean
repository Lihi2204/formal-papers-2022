module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Éric Fusy, Gregory Kucherov, "Phase
   transition in count approximation by Count-Min sketch with conservative updates",
   arXiv:2203.15496, https://arxiv.org/abs/2203.15496, DOI:
   https://doi.org/10.1007/978-3-031-30448-4_17. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_15496.RandomHypergraphPeeling

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-!
# Canonical Ordered Embeddings of Bounded Hypertrees (`arXiv:2203.15496`)

This module defines canonical `<`-ordered vertex embeddings (`RawEmb`, `IsValidStep`, `IsValidEmb`)
of depth-`r` bounded Galton–Watson hypertrees into `Fin n` and proves their exact cardinality
formula `card_validEmb_mul_symFactor` used to establish Lemma 7 (`\label{lem:I}`, Molloy 2005
Lemma 3) in `RandomHypergraphBounds.lean`.
-/

public section

namespace Papers.arxiv_2203_15496

open Finset

/-! ### Canonical ordered embeddings, `MatchesTree`, and Lemma 7 -/

section OrderedEmbeddings

/-- Unconditional falling-factorial splitting identity:
`N.descFactorial a * (N - a).descFactorial b = N.descFactorial (a + b)`. -/
private lemma descFactorial_mul_descFactorial_sub (N a b : ℕ) :
    N.descFactorial a * (N - a).descFactorial b = N.descFactorial (a + b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.descFactorial_succ, ← Nat.add_assoc, Nat.descFactorial_succ, Nat.sub_sub]
    calc N.descFactorial a * ((N - (a + b)) * (N - a).descFactorial b)
        = (N - (a + b)) * (N.descFactorial a * (N - a).descFactorial b) := by ring
      _ = (N - (a + b)) * N.descFactorial (a + b) := by rw [ih]

/-- Raw vertex-assignment tree for a `BoundedHypertree k D r` in `Fin n`. -/
inductive RawEmb {k D : ℕ} (n : ℕ) : ∀ {r : ℕ}, BoundedHypertree k D r → Type
  | leaf : RawEmb n .leaf
  | node {r : ℕ} {d : Fin (D + 1)} {ch : Fin d.1 → Fin (k - 1) → BoundedHypertree k D r}
      (vs : Fin d.1 → Fin (k - 1) → Fin n)
      (sub : ∀ (i : Fin d.1) (j : Fin (k - 1)), RawEmb n (ch i j)) :
      RawEmb n (.node d ch)

private def rawEmbLeafEquiv {k D n : ℕ} : RawEmb (k := k) (D := D) n .leaf ≃ Unit where
  toFun | .leaf => ()
  invFun _ := .leaf
  left_inv | .leaf => rfl
  right_inv | () => rfl

private def rawEmbNodeEquiv {k D n r : ℕ} (d : Fin (D + 1))
    (ch : Fin d.1 → Fin (k - 1) → BoundedHypertree k D r) :
    RawEmb n (.node d ch) ≃
      (Fin d.1 → Fin (k - 1) → Fin n) × (∀ (i : Fin d.1) (j : Fin (k - 1)), RawEmb n (ch i j)) where
  toFun | .node vs sub => (vs, sub)
  invFun p := .node p.1 p.2
  left_inv | .node _ _ => rfl
  right_inv | (_, _) => rfl

/-- Public `Fintype` accessor for `RawEmb`. -/
@[instance_reducible]
noncomputable def rawEmbFintype {k D n : ℕ} :
    ∀ {r} (T : BoundedHypertree k D r), Fintype (RawEmb n T)
  | 0, .leaf => Fintype.ofEquiv Unit rawEmbLeafEquiv.symm
  | _ + 1, .node d ch =>
    let _ : ∀ i j, Fintype (RawEmb n (ch i j)) := fun i j ↦ rawEmbFintype (ch i j)
    Fintype.ofEquiv _ (rawEmbNodeEquiv d ch).symm

/-- Immediate children vertices of a node's step assignment `vs`. -/
@[expose] def immVerts {d m n : ℕ} (vs : Fin d → Fin m → Fin n) : Finset (Fin n) :=
  Finset.univ.biUnion fun i ↦ Finset.univ.image fun j ↦ vs i j

/-- Each assigned child vertex `vs i j` lies in `immVerts vs`. -/
theorem mem_immVerts_of_idx {d m n : ℕ} (vs : Fin d → Fin m → Fin n) (i : Fin d) (j : Fin m) :
    vs i j ∈ immVerts vs := by
  simp only [immVerts, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨i, j, rfl⟩

/-- All non-root vertices used by an embedding `φ`. -/
@[expose] def embUsedVerts {k D n : ℕ} :
    ∀ {r} {T : BoundedHypertree k D r}, RawEmb n T → Finset (Fin n)
  | 0, .leaf, .leaf => ∅
  | _ + 1, .node _ _, .node vs sub =>
      immVerts vs ∪ (Finset.univ.biUnion fun i ↦ Finset.univ.biUnion fun j ↦
        embUsedVerts (sub i j))

/-- All internal (non-leaf) vertices of an embedding `φ` rooted at `u`. -/
@[expose] def embInnerVerts {k D n : ℕ} (u : Fin n) :
    ∀ {r} {T : BoundedHypertree k D r}, RawEmb n T → Finset (Fin n)
  | 0, .leaf, .leaf => ∅
  | _ + 1, .node _ _, .node vs sub =>
      insert u (Finset.univ.biUnion fun i ↦ Finset.univ.biUnion fun j ↦
        embInnerVerts (vs i j) (sub i j))

/-- All hyperedges of an embedding `φ` rooted at `u`. -/
@[expose] def embEdges {k D n : ℕ} (u : Fin n) :
    ∀ {r} {T : BoundedHypertree k D r}, RawEmb n T → Finset (Finset (Fin n))
  | 0, .leaf, .leaf => ∅
  | _ + 1, .node _ _, .node vs sub =>
      (Finset.univ.image fun i ↦ insert u (Finset.univ.image fun j ↦ vs i j)) ∪
        (Finset.univ.biUnion fun i ↦ Finset.univ.biUnion fun j ↦ embEdges (vs i j) (sub i j))

/-- Membership characterization for hyperedges of a node embedding. -/
theorem mem_embEdges_node_iff {k D n r : ℕ} {u : Fin n} {d : Fin (D + 1)}
    {ch : Fin d.1 → Fin (k - 1) → BoundedHypertree k D r}
    {vs : Fin d.1 → Fin (k - 1) → Fin n} {sub : ∀ i j, RawEmb n (ch i j)} {e : Finset (Fin n)} :
    e ∈ embEdges u (.node vs sub) ↔
      (∃ i : Fin d.1, insert u (Finset.univ.image fun j ↦ vs i j) = e) ∨
      (∃ i : Fin d.1, ∃ j : Fin (k - 1), e ∈ embEdges (vs i j) (sub i j)) := by
  simp only [embEdges, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion,
    Finset.mem_univ, true_and]

/-- Canonical `<`-ordered single-step validity condition inside pool `U`. -/
@[expose] def IsValidStep {k n : ℕ} (hk : 2 ≤ k) (U : Finset (Fin n)) {d : ℕ}
    (vs : Fin d → Fin (k - 1) → Fin n) : Prop :=
  (∀ i j, vs i j ∈ U) ∧
  Function.Injective (Function.uncurry vs) ∧
  (∀ i, StrictMono (vs i)) ∧
  (∀ i₁ i₂ : Fin d, i₁ < i₂ → vs i₁ ⟨0, by omega⟩ < vs i₂ ⟨0, by omega⟩)

/-- Canonical `<`-ordered recursive embedding validity inside pool `U`. -/
@[expose] def IsValidEmb {k D n : ℕ} (hk : 2 ≤ k) (U : Finset (Fin n)) :
    ∀ {r} {T : BoundedHypertree k D r}, RawEmb n T → Prop
  | 0, .leaf, .leaf => True
  | _ + 1, .node d _, .node vs sub =>
      IsValidStep hk U vs ∧
      (∀ i j, IsValidEmb hk (U \ immVerts vs) (sub i j)) ∧
      (∀ p₁ p₂ : Fin d.1 × Fin (k - 1), p₁ ≠ p₂ →
        Disjoint (embUsedVerts (sub p₁.1 p₁.2)) (embUsedVerts (sub p₂.1 p₂.2)))

private lemma card_immVerts_of_valid {k n d : ℕ} {hk : 2 ≤ k} {U : Finset (Fin n)}
    {vs : Fin d → Fin (k - 1) → Fin n} (hvs : IsValidStep hk U vs) :
    (immVerts vs).card = d * (k - 1) := by
  have heq : immVerts vs = Finset.univ.image (Function.uncurry vs) := by
    ext x
    simp only [immVerts, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and,
      Prod.exists, Function.uncurry]
  rw [heq, Finset.card_image_of_injective _ hvs.2.1, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]

private lemma immVerts_subset_of_valid {k n d : ℕ} {hk : 2 ≤ k} {U : Finset (Fin n)}
    {vs : Fin d → Fin (k - 1) → Fin n} (hvs : IsValidStep hk U vs) :
    immVerts vs ⊆ U := by
  intro x hx
  simp only [immVerts, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and] at hx
  obtain ⟨i, j, rfl⟩ := hx
  exact hvs.1 i j

theorem embUsedVerts_subset_of_valid {k D n : ℕ} {hk : 2 ≤ k} :
    ∀ {r} {T : BoundedHypertree k D r} {U : Finset (Fin n)} {φ : RawEmb n T},
      IsValidEmb hk U φ → embUsedVerts φ ⊆ U
  | 0, .leaf, _, .leaf, _ => Finset.empty_subset _
  | _ + 1, .node _ _, _, .node _ _, hvalid => by
    obtain ⟨hstep, hsub, _⟩ := hvalid
    refine Finset.union_subset (immVerts_subset_of_valid hstep) ?_
    intro x hx
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
    obtain ⟨i, j, hx'⟩ := hx
    exact Finset.sdiff_subset (embUsedVerts_subset_of_valid (hsub i j) hx')

theorem embInnerVerts_subset_insert_used {k D n : ℕ} :
    ∀ {r} {T : BoundedHypertree k D r} (u : Fin n) (φ : RawEmb n T),
      embInnerVerts u φ ⊆ insert u (embUsedVerts φ)
  | 0, .leaf, _, .leaf => Finset.empty_subset _
  | _ + 1, .node _ _, u, .node vs sub => by
    intro x hx
    simp only [embInnerVerts, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ,
      true_and] at hx
    rcases hx with rfl | ⟨i, j, hx'⟩
    · exact Finset.mem_insert_self _ _
    · have hsub := embInnerVerts_subset_insert_used (vs i j) (sub i j) hx'
      rw [Finset.mem_insert] at hsub
      apply Finset.mem_insert_of_mem
      rcases hsub with rfl | hx''
      · apply Finset.mem_union_left
        simp only [immVerts, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨i, j, rfl⟩
      · apply Finset.mem_union_right
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨i, j, hx''⟩

theorem edge_subset_insert_used_of_mem_embEdges {k D n : ℕ} :
    ∀ {r} {T : BoundedHypertree k D r} {u : Fin n} {φ : RawEmb n T} {e : Finset (Fin n)},
      e ∈ embEdges u φ → e ⊆ insert u (embUsedVerts φ)
  | 0, .leaf, _, .leaf, _, he => by simp [embEdges] at he
  | _ + 1, .node _ _, u, .node vs sub, e, he => by
    simp only [embEdges, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion,
      Finset.mem_univ, true_and] at he
    rcases he with ⟨i, rfl⟩ | ⟨i, j, he'⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx
      rcases hx with rfl | ⟨j, rfl⟩
      · exact Finset.mem_insert_self _ _
      · apply Finset.mem_insert_of_mem
        apply Finset.mem_union_left
        simp only [immVerts, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨i, j, rfl⟩
    · have hsub := edge_subset_insert_used_of_mem_embEdges he'
      intro x hx
      have hx' := hsub hx
      rw [Finset.mem_insert] at hx'
      apply Finset.mem_insert_of_mem
      rcases hx' with rfl | hx''
      · apply Finset.mem_union_left
        simp only [immVerts, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨i, j, rfl⟩
      · apply Finset.mem_union_right
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨i, j, hx''⟩

/-- Standalone cardinality of `embUsedVerts φ` for any valid embedding `φ` in `U`. -/
theorem card_embUsedVerts_of_valid {k D n : ℕ} {hk : 2 ≤ k} :
    ∀ {r} {T : BoundedHypertree k D r} {U : Finset (Fin n)} {φ : RawEmb n T},
      IsValidEmb hk U φ → (embUsedVerts φ).card = (k - 1) * bhtEdges T
  | 0, .leaf, _, .leaf, _ => by simp [embUsedVerts, bhtEdges]
  | _ + 1, .node d ch, U, .node vs sub, hvalid => by
    obtain ⟨hstep, hsub, hdisj⟩ := hvalid
    change (immVerts vs ∪ Finset.univ.biUnion fun i ↦
        Finset.univ.biUnion fun j ↦ embUsedVerts (sub i j)).card =
      (k - 1) * (d.1 + ∑ i : Fin d.1, ∑ j : Fin (k - 1), bhtEdges (ch i j))
    have hdisj_top : Disjoint (immVerts vs)
        (Finset.univ.biUnion fun i ↦ Finset.univ.biUnion fun j ↦ embUsedVerts (sub i j)) := by
      rw [Finset.disjoint_right]
      intro x hx
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
      obtain ⟨i, j, hx'⟩ := hx
      exact (Finset.mem_sdiff.mp (embUsedVerts_subset_of_valid (hsub i j) hx')).2
    rw [Finset.card_union_of_disjoint hdisj_top, card_immVerts_of_valid hstep]
    have hbi : (Finset.univ.biUnion fun i : Fin d.1 ↦
        Finset.univ.biUnion fun j : Fin (k - 1) ↦ embUsedVerts (sub i j)).card =
        ∑ i : Fin d.1, ∑ j : Fin (k - 1), (embUsedVerts (sub i j)).card := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun i _ ↦ Finset.card_biUnion fun j₁ _ j₂ _ hj ↦
          hdisj (i, j₁) (i, j₂) (by simp [hj])
      · intro i₁ _ i₂ _ hi
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hx1 hx2
        obtain ⟨j₁, h1⟩ := hx1; obtain ⟨j₂, h2⟩ := hx2
        exact Finset.disjoint_left.mp (hdisj (i₁, j₁) (i₂, j₂) (by simp [hi])) h1 h2
    rw [hbi]
    simp_rw [fun i j ↦ card_embUsedVerts_of_valid (hsub i j), ← Finset.mul_sum]
    ring

/-- Monotonicity of `IsValidEmb` under shrinking/enlarging the vertex pool `U`. -/
theorem isValidEmb_iff_subset {k D n : ℕ} {hk : 2 ≤ k} :
    ∀ {r} {T : BoundedHypertree k D r} {U₁ U₂ : Finset (Fin n)} {φ : RawEmb n T},
      U₁ ⊆ U₂ → (IsValidEmb hk U₁ φ ↔ IsValidEmb hk U₂ φ ∧ embUsedVerts φ ⊆ U₁)
  | 0, .leaf, _, _, .leaf, _ => by simp [IsValidEmb, embUsedVerts]
  | _ + 1, .node d ch, U₁, U₂, .node vs sub, hsubU => by
    constructor
    · intro h1
      have hused : embUsedVerts (.node vs sub) ⊆ U₁ := embUsedVerts_subset_of_valid h1
      refine ⟨⟨⟨fun i j ↦ hsubU (h1.1.1 i j), h1.1.2⟩, fun i j ↦ ?_, h1.2.2⟩, hused⟩
      exact ((isValidEmb_iff_subset (Finset.sdiff_subset_sdiff hsubU Subset.rfl)).mp (h1.2.1 i j)).1
    · rintro ⟨h2, hused⟩
      have himm1 : immVerts vs ⊆ U₁ := Finset.subset_union_left.trans hused
      refine ⟨⟨fun i j ↦ himm1 (by
        simp only [immVerts, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨i, j, rfl⟩), h2.1.2⟩, fun i j ↦ ?_, h2.2.2⟩
      refine (isValidEmb_iff_subset (Finset.sdiff_subset_sdiff hsubU Subset.rfl)).mpr
        ⟨h2.2.1 i j, ?_⟩
      intro x hx
      have hx2 := embUsedVerts_subset_of_valid (h2.2.1 i j) hx
      refine Finset.mem_sdiff.mpr ⟨hused ?_, (Finset.mem_sdiff.mp hx2).2⟩
      apply Finset.mem_union_right
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨i, j, hx⟩

/-- Cardinality of `embUsedVerts φ`, `embInnerVerts u φ`, `embEdges u φ`, and `k`-uniformity of
every edge in `embEdges u φ` for a valid embedding `φ` in `U` with `u ∉ U`. -/
theorem validEmb_cards {k D n : ℕ} {hk : 2 ≤ k} :
    ∀ {r} {T : BoundedHypertree k D r} {U : Finset (Fin n)} {u : Fin n} {φ : RawEmb n T},
      IsValidEmb hk U φ → u ∉ U →
      (embUsedVerts φ).card = (k - 1) * bhtEdges T ∧
      (embInnerVerts u φ).card = bhtInner T ∧
      (embEdges u φ).card = bhtEdges T ∧
      (∀ e ∈ embEdges u φ, e.card = k) ∧
      (∀ e ∈ embEdges u φ, (e ∩ embInnerVerts u φ).Nonempty)
  | 0, .leaf, _, _, .leaf, _, _ => by
    simp [embUsedVerts, embInnerVerts, embEdges, bhtEdges, bhtInner]
  | _ + 1, .node d ch, U, u, .node vs sub, hvalid, huU => by
    obtain ⟨hstep, hsub, hdisj⟩ := hvalid
    have himm_sub : immVerts vs ⊆ U := immVerts_subset_of_valid hstep
    have hih : ∀ i j,
        (embUsedVerts (sub i j)).card = (k - 1) * bhtEdges (ch i j) ∧
        (embInnerVerts (vs i j) (sub i j)).card = bhtInner (ch i j) ∧
        (embEdges (vs i j) (sub i j)).card = bhtEdges (ch i j) ∧
        (∀ e ∈ embEdges (vs i j) (sub i j), e.card = k) ∧
        (∀ e ∈ embEdges (vs i j) (sub i j), (e ∩ embInnerVerts (vs i j) (sub i j)).Nonempty) :=
      fun i j ↦ validEmb_cards (hsub i j) (by
        intro hmem; exact (Finset.mem_sdiff.mp hmem).2 (by
          simp only [immVerts, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨i, j, rfl⟩))
    have hsub_disj_imm : ∀ i j, Disjoint (embUsedVerts (sub i j)) (immVerts vs) := fun i j ↦
      Disjoint.mono_left (embUsedVerts_subset_of_valid (hsub i j)) disjoint_sdiff_self_left
    -- Pairwise disjointness of `{vs i j} ∪ embUsedVerts (sub i j)` across `(i, j)`.
    have hbox_disj : ∀ p₁ p₂ : Fin d.1 × Fin (k - 1), p₁ ≠ p₂ →
        Disjoint (insert (vs p₁.1 p₁.2) (embUsedVerts (sub p₁.1 p₁.2)))
          (insert (vs p₂.1 p₂.2) (embUsedVerts (sub p₂.1 p₂.2))) := by
      intro p₁ p₂ hne
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_insert] at hx1 hx2
      have hmem_imm : ∀ p : Fin d.1 × Fin (k - 1), vs p.1 p.2 ∈ immVerts vs := fun p ↦ by
        simp only [immVerts, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨p.1, p.2, rfl⟩
      rcases hx1 with rfl | hx1 <;> rcases hx2 with hx2 | hx2
      · exact hne (hstep.2.1 hx2)
      · exact Finset.disjoint_left.mp (hsub_disj_imm p₂.1 p₂.2) hx2 (hmem_imm p₁)
      · subst hx2
        exact Finset.disjoint_left.mp (hsub_disj_imm p₁.1 p₁.2) hx1 (hmem_imm p₂)
      · exact Finset.disjoint_left.mp (hdisj p₁ p₂ hne) hx1 hx2
    -- 1. `embUsedVerts` card
    have hcard_used : (embUsedVerts (.node vs sub)).card = (k - 1) * bhtEdges (.node d ch) :=
      card_embUsedVerts_of_valid ⟨hstep, hsub, hdisj⟩
    -- 2. `embInnerVerts` card
    have hcard_inner : (embInnerVerts u (.node vs sub)).card = bhtInner (.node d ch) := by
      change (insert u (Finset.univ.biUnion fun i ↦
          Finset.univ.biUnion fun j ↦ embInnerVerts (vs i j) (sub i j))).card =
        1 + ∑ i : Fin d.1, ∑ j : Fin (k - 1), bhtInner (ch i j)
      have hu_not : u ∉ Finset.univ.biUnion fun i ↦ Finset.univ.biUnion fun j ↦
          embInnerVerts (vs i j) (sub i j) := by
        intro hmem
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hmem
        obtain ⟨i, j, hx⟩ := hmem
        have hsub' := embInnerVerts_subset_insert_used (vs i j) (sub i j) hx
        rw [Finset.mem_insert] at hsub'
        rcases hsub' with heq | hx'
        · exact huU (heq ▸ hstep.1 i j)
        · exact huU (Finset.sdiff_subset (embUsedVerts_subset_of_valid (hsub i j) hx'))
      rw [Finset.card_insert_of_notMem hu_not]
      have hbi : (Finset.univ.biUnion fun i : Fin d.1 ↦
          Finset.univ.biUnion fun j : Fin (k - 1) ↦ embInnerVerts (vs i j) (sub i j)).card =
          ∑ i : Fin d.1, ∑ j : Fin (k - 1), (embInnerVerts (vs i j) (sub i j)).card := by
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun i _ ↦ Finset.card_biUnion fun j₁ _ j₂ _ hj ↦
            Disjoint.mono (embInnerVerts_subset_insert_used _ _)
              (embInnerVerts_subset_insert_used _ _)
              (hbox_disj (i, j₁) (i, j₂) (by simp [hj]))
        · intro i₁ _ i₂ _ hi
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hx1 hx2
          obtain ⟨j₁, h1⟩ := hx1; obtain ⟨j₂, h2⟩ := hx2
          exact Finset.disjoint_left.mp (hbox_disj (i₁, j₁) (i₂, j₂) (by simp [hi]))
            (embInnerVerts_subset_insert_used _ _ h1) (embInnerVerts_subset_insert_used _ _ h2)
      rw [hbi]
      simp_rw [fun i j ↦ (hih i j).2.1]
      omega
    -- 3 & 4 & 5: `embEdges` card, `k`-uniformity, and nonempty intersection with `embInnerVerts`
    have hcard_imm_e : ∀ i : Fin d.1,
        (insert u (Finset.univ.image fun j : Fin (k - 1) ↦ vs i j)).card = k := by
      intro i
      have hu_ni : u ∉ Finset.univ.image fun j : Fin (k - 1) ↦ vs i j := by
        intro hmem
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hmem
        obtain ⟨j, hj⟩ := hmem
        exact huU (hj ▸ hstep.1 i j)
      have hinj_i : Function.Injective (fun j : Fin (k - 1) ↦ vs i j) := fun j₁ j₂ hj ↦
        (Prod.mk.inj (hstep.2.1 (show Function.uncurry vs (i, j₁) = Function.uncurry vs (i, j₂)
          from hj))).2
      rw [Finset.card_insert_of_notMem hu_ni, Finset.card_image_of_injective _ hinj_i,
        Finset.card_univ, Fintype.card_fin]
      omega
    have htop_inj : Function.Injective
        (fun i : Fin d.1 ↦ insert u (Finset.univ.image fun j : Fin (k - 1) ↦ vs i j)) := by
      intro i₁ i₂ heq
      dsimp only at heq
      have h0 : vs i₁ ⟨0, by omega⟩ ∈
          insert u (Finset.univ.image fun j : Fin (k - 1) ↦ vs i₂ j) := by
        rw [← heq]
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at h0
      rcases h0 with h0 | ⟨j₂, hj₂⟩
      · exact False.elim (huU (h0 ▸ hstep.1 i₁ ⟨0, by omega⟩))
      · exact (Prod.mk.inj (hstep.2.1 hj₂.symm)).1
    have hdisj_e : Disjoint
        (Finset.univ.image fun i : Fin d.1 ↦ insert u (Finset.univ.image fun j ↦ vs i j))
        (Finset.univ.biUnion fun i ↦ Finset.univ.biUnion fun j ↦ embEdges (vs i j) (sub i j)) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at h1
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at h2
      obtain ⟨i₁, rfl⟩ := h1; obtain ⟨i₂, j₂, he2⟩ := h2
      have hu_in := edge_subset_insert_used_of_mem_embEdges he2 (Finset.mem_insert_self u _)
      rw [Finset.mem_insert] at hu_in
      rcases hu_in with heq | hu'
      · exact huU (heq ▸ hstep.1 i₂ j₂)
      · exact huU (Finset.sdiff_subset (embUsedVerts_subset_of_valid (hsub i₂ j₂) hu'))
    have hsub_e_disj : ∀ p₁ p₂ : Fin d.1 × Fin (k - 1), p₁ ≠ p₂ →
        Disjoint (embEdges (vs p₁.1 p₁.2) (sub p₁.1 p₁.2))
          (embEdges (vs p₂.1 p₂.2) (sub p₂.1 p₂.2)) := by
      intro p₁ p₂ hne
      rw [Finset.disjoint_left]
      intro e h1 h2
      have he_ne : e.Nonempty := Finset.card_pos.mp (by rw [(hih p₁.1 p₁.2).2.2.2.1 e h1]; omega)
      obtain ⟨x, hx⟩ := he_ne
      exact Finset.disjoint_left.mp (hbox_disj p₁ p₂ hne)
        (edge_subset_insert_used_of_mem_embEdges h1 hx)
        (edge_subset_insert_used_of_mem_embEdges h2 hx)
    have hcard_edges : (embEdges u (.node vs sub)).card = bhtEdges (.node d ch) := by
      change ((Finset.univ.image fun i : Fin d.1 ↦
          insert u (Finset.univ.image fun j : Fin (k - 1) ↦ vs i j)) ∪
          Finset.univ.biUnion fun i ↦ Finset.univ.biUnion fun j ↦
            embEdges (vs i j) (sub i j)).card =
        d.1 + ∑ i : Fin d.1, ∑ j : Fin (k - 1), bhtEdges (ch i j)
      rw [Finset.card_union_of_disjoint hdisj_e, Finset.card_image_of_injective _ htop_inj,
        Finset.card_univ, Fintype.card_fin]
      have hbi : (Finset.univ.biUnion fun i : Fin d.1 ↦
          Finset.univ.biUnion fun j : Fin (k - 1) ↦ embEdges (vs i j) (sub i j)).card =
          ∑ i : Fin d.1, ∑ j : Fin (k - 1), (embEdges (vs i j) (sub i j)).card := by
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun i _ ↦ Finset.card_biUnion fun j₁ _ j₂ _ hj ↦
            hsub_e_disj (i, j₁) (i, j₂) (by simp [hj])
        · intro i₁ _ i₂ _ hi
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro e h1 h2
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at h1 h2
          obtain ⟨j₁, h1'⟩ := h1; obtain ⟨j₂, h2'⟩ := h2
          exact Finset.disjoint_left.mp (hsub_e_disj (i₁, j₁) (i₂, j₂) (by simp [hi])) h1' h2'
      rw [hbi]
      simp_rw [fun i j ↦ (hih i j).2.2.1]
    refine ⟨hcard_used, hcard_inner, hcard_edges, ?_, ?_⟩
    · intro e he
      simp only [embEdges, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion,
        Finset.mem_univ, true_and] at he
      rcases he with ⟨i, rfl⟩ | ⟨i, j, he'⟩
      · exact hcard_imm_e i
      · exact (hih i j).2.2.2.1 e he'
    · intro e he
      simp only [embEdges, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion,
        Finset.mem_univ, true_and] at he
      rcases he with ⟨i, rfl⟩ | ⟨i, j, he'⟩
      · exact ⟨u, Finset.mem_inter.mpr ⟨Finset.mem_insert_self u _, Finset.mem_insert_self u _⟩⟩
      · obtain ⟨w, hw⟩ := (hih i j).2.2.2.2 e he'
        rw [Finset.mem_inter] at hw
        refine ⟨w, Finset.mem_inter.mpr ⟨hw.1, Finset.mem_insert_of_mem ?_⟩⟩
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨i, j, hw.2⟩

/-- Any strictly increasing map `Fin m → Fin m` is the identity. -/
private lemma strictMono_fin_eq_id {m : ℕ} {g : Fin m → Fin m} (hg : StrictMono g) :
    g = id := by
  have hge : ∀ i : Fin m, i.1 ≤ (g i).1 := by
    intro ⟨i, hi⟩
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have h1 := ih (by omega)
      have hlt : (g ⟨i, by omega⟩).1 < (g ⟨i + 1, hi⟩).1 :=
        hg (show (⟨i, by omega⟩ : Fin m) < ⟨i + 1, hi⟩ from Nat.lt_succ_self i)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt h1 hlt)
  have hle : ∀ i : Fin m, (g i).1 ≤ i.1 := by
    intro ⟨i, hi⟩
    suffices ∀ d, ∀ j : Fin m, j.1 + d = m - 1 → (g j).1 ≤ j.1 by
      exact this (m - 1 - i) ⟨i, hi⟩ (by dsimp; omega)
    intro d
    induction d with
    | zero =>
      intro j hj
      have hj2 := (g j).2
      have hjm := j.2
      omega
    | succ d ih =>
      intro j hj
      have hjm := j.2
      have hj1 : j.1 + 1 < m := by omega
      have h1 := ih ⟨j.1 + 1, hj1⟩ (by dsimp; omega)
      dsimp at h1
      have hlt : (g j).1 < (g ⟨j.1 + 1, hj1⟩).1 :=
        hg (show j < ⟨j.1 + 1, hj1⟩ from Nat.lt_succ_self j.1)
      omega
  funext i
  exact Fin.ext (le_antisymm (hle i) (hge i))

/-- Two strictly increasing maps `Fin m → α` (`LinearOrder α`) with the same image are equal. -/
theorem strictMono_eq_of_image_eq {α : Type*} [LinearOrder α] {m : ℕ}
    {f g : Fin m → α} (hf : StrictMono f) (hg : StrictMono g)
    (him : Finset.univ.image f = Finset.univ.image g) : f = g := by
  have hmem : ∀ i : Fin m, ∃ j : Fin m, g j = f i := fun i ↦ by
    have h : f i ∈ Finset.univ.image g := him ▸ Finset.mem_image_of_mem f (Finset.mem_univ i)
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
    exact ⟨j, hj⟩
  choose σ hσ using hmem
  have hσ_mono : StrictMono σ := fun i₁ i₂ hlt ↦ by
    have hf_lt : f i₁ < f i₂ := hf hlt
    rw [← hσ i₁, ← hσ i₂] at hf_lt
    exact hg.lt_iff_lt.mp hf_lt
  have hσ_id := strictMono_fin_eq_id hσ_mono
  funext i
  have := hσ i
  rw [hσ_id] at this
  exact this.symm

/-- Exact step count:
`#{vs | IsValidStep hk U vs} * (d! * ((k - 1)!)^d) = U.card.descFactorial (d * (k - 1))`. -/
private lemma card_validStep_mul {k n d : ℕ} (hk : 2 ≤ k) (U : Finset (Fin n)) :
    (@Finset.filter (Fin d → Fin (k - 1) → Fin n) (IsValidStep hk U) (Classical.decPred _)
      Finset.univ).card * (d.factorial * ((k - 1).factorial) ^ d) =
      U.card.descFactorial (d * (k - 1)) := by
  classical
  let StepType := {vs : Fin d → Fin (k - 1) → Fin n // IsValidStep hk U vs}
  let GroupType := Equiv.Perm (Fin d) × (Fin d → Equiv.Perm (Fin (k - 1)))
  let toEmb : StepType × GroupType → (Fin d × Fin (k - 1) ↪ U) := fun ⟨⟨vs, hvs⟩, ⟨τ, σ⟩⟩ ↦
    ⟨fun p ↦ ⟨vs (τ p.1) (σ p.1 p.2), hvs.1 _ _⟩, fun p₁ p₂ hp ↦ by
      have heq : Function.uncurry vs (τ p₁.1, σ p₁.1 p₁.2) =
          Function.uncurry vs (τ p₂.1, σ p₂.1 p₂.2) := congrArg Subtype.val hp
      have hp' := hvs.2.1 heq
      have h1 : p₁.1 = p₂.1 := τ.injective (Prod.mk.inj hp').1
      have h2 : p₁.2 = p₂.2 := by
        have hp2 := (Prod.mk.inj hp').2
        rw [h1] at hp2
        exact (σ p₂.1).injective hp2
      exact Prod.ext h1 h2⟩
  have hbij : Function.Bijective toEmb := by
    constructor
    · rintro ⟨⟨vs₁, h1⟩, ⟨τ₁, σ₁⟩⟩ ⟨⟨vs₂, h2⟩, ⟨τ₂, σ₂⟩⟩ heq
      have hpt : ∀ i j, vs₁ (τ₁ i) (σ₁ i j) = vs₂ (τ₂ i) (σ₂ i j) := fun i j ↦
        congrArg (fun f : Fin d × Fin (k - 1) ↪ U ↦ (f (i, j)).1) heq
      have him_row : ∀ i : Fin d,
          Finset.univ.image (vs₁ (τ₁ i)) = Finset.univ.image (vs₂ (τ₂ i)) := by
        intro i
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, rfl⟩
          exact ⟨σ₂ i ((σ₁ i).symm j), by simpa using (hpt i ((σ₁ i).symm j)).symm⟩
        · rintro ⟨j, rfl⟩
          exact ⟨σ₁ i ((σ₂ i).symm j), by simpa using hpt i ((σ₂ i).symm j)⟩
      have hrow_eq : ∀ i : Fin d, vs₁ (τ₁ i) = vs₂ (τ₂ i) := fun i ↦
        strictMono_eq_of_image_eq (h1.2.2.1 _) (h2.2.2.1 _) (him_row i)
      have him_min : Finset.univ.image (fun i' ↦ vs₁ i' ⟨0, by omega⟩) =
          Finset.univ.image (fun i' ↦ vs₂ i' ⟨0, by omega⟩) := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i', rfl⟩
          refine ⟨τ₂ (τ₁.symm i'), ?_⟩
          have := congrFun (hrow_eq (τ₁.symm i')) ⟨0, by omega⟩
          simpa using this.symm
        · rintro ⟨i', rfl⟩
          refine ⟨τ₁ (τ₂.symm i'), ?_⟩
          have := congrFun (hrow_eq (τ₂.symm i')) ⟨0, by omega⟩
          simpa using this
      have hmin_eq := strictMono_eq_of_image_eq h1.2.2.2 h2.2.2.2 him_min
      have hτ : τ₁ = τ₂ := by
        ext i
        have h0 : vs₁ (τ₁ i) ⟨0, by omega⟩ = vs₂ (τ₂ i) ⟨0, by omega⟩ :=
          congrFun (hrow_eq i) ⟨0, by omega⟩
        rw [← congrFun hmin_eq (τ₂ i)] at h0
        have hm1 : StrictMono (fun i' : Fin d ↦ vs₁ i' ⟨0, by omega⟩) := h1.2.2.2
        exact congrArg Fin.val (hm1.injective h0)
      subst hτ
      have hvs : vs₁ = vs₂ := by
        funext i'
        simpa using hrow_eq (τ₁.symm i')
      subst hvs
      have hσ : σ₁ = σ₂ := by
        funext i
        ext j
        have h0 := hpt i j
        exact congrArg Fin.val ((Prod.mk.inj (h1.2.1 h0)).2)
      subst hσ; rfl
    · intro f
      -- Construct the canonical sorted `(vs, τ, σ)` for `f : Fin d × Fin (k - 1) ↪ U`.
      let A : Fin d → Finset (Fin n) := fun i ↦ Finset.univ.image fun j : Fin (k - 1) ↦ (f (i, j)).1
      have hA_card : ∀ i, (A i).card = k - 1 := fun i ↦ by
        dsimp only [A]
        rw [Finset.card_image_of_injective _ (fun j₁ j₂ hj ↦
          (Prod.mk.inj (f.injective (Subtype.ext hj))).2), Finset.card_univ, Fintype.card_fin]
      let eA : ∀ i, Fin (k - 1) ≃o A i := fun i ↦ (A i).orderIsoOfFin (hA_card i)
      let m : Fin d → Fin n := fun i ↦ (eA i ⟨0, by omega⟩).1
      have hm_inj : Function.Injective m := by
        intro i₁ i₂ heq
        have h1 : m i₁ ∈ A i₁ := (eA i₁ ⟨0, by omega⟩).2
        have h2 : m i₁ ∈ A i₂ := heq ▸ (eA i₂ ⟨0, by omega⟩).2
        simp only [A, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
        obtain ⟨j₁, hj₁⟩ := h1; obtain ⟨j₂, hj₂⟩ := h2
        exact (Prod.mk.inj (f.injective (Subtype.ext (hj₁.trans hj₂.symm)))).1
      let M : Finset (Fin n) := Finset.univ.image m
      have hM_card : M.card = d := by
        dsimp only [M]
        rw [Finset.card_image_of_injective _ hm_inj, Finset.card_univ, Fintype.card_fin]
      let eM : Fin d ≃o M := M.orderIsoOfFin hM_card
      let τ : Equiv.Perm (Fin d) :=
        Equiv.ofBijective (fun i ↦ eM.symm ⟨m i, Finset.mem_image_of_mem m (Finset.mem_univ i)⟩)
          ((Fintype.bijective_iff_injective_and_card _).mpr
            ⟨fun i₁ i₂ h ↦ hm_inj (congrArg Subtype.val (eM.symm.injective h)), rfl⟩)
      let vs : Fin d → Fin (k - 1) → Fin n := fun i' j' ↦ (eA (τ.symm i') j').1
      have hvs_valid : IsValidStep hk U vs := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro i' j'
          have hmem : vs i' j' ∈ A (τ.symm i') := (eA (τ.symm i') j').2
          simp only [A, Finset.mem_image, Finset.mem_univ, true_and] at hmem
          obtain ⟨j, hj⟩ := hmem
          exact hj ▸ (f (τ.symm i', j)).2
        · rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
          dsimp only [Function.uncurry, vs] at heq
          have h1 : (eA (τ.symm i₁) j₁).1 ∈ A (τ.symm i₁) := (eA _ _).2
          have h2 : (eA (τ.symm i₁) j₁).1 ∈ A (τ.symm i₂) := heq ▸ (eA _ _).2
          simp only [A, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
          obtain ⟨a₁, ha₁⟩ := h1; obtain ⟨a₂, ha₂⟩ := h2
          have hi_sym : τ.symm i₁ = τ.symm i₂ :=
            (Prod.mk.inj (f.injective (Subtype.ext (ha₁.trans ha₂.symm)))).1
          have hi : i₁ = i₂ := τ.symm.injective hi_sym
          subst hi
          have hj : j₁ = j₂ := (eA (τ.symm i₁)).injective (Subtype.ext heq)
          exact Prod.ext rfl hj
        · intro i' j₁ j₂ hlt
          exact (eA (τ.symm i')).strictMono hlt
        · intro i₁ i₂ hlt
          have hval : ∀ i', vs i' ⟨0, by omega⟩ = (eM i').1 := fun i' ↦ by
            have hτs : τ (τ.symm i') = i' := τ.apply_symm_apply i'
            have hdef : τ (τ.symm i') =
                eM.symm ⟨m (τ.symm i'), Finset.mem_image_of_mem m (Finset.mem_univ _)⟩ := rfl
            have happly := congrArg (fun x ↦ (eM x).1) (hdef.symm.trans hτs)
            simpa [vs, m] using happly
          rw [hval i₁, hval i₂]
          exact eM.strictMono hlt
      let σ : Fin d → Equiv.Perm (Fin (k - 1)) := fun i ↦
        Equiv.ofBijective
          (fun j ↦ (eA i).symm ⟨(f (i, j)).1, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
          ((Fintype.bijective_iff_injective_and_card _).mpr
            ⟨fun j₁ j₂ h ↦ by
              have hval : (f (i, j₁)).1 = (f (i, j₂)).1 :=
                congrArg (Subtype.val : A i → Fin n) ((eA i).symm.injective h)
              exact (Prod.mk.inj (f.injective (Subtype.ext hval))).2,
              rfl⟩)
      refine ⟨⟨⟨vs, hvs_valid⟩, ⟨τ, σ⟩⟩, ?_⟩
      ext ⟨i, j⟩
      change (vs (τ i) (σ i j)).1 = (f (i, j)).1.1
      have hσ : σ i j = (eA i).symm ⟨(f (i, j)).1,
          Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩ := rfl
      rw [hσ]
      dsimp only [vs]
      have h1 : (eA (τ.symm (τ i)) ((eA i).symm ⟨(f (i, j)).1,
          Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)).1 =
        (eA i ((eA i).symm ⟨(f (i, j)).1,
          Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)).1 := by
        rw [τ.symm_apply_apply i]
      rw [h1, OrderIso.apply_symm_apply]
  have hcard_eq : Fintype.card (StepType × GroupType) = Fintype.card (Fin d × Fin (k - 1) ↪ U) :=
    Fintype.card_of_bijective hbij
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_perm, Fintype.card_pi,
    Fintype.card_fin, Fintype.card_embedding_eq, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_coe] at hcard_eq
  simp only [Fintype.card_perm, Fintype.card_fin, Finset.prod_const, Finset.card_univ] at hcard_eq
  have hstep_c : Fintype.card StepType =
      (@Finset.filter (Fin d → Fin (k - 1) → Fin n) (IsValidStep hk U) (Classical.decPred _)
        Finset.univ).card := by
    rw [Fintype.card_subtype]
  rwa [hstep_c] at hcard_eq

/-- Exact count of valid ordered embeddings of `T` inside pool `U`:
`#{φ | IsValidEmb hk U φ} * bhtSymFactor T = U.card.descFactorial ((k - 1) * bhtEdges T)`. -/
theorem card_validEmb_mul_symFactor {k D n : ℕ} (hk : 2 ≤ k) :
    ∀ {r : ℕ} (T : BoundedHypertree k D r) (U : Finset (Fin n)),
      (@Finset.filter (RawEmb n T) (IsValidEmb hk U) (Classical.decPred _)
        (@Finset.univ _ (rawEmbFintype T))).card * bhtSymFactor T =
        U.card.descFactorial ((k - 1) * bhtEdges T)
  | 0, .leaf, U => by
    let _ : Fintype (RawEmb (k := k) (D := D) n .leaf) := rawEmbFintype .leaf
    have hfilt : (@Finset.filter (RawEmb (k := k) (D := D) n .leaf) (IsValidEmb hk U)
        (Classical.decPred _) (@Finset.univ _ (rawEmbFintype .leaf))) =
        (@Finset.univ _ (rawEmbFintype .leaf)) := by
      ext φ; cases φ; simp [IsValidEmb]
    have hc1 : (@Finset.univ _ (rawEmbFintype (k := k) (D := D) (n := n) .leaf)).card = 1 := by
      rw [Finset.card_univ]
      exact (Fintype.card_congr rawEmbLeafEquiv).trans Fintype.card_unit
    rw [hfilt, hc1, bhtSymFactor_leaf, bhtEdges_leaf]
    simp
  | r + 1, .node d ch, U => by
    classical
    let _ : ∀ i j, Fintype (RawEmb n (ch i j)) := fun i j ↦ rawEmbFintype (ch i j)
    let _ : Fintype (RawEmb n (.node d ch)) := rawEmbFintype (.node d ch)
    have hdisj_tuple : ∀ (s : Finset (Fin d.1 × Fin (k - 1))) (W : Finset (Fin n)),
        (Finset.univ.filter (fun sub : ∀ p : s, RawEmb n (ch p.1.1 p.1.2) ↦
          (∀ p, IsValidEmb hk W (sub p)) ∧
          (∀ p₁ p₂ : s, p₁ ≠ p₂ → Disjoint (embUsedVerts (sub p₁)) (embUsedVerts (sub p₂))))).card *
          (∏ p ∈ s, bhtSymFactor (ch p.1 p.2)) =
          W.card.descFactorial (∑ p ∈ s, (k - 1) * bhtEdges (ch p.1 p.2)) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro W
        have hcard1 : (Finset.univ.filter (fun sub : ∀ p : (∅ : Finset (Fin d.1 × Fin (k - 1))),
            RawEmb n (ch p.1.1 p.1.2) ↦
            (∀ p, IsValidEmb hk W (sub p)) ∧
            (∀ p₁ p₂, p₁ ≠ p₂ →
              Disjoint (embUsedVerts (sub p₁)) (embUsedVerts (sub p₂))))).card = 1 := by
          have : (Finset.univ.filter (fun sub : ∀ p : (∅ : Finset (Fin d.1 × Fin (k - 1))),
              RawEmb n (ch p.1.1 p.1.2) ↦
              (∀ p, IsValidEmb hk W (sub p)) ∧
              (∀ p₁ p₂, p₁ ≠ p₂ →
                Disjoint (embUsedVerts (sub p₁)) (embUsedVerts (sub p₂))))) = Finset.univ := by
            ext f; simp
          rw [this, Finset.card_univ, Fintype.card_pi]
          simp
        rw [hcard1]; simp
      | @insert a s ha ih =>
        intro W
        let SubIns := ∀ p : (insert a s : Finset (Fin d.1 × Fin (k - 1))), RawEmb n (ch p.1.1 p.1.2)
        let SubS := ∀ p : s, RawEmb n (ch p.1.1 p.1.2)
        let ValidAll := Finset.univ.filter fun sub : SubIns ↦
          (∀ p, IsValidEmb hk W (sub p)) ∧
          (∀ p₁ p₂, p₁ ≠ p₂ → Disjoint (embUsedVerts (sub p₁)) (embUsedVerts (sub p₂)))
        let ValidA := @Finset.filter (RawEmb n (ch a.1 a.2)) (IsValidEmb hk W)
          (Classical.decPred _) (@Finset.univ _ (rawEmbFintype (ch a.1 a.2)))
        have hfib : ∀ φa ∈ ValidA,
            (ValidAll.filter fun sub ↦ sub ⟨a, Finset.mem_insert_self a s⟩ = φa).card *
              (∏ p ∈ s, bhtSymFactor (ch p.1 p.2)) =
            (W.card - (k - 1) * bhtEdges (ch a.1 a.2)).descFactorial
              (∑ p ∈ s, (k - 1) * bhtEdges (ch p.1 p.2)) := by
          intro φa hφa
          have hφa_val : IsValidEmb hk W φa :=
            ((@Finset.mem_filter _ _ (Classical.decPred _)).mp hφa).2
          let W' := W \ embUsedVerts φa
          have hW'_card : W'.card = W.card - (k - 1) * bhtEdges (ch a.1 a.2) := by
            dsimp only [W']
            rw [Finset.card_sdiff_of_subset (embUsedVerts_subset_of_valid hφa_val),
              card_embUsedVerts_of_valid hφa_val]
          have hbij : (ValidAll.filter fun sub ↦ sub ⟨a, Finset.mem_insert_self a s⟩ = φa).card =
              (Finset.univ.filter fun sub' : SubS ↦
                (∀ p, IsValidEmb hk W' (sub' p)) ∧
                (∀ p₁ p₂, p₁ ≠ p₂ →
                  Disjoint (embUsedVerts (sub' p₁)) (embUsedVerts (sub' p₂)))).card := by
            refine Finset.card_bij
              (fun sub _ ↦ fun p : s ↦ sub ⟨p.1, Finset.mem_insert_of_mem p.2⟩)
              (fun sub hsub ↦ ?_)
              (fun sub₁ h1 sub₂ h2 heq ↦ ?_)
              (fun sub' hsub' ↦ ?_)
            · rw [Finset.mem_filter] at hsub
              obtain ⟨hV, hfa⟩ := hsub
              rw [Finset.mem_filter] at hV
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, fun p ↦ ?_, fun p₁ p₂ hne ↦
                hV.2.2 ⟨p₁.1, Finset.mem_insert_of_mem p₁.2⟩ ⟨p₂.1, Finset.mem_insert_of_mem p₂.2⟩
                  (fun h ↦ hne (Subtype.ext (congrArg (Subtype.val : ↥(insert a s) → _) h)))⟩
              refine (isValidEmb_iff_subset Finset.sdiff_subset).mpr ⟨hV.2.1 _, ?_⟩
              intro x hx
              have hxW :=
                embUsedVerts_subset_of_valid (hV.2.1 ⟨p.1, Finset.mem_insert_of_mem p.2⟩) hx
              have hne_a : (⟨p.1, Finset.mem_insert_of_mem p.2⟩ : ↥(insert a s)) ≠
                  ⟨a, Finset.mem_insert_self a s⟩ := fun h ↦ by
                have hpa : p.1 = a := congrArg (Subtype.val : ↥(insert a s) → _) h
                exact ha (hpa ▸ p.2)
              have hdj := hV.2.2 _ _ hne_a
              rw [hfa] at hdj
              exact Finset.mem_sdiff.mpr ⟨hxW, Finset.disjoint_left.mp hdj hx⟩
            · rw [Finset.mem_filter] at h1 h2
              funext ⟨p, hp⟩
              by_cases hpa : p = a
              · subst hpa; exact h1.2.trans h2.2.symm
              · have hps : p ∈ s := (Finset.mem_insert.mp hp).resolve_left hpa
                exact congrFun heq ⟨p, hps⟩
            · rw [Finset.mem_filter] at hsub'
              let sub : SubIns := fun p ↦
                if h : p.1 = a then cast (by rw [h]) φa
                else sub' ⟨p.1, (Finset.mem_insert.mp p.2).resolve_left h⟩
              refine ⟨sub, ?_, ?_⟩
              · rw [Finset.mem_filter, Finset.mem_filter]
                refine ⟨⟨Finset.mem_univ _, fun p ↦ ?_, fun p₁ p₂ hne ↦ ?_⟩, ?_⟩
                · dsimp only [sub]
                  by_cases hpa : p.1 = a
                  · simp only [hpa, ↓reduceDIte]
                    cases p with
                    | mk pv hp =>
                      dsimp only at hpa; subst hpa; exact hφa_val
                  · simp only [hpa, ↓reduceDIte]
                    exact ((isValidEmb_iff_subset Finset.sdiff_subset).mp
                      (hsub'.2.1 ⟨p.1, (Finset.mem_insert.mp p.2).resolve_left hpa⟩)).1
                · dsimp only [sub]
                  by_cases h1 : p₁.1 = a <;> by_cases h2 : p₂.1 = a
                  · exfalso; exact hne (Subtype.ext (h1.trans h2.symm))
                  · simp only [h1, h2, ↓reduceDIte]
                    cases p₁ with
                    | mk pv1 hp1 =>
                      dsimp only at h1; subst h1
                      have hsubW' := embUsedVerts_subset_of_valid
                        (hsub'.2.1 ⟨p₂.1, (Finset.mem_insert.mp p₂.2).resolve_left h2⟩)
                      exact Disjoint.mono_right hsubW' disjoint_sdiff_self_right
                  · simp only [h1, h2, ↓reduceDIte]
                    cases p₂ with
                    | mk pv2 hp2 =>
                      dsimp only at h2; subst h2
                      have hsubW' := embUsedVerts_subset_of_valid
                        (hsub'.2.1 ⟨p₁.1, (Finset.mem_insert.mp p₁.2).resolve_left h1⟩)
                      exact Disjoint.mono_left hsubW' disjoint_sdiff_self_left
                  · simp only [h1, h2, ↓reduceDIte]
                    exact hsub'.2.2 _ _
                      (fun h ↦ hne (Subtype.ext (congrArg (Subtype.val : ↥s → _) h)))
                · dsimp only [sub]; simp
              · funext ⟨p, hp⟩
                have hne : p ≠ a := fun h ↦ ha (h ▸ hp)
                simp [sub, hne]
          rw [hbij, ← hW'_card]
          exact ih W'
        have hpart : ValidAll.card = ∑ φa ∈ ValidA,
            (ValidAll.filter fun sub ↦ sub ⟨a, Finset.mem_insert_self a s⟩ = φa).card := by
          rw [← Finset.card_biUnion]
          · congr 1
            ext sub
            simp only [Finset.mem_biUnion, Finset.mem_filter]
            constructor
            · intro hsub
              refine ⟨sub ⟨a, Finset.mem_insert_self a s⟩, ?_, hsub, rfl⟩
              rw [Finset.mem_filter] at hsub
              exact (@Finset.mem_filter _ _ (Classical.decPred _)).mpr
                ⟨Finset.mem_univ _, hsub.2.1 ⟨a, Finset.mem_insert_self a s⟩⟩
            · rintro ⟨_, _, hsub, _⟩; exact hsub
          · intro x₁ _ x₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro sub h1 h2
            rw [Finset.mem_filter] at h1 h2
            exact hne (h1.2.symm.trans h2.2)
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        calc ValidAll.card * (bhtSymFactor (ch a.1 a.2) * ∏ p ∈ s, bhtSymFactor (ch p.1 p.2))
            = bhtSymFactor (ch a.1 a.2) *
                ∑ φa ∈ ValidA,
                  (ValidAll.filter fun sub ↦ sub ⟨a, Finset.mem_insert_self a s⟩ = φa).card *
                    (∏ p ∈ s, bhtSymFactor (ch p.1 p.2)) := by
                rw [hpart, Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = bhtSymFactor (ch a.1 a.2) *
                (ValidA.card * (W.card - (k - 1) * bhtEdges (ch a.1 a.2)).descFactorial
                  (∑ p ∈ s, (k - 1) * bhtEdges (ch p.1 p.2))) := by
                rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
          _ = (ValidA.card * bhtSymFactor (ch a.1 a.2)) *
                (W.card - (k - 1) * bhtEdges (ch a.1 a.2)).descFactorial
                  (∑ p ∈ s, (k - 1) * bhtEdges (ch p.1 p.2)) := by ring
          _ = W.card.descFactorial ((k - 1) * bhtEdges (ch a.1 a.2)) *
                (W.card - (k - 1) * bhtEdges (ch a.1 a.2)).descFactorial
                  (∑ p ∈ s, (k - 1) * bhtEdges (ch p.1 p.2)) := by
                rw [card_validEmb_mul_symFactor hk (ch a.1 a.2) W]
          _ = W.card.descFactorial ((k - 1) * bhtEdges (ch a.1 a.2) +
                ∑ p ∈ s, (k - 1) * bhtEdges (ch p.1 p.2)) :=
                descFactorial_mul_descFactorial_sub _ _ _
    let ValidStep := @Finset.filter (Fin d.1 → Fin (k - 1) → Fin n) (IsValidStep hk U)
      (Classical.decPred _) Finset.univ
    let ValidNode := @Finset.filter (RawEmb n (.node d ch)) (IsValidEmb hk U)
      (Classical.decPred _) (@Finset.univ _ (rawEmbFintype (.node d ch)))
    let headOf : RawEmb n (.node d ch) → (Fin d.1 → Fin (k - 1) → Fin n)
      | .node vs _ => vs
    let tailOf : RawEmb n (.node d ch) → ∀ i j, RawEmb n (ch i j)
      | .node _ sub => sub
    have hfib_step : ∀ vs ∈ ValidStep,
        (ValidNode.filter fun φ ↦ headOf φ = vs).card *
          (∏ i : Fin d.1, ∏ j : Fin (k - 1), bhtSymFactor (ch i j)) =
        (U.card - d.1 * (k - 1)).descFactorial
          (∑ i : Fin d.1, ∑ j : Fin (k - 1), (k - 1) * bhtEdges (ch i j)) := by
      intro vs hvs
      have hvs_val : IsValidStep hk U vs :=
        ((@Finset.mem_filter _ _ (Classical.decPred _)).mp hvs).2
      let W := U \ immVerts vs
      have hW_card : W.card = U.card - d.1 * (k - 1) := by
        dsimp only [W]
        rw [Finset.card_sdiff_of_subset (immVerts_subset_of_valid hvs_val),
          card_immVerts_of_valid hvs_val]
      have hbij : (ValidNode.filter fun φ ↦ headOf φ = vs).card =
          (Finset.univ.filter (fun sub : ∀ p : (Finset.univ : Finset (Fin d.1 × Fin (k - 1))),
            RawEmb n (ch p.1.1 p.1.2) ↦
            (∀ p, IsValidEmb hk W (sub p)) ∧
            (∀ p₁ p₂, p₁ ≠ p₂ →
              Disjoint (embUsedVerts (sub p₁)) (embUsedVerts (sub p₂))))).card := by
        refine Finset.card_bij
          (fun φ _ ↦ fun p ↦ tailOf φ p.1.1 p.1.2)
          (fun φ hφ ↦ ?_)
          (fun φ₁ h1 φ₂ h2 heq ↦ ?_)
          (fun sub hsub ↦ ?_)
        · rw [Finset.mem_filter] at hφ
          obtain ⟨hN, h1⟩ := hφ
          have hN' := ((@Finset.mem_filter _ _ (Classical.decPred _)).mp hN).2
          cases φ with
          | node vs' sub' =>
            dsimp only [headOf, tailOf] at h1 ⊢
            subst h1
            rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ _, fun p ↦ hN'.2.1 p.1.1 p.1.2, fun p₁ p₂ hne ↦
              hN'.2.2 p₁.1 p₂.1 (fun h ↦ hne (Subtype.ext h))⟩
        · rw [Finset.mem_filter] at h1 h2
          cases φ₁ with
          | node vs₁ sub₁ =>
            cases φ₂ with
            | node vs₂ sub₂ =>
              dsimp only [headOf, tailOf] at h1 h2 heq
              have hv : vs₁ = vs₂ := h1.2.trans h2.2.symm
              subst hv
              congr 1
              funext i j
              exact congrFun heq ⟨(i, j), Finset.mem_univ _⟩
        · rw [Finset.mem_filter] at hsub
          refine ⟨.node vs (fun i j ↦ sub ⟨(i, j), Finset.mem_univ _⟩), ?_, ?_⟩
          · rw [Finset.mem_filter]
            refine ⟨(@Finset.mem_filter _ _ (Classical.decPred _)).mpr
              ⟨Finset.mem_univ _, hvs_val, fun i j ↦ hsub.2.1 ⟨(i, j), Finset.mem_univ _⟩,
                fun p₁ p₂ hne ↦ hsub.2.2 ⟨p₁, Finset.mem_univ _⟩ ⟨p₂, Finset.mem_univ _⟩
                  (fun h ↦ hne (congrArg Subtype.val h))⟩, rfl⟩
          · funext ⟨⟨i, j⟩, _⟩; rfl
      rw [hbij, ← hW_card]
      have ht := hdisj_tuple Finset.univ W
      rw [Fintype.prod_prod_type, Fintype.sum_prod_type] at ht
      exact ht
    have hpart_step : ValidNode.card =
        ∑ vs ∈ ValidStep, (ValidNode.filter fun φ ↦ headOf φ = vs).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext φ
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · intro hφ
          have hφ' := ((@Finset.mem_filter _ _ (Classical.decPred _)).mp hφ).2
          cases φ with
          | node vs sub =>
            exact ⟨vs, (@Finset.mem_filter _ _ (Classical.decPred _)).mpr
              ⟨Finset.mem_univ _, hφ'.1⟩, hφ, rfl⟩
        · rintro ⟨_, _, hφ, _⟩; exact hφ
      · intro x₁ _ x₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro φ h1 h2
        rw [Finset.mem_filter] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
    have hsum_edges : (k - 1) * bhtEdges (.node d ch) =
        d.1 * (k - 1) + ∑ i : Fin d.1, ∑ j : Fin (k - 1), (k - 1) * bhtEdges (ch i j) := by
      change (k - 1) * (d.1 + ∑ i : Fin d.1, ∑ j : Fin (k - 1), bhtEdges (ch i j)) = _
      simp_rw [← Finset.mul_sum]
      ring
    rw [hsum_edges]
    change ValidNode.card * (d.1.factorial * ((k - 1).factorial) ^ d.1 *
        ∏ i : Fin d.1, ∏ j : Fin (k - 1), bhtSymFactor (ch i j)) = _
    calc ValidNode.card *
          (d.1.factorial * ((k - 1).factorial) ^ d.1 *
            ∏ i : Fin d.1, ∏ j : Fin (k - 1), bhtSymFactor (ch i j))
        = (d.1.factorial * ((k - 1).factorial) ^ d.1) *
            ∑ vs ∈ ValidStep, (ValidNode.filter fun φ ↦ headOf φ = vs).card *
              (∏ i : Fin d.1, ∏ j : Fin (k - 1), bhtSymFactor (ch i j)) := by
            rw [hpart_step, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (ValidStep.card * (d.1.factorial * ((k - 1).factorial) ^ d.1)) *
            (U.card - d.1 * (k - 1)).descFactorial
              (∑ i : Fin d.1, ∑ j : Fin (k - 1), (k - 1) * bhtEdges (ch i j)) := by
            rw [Finset.sum_congr rfl hfib_step, Finset.sum_const, smul_eq_mul]; ring
      _ = U.card.descFactorial (d.1 * (k - 1)) *
            (U.card - d.1 * (k - 1)).descFactorial
              (∑ i : Fin d.1, ∑ j : Fin (k - 1), (k - 1) * bhtEdges (ch i j)) := by
            rw [card_validStep_mul hk U]
      _ = U.card.descFactorial
            (d.1 * (k - 1) + ∑ i : Fin d.1, ∑ j : Fin (k - 1), (k - 1) * bhtEdges (ch i j)) :=
            descFactorial_mul_descFactorial_sub _ _ _

end OrderedEmbeddings

end Papers.arxiv_2203_15496
