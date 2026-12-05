module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan Zhou, Xuding Zhu, "Multiple
   DP-coloring of planar graphs without 3-cycles and normally adjacent 4-cycles",
   arXiv:2201.12028, https://arxiv.org/abs/2201.12028, DOI:
   https://doi.org/10.1007/s00373-022-02575-y. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_12028.AlternatingPaths

/-!
# Path Tail Reduction Helpers for Lemma 3.1

Helper lemmas reducing long paths by precoloring an endpoint or cutting off a 3-vertex tail via
`StronglyExtendable` on `P₃`, used to establish `isMultiDpColorable_path_tail_two` and Lemma 3.1.

## Main declarations

* `Papers.arxiv_2201_12028.isMultiDpColorable_path_reduce_last`: deleting the last vertex of
  `pathGraph s` reduces `(f, g)`-DP-colorability to `pathGraph (s - 1)`.
* `Papers.arxiv_2201_12028.isMultiDpColorable_threePath_tail_two`: `(3, 4)`-like 3-path with
  tail list size at least `2b`.
* `Papers.arxiv_2201_12028.stronglyExtendable_threePath_left_end`: strong extendability from a
  single endpoint of an induced 3-path.
* `Papers.arxiv_2201_12028.pathGraph_cut_left3`: cutting off the last 3 vertices of
  `pathGraph s` via `stronglyExtendable_threePath`.

## Source correspondence

Corresponds to `2021-10-16.tex`:
* Lemma 3.1: lines 447–488.

## Formalization Notes

See `Papers/arxiv_2201_12028/AlternatingPaths.lean` for counterexamples to the unguarded strong
extendability claim in Lemma 3.1.
-/

public section

namespace Papers.arxiv_2201_12028

open SimpleGraph

private lemma finset_exists_between_red {α : Type*} {A B : Finset α}
    (hAB : A ⊆ B) {m : ℕ} (hm₁ : A.card ≤ m) (hm₂ : m ≤ B.card) :
    ∃ S : Finset α, A ⊆ S ∧ S ⊆ B ∧ S.card = m := by
  classical
  have hdiff_le : m - A.card ≤ (B \ A).card := by
    rw [Finset.card_sdiff_of_subset hAB]
    omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hdiff_le
  refine ⟨A ∪ T, Finset.subset_union_left,
    Finset.union_subset hAB (hTsub.trans Finset.sdiff_subset), ?_⟩
  have hdisj : Disjoint A T := Finset.disjoint_left.mpr fun x hxA hxT ↦
    (Finset.mem_sdiff.mp (hTsub hxT)).2 hxA
  rw [Finset.card_union_of_disjoint hdisj, hTcard]
  omega

/-- Pre-coloring the last vertex of `pathGraph s` reduces `(f, g)`-DP-colorability to
`pathGraph (s - 1)`. -/
theorem isMultiDpColorable_path_reduce_last {s : ℕ} (hs : 2 ≤ s) (f g : Fin s → ℕ)
    (hlast : g ⟨s - 1, by omega⟩ ≤ f ⟨s - 1, by omega⟩)
    (hred : (pathGraph (s - 1)).IsMultiDpColorable
      (fun i : Fin (s - 1) ↦ if i.1 + 2 = s then f ⟨s - 2, by omega⟩ - g ⟨s - 1, by omega⟩
        else f ⟨i.1, by omega⟩)
      (fun i : Fin (s - 1) ↦ g ⟨i.1, by omega⟩)) :
    (pathGraph s).IsMultiDpColorable f g := by
  classical
  intro C ℋ hf
  let last : Fin s := ⟨s - 1, by omega⟩
  obtain ⟨A₀, hA₀sub, hA₀c⟩ := Finset.exists_subset_card_eq (n := g last)
    (by rw [hf last]; exact hlast)
  let A : Fin s → Finset C := fun i ↦ if i = last then A₀ else ∅
  have hAsub : ∀ i, A i ⊆ ℋ.list i := fun i ↦ by
    by_cases hi : i = last <;> simp [A, hi, hA₀sub]
  let S : Set (Fin s) := {last}
  let T : Set (Fin s) := {i : Fin s | i.1 < s - 1}
  have hST : S ∪ T = Set.univ := by
    ext i; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, Set.mem_univ,
      iff_true, S, T, last, Fin.ext_iff]; omega
  have hDisj : Disjoint S T := Set.disjoint_left.mpr fun i hiS hiT ↦ by
    simp only [S, Set.mem_singleton_iff] at hiS
    simp only [T, Set.mem_ofPred_eq, hiS, last] at hiT; omega
  let e := pathGraphSubIso s (s - 1) (by omega) T (fun _ ↦ Iff.rfl)
  let ℋ' := ((ℋ.subcover (crossBlockSet ℋ A)).induce T).comapIso e
  have hf' : ∀ i : Fin (s - 1),
      (if i.1 + 2 = s then f ⟨s - 2, by omega⟩ - g last else f ⟨i.1, by omega⟩) ≤
        (ℋ'.list i).card := fun i ↦ by
    rw [DpCover.comapIso_list, DpCover.card_induce_list]
    have hcard := card_subcover_crossBlockSet_on_ge ℋ A hAsub S
      (fun u hu ↦ by simp [A, show u ≠ last from fun h ↦ hu (h ▸ rfl)]) ⟨i.1, by omega⟩
    rw [hf ⟨i.1, by omega⟩] at hcard
    have hnotS : (⟨i.1, by omega⟩ : Fin s) ∉ S := by
      simp [S, last, Fin.ext_iff]; omega
    simp only [hnotS, ↓reduceIte, zero_add] at hcard
    by_cases hi2 : i.1 + 2 = s
    · have hnbr_le : ∑ u ∈ ((pathGraph s).neighborFinset ⟨i.1, by omega⟩).filter (· ∈ S),
          (A u).card ≤ g last := by
        have hsub : ((pathGraph s).neighborFinset ⟨i.1, by omega⟩).filter (· ∈ S) ⊆ {last} :=
          fun w hw ↦ Finset.mem_singleton.mpr (Finset.mem_filter.mp hw).2
        refine (Finset.sum_le_sum_of_subset hsub).trans ?_
        simp [A, hA₀c]
      have heq : (⟨i.1, by omega⟩ : Fin s) = ⟨s - 2, by omega⟩ := Fin.ext (by dsimp only; omega)
      simp only [hi2, ↓reduceIte, ← heq]
      exact le_trans (Nat.sub_le_sub_left hnbr_le _) hcard
    · have hfil : ((pathGraph s).neighborFinset ⟨i.1, by omega⟩).filter (· ∈ S) = ∅ :=
        Finset.eq_empty_of_forall_notMem fun u hu ↦ by
          rcases Finset.mem_filter.mp hu with ⟨hadj, huS⟩
          rw [Set.mem_singleton_iff] at huS; rw [mem_neighborFinset, pathGraph_adj, huS] at hadj
          simp [last] at hadj; omega
      simp only [hi2, ↓reduceIte]
      rwa [hfil, Finset.sum_empty, Nat.sub_zero] at hcard
  have hcol' : ℋ'.IsColorable (fun i : Fin (s - 1) ↦ g ⟨i.1, by omega⟩) :=
    (hred.mono_left hf') ℋ' (fun _ ↦ rfl)
  have hcolT : ((ℋ.subcover (crossBlockSet ℋ A)).induce T).IsColorable (fun u : T ↦ g u.1) := by
    rwa [← DpCover.isColorable_comapIso_iff (e := e)]
  obtain ⟨ψT, hψT⟩ := DpCover.isColorable_iff_exists_isVertexColoring.mp hcolT
  exact (isVertexColoring_of_subcover_crossBlockSet_induce hST hDisj hAsub
    (fun v hv ↦ by simp [A, show v ≠ last from fun h ↦ hv (h ▸ rfl)])
    (fun v hv ↦ by obtain rfl := Set.mem_singleton_iff.mp hv; simp [A, hA₀c])
    (fun u v hu hv huv ↦ by
      obtain rfl := Set.mem_singleton_iff.mp hu; obtain rfl := Set.mem_singleton_iff.mp hv
      exact absurd huv ((pathGraph s).loopless.irrefl _)) hψT).toIsColorable

/-- A 3-path with list sizes `(≥ a - b, a - 2b, ≥ 2b)` (`7b ≤ 2a`) is `(f, b)`-DP-colorable. -/
theorem isMultiDpColorable_threePath_tail_two {a b : ℕ} (hab : 7 * b ≤ 2 * a)
    {f : Fin 3 → ℕ} (hf0 : a - b ≤ f 0) (hf1 : f 1 = a - 2 * b) (hf2 : 2 * b ≤ f 2) :
    (pathGraph 3).IsMultiDpColorable f (fun _ ↦ b) := by
  classical
  intro C ℋ hf
  let M₀ : Finset C := (ℋ.list 0).filter fun x ↦ ∃ y ∈ ℋ.list 1, ℋ.graph.Adj x y
  have hM₀_le : M₀.card ≤ a - 2 * b := by
    have hcard := card_matched_to_subset_le ℋ (u := (1 : Fin 3)) (v := (0 : Fin 3))
      (by rw [pathGraph_adj]; decide) (ℋ.list 1) Finset.Subset.rfl
    rw [hf 1, hf1] at hcard
    simpa only [M₀, SimpleGraph.adj_comm] using hcard
  have hsdiff0 : ((ℋ.list 0) \ M₀).card = (ℋ.list 0).card - M₀.card :=
    Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
  obtain ⟨A₀, hA₀sub', hA₀c⟩ := Finset.exists_subset_card_eq (n := b)
    (by rw [hsdiff0, hf 0]; omega : b ≤ ((ℋ.list 0) \ M₀).card)
  have hA₀sub : A₀ ⊆ ℋ.list 0 := hA₀sub'.trans Finset.sdiff_subset
  obtain ⟨A₁, hA₁sub, hA₁c⟩ := Finset.exists_subset_card_eq (n := b)
    (by rw [hf 1, hf1]; omega : b ≤ (ℋ.list 1).card)
  let F₂ : Finset C := (ℋ.list 2).filter fun y ↦ ∃ x ∈ A₁, ℋ.graph.Adj x y
  have hF₂_le : F₂.card ≤ b := by
    simpa [F₂, hA₁c] using card_matched_to_subset_le ℋ (u := (1 : Fin 3)) (v := (2 : Fin 3))
      (by rw [pathGraph_adj]; decide) A₁ hA₁sub
  have hsdiff2 : ((ℋ.list 2) \ F₂).card = (ℋ.list 2).card - F₂.card :=
    Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
  obtain ⟨A₂, hA₂sub', hA₂c⟩ := Finset.exists_subset_card_eq (n := b)
    (by rw [hsdiff2, hf 2]; omega : b ≤ ((ℋ.list 2) \ F₂).card)
  have hA₂sub : A₂ ⊆ ℋ.list 2 := hA₂sub'.trans Finset.sdiff_subset
  refine DpCover.IsVertexColoring.toIsColorable (φ := ![A₀, A₁, A₂])
    (DpCover.isVertexColoring_iff.mpr ⟨fun v ↦ by fin_cases v <;> simp [hA₀sub, hA₁sub, hA₂sub],
      fun v ↦ by fin_cases v <;> simp [hA₀c, hA₁c, hA₂c], fun u v huv x hx y hy ↦ ?_⟩)
  have hn01 : ∀ a ∈ A₀, ∀ b' ∈ A₁, ¬ ℋ.graph.Adj a b' := fun a ha b' hb' hxy ↦
    (Finset.mem_sdiff.mp (hA₀sub' ha)).2 (Finset.mem_filter.mpr ⟨hA₀sub ha, b', hA₁sub hb', hxy⟩)
  have hn12 : ∀ a ∈ A₁, ∀ b' ∈ A₂, ¬ ℋ.graph.Adj a b' := fun a ha b' hb' hxy ↦
    (Finset.mem_sdiff.mp (hA₂sub' hb')).2 (Finset.mem_filter.mpr ⟨hA₂sub hb', a, ha, hxy⟩)
  rw [pathGraph_adj] at huv
  fin_cases u <;> fin_cases v <;> simp at huv <;>
    [exact hn01 x hx y hy; exact fun h ↦ hn01 y hy x hx h.symm;
      exact hn12 x hx y hy; exact fun h ↦ hn12 y hy x hx h.symm]

/-- Strong extendability from one endpoint `v₀` of an induced 3-path `v₀ - v₁ - v₂` with list
sizes `(≥ a - b, a - 2b, ≥ 2b)` and `7b ≤ 2a`. -/
theorem stronglyExtendable_threePath_left_end {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {v₀ v₁ v₂ : V} (h₀₁ : v₀ ≠ v₁) (h₁₂ : v₁ ≠ v₂) (h₀₂ : v₀ ≠ v₂)
    (hadj₀₁ : G.Adj v₀ v₁) (hadj₁₂ : G.Adj v₁ v₂) (hnadj₀₂ : ¬ G.Adj v₀ v₂)
    {a b : ℕ} (hab : 7 * b ≤ 2 * a) {f : V → ℕ}
    (hf₀ : a - b ≤ f v₀) (hf₁ : f v₁ = a - 2 * b) (hf₂ : 2 * b ≤ f v₂) :
    StronglyExtendable (G.induce ({v₀, v₁, v₂} : Set V)) (Subtype.val ⁻¹' ({v₀} : Set V))
      (fun u ↦ f u.1) (fun _ ↦ b) (fun u ↦ if u.1 = v₀ then b / 2 else 0) := by
  classical
  rw [stronglyExtendable_iff]
  intro C ℋ hf
  let u₀ : ({v₀, v₁, v₂} : Set V) := ⟨v₀, by simp⟩
  let u₁ : ({v₀, v₁, v₂} : Set V) := ⟨v₁, by simp⟩
  let u₂ : ({v₀, v₁, v₂} : Set V) := ⟨v₂, by simp⟩
  have hu01 : u₀ ≠ u₁ := fun h ↦ h₀₁ (congrArg Subtype.val h)
  have hu12 : u₁ ≠ u₂ := fun h ↦ h₁₂ (congrArg Subtype.val h)
  have hu02 : u₀ ≠ u₂ := fun h ↦ h₀₂ (congrArg Subtype.val h)
  let M₀ : Finset C := (ℋ.list u₀).filter fun x ↦ ∃ y ∈ ℋ.list u₁, ℋ.graph.Adj x y
  have hM₀_le : M₀.card ≤ a - 2 * b := by
    have hcard := card_matched_to_subset_le ℋ
      (show (G.induce ({v₀, v₁, v₂} : Set V)).Adj u₁ u₀ from hadj₀₁.symm)
      (ℋ.list u₁) Finset.Subset.rfl
    rw [hf u₁] at hcard
    change _ ≤ f v₁ at hcard
    rw [hf₁] at hcard
    simpa only [M₀, SimpleGraph.adj_comm] using hcard
  have hsdiff0 : ((ℋ.list u₀) \ M₀).card = (ℋ.list u₀).card - M₀.card :=
    Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
  have hfu0 : (ℋ.list u₀).card = f v₀ := hf u₀
  obtain ⟨A₀, hA₀sub', hA₀c⟩ := Finset.exists_subset_card_eq (n := b / 2)
    (by rw [hsdiff0, hfu0]; omega : b / 2 ≤ ((ℋ.list u₀) \ M₀).card)
  have hA₀sub : A₀ ⊆ ℋ.list u₀ := hA₀sub'.trans Finset.sdiff_subset
  have hA₀_noadj : ∀ x ∈ A₀, ∀ y ∈ ℋ.list u₁, ¬ ℋ.graph.Adj x y := fun x hx y hy hxy ↦
    (Finset.mem_sdiff.mp (hA₀sub' hx)).2 (Finset.mem_filter.mpr ⟨hA₀sub hx, y, hy, hxy⟩)
  obtain ⟨S₀, hA₀S₀, hS₀sub, hS₀c⟩ :=
    finset_exists_between_red hA₀sub (by omega) (by rw [hfu0]; omega : b ≤ (ℋ.list u₀).card)
  let φ : ({v₀, v₁, v₂} : Set V) → Finset C := fun u ↦ if u = u₀ then A₀ else ∅
  let φ₀ : ({v₀, v₁, v₂} : Set V) → Finset C := fun u ↦ if u = u₀ then S₀ else ∅
  have hX : ∀ u : ({v₀, v₁, v₂} : Set V), u ∈ Subtype.val ⁻¹' ({v₀} : Set V) ↔ u = u₀ :=
    fun u ↦ by simp [Subtype.ext_iff, u₀]
  have hφ_part : IsPartialColoring ℋ (Subtype.val ⁻¹' ({v₀} : Set V))
      (fun u ↦ if u.1 = v₀ then b / 2 else 0) φ :=
    isPartialColoring_iff.mpr
      ⟨fun u ↦ by by_cases h : u = u₀ <;> simp [φ, h, hA₀sub],
        fun u hu ↦ by obtain rfl := (hX u).mp hu; simp [φ, hA₀c, u₀],
        fun u hu ↦ by have := mt (hX u).mpr hu; simp [φ, this],
        fun x y hx hy hxy ↦ by
          obtain rfl := (hX x).mp hx; obtain rfl := (hX y).mp hy
          exact absurd rfl hxy.ne⟩
  have haug₀ : IsAugmentation ℋ (Subtype.val ⁻¹' ({v₀} : Set V)) (fun _ ↦ b) φ φ₀ :=
    isAugmentation_iff.mpr ⟨isPartialColoring_iff.mpr
      ⟨fun u ↦ by by_cases h : u = u₀ <;> simp [φ₀, h, hS₀sub],
        fun u hu ↦ by obtain rfl := (hX u).mp hu; simp [φ₀, hS₀c],
        fun u hu ↦ by have := mt (hX u).mpr hu; simp [φ₀, this],
        fun x y hx hy hxy ↦ by
          obtain rfl := (hX x).mp hx; obtain rfl := (hX y).mp hy
          exact absurd rfl hxy.ne⟩,
      fun u hu ↦ by obtain rfl := (hX u).mp hu; simp [φ, φ₀, hA₀S₀]⟩
  refine ⟨φ, isStronglyExtendableColoring_iff.mpr ⟨hφ_part, ⟨φ₀, haug₀⟩, fun ψ haugψ ↦ ?_⟩⟩
  have hA₀ψ : A₀ ⊆ ψ u₀ := by simpa [φ] using haugψ.subset ((hX u₀).mpr rfl)
  let F₁ : Finset C := (ℋ.list u₁).filter fun y ↦ ∃ x ∈ ψ u₀ \ A₀, ℋ.graph.Adj x y
  have hF₁_le : F₁.card ≤ b - b / 2 := by
    have hcard := card_matched_to_subset_le ℋ
      (show (G.induce ({v₀, v₁, v₂} : Set V)).Adj u₀ u₁ from hadj₀₁) (ψ u₀ \ A₀)
      (Finset.sdiff_subset.trans (haugψ.partialColoring.subset u₀))
    rwa [Finset.card_sdiff_of_subset hA₀ψ, haugψ.partialColoring.card_eq ((hX u₀).mpr rfl),
      hA₀c] at hcard
  have h4b : 4 * b - b / 2 ≤ a := by omega
  have hsdiff1 : ((ℋ.list u₁) \ F₁).card = (ℋ.list u₁).card - F₁.card :=
    Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
  have hfu1 : (ℋ.list u₁).card = f v₁ := hf u₁
  obtain ⟨S₁, hS₁sub', hS₁c⟩ := Finset.exists_subset_card_eq (n := b)
    (by rw [hsdiff1, hfu1, hf₁]; omega : b ≤ ((ℋ.list u₁) \ F₁).card)
  have hS₁sub : S₁ ⊆ ℋ.list u₁ := hS₁sub'.trans Finset.sdiff_subset
  let F₂ : Finset C := (ℋ.list u₂).filter fun y ↦ ∃ x ∈ S₁, ℋ.graph.Adj x y
  have hF₂_le : F₂.card ≤ b := by
    simpa [F₂, hS₁c] using card_matched_to_subset_le ℋ
      (show (G.induce ({v₀, v₁, v₂} : Set V)).Adj u₁ u₂ from hadj₁₂) S₁ hS₁sub
  have hsdiff2 : ((ℋ.list u₂) \ F₂).card = (ℋ.list u₂).card - F₂.card :=
    Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
  have hfu2 : (ℋ.list u₂).card = f v₂ := hf u₂
  obtain ⟨S₂, hS₂sub', hS₂c⟩ := Finset.exists_subset_card_eq (n := b)
    (by rw [hsdiff2, hfu2]; omega : b ≤ ((ℋ.list u₂) \ F₂).card)
  have hS₂sub : S₂ ⊆ ℋ.list u₂ := hS₂sub'.trans Finset.sdiff_subset
  let χ : ({v₀, v₁, v₂} : Set V) → Finset C :=
    fun u ↦ if u = u₀ then ψ u₀ else if u = u₁ then S₁ else S₂
  have hu_cases : ∀ u : ({v₀, v₁, v₂} : Set V), u = u₀ ∨ u = u₁ ∨ u = u₂ := fun ⟨u, hu⟩ ↦ by
    rcases hu with rfl | rfl | rfl <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl);
      exact Or.inr (Or.inr rfl)]
  refine ⟨χ, DpCover.isVertexColoring_iff.mpr ⟨fun u ↦ ?_, fun u ↦ ?_,
      fun x y hxy a ha b' hb' ↦ ?_⟩, fun u hu ↦ by obtain rfl := (hX u).mp hu; simp [χ]⟩
  · rcases hu_cases u with rfl | rfl | rfl <;> simp [χ, haugψ.partialColoring.subset u₀,
      hu01.symm, hu02.symm, hu12.symm, hS₁sub, hS₂sub]
  · rcases hu_cases u with rfl | rfl | rfl <;> simp [χ,
      haugψ.partialColoring.card_eq ((hX u₀).mpr rfl), hu01.symm, hu02.symm, hu12.symm, hS₁c, hS₂c]
  · have hn01 : ∀ a ∈ ψ u₀, ∀ b' ∈ S₁, ¬ ℋ.graph.Adj a b' := fun a ha b' hb' hab' ↦ by
      by_cases haA : a ∈ A₀
      · exact hA₀_noadj a haA b' (hS₁sub hb') hab'
      · exact (Finset.mem_sdiff.mp (hS₁sub' hb')).2
          (Finset.mem_filter.mpr ⟨hS₁sub hb', a, Finset.mem_sdiff.mpr ⟨ha, haA⟩, hab'⟩)
    have hn12 : ∀ a ∈ S₁, ∀ b' ∈ S₂, ¬ ℋ.graph.Adj a b' := fun a ha b' hb' hab' ↦
      (Finset.mem_sdiff.mp (hS₂sub' hb')).2 (Finset.mem_filter.mpr ⟨hS₂sub hb', a, ha, hab'⟩)
    rcases hu_cases x with rfl | rfl | rfl <;> rcases hu_cases y with rfl | rfl | rfl <;>
      simp only [χ, ↓reduceIte, hu01.symm, hu02.symm, hu12.symm] at ha hb'
    · exact absurd rfl hxy.ne
    · exact hn01 a ha b' hb'
    · exact absurd hxy hnadj₀₂
    · exact fun h ↦ hn01 b' hb' a ha h.symm
    · exact absurd rfl hxy.ne
    · exact hn12 a ha b' hb'
    · exact absurd hxy.symm hnadj₀₂
    · exact fun h ↦ hn12 b' hb' a ha h.symm
    · exact absurd rfl hxy.ne

/-- Cutting off an alternating odd suffix `v_m, …, v_{s-1}` of length `2 * t + 1` following a
vertex `v_{m-1}` with `a - b ≤ f (m - 1)` reduces `(f, b)`-DP-colorability of `pathGraph s`
to `pathGraph m` with last vertex list size reduced to `a - 2 * b`. -/
theorem pathGraph_cut_altSuffix {s m t a b : ℕ} (hm : 1 ≤ m) (hs : m + (2 * t + 1) = s)
    (hab : 7 * b ≤ 2 * a) (f : Fin s → ℕ) (hprev : a - b ≤ f ⟨m - 1, by omega⟩)
    (hsuf : ∀ j : Fin (2 * t + 1),
      f ⟨m + j.1, by omega⟩ = if Even j.1 then a - 2 * b else a - b)
    (hpref : (pathGraph m).IsMultiDpColorable
      (fun i : Fin m ↦ if i.1 + 1 = m then a - 2 * b else f ⟨i.1, by omega⟩)
      (fun _ ↦ b)) :
    (pathGraph s).IsMultiDpColorable f (fun _ ↦ b) := by
  let v₀ : Fin s := ⟨m, by omega⟩
  let V₁ : Set (Fin s) := {i : Fin s | m ≤ i.1}
  let V₂ : Set (Fin s) := {i : Fin s | i.1 ≤ m}
  let X : Set (Fin s) := {v₀}
  have hsep := (pathGraph_cutSep_le s m (by omega)).symm
  let e₁ : pathGraph (2 * t + 1) ≃g (pathGraph s).induce V₁ :=
    { toFun := fun j ↦ ⟨⟨m + j.1, by omega⟩, by simp [V₁]⟩
      invFun := fun u ↦ ⟨u.1.1 - m, by
        have hu : m ≤ u.1.1 := u.2
        have hlt := u.1.isLt
        omega⟩
      left_inv := fun j ↦ Fin.ext (by simp)
      right_inv := fun u ↦ Subtype.ext (Fin.ext (by
        have hu : m ≤ u.1.1 := u.2
        simp only; omega))
      map_rel_iff' := fun {j k} ↦ by
        simp only [induce_adj, pathGraph_adj, Equiv.coe_fn_mk]
        omega }
  let hfun : Fin s → ℕ := fun i ↦ if i.1 = m then b / 2 else 0
  have hSE_ends : StronglyExtendable ((pathGraph s).induce V₁)
      (Subtype.val ⁻¹' ({(e₁ 0).1, (e₁ ⟨2 * t, by omega⟩).1} : Set (Fin s)))
      (fun u ↦ f u.1) (fun _ ↦ b)
      (fun u ↦ (if u.1 = (e₁ 0).1 ∨ u.1 = (e₁ ⟨2 * t, by omega⟩).1 then b / 2 else 0)) :=
    stronglyExtendable_induce_alternatingPath hab e₁
      (g := fun _ ↦ b)
      (h := fun u ↦ if u = (e₁ 0).1 ∨ u = (e₁ ⟨2 * t, by omega⟩).1 then b / 2 else 0)
      (fun j ↦ hsuf j) (fun _ ↦ rfl) (fun j ↦ by
        have h0 : (e₁ j).1 = (e₁ 0).1 ↔ j = 0 := ⟨fun h ↦ e₁.injective (Subtype.ext h),
          fun h ↦ congrArg (fun x ↦ (e₁ x).1) h⟩
        have h2 : (e₁ j).1 = (e₁ ⟨2 * t, by omega⟩).1 ↔ j = ⟨2 * t, by omega⟩ :=
          ⟨fun h ↦ e₁.injective (Subtype.ext h), fun h ↦ congrArg (fun x ↦ (e₁ x).1) h⟩
        have h2' : j = ⟨2 * t, by omega⟩ ↔ j.1 = 2 * t := Fin.ext_iff
        simp only [h0, h2, h2'])
  have hSE : StronglyExtendable ((pathGraph s).induce V₁) (Subtype.val ⁻¹' X)
      (fun u ↦ f u.1) (fun _ ↦ b) (fun u ↦ hfun u.1) := by
    have he10 : (e₁ 0).1 = v₀ := Fin.ext (by simp [e₁, v₀])
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · have he12 : (e₁ ⟨2 * 0, by omega⟩).1 = v₀ := Fin.ext (by simp [e₁, v₀])
      have hXeq : ({(e₁ 0).1, (e₁ ⟨2 * 0, by omega⟩).1} : Set (Fin s)) = X := by
        rw [he10, he12]; ext w; simp [X]
      have hEqH : (fun u : V₁ ↦
          if u.1 = (e₁ 0).1 ∨ u.1 = (e₁ ⟨2 * 0, by omega⟩).1 then b / 2 else 0) =
          (fun u : V₁ ↦ hfun u.1) := by
        funext u; rw [he10, he12]; simp [hfun, v₀, Fin.ext_iff]
      rwa [hXeq, hEqH] at hSE_ends
    · have hsub : (Subtype.val ⁻¹' X : Set V₁) ⊆
          (Subtype.val ⁻¹' ({(e₁ 0).1, (e₁ ⟨2 * t, by omega⟩).1} : Set (Fin s)) : Set V₁) := by
        intro u hu
        simp only [Set.mem_preimage, X, Set.mem_singleton_iff] at hu
        simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff, hu, he10, true_or]
      have hiso : ∀ u ∈ (Subtype.val ⁻¹' X : Set V₁),
          ∀ v ∈ (Subtype.val ⁻¹' ({(e₁ 0).1, (e₁ ⟨2 * t, by omega⟩).1} : Set (Fin s)) : Set V₁) \
            (Subtype.val ⁻¹' X : Set V₁), ¬ ((pathGraph s).induce V₁).Adj u v := by
        intro u hu v ⟨hvU, hvX⟩ hadj
        simp only [Set.mem_preimage, X, Set.mem_singleton_iff] at hu hvX
        simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff, he10] at hvU
        have hv_last : v.1 = (e₁ ⟨2 * t, by omega⟩).1 := hvU.resolve_left hvX
        rw [induce_adj, hu, hv_last, pathGraph_adj] at hadj
        have hv_val : (e₁ ⟨2 * t, by omega⟩).1.1 = m + 2 * t := rfl
        have hv₀_val : v₀.1 = m := rfl
        rw [hv_val, hv₀_val] at hadj; omega
      have hSE_sub := stronglyExtendable_subset hsub hiso hSE_ends
      exact stronglyExtendable_mono_h (h' := fun u : V₁ ↦ hfun u.1) (fun u hu ↦ by
        simp only [Set.mem_preimage, X, Set.mem_singleton_iff] at hu
        rw [hu, he10]
        simp only [true_or, ↓reduceIte, hfun, v₀]
        exact ⟨le_rfl, Nat.div_le_self b 2⟩) hSE_sub
  have hm_eq : f v₀ = a - 2 * b := by simpa [v₀] using hsuf 0
  have hG₂ : ((pathGraph s).induce V₂).IsMultiDpColorable
      (fun u ↦ cutReducedListSize (pathGraph s) X V₂ f hfun u.1)
      (fun u ↦ cutReducedTargetSize X (fun _ ↦ b) hfun u.1) := by
    let e₂ := pathGraphSubIso s (m + 1) (by omega) V₂ (fun i ↦ by
      simp only [V₂, Set.mem_ofPred_eq]; omega)
    rw [← SimpleGraph.Iso.isMultiDpColorable_iff e₂]
    dsimp only [Function.comp_def]
    have hcut_last : cutReducedListSize (pathGraph s) X V₂ f hfun v₀ = a - 2 * b - b / 2 := by
      rw [cutReducedListSize_of_mem (by simp [V₂, v₀])]
      have hfil : ((pathGraph s).neighborFinset v₀).filter (· ∈ X) = ∅ :=
        Finset.eq_empty_of_forall_notMem fun w hw ↦ by
          rcases Finset.mem_filter.mp hw with ⟨hadj, hwX⟩
          rw [Set.mem_singleton_iff] at hwX; subst hwX
          exact (pathGraph s).loopless.irrefl _ ((mem_neighborFinset _ _ _).mp hadj)
      rw [hfil]
      have hvX : v₀ ∈ X := by simp [X]
      have hfv : hfun v₀ = b / 2 := by simp [hfun, v₀]
      simp only [hvX, ↓reduceIte, Finset.sum_empty, add_zero, hfv, hm_eq]
    have htarg_last : cutReducedTargetSize X (fun _ ↦ b) hfun v₀ = b - b / 2 := by
      rw [cutReducedTargetSize_of_mem (by simp [X])]; simp [hfun, v₀]
    have hlast_le : cutReducedTargetSize X (fun _ ↦ b) hfun (e₂ ⟨m + 1 - 1, by omega⟩).1 ≤
        cutReducedListSize (pathGraph s) X V₂ f hfun (e₂ ⟨m + 1 - 1, by omega⟩).1 := by
      have heq : (e₂ ⟨m + 1 - 1, by omega⟩).1 = v₀ := Fin.ext (by simp [e₂, v₀])
      rw [heq, htarg_last, hcut_last]; omega
    have hle_left : (fun i : Fin m ↦ if i.1 + 1 = m then a - 2 * b else f ⟨i.1, by omega⟩) ≤
        (fun i : Fin m ↦
          if i.1 + 2 = m + 1 then
            cutReducedListSize (pathGraph s) X V₂ f hfun (e₂ ⟨m + 1 - 2, by omega⟩).1 -
              cutReducedTargetSize X (fun _ ↦ b) hfun (e₂ ⟨m + 1 - 1, by omega⟩).1
          else cutReducedListSize (pathGraph s) X V₂ f hfun (e₂ ⟨i.1, by omega⟩).1) :=
      fun i ↦ by
      dsimp only
      by_cases him : i.1 + 1 = m
      · have hi2 : i.1 + 2 = m + 1 := by omega
        have heq_last : (e₂ ⟨m + 1 - 1, by omega⟩).1 = v₀ := Fin.ext (by simp [e₂, v₀])
        have heq_pen : (e₂ ⟨m + 1 - 2, by omega⟩).1 = ⟨m - 1, by omega⟩ :=
          Fin.ext (by simp [e₂])
        simp only [him, hi2, ↓reduceIte, heq_last, heq_pen, htarg_last]
        rw [cutReducedListSize_of_mem (by simp [V₂])]
        have hnotX : (⟨m - 1, by omega⟩ : Fin s) ∉ X := by
          simp [X, v₀, Fin.ext_iff]; omega
        have hfil : ((pathGraph s).neighborFinset ⟨m - 1, by omega⟩).filter (· ∈ X) ⊆ {v₀} :=
          fun w hw ↦ Finset.mem_singleton.mpr (Finset.mem_filter.mp hw).2
        have hsum_le : ∑ w ∈ ((pathGraph s).neighborFinset ⟨m - 1, by omega⟩).filter (· ∈ X),
            hfun w ≤ b / 2 := (Finset.sum_le_sum_of_subset hfil).trans (by simp [hfun, v₀])
        simp only [hnotX, ↓reduceIte, zero_add]
        omega
      · have hi2 : i.1 + 2 ≠ m + 1 := by omega
        simp only [him, hi2, ↓reduceIte]
        rw [cutReducedListSize_of_mem (e₂ ⟨i.1, by omega⟩).2]
        have hnotX : (e₂ ⟨i.1, by omega⟩).1 ∉ X := by
          simp [X, e₂, v₀, Fin.ext_iff]; omega
        have hfil : ((pathGraph s).neighborFinset (e₂ ⟨i.1, by omega⟩).1).filter (· ∈ X) = ∅ :=
          Finset.eq_empty_of_forall_notMem fun w hw ↦ by
            rcases Finset.mem_filter.mp hw with ⟨hadj, hwX⟩
            rw [Set.mem_singleton_iff] at hwX; subst hwX
            rw [mem_neighborFinset, pathGraph_adj] at hadj
            have he2 : ((e₂ ⟨i.1, by omega⟩).1 : Fin s).1 = i.1 := by dsimp [e₂]
            rw [he2] at hadj
            change i.1 + 1 = m ∨ m + 1 = i.1 at hadj
            omega
        rw [hfil]
        simp only [hnotX, ↓reduceIte, Finset.sum_empty, add_zero, Nat.sub_zero]
        rfl
    have hle_right : (fun i : Fin m ↦
        cutReducedTargetSize X (fun _ ↦ b) hfun (e₂ ⟨i.1, by omega⟩).1) ≤ fun _ ↦ b :=
      fun _ ↦ cutReducedTargetSize_le _
    have hred_left : (pathGraph m).IsMultiDpColorable
        (fun i : Fin m ↦
          if i.1 + 2 = m + 1 then
            cutReducedListSize (pathGraph s) X V₂ f hfun (e₂ ⟨m + 1 - 2, by omega⟩).1 -
              cutReducedTargetSize X (fun _ ↦ b) hfun (e₂ ⟨m + 1 - 1, by omega⟩).1
          else cutReducedListSize (pathGraph s) X V₂ f hfun (e₂ ⟨i.1, by omega⟩).1)
        (fun _ ↦ b) :=
      hpref.mono_left hle_left
    have hred_m1 : (pathGraph m).IsMultiDpColorable
        (fun i : Fin m ↦
          if i.1 + 2 = m + 1 then
            cutReducedListSize (pathGraph s) X V₂ f hfun (e₂ ⟨m + 1 - 2, by omega⟩).1 -
              cutReducedTargetSize X (fun _ ↦ b) hfun (e₂ ⟨m + 1 - 1, by omega⟩).1
          else cutReducedListSize (pathGraph s) X V₂ f hfun (e₂ ⟨i.1, by omega⟩).1)
        (fun i : Fin m ↦ cutReducedTargetSize X (fun _ ↦ b) hfun (e₂ ⟨i.1, by omega⟩).1) :=
      hred_left.mono_right hle_right
    intro C₂ ℋ₂ hcov₂
    exact (isMultiDpColorable_path_reduce_last (s := m + 1) (by omega)
      (fun i : Fin (m + 1) ↦ cutReducedListSize (pathGraph s) X V₂ f hfun (e₂ i).1)
      (fun i : Fin (m + 1) ↦ cutReducedTargetSize X (fun _ ↦ b) hfun (e₂ i).1)
      hlast_le hred_m1) ℋ₂ hcov₂
  have hhg : ∀ v ∈ X, hfun v ≤ b := fun v hv ↦ by
    obtain rfl := Set.mem_singleton_iff.mp hv
    dsimp only [hfun, v₀]; simp only [↓reduceIte]; exact Nat.div_le_self b 2
  intro C ℋ hcov
  exact stronglyExtendable_cut_dpColorable hsep hhg hSE hG₂ ℋ hcov

end Papers.arxiv_2201_12028
