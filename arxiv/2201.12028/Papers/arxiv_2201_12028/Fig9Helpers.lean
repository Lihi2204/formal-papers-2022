module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan Zhou, Xuding Zhu, "Multiple
   DP-coloring of planar graphs without 3-cycles and normally adjacent 4-cycles",
   arXiv:2201.12028v1, https://arxiv.org/abs/2201.12028, DOI:
   https://doi.org/10.1007/s00373-022-02575-y. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_12028.PathsAndCycles
public import Papers.arxiv_2201_12028.StarsAndFourCycle

/-!
# Flat Induced-Subgraph Reduction Helpers and Three-Path Mid-Capacity Lemma

Reusable cover-reduction helpers operating on flat `G.induce S` vertex subsets (avoiding nested
`Subtype` encodings across reduction chains), together with the `(x, 2 * b, x)` `3`-path lemma
(`3 * b ≤ 2 * x`, `b ≤ x`) used in Figure 9 `(a)` and `(b)` of Zhou–Zhu, proved under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2201_12028.isMultiDpColorable_p3_x_2b_x`,
  `Papers.arxiv_2201_12028.isMultiDpColorable_induce_p3_x_2b_x`: `(pathGraph 3)` with
  list sizes `![x, 2 * b, x]` when `b ≤ x` and `3 * b ≤ 2 * x`.
* `Papers.arxiv_2201_12028.isMultiDpColorable_induce_of_edgeless`: coloring an independent set.
* `Papers.arxiv_2201_12028.isMultiDpColorable_induce_of_erase_safe`: flat `cons_vertex_of_safe`.
* `Papers.arxiv_2201_12028.isMultiDpColorable_induce_of_target_zero`: deleting a `0`-target
  vertex from `S`.
* `Papers.arxiv_2201_12028.isMultiDpColorable_induce_of_choose_avoid_finset`,
  `Papers.arxiv_2201_12028.isMultiDpColorable_induce_of_choose_avoid_nbr`: flat pre-coloring
  while avoiding specified neighbor lists.
* `Papers.arxiv_2201_12028.isMultiDpColorable_induce_of_color_subset`: coloring a subset
  `T ⊆ S` first and reducing `S \ T`.
* `Papers.arxiv_2201_12028.isMultiDpColorable_induce_of_cut_threePath_mid_one`: flat
  `3`-path cut reduction for `(a - 2 * b, a - b, a - 2 * b)` pendant `3`-paths.

## Source correspondence

Supports the graph reductions in `2021-10-16.tex`:
* Corollary 2.8 and Section 4 Lemma 4.8.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_12028

open SimpleGraph

/-! ### `(x, 2 * b, x)` Three-Path Lemma -/

section ThreePathBalanced

private lemma card_matched_filter_p3 {V C : Type*} {G : SimpleGraph V}
    (ℋ : DpCover G C) {u v : V} (huv : G.Adj u v)
    {A : Finset C} (hA : A ⊆ ℋ.list u) :
    (by classical exact ((ℋ.list v).filter fun y ↦ ∃ x ∈ A, ℋ.graph.Adj x y).card) ≤
      A.card := by
  classical
  refine Finset.card_le_card_of_injOn
    (fun y ↦ if hy : ∃ x ∈ A, ℋ.graph.Adj x y then hy.choose else y)
    (fun y hy ↦ by
      have hex : ∃ x ∈ A, ℋ.graph.Adj x y := (Finset.mem_filter.mp hy).2
      simpa [hex] using hex.choose_spec.1)
    (fun y₁ hy₁ y₂ hy₂ heq ↦ ?_)
  have h₁ := Finset.mem_filter.mp hy₁
  have h₂ := Finset.mem_filter.mp hy₂
  simp only [h₁.2, h₂.2, ↓reduceDIte] at heq
  exact ℋ.matching_between huv (hA h₁.2.choose_spec.1) h₁.1 h₂.1
    h₁.2.choose_spec.2 (heq ▸ h₂.2.choose_spec.2)

private lemma exists_balanced_mid_subset {C : Type*} [DecidableEq C]
    {L C₀ C₂ M₀ M₂ : Finset C} {x b : ℕ}
    (hL : L.card = 2 * b) (hbx : b ≤ x) (h32 : 3 * b ≤ 2 * x)
    (hC₀ : C₀ = L \ M₀) (hC₂ : C₂ = L \ M₂)
    (hM₀_sub : M₀ ⊆ L) (hM₂_sub : M₂ ⊆ L)
    (hM₀_le : M₀.card ≤ x) (hM₂_le : M₂.card ≤ x) :
    ∃ S₁ : Finset C, S₁ ⊆ L ∧ S₁.card = b ∧
      (S₁ ∩ M₀).card ≤ x - b ∧ (S₁ ∩ M₂).card ≤ x - b := by
  by_cases h2bx : 2 * b ≤ x
  · have hbL : b ≤ L.card := by omega
    obtain ⟨S₁, hS₁_sub, hS₁_card⟩ := Finset.exists_subset_card_eq hbL
    refine ⟨S₁, hS₁_sub, hS₁_card, ?_, ?_⟩
    · exact (Finset.card_le_card Finset.inter_subset_left).trans (by omega)
    · exact (Finset.card_le_card Finset.inter_subset_left).trans (by omega)
  · have hC₀_card : 2 * b - x ≤ C₀.card := by
      rw [hC₀, Finset.card_sdiff_of_subset hM₀_sub, hL]; omega
    have hC₂_card : 2 * b - x ≤ C₂.card := by
      rw [hC₂, Finset.card_sdiff_of_subset hM₂_sub, hL]; omega
    let d := 2 * b - x
    let I := C₀ ∩ C₂
    let D₀ := C₀ \ C₂
    let D₂ := C₂ \ C₀
    have hC₀_sub : C₀ ⊆ L := hC₀ ▸ Finset.sdiff_subset
    have hC₂_sub : C₂ ⊆ L := hC₂ ▸ Finset.sdiff_subset
    have hI_D₀ : Disjoint I D₀ := Finset.disjoint_left.mpr fun _ hx hy ↦
      (Finset.mem_sdiff.mp hy).2 (Finset.mem_inter.mp hx).2
    have hI_D₂ : Disjoint I D₂ := Finset.disjoint_left.mpr fun _ hx hy ↦
      (Finset.mem_sdiff.mp hy).2 (Finset.mem_inter.mp hx).1
    have hD₀_D₂ : Disjoint D₀ D₂ := Finset.disjoint_left.mpr fun c hc₀ hc₂ ↦
      (Finset.mem_sdiff.mp hc₀).2 (Finset.mem_sdiff.mp hc₂).1
    have hI_eq0 : I.card + D₀.card = C₀.card := by
      have hunion : I ∪ D₀ = C₀ := by ext c; simp [I, D₀]
      rw [← Finset.card_union_of_disjoint hI_D₀, hunion]
    have hI_eq2 : I.card + D₂.card = C₂.card := by
      have hunion : I ∪ D₂ = C₂ := by ext c; simp [I, D₂]; tauto
      rw [← Finset.card_union_of_disjoint hI_D₂, hunion]
    have hex_base : ∃ Sbase : Finset C, Sbase ⊆ L ∧ Sbase.card ≤ b ∧
        d ≤ (Sbase ∩ C₀).card ∧ d ≤ (Sbase ∩ C₂).card := by
      by_cases hdI : d ≤ I.card
      · obtain ⟨Sbase, hSsub, hScard⟩ := Finset.exists_subset_card_eq hdI
        refine ⟨Sbase, hSsub.trans (Finset.inter_subset_left.trans hC₀_sub), by omega, ?_, ?_⟩
        · have hsub : Sbase ⊆ Sbase ∩ C₀ := Finset.subset_inter Finset.Subset.rfl
            (hSsub.trans Finset.inter_subset_left)
          exact hScard ▸ Finset.card_le_card hsub
        · have hsub : Sbase ⊆ Sbase ∩ C₂ := Finset.subset_inter Finset.Subset.rfl
            (hSsub.trans Finset.inter_subset_right)
          exact hScard ▸ Finset.card_le_card hsub
      · have hd0 : d - I.card ≤ D₀.card := by omega
        have hd2 : d - I.card ≤ D₂.card := by omega
        obtain ⟨S₀, hS₀_sub, hS₀_card⟩ := Finset.exists_subset_card_eq hd0
        obtain ⟨S₂, hS₂_sub, hS₂_card⟩ := Finset.exists_subset_card_eq hd2
        have hIS₀ : Disjoint I S₀ := hI_D₀.mono_right hS₀_sub
        have hIS₂ : Disjoint I S₂ := hI_D₂.mono_right hS₂_sub
        have hS₀S₂ : Disjoint S₀ S₂ := hD₀_D₂.mono hS₀_sub hS₂_sub
        let Sbase := I ∪ (S₀ ∪ S₂)
        have hsubL : Sbase ⊆ L := Finset.union_subset (Finset.inter_subset_left.trans hC₀_sub)
          (Finset.union_subset (hS₀_sub.trans (Finset.sdiff_subset.trans hC₀_sub))
            (hS₂_sub.trans (Finset.sdiff_subset.trans hC₂_sub)))
        have hScard : Sbase.card = I.card + (S₀.card + S₂.card) := by
          rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hIS₀, hIS₂⟩),
            Finset.card_union_of_disjoint hS₀S₂]
        have hSle : Sbase.card ≤ b := by rw [hScard, hS₀_card, hS₂_card]; omega
        refine ⟨Sbase, hsubL, hSle, ?_, ?_⟩
        · have hsub : I ∪ S₀ ⊆ Sbase ∩ C₀ := Finset.subset_inter
            (Finset.union_subset Finset.subset_union_left
              (Finset.subset_union_left.trans Finset.subset_union_right))
            (Finset.union_subset Finset.inter_subset_left
              (hS₀_sub.trans Finset.sdiff_subset))
          calc d = I.card + S₀.card := by omega
            _ = (I ∪ S₀).card := (Finset.card_union_of_disjoint hIS₀).symm
            _ ≤ (Sbase ∩ C₀).card := Finset.card_le_card hsub
        · have hsub : I ∪ S₂ ⊆ Sbase ∩ C₂ := Finset.subset_inter
            (Finset.union_subset Finset.subset_union_left
              (Finset.subset_union_right.trans Finset.subset_union_right))
            (Finset.union_subset Finset.inter_subset_right
              (hS₂_sub.trans Finset.sdiff_subset))
          calc d = I.card + S₂.card := by omega
            _ = (I ∪ S₂).card := (Finset.card_union_of_disjoint hIS₂).symm
            _ ≤ (Sbase ∩ C₂).card := Finset.card_le_card hsub
    obtain ⟨Sbase, hSbase_sub, hSbase_le, hSC₀, hSC₂⟩ := hex_base
    have hrem : b - Sbase.card ≤ (L \ Sbase).card := by
      rw [Finset.card_sdiff_of_subset hSbase_sub, hL]; omega
    obtain ⟨Sext, hSext_sub, hSext_card⟩ := Finset.exists_subset_card_eq hrem
    have hdisj : Disjoint Sbase Sext := Finset.disjoint_left.mpr fun _ hx hy ↦
      (Finset.mem_sdiff.mp (hSext_sub hy)).2 hx
    let S₁ := Sbase ∪ Sext
    have hS₁_sub : S₁ ⊆ L := Finset.union_subset hSbase_sub (hSext_sub.trans Finset.sdiff_subset)
    have hS₁_card : S₁.card = b := by
      rw [Finset.card_union_of_disjoint hdisj, hSext_card]; omega
    have hS₁C₀ : d ≤ (S₁ ∩ C₀).card :=
      hSC₀.trans (Finset.card_le_card
        (Finset.inter_subset_inter Finset.subset_union_left Finset.Subset.rfl))
    have hS₁C₂ : d ≤ (S₁ ∩ C₂).card :=
      hSC₂.trans (Finset.card_le_card
        (Finset.inter_subset_inter Finset.subset_union_left Finset.Subset.rfl))
    have hpart0 : (S₁ ∩ C₀).card + (S₁ ∩ M₀).card = S₁.card := by
      have hdis : Disjoint (S₁ ∩ C₀) (S₁ ∩ M₀) := Finset.disjoint_left.mpr fun c hc₀ hcM ↦ by
        rw [hC₀] at hc₀
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hc₀).2).2 (Finset.mem_inter.mp hcM).2
      have hunion : (S₁ ∩ C₀) ∪ (S₁ ∩ M₀) = S₁ := by
        ext c; simp only [Finset.mem_union, Finset.mem_inter, hC₀, Finset.mem_sdiff]
        tauto
      rw [← Finset.card_union_of_disjoint hdis, hunion]
    have hpart2 : (S₁ ∩ C₂).card + (S₁ ∩ M₂).card = S₁.card := by
      have hdis : Disjoint (S₁ ∩ C₂) (S₁ ∩ M₂) := Finset.disjoint_left.mpr fun c hc₂ hcM ↦ by
        rw [hC₂] at hc₂
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hc₂).2).2 (Finset.mem_inter.mp hcM).2
      have hunion : (S₁ ∩ C₂) ∪ (S₁ ∩ M₂) = S₁ := by
        ext c; simp only [Finset.mem_union, Finset.mem_inter, hC₂, Finset.mem_sdiff]
        tauto
      rw [← Finset.card_union_of_disjoint hdis, hunion]
    refine ⟨S₁, hS₁_sub, hS₁_card, ?_, ?_⟩
    · omega
    · omega

/-- A `3`-path with list sizes `(x, 2 * b, x)` is `(f, b)`-DP-colorable whenever `b ≤ x` and
`3 * b ≤ 2 * x`. -/
theorem isMultiDpColorable_p3_x_2b_x {x b : ℕ} (hbx : b ≤ x) (h32 : 3 * b ≤ 2 * x) :
    (pathGraph 3).IsMultiDpColorable ![x, 2 * b, x] (fun _ ↦ b) := by
  classical
  intro C ℋ hcov
  let M₀ : Finset C := (ℋ.list 1).filter fun y ↦ ∃ u ∈ ℋ.list 0, ℋ.graph.Adj u y
  let M₂ : Finset C := (ℋ.list 1).filter fun y ↦ ∃ w ∈ ℋ.list 2, ℋ.graph.Adj w y
  have hM₀_le : M₀.card ≤ x := by
    simpa [M₀, hcov 0] using card_matched_filter_p3 ℋ (by decide : (pathGraph 3).Adj 0 1)
      (Finset.Subset.rfl : ℋ.list 0 ⊆ ℋ.list 0)
  have hM₂_le : M₂.card ≤ x := by
    simpa [M₂, hcov 2] using card_matched_filter_p3 ℋ (by decide : (pathGraph 3).Adj 2 1)
      (Finset.Subset.rfl : ℋ.list 2 ⊆ ℋ.list 2)
  obtain ⟨S₁, hS₁_sub, hS₁_card, hS₁M₀, hS₁M₂⟩ :=
    exists_balanced_mid_subset (hL := hcov 1) hbx h32 (C₀ := ℋ.list 1 \ M₀)
      (C₂ := ℋ.list 1 \ M₂) rfl rfl (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      hM₀_le hM₂_le
  let B₀ : Finset C := (ℋ.list 0).filter fun u ↦ ∃ y ∈ S₁, ℋ.graph.Adj u y
  let B₂ : Finset C := (ℋ.list 2).filter fun w ↦ ∃ y ∈ S₁, ℋ.graph.Adj w y
  have hB₀_sub : B₀ ⊆ ℋ.list 0 := Finset.filter_subset _ _
  have hB₂_sub : B₂ ⊆ ℋ.list 2 := Finset.filter_subset _ _
  have hB₀_le : B₀.card ≤ (S₁ ∩ M₀).card := by
    refine Finset.card_le_card_of_injOn
      (fun u ↦ if hu : ∃ y ∈ S₁, ℋ.graph.Adj u y then hu.choose else u) ?_ ?_
    · intro u hu
      obtain ⟨hu0, hex⟩ := Finset.mem_filter.mp hu
      have hyS : hex.choose ∈ S₁ := hex.choose_spec.1
      have huy : ℋ.graph.Adj u hex.choose := hex.choose_spec.2
      simp only [hex, ↓reduceDIte]
      exact Finset.mem_inter.mpr ⟨hyS, Finset.mem_filter.mpr
        ⟨hS₁_sub hyS, u, hu0, huy⟩⟩
    · intro u₁ hu₁ u₂ hu₂ heq
      have h₁ := Finset.mem_filter.mp hu₁
      have h₂ := Finset.mem_filter.mp hu₂
      simp only [h₁.2, h₂.2, ↓reduceDIte] at heq
      exact ℋ.matching_between (by decide : (pathGraph 3).Adj 1 0)
        (hS₁_sub h₁.2.choose_spec.1) h₁.1 h₂.1 h₁.2.choose_spec.2.symm
        (heq ▸ h₂.2.choose_spec.2.symm)
  have hB₂_le : B₂.card ≤ (S₁ ∩ M₂).card := by
    refine Finset.card_le_card_of_injOn
      (fun w ↦ if hw : ∃ y ∈ S₁, ℋ.graph.Adj w y then hw.choose else w) ?_ ?_
    · intro w hw
      obtain ⟨hw2, hex⟩ := Finset.mem_filter.mp hw
      have hyS : hex.choose ∈ S₁ := hex.choose_spec.1
      have hwy : ℋ.graph.Adj w hex.choose := hex.choose_spec.2
      simp only [hex, ↓reduceDIte]
      exact Finset.mem_inter.mpr ⟨hyS, Finset.mem_filter.mpr
        ⟨hS₁_sub hyS, w, hw2, hwy⟩⟩
    · intro w₁ hw₁ w₂ hw₂ heq
      have h₁ := Finset.mem_filter.mp hw₁
      have h₂ := Finset.mem_filter.mp hw₂
      simp only [h₁.2, h₂.2, ↓reduceDIte] at heq
      exact ℋ.matching_between (by decide : (pathGraph 3).Adj 1 2)
        (hS₁_sub h₁.2.choose_spec.1) h₁.1 h₂.1 h₁.2.choose_spec.2.symm
        (heq ▸ h₂.2.choose_spec.2.symm)
  have hB₀_card : B₀.card ≤ x - b := hB₀_le.trans hS₁M₀
  have hB₂_card : B₂.card ≤ x - b := hB₂_le.trans hS₁M₂
  have hrem0 : b ≤ (ℋ.list 0 \ B₀).card := by
    rw [Finset.card_sdiff_of_subset hB₀_sub, hcov 0]; dsimp; omega
  have hrem2 : b ≤ (ℋ.list 2 \ B₂).card := by
    rw [Finset.card_sdiff_of_subset hB₂_sub, hcov 2]; dsimp; omega
  obtain ⟨S₀, hS₀_sub, hS₀_card⟩ := Finset.exists_subset_card_eq hrem0
  obtain ⟨S₂, hS₂_sub, hS₂_card⟩ := Finset.exists_subset_card_eq hrem2
  let φ : Fin 3 → Finset C := ![S₀, S₁, S₂]
  refine DpCover.IsVertexColoring.toIsColorable (φ := φ)
    ⟨fun v ↦ ?_, fun v ↦ ?_, fun u v huv x hx y hy hxy ↦ ?_⟩
  · fin_cases v
    exacts [hS₀_sub.trans Finset.sdiff_subset, hS₁_sub, hS₂_sub.trans Finset.sdiff_subset]
  · fin_cases v
    exacts [hS₀_card, hS₁_card, hS₂_card]
  · fin_cases u <;> fin_cases v <;> simp [pathGraph_adj] at huv
    · exact (Finset.mem_sdiff.mp (hS₀_sub hx)).2 (Finset.mem_filter.mpr
        ⟨(hS₀_sub.trans Finset.sdiff_subset) hx, y, hy, hxy⟩)
    · exact (Finset.mem_sdiff.mp (hS₀_sub hy)).2 (Finset.mem_filter.mpr
        ⟨(hS₀_sub.trans Finset.sdiff_subset) hy, x, hx, hxy.symm⟩)
    · exact (Finset.mem_sdiff.mp (hS₂_sub hy)).2 (Finset.mem_filter.mpr
        ⟨(hS₂_sub.trans Finset.sdiff_subset) hy, x, hx, hxy.symm⟩)
    · exact (Finset.mem_sdiff.mp (hS₂_sub hx)).2 (Finset.mem_filter.mpr
        ⟨(hS₂_sub.trans Finset.sdiff_subset) hx, y, hy, hxy⟩)

/-- Induced `3`-path transfer of `isMultiDpColorable_p3_x_2b_x`. -/
theorem isMultiDpColorable_induce_p3_x_2b_x {V : Type*} {G : SimpleGraph V} {S : Set V}
    {x b : ℕ} (hbx : b ≤ x) (h32 : 3 * b ≤ 2 * x) (e : pathGraph 3 ≃g G.induce S)
    {f g : V → ℕ} (hf0 : x ≤ f (e 0).1) (hf1 : 2 * b ≤ f (e 1).1) (hf2 : x ≤ f (e 2).1)
    (hg : ∀ i : Fin 3, g (e i).1 = b) :
    (G.induce S).IsMultiDpColorable (fun u ↦ f u.1) (fun u ↦ g u.1) := by
  have hbase : (pathGraph 3).IsMultiDpColorable (fun i ↦ f (e i).1) (fun i ↦ g (e i).1) := by
    have h1 : (pathGraph 3).IsMultiDpColorable (fun i ↦ f (e i).1) (fun _ ↦ b) :=
      fun {C} ℋ hcov ↦ IsMultiDpColorable.mono_left (G := pathGraph 3)
        (f₁ := ![x, 2 * b, x]) (f₂ := fun i ↦ f (e i).1) (g := fun _ ↦ b)
        (fun i ↦ by fin_cases i <;> [exact hf0; exact hf1; exact hf2])
        (isMultiDpColorable_p3_x_2b_x hbx h32) ℋ hcov
    have h2 : (fun _ : Fin 3 ↦ b) = (fun i ↦ g (e i).1) := funext fun i ↦ (hg i).symm
    intro C ℋ hcov
    rw [← h2]
    exact h1 ℋ hcov
  have heqf : (fun i ↦ f (e i).1) = (fun u ↦ f u.1) ∘ e := rfl
  have heqg : (fun i ↦ g (e i).1) = (fun u ↦ g u.1) ∘ e := rfl
  rw [heqf, heqg] at hbase
  intro C ℋ hcov
  exact (SimpleGraph.Iso.isMultiDpColorable_iff e
    (f := fun u ↦ f u.1) (g := fun u ↦ g u.1)).mp hbase ℋ hcov

end ThreePathBalanced

/-! ### Flat `G.induce S` Reduction Helpers -/

section FlatInduceHelpers

private def induceComplEquiv {V : Type*} {G : SimpleGraph V} (S : Set V) (v₀ : V)
    (hv₀ : v₀ ∈ S) :
    ((G.induce S).induce ({⟨v₀, hv₀⟩}ᶜ : Set S)) ≃g G.induce (S \ {v₀}) where
  toFun u := ⟨u.1.1, u.1.2, fun h ↦ u.2 (Subtype.ext h)⟩
  invFun u := ⟨⟨u.1, u.2.1⟩, fun h ↦ u.2.2 (congrArg Subtype.val h)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private def induceSubsetEquiv {V : Type*} {G : SimpleGraph V} {T S : Set V} (hTS : T ⊆ S) :
    ((G.induce S).induce (Subtype.val ⁻¹' T)) ≃g G.induce T where
  toFun u := ⟨u.1.1, u.2⟩
  invFun u := ⟨⟨u.1, hTS u.2⟩, u.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private def induceSdiffEquiv {V : Type*} {G : SimpleGraph V} (T S : Set V) :
    ((G.induce S).induce ((Subtype.val ⁻¹' T)ᶜ)) ≃g G.induce (S \ T) where
  toFun u := ⟨u.1.1, u.1.2, u.2⟩
  invFun u := ⟨⟨u.1, u.2.1⟩, u.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- An edgeless induced subgraph is `(f, g)`-DP-colorable whenever `g u ≤ f u` on `S`. -/
theorem isMultiDpColorable_induce_of_edgeless {V : Type*} [Finite V] {G : SimpleGraph V}
    {S : Set V} {f g : V → ℕ} (hedg : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v)
    (hle : ∀ u ∈ S, g u ≤ f u) :
    (G.induce S).IsMultiDpColorable (fun u ↦ f u.1) (fun u ↦ g u.1) := by
  classical
  intro C ℋ hcov
  have hex : ∀ u : S, ∃ A : Finset C, A ⊆ ℋ.list u ∧ A.card = g u.1 := fun u ↦
    Finset.exists_subset_card_eq ((hle u.1 u.2).trans_eq (hcov u).symm)
  let φ : S → Finset C := fun u ↦ (hex u).choose
  refine DpCover.IsVertexColoring.toIsColorable (φ := φ)
    ⟨fun u ↦ (hex u).choose_spec.1, fun u ↦ (hex u).choose_spec.2,
      fun u v huv ↦ False.elim (hedg u.1 u.2 v.1 v.2 huv)⟩

/-- Flat `cons_vertex_of_safe`: safely peels `v₀ ∈ S` to reduce `G.induce S` to
`G.induce (S \ {v₀})`. -/
theorem isMultiDpColorable_induce_of_erase_safe {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Set V} [DecidablePred (· ∈ S)]
    {v₀ : V} (hv₀ : v₀ ∈ S) {f g : V → ℕ}
    (hsafe : ∑ u ∈ (G.neighborFinset v₀).filter (· ∈ S \ {v₀}), g u + g v₀ ≤ f v₀)
    (hInd : (G.induce (S \ {v₀})).IsMultiDpColorable (fun u ↦ f u.1) (fun u ↦ g u.1)) :
    (G.induce S).IsMultiDpColorable (fun u ↦ f u.1) (fun u ↦ g u.1) := by
  classical
  let e := induceComplEquiv S v₀ hv₀ (G := G)
  have hsub : ((G.induce S).induce ({⟨v₀, hv₀⟩}ᶜ : Set S)).IsMultiDpColorable
      (fun u ↦ f u.1.1) (fun u ↦ g u.1.1) := fun {C} ℋ hcov ↦
    (SimpleGraph.Iso.isMultiDpColorable_iff e
      (f := fun u ↦ f u.1) (g := fun u ↦ g u.1)).mpr hInd ℋ hcov
  have hsafe' : ∑ u ∈ (G.induce S).neighborFinset ⟨v₀, hv₀⟩, g u.1 + g v₀ ≤ f v₀ := by
    have hsum_eq : ∑ u ∈ (G.induce S).neighborFinset ⟨v₀, hv₀⟩, g u.1 =
        ∑ u ∈ (G.neighborFinset v₀).filter (· ∈ S \ {v₀}), g u := by
      refine Finset.sum_bij (fun u _ ↦ u.1) (fun u hu ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun w hw ↦ ?_) (fun _ _ ↦ rfl)
      · have hadj : G.Adj v₀ u.1 := (mem_neighborFinset (G.induce S) ⟨v₀, hv₀⟩ u).mp hu
        exact Finset.mem_filter.mpr
          ⟨(G.mem_neighborFinset v₀ u.1).mpr hadj, u.2, hadj.ne.symm⟩
      · obtain ⟨hwN, hwS, hne⟩ := Finset.mem_filter.mp hw
        exact ⟨⟨w, hwS⟩, (mem_neighborFinset (G.induce S) ⟨v₀, hv₀⟩ ⟨w, hwS⟩).mpr
          ((G.mem_neighborFinset v₀ w).mp hwN), rfl⟩
    rw [hsum_eq]; exact hsafe
  intro C ℋ hcov
  exact IsMultiDpColorable.cons_vertex_of_safe (G := G.induce S) (v₀ := ⟨v₀, hv₀⟩)
    (f := fun u ↦ f u.1) (g := fun u ↦ g u.1) hsub hsafe' ℋ hcov

/-- Flat `isMultiDpColorable_of_target_zero`: deletes `u ∈ S` with `g u = 0` from `S`. -/
theorem isMultiDpColorable_induce_of_target_zero {V : Type*} [Finite V]
    {G : SimpleGraph V} {S : Set V} {u : V} (hu : u ∈ S)
    {f g : V → ℕ} (hgu : g u = 0)
    (hInd : (G.induce (S \ {u})).IsMultiDpColorable (fun v ↦ f v.1) (fun v ↦ g v.1)) :
    (G.induce S).IsMultiDpColorable (fun v ↦ f v.1) (fun v ↦ g v.1) := by
  let e := induceComplEquiv S u hu (G := G)
  have hsub : ((G.induce S).induce ({⟨u, hu⟩}ᶜ : Set S)).IsMultiDpColorable
      (fun v ↦ f v.1.1) (fun v ↦ g v.1.1) := fun {C} ℋ hcov ↦
    (SimpleGraph.Iso.isMultiDpColorable_iff e
      (f := fun v ↦ f v.1) (g := fun v ↦ g v.1)).mpr hInd ℋ hcov
  intro C ℋ hcov
  exact isMultiDpColorable_of_target_zero (G := G.induce S) (u := ⟨u, hu⟩)
    (f := fun v ↦ f v.1) (g := fun v ↦ g v.1) hgu hsub ℋ hcov

/-- Flat `isMultiDpColorable_of_choose_avoid_finset` on `G.induce S`. -/
theorem isMultiDpColorable_induce_of_choose_avoid_finset {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Set V} {u : V} (hu : u ∈ S)
    {W : Finset V} (hWS : ∀ w ∈ W, w ∈ S) (huW : u ∉ W) {s : ℕ} {f g f' g' : V → ℕ}
    (hs_g : s ≤ g u) (hs_f : s ≤ f u - ∑ w ∈ W, f w)
    (hf' : ∀ v ∈ S, f' v ≤
      if v = u then f u - s else if v ∉ W ∧ G.Adj u v then f v - s else f v)
    (hg' : ∀ v ∈ S, (if v = u then g u - s else g v) ≤ g' v)
    (hred : (G.induce S).IsMultiDpColorable (fun v ↦ f' v.1) (fun v ↦ g' v.1)) :
    (G.induce S).IsMultiDpColorable (fun v ↦ f v.1) (fun v ↦ g v.1) := by
  classical
  let emb : {w : V // w ∈ W} ↪ S :=
    ⟨fun w ↦ ⟨w.1, hWS w.1 w.2⟩, fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : S → V) h)⟩
  let WS : Finset S := W.attach.map emb
  have huWS : (⟨u, hu⟩ : S) ∉ WS := by
    intro hmem
    obtain ⟨w, _, hw⟩ := Finset.mem_map.mp hmem
    have heq : w.1 = u := congrArg Subtype.val hw
    exact huW (heq ▸ w.2)
  have hsumW : ∑ w ∈ WS, f w.1 = ∑ w ∈ W, f w := by
    rw [Finset.sum_map]
    exact Finset.sum_attach W f
  intro C ℋ hcov
  refine isMultiDpColorable_of_choose_avoid_finset (G := G.induce S) (u := ⟨u, hu⟩)
    (W := WS) huWS (s := s) (f := fun v ↦ f v.1) (g := fun v ↦ g v.1)
    (f' := fun v ↦ f' v.1) (g' := fun v ↦ g' v.1) hs_g (by rwa [hsumW]) ?_ ?_ hred ℋ hcov
  · intro ⟨v, hv⟩
    have hv' := hf' v hv
    have hmem : (⟨v, hv⟩ : S) ∈ WS ↔ v ∈ W := by
      simp only [WS, emb, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
      exact ⟨fun ⟨w, hw, h⟩ ↦ have heq : w = v := congrArg Subtype.val h; heq ▸ hw,
        fun hw ↦ ⟨v, hw, rfl⟩⟩
    by_cases hvu : v = u
    · subst hvu; simpa using hv'
    · have hvu' : (⟨v, hv⟩ : S) ≠ ⟨u, hu⟩ := fun h ↦ hvu (congrArg Subtype.val h)
      simpa [hvu, hvu', hmem] using hv'
  · intro ⟨v, hv⟩
    have hv' := hg' v hv
    by_cases hvu : v = u
    · subst hvu; simpa using hv'
    · have hvu' : (⟨v, hv⟩ : S) ≠ ⟨u, hu⟩ := fun h ↦ hvu (congrArg Subtype.val h)
      simpa [hvu, hvu'] using hv'

/-- Flat `isMultiDpColorable_of_choose_avoid_nbr` on `G.induce S`. -/
theorem isMultiDpColorable_induce_of_choose_avoid_nbr {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Set V} {u w : V} (hu : u ∈ S) (hw : w ∈ S)
    (huw : u ≠ w) {s : ℕ} {f g f' g' : V → ℕ}
    (hs_g : s ≤ g u) (hs_f : s ≤ f u - f w)
    (hf' : ∀ v ∈ S, f' v ≤
      if v = u then f u - s else if v ≠ w ∧ G.Adj u v then f v - s else f v)
    (hg' : ∀ v ∈ S, (if v = u then g u - s else g v) ≤ g' v)
    (hred : (G.induce S).IsMultiDpColorable (fun v ↦ f' v.1) (fun v ↦ g' v.1)) :
    (G.induce S).IsMultiDpColorable (fun v ↦ f v.1) (fun v ↦ g v.1) :=
  isMultiDpColorable_induce_of_choose_avoid_finset hu
    (W := {w}) (fun x hx ↦ by rw [Finset.mem_singleton.mp hx]; exact hw)
    (Finset.notMem_singleton.mpr huw) hs_g (by simpa using hs_f)
    (fun v hv ↦ by simpa using hf' v hv) hg' hred

/-- Flat `isMultiDpColorable_of_color_subset` on `G.induce S`: colors `T ⊆ S` first and
reduces neighbor lists on `S \ T`. -/
theorem isMultiDpColorable_induce_of_color_subset {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (T S : Set V) (hTS : T ⊆ S)
    [DecidablePred (· ∈ T)] {f g f' : V → ℕ}
    (hf' : ∀ v ∈ S \ T, f' v ≤ f v - ∑ u ∈ (G.neighborFinset v).filter (· ∈ T), g u)
    (hT : (G.induce T).IsMultiDpColorable (fun u ↦ f u.1) (fun u ↦ g u.1))
    (hST : (G.induce (S \ T)).IsMultiDpColorable (fun u ↦ f' u.1) (fun u ↦ g u.1)) :
    (G.induce S).IsMultiDpColorable (fun u ↦ f u.1) (fun u ↦ g u.1) := by
  classical
  let eT := induceSubsetEquiv (G := G) hTS
  let eST := induceSdiffEquiv (G := G) T S
  have hT' : ((G.induce S).induce (Subtype.val ⁻¹' T)).IsMultiDpColorable
      (fun u ↦ f u.1.1) (fun u ↦ g u.1.1) := fun {C} ℋ hcov ↦
    (SimpleGraph.Iso.isMultiDpColorable_iff eT
      (f := fun u ↦ f u.1) (g := fun u ↦ g u.1)).mpr hT ℋ hcov
  have hST' : ((G.induce S).induce ((Subtype.val ⁻¹' T)ᶜ)).IsMultiDpColorable
      (fun u ↦ f' u.1.1) (fun u ↦ g u.1.1) := fun {C} ℋ hcov ↦
    (SimpleGraph.Iso.isMultiDpColorable_iff eST
      (f := fun u ↦ f' u.1) (g := fun u ↦ g u.1)).mpr hST ℋ hcov
  intro C ℋ hcov
  refine isMultiDpColorable_of_color_subset (G := G.induce S) (Subtype.val ⁻¹' T)
    (f := fun u ↦ f u.1) (g := fun u ↦ g u.1) (f' := fun u ↦ f' u.1.1)
    (fun ⟨⟨v, hvS⟩, hvT⟩ ↦ ?_) hT' hST' ℋ hcov
  have hsum_eq : ∑ u ∈ ((G.induce S).neighborFinset ⟨v, hvS⟩).filter (· ∈ Subtype.val ⁻¹' T),
      g u.1 = ∑ u ∈ (G.neighborFinset v).filter (· ∈ T), g u := by
    refine Finset.sum_bij (fun u _ ↦ u.1) (fun u hu ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun w hw ↦ ?_) (fun _ _ ↦ rfl)
    · obtain ⟨hadj, huT⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr
        ⟨(G.mem_neighborFinset v u.1).mpr ((mem_neighborFinset (G.induce S) _ _).mp hadj), huT⟩
    · obtain ⟨hadj, hwT⟩ := Finset.mem_filter.mp hw
      exact ⟨⟨w, hTS hwT⟩, Finset.mem_filter.mpr
        ⟨(mem_neighborFinset (G.induce S) _ _).mpr ((G.mem_neighborFinset v w).mp hadj), hwT⟩, rfl⟩
  rw [hsum_eq]; exact hf' v ⟨hvS, hvT⟩

/-- Flat cut reduction along a pendant `(a - 2 * b, a - b, a - 2 * b)` `3`-path `v₁–v₂–v₃`
whose first two vertices have no edges to `S \ {v₁, v₂, v₃}`. -/
theorem isMultiDpColorable_induce_of_cut_threePath_mid_one {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Set V} {v₁ v₂ v₃ : V}
    (hv₁ : v₁ ∈ S) (hv₂ : v₂ ∈ S) (hv₃ : v₃ ∈ S)
    (h12 : v₁ ≠ v₂) (h23 : v₂ ≠ v₃) (h13 : v₁ ≠ v₃)
    (hadj12 : G.Adj v₁ v₂) (hadj23 : G.Adj v₂ v₃) (hn13 : ¬ G.Adj v₁ v₃)
    (hiso1 : ∀ w ∈ S, G.Adj v₁ w → w = v₂)
    (hiso2 : ∀ w ∈ S, G.Adj v₂ w → w = v₁ ∨ w = v₃)
    {a b : ℕ} (hab : 7 * b ≤ 2 * a) {f g : V → ℕ}
    (hf1 : a - 2 * b ≤ f v₁) (hf2 : a - b ≤ f v₂) (hf3 : a - 2 * b ≤ f v₃)
    (hg1 : g v₁ = b) (hg2 : g v₂ = b) (hg3 : g v₃ = b)
    (hred : (G.induce (S \ {v₁, v₂})).IsMultiDpColorable
      (fun u ↦ if u.1 = v₃ then a - 2 * b - b / 2 else
        if G.Adj u.1 v₃ then f u.1 - b / 2 else f u.1)
      (fun u ↦ if u.1 = v₃ then b - b / 2 else g u.1)) :
    (G.induce S).IsMultiDpColorable (fun u ↦ f u.1) (fun u ↦ g u.1) := by
  classical
  have : Fintype S := Fintype.ofFinite S
  let f₀ : V → ℕ := fun v ↦
    if v = v₁ then a - 2 * b else if v = v₂ then a - b else if v = v₃ then a - 2 * b else f v
  have hf₀_le : ∀ u : S, f₀ u.1 ≤ f u.1 := fun ⟨u, _⟩ ↦ by
    dsimp [f₀]
    split_ifs with h1 h2 h3
    · exact h1 ▸ hf1
    · exact h2 ▸ hf2
    · exact h3 ▸ hf3
    · exact le_rfl
  intro C ℋ hcov
  refine IsMultiDpColorable.mono_left (G := G.induce S)
    (f₁ := fun u ↦ f₀ u.1) (f₂ := fun u ↦ f u.1) (g := fun u ↦ g u.1) hf₀_le ?_ ℋ hcov
  let X : Set S := {⟨v₃, hv₃⟩}
  let V₁ : Set S := {⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩, ⟨v₃, hv₃⟩}
  let V₂ : Set S := Subtype.val ⁻¹' (S \ {v₁, v₂})
  let hfn : S → ℕ := fun u ↦ if u.1 = v₁ ∨ u.1 = v₃ then b / 2 else 0
  have hsep : IsCutSeparation (G.induce S) X V₁ V₂ := by
    refine IsCutSeparation.of_not_adj_sdiff ?_ ?_ fun u v hu hv hadj ↦ ?_
    · ext ⟨x, hx⟩
      by_cases h1 : x = v₁ <;> by_cases h2 : x = v₂ <;> by_cases h3 : x = v₃ <;>
        simp [V₁, V₂, Subtype.ext_iff, h1, h2, h3]
    · ext ⟨x, hx⟩
      by_cases h1 : x = v₁ <;> by_cases h2 : x = v₂ <;> by_cases h3 : x = v₃ <;>
        simp [X, V₁, V₂, Subtype.ext_iff, h1, h2, h3, h12, h13, h23,
          h12.symm, h13.symm, h23.symm]
    · rcases hu with ⟨hu1, huX⟩; rcases hv with ⟨hv2, hvX⟩
      have hu12 : u.1 = v₁ ∨ u.1 = v₂ := by
        rcases hu1 with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd rfl huX
      have hv_not : v.1 ≠ v₁ ∧ v.1 ≠ v₂ ∧ v.1 ≠ v₃ :=
        ⟨fun h ↦ hv2.2 (Or.inl h), fun h ↦ hv2.2 (Or.inr h), fun h ↦ hvX (Subtype.ext h)⟩
      rcases hu12 with h | h
      · have := hiso1 v.1 v.2 (by change G.Adj u.1 v.1 at hadj; rw [h] at hadj; exact hadj)
        exact hv_not.2.1 this
      · rcases hiso2 v.1 v.2 (by change G.Adj u.1 v.1 at hadj; rw [h] at hadj; exact hadj) with
          h1 | h3
        · exact hv_not.1 h1
        · exact hv_not.2.2 h3
  have hSE_path : StronglyExtendable ((G.induce S).induce V₁)
      (Subtype.val ⁻¹' ({⟨v₁, hv₁⟩, ⟨v₃, hv₃⟩} : Set S))
      (fun u ↦ f₀ u.1.1) (fun u ↦ g u.1.1) (fun u ↦ hfn u.1) := by
    refine stronglyExtendable_induce_threePath_mid_one (G := G.induce S)
      (v₁ := ⟨v₁, hv₁⟩) (v₂ := ⟨v₂, hv₂⟩) (v₃ := ⟨v₃, hv₃⟩)
      (fun h ↦ h12 (congrArg Subtype.val h))
      (fun h ↦ h23 (congrArg Subtype.val h))
      (fun h ↦ h13 (congrArg Subtype.val h))
      hadj12 hadj23 hn13 hab
      (f := fun u : S ↦ f₀ u.1) (g := fun u : S ↦ g u.1) (h := hfn)
      (by simp [f₀]) (by simp [f₀, h12.symm]) (by simp [f₀, h13.symm, h23.symm])
      hg1 hg2 hg3
      (by simp [hfn]) (by simp [hfn, h12.symm, h23]) (by simp [hfn])
  have hSE : StronglyExtendable ((G.induce S).induce V₁) (Subtype.val ⁻¹' X)
      (fun u ↦ f₀ u.1.1) (fun u ↦ g u.1.1) (fun u ↦ hfn u.1) := by
    refine stronglyExtendable_subset (X := Subtype.val ⁻¹' ({⟨v₁, hv₁⟩, ⟨v₃, hv₃⟩} : Set S))
      (X' := Subtype.val ⁻¹' X) (fun _ hx ↦ Or.inr hx) (fun u hu v hv hadj ↦ ?_) hSE_path
    have hu3 : u.1 = ⟨v₃, hv₃⟩ := hu
    rcases hv with ⟨hv13, hv3⟩
    rcases hv13 with hv1 | hv3'
    · have : G.Adj v₃ v₁ := by
        change G.Adj u.1.1 v.1.1 at hadj
        rw [hu3, hv1] at hadj; exact hadj
      exact hn13 this.symm
    · exact absurd hv3' hv3
  refine fun {C₀} ℋ₀ hcov₀ ↦ (stronglyExtendable_cut_dpColorable hsep
    (f := fun u : S ↦ f₀ u.1) (g := fun u : S ↦ g u.1) (h := hfn)
    (fun v hv ↦ ?_) hSE ?_) ℋ₀ hcov₀
  · rcases hv with rfl; simp [hfn, hg3]; omega
  · let e : ((G.induce S).induce V₂) ≃g G.induce (S \ {v₁, v₂}) :=
      { toEquiv :=
          { toFun := fun u ↦ ⟨u.1.1, u.2⟩
            invFun := fun u ↦ ⟨⟨u.1, u.2.1⟩, u.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        map_rel_iff' := Iff.rfl }
    have hiso : ((G.induce S).induce V₂).IsMultiDpColorable
        (fun u ↦ if u.1.1 = v₃ then a - 2 * b - b / 2 else
          if G.Adj u.1.1 v₃ then f u.1.1 - b / 2 else f u.1.1)
        (fun u ↦ if u.1.1 = v₃ then b - b / 2 else g u.1.1) := by
      have heqf : (fun u : V₂ ↦
          if u.1.1 = v₃ then a - 2 * b - b / 2 else
            if G.Adj u.1.1 v₃ then f u.1.1 - b / 2 else f u.1.1) =
          (fun u : (S \ {v₁, v₂} : Set V) ↦
            if u.1 = v₃ then a - 2 * b - b / 2 else
              if G.Adj u.1 v₃ then f u.1 - b / 2 else f u.1) ∘ e := rfl
      have heqg : (fun u : V₂ ↦
          if u.1.1 = v₃ then b - b / 2 else g u.1.1) =
          (fun u : (S \ {v₁, v₂} : Set V) ↦
            if u.1 = v₃ then b - b / 2 else g u.1) ∘ e := rfl
      rw [heqf, heqg]
      exact fun {C'} ℋ' hcov' ↦ (SimpleGraph.Iso.isMultiDpColorable_iff e).mpr hred ℋ' hcov'
    have hf_le : ∀ u : V₂,
        (if u.1.1 = v₃ then a - 2 * b - b / 2 else
            if G.Adj u.1.1 v₃ then f u.1.1 - b / 2 else f u.1.1) ≤
          cutReducedListSize (G.induce S) X V₂ (fun w ↦ f₀ w.1) hfn u.1 := by
      rintro ⟨u, huV₂⟩
      rw [cutReducedListSize_of_mem huV₂]
      have hu_ne1 : u.1 ≠ v₁ := fun h ↦ huV₂.2 (Or.inl h)
      have hu_ne2 : u.1 ≠ v₂ := fun h ↦ huV₂.2 (Or.inr h)
      have hsub : ((G.induce S).neighborFinset u).filter (· ∈ X) ⊆
          if u.1 = v₃ then ∅ else if G.Adj u.1 v₃ then {⟨v₃, hv₃⟩} else ∅ := by
        intro w hw
        obtain ⟨hadj, hwX⟩ := Finset.mem_filter.mp hw
        have hw3 : w = ⟨v₃, hv₃⟩ := hwX
        subst hw3
        have hadj' : G.Adj u.1 v₃ := (mem_neighborFinset (G.induce S) u ⟨v₃, hv₃⟩).mp hadj
        by_cases hu3 : u.1 = v₃
        · exact absurd (by rw [hu3] at hadj'; exact hadj') (G.loopless.irrefl v₃)
        · simp [hu3, hadj']
      have hsum_le : ∑ w ∈ ((G.induce S).neighborFinset u).filter (· ∈ X), hfn w ≤
          if u.1 = v₃ then 0 else if G.Adj u.1 v₃ then b / 2 else 0 := by
        refine (Finset.sum_le_sum_of_subset hsub).trans ?_
        split_ifs <;> simp [hfn]
      by_cases hu3 : u.1 = v₃
      · have hself : u ∈ X := Subtype.ext hu3
        simp only [hu3, ↓reduceIte, hself, f₀, h13.symm, h23.symm, hfn, or_true] at hsum_le ⊢
        omega
      · have hself : u ∉ X := fun h ↦ hu3 (congrArg Subtype.val h)
        by_cases hadj : G.Adj u.1 v₃
        · simp only [hu3, hadj, ↓reduceIte, f₀, hu_ne1, hu_ne2, hself, zero_add] at hsum_le ⊢
          exact Nat.sub_le_sub_left hsum_le (f u.1)
        · simp only [hu3, hadj, ↓reduceIte, f₀, hu_ne1, hu_ne2, hself, zero_add] at hsum_le ⊢
          omega
    have hg_le : ∀ u : V₂,
        cutReducedTargetSize X (fun w ↦ g w.1) hfn u.1 ≤
          (if u.1.1 = v₃ then b - b / 2 else g u.1.1) := by
      rintro ⟨u, huV₂⟩
      by_cases hu3 : u.1 = v₃
      · have hself : u ∈ X := Subtype.ext hu3
        simp [hu3, hself, hfn, hg3]
      · have hself : u ∉ X := fun h ↦ hu3 (congrArg Subtype.val h)
        simp [hu3, hself]
    exact fun {C'} ℋ' hcov' ↦
      (IsMultiDpColorable.mono_right hg_le (IsMultiDpColorable.mono_left hf_le hiso)) ℋ' hcov'

end FlatInduceHelpers

end Papers.arxiv_2201_12028
