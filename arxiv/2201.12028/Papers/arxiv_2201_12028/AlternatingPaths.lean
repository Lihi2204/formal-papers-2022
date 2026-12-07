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

public import Papers.arxiv_2201_12028.StronglyExtendable
public import Mathlib.Data.Fin.VecNotation

/-!
# Alternating Paths and Counterexamples to Lemma 3.1

Counterexamples to the unguarded strong extendability claim in Lemma 3.1
of Zhou–Zhu on `P₄`, together with path graph helpers and sharp strong extendability for
alternating `(a - 2b, a - b)`-paths of odd length.

## Main declarations

* `Papers.arxiv_2201_12028.not_lem31_pathGraph_four`,
  `Papers.arxiv_2201_12028.not_lem31_pathGraph_four_hzero`: counterexamples on `P₄`.
* `Papers.arxiv_2201_12028.pathGraphSubIso`, `Papers.arxiv_2201_12028.pathGraphRevIso`,
  `Papers.arxiv_2201_12028.pathGraph_cutSep_le`,
  `Papers.arxiv_2201_12028.pathGraph_cutSep_double`: path isomorphism and cut helpers.
* `Papers.arxiv_2201_12028.stronglyExtendable_alternatingPath`,
  `Papers.arxiv_2201_12028.stronglyExtendable_alternatingPath_3m`,
  `Papers.arxiv_2201_12028.stronglyExtendable_induce_alternatingPath`: sharp strong
  extendability repair for Lemma 3.1 on alternating odd paths.

## Source correspondence

Corresponds to `2021-10-16.tex`:
* Lemma 3.1: lines 447–488.

## Formalization Notes

Lemma 3.1's strong extendability claim `(f, m)_{{v₁, v_k}} ⪯ (f, 2m)_G` and its proof step at
`k ≥ 4` (claiming `(f, (m, 0))_{{v₁, v_k}} ⪯ (f, 2m)_G`) fail on `P₄` (`f = (3, 5, 5, 3)` at
`m = 1`). Both `not_lem31_pathGraph_four` and `not_lem31_pathGraph_four_hzero` witness this, while
`stronglyExtendable_alternatingPath` provides the sharp repair on alternating odd paths.
-/

public section

namespace Papers.arxiv_2201_12028

open SimpleGraph

/-! ### `P₄` Counterexamples to Unqualified Strong Extendability in Lemma 3.1 -/

section Counterexamples

private lemma not_stronglyExtendable_pathGraph_four_of_le (h : Fin 4 → ℕ)
    (hh0 : h 0 ≤ 1) (hh3 : h 3 ≤ 1) :
    ¬ StronglyExtendable (pathGraph 4) ({0, 3} : Set (Fin 4))
      ![3, 5, 5, 3] ![2, 2, 2, 2] h := by
  classical
  intro hSE
  let f : Fin 4 → ℕ := ![3, 5, 5, 3]
  let C := {x : Fin 4 × Fin 5 // x.2.1 < f x.1}
  let Gc : SimpleGraph C :=
    { Adj x y := x ≠ y ∧ (x.1.1 = y.1.1 ∨ ((pathGraph 4).Adj x.1.1 y.1.1 ∧ x.1.2 = y.1.2))
      symm := ⟨fun _ _ ⟨hne, hor⟩ ↦ ⟨hne.symm, hor.elim (fun h1 ↦ Or.inl h1.symm)
        (fun ⟨hadj, h2⟩ ↦ Or.inr ⟨hadj.symm, h2.symm⟩)⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  let L : Fin 4 → Finset C := fun u ↦ Finset.univ.filter fun x ↦ x.1.1 = u
  have hmem : ∀ x u, x ∈ L u ↔ x.1.1 = u := fun x u ↦ by simp [L]
  let ℋ : DpCover (pathGraph 4) C :=
    { graph := Gc
      list := L
      existsUnique_mem := fun x ↦ ⟨x.1.1, (hmem x _).mpr rfl, fun v hv ↦ ((hmem x v).mp hv).symm⟩
      adj_imp := fun x y u v hxy hxu hyv ↦ by
        rw [hmem] at hxu hyv
        rcases hxy.2 with h1 | ⟨hadj, _⟩
        · exact Or.inl (hxu.symm.trans (h1.trans hyv))
        · exact Or.inr (hxu ▸ hyv ▸ hadj)
      complete_part := fun u x y hxu hyu hne ↦ by
        rw [hmem] at hxu hyu; exact ⟨hne, Or.inl (hxu.trans hyu.symm)⟩
      matching_between := fun u v huv x y₁ y₂ hx hy₁ hy₂ hx₁ hx₂ ↦ by
        rw [hmem] at hx hy₁ hy₂
        rcases hx₁.2 with h1 | ⟨_, hc1⟩
        · exact absurd (hx.symm.trans (h1.trans hy₁)) huv.ne
        · rcases hx₂.2 with h2 | ⟨_, hc2⟩
          · exact absurd (hx.symm.trans (h2.trans hy₂)) huv.ne
          · apply Subtype.ext; apply Prod.ext (hy₁.trans hy₂.symm); exact hc1.symm.trans hc2 }
  have hf_cov : ℋ.IsCoverSize f := fun u ↦ by
    fin_cases u <;> (dsimp only [ℋ, L, f]; decide)
  rw [stronglyExtendable_iff] at hSE
  obtain ⟨φ, hφ⟩ := hSE ℋ hf_cov
  let S₀ : Finset (Fin 5) := (φ 0).image fun x ↦ x.1.2
  let S₃ : Finset (Fin 5) := (φ 3).image fun x ↦ x.1.2
  let B : Finset (Fin 5) := {0, 1, 2}
  have hS₀_sub : S₀ ⊆ B := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
    have hxL : x ∈ L 0 := hφ.partialColoring.subset 0 hx
    have hx0 : x.1.1 = 0 := (hmem x 0).mp hxL
    have hxlt : x.1.2.1 < 3 := by simpa [f, hx0] using x.2
    have h_eq : x.1.2.1 = 0 ∨ x.1.2.1 = 1 ∨ x.1.2.1 = 2 := by omega
    rcases h_eq with h_v | h_v | h_v <;> simp [B, Fin.ext_iff, h_v]
  have hS₃_sub : S₃ ⊆ B := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
    have hxL : x ∈ L 3 := hφ.partialColoring.subset 3 hx
    have hx3 : x.1.1 = 3 := (hmem x 3).mp hxL
    have hxlt : x.1.2.1 < 3 := by simpa [f, hx3] using x.2
    have h_eq : x.1.2.1 = 0 ∨ x.1.2.1 = 1 ∨ x.1.2.1 = 2 := by omega
    rcases h_eq with h_v | h_v | h_v <;> simp [B, Fin.ext_iff, h_v]
  have hU_card : (S₀ ∪ S₃).card ≤ 2 := by
    have h0c : S₀.card ≤ 1 := Finset.card_image_le.trans
      ((hφ.partialColoring.card_eq (by simp)).le.trans hh0)
    have h3c : S₃.card ≤ 1 := Finset.card_image_le.trans
      ((hφ.partialColoring.card_eq (by simp)).le.trans hh3)
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add h0c h3c)
  have hdiff : 2 - (S₀ ∪ S₃).card ≤ (B \ (S₀ ∪ S₃)).card := by
    rw [Finset.card_sdiff_of_subset (Finset.union_subset hS₀_sub hS₃_sub)]
    have hB : B.card = 3 := by decide
    omega
  obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hdiff
  let T : Finset (Fin 5) := (S₀ ∪ S₃) ∪ U
  have hTB : T ⊆ B := Finset.union_subset (Finset.union_subset hS₀_sub hS₃_sub)
    (hUsub.trans Finset.sdiff_subset)
  have hTcard : T.card = 2 := by
    have hdisj : Disjoint (S₀ ∪ S₃) U := Finset.disjoint_left.mpr fun c hc hcU ↦
      (Finset.mem_sdiff.mp (hUsub hcU)).2 hc
    rw [Finset.card_union_of_disjoint hdisj, hUcard]; omega
  let lift : Fin 4 → Finset C := fun u ↦ Finset.univ.filter fun x ↦ x.1.1 = u ∧ x.1.2 ∈ T
  let φ' : Fin 4 → Finset C := fun u ↦ if u = 0 ∨ u = 3 then lift u else ∅
  have hcard_lift : ∀ u : Fin 4, (u = 0 ∨ u = 3) → (lift u).card = 2 := by
    intro u hu
    rw [← hTcard]
    refine Finset.card_bij (fun x _ ↦ x.1.2) (fun x hx ↦ (Finset.mem_filter.mp hx).2.2)
      (fun x hx y hy heq ↦ by
        apply Subtype.ext; apply Prod.ext _ heq
        exact (Finset.mem_filter.mp hx).2.1.trans (Finset.mem_filter.mp hy).2.1.symm)
      (fun c hc ↦ ?_)
    have hlt : c.1 < f u := by
      have hcB : c ∈ B := hTB hc
      have hc3 : c.1 < 3 := by
        revert hcB; simp only [B, Finset.mem_insert, Finset.mem_singleton]
        rintro (rfl | rfl | rfl) <;> decide
      rcases hu with rfl | rfl <;> simpa [f] using hc3
    exact ⟨⟨(u, c), hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hc⟩, rfl⟩
  have hnadj03 : ¬ (pathGraph 4).Adj 0 3 := by rw [pathGraph_adj]; decide
  have haug : IsAugmentation ℋ {0, 3} ![2, 2, 2, 2] φ φ' := by
    refine isAugmentation_iff.mpr ⟨isPartialColoring_iff.mpr
      ⟨fun u x hx ↦ ?_, fun u hu ↦ ?_, fun u hu ↦ ?_, fun u v hu hv huv _ _ _ _ ↦ ?_⟩,
      fun u hu ↦ ?_⟩
    · by_cases hu : u = 0 ∨ u = 3
      · simp only [φ', hu, ↓reduceIte] at hx
        exact (hmem x u).mpr (Finset.mem_filter.mp hx).2.1
      · simp only [φ', hu, ↓reduceIte] at hx
        exact (Finset.notMem_empty _ hx).elim
    · rcases hu with rfl | rfl
      · simpa [φ'] using hcard_lift 0 (Or.inl rfl)
      · simpa [φ'] using hcard_lift 3 (Or.inr rfl)
    · have hu' : ¬ (u = 0 ∨ u = 3) := fun h03 ↦ hu (by simpa using h03)
      simp [φ', hu']
    · rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
        first | exact absurd huv (by exact hnadj03) | exact absurd huv.symm (by exact hnadj03) |
          exact absurd rfl huv.ne
    · intro x hx
      have hxL : x ∈ L u := hφ.partialColoring.subset u hx
      have hxu : x.1.1 = u := (hmem x u).mp hxL
      rcases hu with rfl | rfl
      · simp only [φ', true_or, ↓reduceIte, lift, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hxu, Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨x, hx, rfl⟩))⟩
      · simp only [φ', or_true, ↓reduceIte, lift, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hxu, Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨x, hx, rfl⟩))⟩
  obtain ⟨ψ, hψ, hagree⟩ := hφ.extend haug
  have hψ0 : ψ 0 = lift 0 := by simpa [φ'] using hagree 0 (by simp)
  have hψ3 : ψ 3 = lift 3 := by simpa [φ'] using hagree 3 (by simp)
  let C₁ := (ψ 1).image fun x ↦ x.1.2
  let C₂ := (ψ 2).image fun x ↦ x.1.2
  have hC₁_sub : C₁ ⊆ Finset.univ \ T := by
    intro c hc
    obtain ⟨x, hxψ, rfl⟩ := Finset.mem_image.mp hc
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hcT ↦ ?_⟩
    have hxL : x ∈ L 1 := hψ.1 1 hxψ
    have hx1 : x.1.1 = 1 := (hmem x 1).mp hxL
    have hy_lt : x.1.2.1 < f 0 := by
      have hcB : x.1.2 ∈ B := hTB hcT
      revert hcB; simp only [B, Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h | h) <;> rw [h] <;> decide
    let y : C := ⟨(0, x.1.2), hy_lt⟩
    have hyψ : y ∈ ψ 0 := by rw [hψ0]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hcT⟩
    have hadj01 : (pathGraph 4).Adj 0 1 := by rw [pathGraph_adj]; decide
    have hne : y ≠ x := fun h ↦ by
      have := congrArg (fun z : C ↦ z.1.1) h
      simp [y, hx1] at this
    exact hψ.2.2 hadj01 y hyψ x hxψ ⟨hne, Or.inr ⟨by simpa [y, hx1] using hadj01, rfl⟩⟩
  have hC₂_sub : C₂ ⊆ Finset.univ \ T := by
    intro c hc
    obtain ⟨x, hxψ, rfl⟩ := Finset.mem_image.mp hc
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hcT ↦ ?_⟩
    have hxL : x ∈ L 2 := hψ.1 2 hxψ
    have hx2 : x.1.1 = 2 := (hmem x 2).mp hxL
    have hy_lt : x.1.2.1 < f 3 := by
      have hcB : x.1.2 ∈ B := hTB hcT
      revert hcB; simp only [B, Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h | h) <;> rw [h] <;> decide
    let y : C := ⟨(3, x.1.2), hy_lt⟩
    have hyψ : y ∈ ψ 3 := by rw [hψ3]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hcT⟩
    have hadj32 : (pathGraph 4).Adj 3 2 := by rw [pathGraph_adj]; decide
    have hne : y ≠ x := fun h ↦ by
      have := congrArg (fun z : C ↦ z.1.1) h
      simp [y, hx2] at this
    exact hψ.2.2 hadj32 y hyψ x hxψ ⟨hne, Or.inr ⟨by simpa [y, hx2] using hadj32, rfl⟩⟩
  have hC₁_card : C₁.card = 2 := by
    have hinj : Set.InjOn (fun x : C ↦ x.1.2) (ψ 1) := fun x hx y hy heq ↦ by
      apply Subtype.ext; apply Prod.ext _ heq
      exact ((hmem x 1).mp (hψ.1 1 hx)).trans ((hmem y 1).mp (hψ.1 1 hy)).symm
    rw [Finset.card_image_of_injOn hinj, hψ.2.1 1]; rfl
  have hC₂_card : C₂.card = 2 := by
    have hinj : Set.InjOn (fun x : C ↦ x.1.2) (ψ 2) := fun x hx y hy heq ↦ by
      apply Subtype.ext; apply Prod.ext _ heq
      exact ((hmem x 2).mp (hψ.1 2 hx)).trans ((hmem y 2).mp (hψ.1 2 hy)).symm
    rw [Finset.card_image_of_injOn hinj, hψ.2.1 2]; rfl
  have hdiff_card : (Finset.univ \ T).card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hTcard]
  have hinter : (C₁ ∩ C₂).Nonempty := by
    rw [← Finset.card_pos]
    have hle : (C₁ ∪ C₂).card ≤ 3 :=
      hdiff_card ▸ Finset.card_le_card (Finset.union_subset hC₁_sub hC₂_sub)
    have h := Finset.card_union_add_card_inter C₁ C₂
    omega
  obtain ⟨c, hc⟩ := hinter
  obtain ⟨x₁, hx₁, hx₁c⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hc).1
  obtain ⟨x₂, hx₂, hx₂c⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hc).2
  have h1 : x₁.1.1 = 1 := (hmem x₁ 1).mp (hψ.1 1 hx₁)
  have h2 : x₂.1.1 = 2 := (hmem x₂ 2).mp (hψ.1 2 hx₂)
  have hne : x₁ ≠ x₂ := fun h ↦ by
    have := congrArg (fun z : C ↦ z.1.1) h
    simp [h1, h2] at this
  have hadj12 : (pathGraph 4).Adj 1 2 := by rw [pathGraph_adj]; decide
  exact hψ.2.2 hadj12 x₁ hx₁ x₂ hx₂
    ⟨hne, Or.inr ⟨by simpa [h1, h2] using hadj12, hx₁c.trans hx₂c.symm⟩⟩

/-- Lemma 3.1 counterexample, part 1: the strong extendability statement of Lemma 3.1
fails on `P₄ = pathGraph 4` with `f = ![3, 5, 5, 3]` and `m = 1`. -/
theorem not_lem31_pathGraph_four :
    ¬ StronglyExtendable (pathGraph 4) ({0, 3} : Set (Fin 4))
      ![3, 5, 5, 3] ![2, 2, 2, 2] ![1, 0, 0, 1] :=
  not_stronglyExtendable_pathGraph_four_of_le ![1, 0, 0, 1] (by decide) (by decide)

/-- Lemma 3.1 counterexample, part 2: the proof step on `P₄` (`h = ![1, 0, 0, 0]`) in Lemma 3.1
also fails. -/
theorem not_lem31_pathGraph_four_hzero :
    ¬ StronglyExtendable (pathGraph 4) ({0, 3} : Set (Fin 4))
      ![3, 5, 5, 3] ![2, 2, 2, 2] ![1, 0, 0, 0] :=
  not_stronglyExtendable_pathGraph_four_of_le ![1, 0, 0, 0] (by decide) (by decide)

end Counterexamples

/-! ### Path Isomorphisms, Cut Separations, and Alternating Odd-Path Strong Extendability -/

section PathHelpers

private lemma finset_exists_between {α : Type*} {A B : Finset α}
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

/-- Graph isomorphism between `pathGraph m` and an initial prefix `S = {i | i.1 < m}` of
`pathGraph n` (`m ≤ n`). -/
@[expose]
noncomputable def pathGraphSubIso (n m : ℕ) (hmn : m ≤ n) (S : Set (Fin n))
    (hS : ∀ i : Fin n, i ∈ S ↔ i.1 < m) : pathGraph m ≃g (pathGraph n).induce S where
  toFun i := ⟨⟨i.1, lt_of_lt_of_le i.2 hmn⟩, (hS _).mpr i.2⟩
  invFun u := ⟨u.1.1, (hS u.1).mp u.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by intro a b; simp [pathGraph_adj]

@[simp]
theorem pathGraphSubIso_apply_val {n m : ℕ} (hmn : m ≤ n) (S : Set (Fin n))
    (hS : ∀ i : Fin n, i ∈ S ↔ i.1 < m) (i : Fin m) :
    ((pathGraphSubIso n m hmn S hS i).1 : Fin n) = ⟨i.1, lt_of_lt_of_le i.2 hmn⟩ := rfl

/-- Reversal automorphism of `pathGraph n`. -/
@[expose]
noncomputable def pathGraphRevIso (n : ℕ) : pathGraph n ≃g pathGraph n where
  toFun i := ⟨n - 1 - i.1, by omega⟩
  invFun i := ⟨n - 1 - i.1, by omega⟩
  left_inv i := Fin.ext (by have := i.isLt; simp; omega)
  right_inv i := Fin.ext (by have := i.isLt; simp; omega)
  map_rel_iff' {a b} := by
    rw [pathGraph_adj, pathGraph_adj]
    have ha := a.isLt; have hb := b.isLt
    change ((n - 1 - a.1 : ℕ) + 1 = n - 1 - b.1 ∨ (n - 1 - b.1 : ℕ) + 1 = n - 1 - a.1) ↔
      (a.1 + 1 = b.1 ∨ b.1 + 1 = a.1)
    omega

@[simp]
theorem pathGraphRevIso_apply (n : ℕ) (i : Fin n) :
    pathGraphRevIso n i = ⟨n - 1 - i.1, by omega⟩ := rfl

/-- Splitting `pathGraph s` at vertex `m < s` gives a cut separation `{i | i ≤ m}` and
`{i | m ≤ i}`. -/
theorem pathGraph_cutSep_le (s m : ℕ) (hm : m < s) :
    IsCutSeparation (pathGraph s) {⟨m, hm⟩}
      {i : Fin s | i.1 ≤ m} {i : Fin s | m ≤ i.1} := by
  refine isCutSeparation_iff.mpr ⟨?_, ?_, fun u v huv ↦ ?_⟩
  · ext i; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]; omega
  · ext i; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Fin.ext_iff]
    omega
  · rw [pathGraph_adj] at huv; simp only [Set.mem_ofPred_eq]; omega

/-- Splitting `pathGraph s` at `{m, m + 2}` isolates the 3-path `{m, m + 1, m + 2}`. -/
theorem pathGraph_cutSep_double (s m : ℕ) (hm : m + 2 < s) :
    IsCutSeparation (pathGraph s) {⟨m, by omega⟩, ⟨m + 2, hm⟩}
      {⟨m, by omega⟩, ⟨m + 1, by omega⟩, ⟨m + 2, hm⟩}
      {i : Fin s | i.1 ≤ m ∨ m + 2 ≤ i.1} := by
  refine isCutSeparation_iff.mpr ⟨?_, ?_, fun u v huv ↦ ?_⟩
  · ext i
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      Set.mem_univ, iff_true, Fin.ext_iff]
    omega
  · ext i
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      Fin.ext_iff]
    omega
  · rw [pathGraph_adj] at huv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq, Fin.ext_iff]
    omega

/-- Bound on the number of colors in `ℋ.list v` matched to `A ⊆ ℋ.list u` across an edge
`u ~ v`. -/
theorem card_matched_to_subset_le {V C : Type*} {G : SimpleGraph V}
    (ℋ : DpCover G C) {u v : V} (huv : G.Adj u v) (A : Finset C) (hA : A ⊆ ℋ.list u) :
    (by classical exact ((ℋ.list v).filter fun y ↦ ∃ x ∈ A, ℋ.graph.Adj x y).card) ≤
      A.card := by
  classical
  refine Finset.card_le_card_of_injOn
    (fun y ↦ if hy : ∃ x ∈ A, ℋ.graph.Adj x y then hy.choose else y) ?_ ?_
  · intro y hy; have hex : ∃ x ∈ A, ℋ.graph.Adj x y := (Finset.mem_filter.mp hy).2
    simpa [hex] using hex.choose_spec.1
  · intro y₁ hy₁ y₂ hy₂ heq
    have h₁ := Finset.mem_filter.mp hy₁; have h₂ := Finset.mem_filter.mp hy₂
    simp only [h₁.2, h₂.2, ↓reduceDIte] at heq
    exact ℋ.matching_between huv (hA h₁.2.choose_spec.1) h₁.1 h₂.1
      h₁.2.choose_spec.2 (heq ▸ h₂.2.choose_spec.2)

/-- Every graph is `(f, 0)`-DP-colorable. -/
theorem isMultiDpColorable_zero_right {V : Type*} (G : SimpleGraph V)
    (f : V → ℕ) : G.IsMultiDpColorable f (fun _ ↦ 0) := by
  classical
  intro C ℋ _; exact ⟨∅, DpCover.isColoring_iff.mpr ⟨by simp, fun v ↦ by simp⟩⟩

end PathHelpers

section AlternatingPaths

/-- Sharp repair 1 of Lemma 3.1: every alternating `(a - 2b, a - b)`-path of odd length
`2 * s + 1` (`7 * b ≤ 2 * a`) is strongly `(f, b)`-extendable with `h = b / 2` on the two
endpoints `{0, 2 * s}`. -/
theorem stronglyExtendable_alternatingPath (s a b : ℕ) (hab : 7 * b ≤ 2 * a) :
    StronglyExtendable (pathGraph (2 * s + 1)) ({0, ⟨2 * s, by omega⟩} : Set (Fin (2 * s + 1)))
      (fun i ↦ if Even i.1 then a - 2 * b else a - b) (fun _ ↦ b)
      (fun i ↦ if i = 0 ∨ i.1 = 2 * s then b / 2 else 0) := by
  classical
  induction s with
  | zero =>
    rw [stronglyExtendable_iff]
    intro C ℋ hf
    have hcard0 : (ℋ.list 0).card = a - 2 * b := by simpa using hf 0
    have h0 : b / 2 ≤ (ℋ.list 0).card := by omega
    have h1 : b ≤ (ℋ.list 0).card := by omega
    obtain ⟨A₀, hA₀sub, hA₀c⟩ := Finset.exists_subset_card_eq h0
    obtain ⟨S₀, hA₀S₀, hS₀sub, hS₀c⟩ := finset_exists_between hA₀sub (by omega) h1
    let φ : Fin 1 → Finset C := fun _ ↦ A₀
    let φ₀ : Fin 1 → Finset C := fun _ ↦ S₀
    have hnadj : ∀ u v : Fin 1, ¬ (pathGraph 1).Adj u v := fun u v huv ↦ by
      rw [pathGraph_adj] at huv; omega
    have hX : ∀ i : Fin 1, i ∈ ({0, ⟨2 * 0, by omega⟩} : Set (Fin 1)) := fun i ↦ by
      fin_cases i; simp
    have h0i : ∀ i : Fin 1, i = 0 := fun i ↦ by fin_cases i; rfl
    refine ⟨φ, isStronglyExtendableColoring_iff.mpr ⟨isPartialColoring_iff.mpr
      ⟨fun i ↦ (h0i i).symm ▸ hA₀sub, fun i _ ↦ by fin_cases i; simpa [φ] using hA₀c,
        fun i hi ↦ absurd (hX i) hi, fun u v _ _ huv ↦ False.elim (hnadj u v huv)⟩,
      ⟨φ₀, isAugmentation_iff.mpr ⟨isPartialColoring_iff.mpr
        ⟨fun i ↦ (h0i i).symm ▸ hS₀sub, fun i _ ↦ by fin_cases i; simpa [φ₀] using hS₀c,
          fun i hi ↦ absurd (hX i) hi, fun u v _ _ huv ↦ False.elim (hnadj u v huv)⟩,
        fun i _ ↦ by fin_cases i; exact hA₀S₀⟩⟩, fun ψ haugψ ↦ ?_⟩⟩
    exact ⟨ψ, isPartialColoring_univ_iff.mp (by
      have hU : ({0, ⟨2 * 0, by omega⟩} : Set (Fin 1)) = Set.univ := by ext i; simpa using hX i
      exact hU ▸ haugψ.partialColoring), fun _ _ ↦ rfl⟩
  | succ s ih =>
    rcases s with _ | k
    · have h3 := stronglyExtendable_threePath_mid_one hab
      have hX : ({0, ⟨2 * 1, by omega⟩} : Set (Fin 3)) = ({0, 2} : Set (Fin 3)) := by
        ext i; fin_cases i <;> simp
      have hfEq : (fun i : Fin 3 ↦ if Even i.1 then a - 2 * b else a - b) =
          ![a - 2 * b, a - b, a - 2 * b] := by funext i; fin_cases i <;> simp
      have hgEq : (fun _ : Fin 3 ↦ b) = ![b, b, b] := by funext i; fin_cases i <;> rfl
      have hhEq : (fun i : Fin 3 ↦ if i = 0 ∨ i.1 = 2 * 1 then b / 2 else 0) =
          ![b / 2, 0, b / 2] := by funext i; fin_cases i <;> simp
      rwa [hX, hfEq, hgEq, hhEq]
    · let N := 2 * (k + 2) + 1
      let m : Fin N := ⟨2 * (k + 1), by omega⟩
      let mid : Fin N := ⟨2 * (k + 1) + 1, by omega⟩
      let last : Fin N := ⟨2 * (k + 1) + 2, by omega⟩
      let V₁ : Set (Fin N) := {i : Fin N | i.1 ≤ 2 * (k + 1)}
      let V₂ : Set (Fin N) := {i : Fin N | 2 * (k + 1) ≤ i.1}
      let Xcut : Set (Fin N) := {m}
      let X₁ : Set (Fin N) := {0, m}
      let X₂ : Set (Fin N) := {m, last}
      have hsep := pathGraph_cutSep_le N (2 * (k + 1)) (by omega)
      have hV₂_eq : V₂ = ({m, mid, last} : Set (Fin N)) := by
        ext i; simp only [V₂, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
          Fin.ext_iff, m, mid, last]; omega
      let f : Fin N → ℕ := fun i ↦ if Even i.1 then a - 2 * b else a - b
      let g : Fin N → ℕ := fun _ ↦ b
      let h₁ : Fin N → ℕ := fun i ↦ if i = 0 ∨ i.1 = 2 * (k + 1) then b / 2 else 0
      let h₂ : Fin N → ℕ := fun i ↦ if i = m ∨ i = last then b / 2 else 0
      let e₁ := pathGraphSubIso N (2 * (k + 1) + 1) (by omega) V₁ (fun i ↦ by
        simp only [V₁, Set.mem_ofPred_eq]; omega)
      have hSE₁ : StronglyExtendable ((pathGraph N).induce V₁) (Subtype.val ⁻¹' X₁)
          (fun u ↦ f u.1) (fun u ↦ g u.1) (fun u ↦ h₁ u.1) := by
        have hpre : e₁ ⁻¹' (Subtype.val ⁻¹' X₁) =
            ({0, ⟨2 * (k + 1), by omega⟩} : Set (Fin (2 * (k + 1) + 1))) := by
          ext i; simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff, X₁, e₁,
            pathGraphSubIso, RelIso.coe_fn_mk, Fin.ext_iff, m]; rfl
        have hh₁' : (fun u : V₁ ↦ h₁ u.1) ∘ e₁ =
            fun i : Fin (2 * (k + 1) + 1) ↦ if i = 0 ∨ i.1 = 2 * (k + 1) then b / 2 else 0 := by
          funext i
          simp only [Function.comp_apply, h₁, e₁, pathGraphSubIso, RelIso.coe_fn_mk,
            Fin.ext_iff, Fin.val_zero]
          rfl
        rw [← (Iso.stronglyExtendable_iff e₁), hpre, hh₁']; exact ih
      have hm_mid : m ≠ mid := by simp [Fin.ext_iff, m, mid]
      have hmid_last : mid ≠ last := by simp [Fin.ext_iff, mid, last]
      have hm_last : m ≠ last := by simp [Fin.ext_iff, m, last]
      have hadj1 : (pathGraph N).Adj m mid := by rw [pathGraph_adj]; left; rfl
      have hadj2 : (pathGraph N).Adj mid last := by rw [pathGraph_adj]; left; rfl
      have hnadj : ¬ (pathGraph N).Adj m last := by rw [pathGraph_adj]; simp [m, last]; omega
      have hEvenM : Even m.1 := ⟨k + 1, by dsimp [m]; omega⟩
      have hOddMid : ¬ Even mid.1 := by dsimp [mid]; exact fun ⟨r, hr⟩ ↦ by omega
      have hEvenLast : Even last.1 := ⟨k + 2, by dsimp [last]; omega⟩
      have hSE₂ : StronglyExtendable ((pathGraph N).induce V₂) (Subtype.val ⁻¹' X₂)
          (fun u ↦ f u.1) (fun u ↦ g u.1) (fun u ↦ h₂ u.1) := by
        have hSE' := stronglyExtendable_induce_threePath_mid_one hm_mid hmid_last hm_last
          hadj1 hadj2 hnadj hab (f := f) (g := g) (h := h₂)
          (by simp only [f, hEvenM, ↓reduceIte])
          (by simp only [f, hOddMid, ↓reduceIte])
          (by simp only [f, hEvenLast, ↓reduceIte])
          rfl rfl rfl
          (by simp only [h₂, true_or, ↓reduceIte])
          (by simp only [h₂, hm_mid.symm, hmid_last, or_self, ↓reduceIte])
          (by simp only [h₂, or_true, ↓reduceIte])
        exact hV₂_eq ▸ hSE'
      have hno : ∀ u ∈ Xcut, ∀ v ∈ X₁ ∪ X₂, ¬ (pathGraph N).Adj u v := by
        rintro u rfl v hv hadj
        rw [pathGraph_adj] at hadj
        rcases hv with (rfl | rfl) | (rfl | rfl) <;> simp [m, last] at hadj <;> omega
      have hSE_union := stronglyExtendable_cut_union hsep
        (by rintro u (rfl | rfl) <;> dsimp [V₁, m] <;> omega)
        (by rintro u (rfl | rfl) <;> dsimp [V₂, m, last] <;> omega)
        (by rintro u hu; rw [Set.mem_singleton_iff.mp hu]; exact Or.inr (Fin.ext rfl))
        (by rintro u hu; rw [Set.mem_singleton_iff.mp hu]; exact Or.inl (Fin.ext rfl))
        (fun v hv ↦ by
          have hv0 : v ≠ 0 := fun h ↦ hv (h ▸ Set.mem_insert _ _)
          have hvm : v.1 ≠ 2 * (k + 1) := fun h ↦
            hv (Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr (Fin.ext h)))
          simp [h₁, hv0, hvm])
        (fun v hv ↦ by
          have hvm : v ≠ m := fun h ↦ hv (h ▸ Set.mem_insert _ _)
          have hvl : v ≠ last := fun h ↦ hv (Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr h))
          simp [h₂, hvm, hvl])
        (fun v _ ↦ by dsimp only [h₁, h₂, g]; split_ifs <;> omega)
        hno hSE₁ hSE₂
      let X : Set (Fin N) := {0, last}
      have hiso : ∀ u ∈ X, ∀ v ∈ (X₁ ∪ X₂) \ X, ¬ (pathGraph N).Adj u v := by
        rintro u (rfl | rfl) v ⟨hvU, hvX⟩ hadj <;>
          (have hvm : v = m := by
            rcases hvU with (rfl | rfl) | (rfl | rfl) <;>
              first | exact absurd (Set.mem_insert _ _) hvX | rfl |
                exact absurd (Set.mem_insert_of_mem _ (Set.mem_singleton _)) hvX
           subst hvm; rw [pathGraph_adj] at hadj; simp [m, last] at hadj; omega)
      have hSE_sub := stronglyExtendable_subset
        (by rintro u (rfl | rfl) <;> simp [X₁, X₂]) hiso hSE_union
      exact stronglyExtendable_mono_h (h' := fun i : Fin N ↦
        if i = 0 ∨ i.1 = 2 * (k + 2) then b / 2 else 0) (fun v hv ↦ by
        rcases hv with rfl | rfl
        · have h0m : (0 : Fin N) ≠ m := by simp [Fin.ext_iff, m]
          have h0l : (0 : Fin N) ≠ last := by simp [Fin.ext_iff, last]
          have h0_eq : (h₁ + h₂) (0 : Fin N) = b / 2 := by simp [h₁, h₂, h0m, h0l]
          rw [h0_eq]; simp only [true_or, ↓reduceIte]; exact ⟨le_rfl, Nat.div_le_self b 2⟩
        · have hv_last : (⟨2 * (k + 1 + 1), by omega⟩ : Fin N) = last :=
            Fin.ext (by dsimp [last]; omega)
          have hlm : last ≠ m := hm_last.symm
          have hl0 : last ≠ 0 := by simp [Fin.ext_iff, last]
          have hlm' : last.1 ≠ 2 * (k + 1) := by simp [last]
          have hl2 : last.1 = 2 * (k + 2) := by simp [last]; omega
          have hl_eq : (h₁ + h₂) last = b / 2 := by simp [h₁, h₂, hl0, hlm', hlm]
          rw [hv_last, hl_eq]; simp only [hl2, or_true, ↓reduceIte]
          exact ⟨le_rfl, Nat.div_le_self b 2⟩) hSE_sub

/-- Exact `(3m, 5m)` alternating odd-path strong extendability (Lemma 3.1 sharp repair). -/
theorem stronglyExtendable_alternatingPath_3m (s m : ℕ) :
    StronglyExtendable (pathGraph (2 * s + 1)) ({0, ⟨2 * s, by omega⟩} : Set (Fin (2 * s + 1)))
      (fun i ↦ if Even i.1 then 3 * m else 5 * m) (fun _ ↦ 2 * m)
      (fun i ↦ if i = 0 ∨ i.1 = 2 * s then m else 0) := by
  have h := stronglyExtendable_alternatingPath s (7 * m) (2 * m) (by omega)
  have hf : (fun i : Fin (2 * s + 1) ↦ if Even i.1 then 7 * m - 2 * (2 * m) else 7 * m - 2 * m) =
      fun i ↦ if Even i.1 then 3 * m else 5 * m := by funext i; split_ifs <;> omega
  have hh : (fun i : Fin (2 * s + 1) ↦ if i = 0 ∨ i.1 = 2 * s then 2 * m / 2 else 0) =
      fun i ↦ if i = 0 ∨ i.1 = 2 * s then m else 0 := by funext i; split_ifs <;> simp
  rwa [hf, hh] at h

/-- Lift of `stronglyExtendable_alternatingPath` along a path isomorphism `e : pathGraph
(2 * s + 1) ≃g G.induce S`. -/
theorem stronglyExtendable_induce_alternatingPath {V : Type*} {G : SimpleGraph V} {S : Set V}
    {s a b : ℕ} (hab : 7 * b ≤ 2 * a) (e : pathGraph (2 * s + 1) ≃g G.induce S)
    {f g h : V → ℕ}
    (hf : ∀ i : Fin (2 * s + 1), f (e i).1 = if Even i.1 then a - 2 * b else a - b)
    (hg : ∀ i : Fin (2 * s + 1), g (e i).1 = b)
    (hh : ∀ i : Fin (2 * s + 1), h (e i).1 = if i = 0 ∨ i.1 = 2 * s then b / 2 else 0) :
    StronglyExtendable (G.induce S)
      (Subtype.val ⁻¹' ({(e 0).1, (e ⟨2 * s, by omega⟩).1} : Set V))
      (fun u ↦ f u.1) (fun u ↦ g u.1) (fun u ↦ h u.1) := by
  have hpre : e ⁻¹' (Subtype.val ⁻¹' ({(e 0).1, (e ⟨2 * s, by omega⟩).1} : Set V)) =
      ({0, ⟨2 * s, by omega⟩} : Set (Fin (2 * s + 1))) := by
    ext i; simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (h0 | h2) <;> [exact Or.inl (e.injective (Subtype.ext h0));
        exact Or.inr (e.injective (Subtype.ext h2))]
    · rintro (rfl | rfl) <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hf' : (fun u : S ↦ f u.1) ∘ e = fun i ↦ if Even i.1 then a - 2 * b else a - b := funext hf
  have hg' : (fun u : S ↦ g u.1) ∘ e = fun _ ↦ b := funext hg
  have hh' : (fun u : S ↦ h u.1) ∘ e = fun i ↦ if i = 0 ∨ i.1 = 2 * s then b / 2 else 0 :=
    funext hh
  rw [← (Iso.stronglyExtendable_iff e), hpre, hf', hg', hh']
  exact stronglyExtendable_alternatingPath s a b hab

end AlternatingPaths

end Papers.arxiv_2201_12028
