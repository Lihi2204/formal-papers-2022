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

public import Papers.arxiv_2201_12028.PathTailReductions

/-!
# Paths with Tail List Size At Least `2b`

Proves `isMultiDpColorable_path_tail_two`: every `(a - 2b, a - b)`-path of length `s ≥ 1` whose
last vertex has list size at least `2b` is `(f, b)`-DP-colorable when `7b ≤ 2a`.

## Main declarations

* `Papers.arxiv_2201_12028.isMultiDpColorable_path_tail_two`: inductive `(f, b)`-DP-colorability
  of `(a - 2b, a - b)`-paths with tail `≥ 2b`.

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

private lemma isMultiDpColorable_of_edgeless {V : Type*} [Finite V] {G : SimpleGraph V}
    (hno : ∀ u v : V, ¬ G.Adj u v) {f g : V → ℕ} (hgf : ∀ v, g v ≤ f v) :
    G.IsMultiDpColorable f g := by
  classical
  intro C ℋ hf
  have hex : ∀ v : V, ∃ S : Finset C, S ⊆ ℋ.list v ∧ S.card = g v := fun v ↦
    Finset.exists_subset_card_eq ((hgf v).trans_eq (hf v).symm)
  exact (DpCover.isVertexColoring_iff.mpr ⟨fun v ↦ (hex v).choose_spec.1,
    fun v ↦ (hex v).choose_spec.2, fun u v huv ↦ absurd huv (hno u v)⟩).toIsColorable

private lemma pathGraph_cutSep_mid {s m₁ m₂ : ℕ} (hm₁ : m₁ ≤ m₂) (hm₂ : m₂ < s) :
    IsCutSeparation (pathGraph s) {⟨m₁, by omega⟩, ⟨m₂, hm₂⟩}
      {i : Fin s | m₁ ≤ i.1 ∧ i.1 ≤ m₂}
      {i : Fin s | i.1 ≤ m₁ ∨ m₂ ≤ i.1} := by
  refine isCutSeparation_iff.mpr ⟨?_, ?_, fun u v huv ↦ ?_⟩
  · ext i; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]; omega
  · ext i
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      Fin.ext_iff]
    omega
  · rw [pathGraph_adj] at huv
    simp only [Set.mem_ofPred_eq]; omega

private lemma pathGraph_tail_strict_alt {s a b m u : ℕ} (hb : 0 < b) (hab : 7 * b ≤ 2 * a)
    (hu : u < s) (hm : m ≤ u) (f₀ : Fin s → ℕ)
    (hval : ∀ i : Fin s, i.1 ≤ u → f₀ i = a - 2 * b ∨ f₀ i = a - b)
    (hsum : ∀ (i : Fin s) (_hi : i.1 < u), 2 * a - 3 * b ≤ f₀ i + f₀ ⟨i.1 + 1, by omega⟩)
    (hno : ∀ (k : ℕ) (_hk1 : m ≤ k) (hk2 : k + 1 ≤ u),
      ¬ (a - b ≤ f₀ ⟨k, by omega⟩ ∧ a - b ≤ f₀ ⟨k + 1, by omega⟩))
    (hstart : f₀ ⟨m, by omega⟩ = a - b) (d : ℕ) (hd : m + d ≤ u) :
    f₀ ⟨m + d, by omega⟩ = if Even d then a - b else a - 2 * b := by
  induction d with
  | zero => simpa using hstart
  | succ d ih =>
    have hd_prev : f₀ ⟨m + d, by omega⟩ = if Even d then a - b else a - 2 * b := ih (by omega)
    have hnd := hno (m + d) (by omega) (by omega)
    have hs := hsum ⟨m + d, by omega⟩ (by dsimp only; omega)
    have heq1 : (⟨(⟨m + d, by omega⟩ : Fin s).1 + 1, by dsimp only; omega⟩ : Fin s) =
        ⟨m + (d + 1), by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [heq1] at hs
    rcases Nat.even_or_odd d with hEv | hOdd
    · have hNotEv : ¬ Even (d + 1) := mt Nat.even_add_one.mp (not_not.mpr hEv)
      simp only [hEv, ↓reduceIte] at hd_prev
      simp only [hNotEv, ↓reduceIte]
      rcases hval ⟨m + (d + 1), by omega⟩ (by dsimp only; omega) with h | h
      · exact h
      · exact absurd ⟨le_of_eq hd_prev.symm, le_of_eq h.symm⟩ hnd
    · have hNotEv : ¬ Even d := Nat.not_even_iff_odd.mpr hOdd
      have hEv' : Even (d + 1) := Nat.even_add_one.mpr hNotEv
      simp only [hNotEv, ↓reduceIte] at hd_prev
      simp only [hEv', ↓reduceIte]
      rcases hval ⟨m + (d + 1), by omega⟩ (by dsimp only; omega) with h | h
      · rw [hd_prev, h] at hs; omega
      · exact h

private lemma induce_alt_endpoint_ite {s t b : ℕ} {V₁ : Set (Fin s)}
    (e₁ : pathGraph (2 * t + 1) ≃g (pathGraph s).induce V₁) (j : Fin (2 * t + 1)) :
    (if (e₁ j).1 = (e₁ 0).1 ∨ (e₁ j).1 = (e₁ ⟨2 * t, by omega⟩).1 then b / 2 else 0) =
      if j = 0 ∨ j.1 = 2 * t then b / 2 else 0 := by
  have h0' : (e₁ j).1 = (e₁ 0).1 ↔ j = 0 :=
    ⟨fun h ↦ e₁.injective (Subtype.ext h), fun h ↦ congrArg (fun x ↦ (e₁ x).1) h⟩
  have h2' : (e₁ j).1 = (e₁ ⟨2 * t, by omega⟩).1 ↔ j = ⟨2 * t, by omega⟩ :=
    ⟨fun h ↦ e₁.injective (Subtype.ext h), fun h ↦ congrArg (fun x ↦ (e₁ x).1) h⟩
  have h2'' : j = ⟨2 * t, by omega⟩ ↔ j.1 = 2 * t := Fin.ext_iff
  simp only [h0', h2', h2'']

private lemma isMultiDpColorable_tail_zero_two {s a b : ℕ} (hs : 4 ≤ s) (hab : 7 * b ≤ 2 * a)
    (f₀ : Fin s → ℕ) (h0 : f₀ ⟨0, by omega⟩ = a - 2 * b)
    (halt : ∀ j : Fin (s - 1), f₀ ⟨j.1, by omega⟩ = if Even j.1 then a - 2 * b else a - b)
    (hodd : Odd (s - 1)) (htail : 2 * b ≤ f₀ ⟨s - 1, by omega⟩) :
    (pathGraph s).IsMultiDpColorable f₀ (fun _ ↦ b) := by
  obtain ⟨t, ht⟩ := hodd
  have ht_pos : 1 ≤ t := by omega
  let v₀ : Fin s := ⟨0, by omega⟩
  let v₁ : Fin s := ⟨s - 2, by omega⟩
  let v₂ : Fin s := ⟨s - 1, by omega⟩
  let V₁ : Set (Fin s) := {i : Fin s | i.1 ≤ s - 2}
  let V₂ : Set (Fin s) := {v₀, v₁, v₂}
  let X : Set (Fin s) := {v₀, v₁}
  have hsep : IsCutSeparation (pathGraph s) X V₁ V₂ := by
    refine isCutSeparation_iff.mpr ⟨?_, ?_, fun u v huv ↦ ?_⟩
    · ext i; simp only [V₁, V₂, v₀, v₁, v₂, Set.mem_union, Set.mem_ofPred_eq,
        Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff, Set.mem_univ, iff_true]; omega
    · ext i; simp only [V₁, V₂, X, v₀, v₁, v₂, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff]; omega
    · rw [pathGraph_adj] at huv
      simp only [V₁, V₂, v₀, v₁, v₂, Set.mem_ofPred_eq, Set.mem_insert_iff,
        Set.mem_singleton_iff, Fin.ext_iff] at *; omega
  let e₁ : pathGraph (2 * t + 1) ≃g (pathGraph s).induce V₁ :=
    { toFun := fun j ↦ ⟨⟨j.1, by omega⟩, by simp [V₁]; omega⟩
      invFun := fun u ↦ ⟨u.1.1, by have : u.1.1 ≤ s - 2 := u.2; omega⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {x y} ↦ by simp [pathGraph_adj] }
  let hfun : Fin s → ℕ := fun i ↦ if i = v₀ ∨ i = v₁ then b / 2 else 0
  have hSE : StronglyExtendable ((pathGraph s).induce V₁) (Subtype.val ⁻¹' X)
      (fun u ↦ f₀ u.1) (fun _ ↦ b) (fun u ↦ hfun u.1) := by
    have hraw := stronglyExtendable_induce_alternatingPath hab e₁
      (g := fun _ ↦ b)
      (h := fun u ↦ if u = (e₁ 0).1 ∨ u = (e₁ ⟨2 * t, by omega⟩).1 then b / 2 else 0)
      (fun j ↦ halt ⟨j.1, by omega⟩) (fun _ ↦ rfl) (fun j ↦ induce_alt_endpoint_ite e₁ j)
    have he0 : (e₁ 0).1 = v₀ := Fin.ext rfl
    have he2 : (e₁ ⟨2 * t, by omega⟩).1 = v₁ := Fin.ext (by change 2 * t = s - 2; omega)
    have hXeq : ({(e₁ 0).1, (e₁ ⟨2 * t, by omega⟩).1} : Set (Fin s)) = X := by rw [he0, he2]
    have hHeq : (fun u : V₁ ↦
        if u.1 = (e₁ 0).1 ∨ u.1 = (e₁ ⟨2 * t, by omega⟩).1 then b / 2 else 0) =
        fun u : V₁ ↦ hfun u.1 := by funext u; rw [he0, he2]
    rwa [hXeq, hHeq] at hraw
  have hv1_eq : f₀ v₁ = a - 2 * b := by
    have h := halt ⟨2 * t, by omega⟩
    have heq : (⟨2 * t, by omega⟩ : Fin s) = v₁ := Fin.ext (by change 2 * t = s - 2; omega)
    rw [heq] at h; simpa [Nat.even_mul] using h
  have hG₂ : ((pathGraph s).induce V₂).IsMultiDpColorable
      (fun u ↦ cutReducedListSize (pathGraph s) X V₂ f₀ hfun u.1)
      (fun u ↦ cutReducedTargetSize X (fun _ ↦ b) hfun u.1) := by
    let u₀ : V₂ := ⟨v₀, by simp [V₂]⟩
    let u₁ : V₂ := ⟨v₁, by simp [V₂]⟩
    let u₂ : V₂ := ⟨v₂, by simp [V₂]⟩
    have hcut0 : cutReducedListSize (pathGraph s) X V₂ f₀ hfun v₀ = a - 2 * b - b / 2 := by
      rw [cutReducedListSize_of_mem (by simp [V₂])]
      have hfil : ((pathGraph s).neighborFinset v₀).filter (· ∈ X) = ∅ :=
        Finset.eq_empty_of_forall_notMem fun w hw ↦ by
          rcases Finset.mem_filter.mp hw with ⟨hadj, rfl | rfl⟩
          · exact (pathGraph s).loopless.irrefl _ ((mem_neighborFinset _ _ _).mp hadj)
          · rw [mem_neighborFinset, pathGraph_adj] at hadj
            change (0 : ℕ) + 1 = s - 2 ∨ s - 2 + 1 = 0 at hadj; omega
      rw [hfil]; have : v₀ ∈ X := by simp [X]
      simp [this, hfun, v₀, h0]
    have hcut1 : cutReducedListSize (pathGraph s) X V₂ f₀ hfun v₁ = a - 2 * b - b / 2 := by
      rw [cutReducedListSize_of_mem (by simp [V₂])]
      have hfil : ((pathGraph s).neighborFinset v₁).filter (· ∈ X) = ∅ :=
        Finset.eq_empty_of_forall_notMem fun w hw ↦ by
          rcases Finset.mem_filter.mp hw with ⟨hadj, rfl | rfl⟩
          · rw [mem_neighborFinset, pathGraph_adj] at hadj
            change s - 2 + 1 = 0 ∨ (0 : ℕ) + 1 = s - 2 at hadj; omega
          · exact (pathGraph s).loopless.irrefl _ ((mem_neighborFinset _ _ _).mp hadj)
      rw [hfil]; have : v₁ ∈ X := by simp [X]
      have hv10 : v₁ ≠ v₀ := by simp [Fin.ext_iff, v₀, v₁]; omega
      simp [this, hfun, hv10, hv1_eq]
    have hcut2 : 2 * b - b / 2 ≤ cutReducedListSize (pathGraph s) X V₂ f₀ hfun v₂ := by
      rw [cutReducedListSize_of_mem (by simp [V₂])]
      have hnotX : v₂ ∉ X := by simp [X, v₀, v₁, v₂, Fin.ext_iff]; omega
      have hfil : ((pathGraph s).neighborFinset v₂).filter (· ∈ X) ⊆ {v₁} := fun w hw ↦ by
        rcases Finset.mem_filter.mp hw with ⟨hadj, rfl | rfl⟩
        · rw [mem_neighborFinset, pathGraph_adj] at hadj
          change s - 1 + 1 = 0 ∨ (0 : ℕ) + 1 = s - 1 at hadj; omega
        · exact Finset.mem_singleton_self _
      have hsum_le : ∑ w ∈ ((pathGraph s).neighborFinset v₂).filter (· ∈ X), hfun w ≤ b / 2 :=
        (Finset.sum_le_sum_of_subset hfil).trans (by simp [hfun])
      simp only [hnotX, ↓reduceIte, zero_add]
      have hfv2 : 2 * b ≤ f₀ v₂ := htail
      omega
    have htarg0 : cutReducedTargetSize X (fun _ ↦ b) hfun v₀ = b - b / 2 := by
      rw [cutReducedTargetSize_of_mem (by simp [X])]; simp [hfun]
    have htarg1 : cutReducedTargetSize X (fun _ ↦ b) hfun v₁ = b - b / 2 := by
      rw [cutReducedTargetSize_of_mem (by simp [X])]
      have hv10 : v₁ ≠ v₀ := by simp [Fin.ext_iff, v₀, v₁]; omega
      simp [hfun, hv10]
    have htarg2 : cutReducedTargetSize X (fun _ ↦ b) hfun v₂ = b :=
      cutReducedTargetSize_of_notMem (by simp [X, v₀, v₁, v₂, Fin.ext_iff]; omega)
    have hInd2 : (((pathGraph s).induce V₂).induce ({u₂}ᶜ : Set V₂)).IsMultiDpColorable
        (fun u ↦ cutReducedListSize (pathGraph s) X V₂ f₀ hfun u.1.1)
        (fun u ↦ cutReducedTargetSize X (fun _ ↦ b) hfun u.1.1) := by
      have hnoAdj : ∀ x y : ({u₂}ᶜ : Set V₂),
          ¬ (((pathGraph s).induce V₂).induce ({u₂}ᶜ : Set V₂)).Adj x y := fun x y hadj ↦ by
        rw [induce_adj, induce_adj, pathGraph_adj] at hadj
        rcases x.1.2 with hx0 | hx1 | hx2
        · rcases y.1.2 with hy0 | hy1 | hy2
          · rw [hx0, hy0] at hadj; omega
          · rw [hx0, hy1] at hadj; change (0 : ℕ) + 1 = s - 2 ∨ s - 2 + 1 = 0 at hadj; omega
          · exact absurd (Subtype.ext (Set.mem_singleton_iff.mp hy2)) y.2
        · rcases y.1.2 with hy0 | hy1 | hy2
          · rw [hx1, hy0] at hadj; change s - 2 + 1 = 0 ∨ (0 : ℕ) + 1 = s - 2 at hadj; omega
          · rw [hx1, hy1] at hadj; omega
          · exact absurd (Subtype.ext (Set.mem_singleton_iff.mp hy2)) y.2
        · exact absurd (Subtype.ext (Set.mem_singleton_iff.mp hx2)) x.2
      have hsub_all : ∀ x : ({u₂}ᶜ : Set V₂),
          cutReducedTargetSize X (fun _ ↦ b) hfun x.1.1 ≤
            cutReducedListSize (pathGraph s) X V₂ f₀ hfun x.1.1 := fun x ↦ by
        rcases x.1.2 with hx0 | hx1 | hx2
        · rw [hx0, htarg0, hcut0]; omega
        · rw [hx1, htarg1, hcut1]; omega
        · exact absurd (Subtype.ext (Set.mem_singleton_iff.mp hx2)) x.2
      intro C₂' ℋ₂' hcov₂'
      exact isMultiDpColorable_of_edgeless hnoAdj hsub_all ℋ₂' hcov₂'
    have hsafe2 : ∑ u ∈ ((pathGraph s).induce V₂).neighborFinset u₂,
        cutReducedTargetSize X (fun _ ↦ b) hfun u.1 +
        cutReducedTargetSize X (fun _ ↦ b) hfun u₂.1 ≤
        cutReducedListSize (pathGraph s) X V₂ f₀ hfun u₂.1 := by
      have hnb : ((pathGraph s).induce V₂).neighborFinset u₂ ⊆ {u₁} := fun w hw ↦ by
        rw [mem_neighborFinset, induce_adj, pathGraph_adj] at hw
        rcases w.2 with hw0 | hw1 | hw2
        · rw [hw0] at hw; change s - 1 + 1 = 0 ∨ (0 : ℕ) + 1 = s - 1 at hw; omega
        · exact Finset.mem_singleton.mpr (Subtype.ext hw1)
        · rw [Set.mem_singleton_iff.mp hw2] at hw; dsimp only [u₂] at hw; omega
      have hsum_le : ∑ u ∈ ((pathGraph s).induce V₂).neighborFinset u₂,
          cutReducedTargetSize X (fun _ ↦ b) hfun u.1 ≤ b - b / 2 :=
        (Finset.sum_le_sum_of_subset hnb).trans (by simp [u₁, htarg1])
      change _ + cutReducedTargetSize X (fun _ ↦ b) hfun v₂ ≤
        cutReducedListSize (pathGraph s) X V₂ f₀ hfun v₂
      rw [htarg2]; omega
    intro C₂ ℋ₂ hcov₂
    exact IsMultiDpColorable.cons_vertex_of_safe hInd2 hsafe2 ℋ₂ hcov₂
  intro C ℋ hcov
  exact stronglyExtendable_cut_dpColorable hsep (fun v _ ↦ by
    dsimp only [hfun]; split_ifs <;> omega) hSE hG₂ ℋ hcov

private lemma isMultiDpColorable_tail_zero_one {s a b : ℕ} (hs : 4 ≤ s) (hab : 7 * b ≤ 2 * a)
    (f₀ : Fin s → ℕ) (h0 : f₀ ⟨0, by omega⟩ = a - b)
    (halt : ∀ j : Fin (s - 2), f₀ ⟨1 + j.1, by omega⟩ = if Even j.1 then a - 2 * b else a - b)
    (hodd : Odd (s - 2)) (htail : 2 * b ≤ f₀ ⟨s - 1, by omega⟩) :
    (pathGraph s).IsMultiDpColorable f₀ (fun _ ↦ b) := by
  obtain ⟨t, ht⟩ := hodd
  have ht_pos : 1 ≤ t := by omega
  let v₀ : Fin s := ⟨0, by omega⟩
  let v₁ : Fin s := ⟨1, by omega⟩
  let v₂ : Fin s := ⟨s - 2, by omega⟩
  let v₃ : Fin s := ⟨s - 1, by omega⟩
  let V₁ : Set (Fin s) := {i : Fin s | 1 ≤ i.1 ∧ i.1 ≤ s - 2}
  let V₂ : Set (Fin s) := {v₀, v₁, v₂, v₃}
  let X : Set (Fin s) := {v₁, v₂}
  have hsep : IsCutSeparation (pathGraph s) X V₁ V₂ := by
    refine isCutSeparation_iff.mpr ⟨?_, ?_, fun u v huv ↦ ?_⟩
    · ext i; simp only [V₁, V₂, v₀, v₁, v₂, v₃, Set.mem_union, Set.mem_ofPred_eq,
        Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff, Set.mem_univ, iff_true]; omega
    · ext i; simp only [V₁, V₂, X, v₀, v₁, v₂, v₃, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff]; omega
    · rw [pathGraph_adj] at huv
      simp only [V₁, V₂, v₀, v₁, v₂, v₃, Set.mem_ofPred_eq, Set.mem_insert_iff,
        Set.mem_singleton_iff, Fin.ext_iff] at *; omega
  let e₁ : pathGraph (2 * t + 1) ≃g (pathGraph s).induce V₁ :=
    { toFun := fun j ↦ ⟨⟨1 + j.1, by omega⟩, by simp [V₁]; omega⟩
      invFun := fun u ↦ ⟨u.1.1 - 1, by have : u.1.1 ≤ s - 2 := u.2.2; omega⟩
      left_inv := fun j ↦ Fin.ext (by simp)
      right_inv := fun u ↦ Subtype.ext (Fin.ext (by have : 1 ≤ u.1.1 := u.2.1; simp; omega))
      map_rel_iff' := fun {x y} ↦ by simp [pathGraph_adj]; omega }
  let hfun : Fin s → ℕ := fun i ↦ if i = v₁ ∨ i = v₂ then b / 2 else 0
  have hSE : StronglyExtendable ((pathGraph s).induce V₁) (Subtype.val ⁻¹' X)
      (fun u ↦ f₀ u.1) (fun _ ↦ b) (fun u ↦ hfun u.1) := by
    have hraw := stronglyExtendable_induce_alternatingPath hab e₁
      (g := fun _ ↦ b)
      (h := fun u ↦ if u = (e₁ 0).1 ∨ u = (e₁ ⟨2 * t, by omega⟩).1 then b / 2 else 0)
      (fun j ↦ halt ⟨j.1, by omega⟩) (fun _ ↦ rfl) (fun j ↦ induce_alt_endpoint_ite e₁ j)
    have he0 : (e₁ 0).1 = v₁ := Fin.ext rfl
    have he2 : (e₁ ⟨2 * t, by omega⟩).1 = v₂ := Fin.ext (by change 1 + 2 * t = s - 2; omega)
    have hXeq : ({(e₁ 0).1, (e₁ ⟨2 * t, by omega⟩).1} : Set (Fin s)) = X := by rw [he0, he2]
    have hHeq : (fun u : V₁ ↦
        if u.1 = (e₁ 0).1 ∨ u.1 = (e₁ ⟨2 * t, by omega⟩).1 then b / 2 else 0) =
        fun u : V₁ ↦ hfun u.1 := by funext u; rw [he0, he2]
    rwa [hXeq, hHeq] at hraw
  have hv1_eq : f₀ v₁ = a - 2 * b := halt ⟨0, by omega⟩
  have hv2_eq : f₀ v₂ = a - 2 * b := by
    have h := halt ⟨2 * t, by omega⟩
    have heq : (⟨1 + 2 * t, by omega⟩ : Fin s) = v₂ := Fin.ext (by change 1 + 2 * t = s - 2; omega)
    rw [heq] at h; simpa [Nat.even_mul] using h
  have hG₂ : ((pathGraph s).induce V₂).IsMultiDpColorable
      (fun u ↦ cutReducedListSize (pathGraph s) X V₂ f₀ hfun u.1)
      (fun u ↦ cutReducedTargetSize X (fun _ ↦ b) hfun u.1) := by
    let u₀ : V₂ := ⟨v₀, by simp [V₂]⟩
    let u₁ : V₂ := ⟨v₁, by simp [V₂]⟩
    let u₂ : V₂ := ⟨v₂, by simp [V₂]⟩
    let u₃ : V₂ := ⟨v₃, by simp [V₂]⟩
    have hcut0 : a - b - b / 2 ≤ cutReducedListSize (pathGraph s) X V₂ f₀ hfun v₀ := by
      rw [cutReducedListSize_of_mem (by simp [V₂])]
      have hnotX : v₀ ∉ X := by simp [X, v₀, v₁, v₂, Fin.ext_iff]; omega
      have hfil : ((pathGraph s).neighborFinset v₀).filter (· ∈ X) ⊆ {v₁} := fun w hw ↦ by
        rcases Finset.mem_filter.mp hw with ⟨hadj, rfl | rfl⟩
        · exact Finset.mem_singleton_self _
        · rw [mem_neighborFinset, pathGraph_adj] at hadj
          change (0 : ℕ) + 1 = s - 2 ∨ s - 2 + 1 = 0 at hadj; omega
      have hsum_le : ∑ w ∈ ((pathGraph s).neighborFinset v₀).filter (· ∈ X), hfun w ≤ b / 2 :=
        (Finset.sum_le_sum_of_subset hfil).trans (by simp [hfun])
      simp only [hnotX, ↓reduceIte, zero_add]
      rw [h0]; omega
    have hcut1 : cutReducedListSize (pathGraph s) X V₂ f₀ hfun v₁ = a - 2 * b - b / 2 := by
      rw [cutReducedListSize_of_mem (by simp [V₂])]
      have hfil : ((pathGraph s).neighborFinset v₁).filter (· ∈ X) = ∅ :=
        Finset.eq_empty_of_forall_notMem fun w hw ↦ by
          rcases Finset.mem_filter.mp hw with ⟨hadj, rfl | rfl⟩
          · exact (pathGraph s).loopless.irrefl _ ((mem_neighborFinset _ _ _).mp hadj)
          · rw [mem_neighborFinset, pathGraph_adj] at hadj
            change (1 : ℕ) + 1 = s - 2 ∨ s - 2 + 1 = 1 at hadj; omega
      rw [hfil]; have : v₁ ∈ X := by simp [X]
      simp [this, hfun, hv1_eq]
    have hcut2 : cutReducedListSize (pathGraph s) X V₂ f₀ hfun v₂ = a - 2 * b - b / 2 := by
      rw [cutReducedListSize_of_mem (by simp [V₂])]
      have hfil : ((pathGraph s).neighborFinset v₂).filter (· ∈ X) = ∅ :=
        Finset.eq_empty_of_forall_notMem fun w hw ↦ by
          rcases Finset.mem_filter.mp hw with ⟨hadj, rfl | rfl⟩
          · rw [mem_neighborFinset, pathGraph_adj] at hadj
            change s - 2 + 1 = 1 ∨ (1 : ℕ) + 1 = s - 2 at hadj; omega
          · exact (pathGraph s).loopless.irrefl _ ((mem_neighborFinset _ _ _).mp hadj)
      rw [hfil]; have : v₂ ∈ X := by simp [X]
      have hv21 : v₂ ≠ v₁ := by simp [Fin.ext_iff, v₁, v₂]; omega
      simp [this, hfun, hv21, hv2_eq]
    have hcut3 : 2 * b - b / 2 ≤ cutReducedListSize (pathGraph s) X V₂ f₀ hfun v₃ := by
      rw [cutReducedListSize_of_mem (by simp [V₂])]
      have hnotX : v₃ ∉ X := by simp [X, v₁, v₂, v₃, Fin.ext_iff]; omega
      have hfil : ((pathGraph s).neighborFinset v₃).filter (· ∈ X) ⊆ {v₂} := fun w hw ↦ by
        rcases Finset.mem_filter.mp hw with ⟨hadj, rfl | rfl⟩
        · rw [mem_neighborFinset, pathGraph_adj] at hadj
          change s - 1 + 1 = 1 ∨ (1 : ℕ) + 1 = s - 1 at hadj; omega
        · exact Finset.mem_singleton_self _
      have hsum_le : ∑ w ∈ ((pathGraph s).neighborFinset v₃).filter (· ∈ X), hfun w ≤ b / 2 :=
        (Finset.sum_le_sum_of_subset hfil).trans (by simp [hfun])
      simp only [hnotX, ↓reduceIte, zero_add]
      have hfv3 : 2 * b ≤ f₀ v₃ := htail
      omega
    have htarg0 : cutReducedTargetSize X (fun _ ↦ b) hfun v₀ = b :=
      cutReducedTargetSize_of_notMem (by simp [X, v₀, v₁, v₂, Fin.ext_iff]; omega)
    have htarg1 : cutReducedTargetSize X (fun _ ↦ b) hfun v₁ = b - b / 2 := by
      rw [cutReducedTargetSize_of_mem (by simp [X])]; simp [hfun]
    have htarg2 : cutReducedTargetSize X (fun _ ↦ b) hfun v₂ = b - b / 2 := by
      rw [cutReducedTargetSize_of_mem (by simp [X])]
      have hv21 : v₂ ≠ v₁ := by simp [Fin.ext_iff, v₁, v₂]; omega
      simp [hfun, hv21]
    have htarg3 : cutReducedTargetSize X (fun _ ↦ b) hfun v₃ = b :=
      cutReducedTargetSize_of_notMem (by simp [X, v₁, v₂, v₃, Fin.ext_iff]; omega)
    have hInd3 : (((pathGraph s).induce V₂).induce ({u₃}ᶜ : Set V₂)).IsMultiDpColorable
        (fun u ↦ cutReducedListSize (pathGraph s) X V₂ f₀ hfun u.1.1)
        (fun u ↦ cutReducedTargetSize X (fun _ ↦ b) hfun u.1.1) := by
      let u₀' : ({u₃}ᶜ : Set V₂) :=
        ⟨u₀, by simp [Subtype.ext_iff, u₀, u₃, v₀, v₃, Fin.ext_iff]; omega⟩
      have hInd0 : (((((pathGraph s).induce V₂).induce ({u₃}ᶜ : Set V₂))).induce
          ({u₀'}ᶜ : Set ({u₃}ᶜ : Set V₂))).IsMultiDpColorable
          (fun u ↦ cutReducedListSize (pathGraph s) X V₂ f₀ hfun u.1.1.1)
          (fun u ↦ cutReducedTargetSize X (fun _ ↦ b) hfun u.1.1.1) := by
        have hnoAdj : ∀ x y : ({u₀'}ᶜ : Set ({u₃}ᶜ : Set V₂)),
            ¬ ((((pathGraph s).induce V₂).induce ({u₃}ᶜ : Set V₂)).induce
              ({u₀'}ᶜ : Set ({u₃}ᶜ : Set V₂))).Adj x y := fun x y hadj ↦ by
          rw [induce_adj, induce_adj, induce_adj, pathGraph_adj] at hadj
          rcases x.1.1.2 with hx0 | hx1 | hx2 | hx3
          · exact absurd (Subtype.ext (Subtype.ext hx0)) x.2
          · rcases y.1.1.2 with hy0 | hy1 | hy2 | hy3
            · exact absurd (Subtype.ext (Subtype.ext hy0)) y.2
            · rw [hx1, hy1] at hadj; omega
            · rw [hx1, hy2] at hadj; change (1 : ℕ) + 1 = s - 2 ∨ s - 2 + 1 = 1 at hadj; omega
            · exact absurd (Subtype.ext (Set.mem_singleton_iff.mp hy3)) y.1.2
          · rcases y.1.1.2 with hy0 | hy1 | hy2 | hy3
            · exact absurd (Subtype.ext (Subtype.ext hy0)) y.2
            · rw [hx2, hy1] at hadj; change s - 2 + 1 = 1 ∨ (1 : ℕ) + 1 = s - 2 at hadj; omega
            · rw [hx2, hy2] at hadj; omega
            · exact absurd (Subtype.ext (Set.mem_singleton_iff.mp hy3)) y.1.2
          · exact absurd (Subtype.ext (Set.mem_singleton_iff.mp hx3)) x.1.2
        have hsub : ∀ x : ({u₀'}ᶜ : Set ({u₃}ᶜ : Set V₂)),
            cutReducedTargetSize X (fun _ ↦ b) hfun x.1.1.1 ≤
              cutReducedListSize (pathGraph s) X V₂ f₀ hfun x.1.1.1 := fun x ↦ by
          rcases x.1.1.2 with hx0 | hx1 | hx2 | hx3
          · exact absurd (Subtype.ext (Subtype.ext hx0)) x.2
          · rw [hx1, htarg1, hcut1]; omega
          · rw [hx2, htarg2, hcut2]; omega
          · exact absurd (Subtype.ext (Set.mem_singleton_iff.mp hx3)) x.1.2
        intro C'' ℋ'' hcov''
        exact isMultiDpColorable_of_edgeless hnoAdj hsub ℋ'' hcov''
      have hsafe0 : ∑ u ∈ (((pathGraph s).induce V₂).induce ({u₃}ᶜ : Set V₂)).neighborFinset u₀',
          cutReducedTargetSize X (fun _ ↦ b) hfun u.1.1 +
          cutReducedTargetSize X (fun _ ↦ b) hfun u₀'.1.1 ≤
          cutReducedListSize (pathGraph s) X V₂ f₀ hfun u₀'.1.1 := by
        have hnb : (((pathGraph s).induce V₂).induce ({u₃}ᶜ : Set V₂)).neighborFinset u₀' ⊆
            {⟨u₁, by simp [Subtype.ext_iff, u₁, u₃, v₁, v₃, Fin.ext_iff]; omega⟩} := by
          intro w hw
          rw [mem_neighborFinset, induce_adj, induce_adj, pathGraph_adj] at hw
          rcases w.1.2 with hw0 | hw1 | hw2 | hw3
          · rw [hw0] at hw; dsimp only [u₀', u₀, v₀] at hw; omega
          · exact Finset.mem_singleton.mpr (Subtype.ext (Subtype.ext hw1))
          · rw [hw2] at hw; change (0 : ℕ) + 1 = s - 2 ∨ s - 2 + 1 = 0 at hw; omega
          · exact absurd (Subtype.ext (Set.mem_singleton_iff.mp hw3)) w.2
        have hsum_le : ∑ u ∈ (((pathGraph s).induce V₂).induce ({u₃}ᶜ : Set V₂)).neighborFinset u₀',
            cutReducedTargetSize X (fun _ ↦ b) hfun u.1.1 ≤ b - b / 2 :=
          (Finset.sum_le_sum_of_subset hnb).trans (by simp [u₁, htarg1])
        change _ + cutReducedTargetSize X (fun _ ↦ b) hfun v₀ ≤
          cutReducedListSize (pathGraph s) X V₂ f₀ hfun v₀
        rw [htarg0]; omega
      intro C' ℋ' hcov'
      exact IsMultiDpColorable.cons_vertex_of_safe hInd0 hsafe0 ℋ' hcov'
    have hsafe3 : ∑ u ∈ ((pathGraph s).induce V₂).neighborFinset u₃,
        cutReducedTargetSize X (fun _ ↦ b) hfun u.1 +
        cutReducedTargetSize X (fun _ ↦ b) hfun u₃.1 ≤
        cutReducedListSize (pathGraph s) X V₂ f₀ hfun u₃.1 := by
      have hnb : ((pathGraph s).induce V₂).neighborFinset u₃ ⊆ {u₂} := fun w hw ↦ by
        rw [mem_neighborFinset, induce_adj, pathGraph_adj] at hw
        rcases w.2 with hw0 | hw1 | hw2 | hw3
        · rw [hw0] at hw; change s - 1 + 1 = 0 ∨ (0 : ℕ) + 1 = s - 1 at hw; omega
        · rw [hw1] at hw; change s - 1 + 1 = 1 ∨ (1 : ℕ) + 1 = s - 1 at hw; omega
        · exact Finset.mem_singleton.mpr (Subtype.ext hw2)
        · rw [Set.mem_singleton_iff.mp hw3] at hw; dsimp only [u₃] at hw; omega
      have hsum_le : ∑ u ∈ ((pathGraph s).induce V₂).neighborFinset u₃,
          cutReducedTargetSize X (fun _ ↦ b) hfun u.1 ≤ b - b / 2 :=
        (Finset.sum_le_sum_of_subset hnb).trans (by simp [u₂, htarg2])
      change _ + cutReducedTargetSize X (fun _ ↦ b) hfun v₃ ≤
        cutReducedListSize (pathGraph s) X V₂ f₀ hfun v₃
      rw [htarg3]; omega
    intro C₂ ℋ₂ hcov₂
    exact IsMultiDpColorable.cons_vertex_of_safe hInd3 hsafe3 ℋ₂ hcov₂
  intro C ℋ hcov
  exact stronglyExtendable_cut_dpColorable hsep (fun v _ ↦ by
    dsimp only [hfun]; split_ifs <;> omega) hSE hG₂ ℋ hcov

private lemma path_tail_two_ind_step (s : ℕ)
    (ihP : ∀ m < s, ∀ (_hm : 1 ≤ m) {a b : ℕ}, 7 * b ≤ 2 * a → ∀ f : Fin m → ℕ,
      (∀ i : Fin m, f i = a - 2 * b ∨ a - b ≤ f i) →
      (∀ (i : Fin m) (hi : i.1 + 1 < m), 2 * a - 3 * b ≤ f i + f ⟨i.1 + 1, hi⟩) →
      (pathGraph m).IsMultiDpColorable f (fun _ ↦ b))
    (ihQ : ∀ m < s, ∀ (hm : 1 ≤ m) {a b : ℕ}, 7 * b ≤ 2 * a → ∀ f : Fin m → ℕ,
      (∀ i : Fin m, i.1 + 1 < m → f i = a - 2 * b ∨ a - b ≤ f i) →
      (∀ (i : Fin m) (hi : i.1 + 2 < m),
        2 * a - 3 * b ≤ f i + f ⟨i.1 + 1, Nat.lt_of_succ_lt hi⟩) →
      2 * b ≤ f ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ →
      (pathGraph m).IsMultiDpColorable f (fun _ ↦ b)) :
    ∀ (hs : 1 ≤ s) {a b : ℕ}, 7 * b ≤ 2 * a → ∀ f : Fin s → ℕ,
      (∀ i : Fin s, i.1 + 1 < s → f i = a - 2 * b ∨ a - b ≤ f i) →
      (∀ (i : Fin s) (hi : i.1 + 2 < s),
        2 * a - 3 * b ≤ f i + f ⟨i.1 + 1, Nat.lt_of_succ_lt hi⟩) →
      2 * b ≤ f ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩ →
      (pathGraph s).IsMultiDpColorable f (fun _ ↦ b) := by
  classical
  intro hs a b hab f hf_val hf_sum hf_tail
  rcases eq_or_lt_of_le (Nat.zero_le b) with rfl | hb_pos
  · exact isMultiDpColorable_zero_right (pathGraph s) f
  · let f₀ : Fin s → ℕ := fun i ↦
      if i.1 + 1 < s then (if f i = a - 2 * b then a - 2 * b else a - b) else f i
    have hle : f₀ ≤ f := fun i ↦ by
      dsimp only [f₀]
      split_ifs with hi heq
      · rw [heq]
      · exact (hf_val i hi).resolve_left heq
      · exact le_rfl
    suffices hmain : (pathGraph s).IsMultiDpColorable f₀ (fun _ ↦ b) by
      intro C ℋ hcov; exact hmain.mono_left hle ℋ hcov
    have hf₀_val : ∀ i : Fin s, i.1 + 1 < s → f₀ i = a - 2 * b ∨ f₀ i = a - b := fun i hi ↦ by
      dsimp only [f₀]; split_ifs <;> simp
    have hf₀_sum : ∀ (i : Fin s) (_hi : i.1 + 2 < s),
        2 * a - 3 * b ≤ f₀ i + f₀ ⟨i.1 + 1, by omega⟩ := fun i hi ↦ by
      have hsum_orig := hf_sum i hi
      dsimp only [f₀]
      have hi1 : i.1 + 1 < s := by omega
      have hi2 : (⟨i.1 + 1, by omega⟩ : Fin s).1 + 1 < s := by dsimp only; omega
      simp only [hi1, hi2, ↓reduceIte]
      split_ifs with h1 h2
      · rw [h1, h2] at hsum_orig; omega
      · omega
      · omega
      · omega
    have hf₀_tail : 2 * b ≤ f₀ ⟨s - 1, by omega⟩ := by
      have hnot : ¬ (⟨s - 1, by omega⟩ : Fin s).1 + 1 < s := by dsimp only; omega
      dsimp only [f₀]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]; exact hf_tail
    rcases eq_or_lt_of_le hs with hs1 | hs2
    · subst hs1
      have hle1 : (fun _ : Fin 1 ↦ b) ≤ f₀ := fun i ↦ by
        have hi : i = 0 := Fin.ext (by omega); subst hi
        have h0 : (⟨1 - 1, by decide⟩ : Fin 1) = 0 := Fin.ext rfl
        rw [h0] at hf₀_tail
        dsimp only; omega
      intro C ℋ hcov
      exact IsMultiDpColorable.of_subsingleton (pathGraph 1) hle1 ℋ hcov
    · rcases eq_or_lt_of_le (by omega : 2 ≤ s) with hs3 | hs_ge3
      · subst hs3
        have hInd : ((pathGraph 2).induce ({(1 : Fin 2)}ᶜ : Set (Fin 2))).IsMultiDpColorable
            (fun u ↦ f₀ u.1) (fun _ ↦ b) := by
          have hsub : Subsingleton ({(1 : Fin 2)}ᶜ : Set (Fin 2)) :=
            ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext (by
              fin_cases x <;> fin_cases y <;> simp only [Set.mem_compl_iff,
                Set.mem_singleton_iff] at hx hy <;> first | rfl | exact False.elim (hx rfl) |
                exact False.elim (hy rfl))⟩
          have hle_sub : (fun _ : ({(1 : Fin 2)}ᶜ : Set (Fin 2)) ↦ b) ≤ fun u ↦ f₀ u.1 :=
            fun ⟨x, hx⟩ ↦ by
              have hx0 : x = 0 := by
                fin_cases x
                · rfl
                · exact False.elim (hx rfl)
              subst hx0; dsimp only
              rcases hf₀_val 0 (by decide) with h | h <;> omega
          intro C' ℋ' hcov'
          exact @IsMultiDpColorable.of_subsingleton _ hsub _ _ _ hle_sub C' ℋ' hcov'
        have hsafe : ∑ u ∈ (pathGraph 2).neighborFinset (1 : Fin 2), b + b ≤ f₀ 1 := by
          have hnb : (pathGraph 2).neighborFinset 1 = {0} := by
            ext x; rw [mem_neighborFinset, pathGraph_adj]; fin_cases x <;> decide
          rw [hnb, Finset.sum_singleton]
          have h1 : (⟨2 - 1, by decide⟩ : Fin 2) = 1 := Fin.ext rfl
          rw [h1] at hf₀_tail; omega
        intro C ℋ hcov
        exact IsMultiDpColorable.cons_vertex_of_safe hInd hsafe ℋ hcov
      · rcases le_or_gt (a - b) (f₀ ⟨s - 2, by omega⟩) with hpen | hpen
        · let last : Fin s := ⟨s - 1, by omega⟩
          let e := pathGraphSubIso s (s - 1) (by omega) ({last}ᶜ : Set (Fin s)) (fun i ↦ by
            simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Fin.ext_iff, last]; omega)
          have hInd : ((pathGraph s).induce ({last}ᶜ : Set (Fin s))).IsMultiDpColorable
              (fun u ↦ f₀ u.1) (fun _ ↦ b) := by
            have hsub : (pathGraph (s - 1)).IsMultiDpColorable
                (fun i : Fin (s - 1) ↦ f₀ ⟨i.1, by omega⟩) (fun _ ↦ b) :=
              ihQ (s - 1) (by omega) (by omega) hab (fun i ↦ f₀ ⟨i.1, by omega⟩)
                (fun i hi ↦ by
                  rcases hf₀_val ⟨i.1, by omega⟩ (by dsimp only; omega) with h | h
                  · exact Or.inl h
                  · exact Or.inr (le_of_eq h.symm))
                (fun i hi ↦ hf₀_sum ⟨i.1, by omega⟩ (by dsimp only; omega))
                (by
                  have heq : (⟨(⟨s - 1 - 1, by omega⟩ : Fin (s - 1)).1, by omega⟩ : Fin s) =
                      ⟨s - 2, by omega⟩ := Fin.ext (by dsimp only; omega)
                  dsimp only; rw [heq]; exact le_trans (by omega : 2 * b ≤ a - b) hpen)
            rw [← SimpleGraph.Iso.isMultiDpColorable_iff e]
            exact hsub
          intro C ℋ hcov
          refine (IsMultiDpColorable.cons_vertex_of_safe (G := pathGraph s) (v₀ := last)
            (f := f₀) (g := fun _ ↦ b) hInd ?_) ℋ hcov
          have hnb : (pathGraph s).neighborFinset last ⊆ {⟨s - 2, by omega⟩} := fun u hu ↦ by
            rw [mem_neighborFinset, pathGraph_adj] at hu
            simp only [Finset.mem_singleton, Fin.ext_iff, last] at hu ⊢; omega
          have hsum_le : ∑ _u ∈ (pathGraph s).neighborFinset last, b ≤ b := by
            rw [Finset.sum_const, smul_eq_mul]
            exact le_trans (Nat.mul_le_mul_right b ((Finset.card_le_card hnb).trans
              (Finset.card_singleton _).le)) (by omega)
          exact le_trans (Nat.add_le_add_right hsum_le b)
            (le_trans (by omega : b + b ≤ 2 * b) (by dsimp only [last]; exact hf₀_tail))
        · have hpen_eq : f₀ ⟨s - 2, by omega⟩ = a - 2 * b :=
            (hf₀_val ⟨s - 2, by omega⟩ (by dsimp only; omega)).resolve_right (by omega)
          have h3_eq : f₀ ⟨s - 3, by omega⟩ = a - b := by
            have h := hf₀_sum ⟨s - 3, by omega⟩ (by dsimp only; omega)
            have heq : (⟨(⟨s - 3, by omega⟩ : Fin s).1 + 1, by dsimp only; omega⟩ : Fin s) =
                ⟨s - 2, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [heq, hpen_eq] at h
            rcases hf₀_val ⟨s - 3, by omega⟩ (by dsimp only; omega) with h3' | h3' <;> omega
          have h3_ge : a - b ≤ f₀ ⟨s - 3, by omega⟩ := le_of_eq h3_eq.symm
          rcases eq_or_lt_of_le (by omega : 3 ≤ s) with hs4 | hs_ge4
          · subst hs4
            intro C ℋ hcov
            exact isMultiDpColorable_threePath_tail_two hab h3_ge hpen_eq hf₀_tail ℋ hcov
          · let S_adj : Finset ℕ := (Finset.range (s - 2)).filter fun r ↦
              ∃ hr : r + 1 < s,
                a - b ≤ f₀ ⟨r, Nat.lt_of_succ_lt hr⟩ ∧ a - b ≤ f₀ ⟨r + 1, hr⟩
            intro C ℋ hcov
            by_cases hS : S_adj.Nonempty
            · let r := S_adj.max' hS
              have hr_mem : r ∈ S_adj := Finset.max'_mem S_adj hS
              have hr_lt : r < s - 2 := (Finset.mem_range.mp (Finset.mem_filter.mp hr_mem).1)
              obtain ⟨hr_lt1, hr_pair1, hr_pair2⟩ := (Finset.mem_filter.mp hr_mem).2
              have hr1_ne : r + 1 ≠ s - 2 := fun heq ↦ by
                have := hr_pair2
                have hf_r1 : (⟨r + 1, hr_lt1⟩ : Fin s) = ⟨s - 2, by omega⟩ := Fin.ext heq
                rw [hf_r1, hpen_eq] at this; omega
              have hr2_le : r + 2 ≤ s - 2 := by omega
              have hno_after : ∀ (k : ℕ) (_hk1 : r + 1 ≤ k) (hk2 : k + 1 ≤ s - 2),
                  ¬ (a - b ≤ f₀ ⟨k, by omega⟩ ∧ a - b ≤ f₀ ⟨k + 1, by omega⟩) := by
                intro k _hk1 hk2 hpair
                have hmem : k ∈ S_adj := Finset.mem_filter.mpr
                  ⟨Finset.mem_range.mpr (by omega), ⟨by omega, hpair⟩⟩
                exact absurd (Finset.le_max' S_adj k hmem) (by omega)
              have hr1_eq : f₀ ⟨r + 1, by omega⟩ = a - b :=
                (hf₀_val ⟨r + 1, by omega⟩ (by dsimp only; omega)).elim
                  (fun h ↦ by have := hr_pair2; omega) id
              have halt_after := pathGraph_tail_strict_alt hb_pos hab (u := s - 2) (by omega)
                (m := r + 1) (by omega) f₀ (fun i hi ↦ hf₀_val i (by omega))
                (fun i hi ↦ hf₀_sum i (by omega)) hno_after hr1_eq
              have hlast_alt := halt_after (s - 2 - (r + 1)) (by omega)
              have hlast_idx : (⟨r + 1 + (s - 2 - (r + 1)), by omega⟩ : Fin s) =
                  ⟨s - 2, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [hlast_idx, hpen_eq] at hlast_alt
              have hNotEv : ¬ Even (s - 2 - (r + 1)) := by
                intro hEv; simp only [hEv, ↓reduceIte] at hlast_alt; omega
              obtain ⟨t, ht⟩ := Nat.not_even_iff_odd.mp hNotEv
              have hm_eq : (r + 2) + (2 * t + 1) = s - 1 := by omega
              let m := r + 2
              have hm_eq' : m + (2 * t + 1) = s - 1 := hm_eq
              let v₀ : Fin s := ⟨m, by omega⟩
              let v₁ : Fin s := ⟨s - 2, by omega⟩
              let v₂ : Fin s := ⟨s - 1, by omega⟩
              let V₁ : Set (Fin s) := {i : Fin s | m ≤ i.1 ∧ i.1 ≤ s - 2}
              let V₂ : Set (Fin s) := {i : Fin s | i.1 ≤ m ∨ s - 2 ≤ i.1}
              let X : Set (Fin s) := {v₀, v₁}
              have hsep := pathGraph_cutSep_mid (s := s) (m₁ := m) (m₂ := s - 2)
                (by omega) (by omega)
              let e₁ : pathGraph (2 * t + 1) ≃g (pathGraph s).induce V₁ :=
                { toFun := fun j ↦ ⟨⟨m + j.1, by omega⟩, by simp [V₁]; omega⟩
                  invFun := fun u ↦ ⟨u.1.1 - m, by have := u.2.2; omega⟩
                  left_inv := fun j ↦ Fin.ext (by simp)
                  right_inv := fun u ↦ Subtype.ext (Fin.ext (by have := u.2.1; simp; omega))
                  map_rel_iff' := fun {x y} ↦ by simp [pathGraph_adj]; omega }
              let hfun : Fin s → ℕ := fun i ↦ if i.1 = m ∨ i.1 = s - 2 then b / 2 else 0
              have hSE : StronglyExtendable ((pathGraph s).induce V₁) (Subtype.val ⁻¹' X)
                  (fun u ↦ f₀ u.1) (fun _ ↦ b) (fun u ↦ hfun u.1) := by
                have hf_alt : ∀ j : Fin (2 * t + 1), f₀ (e₁ j).1 =
                    if Even j.1 then a - 2 * b else a - b := fun j ↦ by
                  have hstep := halt_after (j.1 + 1) (by omega)
                  have heq_j : (⟨r + 1 + (j.1 + 1), by omega⟩ : Fin s) = (e₁ j).1 :=
                    Fin.ext (by change r + 1 + (j.1 + 1) = m + j.1; omega)
                  rw [heq_j] at hstep; rw [hstep]
                  by_cases hj : Even j.1 <;> simp [Nat.even_add_one, hj]
                have hraw := stronglyExtendable_induce_alternatingPath hab e₁
                  (g := fun _ ↦ b)
                  (h := fun u ↦ if u = (e₁ 0).1 ∨ u = (e₁ ⟨2 * t, by omega⟩).1 then b / 2 else 0)
                  hf_alt (fun _ ↦ rfl) (fun j ↦ induce_alt_endpoint_ite e₁ j)
                have he0 : (e₁ 0).1 = v₀ := Fin.ext rfl
                have he2 : (e₁ ⟨2 * t, by omega⟩).1 = v₁ :=
                  Fin.ext (by change m + 2 * t = s - 2; omega)
                have hXeq : ({(e₁ 0).1, (e₁ ⟨2 * t, by omega⟩).1} : Set (Fin s)) = X := by
                  rw [he0, he2]
                have hHeq : (fun u : V₁ ↦
                    if u.1 = (e₁ 0).1 ∨ u.1 = (e₁ ⟨2 * t, by omega⟩).1 then b / 2 else 0) =
                    fun u : V₁ ↦ hfun u.1 := by
                  funext u; rw [he0, he2]; simp [hfun, v₀, v₁, Fin.ext_iff]
                rwa [hXeq, hHeq] at hraw
              have hm_eq_f : f₀ v₀ = a - 2 * b := by
                have hstep := halt_after 1 (by omega)
                have heq : (⟨r + 1 + 1, by omega⟩ : Fin s) = v₀ := Fin.ext rfl
                rw [heq] at hstep; simpa using hstep
              have hG₂ : ((pathGraph s).induce V₂).IsMultiDpColorable
                  (fun u ↦ cutReducedListSize (pathGraph s) X V₂ f₀ hfun u.1)
                  (fun u ↦ cutReducedTargetSize X (fun _ ↦ b) hfun u.1) := by
                let u_last : V₂ := ⟨v₂, Or.inr (by simp [v₂]; omega)⟩
                have hcut_last : 2 * b - b / 2 ≤
                    cutReducedListSize (pathGraph s) X V₂ f₀ hfun v₂ := by
                  rw [cutReducedListSize_of_mem (Or.inr (by simp [v₂]; omega))]
                  have hnotX : v₂ ∉ X := by simp [X, v₀, v₁, v₂, Fin.ext_iff]; omega
                  have hfil : ((pathGraph s).neighborFinset v₂).filter (· ∈ X) ⊆ {v₁} :=
                      fun w hw ↦ by
                    rcases Finset.mem_filter.mp hw with ⟨hadj, rfl | rfl⟩
                    · rw [mem_neighborFinset, pathGraph_adj] at hadj
                      change s - 1 + 1 = m ∨ m + 1 = s - 1 at hadj
                      exact Finset.mem_singleton.mpr (Fin.ext (by
                        change m = s - 2; have hm_le : m ≤ s - 2 := hr2_le; omega))
                    · exact Finset.mem_singleton_self _
                  have hsum_le : ∑ w ∈ ((pathGraph s).neighborFinset v₂).filter (· ∈ X),
                      hfun w ≤ b / 2 := (Finset.sum_le_sum_of_subset hfil).trans
                    (by simp [hfun, v₁])
                  simp only [hnotX, ↓reduceIte, zero_add]
                  have hfv2 : 2 * b ≤ f₀ v₂ := hf₀_tail
                  omega
                have htarg_last : cutReducedTargetSize X (fun _ ↦ b) hfun v₂ = b :=
                  cutReducedTargetSize_of_notMem (by simp [X, v₀, v₁, v₂, Fin.ext_iff]; omega)
                have htarg_v1 : cutReducedTargetSize X (fun _ ↦ b) hfun v₁ = b - b / 2 := by
                  rw [cutReducedTargetSize_of_mem (by simp [X])]; simp [hfun, v₁]
                have hpref_col :
                    (((pathGraph s).induce V₂).induce ({u_last}ᶜ : Set V₂)).IsMultiDpColorable
                      (fun u ↦ cutReducedListSize (pathGraph s) X V₂ f₀ hfun u.1.1)
                      (fun u ↦ cutReducedTargetSize X (fun _ ↦ b) hfun u.1.1) := by
                  have hsub_prefix : (pathGraph (m + 1)).IsMultiDpColorable
                      (fun i : Fin (m + 1) ↦
                        cutReducedListSize (pathGraph s) X V₂ f₀ hfun ⟨i.1, by omega⟩)
                      (fun i : Fin (m + 1) ↦
                        cutReducedTargetSize X (fun _ ↦ b) hfun ⟨i.1, by omega⟩) := by
                    have hm1_ge : 2 ≤ m + 1 := by omega
                    have hlast_m : cutReducedTargetSize X (fun _ ↦ b) hfun
                          ⟨(⟨m + 1 - 1, by omega⟩ : Fin (m + 1)).1, by omega⟩ ≤
                        cutReducedListSize (pathGraph s) X V₂ f₀ hfun
                          ⟨(⟨m + 1 - 1, by omega⟩ : Fin (m + 1)).1, by omega⟩ := by
                      have heq : (⟨(⟨m + 1 - 1, by omega⟩ : Fin (m + 1)).1, by omega⟩ : Fin s) =
                          v₀ := Fin.ext (by dsimp only [v₀]; omega)
                      dsimp only; rw [heq]
                      rw [cutReducedTargetSize_of_mem (by simp [X]),
                        cutReducedListSize_of_mem (Or.inl (by simp [v₀]))]
                      have heq_fil : ((pathGraph s).neighborFinset v₀).filter (· ∈ X) = ∅ :=
                        Finset.eq_empty_of_forall_notMem fun w hw ↦ by
                          rcases Finset.mem_filter.mp hw with ⟨hadj, rfl | rfl⟩
                          · exact (pathGraph s).loopless.irrefl _
                              ((mem_neighborFinset _ _ _).mp hadj)
                          · rw [mem_neighborFinset, pathGraph_adj] at hadj
                            change m + 1 = s - 2 ∨ s - 2 + 1 = m at hadj; omega
                      have hv0X : v₀ ∈ X := by simp [X]
                      have hfv0 : hfun v₀ = b / 2 := by simp [hfun, v₀]
                      simp only [hv0X, ↓reduceIte, heq_fil, Finset.sum_empty, add_zero, hfv0,
                        hm_eq_f]
                      omega
                    let f_red : Fin m → ℕ := fun i ↦
                      if i.1 + 2 = m + 1 then
                        cutReducedListSize (pathGraph s) X V₂ f₀ hfun
                          ⟨(⟨m + 1 - 2, by omega⟩ : Fin (m + 1)).1, by omega⟩ -
                          cutReducedTargetSize X (fun _ ↦ b) hfun
                          ⟨(⟨m + 1 - 1, by omega⟩ : Fin (m + 1)).1, by omega⟩
                      else cutReducedListSize (pathGraph s) X V₂ f₀ hfun
                        ⟨(⟨i.1, by omega⟩ : Fin (m + 1)).1, by omega⟩
                    have hcut_prefix : ∀ i : Fin m, i.1 + 1 < m →
                        cutReducedListSize (pathGraph s) X V₂ f₀ hfun ⟨i.1, by omega⟩ =
                          f₀ ⟨i.1, by omega⟩ := fun i hi ↦ by
                      rw [cutReducedListSize_of_mem (Or.inl (by dsimp only; omega))]
                      have hnotX : (⟨i.1, by omega⟩ : Fin s) ∉ X := by
                        simp [X, v₀, v₁, Fin.ext_iff]; omega
                      have hfil : ((pathGraph s).neighborFinset ⟨i.1, by omega⟩).filter (· ∈ X) =
                          ∅ := Finset.eq_empty_of_forall_notMem fun w hw ↦ by
                        rcases Finset.mem_filter.mp hw with ⟨hadj, rfl | rfl⟩
                        · rw [mem_neighborFinset, pathGraph_adj] at hadj
                          have hi_lt : i.1 + 1 < m := hi
                          change i.1 + 1 = m ∨ m + 1 = i.1 at hadj; omega
                        · rw [mem_neighborFinset, pathGraph_adj] at hadj
                          have hi_lt : i.1 + 1 < m := hi
                          change i.1 + 1 = s - 2 ∨ s - 2 + 1 = i.1 at hadj; omega
                      rw [hfil]; simp [hnotX]
                    have hcut_r1 : a - b - b / 2 ≤
                        cutReducedListSize (pathGraph s) X V₂ f₀ hfun ⟨r + 1, by omega⟩ := by
                      rw [cutReducedListSize_of_mem (Or.inl (by dsimp only; omega))]
                      have hnotX : (⟨r + 1, by omega⟩ : Fin s) ∉ X := by
                        simp [X, v₀, v₁, Fin.ext_iff]; omega
                      have hfil : ((pathGraph s).neighborFinset ⟨r + 1, by omega⟩).filter
                          (· ∈ X) ⊆ {v₀} := fun w hw ↦ by
                        rcases Finset.mem_filter.mp hw with ⟨hadj, rfl | rfl⟩
                        · exact Finset.mem_singleton_self _
                        · rw [mem_neighborFinset, pathGraph_adj] at hadj
                          change r + 1 + 1 = s - 2 ∨ s - 2 + 1 = r + 1 at hadj
                          rcases Nat.eq_or_lt_of_le hr2_le with heq | hlt
                          · exact Finset.mem_singleton.mpr (Fin.ext (by simp [v₀, v₁, m]; omega))
                          · omega
                      have hsum_le : ∑ w ∈ ((pathGraph s).neighborFinset ⟨r + 1, by omega⟩).filter
                          (· ∈ X), hfun w ≤ b / 2 :=
                        (Finset.sum_le_sum_of_subset hfil).trans (by simp [hfun, v₀])
                      simp only [hnotX, ↓reduceIte, zero_add]
                      rw [hr1_eq]; omega
                    let f_pref : Fin m → ℕ := fun i ↦
                      if i.1 + 1 = m then a - 2 * b else f₀ ⟨i.1, by omega⟩
                    have hcol_m : (pathGraph m).IsMultiDpColorable f_pref (fun _ ↦ b) :=
                      ihP m (by omega) (by omega) hab f_pref
                        (fun i ↦ by
                          dsimp only [f_pref]
                          split_ifs
                          · exact Or.inl rfl
                          · rcases hf₀_val ⟨i.1, by omega⟩ (by dsimp only; omega) with h | h
                            · exact Or.inl h
                            · exact Or.inr (le_of_eq h.symm))
                        (fun i hi ↦ by
                          dsimp only [f_pref]
                          split_ifs with h1 h2
                          · omega
                          · omega
                          · have heq_i : (⟨i.1, by omega⟩ : Fin s) = ⟨r, by omega⟩ :=
                              Fin.ext (by dsimp only [m] at *; omega)
                            rw [heq_i]; have := hr_pair1; omega
                          · have hsum_orig :
                                2 * a - 3 * b ≤ f₀ ⟨i.1, by omega⟩ + f₀ ⟨i.1 + 1, by omega⟩ :=
                              hf₀_sum ⟨i.1, by omega⟩ (by dsimp only; omega)
                            exact hsum_orig)
                    have hle_red : f_pref ≤ f_red := fun i ↦ by
                      dsimp only [f_pref, f_red]
                      split_ifs with h1 h2
                      · have heqm2 : (⟨(⟨m + 1 - 2, by omega⟩ : Fin (m + 1)).1,
                            by omega⟩ : Fin s) = ⟨r + 1, by omega⟩ :=
                          Fin.ext (by dsimp only [m]; omega)
                        have heqm1 : (⟨(⟨m + 1 - 1, by omega⟩ : Fin (m + 1)).1,
                            by omega⟩ : Fin s) = v₀ :=
                          Fin.ext (by dsimp only [v₀]; omega)
                        rw [heqm2, heqm1, cutReducedTargetSize_of_mem (by simp [X])]
                        have hfv0 : hfun v₀ = b / 2 := by simp [hfun, v₀]
                        rw [hfv0]; omega
                      · omega
                      · omega
                      · have heq_i : (⟨(⟨i.1, by omega⟩ : Fin (m + 1)).1, by omega⟩ : Fin s) =
                            ⟨i.1, by omega⟩ := rfl
                        rw [heq_i, hcut_prefix i (by omega)]
                    have hcol_m' : (pathGraph m).IsMultiDpColorable f_red (fun _ ↦ b) :=
                      fun {_C'} ℋ' hcov' ↦ hcol_m.mono_left hle_red ℋ' hcov'
                    have hmono_m : (pathGraph m).IsMultiDpColorable f_red
                        (fun i : Fin m ↦
                          cutReducedTargetSize X (fun _ ↦ b) hfun ⟨i.1, by omega⟩) :=
                      fun {_C'} ℋ' hcov' ↦
                        hcol_m'.mono_right (fun i ↦ cutReducedTargetSize_le _) ℋ' hcov'
                    intro C₁ ℋ₁ hcov₁
                    exact (isMultiDpColorable_path_reduce_last hm1_ge
                      (fun i : Fin (m + 1) ↦
                        cutReducedListSize (pathGraph s) X V₂ f₀ hfun ⟨i.1, by omega⟩)
                      (fun i : Fin (m + 1) ↦
                        cutReducedTargetSize X (fun _ ↦ b) hfun ⟨i.1, by omega⟩)
                      hlast_m hmono_m) ℋ₁ hcov₁
                  rcases Nat.eq_or_lt_of_le hr2_le with hm_eq_s2 | hm_lt_s2
                  · have hbij : ∀ w : ({u_last}ᶜ : Set V₂), w.1.1.1 < m + 1 := fun w ↦ by
                      rcases w.1.2 with hw | hw
                      · omega
                      · have hne : w.1 ≠ u_last := w.2
                        have : w.1.1.1 ≠ s - 1 := fun h ↦ hne (Subtype.ext (Fin.ext h))
                        omega
                    let e_p : pathGraph (m + 1) ≃g
                        ((pathGraph s).induce V₂).induce ({u_last}ᶜ : Set V₂) :=
                      { toFun := fun i ↦ ⟨⟨⟨i.1, by omega⟩, Or.inl (by dsimp only; omega)⟩,
                          fun h ↦ by
                            have := congrArg (fun x : V₂ ↦ x.1.1) h
                            dsimp [u_last, v₂] at this; omega⟩
                        invFun := fun w ↦ ⟨w.1.1.1, hbij w⟩
                        left_inv := fun _ ↦ rfl
                        right_inv := fun _ ↦ rfl
                        map_rel_iff' := fun {x y} ↦ by simp [pathGraph_adj] }
                    rw [← SimpleGraph.Iso.isMultiDpColorable_iff e_p]
                    exact hsub_prefix
                  · have hm_le_s4 : m + 2 ≤ s - 2 := by omega
                    let u_s2 : ({u_last}ᶜ : Set V₂) :=
                      ⟨⟨v₁, Or.inr (by simp [v₁])⟩, fun h ↦ by
                        have := congrArg (fun x : V₂ ↦ x.1.1) h
                        dsimp [u_last, v₁, v₂] at this; omega⟩
                    have hInd_s2 : ((((pathGraph s).induce V₂).induce ({u_last}ᶜ : Set V₂)).induce
                        ({u_s2}ᶜ : Set ({u_last}ᶜ : Set V₂))).IsMultiDpColorable
                        (fun u ↦ cutReducedListSize (pathGraph s) X V₂ f₀ hfun u.1.1.1)
                        (fun u ↦ cutReducedTargetSize X (fun _ ↦ b) hfun u.1.1.1) := by
                      have hbij : ∀ w : ({u_s2}ᶜ : Set ({u_last}ᶜ : Set V₂)),
                          w.1.1.1.1 < m + 1 := fun w ↦ by
                        have hne2 : w.1 ≠ u_s2 := w.2
                        have hne3 : w.1.1 ≠ u_last := w.1.2
                        have hw2 : w.1.1.1.1 ≠ s - 2 :=
                          fun h ↦ hne2 (Subtype.ext (Subtype.ext (Fin.ext h)))
                        have hw3 : w.1.1.1.1 ≠ s - 1 := fun h ↦ hne3 (Subtype.ext (Fin.ext h))
                        rcases w.1.1.2 with hw | hw <;> omega
                      let e_p : pathGraph (m + 1) ≃g
                          (((pathGraph s).induce V₂).induce ({u_last}ᶜ : Set V₂)).induce
                            ({u_s2}ᶜ : Set ({u_last}ᶜ : Set V₂)) :=
                        { toFun := fun i ↦ ⟨⟨⟨⟨i.1, by omega⟩, Or.inl (by dsimp only; omega)⟩,
                              fun h ↦ by
                                have := congrArg (fun x : V₂ ↦ x.1.1) h
                                dsimp [u_last, v₂] at this; omega⟩,
                              fun h ↦ by
                                have := congrArg (fun x : ({u_last}ᶜ : Set V₂) ↦ x.1.1.1) h
                                dsimp [u_s2, v₁] at this; omega⟩
                          invFun := fun w ↦ ⟨w.1.1.1.1, hbij w⟩
                          left_inv := fun _ ↦ rfl
                          right_inv := fun _ ↦ rfl
                          map_rel_iff' := fun {x y} ↦ by simp [pathGraph_adj] }
                      rw [← SimpleGraph.Iso.isMultiDpColorable_iff e_p]
                      exact hsub_prefix
                    have hsafe_s2 :
                        ∑ u ∈ (((pathGraph s).induce V₂).induce ({u_last}ᶜ : Set V₂)).neighborFinset
                          u_s2, cutReducedTargetSize X (fun _ ↦ b) hfun u.1.1 +
                        cutReducedTargetSize X (fun _ ↦ b) hfun u_s2.1.1 ≤
                        cutReducedListSize (pathGraph s) X V₂ f₀ hfun u_s2.1.1 := by
                      have hnb_empty :
                          (((pathGraph s).induce V₂).induce ({u_last}ᶜ : Set V₂)).neighborFinset
                            u_s2 = ∅ := Finset.eq_empty_of_forall_notMem fun w hw ↦ by
                        rw [mem_neighborFinset, induce_adj, induce_adj, pathGraph_adj] at hw
                        have hw_adj : s - 2 + 1 = w.1.1.1 ∨ w.1.1.1 + 1 = s - 2 := hw
                        have hw_ne : w.1.1.1 ≠ s - 1 := fun h ↦ w.2 (Subtype.ext (Fin.ext h))
                        rcases w.1.2 with hwV | hwV <;> omega
                      rw [hnb_empty, Finset.sum_empty, zero_add]
                      change cutReducedTargetSize X (fun _ ↦ b) hfun v₁ ≤
                        cutReducedListSize (pathGraph s) X V₂ f₀ hfun v₁
                      rw [htarg_v1, cutReducedListSize_of_mem (Or.inr (by simp [v₁]))]
                      have hfil : ((pathGraph s).neighborFinset v₁).filter (· ∈ X) = ∅ :=
                        Finset.eq_empty_of_forall_notMem fun w hw ↦ by
                          rcases Finset.mem_filter.mp hw with ⟨hadj, rfl | rfl⟩
                          · rw [mem_neighborFinset, pathGraph_adj] at hadj
                            change s - 2 + 1 = m ∨ m + 1 = s - 2 at hadj; omega
                          · exact (pathGraph s).loopless.irrefl _
                              ((mem_neighborFinset _ _ _).mp hadj)
                      rw [hfil]
                      have hv1X : v₁ ∈ X := by simp [X]
                      have hv1_ne0 : v₁.1 ≠ m := by simp [v₁]; omega
                      simp only [hv1X, ↓reduceIte, Finset.sum_empty, add_zero, hfun, v₁,
                        hv1_ne0, or_true, hpen_eq]
                      omega
                    intro C' ℋ' hcov'
                    exact IsMultiDpColorable.cons_vertex_of_safe hInd_s2 hsafe_s2 ℋ' hcov'
                have hsafe_last : ∑ u ∈ ((pathGraph s).induce V₂).neighborFinset u_last,
                    cutReducedTargetSize X (fun _ ↦ b) hfun u.1 +
                    cutReducedTargetSize X (fun _ ↦ b) hfun u_last.1 ≤
                    cutReducedListSize (pathGraph s) X V₂ f₀ hfun u_last.1 := by
                  have hnb : ((pathGraph s).induce V₂).neighborFinset u_last ⊆
                      {⟨v₁, Or.inr (by simp [v₁])⟩} := fun w hw ↦ by
                    rw [mem_neighborFinset, induce_adj, pathGraph_adj] at hw
                    have hw_adj : s - 1 + 1 = w.1.1 ∨ w.1.1 + 1 = s - 1 := hw
                    have hw_lt : w.1.1 < s := w.1.isLt
                    exact Finset.mem_singleton.mpr (Subtype.ext (Fin.ext (by
                      change w.1.1 = s - 2; omega)))
                  have hsum_le : ∑ u ∈ ((pathGraph s).induce V₂).neighborFinset u_last,
                      cutReducedTargetSize X (fun _ ↦ b) hfun u.1 ≤ b - b / 2 :=
                    (Finset.sum_le_sum_of_subset hnb).trans (by simp [htarg_v1])
                  change _ + cutReducedTargetSize X (fun _ ↦ b) hfun v₂ ≤
                    cutReducedListSize (pathGraph s) X V₂ f₀ hfun v₂
                  rw [htarg_last]; omega
                intro C₂ ℋ₂ hcov₂
                exact IsMultiDpColorable.cons_vertex_of_safe hpref_col hsafe_last ℋ₂ hcov₂
              exact stronglyExtendable_cut_dpColorable hsep (fun v _ ↦ by
                dsimp only [hfun]; split_ifs <;> omega) hSE hG₂ ℋ hcov
            · have hno : ∀ (k : ℕ) (_hk1 : 0 ≤ k) (hk2 : k + 1 ≤ s - 2),
                  ¬ (a - b ≤ f₀ ⟨k, by omega⟩ ∧ a - b ≤ f₀ ⟨k + 1, by omega⟩) := by
                intro k _ hk2 hpair
                exact hS ⟨k, Finset.mem_filter.mpr
                  ⟨Finset.mem_range.mpr (by omega), ⟨by omega, hpair⟩⟩⟩
              rcases hf₀_val ⟨0, by omega⟩ (by dsimp only; omega) with h0 | h0
              · have halt0 : ∀ j : Fin (s - 1),
                    f₀ ⟨j.1, by omega⟩ = if Even j.1 then a - 2 * b else a - b := by
                  have halt1 := pathGraph_tail_strict_alt hb_pos hab (u := s - 2) (by omega)
                    (m := 1) (by omega) f₀ (fun i hi ↦ hf₀_val i (by omega))
                    (fun i hi ↦ hf₀_sum i (by omega))
                    (fun k _hk1 hk2 ↦ hno k (by omega) hk2) (by
                      have hsum01 := hf₀_sum ⟨0, by omega⟩ (by dsimp only; omega)
                      have heq1 : (⟨(⟨0, by omega⟩ : Fin s).1 + 1, by dsimp only; omega⟩ :
                          Fin s) = ⟨1, by omega⟩ := Fin.ext rfl
                      rw [heq1, h0] at hsum01
                      rcases hf₀_val ⟨1, by omega⟩ (by dsimp only; omega) with h1 | h1 <;> omega)
                  intro j
                  rcases Nat.eq_zero_or_pos j.1 with hj0 | hj_pos
                  · have heq : (⟨j.1, by omega⟩ : Fin s) = ⟨0, by omega⟩ := Fin.ext hj0
                    simpa [hj0, heq] using h0
                  · have hstep := halt1 (j.1 - 1) (by omega)
                    have heq : (⟨1 + (j.1 - 1), by omega⟩ : Fin s) = ⟨j.1, by omega⟩ :=
                      Fin.ext (by dsimp only; omega)
                    rw [heq] at hstep; rw [hstep]
                    have hpar : Even (j.1 - 1) ↔ ¬ Even j.1 := by
                      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j.1 ≠ 0)
                      rw [hk, Nat.succ_sub_one, Nat.even_add_one, not_not]
                    by_cases hj : Even j.1 <;> simp [hpar, hj]
                have hlast0 := halt0 ⟨s - 2, by omega⟩
                rw [hpen_eq] at hlast0
                have hEv : Even (s - 2) := by
                  by_contra hNotEv
                  dsimp only at hlast0
                  simp only [hNotEv, ↓reduceIte] at hlast0; omega
                have hOdd : Odd (s - 1) := by
                  obtain ⟨k, hk⟩ := hEv
                  exact ⟨k, by omega⟩
                exact isMultiDpColorable_tail_zero_two hs_ge4 hab f₀ h0 halt0 hOdd hf₀_tail
                  ℋ hcov
              · have halt1 := pathGraph_tail_strict_alt hb_pos hab (u := s - 2) (by omega)
                  (m := 0) (by omega) f₀ (fun i hi ↦ hf₀_val i (by omega))
                  (fun i hi ↦ hf₀_sum i (by omega)) hno h0
                have halt_sub : ∀ j : Fin (s - 2), f₀ ⟨1 + j.1, by omega⟩ =
                    if Even j.1 then a - 2 * b else a - b := fun j ↦ by
                  have hstep := halt1 (j.1 + 1) (by omega)
                  have heq : (⟨0 + (j.1 + 1), by omega⟩ : Fin s) = ⟨1 + j.1, by omega⟩ :=
                    Fin.ext (by dsimp only; omega)
                  rw [heq] at hstep; rw [hstep]
                  by_cases hj : Even j.1 <;> simp [Nat.even_add_one, hj]
                have hlast1 := halt_sub ⟨s - 3, by omega⟩
                have heq_s2 : (⟨1 + (⟨s - 3, by omega⟩ : Fin (s - 2)).1, by omega⟩ : Fin s) =
                    ⟨s - 2, by omega⟩ := Fin.ext (by dsimp only; omega)
                rw [heq_s2, hpen_eq] at hlast1
                have hEv : Even (s - 3) := by
                  by_contra hNotEv
                  dsimp only at hlast1
                  simp only [hNotEv, ↓reduceIte] at hlast1; omega
                have hOdd : Odd (s - 2) := by
                  obtain ⟨k, hk⟩ := hEv
                  exact ⟨k, by omega⟩
                exact isMultiDpColorable_tail_zero_one hs_ge4 hab f₀ h0 halt_sub hOdd hf₀_tail
                  ℋ hcov

private lemma path_3_4_ind_step (s : ℕ)
    (ihP : ∀ m < s, 1 ≤ m → ∀ {a b : ℕ}, 7 * b ≤ 2 * a → ∀ f : Fin m → ℕ,
      (∀ i : Fin m, f i = a - 2 * b ∨ a - b ≤ f i) →
      (∀ (i : Fin m) (hi : i.1 + 1 < m), 2 * a - 3 * b ≤ f i + f ⟨i.1 + 1, hi⟩) →
      (pathGraph m).IsMultiDpColorable f (fun _ ↦ b))
    (hQs : ∀ (hs : 1 ≤ s) {a b : ℕ}, 7 * b ≤ 2 * a → ∀ f : Fin s → ℕ,
      (∀ i : Fin s, i.1 + 1 < s → f i = a - 2 * b ∨ a - b ≤ f i) →
      (∀ (i : Fin s) (hi : i.1 + 2 < s),
        2 * a - 3 * b ≤ f i + f ⟨i.1 + 1, Nat.lt_of_succ_lt hi⟩) →
      2 * b ≤ f ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩ →
      (pathGraph s).IsMultiDpColorable f (fun _ ↦ b)) :
    1 ≤ s → ∀ {a b : ℕ}, 7 * b ≤ 2 * a → ∀ f : Fin s → ℕ,
      (∀ i : Fin s, f i = a - 2 * b ∨ a - b ≤ f i) →
      (∀ (i : Fin s) (hi : i.1 + 1 < s), 2 * a - 3 * b ≤ f i + f ⟨i.1 + 1, hi⟩) →
      (pathGraph s).IsMultiDpColorable f (fun _ ↦ b) := by
  classical
  intro hs a b hab f hf_val hf_sum
  rcases eq_or_lt_of_le (Nat.zero_le b) with rfl | hb_pos
  · exact isMultiDpColorable_zero_right (pathGraph s) f
  · let f₀ : Fin s → ℕ := fun i ↦ if f i = a - 2 * b then a - 2 * b else a - b
    have hle : f₀ ≤ f := fun i ↦ by
      dsimp only [f₀]; split_ifs with heq
      · rw [heq]
      · exact (hf_val i).resolve_left heq
    suffices hmain : (pathGraph s).IsMultiDpColorable f₀ (fun _ ↦ b) by
      intro C ℋ hcov; exact hmain.mono_left hle ℋ hcov
    have hf₀_val : ∀ i : Fin s, f₀ i = a - 2 * b ∨ f₀ i = a - b := fun i ↦ by
      dsimp only [f₀]; split_ifs <;> simp
    have hf₀_sum : ∀ (i : Fin s) (_hi : i.1 + 1 < s),
        2 * a - 3 * b ≤ f₀ i + f₀ ⟨i.1 + 1, by omega⟩ := fun i hi ↦ by
      have hsum_orig := hf_sum i hi
      dsimp only [f₀]; split_ifs with h1 h2
      · rw [h1, h2] at hsum_orig; omega
      · omega
      · omega
      · omega
    intro C ℋ hcov
    by_cases hlast : a - b ≤ f₀ ⟨s - 1, by omega⟩
    · exact hQs hs hab f₀
        (fun i _ ↦ by
          rcases hf₀_val i with h | h <;> [exact Or.inl h; exact Or.inr (le_of_eq h.symm)])
        (fun i hi ↦ hf₀_sum i (by omega)) (le_trans (by omega : 2 * b ≤ a - b) hlast) ℋ hcov
    · have hlast_eq : f₀ ⟨s - 1, by omega⟩ = a - 2 * b :=
        (hf₀_val ⟨s - 1, by omega⟩).resolve_right (fun h ↦ hlast (le_of_eq h.symm))
      rcases eq_or_lt_of_le hs with rfl | hs2
      · have hle1 : (fun _ : Fin 1 ↦ b) ≤ f₀ := fun i ↦ by
          have hi : i = 0 := Fin.ext (by omega); subst hi
          have h0' : f₀ 0 = a - 2 * b := hlast_eq
          change b ≤ f₀ 0; omega
        exact IsMultiDpColorable.of_subsingleton (pathGraph 1) hle1 ℋ hcov
      · let S_adj : Finset ℕ := (Finset.range (s - 1)).filter fun r ↦
          ∃ hr : r + 1 < s,
            a - b ≤ f₀ ⟨r, Nat.lt_of_succ_lt hr⟩ ∧ a - b ≤ f₀ ⟨r + 1, hr⟩
        by_cases hS : S_adj.Nonempty
        · let r := S_adj.max' hS
          have hr_mem : r ∈ S_adj := Finset.max'_mem S_adj hS
          have hr_lt : r < s - 1 := Finset.mem_range.mp (Finset.mem_filter.mp hr_mem).1
          obtain ⟨hr_lt1, hr_pair1, hr_pair2⟩ := (Finset.mem_filter.mp hr_mem).2
          have hr1_ne : r + 1 ≠ s - 1 := fun heq ↦ by
            have := hr_pair2
            have hf_r1 : (⟨r + 1, hr_lt1⟩ : Fin s) = ⟨s - 1, by omega⟩ := Fin.ext heq
            rw [hf_r1, hlast_eq] at this; omega
          have hr2_le : r + 2 ≤ s - 1 := by omega
          have hno_after : ∀ (k : ℕ) (_hk1 : r + 1 ≤ k) (hk2 : k + 1 ≤ s - 1),
              ¬ (a - b ≤ f₀ ⟨k, by omega⟩ ∧ a - b ≤ f₀ ⟨k + 1, by omega⟩) := by
            intro k _hk1 hk2 hpair
            have hmem : k ∈ S_adj := Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (by omega), ⟨by omega, hpair⟩⟩
            exact absurd (Finset.le_max' S_adj k hmem) (by omega)
          have hr1_eq : f₀ ⟨r + 1, hr_lt1⟩ = a - b :=
            (hf₀_val ⟨r + 1, hr_lt1⟩).elim (fun h ↦ by have := hr_pair2; omega) id
          have halt_after := pathGraph_tail_strict_alt hb_pos hab (u := s - 1) (by omega)
            (m := r + 1) (by omega) f₀ (fun i _ ↦ hf₀_val i)
            (fun i hi ↦ hf₀_sum i (by omega)) hno_after hr1_eq
          have hlast_alt := halt_after (s - 1 - (r + 1)) (by omega)
          have hlast_idx : (⟨r + 1 + (s - 1 - (r + 1)), by omega⟩ : Fin s) =
              ⟨s - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hlast_idx, hlast_eq] at hlast_alt
          have hNotEv : ¬ Even (s - 1 - (r + 1)) := by
            intro hEv; simp only [hEv, ↓reduceIte] at hlast_alt; omega
          obtain ⟨t, ht⟩ := Nat.not_even_iff_odd.mp hNotEv
          let m := r + 2
          have hm_eq : m + (2 * t + 1) = s := by dsimp only [m]; omega
          refine (pathGraph_cut_altSuffix (hm := by dsimp only [m]; omega) hm_eq hab f₀
            hr_pair2 (fun j ↦ ?_) ?_) ℋ hcov
          · have hstep := halt_after (j.1 + 1) (by dsimp only [m] at *; omega)
            have heq_j : (⟨r + 1 + (j.1 + 1), by omega⟩ : Fin s) = ⟨m + j.1, by omega⟩ :=
              Fin.ext (by dsimp only [m]; omega)
            rw [heq_j] at hstep; rw [hstep]
            by_cases hj : Even j.1 <;> simp [Nat.even_add_one, hj]
          · refine ihP m (by dsimp only [m]; omega) (by dsimp only [m]; omega) hab _
              (fun i ↦ ?_) (fun i hi ↦ ?_)
            · split_ifs
              · exact Or.inl rfl
              · rcases hf₀_val ⟨i.1, by omega⟩ with h | h
                · exact Or.inl h
                · exact Or.inr (le_of_eq h.symm)
            · have hi' : i.1 + 1 < m := hi
              have h1 : i.1 + 1 ≠ m := by omega
              dsimp only
              simp only [h1, ↓reduceIte]
              by_cases h2 : i.1 + 1 + 1 = m
              · simp only [h2, ↓reduceIte]
                have heq_i : (⟨i.1, by omega⟩ : Fin s) = ⟨r, by omega⟩ :=
                  Fin.ext (by dsimp only [m] at hi' h2 ⊢; omega)
                rw [heq_i]; have := hr_pair1; omega
              · simp only [h2, ↓reduceIte]
                have hsum_orig :
                    2 * a - 3 * b ≤ f₀ ⟨i.1, by omega⟩ + f₀ ⟨i.1 + 1, by omega⟩ :=
                  hf₀_sum ⟨i.1, by omega⟩ (by dsimp only [m] at hi' ⊢; omega)
                exact hsum_orig
        · have hno : ∀ (k : ℕ) (_hk1 : 0 ≤ k) (hk2 : k + 1 ≤ s - 1),
              ¬ (a - b ≤ f₀ ⟨k, by omega⟩ ∧ a - b ≤ f₀ ⟨k + 1, by omega⟩) := by
            intro k _ hk2 hpair
            exact hS ⟨k, Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (by omega), ⟨by omega, hpair⟩⟩⟩
          rcases hf₀_val ⟨0, by omega⟩ with h0 | h0
          · have h1_eq : f₀ ⟨1, by omega⟩ = a - b := by
              have hsum01 := hf₀_sum ⟨0, by omega⟩ (by dsimp only; omega)
              have heq1 : (⟨(⟨0, by omega⟩ : Fin s).1 + 1, by omega⟩ : Fin s) =
                  ⟨1, by omega⟩ := Fin.ext rfl
              rw [heq1, h0] at hsum01
              rcases hf₀_val ⟨1, by omega⟩ with h1 | h1 <;> omega
            have halt1 := pathGraph_tail_strict_alt hb_pos hab (u := s - 1) (by omega)
              (m := 1) (by omega) f₀ (fun i _ ↦ hf₀_val i)
              (fun i hi ↦ hf₀_sum i (by omega)) (fun k _ hk2 ↦ hno k (by omega) hk2) h1_eq
            have halt_all : ∀ j : Fin s,
                f₀ j = if Even j.1 then a - 2 * b else a - b := fun j ↦ by
              rcases Nat.eq_zero_or_pos j.1 with hj0 | hj_pos
              · have heq : j = ⟨0, by omega⟩ := Fin.ext hj0
                rw [heq]; simpa [hj0] using h0
              · have hstep := halt1 (j.1 - 1) (by omega)
                have heq : (⟨1 + (j.1 - 1), by omega⟩ : Fin s) = j :=
                  Fin.ext (by dsimp only; omega)
                rw [heq] at hstep; rw [hstep]
                have hpar : Even (j.1 - 1) ↔ ¬ Even j.1 := by
                  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j.1 ≠ 0)
                  rw [hk, Nat.succ_sub_one, Nat.even_add_one, not_not]
                by_cases hj : Even j.1 <;> simp [hpar, hj]
            have hlast_all := halt_all ⟨s - 1, by omega⟩
            rw [hlast_eq] at hlast_all
            have hEv : Even (s - 1) := by
              by_contra hNotEv; dsimp only at hlast_all
              simp only [hNotEv, ↓reduceIte] at hlast_all; omega
            obtain ⟨t, ht⟩ := hEv
            have hs_eq : 2 * t + 1 = s := by omega
            let e_odd : pathGraph (2 * t + 1) ≃g pathGraph s :=
              { toFun := fun i ↦ ⟨i.1, by omega⟩
                invFun := fun i ↦ ⟨i.1, by omega⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl
                map_rel_iff' := by simp [pathGraph_adj] }
            have hcol_2t : (pathGraph (2 * t + 1)).IsMultiDpColorable
                (fun i ↦ if Even i.1 then a - 2 * b else a - b) (fun _ ↦ b) :=
              fun {_C'} ℋ' hcov' ↦
                (stronglyExtendable_alternatingPath t a b hab).isMultiDpColorable ℋ' hcov'
            have hcol_s : (pathGraph s).IsMultiDpColorable
                (fun j ↦ if Even (e_odd.symm j).1 then a - 2 * b else a - b) (fun _ ↦ b) :=
              fun {_C'} ℋ' hcov' ↦
                ((SimpleGraph.Iso.isMultiDpColorable_iff e_odd.symm).mpr hcol_2t) ℋ' hcov'
            exact (hcol_s.mono_left fun j ↦ by
              rw [halt_all j]; dsimp only [Function.comp_apply, e_odd]; exact le_rfl) ℋ hcov
          · have h0_ge : a - b ≤ f₀ ⟨0, by omega⟩ := le_of_eq h0.symm
            let f_rev : Fin s → ℕ := f₀ ∘ pathGraphRevIso s
            have hcol_rev : (pathGraph s).IsMultiDpColorable f_rev (fun _ ↦ b) :=
              fun {_C'} ℋ' hcov' ↦ hQs hs hab f_rev
                (fun i _ ↦ by
                  rcases hf₀_val (pathGraphRevIso s i) with h | h
                  · exact Or.inl h
                  · exact Or.inr (le_of_eq h.symm))
                (fun i hi ↦ by
                  dsimp only [f_rev, Function.comp_apply]
                  rw [pathGraphRevIso_apply, pathGraphRevIso_apply]
                  have hsum : 2 * a - 3 * b ≤
                      f₀ ⟨s - 1 - (i.1 + 1), by omega⟩ + f₀ ⟨s - 1 - i.1, by omega⟩ := by
                    let idx : Fin s := ⟨s - 1 - (i.1 + 1), by omega⟩
                    have h' := hf₀_sum idx (by dsimp only [idx]; have : i.1 + 2 < s := hi; omega)
                    have heq : (⟨idx.1 + 1, by
                          dsimp only [idx]; have : i.1 + 2 < s := hi; omega⟩ : Fin s) =
                        ⟨s - 1 - i.1, by omega⟩ :=
                      Fin.ext (by dsimp only [idx]; have : i.1 + 2 < s := hi; omega)
                    rw [heq] at h'; exact h'
                  rw [add_comm] at hsum; exact hsum)
                (by
                  have hr : pathGraphRevIso s ⟨s - 1, by omega⟩ = ⟨0, by omega⟩ :=
                    Fin.ext (by simp [pathGraphRevIso_apply])
                  dsimp only [f_rev, Function.comp_apply]; rw [hr]; omega) ℋ' hcov'
            exact ((SimpleGraph.Iso.isMultiDpColorable_iff (pathGraphRevIso s)).mp hcol_rev) ℋ hcov

/-- Mutual induction establishing both Lemma 3.1 (`(3, 4)`-path) and the `2b`-tail variant
`isMultiDpColorable_path_tail_two` for `7 * b ≤ 2 * a`. -/
theorem isMultiDpColorable_path_3_4_and_tail_two (s : ℕ) :
    (1 ≤ s → ∀ {a b : ℕ}, 7 * b ≤ 2 * a → ∀ f : Fin s → ℕ,
      (∀ i : Fin s, f i = a - 2 * b ∨ a - b ≤ f i) →
      (∀ (i : Fin s) (hi : i.1 + 1 < s), 2 * a - 3 * b ≤ f i + f ⟨i.1 + 1, hi⟩) →
      (pathGraph s).IsMultiDpColorable f (fun _ ↦ b)) ∧
    (∀ (hs : 1 ≤ s) {a b : ℕ}, 7 * b ≤ 2 * a → ∀ f : Fin s → ℕ,
      (∀ i : Fin s, i.1 + 1 < s → f i = a - 2 * b ∨ a - b ≤ f i) →
      (∀ (i : Fin s) (hi : i.1 + 2 < s),
        2 * a - 3 * b ≤ f i + f ⟨i.1 + 1, Nat.lt_of_succ_lt hi⟩) →
      2 * b ≤ f ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩ →
      (pathGraph s).IsMultiDpColorable f (fun _ ↦ b)) := by
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    have hQ := path_tail_two_ind_step s (fun m hm ↦ (ih m hm).1) (fun m hm ↦ (ih m hm).2)
    have hP := path_3_4_ind_step s (fun m hm ↦ (ih m hm).1) hQ
    exact ⟨hP, hQ⟩

/-- Helper for Lemmas 3.1 and 3.2: an `(a - 2b, a - b)`-path of length `s ≥ 1` whose last vertex
has list size at least `2 * b` is `(f, b)`-DP-colorable whenever `7 * b ≤ 2 * a`. -/
theorem isMultiDpColorable_path_tail_two :
    ∀ {s a b : ℕ} (hs : 1 ≤ s), 7 * b ≤ 2 * a →
      ∀ f : Fin s → ℕ,
        (∀ i : Fin s, i.1 + 1 < s → f i = a - 2 * b ∨ a - b ≤ f i) →
        (∀ (i : Fin s) (hi : i.1 + 2 < s),
          2 * a - 3 * b ≤ f i + f ⟨i.1 + 1, Nat.lt_of_succ_lt hi⟩) →
        2 * b ≤ f ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩ →
        (pathGraph s).IsMultiDpColorable f (fun _ ↦ b) :=
  fun {s _a _b} hs hab f hf_val hf_sum hf_tail ↦
    (isMultiDpColorable_path_3_4_and_tail_two s).2 hs hab f hf_val hf_sum hf_tail

end Papers.arxiv_2201_12028
