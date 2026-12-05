module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raffaella Mulas, Jiaxi Nie, "On Tur\'an
   numbers for disconnected hypergraphs", arXiv:2207.10052, https://arxiv.org/abs/2207.10052,
   DOI: https://doi.org/10.1007/s10474-023-01340-8. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_10052.Raney

import Mathlib.Data.Fintype.BigOperators

/-!
# Sidorenko's Cyclic Raney Edge Counts and Dual Turán Upper Bounds

This module proves the exact periodic edge count, balanced edge upper bound, and the two
Sidorenko-type hypergraph upper bounds cited in Raffaella Mulas and Jiaxi Nie, *On Turán numbers
for disconnected hypergraphs* (`arXiv:2207.10052v2`, `Turan.tex`,
Section 5, lines 378 and 399–405) using the cyclic Raney hypergraph from
`Papers.arxiv_2207_10052.Raney`, directly under standard Lean axioms.

## Main declarations

- **Exact periodic and balanced edge counts**:
  `Papers.arxiv_2207_10052.compositions`,
  `Papers.arxiv_2207_10052.compositions_def`,
  `Papers.arxiv_2207_10052.mem_compositions_iff`,
  `Papers.arxiv_2207_10052.raneyCompositions`,
  `Papers.arxiv_2207_10052.raneyCompositions_def`,
  `Papers.arxiv_2207_10052.mem_raneyCompositions_iff`,
  `Papers.arxiv_2207_10052.sum_compositions_prod_choose_eq`,
  `Papers.arxiv_2207_10052.card_edges_cyclicRaneyHypergraph_eq_sum`,
  `Papers.arxiv_2207_10052.sum_raneyCompositions_shift_eq`,
  `Papers.arxiv_2207_10052.card_edges_cyclicRaneyHypergraph_periodic`,
  `Papers.arxiv_2207_10052.balancedPart`,
  `Papers.arxiv_2207_10052.balancedPart_def`,
  `Papers.arxiv_2207_10052.balancedPart_apply`,
  `Papers.arxiv_2207_10052.card_filter_balancedPart_le`,
  `Papers.arxiv_2207_10052.two_le_card_filter_balancedPart`,
  `Papers.arxiv_2207_10052.mul_card_edges_cyclicRaneyHypergraph_balanced_le`,
  `Papers.arxiv_2207_10052.card_edges_cyclicRaneyHypergraph_balanced_le`.
- **Exported Sidorenko bounds**:
  `Papers.arxiv_2207_10052.dualTuranComp_one_le_mul_choose`,
  `Papers.arxiv_2207_10052.div_pow_sub_one_le_sq_div_sq`,
  `Papers.arxiv_2207_10052.exists_isConnected_indepNum_eq_eventually_card_le`,
  `Papers.arxiv_2207_10052.exists_isConnected_indepNum_eq_eventually_card_le_sq`.

## Source correspondence

All references below correspond to `Turan.tex`
(`arXiv:2207.10052v2`):

- Section 5 (, Case 2 of ,
  line 378): `dualTuranComp_one_le_mul_choose`.
- Section 5 (, `\eqref{equation:general}`, lines 399–405):
  `div_pow_sub_one_le_sq_div_sq`, `exists_isConnected_indepNum_eq_eventually_card_le`,
  `exists_isConnected_indepNum_eq_eventually_card_le_sq`.

## Formalization Notes

None.
-/

public section

open Finset Filter TauCeti TauCeti.UniformHypergraph

namespace Papers.arxiv_2207_10052

/-! ### Exact Edge Counts, Vandermonde Counting, and Balanced Partitions -/

section EdgeCounting

private lemma fin_add_right_injective {N : ℕ} (k : Fin N) :
    Function.Injective (fun t : Fin N ↦ k + t) := by
  intro t₁ t₂ hEq
  have hval := congrArg Fin.val hEq
  rw [Fin.val_add_eq_ite, Fin.val_add_eq_ite] at hval
  apply Fin.ext
  split_ifs at hval <;> omega

private lemma fin_add_sub_cancel {N : ℕ} (k j : Fin N) : k + (j - k) = j := by
  apply Fin.ext
  have hsub := Fin.coe_int_sub_eq_ite j k
  have hadd := Fin.coe_int_add_eq_ite k (j - k)
  split_ifs at hsub hadd <;> omega

private lemma fin_sub_add_cancel {N : ℕ} (k t : Fin N) : (k + t) - k = t := by
  apply Fin.ext
  have hadd := Fin.coe_int_add_eq_ite k t
  have hsub := Fin.coe_int_sub_eq_ite (k + t) k
  split_ifs at hadd hsub <;> omega

private lemma fin_castLE_add_injective {r l : ℕ} (hl : r - 1 ≤ l) (i : Fin l) :
    Function.Injective (fun j : Fin (r - 1) ↦ i + Fin.castLE hl j) := by
  intro j₁ j₂ hEq
  have hval : ((i + Fin.castLE hl j₁ : Fin l) : ℤ) = ((i + Fin.castLE hl j₂ : Fin l) : ℤ) :=
    congrArg (fun x : Fin l ↦ (x : ℤ)) hEq
  have h1 := Fin.coe_int_add_eq_ite i (Fin.castLE hl j₁)
  have h2 := Fin.coe_int_add_eq_ite i (Fin.castLE hl j₂)
  apply Fin.ext
  have hj₁ := j₁.2; have hj₂ := j₂.2
  simp only [Fin.val_castLE] at h1 h2
  split_ifs at h1 h2 <;> omega

private lemma eq_add_castLE_of_sub_val_lt {r l : ℕ} (hl : r - 1 ≤ l) {x i : Fin l}
    (hx : (x - i).val < r - 1) :
    x = i + Fin.castLE hl ⟨(x - i).val, hx⟩ := by
  apply Fin.ext
  have hs := Fin.coe_int_sub_eq_ite x i
  have ha := Fin.coe_int_add_eq_ite i (Fin.castLE hl ⟨(x - i).val, hx⟩)
  simp only [Fin.val_castLE] at ha
  split_ifs at hs ha <;> omega

private lemma fin_add_castLE_sub_cancel {r l : ℕ} (hl : r - 1 ≤ l) (i : Fin l) (j : Fin (r - 1)) :
    (i + Fin.castLE hl j) - i = Fin.castLE hl j := by
  apply Fin.ext
  have ha := Fin.coe_int_add_eq_ite i (Fin.castLE hl j)
  have hs := Fin.coe_int_sub_eq_ite (i + Fin.castLE hl j) i
  simp only [Fin.val_castLE] at ha hs ⊢
  split_ifs at ha hs <;> omega

/-- Finset of all compositions `d : Fin m → ℕ` summing to `r`. -/
def compositions (m r : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ : Fin m ↦ range (r + 1)).filter fun v ↦ ∑ j, v j = r

/-- Definitional unfolding of `Papers.arxiv_2207_10052.compositions`. -/
lemma compositions_def (m r : ℕ) :
    compositions m r =
      (Fintype.piFinset fun _ : Fin m ↦ range (r + 1)).filter fun v ↦ ∑ j, v j = r := by
  rfl

/-- Membership characterization for `compositions m r`. -/
@[simp, grind =]
theorem mem_compositions_iff {m r : ℕ} {v : Fin m → ℕ} :
    v ∈ compositions m r ↔ ∑ j, v j = r := by
  rw [compositions_def, mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun hv ↦ ⟨fun j ↦ mem_range.mpr ?_, hv⟩⟩
  have hle : v j ≤ ∑ j', v j' := single_le_sum (f := v) (fun _ _ ↦ Nat.zero_le _) (mem_univ j)
  omega

/-- Finset of all Raney compositions `d : Fin (r - 1) → ℕ` of `r`. -/
def raneyCompositions (r : ℕ) : Finset (Fin (r - 1) → ℕ) :=
  (compositions (r - 1) r).filter (IsRaneyComposition r)

/-- Definitional unfolding of `Papers.arxiv_2207_10052.raneyCompositions`. -/
lemma raneyCompositions_def (r : ℕ) :
    raneyCompositions r = (compositions (r - 1) r).filter (IsRaneyComposition r) := by
  rfl

/-- Membership characterization for `raneyCompositions r`. -/
@[simp, grind =]
theorem mem_raneyCompositions_iff {r : ℕ} {d : Fin (r - 1) → ℕ} :
    d ∈ raneyCompositions r ↔ IsRaneyComposition r d := by
  rw [raneyCompositions_def, mem_filter, mem_compositions_iff]
  exact ⟨fun h ↦ h.2, fun hd ↦ ⟨hd.sum_eq, hd⟩⟩

private lemma card_filter_biUnion_powersetCard_eq {α : Type*} [DecidableEq α] {m r : ℕ}
    (A : Fin m → Finset α)
    (hdisj : ((univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint A)
    {d : Fin m → ℕ} (hd : ∑ j, d j = r) :
    #(Finset.filter (fun e ↦ (fun j ↦ #(e ∩ A j)) = d)
        (((univ : Finset (Fin m)).biUnion A).powersetCard r)) =
      ∏ j : Fin m, (#(A j)).choose (d j) := by
  let T := Finset.filter (fun e ↦ (fun j ↦ #(e ∩ A j)) = d)
    (((univ : Finset (Fin m)).biUnion A).powersetCard r)
  let P := Fintype.piFinset fun j : Fin m ↦ (A j).powersetCard (d j)
  have hinter_eq : ∀ (S : Fin m → Finset α), (∀ j, S j ⊆ A j) → ∀ j₀ : Fin m,
      (univ.biUnion S) ∩ A j₀ = S j₀ := fun S hS j₀ ↦ by
    ext x; simp only [mem_inter, mem_biUnion, mem_univ, true_and]
    refine ⟨?_, fun hx ↦ ⟨⟨j₀, hx⟩, hS j₀ hx⟩⟩
    rintro ⟨⟨j, hxj⟩, hxA⟩
    by_cases hj : j = j₀
    · exact hj ▸ hxj
    · exact (disjoint_left.mp (hdisj (mem_univ j) (mem_univ j₀) hj) (hS j hxj) hxA).elim
  have hbij : #P = #T := by
    refine card_bij (fun S _ ↦ (univ : Finset (Fin m)).biUnion S) ?_ ?_ ?_
    · intro S hS
      have hS_mem := Fintype.mem_piFinset.mp hS
      have hsub : ∀ j : Fin m, S j ⊆ A j := fun j ↦ (mem_powersetCard.mp (hS_mem j)).1
      have hcard : ∀ j : Fin m, #(S j) = d j := fun j ↦ (mem_powersetCard.mp (hS_mem j)).2
      have hdisj_S : ((univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint S :=
        fun j₁ _ j₂ _ hne ↦
          (hdisj (mem_univ j₁) (mem_univ j₂) hne).mono (hsub j₁) (hsub j₂)
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨biUnion_subset.mpr fun j _ ↦
        (hsub j).trans (subset_biUnion_of_mem A (mem_univ j)), ?_⟩, ?_⟩
      · rw [card_biUnion hdisj_S, sum_congr rfl fun j _ ↦ hcard j, hd]
      · funext j₀; rw [hinter_eq S hsub j₀, hcard j₀]
    · intro S₁ hS₁ S₂ hS₂ hEq
      have hS₁_sub : ∀ j : Fin m, S₁ j ⊆ A j :=
        fun j ↦ (mem_powersetCard.mp (Fintype.mem_piFinset.mp hS₁ j)).1
      have hS₂_sub : ∀ j : Fin m, S₂ j ⊆ A j :=
        fun j ↦ (mem_powersetCard.mp (Fintype.mem_piFinset.mp hS₂ j)).1
      funext j₀; rw [← hinter_eq S₁ hS₁_sub j₀, ← hinter_eq S₂ hS₂_sub j₀, hEq]
    · intro e he
      rcases mem_filter.mp he with ⟨he_pow, hprof⟩
      rcases mem_powersetCard.mp he_pow with ⟨he_sub, _⟩
      let S : Fin m → Finset α := fun j ↦ e ∩ A j
      refine ⟨S, Fintype.mem_piFinset.mpr fun j ↦ mem_powersetCard.mpr
        ⟨inter_subset_right, congrFun hprof j⟩, ?_⟩
      ext x; simp only [S, mem_biUnion, mem_univ, true_and, mem_inter]
      exact ⟨fun ⟨_, hxe, _⟩ ↦ hxe,
        fun hxe ↦ let ⟨j, _, hxA⟩ := mem_biUnion.mp (he_sub hxe); ⟨j, hxe, hxA⟩⟩
  rw [← hbij]
  simp only [P, Fintype.card_piFinset, card_powersetCard]

/-- **Multi-part Vandermonde identity:** for any `b : Fin m → ℕ`,
`∑ v ∈ compositions m r, ∏ j, (b j).choose (v j) = (∑ j, b j).choose r`. -/
theorem sum_compositions_prod_choose_eq (m r : ℕ) (b : Fin m → ℕ) :
    ∑ v ∈ compositions m r, ∏ j : Fin m, (b j).choose (v j) = (∑ j : Fin m, b j).choose r := by
  let α := Σ j : Fin m, Fin (b j)
  let A : Fin m → Finset α := fun j ↦ univ.filter fun x : α ↦ x.1 = j
  have hdisj : ((univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint A :=
    fun j₁ _ j₂ _ hne ↦ disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)
  have hunion : (univ : Finset (Fin m)).biUnion A = univ := by
    ext x; simp only [A, mem_biUnion, mem_univ, true_and, mem_filter, iff_true]; exact ⟨x.1, rfl⟩
  have hA_card : ∀ j : Fin m, #(A j) = b j := fun j ↦ by
    have heq : ↥(A j) ≃ Fin (b j) :=
      { toFun := fun x ↦ Fin.cast (by rw [(mem_filter.mp x.2).2]) x.1.2
        invFun := fun y ↦ ⟨⟨j, y⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
        left_inv := fun ⟨⟨j₁, y₁⟩, hx⟩ ↦ by
          have hj1 : j₁ = j := (mem_filter.mp hx).2
          subst hj1; rfl
        right_inv := fun _ ↦ rfl }
    simpa [Fintype.card_coe] using Fintype.card_congr heq
  have hRHS : #((univ : Finset α).powersetCard r) = (∑ j : Fin m, b j).choose r := by
    rw [card_powersetCard, card_univ]; simp [α]
  rw [← hRHS, ← hunion]
  have hpart := card_eq_sum_card_fiberwise
    (s := ((univ : Finset (Fin m)).biUnion A).powersetCard r)
    (t := compositions m r)
    (f := fun e ↦ (fun j ↦ #(e ∩ A j)))
    (fun e he ↦ by
      simp only [mem_coe, mem_compositions_iff]
      have he_sub : e ⊆ (univ : Finset (Fin m)).biUnion A := (mem_powersetCard.mp he).1
      have hdisj_e : ((univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint (fun j ↦ e ∩ A j) :=
        fun j₁ _ j₂ _ hne ↦
          (hdisj (mem_univ j₁) (mem_univ j₂) hne).mono inter_subset_right inter_subset_right
      have he_eq : e = (univ : Finset (Fin m)).biUnion (fun j ↦ e ∩ A j) := by
        ext x; simp only [mem_biUnion, mem_univ, true_and, mem_inter]
        exact ⟨fun hx ↦ let ⟨j, _, hj⟩ := mem_biUnion.mp (he_sub hx); ⟨j, hx, hj⟩,
          fun ⟨_, hx, _⟩ ↦ hx⟩
      calc
        ∑ j : Fin m, #(e ∩ A j) = #((univ : Finset (Fin m)).biUnion fun j ↦ e ∩ A j) :=
          (card_biUnion hdisj_e).symm
        _ = #e := congrArg Finset.card he_eq.symm
        _ = r := (mem_powersetCard.mp he).2)
  rw [hpart]
  refine sum_congr rfl fun v hv ↦ ?_
  rw [card_filter_biUnion_powersetCard_eq A hdisj (mem_compositions_iff.mp hv)]
  exact prod_congr rfl fun j _ ↦ by rw [hA_card j]

/-- **General edge-count formula** for `cyclicRaneyHypergraph r l hl part` (`3 ≤ r`, `r - 1 ≤ l`):
summing over all shifts `i : Fin l` and all Raney compositions `d ∈ raneyCompositions r` of the
product of fiber binomial coefficients. -/
theorem card_edges_cyclicRaneyHypergraph_eq_sum {n r l : ℕ} (hr : 3 ≤ r) (hl : r - 1 ≤ l)
    (part : Fin n → Fin l) :
    #(cyclicRaneyHypergraph r l hl part).edges =
      ∑ i : Fin l, ∑ d ∈ raneyCompositions r,
        ∏ j : Fin (r - 1), (#(univ.filter fun v ↦ part v = i + Fin.castLE hl j)).choose (d j) := by
  let G := cyclicRaneyHypergraph r l hl part
  let Ei : Fin l → Finset (Finset (Fin n)) := fun i ↦
    G.edges.filter fun e ↦ (∀ v ∈ e, (part v - i).val < r - 1) ∧
      IsRaneyComposition r (raneyFiberProfile hl part e i)
  have hpart_G : G.edges = (univ : Finset (Fin l)).biUnion Ei := by
    ext e; simp only [Ei, mem_biUnion, mem_univ, true_and, mem_filter]
    exact ⟨fun he ↦ let ⟨_, i, hvi, hdi⟩ := mem_edges_cyclicRaneyHypergraph_iff.mp he
        ⟨i, he, hvi, hdi⟩,
      fun ⟨_, he, _, _⟩ ↦ he⟩
  have hdisj_G : ((univ : Finset (Fin l)) : Set (Fin l)).PairwiseDisjoint Ei :=
    fun i₁ _ i₂ _ hne ↦ disjoint_left.mpr fun e he₁ he₂ ↦ hne (by
      rcases mem_filter.mp he₁ with ⟨heG, hv₁, hd₁⟩
      rcases mem_filter.mp he₂ with ⟨_, hv₂, hd₂⟩
      exact shift_eq_of_isRaneyComposition hr hl (G.edge_card e heG) hv₁ hd₁ hv₂ hd₂)
  rw [hpart_G, card_biUnion hdisj_G]
  refine sum_congr rfl fun i _ ↦ ?_
  let A : Fin (r - 1) → Finset (Fin n) := fun j ↦
    univ.filter fun v ↦ part v = i + Fin.castLE hl j
  have hdisj_A : ((univ : Finset (Fin (r - 1))) : Set (Fin (r - 1))).PairwiseDisjoint A :=
    fun j₁ _ j₂ _ hne ↦ disjoint_filter.mpr fun _ _ h1 h2 ↦
      hne (fin_castLE_add_injective hl i (h1.symm.trans h2))
  have hEi_eq : Ei i = Finset.filter (fun e ↦ IsRaneyComposition r (raneyFiberProfile hl part e i))
      (((univ : Finset (Fin (r - 1))).biUnion A).powersetCard r) := by
    ext e
    simp only [Ei, G, mem_filter, mem_edges_cyclicRaneyHypergraph_iff, mem_powersetCard]
    constructor
    · rintro ⟨⟨her, _⟩, hvi, hdi⟩
      refine ⟨⟨fun v hv ↦ mem_biUnion.mpr ⟨⟨(part v - i).val, hvi v hv⟩, mem_univ _,
        mem_filter.mpr ⟨mem_univ _, eq_add_castLE_of_sub_val_lt hl (hvi v hv)⟩⟩, her⟩, hdi⟩
    · rintro ⟨⟨heA, her⟩, hdi⟩
      have hvi : ∀ v ∈ e, (part v - i).val < r - 1 := fun v hv ↦ by
        rcases mem_biUnion.mp (heA hv) with ⟨j, _, hvj⟩
        rw [(mem_filter.mp hvj).2, fin_add_castLE_sub_cancel hl i j, Fin.val_castLE]
        exact j.2
      exact ⟨⟨her, i, hvi, hdi⟩, hvi, hdi⟩
  rw [hEi_eq]
  have hfiber_part := card_eq_sum_card_fiberwise
    (s := Finset.filter (fun e ↦ IsRaneyComposition r (raneyFiberProfile hl part e i))
      (((univ : Finset (Fin (r - 1))).biUnion A).powersetCard r))
    (t := raneyCompositions r)
    (f := fun e ↦ raneyFiberProfile hl part e i)
    (fun e he ↦ mem_raneyCompositions_iff.mpr (mem_filter.mp he).2)
  rw [hfiber_part]
  refine sum_congr rfl fun d hd ↦ ?_
  have hd_raney : IsRaneyComposition r d := mem_raneyCompositions_iff.mp hd
  have hfilt_eq : Finset.filter (fun e ↦ raneyFiberProfile hl part e i = d)
      (Finset.filter (fun e ↦ IsRaneyComposition r (raneyFiberProfile hl part e i))
        (((univ : Finset (Fin (r - 1))).biUnion A).powersetCard r)) =
      Finset.filter (fun e ↦ (fun j ↦ #(e ∩ A j)) = d)
        (((univ : Finset (Fin (r - 1))).biUnion A).powersetCard r) := by
    ext e; simp only [mem_filter]
    have hprof_eq : (fun j ↦ #(e ∩ A j)) = raneyFiberProfile hl part e i := by
      funext j; rw [raneyFiberProfile_def]; congr 1; ext v; simp [A]
    rw [hprof_eq]
    exact ⟨fun ⟨⟨he, _⟩, rfl⟩ ↦ ⟨he, rfl⟩, fun ⟨he, rfl⟩ ↦ ⟨⟨he, hd_raney⟩, rfl⟩⟩
  rw [hfilt_eq]
  exact card_filter_biUnion_powersetCard_eq A hdisj_A hd_raney.sum_eq

/-- **Cyclic Raney shift-sum identity:** for `2 ≤ r` and any `F : (Fin (r - 1) → ℕ) → ℕ`,
`∑ t : Fin (r - 1), ∑ d ∈ raneyCompositions r, F (fun u ↦ d (u - t)) =
  ∑ v ∈ compositions (r - 1) r, F v`. -/
theorem sum_raneyCompositions_shift_eq {r : ℕ} (hr : 2 ≤ r) (F : (Fin (r - 1) → ℕ) → ℕ) :
    ∑ t : Fin (r - 1), ∑ d ∈ raneyCompositions r, F (fun u ↦ d (u - t)) =
      ∑ v ∈ compositions (r - 1) r, F v := by
  rw [← sum_product']
  refine sum_bij (fun td _ ↦ (fun u ↦ td.2 (u - td.1))) ?_ ?_ ?_ fun _ _ ↦ rfl
  · rintro ⟨t, d⟩ htd
    have hd : IsRaneyComposition r d := mem_raneyCompositions_iff.mp (mem_product.mp htd).2
    rw [mem_compositions_iff]
    have hbij : ∑ u : Fin (r - 1), d (u - t) = ∑ j : Fin (r - 1), d j :=
      Fintype.sum_bijective (fun u ↦ u - t)
        ⟨fun u₁ u₂ h ↦ by
          have := congrArg (fun x ↦ t + x) h
          rwa [fin_add_sub_cancel, fin_add_sub_cancel] at this,
         fun j ↦ ⟨t + j, fin_sub_add_cancel t j⟩⟩ _ _ fun _ ↦ rfl
    exact hbij.trans hd.sum_eq
  · rintro ⟨t₁, d₁⟩ h₁ ⟨t₂, d₂⟩ h₂ hEq
    have hd₁ : IsRaneyComposition r d₁ := mem_raneyCompositions_iff.mp (mem_product.mp h₁).2
    have hd₂ : IsRaneyComposition r d₂ := mem_raneyCompositions_iff.mp (mem_product.mp h₂).2
    let v : Fin (r - 1) → ℕ := fun u ↦ d₁ (u - t₁)
    have hv_sum : ∑ u : Fin (r - 1), v u = r := by
      have hbij : ∑ u : Fin (r - 1), d₁ (u - t₁) = ∑ j : Fin (r - 1), d₁ j :=
        Fintype.sum_bijective (fun u ↦ u - t₁)
          ⟨fun u₁ u₂ h ↦ by
            have := congrArg (fun x ↦ t₁ + x) h
            rwa [fin_add_sub_cancel, fin_add_sub_cancel] at this,
           fun j ↦ ⟨t₁ + j, fin_sub_add_cancel t₁ j⟩⟩ _ _ fun _ ↦ rfl
      exact hbij.trans hd₁.sum_eq
    have hv₁ : (fun j ↦ v (t₁ + j)) = d₁ := by funext j; dsimp only [v]; rw [fin_sub_add_cancel]
    have hv₂ : (fun j ↦ v (t₂ + j)) = d₂ := by
      funext j
      change d₁ ((t₂ + j) - t₁) = d₂ j
      have hcongr := congrFun hEq (t₂ + j)
      dsimp only at hcongr
      rw [hcongr, fin_sub_add_cancel]
    obtain ⟨t₀, _, ht₀_uniq⟩ := existsUnique_shift_isRaneyComposition hr hv_sum
    have ht₁_eq : t₁ = t₀ := ht₀_uniq t₁ (by dsimp only; rwa [hv₁])
    have ht₂_eq : t₂ = t₀ := ht₀_uniq t₂ (by dsimp only; rwa [hv₂])
    have ht_eq : t₁ = t₂ := ht₁_eq.trans ht₂_eq.symm
    subst ht_eq
    congr 1
    exact hv₁.symm.trans hv₂
  · intro v hv
    obtain ⟨t, ht, _⟩ := existsUnique_shift_isRaneyComposition hr (mem_compositions_iff.mp hv)
    refine ⟨⟨t, fun j ↦ v (t + j)⟩, mem_product.mpr ⟨mem_univ _, mem_raneyCompositions_iff.mpr ht⟩,
      ?_⟩
    funext u; dsimp only; rw [fin_add_sub_cancel]

/-- **Exact edge count for `(r - 1)`-periodic partitions:** when `l = (r - 1) * k` (`3 ≤ r`,
`r - 1 ≤ (r - 1) * k`) and the fiber sizes `partSize` of `part : Fin n → Fin ((r - 1) * k)` are
periodic modulo `r - 1` with period sum `q`,
`#(cyclicRaneyHypergraph ...).edges = k * q.choose r`. -/
theorem card_edges_cyclicRaneyHypergraph_periodic {n r k q : ℕ} (hr : 3 ≤ r)
    (hl : r - 1 ≤ (r - 1) * k) {part : Fin n → Fin ((r - 1) * k)}
    {partSize : Fin ((r - 1) * k) → ℕ}
    (hfiber : ∀ i, #(univ.filter fun v ↦ part v = i) = partSize i)
    (hper : ∀ i₁ i₂ : Fin ((r - 1) * k), i₁.1 % (r - 1) = i₂.1 % (r - 1) →
      partSize i₁ = partSize i₂)
    (hq : ∑ j : Fin (r - 1), partSize (Fin.castLE hl j) = q) :
    #(cyclicRaneyHypergraph r ((r - 1) * k) hl part).edges = k * q.choose r := by
  rw [card_edges_cyclicRaneyHypergraph_eq_sum hr hl part]
  simp_rw [hfiber]
  let b : Fin (r - 1) → ℕ := fun u ↦ partSize (Fin.castLE hl u)
  let eFin : Fin k × Fin (r - 1) ≃ Fin ((r - 1) * k) :=
    { toFun := fun ⟨c, t⟩ ↦ ⟨c.1 * (r - 1) + t.1, by
        have h1 : (c.1 + 1) * (r - 1) ≤ k * (r - 1) := Nat.mul_le_mul_right _ c.2
        have ht : t.1 < r - 1 := t.2
        rw [Nat.add_mul, Nat.one_mul, mul_comm k (r - 1)] at h1; omega⟩
      invFun := fun i ↦
        ⟨⟨i.1 / (r - 1), Nat.div_lt_of_lt_mul i.2⟩,
          ⟨i.1 % (r - 1), Nat.mod_lt _ (by omega)⟩⟩
      left_inv := fun ⟨c, t⟩ ↦ by
        ext
        · change (c.1 * (r - 1) + t.1) / (r - 1) = c.1
          rw [mul_comm c.1 (r - 1), Nat.mul_add_div (by omega), Nat.div_eq_of_lt t.2, add_zero]
        · change (c.1 * (r - 1) + t.1) % (r - 1) = t.1
          rw [mul_comm c.1 (r - 1), Nat.mul_add_mod, Nat.mod_eq_of_lt t.2]
      right_inv := fun i ↦ Fin.ext (by
        change (i.1 / (r - 1)) * (r - 1) + i.1 % (r - 1) = i.1
        rw [mul_comm (i.1 / (r - 1)) (r - 1), Nat.div_add_mod]) }
  rw [← Fintype.sum_equiv eFin
    (fun ct ↦ ∑ d ∈ raneyCompositions r,
      ∏ j : Fin (r - 1), (partSize (eFin ct + Fin.castLE hl j)).choose (d j))
    (fun i ↦ ∑ d ∈ raneyCompositions r,
      ∏ j : Fin (r - 1), (partSize (i + Fin.castLE hl j)).choose (d j))
    (fun _ ↦ rfl)]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ c : Fin k, ∑ t : Fin (r - 1), ∑ d ∈ raneyCompositions r,
      ∏ j : Fin (r - 1), (partSize (eFin (c, t) + Fin.castLE hl j)).choose (d j) = q.choose r := by
    intro c
    have hper_prod : ∀ t : Fin (r - 1), ∀ d : Fin (r - 1) → ℕ,
        ∏ j : Fin (r - 1), (partSize (eFin (c, t) + Fin.castLE hl j)).choose (d j) =
          ∏ u : Fin (r - 1), (b u).choose (d (u - t)) := by
      intro t d
      have hterm : ∀ j : Fin (r - 1),
          partSize (eFin (c, t) + Fin.castLE hl j) = b (t + j) := fun j ↦ by
        apply hper
        rw [Fin.val_castLE, Fin.val_add, Fin.val_castLE, Fin.val_add]
        have heFin : (eFin (c, t)).1 = c.1 * (r - 1) + t.1 := rfl
        rw [heFin, Nat.mod_mod_of_dvd _ ⟨k, rfl⟩, Nat.mod_mod,
          add_assoc, mul_comm c.1 (r - 1), Nat.mul_add_mod]
      simp_rw [hterm]
      exact Fintype.prod_bijective (fun j ↦ t + j)
        ⟨fin_add_right_injective t, fun u ↦ ⟨u - t, fin_add_sub_cancel t u⟩⟩ _ _ fun j ↦ by
        rw [fin_sub_add_cancel]
    have hsum_rw : ∑ t : Fin (r - 1), ∑ d ∈ raneyCompositions r,
        ∏ j : Fin (r - 1), (partSize (eFin (c, t) + Fin.castLE hl j)).choose (d j) =
        ∑ t : Fin (r - 1), ∑ d ∈ raneyCompositions r,
          ∏ u : Fin (r - 1), (b u).choose (d (u - t)) :=
      sum_congr rfl fun t _ ↦ sum_congr rfl fun d _ ↦ hper_prod t d
    rw [hsum_rw, sum_raneyCompositions_shift_eq (by omega)
        (fun v ↦ ∏ u : Fin (r - 1), (b u).choose (v u)),
      sum_compositions_prod_choose_eq, hq]
  simp_rw [hinner, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

/-- Balanced modulo-`l` partition `v ↦ ⟨v.1 % l, ...⟩` on `Fin n`. -/
def balancedPart (n l : ℕ) (hl : 0 < l) : Fin n → Fin l :=
  fun v ↦ ⟨v.1 % l, Nat.mod_lt v.1 hl⟩

/-- Definitional unfolding of `Papers.arxiv_2207_10052.balancedPart`. -/
lemma balancedPart_def (n l : ℕ) (hl : 0 < l) :
    balancedPart n l hl = fun v ↦ ⟨v.1 % l, Nat.mod_lt v.1 hl⟩ := by
  rfl

/-- Evaluation of `balancedPart n l hl v`. -/
@[simp, grind =]
theorem balancedPart_apply (n l : ℕ) (hl : 0 < l) (v : Fin n) :
    balancedPart n l hl v = ⟨v.1 % l, Nat.mod_lt v.1 hl⟩ := by
  rfl

/-- Every fiber of `balancedPart n l hl` has cardinality at most `n / l + 1`. -/
theorem card_filter_balancedPart_le (n l : ℕ) (hl : 0 < l) (i : Fin l) :
    #(univ.filter fun v : Fin n ↦ balancedPart n l hl v = i) ≤ n / l + 1 := by
  let S := univ.filter fun v : Fin n ↦ balancedPart n l hl v = i
  have hinj : Set.InjOn (fun v : Fin n ↦ v.1 / l) S := by
    intro v₁ hv₁ v₂ hv₂ hEq
    dsimp only at hEq
    have hm₁ : v₁.1 % l = i.1 := congrArg Fin.val (mem_filter.mp hv₁).2
    have hm₂ : v₂.1 % l = i.1 := congrArg Fin.val (mem_filter.mp hv₂).2
    apply Fin.ext
    rw [← Nat.div_add_mod v₁.1 l, ← Nat.div_add_mod v₂.1 l, hEq, hm₁, hm₂]
  have himg : S.image (fun v : Fin n ↦ v.1 / l) ⊆ range (n / l + 1) := by
    intro q hq; rcases mem_image.mp hq with ⟨v, _, rfl⟩
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right v.2.le))
  calc
    #S = #(S.image (fun v : Fin n ↦ v.1 / l)) := (card_image_of_injOn hinj).symm
    _ ≤ #(range (n / l + 1)) := card_le_card himg
    _ = n / l + 1 := card_range _

/-- When `2 * l ≤ n`, every fiber of `balancedPart n l hl` has cardinality at least `2`. -/
theorem two_le_card_filter_balancedPart {n l : ℕ} (hl : 0 < l) (hn : 2 * l ≤ n) (i : Fin l) :
    2 ≤ #(univ.filter fun v : Fin n ↦ balancedPart n l hl v = i) := by
  let v₁ : Fin n := ⟨i.1, by have := i.2; omega⟩
  let v₂ : Fin n := ⟨i.1 + l, by have := i.2; omega⟩
  have hv₁₂ : v₁ ≠ v₂ := fun hEq ↦ by
    have := congrArg Fin.val hEq; dsimp only [v₁, v₂] at this; omega
  have hv₁_mem : v₁ ∈ univ.filter fun v : Fin n ↦ balancedPart n l hl v = i :=
    mem_filter.mpr ⟨mem_univ _, Fin.ext (by simp [v₁, Nat.mod_eq_of_lt i.2])⟩
  have hv₂_mem : v₂ ∈ univ.filter fun v : Fin n ↦ balancedPart n l hl v = i :=
    mem_filter.mpr ⟨mem_univ _, Fin.ext (by
      simp only [balancedPart_apply, v₂]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.2])⟩
  calc
    2 = #({v₁, v₂} : Finset (Fin n)) := (card_pair hv₁₂).symm
    _ ≤ #(univ.filter fun v : Fin n ↦ balancedPart n l hl v = i) :=
        card_le_card (insert_subset hv₁_mem (singleton_subset_iff.mpr hv₂_mem))

/-- **Multiplicative balanced edge upper bound:** for `3 ≤ r`, `r - 1 ≤ l`, and any `n`,
`(r - 1) * #(cyclicRaneyHypergraph r l hl (balancedPart n l _)).edges ≤
  l * ((r - 1) * (n / l + 1)).choose r`. -/
theorem mul_card_edges_cyclicRaneyHypergraph_balanced_le {n r l : ℕ} (hr : 3 ≤ r)
    (hl : r - 1 ≤ l) :
    (r - 1) * #(cyclicRaneyHypergraph r l hl (balancedPart n l (by omega))).edges ≤
      l * ((r - 1) * (n / l + 1)).choose r := by
  let hl_pos : 0 < l := by omega
  let b := n / l + 1
  let B : ℕ := ∑ d ∈ raneyCompositions r, ∏ _j : Fin (r - 1), b.choose (d _j)
  have hB_mul : (r - 1) * B = ((r - 1) * b).choose r := by
    have hconst : (r - 1) * B = ∑ t : Fin (r - 1), ∑ d ∈ raneyCompositions r,
        ∏ u : Fin (r - 1), b.choose (d (u - t)) := by
      have hterm : ∀ t : Fin (r - 1), ∑ d ∈ raneyCompositions r,
          ∏ u : Fin (r - 1), b.choose (d (u - t)) = B := fun t ↦
        sum_congr rfl fun d _ ↦ Fintype.prod_bijective (fun u ↦ u - t)
          ⟨fun u₁ u₂ h ↦ by
            have := congrArg (fun x ↦ t + x) h
            rwa [fin_add_sub_cancel, fin_add_sub_cancel] at this,
           fun j ↦ ⟨t + j, fin_sub_add_cancel t j⟩⟩ _ _ fun _ ↦ rfl
      simp_rw [hterm, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    rw [hconst,
      sum_raneyCompositions_shift_eq (by omega) (fun v ↦ ∏ u : Fin (r - 1), b.choose (v u)),
      sum_compositions_prod_choose_eq, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have hle_B : #(cyclicRaneyHypergraph r l hl (balancedPart n l hl_pos)).edges ≤ l * B := by
    rw [card_edges_cyclicRaneyHypergraph_eq_sum hr hl (balancedPart n l hl_pos)]
    calc
      ∑ i : Fin l, ∑ d ∈ raneyCompositions r,
          ∏ j : Fin (r - 1), (#(univ.filter fun v ↦
            balancedPart n l hl_pos v = i + Fin.castLE hl j)).choose (d j)
        ≤ ∑ _i : Fin l, B := sum_le_sum fun i _ ↦ sum_le_sum fun d _ ↦ Finset.prod_le_prod
            (fun j _ ↦ Nat.choose_le_choose (d j) (card_filter_balancedPart_le n l hl_pos _))
      _ = l * B := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  calc
    (r - 1) * #(cyclicRaneyHypergraph r l hl (balancedPart n l hl_pos)).edges
      ≤ (r - 1) * (l * B) := Nat.mul_le_mul_left _ hle_B
    _ = l * ((r - 1) * B) := by ring
    _ = l * ((r - 1) * b).choose r := by rw [hB_mul]

/-- **Balanced edge upper bound (natural-division form):** for `3 ≤ r` and `r - 1 ≤ l`,
`#(cyclicRaneyHypergraph r l hl (balancedPart n l _)).edges ≤
  l * ((r - 1) * (n / l + 1)).choose r / (r - 1)`. -/
theorem card_edges_cyclicRaneyHypergraph_balanced_le {n r l : ℕ} (hr : 3 ≤ r) (hl : r - 1 ≤ l) :
    #(cyclicRaneyHypergraph r l hl (balancedPart n l (by omega))).edges ≤
      l * ((r - 1) * (n / l + 1)).choose r / (r - 1) := by
  rw [Nat.le_div_iff_mul_le (by omega), mul_comm]
  exact mul_card_edges_cyclicRaneyHypergraph_balanced_le hr hl

end EdgeCounting

/-! ### Main Sidorenko-Type Dual Turán and Asymptotic Connected Bounds -/

section MainBounds

private lemma le_choose_of_one_le_of_lt {m j : ℕ} (hj1 : 1 ≤ j) (hjm : j < m) :
    m ≤ m.choose j := by
  induction m generalizing j with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hj1 with rfl | hjgt
    · simp
    · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hjm) with rfl | hjlt
      · simp
      · have hsuc : (j - 1).succ = j := by omega
        rw [← hsuc, Nat.choose_succ_succ, hsuc]
        have h1 := ih (by omega : 1 ≤ j - 1) (by omega)
        have h2 := ih (by omega : 1 ≤ j) hjlt
        omega

/-- **Sidorenko periodic bound for `T(n, K_{(r-1)k+1}^{(r)}; 1)`** (`arXiv:2207.10052v2`,
Section 5, line 378): for `3 ≤ r`, `2 ≤ k`,
`(r - 1) * k + 1 + ((r - 1) * k - 1).choose (r - 1) ≤ n`, and `k ∣ n`,
`dualTuranComp r n ((r - 1) * k + 1) 1 ≤ k * (n / k).choose r`. -/
theorem dualTuranComp_one_le_mul_choose {r n k : ℕ} (hr : 3 ≤ r) (hk : 2 ≤ k)
    (hn : (r - 1) * k + 1 + ((r - 1) * k - 1).choose (r - 1) ≤ n) (hdvd : k ∣ n) :
    dualTuranComp r n ((r - 1) * k + 1) 1 ≤ k * (n / k).choose r := by
  let q := n / k
  have hkq : k * q = n := Nat.mul_div_cancel' hdvd
  have h2r1_k : 2 * (r - 1) ≤ (r - 1) * k := by
    rw [mul_comm 2 (r - 1)]; exact Nat.mul_le_mul_left (r - 1) hk
  have hle_ch : (r - 1) * k - 1 ≤ ((r - 1) * k - 1).choose (r - 1) :=
    le_choose_of_one_le_of_lt (by omega) (by omega)
  have h2rk : 2 * ((r - 1) * k) ≤ k * q := by omega
  have h2r_le_q : 2 * (r - 1) ≤ q := by
    have : k * (2 * (r - 1)) ≤ k * q := by linarith
    exact Nat.le_of_mul_le_mul_left this (by omega)
  let l := (r - 1) * k
  have hl : r - 1 ≤ l := Nat.le_mul_of_pos_right _ (by omega)
  have hq_pos : 0 < q := by omega
  let part : Fin n → Fin l := fun v ↦
    ⟨(v.1 / q) * (r - 1) + (v.1 % q) % (r - 1), by
      have hvq : v.1 / q < k :=
        Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq v.2 (hkq.symm.trans (mul_comm k q)))
      have h1 : (v.1 / q + 1) * (r - 1) ≤ k * (r - 1) := Nat.mul_le_mul_right _ hvq
      have hmod : (v.1 % q) % (r - 1) < r - 1 := Nat.mod_lt _ (by omega)
      rw [Nat.add_mul, Nat.one_mul, mul_comm k (r - 1)] at h1; omega⟩
  let b : Fin (r - 1) → ℕ := fun j ↦ #(univ.filter fun u : Fin q ↦ u.1 % (r - 1) = j.1)
  let partSize : Fin l → ℕ := fun i ↦ b ⟨i.1 % (r - 1), Nat.mod_lt _ (by omega)⟩
  have hfiber : ∀ i : Fin l, #(univ.filter fun v : Fin n ↦ part v = i) = partSize i := by
    intro i
    let c₀ := i.1 / (r - 1)
    let j₀ := i.1 % (r - 1)
    have hc₀ : c₀ < k := Nat.div_lt_of_lt_mul i.2
    dsimp only [partSize]
    refine card_bij (fun v _ ↦ ⟨v.1 % q, Nat.mod_lt _ hq_pos⟩) ?_ ?_ ?_
    · intro v hv
      have hpv : (v.1 / q) * (r - 1) + (v.1 % q) % (r - 1) = i.1 :=
        congrArg Fin.val (mem_filter.mp hv).2
      have hmod : (v.1 % q) % (r - 1) = i.1 % (r - 1) := by
        rw [← hpv, mul_comm (v.1 / q) (r - 1), Nat.mul_add_mod,
          Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))]
      exact mem_filter.mpr ⟨mem_univ _, hmod⟩
    · intro v₁ hv₁ v₂ hv₂ hEq
      have hpi₁ : (v₁.1 / q) * (r - 1) + (v₁.1 % q) % (r - 1) = i.1 :=
        congrArg Fin.val (mem_filter.mp hv₁).2
      have hpi₂ : (v₂.1 / q) * (r - 1) + (v₂.1 % q) % (r - 1) = i.1 :=
        congrArg Fin.val (mem_filter.mp hv₂).2
      have hdiv₁ : v₁.1 / q = c₀ := by
        have := congrArg (· / (r - 1)) hpi₁
        rw [mul_comm (v₁.1 / q) (r - 1), Nat.mul_add_div (by omega),
          Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), add_zero] at this; exact this
      have hdiv₂ : v₂.1 / q = c₀ := by
        have := congrArg (· / (r - 1)) hpi₂
        rw [mul_comm (v₂.1 / q) (r - 1), Nat.mul_add_div (by omega),
          Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), add_zero] at this; exact this
      have hmodq : v₁.1 % q = v₂.1 % q := congrArg Fin.val hEq
      apply Fin.ext
      rw [← Nat.div_add_mod v₁.1 q, ← Nat.div_add_mod v₂.1 q, hdiv₁, hdiv₂, hmodq]
    · intro u hu
      have hum : u.1 % (r - 1) = j₀ := (mem_filter.mp hu).2
      have hv_lt : c₀ * q + u.1 < n := by
        have h1 : (c₀ + 1) * q ≤ k * q := Nat.mul_le_mul_right _ hc₀
        rw [Nat.add_mul, Nat.one_mul, hkq] at h1
        have huq : u.1 < q := u.2; omega
      refine ⟨⟨c₀ * q + u.1, hv_lt⟩, mem_filter.mpr ⟨mem_univ _, Fin.ext ?_⟩, Fin.ext ?_⟩
      · change ((c₀ * q + u.1) / q) * (r - 1) + ((c₀ * q + u.1) % q) % (r - 1) = i.1
        rw [mul_comm c₀ q, Nat.mul_add_div hq_pos, Nat.div_eq_of_lt u.2, add_zero,
          Nat.mul_add_mod, Nat.mod_eq_of_lt u.2, hum]
        change (i.1 / (r - 1)) * (r - 1) + i.1 % (r - 1) = i.1
        rw [mul_comm (i.1 / (r - 1)) (r - 1), Nat.div_add_mod]
      · change (c₀ * q + u.1) % q = u.1
        rw [mul_comm c₀ q, Nat.mul_add_mod, Nat.mod_eq_of_lt u.2]
  have hper : ∀ i₁ i₂ : Fin l, i₁.1 % (r - 1) = i₂.1 % (r - 1) → partSize i₁ = partSize i₂ :=
    fun _ _ hEq ↦ congrArg b (Fin.ext hEq)
  have hq_sum : ∑ j : Fin (r - 1), partSize (Fin.castLE hl j) = q := by
    have hterm : ∀ j : Fin (r - 1), partSize (Fin.castLE hl j) = b j := fun j ↦
      congrArg b (Fin.ext (by change j.1 % (r - 1) = j.1; exact Nat.mod_eq_of_lt j.2))
    simp_rw [hterm]
    have hpart_q : (univ : Finset (Fin q)) = (univ : Finset (Fin (r - 1))).biUnion
        fun j ↦ univ.filter fun u : Fin q ↦ u.1 % (r - 1) = j.1 := by
      ext u; simp only [mem_univ, mem_biUnion, true_and, mem_filter, true_iff]
      exact ⟨⟨u.1 % (r - 1), Nat.mod_lt _ (by omega)⟩, rfl⟩
    have hdisj_q : ((univ : Finset (Fin (r - 1))) : Set (Fin (r - 1))).PairwiseDisjoint
        fun j ↦ univ.filter fun u : Fin q ↦ u.1 % (r - 1) = j.1 := fun j₁ _ j₂ _ hne ↦
      disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (Fin.ext (h1.symm.trans h2))
    calc
      ∑ j : Fin (r - 1), b j = #((univ : Finset (Fin (r - 1))).biUnion
          fun j ↦ univ.filter fun u : Fin q ↦ u.1 % (r - 1) = j.1) := (card_biUnion hdisj_q).symm
      _ = #(univ : Finset (Fin q)) := congrArg Finset.card hpart_q.symm
      _ = q := by rw [card_univ, Fintype.card_fin]
  have hsize : ∀ i : Fin l, 2 ≤ #(univ.filter fun v : Fin n ↦ part v = i) := fun i ↦ by
    rw [hfiber i]
    let j : Fin (r - 1) := ⟨i.1 % (r - 1), Nat.mod_lt _ (by omega)⟩
    let u₁ : Fin q := ⟨j.1, by have := j.2; omega⟩
    let u₂ : Fin q := ⟨j.1 + (r - 1), by have := j.2; omega⟩
    have hu₁₂ : u₁ ≠ u₂ := fun hEq ↦ by
      have := congrArg Fin.val hEq; dsimp only [u₁, u₂] at this; omega
    have hu₁_mem : u₁ ∈ univ.filter fun u : Fin q ↦ u.1 % (r - 1) = j.1 :=
      mem_filter.mpr ⟨mem_univ _, Nat.mod_eq_of_lt j.2⟩
    have hu₂_mem : u₂ ∈ univ.filter fun u : Fin q ↦ u.1 % (r - 1) = j.1 :=
      mem_filter.mpr ⟨mem_univ _, by
        dsimp only [u₂]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt j.2]⟩
    calc
      2 = #({u₁, u₂} : Finset (Fin q)) := (card_pair hu₁₂).symm
      _ ≤ b j := card_le_card (insert_subset hu₁_mem (singleton_subset_iff.mpr hu₂_mem))
  let G := cyclicRaneyHypergraph r l hl part
  have hG_conn : componentCount G = 1 :=
    isConnected_iff_componentCount_eq_one.mp (isConnected_cyclicRaneyHypergraph hr hl hsize)
  have hG_cov : IsSubsetEdgeCover (l + 1) G := isSubsetEdgeCover_cyclicRaneyHypergraph hr hl part
  have hG_card : #G.edges = k * q.choose r :=
    card_edges_cyclicRaneyHypergraph_periodic hr hl hfiber hper hq_sum
  have hle := dualTuranComp_le_card_edges hG_conn hG_cov
  rw [Fintype.card_fin, hG_card] at hle
  exact hle

/-- For `3 ≤ r` and `r - 1 ≤ l`, `((r - 1 : ℝ) / l) ^ (r - 1) ≤ (r - 1 : ℝ) ^ 2 / (l : ℝ) ^ 2`. -/
theorem div_pow_sub_one_le_sq_div_sq {r l : ℕ} (hr : 3 ≤ r) (hl : r - 1 ≤ l) :
    ((r - 1 : ℝ) / (l : ℝ)) ^ (r - 1) ≤ (r - 1 : ℝ) ^ 2 / (l : ℝ) ^ 2 := by
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
  have hr3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr1_le_l : (r : ℝ) - 1 ≤ (l : ℝ) := by
    have hnat : ((r - 1 : ℕ) : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    rwa [Nat.cast_sub (by omega), Nat.cast_one] at hnat
  have hratio_nonneg : 0 ≤ ((r : ℝ) - 1) / (l : ℝ) := div_nonneg (by linarith) hl_pos.le
  have hratio_le_one : ((r : ℝ) - 1) / (l : ℝ) ≤ 1 := div_le_one_of_le₀ hr1_le_l hl_pos.le
  rw [← div_pow]
  exact pow_le_pow_of_le_one hratio_nonneg hratio_le_one (by omega)

/-- **Sidorenko connected asymptotic upper bound** (`arXiv:2207.10052v2`, Section 5,
lines 399–405): for `3 ≤ r` and `r - 1 ≤ l`, there exists a sequence `ub : ℕ → ℝ` converging to
`((r - 1 : ℝ) / l) ^ (r - 1)` such that for every `n ≥ 2 * l`, some connected `r`-uniform
hypergraph `G` on `Fin n` has `G.indepNum = l` and `(#G.edges : ℝ) / (n.choose r : ℝ) ≤ ub n`. -/
theorem exists_isConnected_indepNum_eq_eventually_card_le {r l : ℕ} (hr : 3 ≤ r) (hl : r - 1 ≤ l) :
    ∃ ub : ℕ → ℝ,
      Tendsto ub atTop (nhds (((r - 1 : ℝ) / (l : ℝ)) ^ (r - 1))) ∧
      ∀ n : ℕ, 2 * l ≤ n →
        ∃ G : UniformHypergraph r (Fin n),
          IsConnected G ∧ G.indepNum = l ∧ (#G.edges : ℝ) / (n.choose r : ℝ) ≤ ub n := by
  let M : ℕ → ℕ := fun n ↦ (r - 1) * (n / l + 1)
  let ub : ℕ → ℝ := fun n ↦ ((l : ℝ) / ((r : ℝ) - 1)) * (((M n).choose r : ℝ) / (n.choose r : ℝ))
  have hl_pos : 0 < l := by omega
  have hr3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  have hlR_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl_pos
  have hM_top : Tendsto M atTop atTop := tendsto_atTop_atTop.mpr fun b ↦ ⟨b * l, fun n hn ↦ by
    have h1 : b ≤ n / l := (Nat.le_div_iff_mul_le hl_pos).mpr hn
    calc
      b ≤ n / l + 1 := by omega
      _ ≤ (r - 1) * (n / l + 1) := Nat.le_mul_of_pos_left _ (by omega)⟩
  have hratio_Mn : Tendsto (fun n : ℕ ↦ (M n : ℝ) / (n : ℝ)) atTop
      (nhds (((r : ℝ) - 1) / (l : ℝ))) := by
    have hhi : Tendsto (fun n : ℕ ↦ ((r : ℝ) - 1) / (l : ℝ) + ((r : ℝ) - 1) / (n : ℝ))
        atTop (nhds (((r : ℝ) - 1) / (l : ℝ) + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at hhi
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hnat : n ≤ l * (n / l + 1) := by
        rw [Nat.mul_add_one, mul_comm l (n / l)]
        exact (Nat.lt_div_mul_add hl_pos (a := n)).le
      have hM_ge : (r - 1) * n ≤ l * M n := by
        dsimp only [M]
        calc
          (r - 1) * n ≤ (r - 1) * (l * (n / l + 1)) := Nat.mul_le_mul_left _ hnat
          _ = l * ((r - 1) * (n / l + 1)) := by ring
      have hR : ((r : ℝ) - 1) * (n : ℝ) ≤ (l : ℝ) * (M n : ℝ) := by
        have hcast : (((r - 1 : ℕ) : ℝ)) * (n : ℝ) ≤ (l : ℝ) * (M n : ℝ) := by
          exact_mod_cast hM_ge
        rwa [Nat.cast_sub (by omega), Nat.cast_one] at hcast
      exact (div_le_div_iff₀ hlR_pos hn_pos).mpr (by linarith)
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hnat : l * (n / l + 1) ≤ n + l := by
        rw [Nat.mul_add_one]
        exact Nat.add_le_add_right (Nat.mul_div_le n l) l
      have hM_le : l * M n ≤ (r - 1) * (n + l) := by
        dsimp only [M]
        calc
          l * ((r - 1) * (n / l + 1)) = (r - 1) * (l * (n / l + 1)) := by ring
          _ ≤ (r - 1) * (n + l) := Nat.mul_le_mul_left _ hnat
      have hR : (l : ℝ) * (M n : ℝ) ≤ ((r : ℝ) - 1) * ((n : ℝ) + (l : ℝ)) := by
        have hcast : (l : ℝ) * (M n : ℝ) ≤ ((r - 1 : ℕ) : ℝ) * ((n : ℝ) + (l : ℝ)) := by
          exact_mod_cast hM_le
        rwa [Nat.cast_sub (by omega), Nat.cast_one] at hcast
      rw [div_le_iff₀ hn_pos]
      have h1 : (M n : ℝ) ≤ (((r : ℝ) - 1) * ((n : ℝ) + (l : ℝ))) / (l : ℝ) :=
        (le_div_iff₀ hlR_pos).mpr (by linarith)
      calc
        (M n : ℝ) ≤ (((r : ℝ) - 1) * ((n : ℝ) + (l : ℝ))) / (l : ℝ) := h1
        _ = (((r : ℝ) - 1) / (l : ℝ) + ((r : ℝ) - 1) / (n : ℝ)) * (n : ℝ) := by
            field_simp [hlR_pos.ne', hn_pos.ne']
  have hlim_ub : Tendsto ub atTop (nhds (((r - 1 : ℝ) / (l : ℝ)) ^ (r - 1))) := by
    have hfac1 := (tendsto_factorial_mul_choose_div_pow r).comp hM_top
    have hfac2 := tendsto_factorial_mul_choose_div_pow r
    have hdiv_fac : Tendsto (fun n : ℕ ↦
        ((r.factorial : ℝ) * ((M n).choose r : ℝ) / (M n : ℝ) ^ r) /
          ((r.factorial : ℝ) * (n.choose r : ℝ) / (n : ℝ) ^ r))
        atTop (nhds (1 / 1)) := hfac1.div hfac2 one_ne_zero
    rw [div_one] at hdiv_fac
    have hprod := (tendsto_const_nhds (x := (l : ℝ) / ((r : ℝ) - 1))).mul
      (hdiv_fac.mul (hratio_Mn.pow r))
    have hlim_val : ((l : ℝ) / ((r : ℝ) - 1)) * (1 * (((r : ℝ) - 1) / (l : ℝ)) ^ r) =
        ((r - 1 : ℝ) / (l : ℝ)) ^ (r - 1) := by
      have hr_eq : (((r : ℝ) - 1) / (l : ℝ)) ^ r =
          (((r : ℝ) - 1) / (l : ℝ)) * (((r : ℝ) - 1) / (l : ℝ)) ^ (r - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      rw [one_mul, hr_eq]
      field_simp [hr1_pos.ne', hlR_pos.ne']
    rw [hlim_val] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop (max r (max 1 l))] with n hn
    have hrn : r ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : 1 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
    have hln : l ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
    have hMn_r : r ≤ M n := by
      have h2 : 1 ≤ n / l := (Nat.le_div_iff_mul_le hl_pos).mpr (by omega)
      have h3 : 2 * (r - 1) ≤ (r - 1) * (n / l + 1) := by
        rw [mul_comm 2 (r - 1)]; exact Nat.mul_le_mul_left _ (by omega)
      dsimp only [M]; omega
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hMn0 : (M n : ℝ) ≠ 0 := by exact_mod_cast (by omega : M n ≠ 0)
    have hfac0 : (r.factorial : ℝ) ≠ 0 := by positivity
    have hch0 : (n.choose r : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hrn).ne'
    dsimp only [ub, Function.comp_apply]
    rw [div_pow]
    field_simp [hn0, hMn0, hfac0, hch0]
  refine ⟨ub, hlim_ub, fun n hn ↦ ?_⟩
  let part := balancedPart n l hl_pos
  let G := cyclicRaneyHypergraph r l hl part
  have hfib_ge : ∀ i : Fin l, 2 ≤ #(univ.filter fun v : Fin n ↦ part v = i) :=
    fun i ↦ two_le_card_filter_balancedPart hl_pos hn i
  have hfib_ne : ∀ i : Fin l, ∃ v : Fin n, part v = i := fun i ↦ by
    obtain ⟨v, hv⟩ := card_pos.mp (lt_of_lt_of_le (by omega) (hfib_ge i))
    exact ⟨v, (mem_filter.mp hv).2⟩
  refine ⟨G, isConnected_cyclicRaneyHypergraph hr hl hfib_ge,
    indepNum_cyclicRaneyHypergraph hr hl hfib_ne, ?_⟩
  have hmul := mul_card_edges_cyclicRaneyHypergraph_balanced_le (n := n) hr hl
  have hmulR : ((r : ℝ) - 1) * (#G.edges : ℝ) ≤ (l : ℝ) * (((M n).choose r : ℝ)) := by
    have hcast : ((r - 1 : ℕ) : ℝ) * (#G.edges : ℝ) ≤ (l : ℝ) * (((M n).choose r : ℝ)) := by
      exact_mod_cast hmul
    rwa [Nat.cast_sub (by omega), Nat.cast_one] at hcast
  have hrn : r ≤ n := by omega
  have hch_pos : (0 : ℝ) < (n.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hrn
  rw [div_le_iff₀ hch_pos]
  calc
    (#G.edges : ℝ) ≤ ((l : ℝ) * (((M n).choose r : ℝ))) / ((r : ℝ) - 1) :=
      (le_div_iff₀ hr1_pos).mpr (by linarith)
    _ = ub n * (n.choose r : ℝ) := by
      dsimp only [ub]; field_simp [hr1_pos.ne', hch_pos.ne']

/-- **Sidorenko connected asymptotic upper bound (`(r - 1)^2 / l^2` form)**
(`arXiv:2207.10052v2`, Section 5, lines 399–405): for `3 ≤ r` and `r - 1 ≤ l`, there exists a
sequence `ub : ℕ → ℝ` converging to `(r - 1 : ℝ) ^ 2 / (l : ℝ) ^ 2` such that for every
`n ≥ 2 * l`, some connected `r`-uniform hypergraph `G` on `Fin n` has `G.indepNum = l` and
`(#G.edges : ℝ) / (n.choose r : ℝ) ≤ ub n`. -/
theorem exists_isConnected_indepNum_eq_eventually_card_le_sq {r l : ℕ} (hr : 3 ≤ r)
    (hl : r - 1 ≤ l) :
    ∃ ub : ℕ → ℝ,
      Tendsto ub atTop (nhds ((r - 1 : ℝ) ^ 2 / (l : ℝ) ^ 2)) ∧
      ∀ n : ℕ, 2 * l ≤ n →
        ∃ G : UniformHypergraph r (Fin n),
          IsConnected G ∧ G.indepNum = l ∧ (#G.edges : ℝ) / (n.choose r : ℝ) ≤ ub n := by
  obtain ⟨ub₀, hlim, hG⟩ := exists_isConnected_indepNum_eq_eventually_card_le hr hl
  let δ : ℝ := (r - 1 : ℝ) ^ 2 / (l : ℝ) ^ 2 - ((r - 1 : ℝ) / (l : ℝ)) ^ (r - 1)
  have hδ : 0 ≤ δ := sub_nonneg.mpr (div_pow_sub_one_le_sq_div_sq hr hl)
  refine ⟨fun n ↦ ub₀ n + δ, ?_, fun n hn ↦ ?_⟩
  · have hlim' := hlim.add (tendsto_const_nhds (x := δ))
    simpa [δ] using hlim'
  · obtain ⟨G, hconn, hind, hle⟩ := hG n hn
    exact ⟨G, hconn, hind, by linarith⟩

end MainBounds

end Papers.arxiv_2207_10052
