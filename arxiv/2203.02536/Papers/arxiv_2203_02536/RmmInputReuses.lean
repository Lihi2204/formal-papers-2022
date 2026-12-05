module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wesley Smith, Aidan Goldfarb, Chen Ding,
   "Beyond Time Complexity: Data Movement Complexity Analysis for Matrix Multiplication",
   arXiv:2203.02536, https://arxiv.org/abs/2203.02536. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02536.RmmInputA
public import Papers.arxiv_2203_02536.RmmInputB
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# RMM Exact Reuse-Distance Distribution: Lemmas 4–8, Theorem 2, and Algorithm 1

This module assembles the temporary-reuse formulas (`RmmTemporaries`) and the exact input
prefix/suffix footprints (`RmmInputA`, `RmmInputB`) to prove the complete exact reuse-distance
distribution of `2^k × 2^k` recursive matrix multiplication (`rmmTrace k`):

* **Lemmas 5–6 (`rmm_a_reuse_left`, `rmm_a_reuse_right`)**: exact reuse distances for every
  top-level input-`A` reuse in `rmmTrace (k + 1)` equal `rmmF k i j`.
* **Lemmas 7–8 (`rmm_b_reuse_C4`, `rmm_b_reuse_C5`, `rmm_b_reuse_C6`, `rmm_b_reuse_C7`)**: exact
  reuse distances for every top-level input-`B` reuse in `rmmTrace (k + 1)` equal `rmmG k i j`.
* **Theorem 2 (`rmm_reuseDistMultiset_eq`)**: `reuseDistMultiset (rmmTrace k) =
  rmmReuseDistMultiset k` for all `k : ℕ`.
* **Algorithm 1 (`computeRmmRdd_eq_trace_count`)**: `computeRmmRdd k rd =
  (reuseDistMultiset (rmmTrace k)).count rd`.
* **Lemma 4 (`rmm_reuseDistMultiset_card`)** and explicit witnesses for the literal Lemma 5 and
  Lemma 6 formula typos (`lemma5_literal_discrepancy_at_2`, `lemma6_literal_discrepancy_at_4`).
-/

public section

namespace Papers.arxiv_2203_02536

section RmmTheorem2Helpers

/-- Every finset of `RmmAddr` partitions into its `A`, `B`, and `T` subsets. -/
private theorem card_split_ABT (S : Finset RmmAddr) :
    S.card = (S.filter (fun x ↦ isAddrA x = true)).card +
      (S.filter (fun x ↦ isAddrB x = true)).card +
      (S.filter (fun x ↦ isAddrT x = true)).card := by
  have hunion : S = (S.filter (fun x ↦ isAddrA x = true) ∪
      S.filter (fun x ↦ isAddrB x = true)) ∪ S.filter (fun x ↦ isAddrT x = true) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hx
      cases x with
      | A _ _ => exact Or.inl (Or.inl ⟨hx, rfl⟩)
      | B _ _ => exact Or.inl (Or.inr ⟨hx, rfl⟩)
      | T _ _ _ => exact Or.inr ⟨hx, rfl⟩
    · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
  have dAB : Disjoint (S.filter (fun x ↦ isAddrA x = true))
      (S.filter (fun x ↦ isAddrB x = true)) :=
    Finset.disjoint_left.mpr fun x h1 h2 ↦ by
      rw [Finset.mem_filter] at h1 h2; cases x <;> simp at h1 h2
  have dAT : Disjoint (S.filter (fun x ↦ isAddrA x = true))
      (S.filter (fun x ↦ isAddrT x = true)) :=
    Finset.disjoint_left.mpr fun x h1 h2 ↦ by
      rw [Finset.mem_filter] at h1 h2; cases x <;> simp at h1 h2
  have dBT : Disjoint (S.filter (fun x ↦ isAddrB x = true))
      (S.filter (fun x ↦ isAddrT x = true)) :=
    Finset.disjoint_left.mpr fun x h1 h2 ↦ by
      rw [Finset.mem_filter] at h1 h2; cases x <;> simp at h1 h2
  conv_lhs => rw [hunion]
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨dAT, dBT⟩),
    Finset.card_union_of_disjoint dAB]

theorem rmmBlockA_val_map_eq {ar ac h : ℕ} (f : RmmAddr → ℕ) :
    (rmmBlockA ar ac h).val.map f =
      (Finset.range h ×ˢ Finset.range h).val.map fun p ↦ f (RmmAddr.A (ar + p.1) (ac + p.2)) := by
  rw [rmmBlockA_val, Multiset.map_map]; rfl

theorem rmmBlockB_val_map_eq {br bc h : ℕ} (f : RmmAddr → ℕ) :
    (rmmBlockB br bc h).val.map f =
      (Finset.range h ×ˢ Finset.range h).val.map fun p ↦ f (RmmAddr.B (br + p.1) (bc + p.2)) := by
  rw [rmmBlockB_val, Multiset.map_map]; rfl

theorem prod_range_two_mul_right (h : ℕ) (g : ℕ × ℕ → ℕ) :
    ((Finset.range h ×ˢ Finset.range (2 * h)).val.map g) =
      ((Finset.range h ×ˢ Finset.range h).val.map g) +
      ((Finset.range h ×ˢ Finset.range h).val.map fun p ↦ g (p.1, p.2 + h)) := by
  have hsplit : Finset.range (2 * h) =
      Finset.range h ∪ (Finset.range h).image (· + h) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
    constructor
    · intro hj
      by_cases hjh : j < h
      · exact Or.inl hjh
      · exact Or.inr ⟨j - h, by omega, by omega⟩
    · rintro (hj | ⟨b, hb, rfl⟩) <;> omega
  have hdisj : Disjoint (Finset.range h) ((Finset.range h).image (· + h)) :=
    Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
      rw [Finset.mem_range] at hj1
      rcases Finset.mem_image.mp hj2 with ⟨b, _, rfl⟩
      omega
  have hp : Finset.range h ×ˢ Finset.range (2 * h) =
      (Finset.range h ×ˢ Finset.range h) ∪
        (Finset.range h ×ˢ (Finset.range h).image (· + h)) := by
    rw [hsplit, Finset.product_union]
  have hp_disj : Disjoint (Finset.range h ×ˢ Finset.range h)
      (Finset.range h ×ˢ (Finset.range h).image (· + h)) :=
    Finset.disjoint_left.mpr fun p hp1 hp2 ↦
      Finset.disjoint_left.mp hdisj (Finset.mem_product.mp hp1).2 (Finset.mem_product.mp hp2).2
  have himg : Finset.range h ×ˢ (Finset.range h).image (· + h) =
      (Finset.range h ×ˢ Finset.range h).image (fun p ↦ (p.1, p.2 + h)) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_product, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨ha, c, hc, rfl⟩; exact ⟨(a, c), ⟨ha, hc⟩, rfl⟩
    · rintro ⟨⟨a', c⟩, ⟨ha', hc⟩, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      exact ⟨ha', c, hc, rfl⟩
  rw [hp, finset_union_val_of_disjoint hp_disj, Multiset.map_add, himg,
    Finset.image_val_of_injOn (fun ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ hEq ↦ by
      rcases Prod.mk.inj hEq with ⟨rfl, h2⟩; exact Prod.ext rfl (by omega)),
    Multiset.map_map]
  rfl

theorem prod_range_two_mul_left (h : ℕ) (g : ℕ × ℕ → ℕ) :
    ((Finset.range (2 * h) ×ˢ Finset.range (2 * h)).val.map g) =
      ((Finset.range h ×ˢ Finset.range h).val.map g) +
      ((Finset.range h ×ˢ Finset.range h).val.map fun p ↦ g (p.1 + h, p.2)) +
      ((Finset.range h ×ˢ Finset.range h).val.map fun p ↦ g (p.1, p.2 + h)) +
      ((Finset.range h ×ˢ Finset.range h).val.map fun p ↦ g (p.1 + h, p.2 + h)) := by
  have hsplit : Finset.range (2 * h) =
      Finset.range h ∪ (Finset.range h).image (· + h) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
    constructor
    · intro hi
      by_cases hih : i < h
      · exact Or.inl hih
      · exact Or.inr ⟨i - h, by omega, by omega⟩
    · rintro (hi | ⟨a, ha, rfl⟩) <;> omega
  have hdisj : Disjoint (Finset.range h) ((Finset.range h).image (· + h)) :=
    Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
      rw [Finset.mem_range] at hi1
      rcases Finset.mem_image.mp hi2 with ⟨a, _, rfl⟩
      omega
  have hp : Finset.range (2 * h) ×ˢ Finset.range (2 * h) =
      (Finset.range h ×ˢ Finset.range (2 * h)) ∪
        ((Finset.range h).image (· + h) ×ˢ Finset.range (2 * h)) := by
    rw [hsplit, Finset.union_product]
  have hp_disj : Disjoint (Finset.range h ×ˢ Finset.range (2 * h))
      ((Finset.range h).image (· + h) ×ˢ Finset.range (2 * h)) :=
    Finset.disjoint_left.mpr fun p hp1 hp2 ↦
      Finset.disjoint_left.mp hdisj (Finset.mem_product.mp hp1).1 (Finset.mem_product.mp hp2).1
  have himg : (Finset.range h).image (· + h) ×ˢ Finset.range (2 * h) =
      (Finset.range h ×ˢ Finset.range (2 * h)).image (fun p ↦ (p.1 + h, p.2)) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_product, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨c, hc, rfl⟩, hb⟩; exact ⟨(c, b), ⟨hc, hb⟩, rfl⟩
    · rintro ⟨⟨c, b'⟩, ⟨hc, hb'⟩, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      exact ⟨⟨c, hc, rfl⟩, hb'⟩
  rw [hp, finset_union_val_of_disjoint hp_disj, Multiset.map_add, himg,
    Finset.image_val_of_injOn (fun ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ hEq ↦ by
      rcases Prod.mk.inj hEq with ⟨h1, rfl⟩; exact Prod.ext (by omega) rfl),
    Multiset.map_map]
  change (Finset.range h ×ˢ Finset.range (2 * h)).val.map g +
      (Finset.range h ×ˢ Finset.range (2 * h)).val.map (fun p ↦ g (p.1 + h, p.2)) = _
  rw [prod_range_two_mul_right h g,
    prod_range_two_mul_right h (fun p ↦ g (p.1 + h, p.2))]
  abel

private theorem disj_T_outOff (k : ℕ) (c : Fin 8) (cr cc : ℕ) {X : Finset RmmAddr}
    (hX : X ⊆ rmmTempSet k [c]) : Disjoint X (rmmOutSetOff [] cr cc (2 ^ k)) :=
  Disjoint.mono_left hX <| Finset.disjoint_left.mpr fun y hT hO ↦ by
    rcases mem_rmmTempSet_prefix hT with ⟨_, _, _, rfl⟩
    rcases mem_rmmOutSetOff.mp hO with ⟨_, _, _, _, hEq⟩
    simp only [RmmAddr.T.injEq] at hEq
    have := congrArg List.length hEq.1; simp at this

private theorem disj_outOff_0h_h0 (h : ℕ) :
    Disjoint (rmmOutSetOff [] 0 h h) (rmmOutSetOff [] h 0 h) :=
  Finset.disjoint_left.mpr fun y h1 h2 ↦ by
    rcases mem_rmmOutSetOff.mp h1 with ⟨r₁, hr₁, _, _, rfl⟩
    rcases mem_rmmOutSetOff.mp h2 with ⟨r₂, _, _, _, hEq⟩
    simp only [RmmAddr.T.injEq] at hEq; omega

private theorem disj_outOff_00_0h (h : ℕ) :
    Disjoint (rmmOutSetOff [] 0 0 h) (rmmOutSetOff [] 0 h h) :=
  Finset.disjoint_left.mpr fun y h1 h2 ↦ by
    rcases mem_rmmOutSetOff.mp h1 with ⟨_, _, c₁, hc₁, rfl⟩
    rcases mem_rmmOutSetOff.mp h2 with ⟨_, _, c₂, _, hEq⟩
    simp only [RmmAddr.T.injEq] at hEq; omega

private theorem filter_insert_A_A (i j : ℕ) (S : Finset RmmAddr) :
    (insert (RmmAddr.A i j) S).filter (fun x ↦ isAddrA x = true) =
      insert (RmmAddr.A i j) (S.filter (fun x ↦ isAddrA x = true)) := by
  rw [Finset.filter_insert]; simp

private theorem filter_insert_A_B (i j : ℕ) (S : Finset RmmAddr) :
    (insert (RmmAddr.A i j) S).filter (fun x ↦ isAddrB x = true) =
      S.filter (fun x ↦ isAddrB x = true) := by
  rw [Finset.filter_insert]; simp

private theorem filter_insert_A_T (i j : ℕ) (S : Finset RmmAddr) :
    (insert (RmmAddr.A i j) S).filter (fun x ↦ isAddrT x = true) =
      S.filter (fun x ↦ isAddrT x = true) := by
  rw [Finset.filter_insert]; simp

private theorem filter_insert_B_A (i j : ℕ) (S : Finset RmmAddr) :
    (insert (RmmAddr.B i j) S).filter (fun x ↦ isAddrA x = true) =
      S.filter (fun x ↦ isAddrA x = true) := by
  rw [Finset.filter_insert]; simp

private theorem filter_insert_B_B (i j : ℕ) (S : Finset RmmAddr) :
    (insert (RmmAddr.B i j) S).filter (fun x ↦ isAddrB x = true) =
      insert (RmmAddr.B i j) (S.filter (fun x ↦ isAddrB x = true)) := by
  rw [Finset.filter_insert]; simp

private theorem filter_insert_B_T (i j : ℕ) (S : Finset RmmAddr) :
    (insert (RmmAddr.B i j) S).filter (fun x ↦ isAddrT x = true) =
      S.filter (fun x ↦ isAddrT x = true) := by
  rw [Finset.filter_insert]; simp

private theorem call_A_cov_pair (k : ℕ) (c₁ c₂ : Fin 8) (ar ac br₁ bc₁ br₂ bc₂ : ℕ)
    {i j : ℕ} (hi : i < 2 ^ k) (hj : j < 2 ^ k) :
    insert (RmmAddr.A (ar + i) (ac + j))
      (((suffixFromLast (rmmCall k [c₁] ar ac br₁ bc₁)
          (RmmAddr.A (ar + i) (ac + j))).toFinset ∪
        (prefixBeforeFirst (rmmCall k [c₂] ar ac br₂ bc₂)
          (RmmAddr.A (ar + i) (ac + j))).toFinset).filter (fun x ↦ isAddrA x = true)) =
      rmmBlockA ar ac (2 ^ k) := by
  have hih := (rmmTrace_A_footprints k hi hj).2.2.2
  have hsuf : (suffixFromLast (rmmCall k [c₁] ar ac br₁ bc₁)
        (RmmAddr.A (ar + i) (ac + j))).toFinset.filter (fun x ↦ isAddrA x = true) =
      ((suffixFromLast (rmmTrace k) (RmmAddr.A i j)).toFinset.filter
        (fun x ↦ isAddrA x = true)).image (rmmShift [c₁] ar ac br₁ bc₁) := by
    rw [rmmCall_eq_map_rmmTrace, show RmmAddr.A (ar + i) (ac + j) =
        rmmShift [c₁] ar ac br₁ bc₁ (RmmAddr.A i j) from rfl,
      suffixFromLast_map (rmmShift_injective ..), list_toFinset_map]
    ext y; simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hA⟩; exact ⟨w, ⟨hw, by rwa [isAddrA_shift] at hA⟩, rfl⟩
    · rintro ⟨w, ⟨hw, hA⟩, rfl⟩; exact ⟨⟨w, hw, rfl⟩, by rwa [isAddrA_shift]⟩
  have hpre : (prefixBeforeFirst (rmmCall k [c₂] ar ac br₂ bc₂)
        (RmmAddr.A (ar + i) (ac + j))).toFinset.filter (fun x ↦ isAddrA x = true) =
      ((prefixBeforeFirst (rmmTrace k) (RmmAddr.A i j)).toFinset.filter
        (fun x ↦ isAddrA x = true)).image (rmmShift [c₁] ar ac br₁ bc₁) := by
    rw [rmmCall_eq_map_rmmTrace, show RmmAddr.A (ar + i) (ac + j) =
        rmmShift [c₂] ar ac br₂ bc₂ (RmmAddr.A i j) from rfl,
      prefixBeforeFirst_map (rmmShift_injective ..), list_toFinset_map]
    ext y; simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hA⟩
      cases w <;> simp at hA
      exact ⟨RmmAddr.A _ _, ⟨hw, rfl⟩, by simp⟩
    · rintro ⟨w, ⟨hw, hA⟩, rfl⟩
      cases w <;> simp at hA
      exact ⟨⟨RmmAddr.A _ _, hw, by simp⟩, rfl⟩
  rw [Finset.filter_union, hsuf, hpre, ← Finset.image_union, ← Finset.filter_union,
    show RmmAddr.A (ar + i) (ac + j) = rmmShift [c₁] ar ac br₁ bc₁ (RmmAddr.A i j) from rfl,
    ← Finset.image_insert, hih, rmmBlockA_image_shift]

private theorem call_B_cov_pair (k : ℕ) (c₁ c₂ : Fin 8) (ar₁ ac₁ ar₂ ac₂ br bc : ℕ)
    {i j : ℕ} (hi : i < 2 ^ k) (hj : j < 2 ^ k) :
    insert (RmmAddr.B (br + i) (bc + j))
      (((suffixFromLast (rmmCall k [c₁] ar₁ ac₁ br bc)
          (RmmAddr.B (br + i) (bc + j))).toFinset ∪
        (prefixBeforeFirst (rmmCall k [c₂] ar₂ ac₂ br bc)
          (RmmAddr.B (br + i) (bc + j))).toFinset).filter (fun x ↦ isAddrB x = true)) =
      rmmBlockB br bc (2 ^ k) := by
  have hih := (rmmTrace_B_footprints k hi hj).2.2.2
  have hsuf : (suffixFromLast (rmmCall k [c₁] ar₁ ac₁ br bc)
        (RmmAddr.B (br + i) (bc + j))).toFinset.filter (fun x ↦ isAddrB x = true) =
      ((suffixFromLast (rmmTrace k) (RmmAddr.B i j)).toFinset.filter
        (fun x ↦ isAddrB x = true)).image (rmmShift [c₁] ar₁ ac₁ br bc) := by
    rw [rmmCall_eq_map_rmmTrace, show RmmAddr.B (br + i) (bc + j) =
        rmmShift [c₁] ar₁ ac₁ br bc (RmmAddr.B i j) from rfl,
      suffixFromLast_map (rmmShift_injective ..), list_toFinset_map]
    ext y; simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hB⟩; exact ⟨w, ⟨hw, by rwa [isAddrB_shift] at hB⟩, rfl⟩
    · rintro ⟨w, ⟨hw, hB⟩, rfl⟩; exact ⟨⟨w, hw, rfl⟩, by rwa [isAddrB_shift]⟩
  have hpre : (prefixBeforeFirst (rmmCall k [c₂] ar₂ ac₂ br bc)
        (RmmAddr.B (br + i) (bc + j))).toFinset.filter (fun x ↦ isAddrB x = true) =
      ((prefixBeforeFirst (rmmTrace k) (RmmAddr.B i j)).toFinset.filter
        (fun x ↦ isAddrB x = true)).image (rmmShift [c₁] ar₁ ac₁ br bc) := by
    rw [rmmCall_eq_map_rmmTrace, show RmmAddr.B (br + i) (bc + j) =
        rmmShift [c₂] ar₂ ac₂ br bc (RmmAddr.B i j) from rfl,
      prefixBeforeFirst_map (rmmShift_injective ..), list_toFinset_map]
    ext y; simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hB⟩
      cases w <;> simp at hB
      exact ⟨RmmAddr.B _ _, ⟨hw, rfl⟩, by simp⟩
    · rintro ⟨w, ⟨hw, hB⟩, rfl⟩
      cases w <;> simp at hB
      exact ⟨⟨RmmAddr.B _ _, hw, by simp⟩, rfl⟩
  rw [Finset.filter_union, hsuf, hpre, ← Finset.image_union, ← Finset.filter_union,
    show RmmAddr.B (br + i) (bc + j) = rmmShift [c₁] ar₁ ac₁ br bc (RmmAddr.B i j) from rfl,
    ← Finset.image_insert, hih, rmmBlockB_image_shift]

private theorem card_insert_B_quads {h : ℕ} {x : RmmAddr}
    {S P B₀ B₁ B₂ B₃ : Finset RmmAddr}
    (hcov : insert x ((S ∪ P).filter (fun y ↦ isAddrB y = true)) = B₀)
    (hquad : B₀ ∪ B₁ ∪ B₂ ∪ B₃ = rmmBlockB 0 0 (2 * h)) :
    (insert x (S.filter (fun y ↦ isAddrB y = true) ∪ B₁ ∪ B₂ ∪ B₃ ∪
      P.filter (fun y ↦ isAddrB y = true))).card = 4 * h ^ 2 := by
  have heq : insert x (S.filter (fun y ↦ isAddrB y = true) ∪ B₁ ∪ B₂ ∪ B₃ ∪
        P.filter (fun y ↦ isAddrB y = true)) =
      insert x ((S ∪ P).filter (fun y ↦ isAddrB y = true)) ∪ B₁ ∪ B₂ ∪ B₃ := by
    rw [Finset.filter_union, Finset.insert_eq, Finset.insert_eq]; ac_rfl
  rw [heq, hcov, hquad, rmmBlockB_card]; ring

/-! ### Part 1: Lemmas 5–6 (Input-`A` Reuse Distances on `rmmTrace (k + 1)`) -/

/-- **Lemmas 5 & 6 (left-half `A`-reuse, `main.tex:437-487`)**: for `C0 → C2` (or `C4 → C6`),
every `A[ar + i, j]` with `i, j < 2^k` incurs exact reuse distance `rmmF k i j`. -/
theorem rmm_a_reuse_left (k : ℕ) (c₀ c₁ c₂ : Fin 8) (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂)
    (h12 : c₁ ≠ c₂) (ar cr : ℕ) {i j : ℕ} (hi : i < 2 ^ k) (hj : j < 2 ^ k) :
    let h := 2 ^ k
    let x := RmmAddr.A (ar + i) j
    let tr₁ := rmmCall k [c₀] ar 0 0 0 ++ rmmCall k [c₁] ar h h 0 ++
      rmmAddLoop [c₀] [c₁] [] cr 0 h
    let tr₂ := rmmCall k [c₂] ar 0 0 h
    (insert x ((suffixFromLast tr₁ x).toFinset ∪ (prefixBeforeFirst tr₂ x).toFinset)).card =
      rmmF k i j := by
  intro h x tr₁ tr₂
  have hnot1 : x ∉ rmmCall k [c₁] ar h h 0 := fun hm ↦ by
    have := (mem_rmmCall_A_iff ..).mp hm; omega
  have hsuf : suffixFromLast tr₁ x =
      suffixFromLast (rmmCall k [c₀] ar 0 0 0) x ++ rmmCall k [c₁] ar h h 0 ++
        rmmAddLoop [c₀] [c₁] [] cr 0 h := by
    dsimp only [tr₁]
    rw [suffixFromLast_append_of_notMem_right (not_mem_rmmAddLoop_A _ _ _ _ _ _ _ _),
      suffixFromLast_append_of_notMem_right hnot1]
  rw [card_split_ABT, hsuf]
  dsimp only [x]
  rw [filter_insert_A_A, filter_insert_A_B, filter_insert_A_T]
  have hA : (insert x (((suffixFromLast (rmmCall k [c₀] ar 0 0 0) x ++
        rmmCall k [c₁] ar h h 0 ++ rmmAddLoop [c₀] [c₁] [] cr 0 h).toFinset ∪
      (prefixBeforeFirst tr₂ x).toFinset).filter (fun y ↦ isAddrA y = true))).card = 2 * h ^ 2 := by
    simp only [List.toFinset_append, Finset.filter_union, filter_isAddrA_call,
      filter_isAddrA_addLoop, Finset.union_empty]
    have hcov := call_A_cov_pair k c₀ c₂ ar 0 0 0 0 h hi hj
    simp only [Nat.zero_add] at hcov
    have heq : insert x ((suffixFromLast (rmmCall k [c₀] ar 0 0 0) x).toFinset.filter
          (fun y ↦ isAddrA y = true) ∪ rmmBlockA ar h h ∪
          (prefixBeforeFirst tr₂ x).toFinset.filter (fun y ↦ isAddrA y = true)) =
        insert x (((suffixFromLast (rmmCall k [c₀] ar 0 0 0) x).toFinset ∪
          (prefixBeforeFirst tr₂ x).toFinset).filter (fun y ↦ isAddrA y = true)) ∪
          rmmBlockA ar h h := by
      rw [Finset.filter_union, Finset.insert_eq, Finset.insert_eq]; ac_rfl
    rw [heq, hcov, Finset.card_union_of_disjoint (rmmBlockA_disjoint_of_range (by omega)),
      rmmBlockA_card, rmmBlockA_card]; ring
  have hB : (((suffixFromLast (rmmCall k [c₀] ar 0 0 0) x ++
        rmmCall k [c₁] ar h h 0 ++ rmmAddLoop [c₀] [c₁] [] cr 0 h).toFinset ∪
      (prefixBeforeFirst tr₂ x).toFinset).filter (fun y ↦ isAddrB y = true)).card =
      2 * h ^ 2 + fABPrime k i j := by
    simp only [List.toFinset_append, Finset.filter_union, filter_isAddrB_call,
      filter_isAddrB_addLoop, Finset.union_empty]
    have hsub0 := (child_B_subset_block k c₀ ar 0 0 0 x).2
    have hsub2 := (child_B_subset_block k c₂ ar 0 0 h x).1
    have hd1 : Disjoint ((suffixFromLast (rmmCall k [c₀] ar 0 0 0) x).toFinset.filter
        (fun y ↦ isAddrB y = true)) (rmmBlockB h 0 h) :=
      Disjoint.mono_left hsub0 (rmmBlockB_disjoint_of_range (by omega))
    have hd2 : Disjoint ((suffixFromLast (rmmCall k [c₀] ar 0 0 0) x).toFinset.filter
          (fun y ↦ isAddrB y = true) ∪ rmmBlockB h 0 h)
        ((prefixBeforeFirst tr₂ x).toFinset.filter (fun y ↦ isAddrB y = true)) :=
      Finset.disjoint_union_left.mpr
        ⟨Disjoint.mono hsub0 hsub2 (rmmBlockB_disjoint_of_range (by omega)),
         Disjoint.mono_right hsub2 (rmmBlockB_disjoint_of_range (by omega))⟩
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, rmmBlockB_card]
    have hs := sufA_call_B_card k [c₀] ar 0 0 0 (i := i) (j := j)
    have hp := preA_call_B_card k [c₂] ar 0 0 h (i := i) (j := j)
    simp only [Nat.zero_add] at hs hp
    rw [hs, hp, (rmmTrace_A_footprints k hi hj).2.1, (rmmTrace_A_footprints k hi hj).2.2.1]
    have hsum := preABCount_add_sufABCount k hi hj
    dsimp only [h]; omega
  have hT : (((suffixFromLast (rmmCall k [c₀] ar 0 0 0) x ++
        rmmCall k [c₁] ar h h 0 ++ rmmAddLoop [c₀] [c₁] [] cr 0 h).toFinset ∪
      (prefixBeforeFirst tr₂ x).toFinset).filter (fun y ↦ isAddrT y = true)).card =
      fTemp k i j := by
    simp only [List.toFinset_append, Finset.filter_union, filter_isAddrT_call,
      filter_isAddrT_addLoop]
    have hsub1 := Finset.union_eq_left.mpr (rmmOutSet_subset_rmmTempSet k [c₁])
    have heq :
        ((suffixFromLast (rmmCall k [c₀] ar 0 0 0) x).toFinset.filter (fun y ↦ isAddrT y = true) ∪
          rmmTempSet k [c₁] ∪ (rmmOutSet [c₀] h ∪ rmmOutSet [c₁] h ∪ rmmOutSetOff [] cr 0 h)) ∪
          (prefixBeforeFirst tr₂ x).toFinset.filter (fun y ↦ isAddrT y = true) =
        ((suffixFromLast (rmmCall k [c₀] ar 0 0 0) x).toFinset.filter (fun y ↦ isAddrT y = true) ∪
          rmmOutSet [c₀] h) ∪ rmmTempSet k [c₁] ∪ rmmOutSetOff [] cr 0 h ∪
          (prefixBeforeFirst tr₂ x).toFinset.filter (fun y ↦ isAddrT y = true) := by
      calc _ = ((suffixFromLast (rmmCall k [c₀] ar 0 0 0) x).toFinset.filter
              (fun y ↦ isAddrT y = true) ∪ rmmOutSet [c₀] h) ∪
            (rmmTempSet k [c₁] ∪ rmmOutSet [c₁] h) ∪ rmmOutSetOff [] cr 0 h ∪
            (prefixBeforeFirst tr₂ x).toFinset.filter (fun y ↦ isAddrT y = true) := by ac_rfl
        _ = _ := by rw [hsub1]
    rw [heq]
    dsimp only [h, tr₂]
    have hs0 := (child_T_subset_tempSet k c₀ ar 0 0 0 x).2
    have hp2 := (child_T_subset_tempSet k c₂ ar 0 0 (2 ^ k) x).1
    have hd : ∀ {a b : Fin 8} {X Y : Finset RmmAddr},
        X ⊆ rmmTempSet k [a] → Y ⊆ rmmTempSet k [b] → a ≠ b → Disjoint X Y :=
      fun hX hY hne ↦ Disjoint.mono hX hY (rmmTempSet_disjoint_siblings (path := []) hne)
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr
          ⟨hd hs0 hp2 h02, hd Finset.Subset.rfl hp2 h12⟩,
          (disj_T_outOff k c₂ cr 0 hp2).symm⟩),
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨disj_T_outOff k c₀ cr 0 hs0, disj_T_outOff k c₁ cr 0 Finset.Subset.rfl⟩),
      Finset.card_union_of_disjoint (hd hs0 Finset.Subset.rfl h01),
      rmmTempSet_card, rmmOutSetOff_card]
    have hs := sufA_call_T_card k [c₀] ar 0 0 0 (i := i) (j := j)
    have hp := preA_call_T_card k [c₂] ar 0 0 (2 ^ k) (i := i) (j := j)
    simp only [Nat.zero_add] at hs hp
    rw [hs, hp]
    have := (rmmTrace_A_footprints k hi hj).1
    omega
  rw [hA, hB, hT, rmmF_eq_add_fABPrime, Nat.mod_eq_of_lt hj]
  dsimp only [h]; omega

/-- **Lemmas 5 & 6 (right-half `A`-reuse, `main.tex:437-487`)**: for `C1 → C3` (or `C5 → C7`),
every `A[ar + i, h + j]` with `i, j < 2^k` incurs exact reuse distance `rmmF k i (j + 2^k)`. -/
theorem rmm_a_reuse_right (k : ℕ) (c₀ c₁ c₂ c₃ : Fin 8)
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (ar cr : ℕ) {i j : ℕ} (hi : i < 2 ^ k) (hj : j < 2 ^ k) :
    let h := 2 ^ k
    let x := RmmAddr.A (ar + i) (h + j)
    let tr₁ := rmmCall k [c₀] ar 0 0 0 ++ rmmCall k [c₁] ar h h 0 ++
      rmmAddLoop [c₀] [c₁] [] cr 0 h ++ rmmCall k [c₂] ar 0 0 h
    let tr₂ := rmmCall k [c₃] ar h h h
    (insert x ((suffixFromLast tr₁ x).toFinset ∪ (prefixBeforeFirst tr₂ x).toFinset)).card =
      rmmF k i (j + h) := by
  intro h x tr₁ tr₂
  have hnot2 : x ∉ rmmCall k [c₂] ar 0 0 h := fun hm ↦ by
    have := (mem_rmmCall_A_iff ..).mp hm; omega
  have hmem1 : x ∈ rmmCall k [c₁] ar h h 0 :=
    (mem_rmmCall_A_iff ..).mpr ⟨by omega, by omega, by omega, by omega⟩
  have hsuf : suffixFromLast tr₁ x =
      suffixFromLast (rmmCall k [c₁] ar h h 0) x ++
        rmmAddLoop [c₀] [c₁] [] cr 0 h ++ rmmCall k [c₂] ar 0 0 h := by
    dsimp only [tr₁]
    rw [suffixFromLast_append_of_notMem_right hnot2,
      suffixFromLast_append_of_notMem_right (not_mem_rmmAddLoop_A _ _ _ _ _ _ _ _),
      suffixFromLast_append_of_mem_right hmem1]
  rw [card_split_ABT, hsuf]
  dsimp only [x]
  rw [filter_insert_A_A, filter_insert_A_B, filter_insert_A_T]
  have hA : (insert x (((suffixFromLast (rmmCall k [c₁] ar h h 0) x ++
        rmmAddLoop [c₀] [c₁] [] cr 0 h ++ rmmCall k [c₂] ar 0 0 h).toFinset ∪
      (prefixBeforeFirst tr₂ x).toFinset).filter (fun y ↦ isAddrA y = true))).card = 2 * h ^ 2 := by
    simp only [List.toFinset_append, Finset.filter_union, filter_isAddrA_call,
      filter_isAddrA_addLoop, Finset.union_empty]
    have hcov := call_A_cov_pair k c₁ c₃ ar h h 0 h h hi hj
    have heq : insert x ((suffixFromLast (rmmCall k [c₁] ar h h 0) x).toFinset.filter
          (fun y ↦ isAddrA y = true) ∪ rmmBlockA ar 0 h ∪
          (prefixBeforeFirst tr₂ x).toFinset.filter (fun y ↦ isAddrA y = true)) =
        insert x (((suffixFromLast (rmmCall k [c₁] ar h h 0) x).toFinset ∪
          (prefixBeforeFirst tr₂ x).toFinset).filter (fun y ↦ isAddrA y = true)) ∪
          rmmBlockA ar 0 h := by
      rw [Finset.filter_union, Finset.insert_eq, Finset.insert_eq]; ac_rfl
    rw [heq, hcov, Finset.card_union_of_disjoint (rmmBlockA_disjoint_of_range (by omega)),
      rmmBlockA_card, rmmBlockA_card]; ring
  have hB : (((suffixFromLast (rmmCall k [c₁] ar h h 0) x ++
        rmmAddLoop [c₀] [c₁] [] cr 0 h ++ rmmCall k [c₂] ar 0 0 h).toFinset ∪
      (prefixBeforeFirst tr₂ x).toFinset).filter (fun y ↦ isAddrB y = true)).card =
      2 * h ^ 2 + fABPrime k i j := by
    simp only [List.toFinset_append, Finset.filter_union, filter_isAddrB_call,
      filter_isAddrB_addLoop, Finset.union_empty]
    have hsub1 := (child_B_subset_block k c₁ ar h h 0 x).2
    have hsub3 := (child_B_subset_block k c₃ ar h h h x).1
    have hd1 : Disjoint ((suffixFromLast (rmmCall k [c₁] ar h h 0) x).toFinset.filter
        (fun y ↦ isAddrB y = true)) (rmmBlockB 0 h h) :=
      Disjoint.mono_left hsub1 (rmmBlockB_disjoint_of_range (by omega))
    have hd2 : Disjoint ((suffixFromLast (rmmCall k [c₁] ar h h 0) x).toFinset.filter
          (fun y ↦ isAddrB y = true) ∪ rmmBlockB 0 h h)
        ((prefixBeforeFirst tr₂ x).toFinset.filter (fun y ↦ isAddrB y = true)) :=
      Finset.disjoint_union_left.mpr
        ⟨Disjoint.mono hsub1 hsub3 (rmmBlockB_disjoint_of_range (by omega)),
         Disjoint.mono_right hsub3 (rmmBlockB_disjoint_of_range (by omega))⟩
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, rmmBlockB_card]
    have hs := sufA_call_B_card k [c₁] ar h h 0 (i := i) (j := j)
    have hp := preA_call_B_card k [c₃] ar h h h (i := i) (j := j)
    rw [hs, hp, (rmmTrace_A_footprints k hi hj).2.1, (rmmTrace_A_footprints k hi hj).2.2.1]
    have hsum := preABCount_add_sufABCount k hi hj
    dsimp only [h]; omega
  have hT : (((suffixFromLast (rmmCall k [c₁] ar h h 0) x ++
        rmmAddLoop [c₀] [c₁] [] cr 0 h ++ rmmCall k [c₂] ar 0 0 h).toFinset ∪
      (prefixBeforeFirst tr₂ x).toFinset).filter (fun y ↦ isAddrT y = true)).card =
      fTemp k i (j + h) := by
    simp only [List.toFinset_append, Finset.filter_union, filter_isAddrT_call,
      filter_isAddrT_addLoop]
    have heq :
        ((suffixFromLast (rmmCall k [c₁] ar h h 0) x).toFinset.filter (fun y ↦ isAddrT y = true) ∪
          (rmmOutSet [c₀] h ∪ rmmOutSet [c₁] h ∪ rmmOutSetOff [] cr 0 h) ∪ rmmTempSet k [c₂]) ∪
          (prefixBeforeFirst tr₂ x).toFinset.filter (fun y ↦ isAddrT y = true) =
        ((suffixFromLast (rmmCall k [c₁] ar h h 0) x).toFinset.filter (fun y ↦ isAddrT y = true) ∪
          rmmOutSet [c₁] h) ∪ rmmOutSet [c₀] h ∪ rmmTempSet k [c₂] ∪ rmmOutSetOff [] cr 0 h ∪
          (prefixBeforeFirst tr₂ x).toFinset.filter (fun y ↦ isAddrT y = true) := by ac_rfl
    rw [heq]
    dsimp only [h, tr₂]
    have hs1 := (child_T_subset_tempSet k c₁ ar (2 ^ k) (2 ^ k) 0 x).2
    have ho0 := rmmOutSet_subset_rmmTempSet k [c₀]
    have hp3 := (child_T_subset_tempSet k c₃ ar (2 ^ k) (2 ^ k) (2 ^ k) x).1
    have hd : ∀ {a b : Fin 8} {X Y : Finset RmmAddr},
        X ⊆ rmmTempSet k [a] → Y ⊆ rmmTempSet k [b] → a ≠ b → Disjoint X Y :=
      fun hX hY hne ↦ Disjoint.mono hX hY (rmmTempSet_disjoint_siblings (path := []) hne)
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr
            ⟨hd hs1 hp3 h13, hd ho0 hp3 h03⟩,
            hd Finset.Subset.rfl hp3 h23⟩,
          (disj_T_outOff k c₃ cr 0 hp3).symm⟩),
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr
          ⟨disj_T_outOff k c₁ cr 0 hs1, disj_T_outOff k c₀ cr 0 ho0⟩,
          disj_T_outOff k c₂ cr 0 Finset.Subset.rfl⟩),
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨hd hs1 Finset.Subset.rfl h12, hd ho0 Finset.Subset.rfl h02⟩),
      Finset.card_union_of_disjoint (hd hs1 ho0 h01.symm),
      rmmOutSet_card, rmmTempSet_card, rmmOutSetOff_card]
    have hs := sufA_call_T_card k [c₁] ar (2 ^ k) (2 ^ k) 0 (i := i) (j := j)
    have hp := preA_call_T_card k [c₃] ar (2 ^ k) (2 ^ k) (2 ^ k) (i := i) (j := j)
    rw [hs, hp, fTemp_add_right k hj]
    have := (rmmTrace_A_footprints k hi hj).1
    omega
  rw [hA, hB, hT, rmmF_eq_add_fABPrime, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  dsimp only [h]; omega

/-! ### Part 2: Lemmas 7–8 (Input-`B` Reuse Distances on `rmmTrace (k + 1)`) -/

private theorem card_union_5T_2O {k : ℕ} {c₀ c₁ c₂ c₃ c₄ : Fin 8}
    {S T₁ T₂ T₃ P : Finset RmmAddr} {r₁ k₁ r₂ k₂ : ℕ}
    (hS : S ⊆ rmmTempSet k [c₀]) (h1 : T₁ ⊆ rmmTempSet k [c₁]) (h2 : T₂ ⊆ rmmTempSet k [c₂])
    (h3 : T₃ ⊆ rmmTempSet k [c₃]) (hP : P ⊆ rmmTempSet k [c₄])
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃) (h04 : c₀ ≠ c₄)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h14 : c₁ ≠ c₄)
    (h23 : c₂ ≠ c₃) (h24 : c₂ ≠ c₄) (h34 : c₃ ≠ c₄)
    (hO : Disjoint (rmmOutSetOff [] r₁ k₁ (2 ^ k)) (rmmOutSetOff [] r₂ k₂ (2 ^ k))) :
    (S ∪ T₁ ∪ T₂ ∪ T₃ ∪ rmmOutSetOff [] r₁ k₁ (2 ^ k) ∪ rmmOutSetOff [] r₂ k₂ (2 ^ k) ∪ P).card =
      S.card + T₁.card + T₂.card + T₃.card +
        (rmmOutSetOff [] r₁ k₁ (2 ^ k)).card + (rmmOutSetOff [] r₂ k₂ (2 ^ k)).card + P.card := by
  have hd : ∀ {a b : Fin 8} {X Y : Finset RmmAddr},
      X ⊆ rmmTempSet k [a] → Y ⊆ rmmTempSet k [b] → a ≠ b → Disjoint X Y :=
    fun hX hY hne ↦ Disjoint.mono hX hY (rmmTempSet_disjoint_siblings (path := []) hne)
  rw [Finset.card_union_of_disjoint (by
    simp only [Finset.disjoint_union_left]
    exact ⟨⟨⟨⟨⟨hd hS hP h04, hd h1 hP h14⟩, hd h2 hP h24⟩, hd h3 hP h34⟩,
      (disj_T_outOff k c₄ r₁ k₁ hP).symm⟩, (disj_T_outOff k c₄ r₂ k₂ hP).symm⟩),
    Finset.card_union_of_disjoint (by
    simp only [Finset.disjoint_union_left]
    exact ⟨⟨⟨⟨disj_T_outOff k c₀ r₂ k₂ hS, disj_T_outOff k c₁ r₂ k₂ h1⟩,
      disj_T_outOff k c₂ r₂ k₂ h2⟩, disj_T_outOff k c₃ r₂ k₂ h3⟩, hO⟩),
    Finset.card_union_of_disjoint (by
    simp only [Finset.disjoint_union_left]
    exact ⟨⟨⟨disj_T_outOff k c₀ r₁ k₁ hS, disj_T_outOff k c₁ r₁ k₁ h1⟩,
      disj_T_outOff k c₂ r₁ k₁ h2⟩, disj_T_outOff k c₃ r₁ k₁ h3⟩),
    Finset.card_union_of_disjoint (by
    simp only [Finset.disjoint_union_left]
    exact ⟨⟨hd hS h3 h03, hd h1 h3 h13⟩, hd h2 h3 h23⟩),
    Finset.card_union_of_disjoint (by
    simp only [Finset.disjoint_union_left]
    exact ⟨hd hS h2 h02, hd h1 h2 h12⟩),
    Finset.card_union_of_disjoint (hd hS h1 h01)]

private theorem card_union_6T_2O {k : ℕ} {c₀ c' c₁ c₂ c₃ c₄ : Fin 8}
    {S T₀ T₁ T₂ T₃ P : Finset RmmAddr} {r₁ k₁ r₂ k₂ : ℕ}
    (hS : S ⊆ rmmTempSet k [c₀]) (h0 : T₀ ⊆ rmmTempSet k [c']) (h1 : T₁ ⊆ rmmTempSet k [c₁])
    (h2 : T₂ ⊆ rmmTempSet k [c₂]) (h3 : T₃ ⊆ rmmTempSet k [c₃]) (hP : P ⊆ rmmTempSet k [c₄])
    (h0' : c₀ ≠ c') (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃) (h04 : c₀ ≠ c₄)
    (h'1 : c' ≠ c₁) (h'2 : c' ≠ c₂) (h'3 : c' ≠ c₃) (h'4 : c' ≠ c₄)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h14 : c₁ ≠ c₄)
    (h23 : c₂ ≠ c₃) (h24 : c₂ ≠ c₄) (h34 : c₃ ≠ c₄)
    (hO : Disjoint (rmmOutSetOff [] r₁ k₁ (2 ^ k)) (rmmOutSetOff [] r₂ k₂ (2 ^ k))) :
    (S ∪ T₀ ∪ T₁ ∪ T₂ ∪ T₃ ∪ rmmOutSetOff [] r₁ k₁ (2 ^ k) ∪ rmmOutSetOff [] r₂ k₂ (2 ^ k) ∪
        P).card =
      S.card + T₀.card + T₁.card + T₂.card + T₃.card +
        (rmmOutSetOff [] r₁ k₁ (2 ^ k)).card + (rmmOutSetOff [] r₂ k₂ (2 ^ k)).card + P.card := by
  have hd : ∀ {a b : Fin 8} {X Y : Finset RmmAddr},
      X ⊆ rmmTempSet k [a] → Y ⊆ rmmTempSet k [b] → a ≠ b → Disjoint X Y :=
    fun hX hY hne ↦ Disjoint.mono hX hY (rmmTempSet_disjoint_siblings (path := []) hne)
  rw [Finset.card_union_of_disjoint (by
    simp only [Finset.disjoint_union_left]
    exact ⟨⟨⟨⟨⟨⟨hd hS hP h04, hd h0 hP h'4⟩, hd h1 hP h14⟩, hd h2 hP h24⟩, hd h3 hP h34⟩,
      (disj_T_outOff k c₄ r₁ k₁ hP).symm⟩, (disj_T_outOff k c₄ r₂ k₂ hP).symm⟩),
    Finset.card_union_of_disjoint (by
    simp only [Finset.disjoint_union_left]
    exact ⟨⟨⟨⟨⟨disj_T_outOff k c₀ r₂ k₂ hS, disj_T_outOff k c' r₂ k₂ h0⟩,
      disj_T_outOff k c₁ r₂ k₂ h1⟩, disj_T_outOff k c₂ r₂ k₂ h2⟩,
      disj_T_outOff k c₃ r₂ k₂ h3⟩, hO⟩),
    Finset.card_union_of_disjoint (by
    simp only [Finset.disjoint_union_left]
    exact ⟨⟨⟨⟨disj_T_outOff k c₀ r₁ k₁ hS, disj_T_outOff k c' r₁ k₁ h0⟩,
      disj_T_outOff k c₁ r₁ k₁ h1⟩, disj_T_outOff k c₂ r₁ k₁ h2⟩,
      disj_T_outOff k c₃ r₁ k₁ h3⟩),
    Finset.card_union_of_disjoint (by
    simp only [Finset.disjoint_union_left]
    exact ⟨⟨⟨hd hS h3 h03, hd h0 h3 h'3⟩, hd h1 h3 h13⟩, hd h2 h3 h23⟩),
    Finset.card_union_of_disjoint (by
    simp only [Finset.disjoint_union_left]
    exact ⟨⟨hd hS h2 h02, hd h0 h2 h'2⟩, hd h1 h2 h12⟩),
    Finset.card_union_of_disjoint (by
    simp only [Finset.disjoint_union_left]
    exact ⟨hd hS h1 h01, hd h0 h1 h'1⟩),
    Finset.card_union_of_disjoint (hd hS h0 h0')]

theorem rmm_b_reuse_C4 (k : ℕ) {i j : ℕ} (hi : i < 2 ^ k) (hj : j < 2 ^ k) :
    let h := 2 ^ k
    let x := RmmAddr.B i j
    let tr₁ := rmmCall k [0] 0 0 0 0 ++ rmmCall k [1] 0 h h 0 ++
      rmmAddLoop [0] [1] [] 0 0 h ++ rmmCall k [2] 0 0 0 h ++ rmmCall k [3] 0 h h h ++
      rmmAddLoop [2] [3] [] 0 h h
    let tr₂ := rmmCall k [4] h 0 0 0
    (insert x ((suffixFromLast tr₁ x).toFinset ∪ (prefixBeforeFirst tr₂ x).toFinset)).card =
      rmmG k i j := by
  intro h x tr₁ tr₂
  have hnot1 : x ∉ rmmCall k [1] 0 h h 0 := fun hm ↦ by have := (mem_rmmCall_B_iff ..).mp hm; omega
  have hnot2 : x ∉ rmmCall k [2] 0 0 0 h := fun hm ↦ by have := (mem_rmmCall_B_iff ..).mp hm; omega
  have hnot3 : x ∉ rmmCall k [3] 0 h h h := fun hm ↦ by have := (mem_rmmCall_B_iff ..).mp hm; omega
  have hsuf : suffixFromLast tr₁ x =
      suffixFromLast (rmmCall k [0] 0 0 0 0) x ++ rmmCall k [1] 0 h h 0 ++
        rmmAddLoop [0] [1] [] 0 0 h ++ rmmCall k [2] 0 0 0 h ++ rmmCall k [3] 0 h h h ++
        rmmAddLoop [2] [3] [] 0 h h := by
    dsimp only [tr₁]
    rw [suffixFromLast_append_of_notMem_right (not_mem_rmmAddLoop_B _ _ _ _ _ _ _ _),
      suffixFromLast_append_of_notMem_right hnot3,
      suffixFromLast_append_of_notMem_right hnot2,
      suffixFromLast_append_of_notMem_right (not_mem_rmmAddLoop_B _ _ _ _ _ _ _ _),
      suffixFromLast_append_of_notMem_right hnot1]
  rw [card_split_ABT, hsuf]
  dsimp only [x]
  rw [filter_insert_B_A, filter_insert_B_B, filter_insert_B_T]
  have hB : (insert x (((suffixFromLast (rmmCall k [0] 0 0 0 0) x ++ rmmCall k [1] 0 h h 0 ++
        rmmAddLoop [0] [1] [] 0 0 h ++ rmmCall k [2] 0 0 0 h ++ rmmCall k [3] 0 h h h ++
        rmmAddLoop [2] [3] [] 0 h h).toFinset ∪
      (prefixBeforeFirst tr₂ x).toFinset).filter (fun y ↦ isAddrB y = true))).card = 4 * h ^ 2 := by
    simp only [List.toFinset_append, Finset.filter_union, filter_isAddrB_call,
      filter_isAddrB_addLoop, Finset.union_empty]
    have hcov := call_B_cov_pair k 0 4 0 0 h 0 0 0 hi hj
    simp only [Nat.zero_add] at hcov
    exact card_insert_B_quads hcov (by rw [rmmBlockB_quadrants]; simp; ac_rfl)
  have hA : (((suffixFromLast (rmmCall k [0] 0 0 0 0) x ++ rmmCall k [1] 0 h h 0 ++
        rmmAddLoop [0] [1] [] 0 0 h ++ rmmCall k [2] 0 0 0 h ++ rmmCall k [3] 0 h h h ++
        rmmAddLoop [2] [3] [] 0 h h).toFinset ∪
      (prefixBeforeFirst tr₂ x).toFinset).filter (fun y ↦ isAddrA y = true)).card =
      2 * h ^ 2 + gABPrime k i j := by
    simp only [List.toFinset_append, Finset.filter_union, filter_isAddrA_call,
      filter_isAddrA_addLoop, Finset.union_empty]
    have hsub0 := (child_A_subset_block k 0 0 0 0 0 x).2
    have hsub4 := (child_A_subset_block k 4 h 0 0 0 x).1
    have habs := Finset.union_eq_left.mpr hsub0
    have heq : (suffixFromLast (rmmCall k [0] 0 0 0 0) x).toFinset.filter
          (fun y ↦ isAddrA y = true) ∪ rmmBlockA 0 h h ∪ rmmBlockA 0 0 h ∪ rmmBlockA 0 h h ∪
          (prefixBeforeFirst tr₂ x).toFinset.filter (fun y ↦ isAddrA y = true) =
        rmmBlockA 0 0 h ∪ rmmBlockA 0 h h ∪
          (prefixBeforeFirst tr₂ x).toFinset.filter (fun y ↦ isAddrA y = true) := by
      calc _ = (rmmBlockA 0 0 h ∪ (suffixFromLast (rmmCall k [0] 0 0 0 0) x).toFinset.filter
              (fun y ↦ isAddrA y = true)) ∪ (rmmBlockA 0 h h ∪ rmmBlockA 0 h h) ∪
            (prefixBeforeFirst tr₂ x).toFinset.filter (fun y ↦ isAddrA y = true) := by ac_rfl
        _ = _ := by rw [habs, Finset.union_idempotent]
    rw [heq]
    have hd1 := rmmBlockA_disjoint_of_range (ar1 := 0) (ac1 := 0) (ar2 := 0) (ac2 := h) (h := h)
      (by omega)
    have hd2 : Disjoint (rmmBlockA 0 0 h ∪ rmmBlockA 0 h h)
        ((prefixBeforeFirst tr₂ x).toFinset.filter (fun y ↦ isAddrA y = true)) :=
      Finset.disjoint_union_left.mpr
        ⟨Disjoint.mono_right hsub4 (rmmBlockA_disjoint_of_range (by omega)),
         Disjoint.mono_right hsub4 (rmmBlockA_disjoint_of_range (by omega))⟩
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      rmmBlockA_card, rmmBlockA_card]
    have hp := preB_call_A_card k [4] h 0 0 0 (i := i) (j := j)
    simp only [Nat.zero_add] at hp
    rw [hp, (rmmTrace_B_footprints k hi hj).2.1, (gABPrime_quadrants k hi hj).1]; ring
  have hT : (((suffixFromLast (rmmCall k [0] 0 0 0 0) x ++ rmmCall k [1] 0 h h 0 ++
        rmmAddLoop [0] [1] [] 0 0 h ++ rmmCall k [2] 0 0 0 h ++ rmmCall k [3] 0 h h h ++
        rmmAddLoop [2] [3] [] 0 h h).toFinset ∪
      (prefixBeforeFirst tr₂ x).toFinset).filter (fun y ↦ isAddrT y = true)).card =
      gTemp k i j := by
    simp only [List.toFinset_append, Finset.filter_union, filter_isAddrT_call,
      filter_isAddrT_addLoop]
    have hsub1 := Finset.union_eq_left.mpr (rmmOutSet_subset_rmmTempSet k [1])
    have hsub2 := Finset.union_eq_left.mpr (rmmOutSet_subset_rmmTempSet k [2])
    have hsub3 := Finset.union_eq_left.mpr (rmmOutSet_subset_rmmTempSet k [3])
    have heq :
        ((suffixFromLast (rmmCall k [0] 0 0 0 0) x).toFinset.filter (fun y ↦ isAddrT y = true) ∪
          rmmTempSet k [1] ∪ (rmmOutSet [0] h ∪ rmmOutSet [1] h ∪ rmmOutSetOff [] 0 0 h) ∪
          rmmTempSet k [2] ∪ rmmTempSet k [3] ∪
          (rmmOutSet [2] h ∪ rmmOutSet [3] h ∪ rmmOutSetOff [] 0 h h)) ∪
          (prefixBeforeFirst tr₂ x).toFinset.filter (fun y ↦ isAddrT y = true) =
        ((suffixFromLast (rmmCall k [0] 0 0 0 0) x).toFinset.filter (fun y ↦ isAddrT y = true) ∪
          rmmOutSet [0] h) ∪ rmmTempSet k [1] ∪ rmmTempSet k [2] ∪ rmmTempSet k [3] ∪
          rmmOutSetOff [] 0 0 h ∪ rmmOutSetOff [] 0 h h ∪
          (prefixBeforeFirst tr₂ x).toFinset.filter (fun y ↦ isAddrT y = true) := by
      calc _ = ((suffixFromLast (rmmCall k [0] 0 0 0 0) x).toFinset.filter
              (fun y ↦ isAddrT y = true) ∪ rmmOutSet [0] h) ∪
            (rmmTempSet k [1] ∪ rmmOutSet [1] h) ∪ (rmmTempSet k [2] ∪ rmmOutSet [2] h) ∪
            (rmmTempSet k [3] ∪ rmmOutSet [3] h) ∪ rmmOutSetOff [] 0 0 h ∪ rmmOutSetOff [] 0 h h ∪
            (prefixBeforeFirst tr₂ x).toFinset.filter (fun y ↦ isAddrT y = true) := by ac_rfl
        _ = _ := by rw [hsub1, hsub2, hsub3]
    rw [heq]
    have hs0 := (child_T_subset_tempSet k 0 0 0 0 0 x).2
    have hp4 := (child_T_subset_tempSet k 4 h 0 0 0 x).1
    rw [card_union_5T_2O hs0 Finset.Subset.rfl Finset.Subset.rfl Finset.Subset.rfl hp4
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (disj_outOff_00_0h h),
      rmmTempSet_card, rmmTempSet_card, rmmTempSet_card, rmmOutSetOff_card, rmmOutSetOff_card]
    have hs := sufB_call_T_card k [0] 0 0 0 0 (i := i) (j := j)
    have hp := preB_call_T_card k [4] h 0 0 0 (i := i) (j := j)
    simp only [Nat.zero_add] at hs hp
    rw [hs, hp]
    have := (rmmTrace_B_footprints k hi hj).1
    dsimp only [h] at *; omega
  rw [hA, hB, hT, rmmG_eq_add_gABPrime, Nat.mod_eq_of_lt hj]
  dsimp only [h]; omega

theorem rmm_b_reuse_C5 (k : ℕ) {i j : ℕ} (hi : i < 2 ^ k) (hj : j < 2 ^ k) :
    let h := 2 ^ k
    let x := RmmAddr.B (h + i) j
    let tr₁ := rmmCall k [0] 0 0 0 0 ++ rmmCall k [1] 0 h h 0 ++
      rmmAddLoop [0] [1] [] 0 0 h ++ rmmCall k [2] 0 0 0 h ++ rmmCall k [3] 0 h h h ++
      rmmAddLoop [2] [3] [] 0 h h ++ rmmCall k [4] h 0 0 0
    let tr₂ := rmmCall k [5] h h h 0
    (insert x ((suffixFromLast tr₁ x).toFinset ∪ (prefixBeforeFirst tr₂ x).toFinset)).card =
      rmmG k (i + h) j := by
  intro h x tr₁ tr₂
  have hnot2 : x ∉ rmmCall k [2] 0 0 0 h := fun hm ↦ by have := (mem_rmmCall_B_iff ..).mp hm; omega
  have hnot3 : x ∉ rmmCall k [3] 0 h h h := fun hm ↦ by have := (mem_rmmCall_B_iff ..).mp hm; omega
  have hnot4 : x ∉ rmmCall k [4] h 0 0 0 := fun hm ↦ by have := (mem_rmmCall_B_iff ..).mp hm; omega
  have hmem1 : x ∈ rmmCall k [1] 0 h h 0 :=
    (mem_rmmCall_B_iff ..).mpr ⟨by omega, by omega, by omega, by omega⟩
  have hsuf : suffixFromLast tr₁ x =
      suffixFromLast (rmmCall k [1] 0 h h 0) x ++ rmmAddLoop [0] [1] [] 0 0 h ++
        rmmCall k [2] 0 0 0 h ++ rmmCall k [3] 0 h h h ++
        rmmAddLoop [2] [3] [] 0 h h ++ rmmCall k [4] h 0 0 0 := by
    dsimp only [tr₁]
    rw [suffixFromLast_append_of_notMem_right hnot4,
      suffixFromLast_append_of_notMem_right (not_mem_rmmAddLoop_B _ _ _ _ _ _ _ _),
      suffixFromLast_append_of_notMem_right hnot3,
      suffixFromLast_append_of_notMem_right hnot2,
      suffixFromLast_append_of_notMem_right (not_mem_rmmAddLoop_B _ _ _ _ _ _ _ _),
      suffixFromLast_append_of_mem_right hmem1]
  rw [card_split_ABT, hsuf]
  dsimp only [x]
  rw [filter_insert_B_A, filter_insert_B_B, filter_insert_B_T]
  have hB : (insert x (((suffixFromLast (rmmCall k [1] 0 h h 0) x ++ rmmAddLoop [0] [1] [] 0 0 h ++
        rmmCall k [2] 0 0 0 h ++ rmmCall k [3] 0 h h h ++ rmmAddLoop [2] [3] [] 0 h h ++
        rmmCall k [4] h 0 0 0).toFinset ∪
      (prefixBeforeFirst tr₂ x).toFinset).filter (fun y ↦ isAddrB y = true))).card = 4 * h ^ 2 := by
    simp only [List.toFinset_append, Finset.filter_union, filter_isAddrB_call,
      filter_isAddrB_addLoop, Finset.union_empty]
    have hcov := call_B_cov_pair k 1 5 0 h h h h 0 hi hj
    simp only [Nat.zero_add] at hcov
    exact card_insert_B_quads hcov (by rw [rmmBlockB_quadrants]; simp; ac_rfl)
  have hA : (((suffixFromLast (rmmCall k [1] 0 h h 0) x ++ rmmAddLoop [0] [1] [] 0 0 h ++
        rmmCall k [2] 0 0 0 h ++ rmmCall k [3] 0 h h h ++ rmmAddLoop [2] [3] [] 0 h h ++
        rmmCall k [4] h 0 0 0).toFinset ∪
      (prefixBeforeFirst tr₂ x).toFinset).filter (fun y ↦ isAddrA y = true)).card =
      2 * h ^ 2 + gABPrime k (i + h) j := by
    simp only [List.toFinset_append, Finset.filter_union, filter_isAddrA_call,
      filter_isAddrA_addLoop, Finset.union_empty]
    have hsub1 := (child_A_subset_block k 1 0 h h 0 x).2
    have hsub5 := (child_A_subset_block k 5 h h h 0 x).1
    have habs := Finset.union_eq_left.mpr hsub1
    have heq : (suffixFromLast (rmmCall k [1] 0 h h 0) x).toFinset.filter
          (fun y ↦ isAddrA y = true) ∪ rmmBlockA 0 0 h ∪ rmmBlockA 0 h h ∪ rmmBlockA h 0 h ∪
          (prefixBeforeFirst tr₂ x).toFinset.filter (fun y ↦ isAddrA y = true) =
        rmmBlockA 0 0 h ∪ rmmBlockA 0 h h ∪ rmmBlockA h 0 h ∪
          (prefixBeforeFirst tr₂ x).toFinset.filter (fun y ↦ isAddrA y = true) := by
      calc _ = rmmBlockA 0 0 h ∪ (rmmBlockA 0 h h ∪
              (suffixFromLast (rmmCall k [1] 0 h h 0) x).toFinset.filter
                (fun y ↦ isAddrA y = true)) ∪ rmmBlockA h 0 h ∪
            (prefixBeforeFirst tr₂ x).toFinset.filter (fun y ↦ isAddrA y = true) := by ac_rfl
        _ = _ := by rw [habs]
    rw [heq]
    have hd1 := rmmBlockA_disjoint_of_range (ar1 := 0) (ac1 := 0) (ar2 := 0) (ac2 := h) (h := h)
      (by omega)
    have hd2 : Disjoint (rmmBlockA 0 0 h ∪ rmmBlockA 0 h h) (rmmBlockA h 0 h) :=
      Finset.disjoint_union_left.mpr
        ⟨rmmBlockA_disjoint_of_range (by omega), rmmBlockA_disjoint_of_range (by omega)⟩
    have hd3 : Disjoint (rmmBlockA 0 0 h ∪ rmmBlockA 0 h h ∪ rmmBlockA h 0 h)
        ((prefixBeforeFirst tr₂ x).toFinset.filter (fun y ↦ isAddrA y = true)) :=
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
        ⟨Disjoint.mono_right hsub5 (rmmBlockA_disjoint_of_range (by omega)),
         Disjoint.mono_right hsub5 (rmmBlockA_disjoint_of_range (by omega))⟩,
        Disjoint.mono_right hsub5 (rmmBlockA_disjoint_of_range (by omega))⟩
    rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd1, rmmBlockA_card, rmmBlockA_card, rmmBlockA_card]
    have hp := preB_call_A_card k [5] h h h 0 (i := i) (j := j)
    simp only [Nat.zero_add] at hp
    rw [hp, (rmmTrace_B_footprints k hi hj).2.1, (gABPrime_quadrants k hi hj).2.1]
    dsimp only [h]; ring
  have hT : (((suffixFromLast (rmmCall k [1] 0 h h 0) x ++ rmmAddLoop [0] [1] [] 0 0 h ++
        rmmCall k [2] 0 0 0 h ++ rmmCall k [3] 0 h h h ++ rmmAddLoop [2] [3] [] 0 h h ++
        rmmCall k [4] h 0 0 0).toFinset ∪
      (prefixBeforeFirst tr₂ x).toFinset).filter (fun y ↦ isAddrT y = true)).card =
      gTemp k (i + h) j := by
    simp only [List.toFinset_append, Finset.filter_union, filter_isAddrT_call,
      filter_isAddrT_addLoop]
    have hsub2 := Finset.union_eq_left.mpr (rmmOutSet_subset_rmmTempSet k [2])
    have hsub3 := Finset.union_eq_left.mpr (rmmOutSet_subset_rmmTempSet k [3])
    have heq :
        ((suffixFromLast (rmmCall k [1] 0 h h 0) x).toFinset.filter (fun y ↦ isAddrT y = true) ∪
          (rmmOutSet [0] h ∪ rmmOutSet [1] h ∪ rmmOutSetOff [] 0 0 h) ∪ rmmTempSet k [2] ∪
          rmmTempSet k [3] ∪ (rmmOutSet [2] h ∪ rmmOutSet [3] h ∪ rmmOutSetOff [] 0 h h) ∪
          rmmTempSet k [4]) ∪
          (prefixBeforeFirst tr₂ x).toFinset.filter (fun y ↦ isAddrT y = true) =
        ((suffixFromLast (rmmCall k [1] 0 h h 0) x).toFinset.filter (fun y ↦ isAddrT y = true) ∪
          rmmOutSet [1] h) ∪ rmmOutSet [0] h ∪ rmmTempSet k [2] ∪ rmmTempSet k [3] ∪
          rmmTempSet k [4] ∪ rmmOutSetOff [] 0 0 h ∪ rmmOutSetOff [] 0 h h ∪
          (prefixBeforeFirst tr₂ x).toFinset.filter (fun y ↦ isAddrT y = true) := by
      calc _ = ((suffixFromLast (rmmCall k [1] 0 h h 0) x).toFinset.filter
              (fun y ↦ isAddrT y = true) ∪ rmmOutSet [1] h) ∪ rmmOutSet [0] h ∪
            (rmmTempSet k [2] ∪ rmmOutSet [2] h) ∪ (rmmTempSet k [3] ∪ rmmOutSet [3] h) ∪
            rmmTempSet k [4] ∪ rmmOutSetOff [] 0 0 h ∪ rmmOutSetOff [] 0 h h ∪
            (prefixBeforeFirst tr₂ x).toFinset.filter (fun y ↦ isAddrT y = true) := by ac_rfl
        _ = _ := by rw [hsub2, hsub3]
    rw [heq]
    have hs1 := (child_T_subset_tempSet k 1 0 h h 0 x).2
    have ho0 := rmmOutSet_subset_rmmTempSet k [0]
    have hp5 := (child_T_subset_tempSet k 5 h h h 0 x).1
    rw [card_union_6T_2O hs1 ho0 Finset.Subset.rfl Finset.Subset.rfl Finset.Subset.rfl hp5
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (disj_outOff_00_0h h),
      rmmOutSet_card, rmmTempSet_card, rmmTempSet_card, rmmTempSet_card,
      rmmOutSetOff_card, rmmOutSetOff_card]
    have hs := sufB_call_T_card k [1] 0 h h 0 (i := i) (j := j)
    have hp := preB_call_T_card k [5] h h h 0 (i := i) (j := j)
    simp only [Nat.zero_add] at hs hp
    rw [hs, hp, gTemp_add_bottom k hi]
    have := (rmmTrace_B_footprints k hi hj).1
    dsimp only [h] at *; omega
  rw [hA, hB, hT, rmmG_eq_add_gABPrime, Nat.mod_eq_of_lt hj]
  dsimp only [h]; omega

theorem rmm_b_reuse_C6 (k : ℕ) {i j : ℕ} (hi : i < 2 ^ k) (hj : j < 2 ^ k) :
    let h := 2 ^ k
    let x := RmmAddr.B i (h + j)
    let tr₁ := rmmCall k [0] 0 0 0 0 ++ rmmCall k [1] 0 h h 0 ++
      rmmAddLoop [0] [1] [] 0 0 h ++ rmmCall k [2] 0 0 0 h ++ rmmCall k [3] 0 h h h ++
      rmmAddLoop [2] [3] [] 0 h h ++ rmmCall k [4] h 0 0 0 ++ rmmCall k [5] h h h 0 ++
      rmmAddLoop [4] [5] [] h 0 h
    let tr₂ := rmmCall k [6] h 0 0 h
    (insert x ((suffixFromLast tr₁ x).toFinset ∪ (prefixBeforeFirst tr₂ x).toFinset)).card =
      rmmG k i (j + h) := by
  intro h x tr₁ tr₂
  have hnot3 : x ∉ rmmCall k [3] 0 h h h := fun hm ↦ by have := (mem_rmmCall_B_iff ..).mp hm; omega
  have hnot4 : x ∉ rmmCall k [4] h 0 0 0 := fun hm ↦ by have := (mem_rmmCall_B_iff ..).mp hm; omega
  have hnot5 : x ∉ rmmCall k [5] h h h 0 := fun hm ↦ by have := (mem_rmmCall_B_iff ..).mp hm; omega
  have hmem2 : x ∈ rmmCall k [2] 0 0 0 h :=
    (mem_rmmCall_B_iff ..).mpr ⟨by omega, by omega, by omega, by omega⟩
  have hsuf : suffixFromLast tr₁ x =
      suffixFromLast (rmmCall k [2] 0 0 0 h) x ++ rmmCall k [3] 0 h h h ++
        rmmAddLoop [2] [3] [] 0 h h ++ rmmCall k [4] h 0 0 0 ++ rmmCall k [5] h h h 0 ++
        rmmAddLoop [4] [5] [] h 0 h := by
    dsimp only [tr₁]
    rw [suffixFromLast_append_of_notMem_right (not_mem_rmmAddLoop_B _ _ _ _ _ _ _ _),
      suffixFromLast_append_of_notMem_right hnot5,
      suffixFromLast_append_of_notMem_right hnot4,
      suffixFromLast_append_of_notMem_right (not_mem_rmmAddLoop_B _ _ _ _ _ _ _ _),
      suffixFromLast_append_of_notMem_right hnot3,
      suffixFromLast_append_of_mem_right hmem2]
  rw [card_split_ABT, hsuf]
  dsimp only [x]
  rw [filter_insert_B_A, filter_insert_B_B, filter_insert_B_T]
  have hB : (insert x (((suffixFromLast (rmmCall k [2] 0 0 0 h) x ++ rmmCall k [3] 0 h h h ++
        rmmAddLoop [2] [3] [] 0 h h ++ rmmCall k [4] h 0 0 0 ++ rmmCall k [5] h h h 0 ++
        rmmAddLoop [4] [5] [] h 0 h).toFinset ∪
      (prefixBeforeFirst tr₂ x).toFinset).filter (fun y ↦ isAddrB y = true))).card = 4 * h ^ 2 := by
    simp only [List.toFinset_append, Finset.filter_union, filter_isAddrB_call,
      filter_isAddrB_addLoop, Finset.union_empty]
    have hcov := call_B_cov_pair k 2 6 0 0 h 0 0 h hi hj
    simp only [Nat.zero_add] at hcov
    exact card_insert_B_quads hcov (by rw [rmmBlockB_quadrants]; simp; ac_rfl)
  have hA : (((suffixFromLast (rmmCall k [2] 0 0 0 h) x ++ rmmCall k [3] 0 h h h ++
        rmmAddLoop [2] [3] [] 0 h h ++ rmmCall k [4] h 0 0 0 ++ rmmCall k [5] h h h 0 ++
        rmmAddLoop [4] [5] [] h 0 h).toFinset ∪
      (prefixBeforeFirst tr₂ x).toFinset).filter (fun y ↦ isAddrA y = true)).card =
      2 * h ^ 2 + gABPrime k i (j + h) := by
    simp only [List.toFinset_append, Finset.filter_union, filter_isAddrA_call,
      filter_isAddrA_addLoop, Finset.union_empty]
    have hsub2 := (child_A_subset_block k 2 0 0 0 h x).2
    have hsub6 := (child_A_subset_block k 6 h 0 0 h x).1
    have habs := Finset.union_eq_left.mpr hsub6
    have heq : (suffixFromLast (rmmCall k [2] 0 0 0 h) x).toFinset.filter
          (fun y ↦ isAddrA y = true) ∪ rmmBlockA 0 h h ∪ rmmBlockA h 0 h ∪ rmmBlockA h h h ∪
          (prefixBeforeFirst tr₂ x).toFinset.filter (fun y ↦ isAddrA y = true) =
        (suffixFromLast (rmmCall k [2] 0 0 0 h) x).toFinset.filter (fun y ↦ isAddrA y = true) ∪
          rmmBlockA 0 h h ∪ rmmBlockA h 0 h ∪ rmmBlockA h h h := by
      calc _ = (suffixFromLast (rmmCall k [2] 0 0 0 h) x).toFinset.filter
              (fun y ↦ isAddrA y = true) ∪ rmmBlockA 0 h h ∪
            (rmmBlockA h 0 h ∪ (prefixBeforeFirst tr₂ x).toFinset.filter
              (fun y ↦ isAddrA y = true)) ∪ rmmBlockA h h h := by ac_rfl
        _ = _ := by rw [habs]
    rw [heq]
    have hd1 : Disjoint ((suffixFromLast (rmmCall k [2] 0 0 0 h) x).toFinset.filter
        (fun y ↦ isAddrA y = true)) (rmmBlockA 0 h h) :=
      Disjoint.mono_left hsub2 (rmmBlockA_disjoint_of_range (by omega))
    have hd2 : Disjoint ((suffixFromLast (rmmCall k [2] 0 0 0 h) x).toFinset.filter
          (fun y ↦ isAddrA y = true) ∪ rmmBlockA 0 h h) (rmmBlockA h 0 h) :=
      Finset.disjoint_union_left.mpr
        ⟨Disjoint.mono_left hsub2 (rmmBlockA_disjoint_of_range (by omega)),
         rmmBlockA_disjoint_of_range (by omega)⟩
    have hd3 : Disjoint ((suffixFromLast (rmmCall k [2] 0 0 0 h) x).toFinset.filter
          (fun y ↦ isAddrA y = true) ∪ rmmBlockA 0 h h ∪ rmmBlockA h 0 h) (rmmBlockA h h h) :=
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
        ⟨Disjoint.mono_left hsub2 (rmmBlockA_disjoint_of_range (by omega)),
         rmmBlockA_disjoint_of_range (by omega)⟩,
        rmmBlockA_disjoint_of_range (by omega)⟩
    rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd1, rmmBlockA_card, rmmBlockA_card, rmmBlockA_card]
    have hs := sufB_call_A_card k [2] 0 0 0 h (i := i) (j := j)
    simp only [Nat.zero_add] at hs
    rw [hs, (rmmTrace_B_footprints k hi hj).2.2.1, (gABPrime_quadrants k hi hj).2.2.1]
    dsimp only [h]; ring
  have hT : (((suffixFromLast (rmmCall k [2] 0 0 0 h) x ++ rmmCall k [3] 0 h h h ++
        rmmAddLoop [2] [3] [] 0 h h ++ rmmCall k [4] h 0 0 0 ++ rmmCall k [5] h h h 0 ++
        rmmAddLoop [4] [5] [] h 0 h).toFinset ∪
      (prefixBeforeFirst tr₂ x).toFinset).filter (fun y ↦ isAddrT y = true)).card =
      gTemp k i j := by
    simp only [List.toFinset_append, Finset.filter_union, filter_isAddrT_call,
      filter_isAddrT_addLoop]
    have hsub3 := Finset.union_eq_left.mpr (rmmOutSet_subset_rmmTempSet k [3])
    have hsub4 := Finset.union_eq_left.mpr (rmmOutSet_subset_rmmTempSet k [4])
    have hsub5 := Finset.union_eq_left.mpr (rmmOutSet_subset_rmmTempSet k [5])
    have heq :
        ((suffixFromLast (rmmCall k [2] 0 0 0 h) x).toFinset.filter (fun y ↦ isAddrT y = true) ∪
          rmmTempSet k [3] ∪ (rmmOutSet [2] h ∪ rmmOutSet [3] h ∪ rmmOutSetOff [] 0 h h) ∪
          rmmTempSet k [4] ∪ rmmTempSet k [5] ∪
          (rmmOutSet [4] h ∪ rmmOutSet [5] h ∪ rmmOutSetOff [] h 0 h)) ∪
          (prefixBeforeFirst tr₂ x).toFinset.filter (fun y ↦ isAddrT y = true) =
        ((suffixFromLast (rmmCall k [2] 0 0 0 h) x).toFinset.filter (fun y ↦ isAddrT y = true) ∪
          rmmOutSet [2] h) ∪ rmmTempSet k [3] ∪ rmmTempSet k [4] ∪ rmmTempSet k [5] ∪
          rmmOutSetOff [] 0 h h ∪ rmmOutSetOff [] h 0 h ∪
          (prefixBeforeFirst tr₂ x).toFinset.filter (fun y ↦ isAddrT y = true) := by
      calc _ = ((suffixFromLast (rmmCall k [2] 0 0 0 h) x).toFinset.filter
              (fun y ↦ isAddrT y = true) ∪ rmmOutSet [2] h) ∪
            (rmmTempSet k [3] ∪ rmmOutSet [3] h) ∪ (rmmTempSet k [4] ∪ rmmOutSet [4] h) ∪
            (rmmTempSet k [5] ∪ rmmOutSet [5] h) ∪ rmmOutSetOff [] 0 h h ∪ rmmOutSetOff [] h 0 h ∪
            (prefixBeforeFirst tr₂ x).toFinset.filter (fun y ↦ isAddrT y = true) := by ac_rfl
        _ = _ := by rw [hsub3, hsub4, hsub5]
    rw [heq]
    have hs2 := (child_T_subset_tempSet k 2 0 0 0 h x).2
    have hp6 := (child_T_subset_tempSet k 6 h 0 0 h x).1
    rw [card_union_5T_2O hs2 Finset.Subset.rfl Finset.Subset.rfl Finset.Subset.rfl hp6
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (disj_outOff_0h_h0 h),
      rmmTempSet_card, rmmTempSet_card, rmmTempSet_card, rmmOutSetOff_card, rmmOutSetOff_card]
    have hs := sufB_call_T_card k [2] 0 0 0 h (i := i) (j := j)
    have hp := preB_call_T_card k [6] h 0 0 h (i := i) (j := j)
    simp only [Nat.zero_add] at hs hp
    rw [hs, hp]
    have := (rmmTrace_B_footprints k hi hj).1
    dsimp only [h] at *; omega
  rw [hA, hB, hT, rmmG_eq_add_gABPrime, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  dsimp only [h]; omega

theorem rmm_b_reuse_C7 (k : ℕ) {i j : ℕ} (hi : i < 2 ^ k) (hj : j < 2 ^ k) :
    let h := 2 ^ k
    let x := RmmAddr.B (h + i) (h + j)
    let tr₁ := rmmCall k [0] 0 0 0 0 ++ rmmCall k [1] 0 h h 0 ++
      rmmAddLoop [0] [1] [] 0 0 h ++ rmmCall k [2] 0 0 0 h ++ rmmCall k [3] 0 h h h ++
      rmmAddLoop [2] [3] [] 0 h h ++ rmmCall k [4] h 0 0 0 ++ rmmCall k [5] h h h 0 ++
      rmmAddLoop [4] [5] [] h 0 h ++ rmmCall k [6] h 0 0 h
    let tr₂ := rmmCall k [7] h h h h
    (insert x ((suffixFromLast tr₁ x).toFinset ∪ (prefixBeforeFirst tr₂ x).toFinset)).card =
      rmmG k (i + h) (j + h) := by
  intro h x tr₁ tr₂
  have hnot4 : x ∉ rmmCall k [4] h 0 0 0 := fun hm ↦ by have := (mem_rmmCall_B_iff ..).mp hm; omega
  have hnot5 : x ∉ rmmCall k [5] h h h 0 := fun hm ↦ by have := (mem_rmmCall_B_iff ..).mp hm; omega
  have hnot6 : x ∉ rmmCall k [6] h 0 0 h := fun hm ↦ by have := (mem_rmmCall_B_iff ..).mp hm; omega
  have hmem3 : x ∈ rmmCall k [3] 0 h h h :=
    (mem_rmmCall_B_iff ..).mpr ⟨by omega, by omega, by omega, by omega⟩
  have hsuf : suffixFromLast tr₁ x =
      suffixFromLast (rmmCall k [3] 0 h h h) x ++ rmmAddLoop [2] [3] [] 0 h h ++
        rmmCall k [4] h 0 0 0 ++ rmmCall k [5] h h h 0 ++
        rmmAddLoop [4] [5] [] h 0 h ++ rmmCall k [6] h 0 0 h := by
    dsimp only [tr₁]
    rw [suffixFromLast_append_of_notMem_right hnot6,
      suffixFromLast_append_of_notMem_right (not_mem_rmmAddLoop_B _ _ _ _ _ _ _ _),
      suffixFromLast_append_of_notMem_right hnot5,
      suffixFromLast_append_of_notMem_right hnot4,
      suffixFromLast_append_of_notMem_right (not_mem_rmmAddLoop_B _ _ _ _ _ _ _ _),
      suffixFromLast_append_of_mem_right hmem3]
  rw [card_split_ABT, hsuf]
  dsimp only [x]
  rw [filter_insert_B_A, filter_insert_B_B, filter_insert_B_T]
  have hB : (insert x (((suffixFromLast (rmmCall k [3] 0 h h h) x ++ rmmAddLoop [2] [3] [] 0 h h ++
        rmmCall k [4] h 0 0 0 ++ rmmCall k [5] h h h 0 ++ rmmAddLoop [4] [5] [] h 0 h ++
        rmmCall k [6] h 0 0 h).toFinset ∪
      (prefixBeforeFirst tr₂ x).toFinset).filter (fun y ↦ isAddrB y = true))).card = 4 * h ^ 2 := by
    simp only [List.toFinset_append, Finset.filter_union, filter_isAddrB_call,
      filter_isAddrB_addLoop, Finset.union_empty]
    have hcov := call_B_cov_pair k 3 7 0 h h h h h hi hj
    exact card_insert_B_quads hcov (by rw [rmmBlockB_quadrants]; simp; ac_rfl)
  have hA : (((suffixFromLast (rmmCall k [3] 0 h h h) x ++ rmmAddLoop [2] [3] [] 0 h h ++
        rmmCall k [4] h 0 0 0 ++ rmmCall k [5] h h h 0 ++ rmmAddLoop [4] [5] [] h 0 h ++
        rmmCall k [6] h 0 0 h).toFinset ∪
      (prefixBeforeFirst tr₂ x).toFinset).filter (fun y ↦ isAddrA y = true)).card =
      2 * h ^ 2 + gABPrime k (i + h) (j + h) := by
    simp only [List.toFinset_append, Finset.filter_union, filter_isAddrA_call,
      filter_isAddrA_addLoop, Finset.union_empty]
    have hsub3 := (child_A_subset_block k 3 0 h h h x).2
    have hsub7 := (child_A_subset_block k 7 h h h h x).1
    have habs := Finset.union_eq_left.mpr hsub7
    have heq : (suffixFromLast (rmmCall k [3] 0 h h h) x).toFinset.filter
          (fun y ↦ isAddrA y = true) ∪ rmmBlockA h 0 h ∪ rmmBlockA h h h ∪ rmmBlockA h 0 h ∪
          (prefixBeforeFirst tr₂ x).toFinset.filter (fun y ↦ isAddrA y = true) =
        (suffixFromLast (rmmCall k [3] 0 h h h) x).toFinset.filter (fun y ↦ isAddrA y = true) ∪
          rmmBlockA h 0 h ∪ rmmBlockA h h h := by
      calc _ = (suffixFromLast (rmmCall k [3] 0 h h h) x).toFinset.filter
              (fun y ↦ isAddrA y = true) ∪ (rmmBlockA h 0 h ∪ rmmBlockA h 0 h) ∪
            (rmmBlockA h h h ∪ (prefixBeforeFirst tr₂ x).toFinset.filter
              (fun y ↦ isAddrA y = true)) := by ac_rfl
        _ = _ := by rw [Finset.union_idempotent, habs]
    rw [heq]
    have hd1 : Disjoint ((suffixFromLast (rmmCall k [3] 0 h h h) x).toFinset.filter
        (fun y ↦ isAddrA y = true)) (rmmBlockA h 0 h) :=
      Disjoint.mono_left hsub3 (rmmBlockA_disjoint_of_range (by omega))
    have hd2 : Disjoint ((suffixFromLast (rmmCall k [3] 0 h h h) x).toFinset.filter
          (fun y ↦ isAddrA y = true) ∪ rmmBlockA h 0 h) (rmmBlockA h h h) :=
      Finset.disjoint_union_left.mpr
        ⟨Disjoint.mono_left hsub3 (rmmBlockA_disjoint_of_range (by omega)),
         rmmBlockA_disjoint_of_range (by omega)⟩
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      rmmBlockA_card, rmmBlockA_card]
    have hs := sufB_call_A_card k [3] 0 h h h (i := i) (j := j)
    rw [hs, (rmmTrace_B_footprints k hi hj).2.2.1, (gABPrime_quadrants k hi hj).2.2.2]
    dsimp only [h]; ring
  have hT : (((suffixFromLast (rmmCall k [3] 0 h h h) x ++ rmmAddLoop [2] [3] [] 0 h h ++
        rmmCall k [4] h 0 0 0 ++ rmmCall k [5] h h h 0 ++ rmmAddLoop [4] [5] [] h 0 h ++
        rmmCall k [6] h 0 0 h).toFinset ∪
      (prefixBeforeFirst tr₂ x).toFinset).filter (fun y ↦ isAddrT y = true)).card =
      gTemp k (i + h) j := by
    simp only [List.toFinset_append, Finset.filter_union, filter_isAddrT_call,
      filter_isAddrT_addLoop]
    have hsub4 := Finset.union_eq_left.mpr (rmmOutSet_subset_rmmTempSet k [4])
    have hsub5 := Finset.union_eq_left.mpr (rmmOutSet_subset_rmmTempSet k [5])
    have heq :
        ((suffixFromLast (rmmCall k [3] 0 h h h) x).toFinset.filter (fun y ↦ isAddrT y = true) ∪
          (rmmOutSet [2] h ∪ rmmOutSet [3] h ∪ rmmOutSetOff [] 0 h h) ∪ rmmTempSet k [4] ∪
          rmmTempSet k [5] ∪ (rmmOutSet [4] h ∪ rmmOutSet [5] h ∪ rmmOutSetOff [] h 0 h) ∪
          rmmTempSet k [6]) ∪
          (prefixBeforeFirst tr₂ x).toFinset.filter (fun y ↦ isAddrT y = true) =
        ((suffixFromLast (rmmCall k [3] 0 h h h) x).toFinset.filter (fun y ↦ isAddrT y = true) ∪
          rmmOutSet [3] h) ∪ rmmOutSet [2] h ∪ rmmTempSet k [4] ∪ rmmTempSet k [5] ∪
          rmmTempSet k [6] ∪ rmmOutSetOff [] 0 h h ∪ rmmOutSetOff [] h 0 h ∪
          (prefixBeforeFirst tr₂ x).toFinset.filter (fun y ↦ isAddrT y = true) := by
      calc _ = ((suffixFromLast (rmmCall k [3] 0 h h h) x).toFinset.filter
              (fun y ↦ isAddrT y = true) ∪ rmmOutSet [3] h) ∪ rmmOutSet [2] h ∪
            (rmmTempSet k [4] ∪ rmmOutSet [4] h) ∪ (rmmTempSet k [5] ∪ rmmOutSet [5] h) ∪
            rmmTempSet k [6] ∪ rmmOutSetOff [] 0 h h ∪ rmmOutSetOff [] h 0 h ∪
            (prefixBeforeFirst tr₂ x).toFinset.filter (fun y ↦ isAddrT y = true) := by ac_rfl
        _ = _ := by rw [hsub4, hsub5]
    rw [heq]
    have hs3 := (child_T_subset_tempSet k 3 0 h h h x).2
    have ho2 := rmmOutSet_subset_rmmTempSet k [2]
    have hp7 := (child_T_subset_tempSet k 7 h h h h x).1
    rw [card_union_6T_2O hs3 ho2 Finset.Subset.rfl Finset.Subset.rfl Finset.Subset.rfl hp7
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (disj_outOff_0h_h0 h),
      rmmOutSet_card, rmmTempSet_card, rmmTempSet_card, rmmTempSet_card,
      rmmOutSetOff_card, rmmOutSetOff_card]
    have hs := sufB_call_T_card k [3] 0 h h h (i := i) (j := j)
    have hp := preB_call_T_card k [7] h h h h (i := i) (j := j)
    rw [hs, hp, gTemp_add_bottom k hi]
    have := (rmmTrace_B_footprints k hi hj).1
    dsimp only [h] at *; omega
  rw [hA, hB, hT, rmmG_eq_add_gABPrime, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  dsimp only [h]; omega

end RmmTheorem2Helpers

end Papers.arxiv_2203_02536
