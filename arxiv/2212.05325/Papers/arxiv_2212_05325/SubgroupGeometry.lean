module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irina Il'inskaya, "Description of the class
   of probability measures on the group ${\mathbb Z}_2^3$ that have a trivial equivalence
   class", arXiv:2212.05325, https://arxiv.org/abs/2212.05325. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_05325.Defs
public import Papers.arxiv_2212_05325.Subgroups

import Papers.arxiv_2212_05325.WalshFourier

/-!
# Subgroup Incidence Geometry and Concrete Diagrams on $\mathbb{Z}_2^3$

This module proves Lemma 1 (items 1–4) describing incidences between the order-$2$ subgroups
$\mathfrak{A}_1$ and the order-$4$ subgroups $\mathfrak{A}_2$ of $\mathbb{Z}_2^3$, verifies the
concrete cube diagrams (Figures 1 and 2), and establishes the explicit pairwise mass condition
for $W(H_1, K_1)$.

## Main declarations

* `H1_sup_A2_eq`: concrete verification of Figure 2 (`H₁ ≤ L ↔ L = K₃ ∨ L = K₂ ∨ L = K₄`).
* `lemma1_part1`..`lemma1_part4`: incidence counts and intersections between $\mathfrak{A}_1$
  and $\mathfrak{A}_2$.
* `fig1_unique_z2`: concrete verification of Figure 1 (`z₂ = x₅`).
* `inW_H1_K1_iff`: concrete characterization of $W(H_1, K_1)$.

## Source correspondence

* `main.tex`, Section 2 (Lemma 1, Figures 1–2, Definition 6).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_05325

open MeasureTheory

section IncidenceGeometry

private lemma x₀_eq_zero : x₀ = 0 := by decide

private lemma mkTwoCarrier_le_iff {H : AddSubgroup Z2Cube} {g : Z2Cube}
    (hH : ∀ x : Z2Cube, x ∈ H ↔ x = x₀ ∨ x = g) (L : AddSubgroup Z2Cube) :
    H ≤ L ↔ g ∈ L := by
  constructor
  · intro h
    exact h ((hH g).mpr (Or.inr rfl))
  · intro hgL x hx
    rcases (hH x).mp hx with rfl | rfl
    · exact x₀_eq_zero ▸ L.zero_mem
    · exact hgL

private lemma mkFourSubgroup_mem_A2 {a b : Z2Cube} (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hab : a ≠ b) :
    ∃ K ∈ A2, ∀ x : Z2Cube, x ∈ K ↔ x = x₀ ∨ x = a ∨ x = b ∨ x = a + b := by
  have hK : ∀ (K : AddSubgroup Z2Cube), (∀ x, x ∈ K ↔ x = x₀ ∨ x = a ∨ x = b ∨ x = a + b) →
      K ∈ A2 := by
    intro K hmem
    have h0a : x₀ ≠ a := by rwa [x₀_eq_zero, ne_comm]
    have h0b : x₀ ≠ b := by rwa [x₀_eq_zero, ne_comm]
    have hab0 : a + b ≠ 0 := by
      intro h
      apply hab
      calc a = (a + b) + b := (z2Pow_add_cancel_right a b).symm
        _ = 0 + b := by rw [h]
        _ = b := zero_add b
    have h0ab : x₀ ≠ a + b := by rwa [x₀_eq_zero, ne_comm]
    have ha_ab : a ≠ a + b := by
      intro h
      apply hb0
      calc b = a + (a + b) := by rw [← add_assoc, z2Pow_add_self, zero_add]
        _ = 0 := by rw [← h, z2Pow_add_self]
    have hb_ab : b ≠ a + b := by
      intro h
      apply ha0
      calc a = (a + b) + b := by rw [add_assoc, z2Pow_add_self, add_zero]
        _ = 0 := by rw [← h, z2Pow_add_self]
    have hcarr : subgroupCarrier K = {x₀, a, b, a + b} := by
      ext x
      simp only [mem_subgroupCarrier_iff, Finset.mem_insert, Finset.mem_singleton]
      exact hmem x
    rw [mem_A2_iff_card, hcarr]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton] <;>
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] <;>
      tauto
  let K : AddSubgroup Z2Cube :=
    { carrier := {x₀, a, b, a + b}
      zero_mem' := Or.inl x₀_eq_zero.symm
      add_mem' := by
        have hx0a : x₀ + a = a := by rw [x₀_eq_zero, zero_add]
        have hx0b : x₀ + b = b := by rw [x₀_eq_zero, zero_add]
        have hx0ab : x₀ + (a + b) = a + b := by rw [x₀_eq_zero, zero_add]
        have hax0 : a + x₀ = a := by rw [x₀_eq_zero, add_zero]
        have hbx0 : b + x₀ = b := by rw [x₀_eq_zero, add_zero]
        have habx0 : (a + b) + x₀ = a + b := by rw [x₀_eq_zero, add_zero]
        have haa : a + a = x₀ := (z2Pow_add_self a).trans x₀_eq_zero.symm
        have hbb : b + b = x₀ := (z2Pow_add_self b).trans x₀_eq_zero.symm
        have habab : (a + b) + (a + b) = x₀ := (z2Pow_add_self (a + b)).trans x₀_eq_zero.symm
        have hac : a + (a + b) = b := by rw [← add_assoc, z2Pow_add_self, zero_add]
        have hbc : b + (a + b) = a := by rw [add_comm b, add_assoc, z2Pow_add_self, add_zero]
        rintro u v hu hv
        rcases hu with rfl | hu | hu | hu <;> rcases hv with rfl | hv | hv | hv
        · exact Or.inl (by decide)
        · exact Or.inr (Or.inl (by rw [hv, hx0a]))
        · exact Or.inr (Or.inr (Or.inl (by rw [hv, hx0b])))
        · exact Or.inr (Or.inr (Or.inr (by rw [hv, hx0ab]; rfl)))
        · exact Or.inr (Or.inl (by rw [hu, hax0]))
        · exact Or.inl (by rw [hu, hv, haa])
        · exact Or.inr (Or.inr (Or.inr (by rw [hu, hv]; rfl)))
        · exact Or.inr (Or.inr (Or.inl (by rw [hu, hv, hac])))
        · exact Or.inr (Or.inr (Or.inl (by rw [hu, hbx0])))
        · exact Or.inr (Or.inr (Or.inr (by rw [hu, hv, add_comm]; rfl)))
        · exact Or.inl (by rw [hu, hv, hbb])
        · exact Or.inr (Or.inl (by rw [hu, hv, hbc]))
        · exact Or.inr (Or.inr (Or.inr (by rw [hu, habx0]; rfl)))
        · exact Or.inr (Or.inr (Or.inl (by rw [hu, hv, add_comm (a + b) a, hac])))
        · exact Or.inr (Or.inl (by rw [hu, hv, add_comm (a + b) b, hbc]))
        · exact Or.inl (by rw [hu, hv, habab])
      neg_mem' := fun {u} hu ↦ by rwa [z2Pow_neg_eq_self] }
  exact ⟨K, hK K (fun _ ↦ Iff.rfl), fun _ ↦ Iff.rfl⟩

private lemma exists_nonzero_mem_of_mem_A1 {H : AddSubgroup Z2Cube} (hH : H ∈ A1) :
    ∃ g ∈ H, g ≠ 0 ∧ ∀ x ∈ H, x = 0 ∨ x = g := by
  have hcard : (subgroupCarrier H).card = 2 := (mem_A1_iff_card H).mp hH
  obtain ⟨u, v, huv, huv_eq⟩ := Finset.card_eq_two.mp hcard
  have h0 : (0 : Z2Cube) ∈ subgroupCarrier H := by simp
  rw [huv_eq, Finset.mem_insert, Finset.mem_singleton] at h0
  rcases h0 with rfl | rfl
  · refine ⟨v, ?_, huv.symm, fun x hx ↦ ?_⟩
    · have : v ∈ subgroupCarrier H := by simp [huv_eq]
      exact (mem_subgroupCarrier_iff H v).mp this
    · have : x ∈ subgroupCarrier H := (mem_subgroupCarrier_iff H x).mpr hx
      rw [huv_eq, Finset.mem_insert, Finset.mem_singleton] at this
      exact this
  · refine ⟨u, ?_, huv, fun x hx ↦ ?_⟩
    · have : u ∈ subgroupCarrier H := by simp [huv_eq]
      exact (mem_subgroupCarrier_iff H u).mp this
    · have : x ∈ subgroupCarrier H := (mem_subgroupCarrier_iff H x).mpr hx
      rw [huv_eq, Finset.mem_insert, Finset.mem_singleton] at this
      exact this.symm

private lemma addSubgroup_eq_of_le_of_card_eq {H L : AddSubgroup Z2Cube} (hle : H ≤ L)
    (hcard : (subgroupCarrier H).card = (subgroupCarrier L).card) : H = L := by
  have hsub : subgroupCarrier H ⊆ subgroupCarrier L := fun x hx ↦
    (mem_subgroupCarrier_iff L x).mpr (hle ((mem_subgroupCarrier_iff H x).mp hx))
  have hcarr := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
  ext x
  have hx : x ∈ subgroupCarrier H ↔ x ∈ subgroupCarrier L := by rw [hcarr]
  simpa using hx

private lemma card_three_of_ne {α : Type*} [DecidableEq α] {a₁ a₂ a₃ : α}
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃) :
    ({a₁, a₂, a₃} : Finset α).card = 3 := by
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] <;>
    tauto

private lemma card_four_of_ne {α : Type*} [DecidableEq α] {a₁ a₂ a₃ a₄ : α}
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h14 : a₁ ≠ a₄) (h23 : a₂ ≠ a₃) (h24 : a₂ ≠ a₄)
    (h34 : a₃ ≠ a₄) :
    ({a₁, a₂, a₃, a₄} : Finset α).card = 4 := by
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton] <;>
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] <;>
    tauto

private lemma ne_of_mem_notMem {H L : AddSubgroup Z2Cube} (x : Z2Cube) (hxH : x ∈ H)
    (hxL : x ∉ L) : H ≠ L :=
  fun h ↦ hxL (h ▸ hxH)

private lemma mem_iff_or_three {g : Z2Cube} {L₁ L₂ L₃ : AddSubgroup Z2Cube}
    (hgL₁ : g ∈ L₁) (hgL₂ : g ∈ L₂) (hgL₃ : g ∈ L₃) (K : AddSubgroup Z2Cube)
    (h : (K = L₁ ∨ K = L₂ ∨ K = L₃) ∨ g ∉ K) :
    g ∈ K ↔ K = L₁ ∨ K = L₂ ∨ K = L₃ := by
  rcases h with hmem | hnot
  · refine ⟨fun _ ↦ hmem, ?_⟩
    rintro (rfl | rfl | rfl) <;> assumption
  · refine ⟨fun hgK ↦ absurd hgK hnot, fun hor ↦ False.elim ?_⟩
    rcases hor with rfl | rfl | rfl <;> exact hnot ‹_›

/-- Concrete verification of Figure 2: for $H_1 = \{x_0, x_1\}$, the subgroups in
$\mathfrak{A}_2$ containing $H_1$ are precisely $K_3, K_2, K_4$. -/
theorem H1_sup_A2_eq (L : AddSubgroup Z2Cube) (hL : L ∈ A2) :
    H₁ ≤ L ↔ L = K₃ ∨ L = K₂ ∨ L = K₄ := by
  rw [mkTwoCarrier_le_iff mem_H₁_iff L]
  have h1 : x₁ ∈ K₃ := (mem_K₃_iff x₁).mpr (Or.inr (Or.inl rfl))
  have h2 : x₁ ∈ K₂ := (mem_K₂_iff x₁).mpr (Or.inr (Or.inl rfl))
  have h3 : x₁ ∈ K₄ := (mem_K₄_iff x₁).mpr (Or.inr (Or.inl rfl))
  rcases (mem_A2_iff L).mp hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mem_iff_or_three h1 h2 h3 _ (Or.inr (by rw [mem_K₁_iff]; decide))
  · exact mem_iff_or_three h1 h2 h3 _ (Or.inl (Or.inr (Or.inl rfl)))
  · exact mem_iff_or_three h1 h2 h3 _ (Or.inl (Or.inl rfl))
  · exact mem_iff_or_three h1 h2 h3 _ (Or.inl (Or.inr (Or.inr rfl)))
  · exact mem_iff_or_three h1 h2 h3 _ (Or.inr (by rw [mem_K₅_iff]; decide))
  · exact mem_iff_or_three h1 h2 h3 _ (Or.inr (by rw [mem_K₆_iff]; decide))
  · exact mem_iff_or_three h1 h2 h3 _ (Or.inr (by rw [mem_K₇_iff]; decide))

private lemma filter_A2_H_card {H : AddSubgroup Z2Cube} {g : Z2Cube}
    (hH_mem : ∀ x : Z2Cube, x ∈ H ↔ x = x₀ ∨ x = g)
    {L₁ L₂ L₃ : AddSubgroup Z2Cube} (hL₁ : L₁ ∈ A2) (hL₂ : L₂ ∈ A2) (hL₃ : L₃ ∈ A2)
    (h12 : L₁ ≠ L₂) (h13 : L₁ ≠ L₃) (h23 : L₂ ≠ L₃)
    (hall : ∀ L ∈ A2, g ∈ L ↔ L = L₁ ∨ L = L₂ ∨ L = L₃) :
    Nat.card {L : AddSubgroup Z2Cube // L ∈ A2 ∧ H ≤ L} = 3 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have heq : (Finset.univ.filter fun L : AddSubgroup Z2Cube ↦ L ∈ A2 ∧ H ≤ L) =
      {L₁, L₂, L₃} := by
    ext L
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mkTwoCarrier_le_iff hH_mem,
      Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hLA, hgL⟩ ↦ (hall L hLA).mp hgL,
      fun h ↦ ⟨by rcases h with rfl | rfl | rfl <;> assumption,
        (hall L (by rcases h with rfl | rfl | rfl <;> assumption)).mpr h⟩⟩
  rw [heq]
  exact card_three_of_ne h12 h13 h23

/-- **Lemma 1(1)**: Every subgroup $H \in \mathfrak{A}_1$ of order $2$ is contained in
precisely $3$ subgroups $L \in \mathfrak{A}_2$ of order $4$. -/
theorem lemma1_part1 (H : AddSubgroup Z2Cube) (hH : H ∈ A1) :
    Nat.card {L : AddSubgroup Z2Cube // L ∈ A2 ∧ H ≤ L} = 3 := by
  rcases (mem_A1_iff H).mp hH with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine filter_A2_H_card mem_H₁_iff K₃_mem_A2 K₂_mem_A2 K₄_mem_A2
      (ne_of_mem_notMem x₂ (by rw [mem_K₃_iff]; decide) (by rw [mem_K₂_iff]; decide))
      (ne_of_mem_notMem x₂ (by rw [mem_K₃_iff]; decide) (by rw [mem_K₄_iff]; decide))
      (ne_of_mem_notMem x₃ (by rw [mem_K₂_iff]; decide) (by rw [mem_K₄_iff]; decide))
      (fun L hL ↦ ?_)
    have h1 : x₁ ∈ K₃ := by rw [mem_K₃_iff]; decide
    have h2 : x₁ ∈ K₂ := by rw [mem_K₂_iff]; decide
    have h3 : x₁ ∈ K₄ := by rw [mem_K₄_iff]; decide
    rcases (mem_A2_iff L).mp hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact mem_iff_or_three h1 h2 h3 _ (Or.inr (by rw [mem_K₁_iff]; decide))
    · exact mem_iff_or_three h1 h2 h3 _ (Or.inl (Or.inr (Or.inl rfl)))
    · exact mem_iff_or_three h1 h2 h3 _ (Or.inl (Or.inl rfl))
    · exact mem_iff_or_three h1 h2 h3 _ (Or.inl (Or.inr (Or.inr rfl)))
    · exact mem_iff_or_three h1 h2 h3 _ (Or.inr (by rw [mem_K₅_iff]; decide))
    · exact mem_iff_or_three h1 h2 h3 _ (Or.inr (by rw [mem_K₆_iff]; decide))
    · exact mem_iff_or_three h1 h2 h3 _ (Or.inr (by rw [mem_K₇_iff]; decide))
  · refine filter_A2_H_card mem_H₂_iff K₁_mem_A2 K₃_mem_A2 K₆_mem_A2
      (ne_of_mem_notMem x₃ (by rw [mem_K₁_iff]; decide) (by rw [mem_K₃_iff]; decide))
      (ne_of_mem_notMem x₃ (by rw [mem_K₁_iff]; decide) (by rw [mem_K₆_iff]; decide))
      (ne_of_mem_notMem x₁ (by rw [mem_K₃_iff]; decide) (by rw [mem_K₆_iff]; decide))
      (fun L hL ↦ ?_)
    have h1 : x₂ ∈ K₁ := by rw [mem_K₁_iff]; decide
    have h2 : x₂ ∈ K₃ := by rw [mem_K₃_iff]; decide
    have h3 : x₂ ∈ K₆ := by rw [mem_K₆_iff]; decide
    rcases (mem_A2_iff L).mp hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact mem_iff_or_three h1 h2 h3 _ (Or.inl (Or.inl rfl))
    · exact mem_iff_or_three h1 h2 h3 _ (Or.inr (by rw [mem_K₂_iff]; decide))
    · exact mem_iff_or_three h1 h2 h3 _ (Or.inl (Or.inr (Or.inl rfl)))
    · exact mem_iff_or_three h1 h2 h3 _ (Or.inr (by rw [mem_K₄_iff]; decide))
    · exact mem_iff_or_three h1 h2 h3 _ (Or.inr (by rw [mem_K₅_iff]; decide))
    · exact mem_iff_or_three h1 h2 h3 _ (Or.inl (Or.inr (Or.inr rfl)))
    · exact mem_iff_or_three h1 h2 h3 _ (Or.inr (by rw [mem_K₇_iff]; decide))
  · refine filter_A2_H_card mem_H₃_iff K₁_mem_A2 K₂_mem_A2 K₅_mem_A2
      (ne_of_mem_notMem x₂ (by rw [mem_K₁_iff]; decide) (by rw [mem_K₂_iff]; decide))
      (ne_of_mem_notMem x₂ (by rw [mem_K₁_iff]; decide) (by rw [mem_K₅_iff]; decide))
      (ne_of_mem_notMem x₁ (by rw [mem_K₂_iff]; decide) (by rw [mem_K₅_iff]; decide))
      (fun L hL ↦ ?_)
    have h1 : x₃ ∈ K₁ := by rw [mem_K₁_iff]; decide
    have h2 : x₃ ∈ K₂ := by rw [mem_K₂_iff]; decide
    have h3 : x₃ ∈ K₅ := by rw [mem_K₅_iff]; decide
    rcases (mem_A2_iff L).mp hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact mem_iff_or_three h1 h2 h3 _ (Or.inl (Or.inl rfl))
    · exact mem_iff_or_three h1 h2 h3 _ (Or.inl (Or.inr (Or.inl rfl)))
    · exact mem_iff_or_three h1 h2 h3 _ (Or.inr (by rw [mem_K₃_iff]; decide))
    · exact mem_iff_or_three h1 h2 h3 _ (Or.inr (by rw [mem_K₄_iff]; decide))
    · exact mem_iff_or_three h1 h2 h3 _ (Or.inl (Or.inr (Or.inr rfl)))
    · exact mem_iff_or_three h1 h2 h3 _ (Or.inr (by rw [mem_K₆_iff]; decide))
    · exact mem_iff_or_three h1 h2 h3 _ (Or.inr (by rw [mem_K₇_iff]; decide))
  · refine filter_A2_H_card mem_H₄_iff K₃_mem_A2 K₅_mem_A2 K₇_mem_A2
      (ne_of_mem_notMem x₁ (by rw [mem_K₃_iff]; decide) (by rw [mem_K₅_iff]; decide))
      (ne_of_mem_notMem x₁ (by rw [mem_K₃_iff]; decide) (by rw [mem_K₇_iff]; decide))
      (ne_of_mem_notMem x₃ (by rw [mem_K₅_iff]; decide) (by rw [mem_K₇_iff]; decide))
      (fun L hL ↦ ?_)
    have h1 : x₄ ∈ K₃ := by rw [mem_K₃_iff]; decide
    have h2 : x₄ ∈ K₅ := by rw [mem_K₅_iff]; decide
    have h3 : x₄ ∈ K₇ := by rw [mem_K₇_iff]; decide
    rcases (mem_A2_iff L).mp hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact mem_iff_or_three h1 h2 h3 _ (Or.inr (by rw [mem_K₁_iff]; decide))
    · exact mem_iff_or_three h1 h2 h3 _ (Or.inr (by rw [mem_K₂_iff]; decide))
    · exact mem_iff_or_three h1 h2 h3 _ (Or.inl (Or.inl rfl))
    · exact mem_iff_or_three h1 h2 h3 _ (Or.inr (by rw [mem_K₄_iff]; decide))
    · exact mem_iff_or_three h1 h2 h3 _ (Or.inl (Or.inr (Or.inl rfl)))
    · exact mem_iff_or_three h1 h2 h3 _ (Or.inr (by rw [mem_K₆_iff]; decide))
    · exact mem_iff_or_three h1 h2 h3 _ (Or.inl (Or.inr (Or.inr rfl)))
  · refine filter_A2_H_card mem_H₅_iff K₂_mem_A2 K₆_mem_A2 K₇_mem_A2
      (ne_of_mem_notMem x₁ (by rw [mem_K₂_iff]; decide) (by rw [mem_K₆_iff]; decide))
      (ne_of_mem_notMem x₁ (by rw [mem_K₂_iff]; decide) (by rw [mem_K₇_iff]; decide))
      (ne_of_mem_notMem x₂ (by rw [mem_K₆_iff]; decide) (by rw [mem_K₇_iff]; decide))
      (fun L hL ↦ ?_)
    have h1 : x₅ ∈ K₂ := by rw [mem_K₂_iff]; decide
    have h2 : x₅ ∈ K₆ := by rw [mem_K₆_iff]; decide
    have h3 : x₅ ∈ K₇ := by rw [mem_K₇_iff]; decide
    rcases (mem_A2_iff L).mp hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact mem_iff_or_three h1 h2 h3 _ (Or.inr (by rw [mem_K₁_iff]; decide))
    · exact mem_iff_or_three h1 h2 h3 _ (Or.inl (Or.inl rfl))
    · exact mem_iff_or_three h1 h2 h3 _ (Or.inr (by rw [mem_K₃_iff]; decide))
    · exact mem_iff_or_three h1 h2 h3 _ (Or.inr (by rw [mem_K₄_iff]; decide))
    · exact mem_iff_or_three h1 h2 h3 _ (Or.inr (by rw [mem_K₅_iff]; decide))
    · exact mem_iff_or_three h1 h2 h3 _ (Or.inl (Or.inr (Or.inl rfl)))
    · exact mem_iff_or_three h1 h2 h3 _ (Or.inl (Or.inr (Or.inr rfl)))
  · refine filter_A2_H_card mem_H₆_iff K₁_mem_A2 K₄_mem_A2 K₇_mem_A2
      (ne_of_mem_notMem x₂ (by rw [mem_K₁_iff]; decide) (by rw [mem_K₄_iff]; decide))
      (ne_of_mem_notMem x₂ (by rw [mem_K₁_iff]; decide) (by rw [mem_K₇_iff]; decide))
      (ne_of_mem_notMem x₁ (by rw [mem_K₄_iff]; decide) (by rw [mem_K₇_iff]; decide))
      (fun L hL ↦ ?_)
    have h1 : x₆ ∈ K₁ := by rw [mem_K₁_iff]; decide
    have h2 : x₆ ∈ K₄ := by rw [mem_K₄_iff]; decide
    have h3 : x₆ ∈ K₇ := by rw [mem_K₇_iff]; decide
    rcases (mem_A2_iff L).mp hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact mem_iff_or_three h1 h2 h3 _ (Or.inl (Or.inl rfl))
    · exact mem_iff_or_three h1 h2 h3 _ (Or.inr (by rw [mem_K₂_iff]; decide))
    · exact mem_iff_or_three h1 h2 h3 _ (Or.inr (by rw [mem_K₃_iff]; decide))
    · exact mem_iff_or_three h1 h2 h3 _ (Or.inl (Or.inr (Or.inl rfl)))
    · exact mem_iff_or_three h1 h2 h3 _ (Or.inr (by rw [mem_K₅_iff]; decide))
    · exact mem_iff_or_three h1 h2 h3 _ (Or.inr (by rw [mem_K₆_iff]; decide))
    · exact mem_iff_or_three h1 h2 h3 _ (Or.inl (Or.inr (Or.inr rfl)))
  · refine filter_A2_H_card mem_H₇_iff K₄_mem_A2 K₅_mem_A2 K₆_mem_A2
      (ne_of_mem_notMem x₁ (by rw [mem_K₄_iff]; decide) (by rw [mem_K₅_iff]; decide))
      (ne_of_mem_notMem x₁ (by rw [mem_K₄_iff]; decide) (by rw [mem_K₆_iff]; decide))
      (ne_of_mem_notMem x₃ (by rw [mem_K₅_iff]; decide) (by rw [mem_K₆_iff]; decide))
      (fun L hL ↦ ?_)
    have h1 : x₇ ∈ K₄ := by rw [mem_K₄_iff]; decide
    have h2 : x₇ ∈ K₅ := by rw [mem_K₅_iff]; decide
    have h3 : x₇ ∈ K₆ := by rw [mem_K₆_iff]; decide
    rcases (mem_A2_iff L).mp hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact mem_iff_or_three h1 h2 h3 _ (Or.inr (by rw [mem_K₁_iff]; decide))
    · exact mem_iff_or_three h1 h2 h3 _ (Or.inr (by rw [mem_K₂_iff]; decide))
    · exact mem_iff_or_three h1 h2 h3 _ (Or.inr (by rw [mem_K₃_iff]; decide))
    · exact mem_iff_or_three h1 h2 h3 _ (Or.inl (Or.inl rfl))
    · exact mem_iff_or_three h1 h2 h3 _ (Or.inl (Or.inr (Or.inl rfl)))
    · exact mem_iff_or_three h1 h2 h3 _ (Or.inl (Or.inr (Or.inr rfl)))
    · exact mem_iff_or_three h1 h2 h3 _ (Or.inr (by rw [mem_K₇_iff]; decide))

/-- **Lemma 1(2)**: For $H \in \mathfrak{A}_1$ and $K \in \mathfrak{A}_2$ with $H \cap K = \{0\}$,
each nonzero element of $K$ lies in a unique subgroup $L \in \mathfrak{A}_2$ containing $H$, and
distinct nonzero elements of $K$ lie in distinct subgroups $L \in \mathfrak{A}_2$ containing $H$. -/
theorem lemma1_part2 (H K : AddSubgroup Z2Cube) (hH : H ∈ A1) (hK : K ∈ A2)
    (hHK : Disjoint H K) :
    (∀ s ∈ K, s ≠ 0 → ∃! L ∈ A2, H ≤ L ∧ s ∈ L) ∧
      (∀ s₁ ∈ K, ∀ s₂ ∈ K, s₁ ≠ 0 → s₂ ≠ 0 → s₁ ≠ s₂ →
        ∀ L ∈ A2, H ≤ L → s₁ ∈ L → s₂ ∈ L → False) := by
  obtain ⟨g, hgH, hg0, hH_cases⟩ := exists_nonzero_mem_of_mem_A1 hH
  have hgK : g ∉ K := by
    intro hgK
    rw [disjoint_iff] at hHK
    have hmem : g ∈ H ⊓ K := ⟨hgH, hgK⟩
    rw [hHK] at hmem
    exact hg0 hmem
  have hK_card : (subgroupCarrier K).card = 4 := (mem_A2_iff_card K).mp hK
  constructor
  · intro s hsK hs0
    have hgs : g ≠ s := fun h ↦ hgK (h ▸ hsK)
    obtain ⟨L, hL_A2, hL_mem⟩ := mkFourSubgroup_mem_A2 hg0 hs0 hgs
    have hL_card : (subgroupCarrier L).card = 4 := (mem_A2_iff_card L).mp hL_A2
    have hHL : H ≤ L := by
      intro x hx
      rcases hH_cases x hx with hx0 | hxg
      · rw [hx0]; exact L.zero_mem
      · rw [hxg]; exact (hL_mem g).mpr (Or.inr (Or.inl rfl))
    have hsL : s ∈ L := (hL_mem s).mpr (Or.inr (Or.inr (Or.inl rfl)))
    refine ⟨L, ⟨hL_A2, hHL, hsL⟩, ?_⟩
    rintro L' ⟨hL'_A2, hHL', hsL'⟩
    have hL'_card : (subgroupCarrier L').card = 4 := (mem_A2_iff_card L').mp hL'_A2
    have hLL' : L ≤ L' := by
      intro x hx
      rcases (hL_mem x).mp hx with rfl | rfl | rfl | rfl
      · exact x₀_eq_zero ▸ L'.zero_mem
      · exact hHL' hgH
      · exact hsL'
      · exact L'.add_mem (hHL' hgH) hsL'
    exact (addSubgroup_eq_of_le_of_card_eq hLL' (hL_card.trans hL'_card.symm)).symm
  · intro s₁ hs₁K s₂ hs₂K hs₁0 hs₂0 hs₁₂ L hL hHL hs₁L hs₂L
    have hL_card : (subgroupCarrier L).card = 4 := (mem_A2_iff_card L).mp hL
    obtain ⟨K', hK'_A2, hK'_mem⟩ := mkFourSubgroup_mem_A2 hs₁0 hs₂0 hs₁₂
    have hK'_card : (subgroupCarrier K').card = 4 := (mem_A2_iff_card K').mp hK'_A2
    have hK'K : K' ≤ K := by
      intro x hx
      rcases (hK'_mem x).mp hx with rfl | rfl | rfl | rfl
      · exact x₀_eq_zero ▸ K.zero_mem
      · exact hs₁K
      · exact hs₂K
      · exact K.add_mem hs₁K hs₂K
    have hK'L : K' ≤ L := by
      intro x hx
      rcases (hK'_mem x).mp hx with rfl | rfl | rfl | rfl
      · exact x₀_eq_zero ▸ L.zero_mem
      · exact hs₁L
      · exact hs₂L
      · exact L.add_mem hs₁L hs₂L
    have hKL : K = L :=
      (addSubgroup_eq_of_le_of_card_eq hK'K (hK'_card.trans hK_card.symm)).symm.trans
        (addSubgroup_eq_of_le_of_card_eq hK'L (hK'_card.trans hL_card.symm))
    exact hgK (hKL ▸ hHL hgH)

/-- **Lemma 1(3)**: Every subgroup $H \in \mathfrak{A}_1$ is disjoint from precisely $4$
subgroups $K \in \mathfrak{A}_2$. -/
theorem lemma1_part3 (H : AddSubgroup Z2Cube) (hH : H ∈ A1) :
    Nat.card {K : AddSubgroup Z2Cube // K ∈ A2 ∧ Disjoint H K} = 4 := by
  classical
  obtain ⟨g, hgH, hg0, hH_cases⟩ := exists_nonzero_mem_of_mem_A1 hH
  have hnot_disj : ∀ K : AddSubgroup Z2Cube, Disjoint H K ↔ ¬(H ≤ K) := by
    intro K
    constructor
    · intro hdisj hle
      rw [disjoint_iff] at hdisj
      have hmem : g ∈ H ⊓ K := ⟨hgH, hle hgH⟩
      rw [hdisj] at hmem
      exact hg0 hmem
    · intro hnle
      have hgK : g ∉ K := fun hgK ↦ hnle fun x hx ↦ by
        rcases hH_cases x hx with rfl | rfl
        · exact K.zero_mem
        · exact hgK
      rw [disjoint_iff]
      ext x
      simp only [AddSubgroup.mem_inf, AddSubgroup.mem_bot]
      constructor
      · rintro ⟨hxH, hxK⟩
        rcases hH_cases x hxH with rfl | rfl
        · rfl
        · exact absurd hxK hgK
      · rintro rfl
        exact ⟨H.zero_mem, K.zero_mem⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hfilt : (Finset.univ.filter fun K : AddSubgroup Z2Cube ↦ K ∈ A2 ∧ Disjoint H K) =
      A2.filter fun K ↦ ¬(H ≤ K) := by
    ext K
    simp [hnot_disj]
  have h1 := lemma1_part1 H hH
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h1
  have hfilt1 : (Finset.univ.filter fun L : AddSubgroup Z2Cube ↦ L ∈ A2 ∧ H ≤ L) =
      A2.filter fun L ↦ H ≤ L := by
    ext L
    simp
  rw [hfilt1] at h1
  rw [hfilt, Finset.filter_not, Finset.card_sdiff,
    Finset.inter_eq_left.mpr (Finset.filter_subset _ _), A2_card, h1]

/-- **Lemma 1(4)**: For $H \in \mathfrak{A}_1$ and distinct subgroups $K_0, K \in \mathfrak{A}_2$
disjoint from $H$, there is a unique $z \in \overline{K}$ such that $z \notin H$ and
$z \notin K_0$. -/
theorem lemma1_part4 (H K₀ K : AddSubgroup Z2Cube) (hH : H ∈ A1) (hK₀ : K₀ ∈ A2) (hK : K ∈ A2)
    (hHK₀ : Disjoint H K₀) (hHK : Disjoint H K) (hKK₀ : K ≠ K₀) :
    ∃! z ∈ cosetCompl K, z ∉ H ∧ z ∉ K₀ := by
  classical
  obtain ⟨g, hgH, hg0, hH_cases⟩ := exists_nonzero_mem_of_mem_A1 hH
  have hgK : g ∉ K := by
    intro hgK
    rw [disjoint_iff] at hHK
    have hmem : g ∈ H ⊓ K := ⟨hgH, hgK⟩
    rw [hHK] at hmem
    exact hg0 hmem
  have hgK₀ : g ∉ K₀ := by
    intro hgK₀
    rw [disjoint_iff] at hHK₀
    have hmem : g ∈ H ⊓ K₀ := ⟨hgH, hgK₀⟩
    rw [hHK₀] at hmem
    exact hg0 hmem
  have hK_card : (subgroupCarrier K).card = 4 := (mem_A2_iff_card K).mp hK
  have hK₀_card : (subgroupCarrier K₀).card = 4 := (mem_A2_iff_card K₀).mp hK₀
  have hcoset_cover : ∀ x : Z2Cube, x ∈ K ∨ g + x ∈ K := by
    let S₁ := subgroupCarrier K
    let S₂ := (subgroupCarrier K).image (fun k ↦ g + k)
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases Finset.mem_image.mp hx₂ with ⟨k, hk, rfl⟩
      simp only [S₁, mem_subgroupCarrier_iff] at hx₁ hk
      have hg_eq : g = (g + k) + k := by rw [add_assoc, z2Pow_add_self, add_zero]
      exact hgK (hg_eq ▸ K.add_mem hx₁ hk)
    have hunion : S₁ ∪ S₂ = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (add_right_injective g)]
      change (subgroupCarrier K).card + (subgroupCarrier K).card = Fintype.card Z2Cube
      rw [hK_card]
      decide
    intro x
    have hx : x ∈ S₁ ∪ S₂ := hunion ▸ Finset.mem_univ x
    rcases Finset.mem_union.mp hx with hx₁ | hx₂
    · left
      simpa [S₁] using hx₁
    · right
      rcases Finset.mem_image.mp hx₂ with ⟨k, hk, rfl⟩
      simp only [mem_subgroupCarrier_iff] at hk
      rwa [z2Pow_add_cancel_left]
  have hsum_in_K : ∀ u v : Z2Cube, u ∉ K → v ∉ K → u + v ∈ K := by
    intro u v hu hv
    have hgu : g + u ∈ K := (hcoset_cover u).resolve_left hu
    have hgv : g + v ∈ K := (hcoset_cover v).resolve_left hv
    have heq : u + v = (g + u) + (g + v) := by
      calc u + v = (g + g) + (u + v) := by rw [z2Pow_add_self, zero_add]
        _ = (g + u) + (g + v) := by ac_rfl
    rw [heq]
    exact K.add_mem hgu hgv
  obtain ⟨y, hyK₀, hyK⟩ : ∃ y ∈ K₀, y ∉ K := by
    by_contra hall
    push Not at hall
    exact hKK₀ (addSubgroup_eq_of_le_of_card_eq hall (hK₀_card.trans hK_card.symm)).symm
  let k₁ := g + y
  have hk₁K : k₁ ∈ K := (hcoset_cover y).resolve_left hyK
  have hgk₁ : g + k₁ = y := by dsimp [k₁]; rw [z2Pow_add_cancel_left]
  obtain ⟨k₂, hk₂K, hk₂K₀, hk₂0⟩ : ∃ k₂ ∈ K, k₂ ∈ K₀ ∧ k₂ ≠ 0 := by
    have hy0 : y ≠ 0 := fun h ↦ hyK (h ▸ K.zero_mem)
    have h0_mem : (0 : Z2Cube) ∈ subgroupCarrier K₀ := by simp
    have hy_mem : y ∈ (subgroupCarrier K₀).erase 0 :=
      Finset.mem_erase.mpr ⟨hy0, by simp [hyK₀]⟩
    have hpos : 0 < (((subgroupCarrier K₀).erase 0).erase y).card := by
      rw [Finset.card_erase_of_mem hy_mem, Finset.card_erase_of_mem h0_mem, hK₀_card]
      omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    have hwy : w ≠ y := (Finset.mem_erase.mp hw).1
    have hw0 : w ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
    have hwK₀ : w ∈ K₀ := by
      simpa using (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).2
    by_cases hwK : w ∈ K
    · exact ⟨w, hwK, hwK₀, hw0⟩
    · refine ⟨y + w, hsum_in_K y w hyK hwK, K₀.add_mem hyK₀ hwK₀, ?_⟩
      intro h
      apply hwy
      calc w = y + (y + w) := by rw [z2Pow_add_cancel_left]
        _ = y := by rw [h, add_zero]
  have hk₁₂ : k₁ ≠ k₂ := by
    intro h
    have hg_eq : g = y + k₂ := by
      calc g = (g + k₁) + k₁ := by rw [add_assoc, z2Pow_add_self, add_zero]
        _ = y + k₁ := by rw [hgk₁]
        _ = y + k₂ := by rw [h]
    exact hgK₀ (hg_eq ▸ K₀.add_mem hyK₀ hk₂K₀)
  have hk₁0 : k₁ ≠ 0 := by
    intro h
    apply hgK₀
    have hg_eq : g = y := by
      calc g = g + k₁ := by rw [h, add_zero]
        _ = y := hgk₁
    rwa [hg_eq]
  have hK_elems : ∀ k ∈ K, k = 0 ∨ k = k₁ ∨ k = k₂ ∨ k = k₁ + k₂ := by
    have h0k₁ : (0 : Z2Cube) ≠ k₁ := hk₁0.symm
    have h0k₂ : (0 : Z2Cube) ≠ k₂ := hk₂0.symm
    have hk₁₂0 : k₁ + k₂ ≠ 0 := fun h ↦ hk₁₂ (by
      calc k₁ = k₁ + (k₁ + k₂) := by rw [h, add_zero]
        _ = (k₁ + k₁) + k₂ := (add_assoc k₁ k₁ k₂).symm
        _ = k₂ := by rw [z2Pow_add_self, zero_add])
    have h0k₁₂ : (0 : Z2Cube) ≠ k₁ + k₂ := hk₁₂0.symm
    have hk₁_sum : k₁ ≠ k₁ + k₂ := fun h ↦ hk₂0 (by
      calc k₂ = k₁ + (k₁ + k₂) := (z2Pow_add_cancel_left k₁ k₂).symm
        _ = k₁ + k₁ := by rw [← h]
        _ = 0 := z2Pow_add_self k₁)
    have hk₂_sum : k₂ ≠ k₁ + k₂ := fun h ↦ hk₁0 (by
      calc k₁ = (k₁ + k₂) + k₂ := (z2Pow_add_cancel_right k₁ k₂).symm
        _ = k₂ + k₂ := by rw [← h]
        _ = 0 := z2Pow_add_self k₂)
    let S : Finset Z2Cube := {0, k₁, k₂, k₁ + k₂}
    have hsub : S ⊆ subgroupCarrier K := by
      intro x hx
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [mem_subgroupCarrier_iff]
      rcases hx with rfl | rfl | rfl | rfl
      · exact K.zero_mem
      · exact hk₁K
      · exact hk₂K
      · exact K.add_mem hk₁K hk₂K
    have hScard : S.card = 4 := card_four_of_ne h0k₁ h0k₂ h0k₁₂ hk₁₂ hk₁_sum hk₂_sum
    have hSeq : S = subgroupCarrier K :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hScard, hK_card])
    intro k hk
    have hkS : k ∈ S := by rw [hSeq]; simpa using hk
    simpa [S] using hkS
  let z := g + k₂
  have hg_zk₂ : g = z + k₂ := by dsimp [z]; rw [add_assoc, z2Pow_add_self, add_zero]
  have hzK : z ∉ K := fun hzK ↦ hgK (hg_zk₂ ▸ K.add_mem hzK hk₂K)
  have hzH : z ∉ H := by
    intro hzH
    rcases hH_cases z hzH with h0 | hg
    · exact hgK ((by rw [hg_zk₂, h0, zero_add] : g = k₂) ▸ hk₂K)
    · apply hk₂0
      have hk₂_gz : k₂ = g + z := by dsimp [z]; rw [z2Pow_add_cancel_left]
      rw [hk₂_gz, hg, z2Pow_add_self]
  have hzK₀ : z ∉ K₀ := fun hzK₀ ↦ hgK₀ (hg_zk₂ ▸ K₀.add_mem hzK₀ hk₂K₀)
  refine ⟨z, ⟨by simp [hzK], hzH, hzK₀⟩, ?_⟩
  rintro z' ⟨hz'coset, hz'H, hz'K₀⟩
  have hz'K : z' ∉ K := by simpa using hz'coset
  have hgz'K : g + z' ∈ K := (hcoset_cover z').resolve_left hz'K
  have hz'_eq : ∀ u : Z2Cube, u = g + (g + u) := fun u ↦ (z2Pow_add_cancel_left g u).symm
  rcases hK_elems (g + z') hgz'K with h0 | hk1 | hk2 | hk12
  · exact absurd ((by rw [hz'_eq z', h0, add_zero] : z' = g) ▸ hgH) hz'H
  · exact absurd ((by rw [hz'_eq z', hk1, hgk₁] : z' = y) ▸ hyK₀) hz'K₀
  · rw [hz'_eq z', hk2]
  · have hz'_yk₂ : z' = y + k₂ := by rw [hz'_eq z', hk12, ← add_assoc, hgk₁]
    exact absurd (hz'_yk₂ ▸ K₀.add_mem hyK₀ hk₂K₀) hz'K₀

/-- Concrete verification of Figure 1: for $H_1 = \{x_0, x_1\}$, $K^{(j_0)} = K_1$, and
$K^{(j)} = K_5$, the unique element $z \in \overline{K_5}$ with $z \notin H_1$ and
$z \notin K_1$ is $z = x_5$. -/
theorem fig1_unique_z2 :
    x₅ ∈ cosetCompl K₅ ∧ x₅ ∉ H₁ ∧ x₅ ∉ K₁ ∧
      ∀ z ∈ cosetCompl K₅, z ∉ H₁ → z ∉ K₁ → z = x₅ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [mem_cosetCompl_iff, mem_K₅_iff, not_or]; decide
  · simp only [mem_H₁_iff, not_or]; decide
  · simp only [mem_K₁_iff, not_or]; decide
  · intro z hz h1 h2
    simp only [mem_cosetCompl_iff] at hz
    rcases z2Cube_cases z with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd ((mem_H₁_iff x₀).mpr (Or.inl rfl)) h1
    · exact absurd ((mem_H₁_iff x₁).mpr (Or.inr rfl)) h1
    · exact absurd ((mem_K₁_iff x₂).mpr (Or.inr (Or.inl rfl))) h2
    · exact absurd ((mem_K₁_iff x₃).mpr (Or.inr (Or.inr (Or.inl rfl)))) h2
    · exact absurd ((mem_K₅_iff x₄).mpr (Or.inr (Or.inr (Or.inl rfl)))) hz
    · rfl
    · exact absurd ((mem_K₁_iff x₆).mpr (Or.inr (Or.inr (Or.inr rfl)))) h2
    · exact absurd ((mem_K₅_iff x₇).mpr (Or.inr (Or.inr (Or.inr rfl)))) hz

/-- Concrete verification of Definition 6 (`eq6`) for $H_1 = \{x_0, x_1\}$ and
$K_1 = \{x_0, x_2, x_3, x_6\}$: $\mu \in W(H_1, K_1)$ holds if and only if
$\mu(\{x_0, x_4\}) = \mu(\{x_1, x_2\})$, $\mu(\{x_0, x_5\}) = \mu(\{x_1, x_3\})$, and
$\mu(\{x_0, x_7\}) = \mu(\{x_1, x_6\})$. -/
theorem inW_H1_K1_iff (μ : Measure Z2Cube) :
    InW μ H₁ K₁ ↔
      μ.real ({x₀, x₄} : Set Z2Cube) = μ.real ({x₁, x₂} : Set Z2Cube) ∧
        μ.real ({x₀, x₅} : Set Z2Cube) = μ.real ({x₁, x₃} : Set Z2Cube) ∧
        μ.real ({x₀, x₇} : Set Z2Cube) = μ.real ({x₁, x₆} : Set Z2Cube) := by
  have hx0 : (0 : Z2Cube) = x₀ := x₀_eq_zero.symm
  have hx10 : x₁ ≠ 0 := by decide
  have hx12 : x₁ + x₂ = x₄ := by decide
  have hx13 : x₁ + x₃ = x₅ := by decide
  have hx16 : x₁ + x₆ = x₇ := by decide
  rw [inW_iff]
  constructor
  · rintro ⟨g, hgH, hg0, hs⟩
    rw [mem_H₁_iff] at hgH
    rcases hgH with rfl | rfl
    · exact absurd x₀_eq_zero hg0
    · refine ⟨?_, ?_, ?_⟩
      · have h := hs x₂ (by simp) (by decide)
        rwa [hx0, hx12] at h
      · have h := hs x₃ (by simp) (by decide)
        rwa [hx0, hx13] at h
      · have h := hs x₆ (by simp) (by decide)
        rwa [hx0, hx16] at h
  · rintro ⟨h1, h2, h3⟩
    refine ⟨x₁, (mem_H₁_iff x₁).mpr (Or.inr rfl), hx10, ?_⟩
    intro s hsK hs0
    rw [mem_K₁_iff] at hsK
    rcases hsK with rfl | rfl | rfl | rfl
    · exact absurd x₀_eq_zero hs0
    · rwa [hx0, hx12]
    · rwa [hx0, hx13]
    · rwa [hx0, hx16]

end IncidenceGeometry

end Papers.arxiv_2212_05325
