module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bajnok, Peter Pal Pach, "On sumsets of
   nonbases of maximum size", arXiv:2211.13678, https://arxiv.org/abs/2211.13678, DOI:
   https://doi.org/10.1016/j.ejc.2023.103835. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.Kneser
public import PaperLib.Combinatorics.Additive.TupleSubproduct
public import Papers.arxiv_2211_13678.Preliminaries
import Mathlib.Algebra.BigOperators.Fin

/-!
# Kneser's Theorem, Stabilizer Cosets (Lemma 2.1), and Quotient Preimages (Lemma 2.2)

This module formalizes the first three results of Section 2 of Béla Bajnok and Péter Pál Pach,
*On sumsets of nonbases of maximum size* (`arXiv:2211.13678`):

- Kneser's theorem for $h$-tuples of nonempty subsets $A_1, \dots, A_h \subseteq G$ and its
  specialization to $h$-fold sumsets $hA$;
- Lemma 2.1, establishing stabilizer coset invariance and the coset bound
  $k_2 \ge h k_1 - h + 1$ for $h$-incomplete subsets of maximum size;
- Lemma 2.2, scaling subset and $h$-fold sumset cardinalities along
  canonical quotient projections and surjective homomorphisms.

## Main declarations

- `Papers.arxiv_2211_13678.kneser_sum_fin`: Kneser's theorem for $A_1 + \cdots + A_h$.
- `Papers.arxiv_2211_13678.kneser_nsmul`: Kneser's inequality for $h$-fold sumsets $hA$.
- `Papers.arxiv_2211_13678.lemma_k2_ge`: Lemma 2.1.
- `Papers.arxiv_2211_13678.lemma_surjective_preimage`,
  `Papers.arxiv_2211_13678.lemma_phi_inverse`: Lemma 2.2.

## Source correspondence

- Section 2 (`arXiv:2211.13678`, lines 199–229): Kneser's Theorem,
  Lemma 2.1, and Lemma 2.2.

## Formalization Notes

None.
-/

public section

open scoped Finset Pointwise

namespace Papers.arxiv_2211_13678

section KneserAndPreimage

private lemma fin_sum_finset_nonempty {G : Type*} [AddCommGroup G] [DecidableEq G] :
    ∀ {h : ℕ} (A : Fin h → Finset G), (∀ i, (A i).Nonempty) → (∑ i : Fin h, A i).Nonempty
  | 0, _, _ => ⟨0, by simp⟩
  | k + 1, A, hA => by
    rw [Fin.sum_univ_succ]
    exact (hA 0).add (fin_sum_finset_nonempty (fun i : Fin k ↦ A i.succ) (fun i ↦ hA i.succ))

/-- **Kneser's Theorem** (`main.tex` lines 199–202): if `A : Fin h → Finset G` (`1 ≤ h`) is a
family of nonempty subsets of `G` and `K = (∑ i, A i).addStabilizer`, then
`∑ i, #(A i) ≤ #(∑ i, A i) + (h - 1) * #K`. -/
theorem kneser_sum_fin {G : Type*} [AddCommGroup G] [DecidableEq G] {h : ℕ} (hh : 1 ≤ h)
    (A : Fin h → Finset G) (hA : ∀ i, (A i).Nonempty) :
    (∑ i : Fin h, #(A i)) ≤ #(∑ i : Fin h, A i) + (h - 1) * #(∑ i : Fin h, A i).addStabilizer := by
  let L : List (Finset G) := (List.finRange h).map A
  have hlen : L.length = h := by simp [L]
  have hne : L ≠ [] := by
    intro hnil
    have := congrArg List.length hnil
    simp [L] at this
    omega
  have hL : ∀ B ∈ L, B.Nonempty := by
    intro B hB
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hB
    exact hA i
  have hsum : L.sum = ∑ i : Fin h, A i := by simp [L, Fin.sum_univ_def]
  have hk := Finset.list_sum_card_add_stabilizer_le hlen hne hL
  rw [hsum, hlen] at hk
  have hsum_ne : (∑ i : Fin h, A i).Nonempty := fin_sum_finset_nonempty A hA
  have h0K : (0 : G) ∈ (∑ i : Fin h, A i).addStabilizer :=
    Finset.zero_mem_addStabilizer hsum_ne
  have hmap_le : (∑ i : Fin h, #(A i)) ≤
      (L.map fun B ↦ #(B + (∑ i : Fin h, A i).addStabilizer)).sum := by
    have h1 : (L.map Finset.card).sum ≤
        (L.map fun B ↦ #(B + (∑ i : Fin h, A i).addStabilizer)).sum := by
      refine List.sum_le_sum fun B _ ↦ ?_
      exact Finset.card_le_card fun b hb ↦ Finset.mem_add.mpr ⟨b, hb, 0, h0K, add_zero b⟩
    have h2 : (L.map Finset.card).sum = ∑ i : Fin h, #(A i) := by
      simp [L, List.map_map, Function.comp_def, Fin.sum_univ_def]
    omega
  omega

/-- **Kneser's Theorem** specialized to `h`-fold sumsets (`1 ≤ h`, `A` nonempty):
`h * #A ≤ #(h • A) + (h - 1) * #(h • A).addStabilizer`. -/
theorem kneser_nsmul {G : Type*} [AddCommGroup G] [DecidableEq G] {h : ℕ} (hh : 1 ≤ h)
    {A : Finset G} (hA : A.Nonempty) :
    h * #A ≤ #(h • A) + (h - 1) * #(h • A).addStabilizer := by
  have hk := kneser_sum_fin hh (fun _ : Fin h ↦ A) (fun _ ↦ hA)
  have hsum_eq : (∑ _ : Fin h, A) = h • A := by simp
  simpa [hsum_eq] using hk

/-- Adding the stabilizer of `h • A` to `A` leaves `h • A` unchanged (`1 ≤ h`). -/
theorem nsmul_add_addStabilizer {G : Type*} [AddCommGroup G] [DecidableEq G] {h : ℕ}
    (hh : 1 ≤ h) (A : Finset G) :
    h • (A + (h • A).addStabilizer) = h • A := by
  by_cases hA : A.Nonempty
  · set K := (h • A).addStabilizer
    have hK_add : K + K = K := Finset.addStabilizer_add_self (nsmul_nonempty hA)
    have hK_nsmul : ∀ m : ℕ, 1 ≤ m → m • K = K := by
      intro m hm
      induction m with
      | zero => omega
      | succ k ih =>
        rcases k with _ | k
        · simp
        · rw [succ_nsmul, ih (by omega), hK_add]
    rw [nsmul_add_distrib, hK_nsmul h hh, Finset.add_addStabilizer_eq_self (nsmul_nonempty hA)]
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    subst hA
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
    simp

/-- **Lemma 2.1**: If `A` is an `h`-incomplete subset of maximum size
`hCriticalNumber G h - 1` (`1 ≤ h`) and `H` is the stabilizer of `h • A` with finset carrier `K`,
then `A` and `h • A` are unions of full cosets of `H` (`A + K = A` and `(h • A) + K = h • A`),
and their coset counts `k₁ = #(A.image (QuotientAddGroup.mk' H))` and
`k₂ = #((h • A).image (QuotientAddGroup.mk' H))` satisfy
`#A = k₁ * #K`, `#(h • A) = k₂ * #K`, `Fintype.card G = Fintype.card (G ⧸ H) * #K`,
`h * k₁ - h + 1 ≤ k₂`, and `k₂ < Fintype.card (G ⧸ H)`. -/
theorem lemma_k2_ge {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {h : ℕ}
    (hh : 1 ≤ h) {A : Finset G} (hinc : IsHIncomplete h A)
    (hmax : #A = hCriticalNumber G h - 1)
    [DecidableEq (G ⧸ AddAction.stabilizer G (h • A))] :
    let H := AddAction.stabilizer G (h • A)
    let K := (h • A).addStabilizer
    let k₁ := #(A.image (QuotientAddGroup.mk' H))
    let k₂ := #((h • A).image (QuotientAddGroup.mk' H))
    A + K = A ∧ (h • A) + K = h • A ∧
      #A = k₁ * #K ∧ #(h • A) = k₂ * #K ∧
      Fintype.card G = Fintype.card (G ⧸ H) * #K ∧
      h * k₁ - h + 1 ≤ k₂ ∧ k₂ < Fintype.card (G ⧸ H) := by
  intro H K k₁ k₂
  obtain ⟨hAne, hne_univ⟩ := isHIncomplete_iff.mp hinc
  have hK_mem : ∀ g : G, g ∈ K ↔ g ∈ H := fun g ↦
    Finset.mem_addStabilizer_iff_mem_stabilizer (nsmul_nonempty hAne)
  have hK_ne : K.Nonempty := Finset.addStabilizer_nonempty (nsmul_nonempty hAne)
  have h0K : (0 : G) ∈ K := Finset.zero_mem_addStabilizer (nsmul_nonempty hAne)
  have hK_pos : 0 < #K := hK_ne.card_pos
  have hA_sub : A ⊆ A + K := fun a ha ↦ Finset.mem_add.mpr ⟨a, ha, 0, h0K, add_zero a⟩
  have hAK_eq : A + K = A := by
    refine Finset.Subset.antisymm ?_ hA_sub
    by_contra hnot
    have hlt : #A < #(A + K) := Finset.card_lt_card (ssubset_iff_subset_ne.mpr
      ⟨hA_sub, fun heq ↦ hnot heq.symm.subset⟩)
    have hge : hCriticalNumber G h ≤ #(A + K) := by
      have h1 := one_le_hCriticalNumber G h
      omega
    have huniv : h • (A + K) = Finset.univ := nsmul_eq_univ_of_hCriticalNumber_le hge
    rw [nsmul_add_addStabilizer hh A] at huniv
    exact hne_univ huniv
  have hhAK_eq : (h • A) + K = h • A := Finset.add_addStabilizer_eq_self (nsmul_nonempty hAne)
  have hcard_A : #A = k₁ * #K := by
    have h1 := Finset.card_add_addSubgroup_eq_card_image_add_card H hK_mem A
    rwa [hAK_eq] at h1
  have hcard_hA : #(h • A) = k₂ * #K := by
    have h1 := Finset.card_add_addSubgroup_eq_card_image_add_card H hK_mem (h • A)
    rwa [hhAK_eq] at h1
  have hcard_G : Fintype.card G = Fintype.card (G ⧸ H) * #K := by
    have huniv_add : (Finset.univ : Finset G) + K = Finset.univ := by
      ext x
      simp only [Finset.mem_univ, iff_true]
      exact Finset.mem_add.mpr ⟨x, Finset.mem_univ x, 0,
        Finset.zero_mem_addStabilizer (nsmul_nonempty hAne), add_zero x⟩
    have h1 := Finset.card_add_addSubgroup_eq_card_image_add_card H hK_mem
      (Finset.univ : Finset G)
    rw [huniv_add, Finset.card_univ] at h1
    have himg : (Finset.univ : Finset G).image (QuotientAddGroup.mk' H) = Finset.univ := by
      ext q
      simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      exact QuotientAddGroup.mk'_surjective H q
    rw [himg, Finset.card_univ] at h1
    exact h1
  have hkneser := kneser_nsmul hh hAne
  rw [hcard_A, hcard_hA] at hkneser
  have hk_ineq : h * k₁ ≤ k₂ + (h - 1) := by
    have hmul : h * k₁ * #K ≤ (k₂ + (h - 1)) * #K := by
      calc h * k₁ * #K = h * (k₁ * #K) := by ring
        _ ≤ k₂ * #K + (h - 1) * #K := hkneser
        _ = (k₂ + (h - 1)) * #K := by ring
    exact Nat.le_of_mul_le_mul_right hmul hK_pos
  have hk1_pos : 1 ≤ k₁ := by
    have : 0 < k₁ * #K := by rw [← hcard_A]; exact hAne.card_pos
    exact Nat.pos_of_mul_pos_right this
  have hk2_ge : h * k₁ - h + 1 ≤ k₂ := by
    have h1 : h * 1 ≤ h * k₁ := Nat.mul_le_mul_left h hk1_pos
    omega
  have hk2_lt : k₂ < Fintype.card (G ⧸ H) := by
    have hlt : #(h • A) < Fintype.card G := (isHIncomplete_iff_card_lt hAne).mp hinc
    rw [hcard_hA, hcard_G] at hlt
    exact Nat.lt_of_mul_lt_mul_right hlt
  exact ⟨hAK_eq, hhAK_eq, hcard_A, hcard_hA, hcard_G, hk2_ge, hk2_lt⟩

/-- Preimage of a finset `B ⊆ Q` along a surjective additive homomorphism `φ : G →+ Q` commutes
with `h • ·` (`1 ≤ h`) and scales cardinality by `Fintype.card G / Fintype.card Q`. -/
theorem lemma_surjective_preimage {G Q : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [AddCommGroup Q] [Fintype Q] [DecidableEq Q] (φ : G →+ Q) (hφ : Function.Surjective φ)
    {h : ℕ} (hh : 1 ≤ h) (B : Finset Q) :
    let A := Finset.univ.filter (fun g ↦ φ g ∈ B)
    h • A = Finset.univ.filter (fun g ↦ φ g ∈ h • B) ∧
      #A = (Fintype.card G / Fintype.card Q) * #B ∧
      #(h • A) = (Fintype.card G / Fintype.card Q) * #(h • B) := by
  intro A
  have hpre_nsmul : h • Finset.univ.filter (fun g ↦ φ g ∈ B) =
      Finset.univ.filter (fun g ↦ φ g ∈ h • B) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
    clear hh
    induction k with
    | zero =>
      ext g
      simp
    | succ m ih =>
      have hsucc1 : (m + 1 + 1) • Finset.univ.filter (fun g ↦ φ g ∈ B) =
          (m + 1) • Finset.univ.filter (fun g ↦ φ g ∈ B) +
            Finset.univ.filter (fun g ↦ φ g ∈ B) := succ_nsmul _ _
      have hsucc2 : (m + 1 + 1) • B = (m + 1) • B + B := succ_nsmul _ _
      rw [hsucc1, hsucc2, ih]
      ext g
      simp only [Finset.mem_add, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, hx, y, hy, rfl⟩
        rw [map_add]
        exact Finset.mem_add.mp (Finset.add_mem_add hx hy)
      · rintro ⟨u, hu, v, hv, hsum⟩
        obtain ⟨y, rfl⟩ := hφ v
        refine ⟨g - y, ?_, y, hv, sub_add_cancel g y⟩
        rw [map_sub, ← hsum, add_sub_cancel_right]
        exact hu
  have hfiber_card : ∀ q : Q, #(Finset.univ.filter (fun g : G ↦ φ g = q)) =
      #(Finset.univ.filter (fun g : G ↦ φ g = 0)) := by
    intro q
    obtain ⟨g₀, rfl⟩ := hφ q
    refine Finset.card_bij (fun g _ ↦ g - g₀) ?_ ?_ ?_
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      rw [map_sub, hg, sub_self]
    · intro g₁ _ g₂ _ hsub
      exact sub_left_inj.mp hsub
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine ⟨x + g₀, ?_, add_sub_cancel_right x g₀⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_add, hx, zero_add]
  have hker_card : #(Finset.univ.filter (fun g : G ↦ φ g = 0)) =
      Fintype.card G / Fintype.card Q := by
    have hpart : (Finset.univ : Finset G) =
        (Finset.univ : Finset Q).biUnion (fun q ↦ Finset.univ.filter (fun g : G ↦ φ g = q)) := by
      ext g
      simp
    have hcard := congrArg Finset.card hpart
    rw [Finset.card_univ, Finset.card_biUnion] at hcard
    · simp only [hfiber_card, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hcard
      have hQ_pos : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨0⟩
      rw [hcard, Nat.mul_div_cancel_left _ hQ_pos]
    · intro q₁ _ q₂ _ hne
      exact Finset.disjoint_left.mpr fun g hg₁ hg₂ ↦
        hne ((Finset.mem_filter.mp hg₁).2.symm.trans (Finset.mem_filter.mp hg₂).2)
  have hpre_card : ∀ S : Finset Q,
      #(Finset.univ.filter (fun g : G ↦ φ g ∈ S)) = (Fintype.card G / Fintype.card Q) * #S := by
    intro S
    have hpart : Finset.univ.filter (fun g : G ↦ φ g ∈ S) =
        S.biUnion (fun q ↦ Finset.univ.filter (fun g : G ↦ φ g = q)) := by
      ext g
      simp
    rw [hpart, Finset.card_biUnion]
    · simp only [hfiber_card, hker_card, Finset.sum_const, smul_eq_mul, mul_comm]
    · intro q₁ _ q₂ _ hne
      exact Finset.disjoint_left.mpr fun g hg₁ hg₂ ↦
        hne ((Finset.mem_filter.mp hg₁).2.symm.trans (Finset.mem_filter.mp hg₂).2)
  refine ⟨hpre_nsmul, hpre_card B, ?_⟩
  rw [hpre_nsmul, hpre_card (h • B)]

/-- **Lemma 2.2**: If `H` is an additive subgroup of `G` of index
`d = Nat.card (G ⧸ H)`, `φ = QuotientAddGroup.mk' H`, and `A = φ⁻¹(B)` for `B ⊆ G ⧸ H`,
then `#A = (Fintype.card G / d) * #B` and `#(h • A) = (Fintype.card G / d) * #(h • B)` (`1 ≤ h`). -/
theorem lemma_phi_inverse {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (H : AddSubgroup G) [DecidableEq (G ⧸ H)] {h : ℕ} (hh : 1 ≤ h) (B : Finset (G ⧸ H)) :
    let φ := QuotientAddGroup.mk' H
    let d := Nat.card (G ⧸ H)
    let A := Finset.univ.filter (fun g ↦ φ g ∈ B)
    #A = (Fintype.card G / d) * #B ∧ #(h • A) = (Fintype.card G / d) * #(h • B) := by
  classical
  have hres := lemma_surjective_preimage (QuotientAddGroup.mk' H)
    (QuotientAddGroup.mk'_surjective H) hh B
  simp only [Nat.card_eq_fintype_card]
  exact ⟨hres.2.1, hres.2.2⟩

end KneserAndPreimage

end Papers.arxiv_2211_13678
