module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Fox, Sammy Luo, Huy Tuan Pham, Yunkun
   Zhou, "Small subsets with large sumset: Beyond the Cauchy–Davenport bound", arXiv:2210.07196,
   https://arxiv.org/abs/2210.07196, DOI: https://doi.org/10.1017/s0963548324000014. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2210_07196.Defs
public import PaperLib.Combinatorics.Additive.FreimanRectification
public import PaperLib.Combinatorics.Additive.PlunneckeRuzsa
public import PaperLib.Combinatorics.Additive.ProgressionSumset
public import PaperLib.Combinatorics.Additive.ThreeElementSumset

import PaperLib.Combinatorics.Additive.Kneser
import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rectification and Small-Doubling Structure Bounds in $\mathbb{Z}_p$

This module formalizes Corollary 3.4 through Lemma 3.7 of Section 3 of Jacob
Fox, Sammy Luo, Huy Tuan Pham, and Yunkun Zhou, *Small subsets with large sumset: Beyond the
Cauchy–Davenport bound* (`arXiv:2210.07196`):

* `Papers.arxiv_2210_07196.exists_isAddFreimanIso_nsmul_union_int` (Corollary 3.4 /
  ): Freiman $s$-isomorphism of $t(A \cup B)$ with a subset of $\mathbb{Z}$ when
  $|A| = |B| < cp$ and $|A + B| \le \lambda |A|$.
* `Papers.arxiv_2210_07196.exists_subset_card_le_three_card_add_ge_of_bounded_doubling`
  (Lemma 3.5 / ): three-element Cauchy–Davenport bound in
  $\mathbb{Z}_p$ under bounded sumset $|A + B| \le \lambda n$.
* `Papers.arxiv_2210_07196.exists_subset_card_le_three_card_add_ge_of_close_interval`
  (Lemma 3.6 / ): three-element Cauchy–Davenport bound when $B$ is
  covered by an arithmetic progression of length $(1 + c)|B|$.
* `Papers.arxiv_2210_07196.isContainedInAP_of_card_sub_lt_param` and
  `Papers.arxiv_2210_07196.isContainedInAP_of_card_sub_lt` (Lemma 3.7 /
  ): Freiman's $(2 + c)$-structure theorem in $\mathbb{Z}_p$ for sets
  with $|B - B| < (2 + c)|B| < 4cp$.

## Main declarations

* `Papers.arxiv_2210_07196.exists_isAddFreimanIso_nsmul_union_int`
* `Papers.arxiv_2210_07196.exists_subset_card_le_three_card_add_ge_of_bounded_doubling`
* `Papers.arxiv_2210_07196.exists_subset_card_le_three_card_add_ge_of_close_interval`
* `Papers.arxiv_2210_07196.isContainedInAP_of_card_sub_lt_param`
* `Papers.arxiv_2210_07196.isContainedInAP_of_card_sub_lt`

## Source correspondence

From Section 3 (, lines 300–347) of `main.tex`
(`arXiv:2210.07196`):
* Theorem 3.2 /  (line 308): `Int.exists_subset_card_le_three_card_add_ge`
  (from `PaperLib.Combinatorics.Additive.ThreeElementSumset`).
* Theorem 3.3 /  (line 313): `PaperLib.ZMod.freiman_rectification` (from
  `PaperLib.Combinatorics.Additive.FreimanRectification`).
* Lemma 3.1 /  (line 317): `Finset.pluennecke_ruzsa_sum_le` (from
  `PaperLib.Combinatorics.Additive.PlunneckeRuzsa`).
* Corollary 3.4 /  (line 321): `exists_isAddFreimanIso_nsmul_union_int`.
* Lemma 3.5 /  (line 329):
  `exists_subset_card_le_three_card_add_ge_of_bounded_doubling`.
* Lemma 3.6 /  (line 340):
  `exists_subset_card_le_three_card_add_ge_of_close_interval`.
* Lemma 3.7 /  (line 344): `isContainedInAP_of_card_sub_lt`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Finset Pointwise

namespace Papers.arxiv_2210_07196

/-! ### General Helpers -/

section Helpers

private lemma card_add_eq_card_image_add_of_isAddFreimanIso {α β : Type*}
    [AddCommMonoid α] [AddCommMonoid β] [DecidableEq α] [DecidableEq β]
    {U A' B' : Finset α} {R : Finset β} {φ : α → β}
    (hφ : IsAddFreimanIso 2 (U : Set α) (R : Set β) φ) (hA' : A' ⊆ U) (hB' : B' ⊆ U) :
    #(A' + B') = #(A'.image φ + B'.image φ) := by
  have hrep : ∀ y : ↥(A'.image φ + B'.image φ), ∃ ab : ↥A' × ↥B', φ ab.1 + φ ab.2 = (y : β) := by
    rintro ⟨y, hy⟩; rcases Finset.mem_add.mp hy with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    rcases Finset.mem_image.mp hx₁ with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨b, hb, rfl⟩; exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  choose rep hrep_eq using hrep
  refine (Finset.card_bij (fun y hy ↦ ((rep ⟨y, hy⟩).1 : α) + ((rep ⟨y, hy⟩).2 : α))
    (fun y hy ↦ Finset.add_mem_add (rep ⟨y, hy⟩).1.2 (rep ⟨y, hy⟩).2.2) ?_ ?_).symm
  · intro y₁ hy₁ y₂ hy₂ heq
    have h1 := (hφ.add_eq_add (hA' (rep ⟨y₁, hy₁⟩).1.2) (hB' (rep ⟨y₁, hy₁⟩).2.2)
      (hA' (rep ⟨y₂, hy₂⟩).1.2) (hB' (rep ⟨y₂, hy₂⟩).2.2)).mpr heq
    exact (hrep_eq ⟨y₁, hy₁⟩).symm.trans (h1.trans (hrep_eq ⟨y₂, hy₂⟩))
  · intro x hx; rcases Finset.mem_add.mp hx with ⟨a, ha, b, hb, rfl⟩
    have hy : φ a + φ b ∈ A'.image φ + B'.image φ :=
      Finset.add_mem_add (Finset.mem_image_of_mem φ ha) (Finset.mem_image_of_mem φ hb)
    exact ⟨φ a + φ b, hy, (hφ.add_eq_add (hA' (rep ⟨φ a + φ b, hy⟩).1.2)
      (hB' (rep ⟨φ a + φ b, hy⟩).2.2) (hA' ha) (hB' hb)).mp (hrep_eq ⟨φ a + φ b, hy⟩)⟩

private lemma card_sub_eq_card_sub_of_isAddFreimanIso {α β : Type*}
    [AddCommGroup α] [AddCommGroup β] [DecidableEq α] [DecidableEq β]
    {U : Finset α} {R : Finset β} {φ : α → β}
    (hφ : IsAddFreimanIso 2 (U : Set α) (R : Set β) φ) : #(U - U) = #(R - R) := by
  have hR : U.image φ = R := by
    ext y; simp only [Finset.mem_image]
    exact ⟨fun ⟨x, hx, hφx⟩ ↦ hφx ▸ hφ.bijOn.mapsTo hx,
      fun hy ↦ let ⟨x, hx, hxφ⟩ := hφ.bijOn.surjOn hy; ⟨x, hx, hxφ⟩⟩
  have hrep : ∀ y : ↥(R - R), ∃ ab : ↥U × ↥U, φ ab.1 - φ ab.2 = (y : β) := by
    rintro ⟨y, hy⟩; rw [← hR] at hy
    rcases Finset.mem_sub.mp hy with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    rcases Finset.mem_image.mp hx₁ with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨b, hb, rfl⟩; exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  choose rep hrep_eq using hrep
  refine (Finset.card_bij (fun y hy ↦ ((rep ⟨y, hy⟩).1 : α) - ((rep ⟨y, hy⟩).2 : α))
    (fun y hy ↦ Finset.sub_mem_sub (rep ⟨y, hy⟩).1.2 (rep ⟨y, hy⟩).2.2) ?_ ?_).symm
  · intro y₁ hy₁ y₂ hy₂ heq
    have hsum_b := (hφ.add_eq_add (rep ⟨y₁, hy₁⟩).1.2 (rep ⟨y₂, hy₂⟩).2.2
      (rep ⟨y₂, hy₂⟩).1.2 (rep ⟨y₁, hy₁⟩).2.2).mpr (sub_eq_sub_iff_add_eq_add.mp heq)
    exact (hrep_eq ⟨y₁, hy₁⟩).symm.trans
      ((sub_eq_sub_iff_add_eq_add.mpr hsum_b).trans (hrep_eq ⟨y₂, hy₂⟩))
  · intro x hx; rcases Finset.mem_sub.mp hx with ⟨a, ha, b, hb, rfl⟩
    have hy : φ a - φ b ∈ R - R := Finset.sub_mem_sub (hφ.bijOn.mapsTo ha) (hφ.bijOn.mapsTo hb)
    have hsum_a := (hφ.add_eq_add (rep ⟨φ a - φ b, hy⟩).1.2 hb ha
      (rep ⟨φ a - φ b, hy⟩).2.2).mp (sub_eq_sub_iff_add_eq_add.mp (hrep_eq ⟨φ a - φ b, hy⟩))
    exact ⟨φ a - φ b, hy, sub_eq_sub_iff_add_eq_add.mpr hsum_a⟩

private lemma isAddFreimanIso_translate_sub {α β : Type*}
    [AddCommGroup α] [AddCommGroup β] [DecidableEq α] [DecidableEq β]
    {s : ℕ} {U : Finset α} {R : Finset β} {φ : α → β}
    (hφ : IsAddFreimanIso s (U : Set α) (R : Set β) φ) (a₀ : α) (r₀ : β) :
    IsAddFreimanIso s ((U.image (· - a₀) : Finset α) : Set α)
      ((R.image (· - r₀) : Finset β) : Set β) (fun u ↦ φ (u + a₀) - r₀) where
  bijOn := by
    refine ⟨fun u hu ↦ ?_, fun u₁ hu₁ u₂ hu₂ heq ↦ ?_, fun y hy ↦ ?_⟩
    · rcases Finset.mem_image.mp hu with ⟨a, ha, rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨φ a, hφ.bijOn.mapsTo ha, by simp [sub_add_cancel]⟩)
    · rcases Finset.mem_image.mp hu₁ with ⟨a₁, ha₁, rfl⟩
      rcases Finset.mem_image.mp hu₂ with ⟨a₂, ha₂, rfl⟩
      simp only [sub_add_cancel, sub_left_inj] at heq; rw [hφ.bijOn.injOn ha₁ ha₂ heq]
    · rcases Finset.mem_image.mp hy with ⟨r, hr, rfl⟩
      rcases hφ.bijOn.surjOn hr with ⟨a, ha, rfl⟩
      exact ⟨a - a₀, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ha), by simp [sub_add_cancel]⟩
  map_sum_eq_map_sum m₁ m₂ hm₁ hm₂ hc₁ hc₂ := by
    have hm_sub : ∀ {m : Multiset α}, (∀ ⦃x⦄, x ∈ m → x ∈ (U.image (· - a₀) : Set α)) →
        ∀ ⦃x⦄, x ∈ m.map (· + a₀) → x ∈ (U : Set α) := by
      intro m hm x hx; rcases Multiset.mem_map.mp hx with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp (hm hu) with ⟨a, ha, rfl⟩; simpa [sub_add_cancel] using ha
    have hiff := hφ.map_sum_eq_map_sum (hm_sub hm₁) (hm_sub hm₂) (by simp [hc₁]) (by simp [hc₂])
    have hmap : ∀ (m : Multiset α), m.card = s →
        (m.map fun u ↦ φ (u + a₀) - r₀).sum = ((m.map (· + a₀)).map φ).sum - s • r₀ := fun m hc ↦ by
      simp only [Multiset.map_map, Function.comp_def, sub_eq_add_neg, Multiset.sum_map_add,
        Multiset.map_const', Multiset.sum_replicate, hc]; congr 1; simp
    have hsum : ∀ (m : Multiset α), m.card = s → (m.map (· + a₀)).sum = m.sum + s • a₀ := fun m hc ↦
      by simp [Multiset.sum_map_add, Multiset.map_const', Multiset.sum_replicate, hc]
    rw [hmap m₁ hc₁, hmap m₂ hc₂, sub_left_inj, hiff, hsum m₁ hc₁, hsum m₂ hc₂, add_left_inj]


private lemma sum_ite_const {α : Type*} [DecidableEq α] (S T : Finset α) (a b : ℕ) :
    ∑ u ∈ S, (if u ∈ T then a else b) = #(S ∩ T) * a + #(S \ T) * b := by
  rw [← Finset.sum_sdiff (Finset.inter_subset_left (s₁ := S) (s₂ := T)), add_comm,
    Finset.sdiff_inter_self_left]
  congr 1
  · refine (Finset.sum_congr rfl fun u hu ↦ ?_).trans (by rw [Finset.sum_const, smul_eq_mul])
    simp only [(Finset.mem_inter.mp hu).2, ↓reduceIte]
  · refine (Finset.sum_congr rfl fun u hu ↦ ?_).trans (by rw [Finset.sum_const, smul_eq_mul])
    simp only [(Finset.mem_sdiff.mp hu).2, ↓reduceIte]

private lemma sum_fibers_card_ge {α β : Type*} [DecidableEq β]
    (S : Finset α) (π : α → β) (T : Finset β) (w : β → ℕ)
    (hw : ∀ b ∈ T, w b ≤ #(S.filter fun a ↦ π a = b)) : ∑ b ∈ T, w b ≤ #S := by
  classical
  have hdisj : Set.PairwiseDisjoint (T : Set β) (fun b ↦ S.filter fun a ↦ π a = b) := by
    intro b₁ _ b₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    exact hne ((Finset.mem_filter.mp ha₁).2.symm.trans (Finset.mem_filter.mp ha₂).2)
  calc ∑ b ∈ T, w b ≤ ∑ b ∈ T, #(S.filter fun a ↦ π a = b) := Finset.sum_le_sum hw
    _ = #(T.biUnion fun b ↦ S.filter fun a ↦ π a = b) := (Finset.card_biUnion hdisj).symm
    _ ≤ #S := Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _)

end Helpers

/-! ### Corollary 3.4, Lemma 3.5, and Lemma 3.6 -/

section CorollaryAndWarmup

/-- **Corollary 3.4** ( in `arXiv:2210.07196`): via Freiman's rectification
principle (`PaperLib.ZMod.freiman_rectification`), for any `lam > 0` and `s, t : ℕ`, there exists
`c > 0` such that whenever `A, B ⊆ ZMod p` satisfy `#A = #B < c * p` and `#(A + B) ≤ lam * #A`,
the dilated union `t • (A ∪ B)` is Freiman `s`-isomorphic to a finite subset of `ℤ`. -/
theorem exists_isAddFreimanIso_nsmul_union_int
    {lam : ℝ} (_hlam : 0 < lam) (s t : ℕ) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {p : ℕ} [Fact p.Prime] (A B : Finset (ZMod p)),
        #A = #B → (#A : ℝ) < c * (p : ℝ) → (#(A + B) : ℝ) ≤ lam * (#A : ℝ) →
        ∃ (R : Finset ℤ) (φ : ZMod p → ℤ),
          IsAddFreimanIso s ((t • (A ∪ B) : Finset (ZMod p)) : Set (ZMod p)) (R : Set ℤ) φ := by
  let M : ℝ := max 1 lam; have hM1 : 1 ≤ M := le_max_left 1 lam
  let lam' : ℝ := (2 * (t : ℝ) + 1) * M ^ (4 * t); let c' : ℝ := (t : ℝ) + 1
  have hlam'_pos : 0 < lam' := by positivity
  have hc'_pos : 0 < c' := by positivity
  obtain ⟨c₀, hc₀_pos, hRect_inst⟩ := PaperLib.ZMod.freiman_rectification lam' s hlam'_pos
  refine ⟨c₀ / (c' * M ^ (2 * t)), by positivity, fun {p} hp A B hAB hAp hsum ↦ ?_⟩
  rcases A.eq_empty_or_nonempty with rfl | hA
  · obtain rfl : B = ∅ := Finset.card_eq_zero.mp (by simpa using hAB.symm)
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · refine ⟨({0} : Finset ℤ), fun _ ↦ 0, ?_⟩
      have h0 : ((0 : ℕ) • ((∅ : Finset (ZMod p)) ∪ ∅) : Finset (ZMod p)) = {0} := by ext x; simp
      rw [h0]; refine ⟨⟨fun x hx ↦ by
          simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx; subst hx; simp,
        fun x hx y hy _ ↦ by
          simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy; exact hx.trans hy.symm,
        fun y hy ↦ by
          simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hy
          subst hy; exact ⟨0, by simp, rfl⟩⟩, fun m₁ m₂ hm₁ hm₂ _ _ ↦ ?_⟩
      have hzero : ∀ m : Multiset (ZMod p),
          (∀ ⦃x⦄, x ∈ m → x ∈ (({0} : Finset (ZMod p)) : Set (ZMod p))) →
          (m.map fun _ : ZMod p ↦ (0 : ℤ)).sum = 0 ∧ m.sum = 0 := fun m hm ↦
        ⟨Multiset.sum_eq_zero fun _ hz ↦ by rcases Multiset.mem_map.mp hz with ⟨_, _, rfl⟩; rfl,
          Multiset.sum_eq_zero fun _ hz ↦ by simpa using hm hz⟩
      simp only [(hzero m₁ hm₁).1, (hzero m₂ hm₂).1, (hzero m₁ hm₁).2, (hzero m₂ hm₂).2]
    · refine ⟨∅, fun _ ↦ 0, ?_⟩
      have hempty : (t • ((∅ : Finset (ZMod p)) ∪ ∅) : Finset (ZMod p)) = ∅ := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht_pos.ne'; simp [succ_nsmul']
      rw [hempty, Finset.coe_empty, Finset.coe_empty]; exact isAddFreimanIso_empty
  · have hAB_M : (#(A + B) : ℝ) ≤ M * (#A : ℝ) :=
      hsum.trans (mul_le_mul_of_nonneg_right (le_max_right 1 lam) (Nat.cast_nonneg _))
    let U : Finset (ZMod p) := t • (A ∪ B); have hmax : max 1 M = M := max_eq_right hM1
    have hU_card : (#U : ℝ) ≤ c' * M ^ (2 * t) * (#A : ℝ) := by
      simpa only [U, c', hmax] using Finset.card_nsmul_union_le hA hAB hAB_M t
    have hUp : (#U : ℝ) < c₀ * (p : ℝ) := by
      have hne : c' * M ^ (2 * t) ≠ 0 := by positivity
      calc (#U : ℝ) ≤ c' * M ^ (2 * t) * (#A : ℝ) := hU_card
        _ < c' * M ^ (2 * t) * (c₀ / (c' * M ^ (2 * t)) * (p : ℝ)) := by gcongr
        _ = c₀ * (p : ℝ) := by field_simp
    have hUU_bound : (#(U + U) : ℝ) ≤ lam' * (#A : ℝ) := by
      have hUU_eq : U + U = (2 * t) • (A ∪ B) := by dsimp only [U]; rw [← add_nsmul, two_mul]
      have hcast : ((2 * t : ℕ) : ℝ) + 1 = 2 * (t : ℝ) + 1 := by push_cast; ring
      have hexp : 2 * (2 * t) = 4 * t := by ring
      rw [hUU_eq]
      simpa only [lam', hmax, hcast, hexp] using Finset.card_nsmul_union_le hA hAB hAB_M (2 * t)
    have hUU : (#(U + U) : ℝ) ≤ lam' * (#U : ℝ) := by
      rcases Nat.eq_zero_or_pos t with rfl | ht_pos
      · have hU0 : U = {0} := by ext x; simp [U]
        have hUU0 : U + U = {0} := by ext x; simp [hU0]
        rw [hUU0, hU0, Finset.card_singleton]; simp [lam']
      · obtain ⟨a₀, ha₀⟩ := hA
        have hA_le_U : #A ≤ #U := by
          refine Finset.card_le_card_of_injOn (fun a ↦ a + (t - 1) • a₀)
            (fun a ha ↦ ?_) (fun _ _ _ _ h ↦ add_right_cancel h)
          have h1 : a + (t - 1) • a₀ ∈ 1 • (A ∪ B) + (t - 1) • (A ∪ B) :=
            Finset.add_mem_add (by simpa using Finset.mem_union_left _ ha)
              (Finset.nsmul_mem_nsmul (Finset.mem_union_left _ ha₀))
          rw [← add_nsmul, show 1 + (t - 1) = t by omega] at h1; exact Finset.mem_coe.mpr h1
        exact hUU_bound.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hA_le_U) hlam'_pos.le)
    exact hRect_inst U hUp hUU

/-- **Lemma 3.5** ( in `arXiv:2210.07196`): via Freiman's
rectification principle (`PaperLib.ZMod.freiman_rectification`), for every `lam > 0` there exists
`α > 0` such that whenever nonempty subsets `A, B ⊆ ZMod p` satisfy `#A = #B ≤ α * p` and
`#(A + B) ≤ lam * #A`, there exists `B_s ⊆ B` with `#B_s ≤ 3` and `2 * #A - 1 ≤ #(A + B_s)`. -/
theorem exists_subset_card_le_three_card_add_ge_of_bounded_doubling
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ α : ℝ, 0 < α ∧
      ∀ {p : ℕ} [Fact p.Prime] (A B : Finset (ZMod p)),
        A.Nonempty → #A = #B → (#A : ℝ) ≤ α * (p : ℝ) → (#(A + B) : ℝ) ≤ lam * (#A : ℝ) →
        ∃ B_s ⊆ B, #B_s ≤ 3 ∧ 2 * #A - 1 ≤ #(A + B_s) := by
  obtain ⟨c, hc_pos, hCor⟩ := exists_isAddFreimanIso_nsmul_union_int hlam 2 1
  refine ⟨c / 2, half_pos hc_pos, fun {p} hp A B hA hAB hAp hsum ↦ ?_⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
  obtain ⟨R, φ, hφ1⟩ := hCor A B hAB (by nlinarith) hsum
  have hφ : IsAddFreimanIso 2 ((A ∪ B : Finset (ZMod p)) : Set (ZMod p)) (R : Set ℤ) φ := by
    simpa only [one_nsmul] using hφ1
  have hB : B.Nonempty := Finset.card_pos.mp (hAB ▸ hA.card_pos)
  have hA_inj : Set.InjOn φ (A : Set (ZMod p)) :=
    hφ.bijOn.injOn.mono (Finset.coe_subset.mpr Finset.subset_union_left)
  have hB_inj : Set.InjOn φ (B : Set (ZMod p)) :=
    hφ.bijOn.injOn.mono (Finset.coe_subset.mpr Finset.subset_union_right)
  obtain ⟨B'_Z, hB'_Z_sub, hB'_Z_card, hB'_Z_ge⟩ :=
    Int.exists_subset_card_le_three_card_add_ge (hA.image φ) (hB.image φ)
      ((Finset.card_image_of_injOn hA_inj).trans
        (hAB.trans (Finset.card_image_of_injOn hB_inj).symm))
  let B_s : Finset (ZMod p) := B.filter (fun b ↦ φ b ∈ B'_Z)
  have hB_s_sub : B_s ⊆ B := Finset.filter_subset _ _
  have hB_s_img : B_s.image φ = B'_Z := by
    ext z; simp only [B_s, Finset.mem_image, Finset.mem_filter]
    refine ⟨fun ⟨b, ⟨_, hb⟩, hφb⟩ ↦ hφb ▸ hb, fun hz ↦ ?_⟩
    rcases Finset.mem_image.mp (hB'_Z_sub hz) with ⟨b, hb, rfl⟩; exact ⟨b, ⟨hb, hz⟩, rfl⟩
  have hB_s_card : #B_s ≤ 3 := by
    have : #B_s = #B'_Z := by
      rw [← hB_s_img]
      exact (Finset.card_image_of_injOn (hB_inj.mono (Finset.coe_subset.mpr hB_s_sub))).symm
    omega
  refine ⟨B_s, hB_s_sub, hB_s_card, ?_⟩
  have hsum_eq : #(A + B_s) = #(A.image φ + B'_Z) := by
    rw [← hB_s_img]
    exact card_add_eq_card_image_add_of_isAddFreimanIso hφ Finset.subset_union_left
      (hB_s_sub.trans Finset.subset_union_right)
  rw [Finset.card_image_of_injOn hA_inj] at hB'_Z_ge; omega

/-- **Lemma 3.6** ( in `arXiv:2210.07196`, Theorem 27 of
Bollobás–Leader–Tiba): there exists `c > 0` such that whenever nonempty subsets `A, B ⊆ ZMod p`
satisfy `#A = #B ≤ c * p` and `B` is contained in an arithmetic progression of length at most
`(1 + c) * #B`, there exists `B_s ⊆ B` with `#B_s ≤ 3` and `2 * #A - 1 ≤ #(A + B_s)`. -/
theorem exists_subset_card_le_three_card_add_ge_of_close_interval :
    ∃ c : ℝ, 0 < c ∧
      ∀ {p : ℕ} [Fact p.Prime] (A B : Finset (ZMod p)),
        A.Nonempty → B.Nonempty → #A = #B → (#A : ℝ) ≤ c * (p : ℝ) →
        ZMod.IsContainedInAP B ((1 + c) * (#B : ℝ)) →
        ∃ B_s ⊆ B, #B_s ≤ 3 ∧ 2 * #A - 1 ≤ #(A + B_s) := by
  obtain ⟨c, hc, h⟩ := ZMod.exists_subset_card_le_three_card_add_ge_of_ap_cover
  exact ⟨c, hc, fun A B ↦ h⟩

end CorollaryAndWarmup

/-! ### Lemma 3.7: Freiman's $(2 + c)$-Structure Theorem in $\mathbb{Z}_p$ -/

section Lemma3_7

private lemma int_freiman_diam_le {Z' : Finset ℤ} {M : ℕ}
    (hZ3 : 3 ≤ #Z') (h0 : (0 : ℤ) ∈ Z') (hnonneg : ∀ y ∈ Z', 0 ≤ y)
    (hM : (M : ℤ) ∈ Z') (hleM : ∀ y ∈ Z', y ≤ (M : ℤ))
    (hgcd : Z'.gcd Int.natAbs = 1) {c : ℝ} (hc_pos : 0 < c) (hc_le : c ≤ 1 / 1280)
    (hsub : (#(Z' - Z') : ℝ) < (2 + c) * (#Z' : ℝ)) :
    (M : ℝ) ≤ (1 + c) * (#Z' : ℝ) := by
  by_contra hlt; push Not at hlt
  rcases eq_or_lt_of_le hZ3 with hZ_eq3 | hZ_ge4
  · have hZ_r : (#Z' : ℝ) = 3 := by exact_mod_cast hZ_eq3.symm
    have hM_ge4 : 4 ≤ M := by
      exact_mod_cast (by nlinarith : (3 : ℝ) < (M : ℝ))
    let Z_mid : Finset ℤ := (Z'.erase 0).erase (M : ℤ)
    have hmid_card : #Z_mid = 1 := by
      have h0_ne_M : (M : ℤ) ≠ 0 := by omega
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h0_ne_M, hM⟩),
        Finset.card_erase_of_mem h0, ← hZ_eq3]
    obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hmid_card
    have ha_mem : a ∈ Z_mid := ha_eq ▸ Finset.mem_singleton_self a
    have ha_neM := (Finset.mem_erase.mp ha_mem).1
    have ha_ne0 := (Finset.mem_erase.mp (Finset.mem_erase.mp ha_mem).2).1
    have ha_Z := (Finset.mem_erase.mp (Finset.mem_erase.mp ha_mem).2).2
    have ha_pos : 0 < a := lt_of_le_of_ne (hnonneg a ha_Z) (Ne.symm ha_ne0)
    have ha_ltM : a < (M : ℤ) := lt_of_le_of_ne (hleM a ha_Z) ha_neM
    have ha_ne_sub : a ≠ (M : ℤ) - a := by
      intro heq
      have hM2a : (M : ℤ) = 2 * a := by omega
      have hdvd_Z : ∀ y ∈ Z', a.natAbs ∣ y.natAbs := fun y hy ↦ by
        rcases eq_or_ne y 0 with rfl | hy0
        · simp
        · rcases eq_or_ne y (M : ℤ) with rfl | hyM
          · exact Int.ofNat_dvd.mp (by
              rw [Int.natAbs_of_nonneg ha_pos.le, Int.natAbs_natCast]; exact ⟨2, by omega⟩)
          · have hy_mid : y ∈ Z_mid :=
              Finset.mem_erase.mpr ⟨hyM, Finset.mem_erase.mpr ⟨hy0, hy⟩⟩
            rw [ha_eq, Finset.mem_singleton] at hy_mid; rw [hy_mid]
      have hgcd_dvd := (Finset.dvd_gcd_iff).mpr hdvd_Z
      rw [hgcd] at hgcd_dvd
      have ha1 : a.natAbs = 1 := Nat.dvd_one.mp hgcd_dvd
      omega
    let S7 : Finset ℤ := {0, a, (M : ℤ) - a, (M : ℤ), -a, -((M : ℤ) - a), -(M : ℤ)}
    have hS7_sub : S7 ⊆ Z' - Z' := by
      intro d hd; simp only [S7, Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with hd | hd | hd | hd | hd | hd | hd <;> rw [hd]
      · exact Finset.mem_sub.mpr ⟨0, h0, 0, h0, sub_zero 0⟩
      · exact Finset.mem_sub.mpr ⟨a, ha_Z, 0, h0, sub_zero a⟩
      · exact Finset.mem_sub.mpr ⟨M, hM, a, ha_Z, rfl⟩
      · exact Finset.mem_sub.mpr ⟨M, hM, 0, h0, sub_zero _⟩
      · exact Finset.mem_sub.mpr ⟨0, h0, a, ha_Z, zero_sub a⟩
      · exact Finset.mem_sub.mpr ⟨a, ha_Z, M, hM, by abel⟩
      · exact Finset.mem_sub.mpr ⟨0, h0, M, hM, zero_sub _⟩
    have hS7_card : #S7 = 7 := by
      simp only [S7]
      rw [Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
    have h7_le : (7 : ℝ) ≤ (#(Z' - Z') : ℝ) := by
      exact_mod_cast (hS7_card ▸ Finset.card_le_card hS7_sub)
    rw [hZ_r] at hsub; linarith
  · have hZ4r : (4 : ℝ) ≤ (#Z' : ℝ) := Nat.ofNat_le_cast.mpr hZ_ge4
    have hM_ge5 : 5 ≤ M := by
      exact_mod_cast (by nlinarith : (4 : ℝ) < (M : ℝ))
    have hM_ne0 : NeZero M := ⟨by omega⟩
    let R : Finset (ZMod M) := Z'.image (Int.cast : ℤ → ZMod M)
    have h0R : (0 : ZMod M) ∈ R := Finset.mem_image.mpr ⟨0, h0, Int.cast_zero⟩
    have hR_ne : R.Nonempty := ⟨0, h0R⟩
    have hR_card : #R = #Z' - 1 := by
      have hR_eq : R = (Z'.erase (M : ℤ)).image (Int.cast : ℤ → ZMod M) := by
        ext u; simp only [R, Finset.mem_image, Finset.mem_erase]
        refine ⟨?_, fun ⟨y, ⟨_, hy⟩, hyu⟩ ↦ ⟨y, hy, hyu⟩⟩
        rintro ⟨y, hy, rfl⟩
        by_cases hyM : y = (M : ℤ)
        · subst hyM; exact ⟨0, ⟨by omega, h0⟩, by simp⟩
        · exact ⟨y, ⟨hyM, hy⟩, rfl⟩
      rw [hR_eq, Finset.card_image_of_injOn, Finset.card_erase_of_mem hM]
      intro y₁ hy₁ y₂ hy₂ heq
      have hy1' := Finset.mem_erase.mp hy₁; have hy2' := Finset.mem_erase.mp hy₂
      have := hnonneg y₁ hy1'.2; have := hnonneg y₂ hy2'.2
      have := hleM y₁ hy1'.2; have := hleM y₂ hy2'.2
      rcases (ZMod.intCast_zmod_eq_zero_iff_dvd (y₁ - y₂) M).mp
        (by push_cast; exact sub_eq_zero.mpr heq) with ⟨k, hk⟩
      have hM_z : (5 : ℤ) ≤ (M : ℤ) := Nat.ofNat_le_cast.mpr hM_ge5
      have hlo : -(M : ℤ) < (M : ℤ) * k := by omega
      have hhi : (M : ℤ) * k < (M : ℤ) := by omega
      have hk0 : k = 0 := by nlinarith
      rw [hk0, mul_zero] at hk; omega
    have hgen : AddSubgroup.closure (R : Set (ZMod M)) = ⊤ := by
      ext u; simp only [AddSubgroup.mem_top, iff_true]
      have h1_mem : (1 : ZMod M) ∈ AddSubgroup.closure (R : Set (ZMod M)) := by
        let H : AddSubgroup (ZMod M) := AddSubgroup.closure (R : Set (ZMod M))
        have hgcd_mem : ∀ S : Finset ℤ, S ⊆ Z' → ((S.gcd Int.natAbs : ℕ) : ZMod M) ∈ H := by
          intro S hSZ'; induction S using Finset.induction_on with
          | empty => simp
          | insert a S ha ih =>
            rw [Finset.gcd_insert]
            have ha_mem : (a : ZMod M) ∈ H := AddSubgroup.subset_closure
              (Finset.mem_image_of_mem _ (hSZ' (Finset.mem_insert_self a S)))
            have habs_mem : ((a.natAbs : ℤ) : ZMod M) ∈ H := by
              rcases le_or_gt 0 a with hnn | hneg
              · rwa [Int.natAbs_of_nonneg hnn]
              · rw [Int.ofNat_natAbs_of_nonpos hneg.le]; push_cast; exact H.neg_mem ha_mem
            have hbez := congrArg (Int.cast : ℤ → ZMod M)
              (Nat.gcd_eq_gcd_ab a.natAbs (S.gcd Int.natAbs))
            have hcast : ((Nat.gcd a.natAbs (S.gcd Int.natAbs) : ℕ) : ZMod M) =
                Nat.gcdA a.natAbs (S.gcd Int.natAbs) • ((a.natAbs : ℤ) : ZMod M) +
                  Nat.gcdB a.natAbs (S.gcd Int.natAbs) • ((S.gcd Int.natAbs : ℕ) : ZMod M) := by
              simpa [zsmul_eq_mul, mul_comm] using hbez
            change ((Nat.gcd a.natAbs (S.gcd Int.natAbs) : ℕ) : ZMod M) ∈ H; rw [hcast]
            exact H.add_mem (H.zsmul_mem habs_mem _)
              (H.zsmul_mem (ih (Finset.Subset.trans (Finset.subset_insert a S) hSZ')) _)
        have h1 := hgcd_mem Z' Finset.Subset.rfl; rw [hgcd] at h1; simpa using h1
      rw [show u = (u.val : ℕ) • (1 : ZMod M) by simp]
      exact (AddSubgroup.closure (R : Set (ZMod M))).nsmul_mem h1_mem u.val
    let w : ZMod M → ℕ := fun u ↦ (if u = 0 then 1 else 0) + (if u ∈ R then 1 else 0) + 1
    have hw_le : ∀ u ∈ R - R, w u ≤ #((Z' - Z').filter fun d : ℤ ↦ (d : ZMod M) = u) := by
      intro u hu; dsimp only [w]
      by_cases hu0 : u = 0
      · subst hu0; simp only [↓reduceIte, h0R]; norm_num
        have hsub3 : ({(0 : ℤ), (M : ℤ), -(M : ℤ)} : Finset ℤ) ⊆
            (Z' - Z').filter fun d : ℤ ↦ (d : ZMod M) = 0 := by
          intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
          rcases hd with hd | hd | hd <;> rw [hd]
          · exact Finset.mem_filter.mpr ⟨Finset.mem_sub.mpr ⟨0, h0, 0, h0, sub_zero 0⟩, by simp⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_sub.mpr ⟨M, hM, 0, h0, sub_zero _⟩, by simp⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_sub.mpr ⟨0, h0, M, hM, zero_sub _⟩, by simp⟩
        have hcard3 : #({(0 : ℤ), (M : ℤ), -(M : ℤ)} : Finset ℤ) = 3 := by
          rw [Finset.card_insert_of_notMem (by simp; omega),
            Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
        exact hcard3 ▸ Finset.card_le_card hsub3
      · by_cases huR : u ∈ R
        · simp only [hu0, huR, ↓reduceIte]; norm_num
          rcases Finset.mem_image.mp huR with ⟨z, hzZ', rfl⟩
          have hz0 : z ≠ 0 := fun h0z ↦ hu0 (by simp [h0z])
          have hzM : z ≠ (M : ℤ) := fun hMz ↦ hu0 (by simp [hMz])
          have := hnonneg z hzZ'; have := hleM z hzZ'
          have hsub2 : ({z, z - (M : ℤ)} : Finset ℤ) ⊆
              (Z' - Z').filter fun d : ℤ ↦ (d : ZMod M) = (z : ZMod M) := by
            intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
            rcases hd with hd | hd <;> rw [hd]
            · exact Finset.mem_filter.mpr ⟨Finset.mem_sub.mpr ⟨z, hzZ', 0, h0, sub_zero z⟩, rfl⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_sub.mpr ⟨z, hzZ', M, hM, rfl⟩, by simp⟩
          exact (Finset.card_pair (by omega : z ≠ z - (M : ℤ))) ▸ Finset.card_le_card hsub2
        · simp only [hu0, huR, ↓reduceIte]; norm_num
          rcases Finset.mem_sub.mp hu with ⟨a, ha, b, hb, rfl⟩
          rcases Finset.mem_image.mp ha with ⟨x, hxZ', rfl⟩
          rcases Finset.mem_image.mp hb with ⟨y, hyZ', rfl⟩
          exact ⟨x - y, Finset.mem_filter.mpr
            ⟨Finset.sub_mem_sub hxZ' hyZ', Int.cast_sub x y⟩⟩
    have hsum := sum_fibers_card_ge (Z' - Z') (Int.cast : ℤ → ZMod M) (R - R) w hw_le
    have hR_sub_RR : R ⊆ R - R := fun u hu ↦ Finset.mem_sub.mpr ⟨u, hu, 0, h0R, sub_zero u⟩
    have hsum_eval : ∑ u ∈ R - R, w u = #(R - R) + #Z' := by
      simp only [w, Finset.sum_add_distrib, Finset.sum_ite_eq', hR_sub_RR h0R, ↓reduceIte,
        sum_ite_const, Finset.inter_eq_right.mpr hR_sub_RR, mul_one, mul_zero, add_zero,
        Finset.sum_const, smul_eq_mul]; omega
    rw [hsum_eval] at hsum
    have hfib_r : (#(R - R) : ℝ) + (#Z' : ℝ) ≤ (#(Z' - Z') : ℝ) := by exact_mod_cast hsum
    -- Apply Kneser's theorem to `R` and `-R` in `ZMod M`
    have hkneser := Finset.card_add_stabilizer_add_le hR_ne hR_ne.neg
    rw [← sub_eq_add_neg] at hkneser
    let K : Finset (ZMod M) := (R - R).addStabilizer
    let H : AddSubgroup (ZMod M) := AddAction.stabilizer (ZMod M) (R - R)
    have hRR_ne : (R - R).Nonempty := hR_ne.sub hR_ne
    have hK_mem : ∀ g, g ∈ K ↔ g ∈ H := fun _ ↦ Finset.mem_addStabilizer_iff_mem_stabilizer hRR_ne
    have hK_pos : 0 < #K := Finset.card_addStabilizer_pos hRR_ne
    have hnegK : -R + K = -(R + K) := by
      ext x; simp only [Finset.mem_add, Finset.mem_neg]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨a, ha, rfl⟩, k, hk, rfl⟩
        refine ⟨a + (-k), ⟨a, ha, -k, ?_, rfl⟩, by abel⟩
        exact (hK_mem _).mpr (H.neg_mem ((hK_mem _).mp hk))
      · rintro ⟨_, ⟨a, ha, k, hk, rfl⟩, h⟩
        refine ⟨-a, ⟨a, ha, rfl⟩, -k, (hK_mem _).mpr (H.neg_mem ((hK_mem _).mp hk)), ?_⟩
        rw [← h]; abel
    rw [hnegK, Finset.card_neg, ← two_mul] at hkneser
    classical
    let r : ℕ := #(R.image (QuotientAddGroup.mk' H))
    have hmk_add_k : ∀ (x k : ZMod M), k ∈ K →
        QuotientAddGroup.mk' H (x + k) = QuotientAddGroup.mk' H x := by
      intro x k hk
      change QuotientAddGroup.mk (x + k) = QuotientAddGroup.mk x
      rw [QuotientAddGroup.mk_add,
        (QuotientAddGroup.eq_zero_iff k).mpr ((hK_mem k).mp hk), add_zero]
    have hRK_card : #(R + K) = r * #K := by
      have hfib_sum := Finset.card_eq_sum_card_fiberwise
        (f := QuotientAddGroup.mk' H) (s := R + K) (t := R.image (QuotientAddGroup.mk' H))
        (fun z hz ↦ by
          rcases Finset.mem_add.mp hz with ⟨x, hx, k, hk, rfl⟩
          exact Finset.mem_image.mpr ⟨x, hx, (hmk_add_k x k hk).symm⟩)
      rw [hfib_sum, ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      rcases Finset.mem_image.mp hq with ⟨x, hx, rfl⟩
      refine (Finset.card_bij (s := K)
        (t := (R + K).filter fun a ↦ QuotientAddGroup.mk' H a = QuotientAddGroup.mk' H x)
        (fun k _ ↦ x + k)
        (fun k hk ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_add.mpr ⟨x, hx, k, hk, rfl⟩, hmk_add_k x k hk⟩)
        (fun _ _ _ _ h ↦ add_left_cancel h)
        (fun z hz ↦ by
          rw [Finset.mem_filter] at hz
          have hsubH : z - x ∈ H := (QuotientAddGroup.eq_zero_iff (z - x)).mp
            (by change QuotientAddGroup.mk (z - x) = 0
                rw [QuotientAddGroup.mk_sub, sub_eq_zero]; exact hz.2)
          exact ⟨z - x, (hK_mem _).mpr hsubH, add_sub_cancel x z⟩)).symm
    rw [hRK_card] at hkneser
    have hR_le_RK : #R ≤ r * #K :=
      hRK_card ▸ Finset.card_le_card fun x hx ↦
        Finset.mem_add.mpr ⟨x, hx, 0, Finset.zero_mem_addStabilizer hRR_ne, add_zero x⟩
    by_cases hr1 : r ≤ 1
    · have hR_sub_H : (R : Set (ZMod M)) ⊆ H := by
        intro x hx
        have hq_sub : R.image (QuotientAddGroup.mk' H) ⊆ {0} := fun q hq ↦
          Finset.mem_singleton.mpr (by
            by_contra hq0
            have h0q : (0 : ZMod M ⧸ H) ∈ R.image (QuotientAddGroup.mk' H) :=
              Finset.mem_image.mpr ⟨0, h0R, map_zero _⟩
            have := Finset.one_lt_card.mpr ⟨0, h0q, q, hq, Ne.symm hq0⟩; omega)
        have hq0 : QuotientAddGroup.mk' H x = 0 :=
          Finset.mem_singleton.mp (hq_sub (Finset.mem_image_of_mem _ hx))
        exact (QuotientAddGroup.eq_zero_iff x).mp hq0
      have hH_top : H = ⊤ := eq_top_iff.mpr (hgen ▸ (AddSubgroup.closure_le H).mpr hR_sub_H)
      have hK_univ : K = Finset.univ := by
        ext x; simp only [Finset.mem_univ, hK_mem, hH_top, AddSubgroup.mem_top]
      have hK_eqM : #K = M := by rw [hK_univ, Finset.card_univ, ZMod.card]
      have hr_eq1 : r = 1 := by
        have : 0 < r :=
          Finset.card_pos.mpr ⟨QuotientAddGroup.mk' H 0, Finset.mem_image_of_mem _ h0R⟩
        omega
      have hM_le_RR : (M : ℝ) ≤ (#(R - R) : ℝ) := by
        exact_mod_cast (by rw [hr_eq1, one_mul, hK_eqM] at hkneser; omega : M ≤ #(R - R))
      linarith
    · push Not at hr1
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hK_pos) with hK1 | hK2
      · have hRR_ge : 2 * (#R : ℝ) - 1 ≤ (#(R - R) : ℝ) := by
          have hnat : 2 * #R - 1 ≤ #(R - R) := by
            rw [← hK1] at hkneser hR_le_RK
            simp only [Nat.succ_eq_add_one, zero_add, mul_one] at hkneser hR_le_RK; omega
          have h1 : ((2 * #R - 1 : ℕ) : ℝ) ≤ (#(R - R) : ℝ) := Nat.cast_le.mpr hnat
          rwa [Nat.cast_sub (by omega : 1 ≤ 2 * #R), Nat.cast_mul, Nat.cast_ofNat,
            Nat.cast_one] at h1
        have hR_r : (#R : ℝ) = (#Z' : ℝ) - 1 := by
          exact_mod_cast (by omega : (#R : ℤ) = (#Z' : ℤ) - 1)
        nlinarith
      · have hRR_ge : 3 * (#R : ℝ) ≤ 2 * (#(R - R) : ℝ) := by
          have hnat : 3 * #R ≤ 2 * #(R - R) := by nlinarith
          exact_mod_cast hnat
        have hR_r : (#R : ℝ) = (#Z' : ℝ) - 1 := by
          exact_mod_cast (by omega : (#R : ℤ) = (#Z' : ℤ) - 1)
        nlinarith

private lemma zmod_isContainedInAP_of_int_freimanIso {p : ℕ} {B : Finset (ZMod p)} {Z : Finset ℤ}
    {φ : ZMod p → ℤ} (hφ : IsAddFreimanIso 2 (B : Set (ZMod p)) (Z : Set ℤ) φ)
    {c : ℝ} (hc_pos : 0 < c) (hc_le : c ≤ 1 / 1280)
    (hsub : (#(B - B) : ℝ) < (2 + c) * (#B : ℝ)) :
    ZMod.IsContainedInAP B ((1 + c) * (#B : ℝ)) := by
  by_cases hB3 : #B ≤ 2
  · rcases Nat.eq_zero_or_pos #B with h0 | hpos
    · obtain rfl := Finset.card_eq_zero.mp h0; exact ⟨0, 0, by simp, by simp⟩
    · rcases lt_or_eq_of_le (Nat.succ_le_of_lt hpos) with h1 | h2
      · have hB2r : (#B : ℝ) = 2 := by exact_mod_cast (by omega : #B = 2)
        rcases Finset.card_eq_two.mp (by omega : #B = 2) with ⟨x₀, x₁, hne, hBeq⟩; subst hBeq
        refine ⟨x₀, x₁ - x₀, fun _ ↦ sub_ne_zero.mpr hne.symm, fun b hb ↦ ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl
        · exact ⟨0, by simp; linarith, by simp⟩
        · exact ⟨1, by simp [hB2r]; linarith, by simp⟩
      · rcases Finset.card_eq_one.mp h2.symm with ⟨x₀, rfl⟩
        exact ⟨x₀, 0, by simp, fun b hb ↦ ⟨0, by simp; linarith, by simp at hb; simp [hb]⟩⟩
  · push Not at hB3
    have hZ_eq : Z = B.image φ := by
      ext z; simp only [Finset.mem_image]
      exact ⟨fun hz ↦ let ⟨b, hb, h⟩ := hφ.bijOn.surjOn hz; ⟨b, hb, h⟩,
        fun ⟨b, hb, hφb⟩ ↦ hφb ▸ hφ.bijOn.mapsTo hb⟩
    have hZ_card : #Z = #B := hZ_eq ▸ Finset.card_image_of_injOn hφ.bijOn.injOn
    have hZ_ne : Z.Nonempty := Finset.card_pos.mp (by omega)
    let zmin : ℤ := Z.min' hZ_ne; let Z₀ : Finset ℤ := Z.image (· - zmin)
    have hZ₀_card : #Z₀ = #B := (Finset.card_image_of_injective _ sub_left_injective).trans hZ_card
    have h0Z₀ : (0 : ℤ) ∈ Z₀ := Finset.mem_image.mpr ⟨zmin, Finset.min'_mem Z hZ_ne, sub_self zmin⟩
    have hZ₀_nonneg : ∀ y ∈ Z₀, 0 ≤ y := fun y hy ↦ by
      rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩; exact sub_nonneg.mpr (Finset.min'_le Z z hz)
    let d : ℕ := Z₀.gcd Int.natAbs
    have hd_dvd : ∀ y ∈ Z₀, (d : ℤ) ∣ y := fun y hy ↦ Int.ofNat_dvd_left.mpr (Finset.gcd_dvd hy)
    have hd_pos : 1 ≤ d := by
      by_contra hlt
      have hall0 : Z₀ ⊆ {0} := fun y hy ↦ Finset.mem_singleton.mpr (by
        have hd := hd_dvd y hy; rw [show d = 0 by omega, Nat.cast_zero, zero_dvd_iff] at hd
        exact hd)
      have := (Finset.card_le_card hall0).trans_eq (Finset.card_singleton _); omega
    let Z' : Finset ℤ := Z₀.image (· / (d : ℤ))
    have hZ'_inj : Set.InjOn (· / (d : ℤ)) (Z₀ : Set ℤ) := fun y₁ hy₁ y₂ hy₂ heq ↦ by
      have h1 := Int.ediv_mul_cancel (hd_dvd y₁ hy₁); have h2 := Int.ediv_mul_cancel (hd_dvd y₂ hy₂)
      dsimp only at heq; rw [← h1, ← h2, heq]
    have hZ'_card : #Z' = #B := (Finset.card_image_of_injOn hZ'_inj).trans hZ₀_card
    have hZ'_ne : Z'.Nonempty := Finset.card_pos.mp (by omega)
    have h0Z' : (0 : ℤ) ∈ Z' := Finset.mem_image.mpr ⟨0, h0Z₀, Int.zero_ediv _⟩
    have hZ'_nonneg : ∀ y ∈ Z', 0 ≤ y := fun y hy ↦ by
      rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
      exact Int.ediv_nonneg (hZ₀_nonneg z hz) (Int.natCast_nonneg d)
    let M : ℕ := (Z'.max' hZ'_ne).toNat
    have hM_cast : (M : ℤ) = Z'.max' hZ'_ne :=
      Int.toNat_of_nonneg (hZ'_nonneg _ (Finset.max'_mem Z' hZ'_ne))
    have hMZ' : (M : ℤ) ∈ Z' := hM_cast ▸ Finset.max'_mem Z' hZ'_ne
    have hZ'_leM : ∀ y ∈ Z', y ≤ (M : ℤ) := fun y hy ↦ hM_cast ▸ Finset.le_max' Z' y hy
    have hZ'_gcd : Z'.gcd Int.natAbs = 1 := by
      apply Nat.dvd_one.mp
      have hdvd_d : Z'.gcd Int.natAbs * d ∣ d := by
        refine (Finset.dvd_gcd_iff).mpr fun z hz ↦ ?_
        have h1 : ((Z'.gcd Int.natAbs : ℕ) : ℤ) ∣ z / (d : ℤ) :=
          Int.ofNat_dvd_left.mpr (Finset.gcd_dvd (Finset.mem_image_of_mem _ hz))
        have h2 := mul_dvd_mul_right h1 (d : ℤ)
        rw [Int.ediv_mul_cancel (hd_dvd z hz), ← Nat.cast_mul] at h2
        exact Int.ofNat_dvd_left.mp h2
      exact (Nat.mul_dvd_mul_iff_right hd_pos).mp (by simpa using hdvd_d)
    have hsub_Z' : #(Z' - Z') = #(B - B) := by
      have h1 : #(Z' - Z') = #(Z₀ - Z₀) := by
        refine Finset.card_bij (fun u _ ↦ u * (d : ℤ)) ?_
          (fun _ _ _ _ h ↦ mul_right_cancel₀ (Int.natCast_ne_zero.mpr (by omega)) h) ?_
        · intro u hu; rcases Finset.mem_sub.mp hu with ⟨a, ha, b, hb, rfl⟩
          rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
          rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
          refine Finset.mem_sub.mpr ⟨x, hx, y, hy, ?_⟩
          rw [sub_mul, Int.ediv_mul_cancel (hd_dvd x hx), Int.ediv_mul_cancel (hd_dvd y hy)]
        · intro v hv; rcases Finset.mem_sub.mp hv with ⟨x, hx, y, hy, rfl⟩
          refine ⟨x / (d : ℤ) - y / (d : ℤ), Finset.mem_sub.mpr
            ⟨x / (d : ℤ), Finset.mem_image_of_mem _ hx,
              y / (d : ℤ), Finset.mem_image_of_mem _ hy, rfl⟩, ?_⟩
          rw [sub_mul, Int.ediv_mul_cancel (hd_dvd x hx), Int.ediv_mul_cancel (hd_dvd y hy)]
      have h2 : #(Z₀ - Z₀) = #(Z - Z) := by
        refine Finset.card_bij (fun u _ ↦ u) ?_ (fun _ _ _ _ h ↦ h) ?_
        · intro u hu; rcases Finset.mem_sub.mp hu with ⟨a, ha, b, hb, rfl⟩
          rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
          rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
          exact Finset.mem_sub.mpr ⟨x, hx, y, hy, by abel⟩
        · intro v hv; rcases Finset.mem_sub.mp hv with ⟨x, hx, y, hy, rfl⟩
          exact ⟨x - y, Finset.mem_sub.mpr ⟨x - zmin, Finset.mem_image_of_mem _ hx,
            y - zmin, Finset.mem_image_of_mem _ hy, by abel⟩, rfl⟩
      rw [h1, h2, card_sub_eq_card_sub_of_isAddFreimanIso hφ]
    have hM_le : (M : ℝ) ≤ (1 + c) * (#Z' : ℝ) := by
      refine int_freiman_diam_le (by omega) h0Z' hZ'_nonneg hMZ' hZ'_leM hZ'_gcd hc_pos hc_le ?_
      rw [hsub_Z', hZ'_card]; exact hsub
    let ψ : ℤ → ZMod p := Function.invFunOn φ (B : Set (ZMod p))
    have hψ : IsAddFreimanIso 2 (Z : Set ℤ) (B : Set (ZMod p)) ψ := hφ.invFunOn
    have hψ_φ : ∀ b ∈ B, ψ (φ b) = b := fun b hb ↦ hφ.bijOn.invOn_invFunOn.1 hb
    have hmem_Z : ∀ y ∈ Z', zmin + y * (d : ℤ) ∈ Z := fun y hy ↦ by
      rcases Finset.mem_image.mp hy with ⟨z, hzZ₀, rfl⟩
      rcases Finset.mem_image.mp hzZ₀ with ⟨w, hwZ, rfl⟩
      have heq : zmin + ((w - zmin) / (d : ℤ)) * (d : ℤ) = w := by
        rw [Int.ediv_mul_cancel (hd_dvd _ hzZ₀)]; abel
      rwa [heq]
    let I_M : Finset ℤ := (Finset.range (M + 1)).image (Nat.cast : ℕ → ℤ)
    have hI_M_card : #I_M = M + 1 :=
      (Finset.card_image_of_injective _ Nat.cast_injective).trans (Finset.card_range _)
    have hZ'_sub_I : Z' ⊆ I_M := fun y hy ↦ by
      have hy0 := hZ'_nonneg y hy; have hyM := hZ'_leM y hy
      dsimp only [I_M]
      exact Finset.mem_image.mpr ⟨y.toNat, Finset.mem_range.mpr (by omega), Int.toNat_of_nonneg hy0⟩
    have hZ'leM : #Z' ≤ M + 1 := hI_M_card ▸ Finset.card_le_card hZ'_sub_I
    by_cases hM_ge3 : 3 ≤ M
    · have hZ'_ge3 : 3 ≤ #Z' := by omega
      let g : ℕ := M + 1 - #Z'
      have hcard_I_sdiff : #(I_M \ Z') = g := by
        rw [Finset.card_sdiff_of_subset hZ'_sub_I, hI_M_card]
      by_cases hg0 : g = 0
      · have hZ'_eq_I : Z' = I_M :=
          Finset.eq_of_subset_of_card_le hZ'_sub_I (by dsimp only [g] at hg0; omega)
        have h1Z' : (1 : ℤ) ∈ Z' := by
          rw [hZ'_eq_I]; exact Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), rfl⟩
        let d_ap : ZMod p := ψ (zmin + (d : ℤ)) - ψ zmin
        have hd_ap_ne : d_ap ≠ 0 := fun hd0 ↦ by
          have := hψ.bijOn.injOn (by simpa using hmem_Z 1 h1Z') (Finset.min'_mem Z hZ_ne)
            (sub_eq_zero.mp hd0); omega
        have hlin0 : ∀ w : ℕ, w ≤ M → ψ (zmin + (w : ℤ) * (d : ℤ)) = ψ zmin + w • d_ap := by
          intro w; induction w with
          | zero => intro _; simp
          | succ w ih =>
            intro hwM
            have hwZ' : (w : ℤ) ∈ Z' := by
              rw [hZ'_eq_I]; exact Finset.mem_image.mpr ⟨w, Finset.mem_range.mpr (by omega), rfl⟩
            have hwsZ' : ((w + 1 : ℕ) : ℤ) ∈ Z' := by
              rw [hZ'_eq_I]
              exact Finset.mem_image.mpr ⟨w + 1, Finset.mem_range.mpr (by omega), rfl⟩
            have hadd := (hψ.add_eq_add (hmem_Z _ hwsZ') (Finset.min'_mem Z hZ_ne)
              (hmem_Z _ hwZ') (by simpa using hmem_Z 1 h1Z')).mpr (by push_cast; ring)
            have h1' : ψ (zmin + ((w + 1 : ℕ) : ℤ) * (d : ℤ)) + ψ zmin =
                ψ (zmin + (w : ℤ) * (d : ℤ)) + ψ (zmin + (d : ℤ)) := by simpa using hadd
            have ih' := ih (by omega)
            rw [succ_nsmul]; dsimp only [d_ap]; linear_combination h1' + ih'
        refine ⟨ψ zmin, d_ap, fun _ ↦ hd_ap_ne, fun b hb ↦ ?_⟩
        have hφbZ₀ : φ b - zmin ∈ Z₀ := Finset.mem_image_of_mem _ (hφ.bijOn.mapsTo hb)
        let y : ℤ := (φ b - zmin) / (d : ℤ)
        have hyZ' : y ∈ Z' := Finset.mem_image_of_mem _ hφbZ₀
        have hy0 := hZ'_nonneg y hyZ'; have hyM := hZ'_leM y hyZ'
        have hy_cast : ((y.toNat : ℕ) : ℤ) = y := Int.toNat_of_nonneg hy0
        have hy_eq : zmin + y * (d : ℤ) = φ b := by rw [Int.ediv_mul_cancel (hd_dvd _ hφbZ₀)]; abel
        refine ⟨y.toNat, ?_, ?_⟩
        · have hy_r : (y.toNat : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (by omega)
          rw [hZ'_card] at hM_le; exact hy_r.trans hM_le
        · have h1 := hlin0 y.toNat (by omega); rw [hy_cast, hy_eq, hψ_φ b hb] at h1; exact h1
      · have hZ3r : (3 : ℝ) ≤ (#Z' : ℝ) := Nat.ofNat_le_cast.mpr hZ'_ge3
        have hgr : (g : ℝ) ≤ (1 / 1280 : ℝ) * (#Z' : ℝ) + 1 := by
          have h1 : (#Z' : ℝ) + (g : ℝ) = (M : ℝ) + 1 := by
            exact_mod_cast (show #Z' + g = M + 1 by dsimp only [g]; omega)
          nlinarith
        have hsub_ge : 2 * #Z' + 1 ≤ #(Z' - Z') := by
          by_contra hlt2; push Not at hlt2
          let S_base : Finset ℤ := Z' ∪ Z'.image Neg.neg
          have hS_sub : S_base ⊆ Z' - Z' := Finset.union_subset
            (fun z hz ↦ Finset.mem_sub.mpr ⟨z, hz, 0, h0Z', sub_zero z⟩)
            (fun y hy ↦ by
              rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
              exact Finset.mem_sub.mpr ⟨0, h0Z', z, hz, zero_sub z⟩)
          have hS_inter : Z' ∩ Z'.image Neg.neg = {0} := by
            ext z; simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_singleton]
            refine ⟨fun ⟨hz, w, hw, hwz⟩ ↦ ?_, ?_⟩
            · have := hZ'_nonneg z hz; have := hZ'_nonneg w hw; omega
            · rintro rfl; exact ⟨h0Z', 0, h0Z', neg_zero⟩
          have hS_card : #S_base = 2 * #Z' - 1 := by
            have h1 := Finset.card_union_add_card_inter Z' (Z'.image Neg.neg)
            rw [hS_inter, Finset.card_singleton,
              Finset.card_image_of_injective _ neg_injective] at h1
            change #S_base + 1 = #Z' + #Z' at h1; omega
          have hZZ_eq : Z' - Z' = S_base := by
            by_contra hne; obtain ⟨u, hu⟩ := Finset.nonempty_of_ne_empty
              (Finset.sdiff_eq_empty_iff_subset.not.mpr fun hsub' ↦
                hne (Finset.Subset.antisymm hsub' hS_sub))
            have huZZ := (Finset.mem_sdiff.mp hu).1; have huS := (Finset.mem_sdiff.mp hu).2
            have hu0 : u ≠ 0 := fun h0u ↦ huS (Finset.mem_union_left _ (h0u ▸ h0Z'))
            have hnuZZ : -u ∈ Z' - Z' := by
              rcases Finset.mem_sub.mp huZZ with ⟨a, ha, b, hb, rfl⟩
              exact Finset.mem_sub.mpr ⟨b, hb, a, ha, by abel⟩
            have hnuS : -u ∉ S_base := fun hnu ↦ huS (by
              rcases Finset.mem_union.mp hnu with hnu1 | hnu2
              · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨-u, hnu1, neg_neg u⟩)
              · rcases Finset.mem_image.mp hnu2 with ⟨w, hw, hw_eq⟩
                exact Finset.mem_union_left _ ((neg_inj.mp hw_eq) ▸ hw))
            have h3 : insert u (insert (-u) S_base) ⊆ Z' - Z' :=
              Finset.insert_subset huZZ (Finset.insert_subset hnuZZ hS_sub)
            have h3c : #(insert u (insert (-u) S_base)) = 2 * #Z' + 1 := by
              rw [Finset.card_insert_of_notMem (by simp [huS]; omega),
                Finset.card_insert_of_notMem hnuS, hS_card]; omega
            have := Finset.card_le_card h3; omega
          by_cases h1Z' : (1 : ℤ) ∈ Z'
          · have hdown : ∀ k : ℕ, k ≤ M → ((M - k : ℕ) : ℤ) ∈ Z' := by
              intro k; induction k with
              | zero => intro _; simpa using hMZ'
              | succ k ih =>
                intro hkM
                have hmem := ih (by omega)
                have hdiff_in : ((M - k : ℕ) : ℤ) - 1 ∈ S_base := hZZ_eq ▸
                  Finset.mem_sub.mpr ⟨((M - k : ℕ) : ℤ), hmem, 1, h1Z', rfl⟩
                have hnonneg' : 0 ≤ ((M - k : ℕ) : ℤ) - 1 := by omega
                have hcast' : ((M - (k + 1) : ℕ) : ℤ) = ((M - k : ℕ) : ℤ) - 1 := by omega
                rw [hcast']
                rcases Finset.mem_union.mp hdiff_in with h1 | h2
                · exact h1
                · rcases Finset.mem_image.mp h2 with ⟨w, hw, hw_eq⟩
                  have hw0 := hZ'_nonneg w hw
                  have hzero : ((M - k : ℕ) : ℤ) - 1 = 0 := by omega
                  exact hzero ▸ h0Z'
            have hI_sub : I_M ⊆ Z' := fun y hy ↦ by
              rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
              have hjM := Finset.mem_range.mp hj
              have h1 := hdown (M - j) (by omega)
              have heq : ((M - (M - j) : ℕ) : ℤ) = (j : ℤ) := by omega
              rwa [heq] at h1
            have := Finset.card_le_card hI_sub; dsimp only [g] at hg0; omega
          · let Z_pos : Finset ℤ := Z'.erase 0
            have hZp_ne : Z_pos.Nonempty := Finset.card_pos.mp (by
              rw [Finset.card_erase_of_mem h0Z']; omega)
            let z₁ : ℤ := Z_pos.min' hZp_ne
            have hz₁_mem := Finset.min'_mem Z_pos hZp_ne
            have hz₁_Z' : z₁ ∈ Z' := (Finset.mem_erase.mp hz₁_mem).2
            have hz₁_ne0 : z₁ ≠ 0 := (Finset.mem_erase.mp hz₁_mem).1
            have hz₁_ge2 : 2 ≤ z₁ := by
              have := hZ'_nonneg z₁ hz₁_Z'; have : z₁ ≠ 1 := fun h1 ↦ h1Z' (h1 ▸ hz₁_Z'); omega
            have hdvd_all : ∀ y ∈ Z', z₁.natAbs ∣ y.natAbs := fun y hy ↦ by
              obtain ⟨n, hn⟩ : ∃ n : ℕ, y = (n : ℤ) :=
                ⟨y.toNat, (Int.toNat_of_nonneg (hZ'_nonneg y hy)).symm⟩
              subst hn
              induction n using Nat.strong_induction_on with
              | ind n ihn =>
                rcases Nat.eq_zero_or_pos n with rfl | hn_pos
                · simp
                · have hle_n : z₁ ≤ (n : ℤ) :=
                    Finset.min'_le Z_pos (n : ℤ) (Finset.mem_erase.mpr ⟨by omega, hy⟩)
                  have hdiff_in : (n : ℤ) - z₁ ∈ S_base := hZZ_eq ▸
                    Finset.mem_sub.mpr ⟨(n : ℤ), hy, z₁, hz₁_Z', rfl⟩
                  have hsubZ' : (n : ℤ) - z₁ ∈ Z' := by
                    rcases Finset.mem_union.mp hdiff_in with h1 | h2
                    · exact h1
                    · rcases Finset.mem_image.mp h2 with ⟨w, hw, hw_eq⟩
                      have hw0 := hZ'_nonneg w hw
                      have hzero : (n : ℤ) - z₁ = 0 := by omega
                      exact hzero ▸ h0Z'
                  let m : ℕ := ((n : ℤ) - z₁).toNat
                  have hm_eq : (m : ℤ) = (n : ℤ) - z₁ := Int.toNat_of_nonneg (by omega)
                  have hm_dvd := ihn m (by omega) (hm_eq.symm ▸ hsubZ')
                  have hz₁_eq : (z₁.natAbs : ℤ) = z₁ := Int.natAbs_of_nonneg (by omega)
                  have hn_eq : n = m + z₁.natAbs := by omega
                  rw [Int.natAbs_natCast, hn_eq]; exact Nat.dvd_add hm_dvd (dvd_refl _)
            have hgcd_dvd := (Finset.dvd_gcd_iff).mpr hdvd_all
            rw [hZ'_gcd] at hgcd_dvd; have := Nat.dvd_one.mp hgcd_dvd; omega
        have hZ_big : 1281 ≤ #Z' := by
          by_contra hlt1281
          have hle1280 : (#Z' : ℝ) ≤ 1280 := Nat.cast_le.mpr (Nat.not_lt.mp hlt1281)
          have hsub_r : (2 * (#Z' : ℝ) + 1) ≤ (#(Z' - Z') : ℝ) := by exact_mod_cast hsub_ge
          have hsub' : (#(Z' - Z') : ℝ) < (2 + c) * (#Z' : ℝ) := by rwa [hsub_Z', hZ'_card]
          have hhi : (2 + c) * (#Z' : ℝ) ≤ (2 + 1 / 1280) * (#Z' : ℝ) := by nlinarith
          linarith
        have h3g : 3 * g + 2 ≤ #Z' := by
          have hZ_big_r : (1281 : ℝ) ≤ (#Z' : ℝ) := Nat.ofNat_le_cast.mpr hZ_big
          exact_mod_cast (by dsimp only [g] at hgr; linarith : (3 : ℝ) * (g : ℝ) + 2 ≤ (#Z' : ℝ))
        have hr_ge : ∀ k : ℕ, 1 ≤ k → k ≤ g + 1 →
            M + 1 - k - 2 * g ≤ #((Z' ×ˢ Z').filter fun q ↦ q.2 - q.1 = (k : ℤ)) := by
          intro k hk1 hkg
          let I_k : Finset ℤ := Finset.Icc (k : ℤ) (M : ℤ)
          have hIk_card : #I_k = M + 1 - k := by
            have h1 := Int.card_Icc (k : ℤ) (M : ℤ)
            have hsub_eq : (M : ℤ) + 1 - (k : ℤ) = ((M + 1 - k : ℕ) : ℤ) := by omega
            rw [hsub_eq, Int.toNat_natCast] at h1; exact h1
          let A1 : Finset ℤ := I_k ∩ Z'; let A2 : Finset ℤ := I_k ∩ (Z'.image (· + (k : ℤ)))
          have hA1_diff : #(I_k \ A1) ≤ g := hcard_I_sdiff ▸ Finset.card_le_card fun x hx ↦ by
            rw [Finset.mem_sdiff] at hx ⊢
            rcases Finset.mem_Icc.mp hx.1 with ⟨hx_lo, hx_hi⟩
            have hx0 : 0 ≤ x := by omega
            have hxt : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hx0
            have hxlt : x.toNat < M + 1 := Int.ofNat_lt.mp (by omega)
            dsimp only [I_M]
            exact ⟨Finset.mem_image.mpr ⟨x.toNat, Finset.mem_range.mpr hxlt, hxt⟩,
              fun hxZ ↦ hx.2 (Finset.mem_inter.mpr ⟨hx.1, hxZ⟩)⟩
          have hA2_diff : #(I_k \ A2) ≤ g := by
            calc #(I_k \ A2) = #((I_k \ A2).image (· - (k : ℤ))) :=
                  (Finset.card_image_of_injOn fun _ _ _ _ h ↦ sub_left_inj.mp h).symm
              _ ≤ g := hcard_I_sdiff ▸ Finset.card_le_card fun y hy ↦ by
                  rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
                  rw [Finset.mem_sdiff] at hx ⊢
                  rcases Finset.mem_Icc.mp hx.1 with ⟨hx_lo, hx_hi⟩
                  have hxk0 : 0 ≤ x - (k : ℤ) := by omega
                  have hxkt : ((x - (k : ℤ)).toNat : ℤ) = x - (k : ℤ) := Int.toNat_of_nonneg hxk0
                  have hxklt : (x - (k : ℤ)).toNat < M + 1 := Int.ofNat_lt.mp (by omega)
                  dsimp only [I_M]
                  exact ⟨Finset.mem_image.mpr ⟨(x - (k : ℤ)).toNat,
                    Finset.mem_range.mpr hxklt, hxkt⟩,
                    fun hyZ ↦ hx.2 (Finset.mem_inter.mpr ⟨hx.1,
                      Finset.mem_image.mpr ⟨x - (k : ℤ), hyZ, sub_add_cancel x _⟩⟩)⟩
          have hinter_ge : M + 1 - k - 2 * g ≤ #(A1 ∩ A2) := by
            have h1 := Finset.card_sdiff_add_card_inter I_k A1
            have h2 := Finset.card_sdiff_add_card_inter I_k A2
            rw [Finset.inter_eq_right.mpr Finset.inter_subset_left] at h1 h2
            change #(I_k \ A1) + #A1 = #I_k at h1
            change #(I_k \ A2) + #A2 = #I_k at h2
            have h3 := Finset.card_union_add_card_inter A1 A2
            have hsub_Ik : A1 ∪ A2 ⊆ I_k :=
              Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
            have h4 := Finset.card_le_card hsub_Ik
            omega
          refine hinter_ge.trans (Finset.card_le_card_of_injOn (fun x ↦ (x - (k : ℤ), x)) ?_
            (fun _ _ _ _ h ↦ (Prod.ext_iff.mp h).2))
          intro x hx; rcases Finset.mem_inter.mp hx with ⟨hx1, hx2⟩
          rcases Finset.mem_image.mp (Finset.mem_inter.mp hx2).2 with ⟨y, hyZ', hy_eq⟩
          have hxsub : x - (k : ℤ) = y := sub_eq_iff_eq_add.mpr hy_eq.symm
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]; dsimp only
          exact ⟨⟨by rwa [hxsub], (Finset.mem_inter.mp hx1).2⟩, by abel⟩
        have hg_bound : 3 * g + 2 ≤ M + 1 := by
          have := hZ'leM; dsimp only [g] at h3g ⊢; omega
        have hpos1 : 0 < #((Z' ×ˢ Z').filter fun q ↦ q.2 - q.1 = (1 : ℤ)) := by
          have h1 := hr_ge 1 le_rfl (by omega)
          have h1_le : 1 ≤ M + 1 - 1 - 2 * g := by omega
          exact lt_of_lt_of_le Nat.zero_lt_one (h1_le.trans h1)
        obtain ⟨p1, hp1⟩ := Finset.card_pos.mp hpos1
        have hp1' := Finset.mem_filter.mp hp1; have hp1_mem := Finset.mem_product.mp hp1'.1
        let u₀ : ℤ := p1.1; have hu₀Z' : u₀ ∈ Z' := hp1_mem.1
        have hu₀1Z' : u₀ + 1 ∈ Z' := by
          have h2 : p1.2 = u₀ + 1 := by dsimp only [u₀]; omega
          exact h2 ▸ hp1_mem.2
        let d_ap : ZMod p := ψ (zmin + (u₀ + 1) * (d : ℤ)) - ψ (zmin + u₀ * (d : ℤ))
        have hd_ap_ne : d_ap ≠ 0 := fun hd0 ↦ by
          have := hψ.bijOn.injOn (hmem_Z _ hu₀1Z') (hmem_Z _ hu₀Z') (sub_eq_zero.mp hd0)
          have : (u₀ + 1) * (d : ℤ) = u₀ * (d : ℤ) := by linarith
          nlinarith
        have htransfer : ∀ (a₁ a₂ b₁ b₂ : ℤ), a₁ ∈ Z' → a₂ ∈ Z' → b₁ ∈ Z' → b₂ ∈ Z' →
            a₂ - a₁ = b₂ - b₁ →
            ψ (zmin + a₂ * (d : ℤ)) - ψ (zmin + a₁ * (d : ℤ)) =
              ψ (zmin + b₂ * (d : ℤ)) - ψ (zmin + b₁ * (d : ℤ)) := by
          intro a₁ a₂ b₁ b₂ ha₁ ha₂ hb₁ hb₂ hdiff
          have hadd := (hψ.add_eq_add (hmem_Z a₂ ha₂) (hmem_Z b₁ hb₁)
            (hmem_Z a₁ ha₁) (hmem_Z b₂ hb₂)).mpr (by
              have : a₂ + b₁ = a₁ + b₂ := by omega
              calc (zmin + a₂ * (d : ℤ)) + (zmin + b₁ * (d : ℤ))
                  = 2 * zmin + (a₂ + b₁) * (d : ℤ) := by ring
                _ = 2 * zmin + (a₁ + b₂) * (d : ℤ) := by rw [this]
                _ = (zmin + a₁ * (d : ℤ)) + (zmin + b₂ * (d : ℤ)) := by ring)
          linear_combination hadd
        have hstep_k : ∀ (k : ℕ), 1 ≤ k → k ≤ g + 1 →
            ∀ w₁ ∈ Z', ∀ w₂ ∈ Z', w₂ - w₁ = (k : ℤ) →
              ψ (zmin + w₂ * (d : ℤ)) - ψ (zmin + w₁ * (d : ℤ)) = k • d_ap := by
          intro k; induction k using Nat.strong_induction_on with
          | ind k ihk =>
            intro hk1 hkg
            by_cases hk_eq1 : k = 1
            · subst hk_eq1; intro w₁ hw₁ w₂ hw₂ hw_diff; rw [one_nsmul]
              exact htransfer w₁ w₂ u₀ (u₀ + 1) hw₁ hw₂ hu₀Z' hu₀1Z' (by omega)
            · let S_k := (Z' ×ˢ Z').filter fun q ↦ q.2 - q.1 = (k : ℤ)
              have hSk_big : g + 1 ≤ #S_k := by
                have h1 := hr_ge k hk1 hkg
                have hg_le : g + 1 ≤ M + 1 - k - 2 * g := by omega
                exact hg_le.trans h1
              have hex_mid : ∃ q ∈ S_k, ∃ w_mid ∈ Z', q.1 < w_mid ∧ w_mid < q.2 := by
                by_contra hnone; push Not at hnone
                have hsub_miss : S_k.image (fun q ↦ q.1 + 1) ⊆ I_M \ Z' := by
                  intro x hx; rcases Finset.mem_image.mp hx with ⟨q, hq, rfl⟩
                  have hq1 := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
                  have hq2 := (Finset.mem_filter.mp hq).2
                  have := hZ'_nonneg q.1 hq1.1; have := hZ'_leM q.2 hq1.2
                  have hq0 : 0 ≤ q.1 + 1 := by omega
                  have hqt : ((q.1 + 1).toNat : ℤ) = q.1 + 1 := Int.toNat_of_nonneg hq0
                  have hqlt : (q.1 + 1).toNat < M + 1 := Int.ofNat_lt.mp (by omega)
                  dsimp only [I_M]
                  exact Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨(q.1 + 1).toNat,
                    Finset.mem_range.mpr hqlt, hqt⟩,
                    fun hxZ ↦ by have := hnone q hq (q.1 + 1) hxZ (by omega); omega⟩
                have hinj : Set.InjOn (fun q : ℤ × ℤ ↦ q.1 + 1) (S_k : Set (ℤ × ℤ)) :=
                  fun q₁ hq₁ q₂ hq₂ h ↦
                  have hd1 := (Finset.mem_filter.mp hq₁).2; have hd2 := (Finset.mem_filter.mp hq₂).2
                  have h1 : q₁.1 = q₂.1 := add_right_cancel h; Prod.ext h1 (by omega)
                have hle_g : #S_k ≤ g := by
                  rw [← Finset.card_image_of_injOn hinj, ← hcard_I_sdiff]
                  exact Finset.card_le_card hsub_miss
                omega
              rcases hex_mid with ⟨q, hq, w_mid, hw_mid, hlt1, hlt2⟩
              have hq1 := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
              have hq2 := (Finset.mem_filter.mp hq).2
              let m₁ : ℕ := (w_mid - q.1).toNat; let m₂ : ℕ := (q.2 - w_mid).toNat
              have hm₁ : w_mid - q.1 = (m₁ : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
              have hm₂ : q.2 - w_mid = (m₂ : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
              have h1 := ihk m₁ (by omega) (by omega) (by omega) q.1 hq1.1 w_mid hw_mid hm₁
              have h2 := ihk m₂ (by omega) (by omega) (by omega) w_mid hw_mid q.2 hq1.2 hm₂
              intro w₁ hw₁ w₂ hw₂ hw_diff
              rw [htransfer w₁ w₂ q.1 q.2 hw₁ hw₂ hq1.1 hq1.2 (by omega),
                show k = m₁ + m₂ by omega, add_nsmul]
              linear_combination h1 + h2
        have hlin : ∀ (w : ℕ), (w : ℤ) ∈ Z' →
            ψ (zmin + (w : ℤ) * (d : ℤ)) = ψ zmin + w • d_ap := by
          intro w; induction w using Nat.strong_induction_on with
          | ind w ihw =>
            intro hwZ'; rcases Nat.eq_zero_or_pos w with rfl | hw_pos
            · simp
            · let prevSet : Finset ℤ := Z'.filter fun u ↦ u < (w : ℤ)
              have hprev_ne : prevSet.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨h0Z', by omega⟩⟩
              let w_prev : ℤ := prevSet.max' hprev_ne
              have hw_prev_mem := Finset.max'_mem prevSet hprev_ne
              have hw_prev_Z' := (Finset.mem_filter.mp hw_prev_mem).1
              have hw_prev_lt := (Finset.mem_filter.mp hw_prev_mem).2
              have hw_prev_nn := hZ'_nonneg w_prev hw_prev_Z'
              let k : ℕ := w - w_prev.toNat
              have hk_cast : (w : ℤ) - w_prev = (k : ℤ) := by omega
              have hkg : k ≤ g + 1 := by
                by_contra hgt; let gapSet : Finset ℤ := Finset.Ioo w_prev (w : ℤ)
                have hsub_gap : gapSet ⊆ I_M \ Z' := fun z hz ↦ by
                  have hz_ioo := Finset.mem_Ioo.mp hz; have hyM := hZ'_leM _ hwZ'
                  have hz0 : 0 ≤ z := by omega
                  dsimp only [I_M]
                  exact Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨z.toNat,
                    Finset.mem_range.mpr (by omega), Int.toNat_of_nonneg hz0⟩, fun hzZ ↦ by
                      have := Finset.le_max' prevSet z (Finset.mem_filter.mpr ⟨hzZ, hz_ioo.2⟩)
                      omega⟩
                have hcard_gap : #gapSet = k - 1 := by
                  have h1 := Int.card_Ioo w_prev (w : ℤ)
                  have hsub_eq : (w : ℤ) - w_prev - 1 = ((k - 1 : ℕ) : ℤ) := by omega
                  rw [hsub_eq, Int.toNat_natCast] at h1; exact h1
                have := Finset.card_le_card hsub_gap; omega
              have hw_prev_eq : ((w_prev.toNat : ℕ) : ℤ) = w_prev := Int.toNat_of_nonneg hw_prev_nn
              have hih_prev := ihw w_prev.toNat (by omega) (hw_prev_eq.symm ▸ hw_prev_Z')
              rw [hw_prev_eq] at hih_prev
              have hstep := hstep_k k (by omega) hkg w_prev hw_prev_Z' (w : ℤ) hwZ' hk_cast
              rw [show w = w_prev.toNat + k by omega] at hstep ⊢
              rw [add_nsmul, ← add_assoc, ← hih_prev]; exact eq_add_of_sub_eq' hstep
        refine ⟨ψ zmin, d_ap, fun _ ↦ hd_ap_ne, fun b hb ↦ ?_⟩
        have hφbZ₀ : φ b - zmin ∈ Z₀ := Finset.mem_image_of_mem _ (hφ.bijOn.mapsTo hb)
        let y : ℤ := (φ b - zmin) / (d : ℤ)
        have hyZ' : y ∈ Z' := Finset.mem_image_of_mem _ hφbZ₀
        have hy0 := hZ'_nonneg y hyZ'; have hyM := hZ'_leM y hyZ'
        have hy_cast : ((y.toNat : ℕ) : ℤ) = y := Int.toNat_of_nonneg hy0
        have hy_eq : zmin + y * (d : ℤ) = φ b := by rw [Int.ediv_mul_cancel (hd_dvd _ hφbZ₀)]; abel
        refine ⟨y.toNat, ?_, ?_⟩
        · have hy_r : (y.toNat : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (by omega)
          rw [hZ'_card] at hM_le; exact hy_r.trans hM_le
        · have h1 := hlin y.toNat (hy_cast ▸ hyZ'); rw [hy_cast, hy_eq, hψ_φ b hb] at h1; exact h1
    · have hM_eq2 : M = 2 := by omega
      have hZ'_eq : Z' = {0, 1, 2} :=
        Finset.eq_of_subset_of_card_le (fun y hy ↦ by
          have := hZ'_nonneg y hy; have := hZ'_leM y hy
          simp only [Finset.mem_insert, Finset.mem_singleton]; omega) (by simp; omega)
      have h1_mem : (1 : ℤ) ∈ Z' := by simp [hZ'_eq]
      let d_ap : ZMod p := ψ (zmin + (d : ℤ)) - ψ zmin
      have hd_ap_ne : d_ap ≠ 0 := fun hd0 ↦ by
        have := hψ.bijOn.injOn (by simpa using hmem_Z 1 h1_mem) (Finset.min'_mem Z hZ_ne)
          (sub_eq_zero.mp hd0); omega
      have hB_r : (#B : ℝ) = 3 := by
        exact_mod_cast (hZ'_card.symm.trans (by simp [hZ'_eq]))
      refine ⟨ψ zmin, d_ap, fun _ ↦ hd_ap_ne, fun b hb ↦ ?_⟩
      have hφbZ₀ : φ b - zmin ∈ Z₀ := Finset.mem_image_of_mem _ (hφ.bijOn.mapsTo hb)
      have hyZ' : (φ b - zmin) / (d : ℤ) ∈ Z' := Finset.mem_image_of_mem _ hφbZ₀
      have hy_eq : zmin + ((φ b - zmin) / (d : ℤ)) * (d : ℤ) = φ b := by
        rw [Int.ediv_mul_cancel (hd_dvd _ hφbZ₀)]; abel
      have hb_eq : b = ψ (zmin + ((φ b - zmin) / (d : ℤ)) * (d : ℤ)) := by rw [hy_eq, hψ_φ b hb]
      rw [hZ'_eq] at hyZ'; simp only [Finset.mem_insert, Finset.mem_singleton] at hyZ'
      rcases hyZ' with h0y | h1y | h2y
      · refine ⟨0, by rw [Nat.cast_zero, hB_r]; linarith, ?_⟩
        have hφ_eq : φ b = zmin := by
          have h0mul : ((φ b - zmin) / (d : ℤ)) * (d : ℤ) = 0 := by rw [h0y, zero_mul]
          linarith [hy_eq]
        rw [zero_nsmul, add_zero, ← hφ_eq]; exact (hψ_φ b hb).symm
      · refine ⟨1, by simp only [Nat.cast_one]; rw [hB_r]; linarith, ?_⟩
        rw [hb_eq, h1y]; simp [d_ap]
      · refine ⟨2, by simp only [Nat.cast_ofNat]; rw [hB_r]; linarith, ?_⟩; rw [hb_eq, h2y]
        have hadd := (hψ.add_eq_add (hmem_Z 2 (by simp [hZ'_eq])) (Finset.min'_mem Z hZ_ne)
          (by simpa using hmem_Z 1 h1_mem) (by simpa using hmem_Z 1 h1_mem)).mpr (by ring)
        dsimp only [d_ap]; rw [two_nsmul]
        have h1' : ψ (zmin + 2 * (d : ℤ)) + ψ zmin =
            ψ (zmin + (d : ℤ)) + ψ (zmin + (d : ℤ)) := by simpa using hadd
        linear_combination h1'


/-- Parameterized form of **Lemma 3.7** ( in `arXiv:2210.07196`):
via `PaperLib.ZMod.freiman_rectification`, there exists `c_max > 0` such that for every
`0 < c ≤ c_max` and every subset `B ⊆ ZMod p` with `#(B - B) < (2 + c) * #B < 4 * c * p`, `B` is
contained in an arithmetic progression of length at most `(1 + c) * #B`. -/
theorem isContainedInAP_of_card_sub_lt_param :
    ∃ c_max : ℝ, 0 < c_max ∧
      ∀ {c : ℝ}, 0 < c → c ≤ c_max →
        ∀ {p : ℕ} [Fact p.Prime] (B : Finset (ZMod p)),
          (#(B - B) : ℝ) < (2 + c) * (#B : ℝ) →
          (2 + c) * (#B : ℝ) < 4 * c * (p : ℝ) →
          ZMod.IsContainedInAP B ((1 + c) * (#B : ℝ)) := by
  obtain ⟨c₀, hc₀_pos, hRect_inst⟩ := PaperLib.ZMod.freiman_rectification 9 2 (by norm_num)
  refine ⟨min (1 / 1280) (c₀ / 2), by positivity, fun {c} hc_pos hc_le {p} hp B hsub hBp ↦ ?_⟩
  have hc_1280 : c ≤ 1 / 1280 := hc_le.trans (min_le_left _ _)
  have hc_c0 : c ≤ c₀ / 2 := hc_le.trans (min_le_right _ _)
  rcases B.eq_empty_or_nonempty with rfl | hB
  · exact ⟨0, 0, by simp, by simp⟩
  · have hB_pos : (0 : ℝ) < (#B : ℝ) := Nat.cast_pos.mpr hB.card_pos
    have hBB_add : (#(B + B) : ℝ) ≤ 9 * (#B : ℝ) := by
      have htri_r : (#(B + B) : ℝ) * (#B : ℝ) ≤ (#(B - B) : ℝ) * (#(B - B) : ℝ) := by
        exact_mod_cast Finset.ruzsa_triangle_inequality_add_sub_sub B B B
      have hsub3 : (#(B - B) : ℝ) ≤ 3 * (#B : ℝ) := by nlinarith
      have hsq : (#(B - B) : ℝ) * (#(B - B) : ℝ) ≤ (9 * (#B : ℝ)) * (#B : ℝ) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) #(B - B)]
      exact le_of_mul_le_mul_right (htri_r.trans hsq) hB_pos
    have hBp' : (#B : ℝ) < c₀ * (p : ℝ) := by
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
      have h4c : 4 * c < (2 + c) * c₀ := by nlinarith
      have h1 : (2 + c) * (#B : ℝ) < (2 + c) * (c₀ * (p : ℝ)) := by nlinarith
      exact lt_of_mul_lt_mul_left h1 (by linarith)
    obtain ⟨Z, φ, hφ⟩ := hRect_inst B hBp' hBB_add
    exact zmod_isContainedInAP_of_int_freimanIso hφ hc_pos hc_1280 hsub

/-- **Lemma 3.7** ( in `arXiv:2210.07196`, Freiman's `(2 + c)`-theorem in
`ZMod p`): via Freiman's rectification principle (`PaperLib.ZMod.freiman_rectification`), there
exists `c > 0` such that any subset `B ⊆ ZMod p` satisfying `#(B - B) < (2 + c) * #B < 4 * c * p`
is contained in an arithmetic progression of length at most `(1 + c) * #B`. -/
theorem isContainedInAP_of_card_sub_lt :
    ∃ c : ℝ, 0 < c ∧
      ∀ {p : ℕ} [Fact p.Prime] (B : Finset (ZMod p)),
        (#(B - B) : ℝ) < (2 + c) * (#B : ℝ) →
        (2 + c) * (#B : ℝ) < 4 * c * (p : ℝ) →
        ZMod.IsContainedInAP B ((1 + c) * (#B : ℝ)) := by
  obtain ⟨c, hc_pos, h⟩ := isContainedInAP_of_card_sub_lt_param
  exact ⟨c, hc_pos, fun B ↦ h hc_pos le_rfl B⟩

end Lemma3_7


end Papers.arxiv_2210_07196
