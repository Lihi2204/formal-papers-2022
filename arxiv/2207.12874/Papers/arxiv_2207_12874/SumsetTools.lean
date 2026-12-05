module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eoin Long, Laurentiu Ploscaru, "A bipartite
   version of the Erd\H{o}s $-$ McKay conjecture", arXiv:2207.12874,
   https://arxiv.org/abs/2207.12874v2. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Finset.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pointwise Sumset API and Threshold Combinatorics

This module provides membership, translation, homomorphism, and monotonicity APIs for finite
pointwise sumsets `∑ i ∈ s, A i` (`open scoped Pointwise`), together with the double-counting
threshold reduction used in the proof of the sumset progression lemma from Section 2.4 of
Eoin Long and Laurențiu Ploscaru (`main.tex`, `arXiv:2207.12874v2`).

## Main declarations

- `sum_mem_finset_sum`, `mem_finset_sum_iff`: membership characterization for `∑ i ∈ s, A i`.
- `finset_sum_vadd_finset`, `mem_finset_sum_vadd_neg_iff`: translation compatibility.
- `image_addMonoidHom_finset_sum`: additive monoid homomorphisms preserve finite sumsets.
- `sum_mono_of_zero_mem`, `sum_subset_sum_of_zero_mem`,
  `natCast_mul_mem_finset_sum_of_zero_mem`: monotonicity when extra summands contain `0`.
- `exists_common_filtered_sumset_family`: double-counting extraction of a uniform filtered family
  `Bset i ⊆ [0, m]` with `0, m ∈ Bset i`.

## Source correspondence

Corresponds to the preliminary sumset setup and double-counting reduction in Section 2.4
(lines 361–402) of `main.tex` (`arXiv:2207.12874v2`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2207_12874

open Finset
open scoped BigOperators Pointwise

/-! ### 1. Sumset Membership, Translation, and Monotonicity API -/

section SumsetAPI

variable {ι α β : Type*}

/-- Choosing an element `f i ∈ A i` for every `i ∈ s` gives `∑ i ∈ s, f i ∈ ∑ i ∈ s, A i`. -/
theorem sum_mem_finset_sum [AddCommMonoid α] [DecidableEq α]
    (s : Finset ι) (A : ι → Finset α) {f : ι → α} (hf : ∀ i ∈ s, f i ∈ A i) :
    ∑ i ∈ s, f i ∈ ∑ i ∈ s, A i := by
  classical
  induction s using Finset.induction with
  | empty => simp [Finset.mem_zero]
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact add_mem_add (hf a (mem_insert_self a s)) (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

/-- An element `x` belongs to the pointwise sumset `∑ i ∈ s, A i` if and only if it is a sum
`∑ i ∈ s, f i` of choices `f i ∈ A i`. -/
theorem mem_finset_sum_iff [AddCommMonoid α] [DecidableEq α]
    {s : Finset ι} {A : ι → Finset α} {x : α} :
    x ∈ ∑ i ∈ s, A i ↔ ∃ f : ι → α, (∀ i ∈ s, f i ∈ A i) ∧ ∑ i ∈ s, f i = x := by
  classical
  constructor
  · intro hx
    induction s using Finset.induction generalizing x with
    | empty =>
      rw [sum_empty, Finset.mem_zero] at hx
      exact ⟨fun _ ↦ 0, fun _ h ↦ absurd h (notMem_empty _), by rw [sum_empty, hx]⟩
    | @insert a s ha ih =>
      rw [sum_insert ha, mem_add] at hx
      obtain ⟨u, hu, v, hv, rfl⟩ := hx
      obtain ⟨f, hf, hsum⟩ := ih hv
      refine ⟨fun i ↦ if i = a then u else f i, fun i hi ↦ ?_, ?_⟩
      · rcases mem_insert.mp hi with rfl | his
        · simp [hu]
        · have hne : i ≠ a := ne_of_mem_of_not_mem his ha
          simp [hne, hf i his]
      · rw [sum_insert ha, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        have hcongr : (∑ i ∈ s, if i = a then u else f i) = ∑ i ∈ s, f i :=
          sum_congr rfl fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hi) ha
        rw [hcongr, hsum]
  · rintro ⟨f, hf, rfl⟩
    exact sum_mem_finset_sum s A hf

/-- Translating each summand `A i` by `c i` translates the finite pointwise sumset `∑ i ∈ s, A i`
by `∑ i ∈ s, c i`. -/
theorem finset_sum_vadd_finset [AddCommMonoid α] [DecidableEq α]
    (s : Finset ι) (c : ι → α) (A : ι → Finset α) :
    ∑ i ∈ s, (c i +ᵥ A i) = (∑ i ∈ s, c i) +ᵥ ∑ i ∈ s, A i := by
  classical
  ext x
  rw [mem_finset_sum_iff, mem_vadd_finset]
  constructor
  · rintro ⟨f, hf, rfl⟩
    have hmem : ∀ i : ι, ∃ g : α, (i ∈ s → g ∈ A i ∧ c i + g = f i) := by
      intro i
      by_cases hi : i ∈ s
      · obtain ⟨g, hg, hcg⟩ := mem_vadd_finset.mp (hf i hi)
        exact ⟨g, fun _ ↦ ⟨hg, hcg⟩⟩
      · exact ⟨0, fun h ↦ absurd h hi⟩
    choose g hg using hmem
    refine ⟨∑ i ∈ s, g i, sum_mem_finset_sum s A fun i hi ↦ (hg i hi).1, ?_⟩
    change (∑ i ∈ s, c i) + ∑ i ∈ s, g i = ∑ i ∈ s, f i
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i hi ↦ (hg i hi).2
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨g, hg, rfl⟩ := mem_finset_sum_iff.mp hy
    refine ⟨fun i ↦ c i + g i, fun i hi ↦ mem_vadd_finset.mpr ⟨g i, hg i hi, rfl⟩, ?_⟩
    change ∑ i ∈ s, (c i + g i) = (∑ i ∈ s, c i) + ∑ i ∈ s, g i
    exact sum_add_distrib

/-- Membership in a negatively translated sumset `∑ i ∈ s, ((-c i) +ᵥ A i)` is equivalent to
membership of the shifted value `x + ∑ i ∈ s, c i` in `∑ i ∈ s, A i`. -/
theorem mem_finset_sum_vadd_neg_iff [AddCommGroup α] [DecidableEq α]
    {s : Finset ι} {c : ι → α} {A : ι → Finset α} {x : α} :
    x ∈ ∑ i ∈ s, ((-c i) +ᵥ A i) ↔ x + ∑ i ∈ s, c i ∈ ∑ i ∈ s, A i := by
  rw [finset_sum_vadd_finset, mem_vadd_finset]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [vadd_eq_add, sum_neg_distrib, neg_add_cancel_comm]
    exact hy
  · intro hx
    refine ⟨x + ∑ i ∈ s, c i, hx, ?_⟩
    rw [vadd_eq_add, sum_neg_distrib]
    abel

/-- An additive monoid homomorphism commutes with finite pointwise sumsets under `Finset.image`. -/
theorem image_addMonoidHom_finset_sum [AddCommMonoid α] [AddCommMonoid β]
    [DecidableEq α] [DecidableEq β] (π : α →+ β) (s : Finset ι) (A : ι → Finset α) :
    (∑ i ∈ s, A i).image π = ∑ i ∈ s, (A i).image π := by
  classical
  ext y
  rw [mem_image, mem_finset_sum_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨f, hf, rfl⟩ := mem_finset_sum_iff.mp hx
    exact ⟨fun i ↦ π (f i), fun i hi ↦ mem_image_of_mem π (hf i hi), (map_sum π f s).symm⟩
  · rintro ⟨g, hg, rfl⟩
    have hex : ∀ i : ι, ∃ a : α, (i ∈ s → a ∈ A i ∧ π a = g i) := by
      intro i
      by_cases hi : i ∈ s
      · obtain ⟨a, ha, hpa⟩ := mem_image.mp (hg i hi)
        exact ⟨a, fun _ ↦ ⟨ha, hpa⟩⟩
      · exact ⟨0, fun h ↦ absurd h hi⟩
    choose f hf using hex
    refine ⟨∑ i ∈ s, f i, sum_mem_finset_sum s A fun i hi ↦ (hf i hi).1, ?_⟩
    rw [map_sum]
    exact sum_congr rfl fun i hi ↦ (hf i hi).2

/-- Monotonicity of finite pointwise sumsets in both the index set (`s ⊆ t`) and summands
(`A i ⊆ B i`), provided every additional summand `B i` (`i ∈ t \ s`) contains `0`. -/
theorem sum_mono_of_zero_mem [AddCommMonoid α] [DecidableEq α]
    {s t : Finset ι} (hst : s ⊆ t) {A B : ι → Finset α}
    (hAB : ∀ i ∈ s, A i ⊆ B i) (h0 : ∀ i ∈ t, i ∉ s → (0 : α) ∈ B i) :
    ∑ i ∈ s, A i ⊆ ∑ i ∈ t, B i := by
  classical
  intro x hx
  obtain ⟨f, hf, rfl⟩ := mem_finset_sum_iff.mp hx
  refine mem_finset_sum_iff.mpr ⟨fun i ↦ if i ∈ s then f i else 0, fun i hi ↦ ?_, ?_⟩
  · dsimp only
    split_ifs with his
    · exact hAB i his (hf i his)
    · exact h0 i hi his
  · rw [← sum_subset hst (fun i _ his ↦ ite_eq_right_iff.mpr fun h ↦ absurd h his)]
    exact sum_congr rfl fun i his ↦ ite_eq_left_iff.mpr fun h ↦ absurd his h

/-- Monotonicity of finite pointwise sumsets under enlarging the index set (`s ⊆ t`) when every
new summand contains `0`. -/
theorem sum_subset_sum_of_zero_mem [AddCommMonoid α] [DecidableEq α]
    {s t : Finset ι} (hst : s ⊆ t) {A : ι → Finset α}
    (h0 : ∀ i ∈ t, i ∉ s → (0 : α) ∈ A i) :
    ∑ i ∈ s, A i ⊆ ∑ i ∈ t, A i :=
  sum_mono_of_zero_mem hst (fun _ _ ↦ Subset.rfl) h0

/-- If every set `A i` (`i ∈ s`) contains both `0` and `m`, then `(k : ℤ) * m ∈ ∑ i ∈ s, A i`
for all `k ≤ #s`. -/
theorem natCast_mul_mem_finset_sum_of_zero_mem {s : Finset ι} {A : ι → Finset ℤ} {m : ℤ}
    (hAm : ∀ i ∈ s, (0 : ℤ) ∈ A i ∧ m ∈ A i) {k : ℕ} (hk : k ≤ #s) :
    (k : ℤ) * m ∈ ∑ i ∈ s, A i := by
  classical
  obtain ⟨s', hs'sub, hs'card⟩ := exists_subset_card_eq hk
  refine mem_finset_sum_iff.mpr ⟨fun i ↦ if i ∈ s' then m else 0, fun i hi ↦ ?_, ?_⟩
  · dsimp only
    split_ifs with his'
    · exact (hAm i hi).2
    · exact (hAm i hi).1
  · have hsub : (∑ i ∈ s, if i ∈ s' then m else 0) = ∑ i ∈ s', if i ∈ s' then m else 0 :=
      (sum_subset hs'sub fun i _ his' ↦ ite_eq_right_iff.mpr fun h ↦ absurd h his').symm
    have hcongr : (∑ i ∈ s', if i ∈ s' then m else 0) = ∑ _i ∈ s', m :=
      sum_congr rfl fun i his' ↦ ite_eq_left_iff.mpr fun h ↦ absurd his' h
    rw [hsub, hcongr, sum_const, nsmul_eq_mul, hs'card]

end SumsetAPI

/-! ### 2. Threshold Extraction for Bounded Integer Sumsets -/

section ThresholdExtraction

private lemma one_le_of_two_le_card_Icc_real {A₀ : Finset ℤ} {M : ℝ}
    (hcard : 2 ≤ #A₀) (hbound : ∀ x ∈ A₀, -M ≤ (x : ℝ) ∧ (x : ℝ) ≤ M) :
    1 ≤ M := by
  by_contra hlt
  rw [not_le] at hlt
  have hsub : A₀ ⊆ {0} := by
    intro x hx
    obtain ⟨hl, hu⟩ := hbound x hx
    have hlt1 : (-1 : ℝ) < (x : ℝ) := by linarith
    have hlt2 : (x : ℝ) < (1 : ℝ) := by linarith
    have h1 : (-1 : ℤ) < x := by exact_mod_cast hlt1
    have h2 : x < (1 : ℤ) := by exact_mod_cast hlt2
    rw [mem_singleton]
    omega
  have hle : #A₀ ≤ #({0} : Finset ℤ) := card_le_card hsub
  rw [card_singleton] at hle
  omega

private lemma top_subset_props {S : Finset ℤ} {U : ℤ}
    (hnonneg : ∀ x ∈ S, 0 ≤ x) (hsub : S ⊆ Icc 0 U) (hcard : 2 ≤ #S) :
    ∃ T : Finset ℤ, T ⊆ S ∧ #T = (#S + 2) / 3 ∧
      (∀ m ∈ T, 1 ≤ m ∧ m ≤ U) ∧
      ∀ m ∈ T, 2 ≤ #(S.filter (· ≤ m)) ∧ 2 * #S < 3 * #(S.filter (· ≤ m)) := by
  set n := #S
  set t := (n + 2) / 3
  have ht_pos : 1 ≤ t := by omega
  have ht_le : t ≤ n - 1 := by omega
  let e : Fin n ↪o ℤ := S.orderEmbOfFin rfl
  let idx : Finset (Fin n) := univ.filter fun k : Fin n ↦ n - t ≤ k.val
  let T : Finset ℤ := idx.image e
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · intro m hm
    obtain ⟨k, _, rfl⟩ := mem_image.mp hm
    exact orderEmbOfFin_mem S rfl k
  · have hidx_eq : idx = (univ : Finset (Fin t)).image
        (fun j : Fin t ↦ ⟨n - t + j.val, by omega⟩) := by
      ext k
      simp only [idx, mem_filter, mem_univ, true_and, mem_image]
      constructor
      · intro hk
        refine ⟨⟨k.val - (n - t), by omega⟩, ?_⟩
        ext
        dsimp
        omega
      · rintro ⟨j, rfl⟩
        dsimp
        omega
    have hinj : Function.Injective (fun j : Fin t ↦ (⟨n - t + j.val, by omega⟩ : Fin n)) := by
      intro a b hab
      ext
      have := congrArg Fin.val hab
      dsimp at this
      omega
    rw [card_image_of_injective idx e.injective, hidx_eq, card_image_of_injective univ hinj,
      card_fin]
  · intro m hm
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hm
    have hk_ge : n - t ≤ k.val := (mem_filter.mp hk).2
    have hk0 : (⟨0, by omega⟩ : Fin n) < k := by
      change 0 < k.val
      omega
    have hlt : e ⟨0, by omega⟩ < e k := e.strictMono hk0
    have h0_le : 0 ≤ e ⟨0, by omega⟩ := hnonneg _ (orderEmbOfFin_mem S rfl _)
    have hU : e k ≤ U := (mem_Icc.mp (hsub (orderEmbOfFin_mem S rfl k))).2
    exact ⟨by omega, hU⟩
  · intro m hm
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hm
    have hk_ge : n - t ≤ k.val := (mem_filter.mp hk).2
    let low : Finset (Fin n) := univ.filter fun j : Fin n ↦ j.val ≤ k.val
    have hlow_sub : low.image e ⊆ S.filter (· ≤ e k) := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
      have hjk : j ≤ k := (mem_filter.mp hj).2
      exact mem_filter.mpr ⟨orderEmbOfFin_mem S rfl j, e.monotone hjk⟩
    have hlow_eq : low = (univ : Finset (Fin (k.val + 1))).image
        (fun r : Fin (k.val + 1) ↦ ⟨r.val, by omega⟩) := by
      ext j
      simp only [low, mem_filter, mem_univ, true_and, mem_image]
      constructor
      · intro hj
        refine ⟨⟨j.val, by omega⟩, ?_⟩
        ext
        rfl
      · rintro ⟨r, rfl⟩
        exact Nat.le_of_lt_succ r.isLt
    have hinj : Function.Injective
        (fun r : Fin (k.val + 1) ↦ (⟨r.val, by omega⟩ : Fin n)) := by
      intro a b hab
      ext
      exact congrArg (fun x : Fin n ↦ x.val) hab
    have hcard_low : #(low.image e) = k.val + 1 := by
      rw [card_image_of_injective low e.injective, hlow_eq, card_image_of_injective univ hinj,
        card_fin]
    have hcard_le : k.val + 1 ≤ #(S.filter (· ≤ e k)) := by
      rw [← hcard_low]
      exact card_le_card hlow_sub
    exact ⟨by omega, by omega⟩

private lemma exists_common_threshold {K N : ℕ} {M δ : ℝ}
    (hK : 1 ≤ K) (hN : 1 ≤ N) (hNM : (N : ℝ) ≤ M) (hδ : 0 < δ)
    {T : Fin K → Finset ℤ}
    (hTsub : ∀ i, T i ⊆ Icc 1 (2 * (N : ℤ)))
    (hTcard : ∀ i, δ * M ≤ (3 : ℝ) * (#(T i) : ℝ)) :
    ∃ M' ∈ Icc (1 : ℤ) (2 * (N : ℤ)),
      (δ / 6) * (K : ℝ) ≤ (#(univ.filter fun i : Fin K ↦ M' ∈ T i) : ℝ) := by
  let R : Finset ℤ := Icc 1 (2 * (N : ℤ))
  have hR_ne : R.Nonempty := ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hR_card_int : (#R : ℤ) = 2 * (N : ℤ) := by
    rw [Int.card_Icc_of_le 1 (2 * (N : ℤ)) (by omega)]
    ring
  have hR_card : (#R : ℝ) = 2 * (N : ℝ) := by exact_mod_cast hR_card_int
  have hdc_nat : ∑ i : Fin K, #(T i) =
      ∑ m ∈ R, #(univ.filter fun i : Fin K ↦ m ∈ T i) := by
    have hstep : ∀ i : Fin K, #(T i) = ∑ m ∈ R, if m ∈ T i then 1 else 0 := fun i ↦ by
      have hinter : R.filter (· ∈ T i) = T i := by
        rw [filter_mem_eq_inter, inter_eq_right.mpr (hTsub i)]
      rw [← hinter, card_filter]
      refine sum_congr rfl fun m hm ↦ ?_
      simp [hm]
    calc
      ∑ i : Fin K, #(T i)
          = ∑ i : Fin K, ∑ m ∈ R, (if m ∈ T i then 1 else 0) := sum_congr rfl fun i _ ↦ hstep i
      _ = ∑ m ∈ R, ∑ i : Fin K, (if m ∈ T i then 1 else 0) := sum_comm
      _ = ∑ m ∈ R, #(univ.filter fun i : Fin K ↦ m ∈ T i) :=
            sum_congr rfl fun m _ ↦ (card_filter _ _).symm
  have hdc : ∑ i : Fin K, (#(T i) : ℝ) =
      ∑ m ∈ R, (#(univ.filter fun i : Fin K ↦ m ∈ T i) : ℝ) := by
    have h := congrArg (Nat.cast : ℕ → ℝ) hdc_nat
    simpa [Nat.cast_sum] using h
  have hlow : (K : ℝ) * (δ * M) ≤
      (3 : ℝ) * ∑ m ∈ R, (#(univ.filter fun i : Fin K ↦ m ∈ T i) : ℝ) := by
    calc
      (K : ℝ) * (δ * M)
          = ∑ _i : Fin K, δ * M := by rw [sum_const, card_fin, nsmul_eq_mul]
      _ ≤ ∑ i : Fin K, (3 : ℝ) * (#(T i) : ℝ) := sum_le_sum fun i _ ↦ hTcard i
      _ = (3 : ℝ) * ∑ i : Fin K, (#(T i) : ℝ) := (Finset.mul_sum _ _ _).symm
      _ = (3 : ℝ) * ∑ m ∈ R, (#(univ.filter fun i : Fin K ↦ m ∈ T i) : ℝ) := by rw [hdc]
  by_contra hnone
  push Not at hnone
  have hsum_lt :
      ∑ m ∈ R, (#(univ.filter fun i : Fin K ↦ m ∈ T i) : ℝ) <
        ∑ _m ∈ R, ((δ / 6) * (K : ℝ)) :=
    sum_lt_sum_of_nonempty hR_ne hnone
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hconst_le : ∑ _m ∈ R, ((δ / 6) * (K : ℝ)) ≤ (2 * M) * ((δ / 6) * (K : ℝ)) := by
    rw [sum_const, nsmul_eq_mul, hR_card]
    have h2N : 2 * (N : ℝ) ≤ 2 * M := by linarith
    have hcoeff : 0 ≤ (δ / 6) * (K : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_right h2N hcoeff
  linarith

/-- Translates and filters a family `A : Fin K → Finset ℤ` inside `[-M, M]` with `|A i| ≥ δ M, 2`
to a large subfamily `I` where `Bset i ⊆ [0, m]` contains both `0` and `m` and has
`|Bset i| ≥ (2/3) δ M`. -/
theorem exists_common_filtered_sumset_family {K : ℕ} {M δ : ℝ}
    (hK : 1 ≤ K) (hM0 : 0 ≤ M) (hδ : 0 < δ) {A : Fin K → Finset ℤ}
    (hA_bound : ∀ i : Fin K, ∀ x ∈ A i, -M ≤ (x : ℝ) ∧ (x : ℝ) ≤ M)
    (hA_card : ∀ i : Fin K, δ * M ≤ ((A i).card : ℝ) ∧ 2 ≤ (A i).card) :
    ∃ (m : ℕ) (c : Fin K → ℤ) (I : Finset (Fin K)) (Bset : Fin K → Finset ℤ),
      1 ≤ M ∧ 1 ≤ m ∧ (δ / 3) * M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M ∧
      (δ / 6) * (K : ℝ) ≤ (#I : ℝ) ∧
      (∀ i : Fin K, (0 : ℤ) ∈ (-c i) +ᵥ A i) ∧
      (∀ i : Fin K, Bset i ⊆ (-c i) +ᵥ A i) ∧
      (∀ i ∈ I, Bset i ⊆ Icc 0 (m : ℤ) ∧ (0 : ℤ) ∈ Bset i ∧ (m : ℤ) ∈ Bset i ∧
        2 ≤ #(Bset i) ∧ (2 / 3 : ℝ) * δ * M ≤ (#(Bset i) : ℝ)) := by
  let i₀ : Fin K := ⟨0, hK⟩
  have hM1 : 1 ≤ M := one_le_of_two_le_card_Icc_real (hA_card i₀).2 (hA_bound i₀)
  let N : ℕ := ⌊M⌋₊
  have hN1 : 1 ≤ N := Nat.le_floor (by norm_num; exact hM1)
  have hNM : (N : ℝ) ≤ M := Nat.floor_le hM0
  have hMN : M < (N : ℝ) + 1 := Nat.lt_floor_add_one M
  have hA_Icc : ∀ i : Fin K, ∀ x ∈ A i, -(N : ℤ) ≤ x ∧ x ≤ (N : ℤ) := by
    intro i x hx
    obtain ⟨hl, hu⟩ := hA_bound i x hx
    have hlt_hi : (x : ℝ) < ((N : ℤ) + 1 : ℤ) := by push_cast; linarith
    have hlt_lo : ((-(N : ℤ) - 1 : ℤ) : ℝ) < (x : ℝ) := by push_cast; linarith
    have hx_hi : x < (N : ℤ) + 1 := by exact_mod_cast hlt_hi
    have hx_lo : -(N : ℤ) - 1 < x := by exact_mod_cast hlt_lo
    exact ⟨by omega, by omega⟩
  have hA_ne : ∀ i : Fin K, (A i).Nonempty := fun i ↦ by
    have h2 := (hA_card i).2
    exact card_pos.mp (by omega)
  let c : Fin K → ℤ := fun i ↦ (A i).min' (hA_ne i)
  let A' : Fin K → Finset ℤ := fun i ↦ (-c i) +ᵥ A i
  have hA'_zero : ∀ i : Fin K, (0 : ℤ) ∈ A' i := fun i ↦ by
    refine mem_vadd_finset.mpr ⟨c i, min'_mem (A i) (hA_ne i), ?_⟩
    change -c i + c i = 0
    omega
  have hA'_Icc : ∀ i : Fin K, A' i ⊆ Icc 0 (2 * (N : ℤ)) := by
    intro i y hy
    obtain ⟨x, hx, rfl⟩ := mem_vadd_finset.mp hy
    change (-c i + x) ∈ Icc 0 (2 * (N : ℤ))
    have hc_le : c i ≤ x := min'_le (A i) x hx
    have hc_bound := hA_Icc i (c i) (min'_mem (A i) (hA_ne i))
    have hx_bound := hA_Icc i x hx
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hA'_card : ∀ i : Fin K, #(A' i) = #(A i) := fun i ↦ by
    dsimp only [A']
    rw [vadd_finset_def]
    exact card_image_of_injective (A i) fun a b h ↦ by
      change -c i + a = -c i + b at h
      omega
  have hT_ex : ∀ i : Fin K, ∃ T : Finset ℤ, T ⊆ A' i ∧ #T = (#(A' i) + 2) / 3 ∧
      (∀ m ∈ T, 1 ≤ m ∧ m ≤ 2 * (N : ℤ)) ∧
      ∀ m ∈ T, 2 ≤ #((A' i).filter (· ≤ m)) ∧
        2 * #(A' i) < 3 * #((A' i).filter (· ≤ m)) := fun i ↦
    top_subset_props (fun x hx ↦ (mem_Icc.mp (hA'_Icc i hx)).1)
      (hA'_Icc i) (by rw [hA'_card]; exact (hA_card i).2)
  choose T hT_sub hT_card hT_range hT_filt using hT_ex
  have hT_Icc : ∀ i : Fin K, T i ⊆ Icc 1 (2 * (N : ℤ)) := fun i m hm ↦
    mem_Icc.mpr (hT_range i m hm)
  have hT_real : ∀ i : Fin K, δ * M ≤ (3 : ℝ) * (#(T i) : ℝ) := fun i ↦ by
    have h3 : #(A i) ≤ 3 * #(T i) := by rw [hT_card i, hA'_card i]; omega
    exact (hA_card i).1.trans (by exact_mod_cast h3)
  obtain ⟨M', hM'_mem, hI_card⟩ :=
    exists_common_threshold hK hN1 hNM hδ hT_Icc hT_real
  let I : Finset (Fin K) := univ.filter fun i : Fin K ↦ M' ∈ T i
  have hM'_ge1 : 1 ≤ M' := (mem_Icc.mp hM'_mem).1
  have hM'_le2N : M' ≤ 2 * (N : ℤ) := (mem_Icc.mp hM'_mem).2
  let m : ℕ := M'.toNat
  have hm1 : 1 ≤ m := by omega
  have hm_cast : (m : ℤ) = M' := Int.toNat_of_nonneg (by omega)
  have hm_le_2M : (m : ℝ) ≤ 2 * M := by
    have hm_le_2N : (m : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hm_cast.symm ▸ hM'_le2N
    linarith
  let Bset : Fin K → Finset ℤ := fun i ↦ (A' i).filter (· ≤ M')
  have hB_props : ∀ i ∈ I, Bset i ⊆ Icc 0 (m : ℤ) ∧ (0 : ℤ) ∈ Bset i ∧ (m : ℤ) ∈ Bset i ∧
      2 ≤ #(Bset i) ∧ (2 / 3 : ℝ) * δ * M ≤ (#(Bset i) : ℝ) := by
    intro i hi
    have hM'T : M' ∈ T i := (mem_filter.mp hi).2
    refine ⟨?_, mem_filter.mpr ⟨hA'_zero i, by omega⟩, ?_, (hT_filt i M' hM'T).1, ?_⟩
    · intro x hx
      exact mem_Icc.mpr ⟨(mem_Icc.mp (hA'_Icc i (mem_filter.mp hx).1)).1,
        hm_cast.symm ▸ (mem_filter.mp hx).2⟩
    · rw [hm_cast]
      exact mem_filter.mpr ⟨hT_sub i hM'T, le_rfl⟩
    · have h3 : 2 * #(A' i) ≤ 3 * #(Bset i) := by
        dsimp [Bset]; have := (hT_filt i M' hM'T).2; omega
      have h3r : 2 * (#(A i) : ℝ) ≤ 3 * (#(Bset i) : ℝ) := by
        rw [← hA'_card i]; exact_mod_cast h3
      have hAi := (hA_card i).1
      linarith
  have hm_lower : (δ / 3) * M ≤ (m : ℝ) := by
    obtain ⟨i₁, hi₁⟩ : I.Nonempty := by
      rw [← card_pos]
      have hIpos : (0 : ℝ) < (#I : ℝ) := by
        have : 0 < (δ / 6) * (K : ℝ) := by positivity
        linarith
      exact_mod_cast hIpos
    have hle_Icc : #(Bset i₁) ≤ m + 1 := by
      have hle_card := card_le_card (hB_props i₁ hi₁).1
      have hIcc_int : (#(Icc (0 : ℤ) (m : ℤ)) : ℤ) = (m : ℤ) + 1 := by
        rw [Int.card_Icc_of_le 0 (m : ℤ) (by omega)]; ring
      have hIcc_nat : #(Icc (0 : ℤ) (m : ℤ)) = m + 1 := by exact_mod_cast hIcc_int
      rwa [hIcc_nat] at hle_card
    have hle_real : (#(Bset i₁) : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hle_Icc
    have hm1_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hBi := (hB_props i₁ hi₁).2.2.2.2
    linarith
  exact ⟨m, c, I, Bset, hM1, hm1, hm_lower, hm_le_2M, hI_card, hA'_zero,
    fun i ↦ filter_subset _ _, hB_props⟩

end ThresholdExtraction

end Papers.arxiv_2207_12874
