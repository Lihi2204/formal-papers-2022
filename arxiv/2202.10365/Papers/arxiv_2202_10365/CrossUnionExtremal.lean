module
/- Source paper attribution (adapted work):
   Adapted from Stijn Cambie, Jaehoon Kim, Hong Liu, Tuan Tran
   (https://arxiv.org/abs/2202.10365); copyright (c) 2022 the author(s), CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties. Modifications:
   formalized in Lean 4; no endorsement implied. See README.md. -/
public import PaperLib.Combinatorics.SetFamily.CrossUnion
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.RingTheory.Binomial
import PaperLib.Combinatorics.SetFamily.RWiseUnion
import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2202_10365.SliceInequalities
/-!
# Extremal Cross-Union Families and Frankl's Cross-Union Conjecture

Formalization of Sections 1 and 3 (plus the Section 2 shadow-level link) of Cambie–Kim–Liu–Tran
(`CT.tex`), proving Frankl's cross-union conjecture under standard Lean axioms and characterizing
all avoiding-star extremizers.

## Main declarations & Source correspondence

All declarations below live in `namespace Papers.arxiv_2202_10365`:

- Section 1 remarks (`CT.tex:201-208`): `choose_sub_one_lt_choose_of_mul_lt`,
  `isCrossUnion_const_powersetCard_of_mul_lt`, `IsCrossUnion.comp_succAbove`,
  `IsCrossUnion.comp_castSucc`, `exists_subtuple_isCrossUnion_mean_le`,
  `exists_inj_isCrossUnion_mean_le`.
- Example 1.4 (`CT.tex:214-228`): `exampFamily`, `exampFamily_def`, `exampFamily_zero`,
  `exampFamily_one`, `exampFamily_of_two_le`, `exampFamily_props`, `exampFamily_sum_gt`.
- Section 2 shadow `σ_ℓ` (`CT.tex:267`): `mem_shadow_iterate_iff_exists_subset_card`.
- Claim 3.1 (`CT.tex:499-504`): `exists_nested_isCrossUnion_of_isCrossUnion`.
- Claim 3.2 (`CT.tex:539-551`): `lower_bound_card_zero_of_isCrossUnion`.
- Section 3 nested bound (`CT.tex:553-581`): `sum_card_le_of_monotone_isCrossUnion`,
  `exists_choose_eq_of_monotone_isCrossUnion_sum_eq`.
- Claim 3.4 (`CT.tex:582-607`): `all_eq_of_sum_card_eq_of_isCrossUnion`.
- Theorem 1.5 (`CT.tex:233-240`, `CT.tex:494-611`): `sum_card_le_of_isCrossUnion`,
  `mean_card_le_of_isCrossUnion`, `eq_avoidStarFamily_of_sum_card_eq_of_isCrossUnion`,
  `mean_card_le_and_eq_iff_of_isCrossUnion`.
- Conjecture 1.3 (`CT.tex:194-200`): `franklCrossUnionConjecture_uniform_s₀`,
  `franklCrossUnionConjecture`.
- Concrete examples and witnesses: `exists_crossUnionExtremal_witnesses`.
-/

@[expose] public section

open scoped FinsetFamily Nat

namespace Papers.arxiv_2202_10365

open Finset

section Helpers

private lemma choose_sub_one_mul_eq_nat {n k : ℕ} (hn : 1 ≤ n) :
    (n - 1).choose k * n = n.choose k * (n - k) := by
  have h := Nat.choose_mul_succ_eq (n - 1) k
  rwa [Nat.sub_add_cancel hn] at h

private lemma choose_sub_one_mul_real_eq {n k : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n) :
    ((n - 1).choose k : ℝ) * (n : ℝ) = (n.choose k : ℝ) * ((n : ℝ) - (k : ℝ)) := by
  have h := congrArg (Nat.cast (R := ℝ)) (choose_sub_one_mul_eq_nat (k := k) hn)
  push_cast [hkn] at h
  exact h

private lemma univ_eq_insert_insert_erase {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i j : ι} (hij : i ≠ j) :
    let rest := (univ.erase i).erase j
    univ = insert i (insert j rest) ∧ i ∉ insert j rest ∧ j ∉ rest ∧
      #rest = Fintype.card ι - 2 := by
  intro rest
  have huniv : univ = insert i (insert j rest) := by
    ext t; simp only [mem_univ, mem_insert, mem_erase, ne_eq, rest, and_true, true_iff]; tauto
  have hi : i ∉ insert j rest := fun h ↦ (mem_insert.mp h).elim hij
    fun hm ↦ notMem_erase i univ (mem_of_mem_erase hm)
  have hj_mem : j ∈ univ.erase i := mem_erase.mpr ⟨hij.symm, mem_univ j⟩
  refine ⟨huniv, hi, notMem_erase j _, ?_⟩
  rw [show rest = (univ.erase i).erase j from rfl, card_erase_of_mem hj_mem,
    card_erase_of_mem (mem_univ i), card_univ]
  omega

end Helpers

/-! ### 1. Section 1 remarks: large ground sets and coordinate dropping -/

section SectionOneRemarks

/-- When `1 ≤ k` and `(s + 1) * k < n`, `(n - 1).choose k < n.choose k`. -/
theorem choose_sub_one_lt_choose_of_mul_lt {s k n : ℕ} (hk : 1 ≤ k) (hn : (s + 1) * k < n) :
    (n - 1).choose k < n.choose k := by
  have hkn : k < n := (Nat.le_mul_of_pos_left k (Nat.succ_pos s)).trans_lt hn
  have hpos : 0 < (n - 1).choose (k - 1) := Nat.choose_pos (by omega)
  have hpascal := Nat.choose_succ_succ (n - 1) (k - 1)
  rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ n),
    Nat.sub_add_cancel hk] at hpascal
  omega

/-- When `(s + 1) * k < Fintype.card α`, the constant tuple of full `k`-element layers
`univ.powersetCard k` is cross-union. -/
theorem isCrossUnion_const_powersetCard_of_mul_lt {α : Type*} [Fintype α] {s k : ℕ}
    (hk : (s + 1) * k < Fintype.card α) :
    IsCrossUnion (fun _ : Fin (s + 1) ↦ (univ : Finset α).powersetCard k) := by
  classical
  intro F hF
  have hle : #(univ.biUnion F) ≤ (s + 1) * k :=
    card_biUnion_le.trans (le_of_eq ((sum_congr rfl fun i _ ↦
      (mem_powersetCard.mp (hF i)).2).trans (by simp)))
  have hne : univ.biUnion F ≠ univ := fun heq ↦ by
    have hcard : #(univ.biUnion F) = Fintype.card α := by simp [heq]
    omega
  obtain ⟨x, hx⟩ : ∃ x : α, x ∉ univ.biUnion F := by
    by_contra! hall; exact hne (eq_univ_of_forall hall)
  exact ⟨x, fun i hxi ↦ hx (mem_biUnion.mpr ⟨i, mem_univ i, hxi⟩)⟩

/-- Dropping a nonempty coordinate `i₀` from a cross-union tuple preserves `Finset.IsCrossUnion`. -/
theorem IsCrossUnion.comp_succAbove {α : Type*} {n : ℕ} {ℱ : Fin (n + 1) → Finset (Finset α)}
    (hcu : IsCrossUnion ℱ) (i₀ : Fin (n + 1)) (hne : (ℱ i₀).Nonempty) :
    IsCrossUnion (fun j : Fin n ↦ ℱ (i₀.succAbove j)) := by
  intro F hF
  obtain ⟨A₀, hA₀⟩ := hne
  let G : Fin (n + 1) → Finset α := i₀.insertNth A₀ F
  have hG : ∀ i : Fin (n + 1), G i ∈ ℱ i := fun i ↦
    i₀.succAboveCases (α := fun i ↦ G i ∈ ℱ i) (by simpa [G] using hA₀)
      (fun j ↦ by simpa [G] using hF j) i
  obtain ⟨x, hx⟩ := hcu G hG
  exact ⟨x, fun j hxj ↦ hx (i₀.succAbove j) (by simpa [G] using hxj)⟩

/-- Dropping the final nonempty coordinate from a cross-union tuple preserves
`Finset.IsCrossUnion`. -/
theorem IsCrossUnion.comp_castSucc {α : Type*} {n : ℕ} {ℱ : Fin (n + 1) → Finset (Finset α)}
    (hcu : IsCrossUnion ℱ) (hne : (ℱ (Fin.last n)).Nonempty) :
    IsCrossUnion (fun j : Fin n ↦ ℱ j.castSucc) := by
  simpa [Fin.succAbove_last] using IsCrossUnion.comp_succAbove hcu (Fin.last n) hne

/-- Dropping a minimum-cardinality family from a nonempty cross-union `(s + 2)`-tuple preserves
nonemptiness and `Finset.IsCrossUnion` without decreasing the arithmetic mean of cardinalities. -/
theorem exists_subtuple_isCrossUnion_mean_le {α : Type*} {s : ℕ}
    {ℱ : Fin (s + 2) → Finset (Finset α)} (hne : ∀ i, (ℱ i).Nonempty)
    (hcu : IsCrossUnion ℱ) :
    ∃ i₀ : Fin (s + 2),
      (∀ j : Fin (s + 1), (ℱ (i₀.succAbove j)).Nonempty) ∧
      IsCrossUnion (fun j : Fin (s + 1) ↦ ℱ (i₀.succAbove j)) ∧
      (∑ i : Fin (s + 2), #(ℱ i) : ℝ) / ((s : ℝ) + 2) ≤
        (∑ j : Fin (s + 1), #(ℱ (i₀.succAbove j)) : ℝ) / ((s : ℝ) + 1) := by
  obtain ⟨i₀, -, hi₀⟩ := exists_min_image univ (fun i : Fin (s + 2) ↦ #(ℱ i)) univ_nonempty
  refine ⟨i₀, fun j ↦ hne (i₀.succAbove j), IsCrossUnion.comp_succAbove hcu i₀ (hne i₀), ?_⟩
  let S₁ : ℕ := ∑ j : Fin (s + 1), #(ℱ (i₀.succAbove j))
  have hsum : ∑ i : Fin (s + 2), #(ℱ i) = #(ℱ i₀) + S₁ := Fin.sum_univ_succAbove _ i₀
  have hmin : (s + 1) * #(ℱ i₀) ≤ S₁ :=
    (by simp : (s + 1) * #(ℱ i₀) = ∑ _j : Fin (s + 1), #(ℱ i₀)).trans_le
      (sum_le_sum fun j _ ↦ hi₀ _ (mem_univ _))
  have hmul : (#(ℱ i₀) + S₁) * (s + 1) ≤ S₁ * (s + 2) := by nlinarith
  have hreal : ((∑ i : Fin (s + 2), #(ℱ i) : ℕ) : ℝ) * ((s : ℝ) + 1) ≤
      (S₁ : ℝ) * ((s : ℝ) + 2) := by rw [hsum]; exact_mod_cast hmul
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  simpa [S₁] using hreal

/-- For `s₁ ≤ s₂`, any nonempty cross-union `(s₂ + 1)`-tuple contains a cross-union `(s₁ + 1)`-
subtuple with arithmetic mean cardinality at least that of the original tuple. -/
theorem exists_inj_isCrossUnion_mean_le {α : Type*} {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂)
    {ℱ : Fin (s₂ + 1) → Finset (Finset α)} (hne : ∀ i, (ℱ i).Nonempty)
    (hcu : IsCrossUnion ℱ) :
    ∃ f : Fin (s₁ + 1) ↪ Fin (s₂ + 1),
      IsCrossUnion (fun j : Fin (s₁ + 1) ↦ ℱ (f j)) ∧
      (∑ i : Fin (s₂ + 1), #(ℱ i) : ℝ) / ((s₂ : ℝ) + 1) ≤
        (∑ j : Fin (s₁ + 1), #(ℱ (f j)) : ℝ) / ((s₁ : ℝ) + 1) := by
  induction s₂, hs using Nat.le_induction with
  | base => exact ⟨Function.Embedding.refl _, hcu, le_rfl⟩
  | succ s₂ hs' ih =>
    obtain ⟨i₀, hne', hcu', hmean⟩ := exists_subtuple_isCrossUnion_mean_le hne hcu
    obtain ⟨g, hg_cu, hg_mean⟩ := ih hne' hcu'
    refine ⟨g.trans ⟨i₀.succAbove, Fin.succAbove_right_injective⟩, hg_cu, ?_⟩
    rw [show ((s₂ + 1 : ℕ) : ℝ) + 1 = (s₂ : ℝ) + 2 by push_cast; ring]
    exact hmean.trans hg_mean

end SectionOneRemarks

/-! ### 2. Small-`s` quantitative lower-bound construction -/

section SmallSExample

/-- Quantitative small-`s` cross-union configuration on `Fin (s * (ℓ + c) + ℓ)`:
`ℱ 0` is `{finInitialSegment n k}`, `ℱ 1` consists of `k`-sets intersecting
`finInitialSegment n k` in at least `c + 1` elements, and `ℱ i` for `i ≥ 2` is the full
`k`-uniform layer (`k = ℓ + c`, `n = s * k + ℓ`). -/
def exampFamily (s ℓ c : ℕ) : Fin (s + 1) → Finset (Finset (Fin (s * (ℓ + c) + ℓ))) :=
  fun i ↦
    if i.val = 0 then {finInitialSegment (s * (ℓ + c) + ℓ) (ℓ + c)}
    else if i.val = 1 then
      {A ∈ (univ : Finset (Fin (s * (ℓ + c) + ℓ))).powersetCard (ℓ + c) |
        c + 1 ≤ #(A ∩ finInitialSegment (s * (ℓ + c) + ℓ) (ℓ + c))}
    else (univ : Finset (Fin (s * (ℓ + c) + ℓ))).powersetCard (ℓ + c)

/-- Definitional unfolding of `exampFamily`. -/
theorem exampFamily_def (s ℓ c : ℕ) :
    exampFamily s ℓ c = fun i ↦
      if i.val = 0 then {finInitialSegment (s * (ℓ + c) + ℓ) (ℓ + c)}
      else if i.val = 1 then
        {A ∈ (univ : Finset (Fin (s * (ℓ + c) + ℓ))).powersetCard (ℓ + c) |
          c + 1 ≤ #(A ∩ finInitialSegment (s * (ℓ + c) + ℓ) (ℓ + c))}
      else (univ : Finset (Fin (s * (ℓ + c) + ℓ))).powersetCard (ℓ + c) := rfl

@[simp]
theorem exampFamily_zero (s ℓ c : ℕ) :
    exampFamily s ℓ c 0 = {finInitialSegment (s * (ℓ + c) + ℓ) (ℓ + c)} := by
  simp [exampFamily_def]

/-- For `1 ≤ s`, `exampFamily s ℓ c 1` consists of all `(ℓ + c)`-subsets of
`Fin (s * (ℓ + c) + ℓ)` intersecting
`finInitialSegment (s * (ℓ + c) + ℓ) (ℓ + c)` in at least `c + 1` elements. -/
theorem exampFamily_one {s : ℕ} (hs : 1 ≤ s) (ℓ c : ℕ) :
    exampFamily s ℓ c 1 =
      {A ∈ (univ : Finset (Fin (s * (ℓ + c) + ℓ))).powersetCard (ℓ + c) |
        c + 1 ≤ #(A ∩ finInitialSegment (s * (ℓ + c) + ℓ) (ℓ + c))} := by
  simp [exampFamily_def, show s ≠ 0 by omega]

/-- For `2 ≤ i.val`, `exampFamily s ℓ c i` is the full `(ℓ + c)`-uniform layer
on `Fin (s * (ℓ + c) + ℓ)`. -/
theorem exampFamily_of_two_le {s ℓ c : ℕ} {i : Fin (s + 1)} (hi : 2 ≤ i.val) :
    exampFamily s ℓ c i = (univ : Finset (Fin (s * (ℓ + c) + ℓ))).powersetCard (ℓ + c) := by
  simp [exampFamily_def, show i.val ≠ 0 by omega, show i.val ≠ 1 by omega]

private lemma card_filter_inter_eq_of_le {n k i : ℕ} (hkn : k ≤ n) (hik : i ≤ k) :
    #{A ∈ (univ : Finset (Fin n)).powersetCard k | #(A ∩ finInitialSegment n k) = i} =
      k.choose i * (n - k).choose (k - i) := by
  let S : Finset (Fin n) := finInitialSegment n k
  have hScard : #S = k := card_finInitialSegment_of_le hkn
  have hUcard : #(univ \ S) = n - k := by
    rw [card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin, hScard]
  have hinter_eq : ∀ {B C : Finset (Fin n)}, B ⊆ S → C ⊆ univ \ S →
      (B ∪ C) ∩ S = B ∧ (B ∪ C) \ S = C ∧ Disjoint B C := fun hBS hCS ↦ by
    refine ⟨?_, ?_, disjoint_sdiff_self_right.mono hBS hCS⟩ <;> ext x <;>
      simp only [mem_inter, mem_union, mem_sdiff]
    · exact ⟨fun ⟨hx, hxS⟩ ↦ hx.elim id fun hxC ↦ ((mem_sdiff.mp (hCS hxC)).2 hxS).elim,
        fun hxB ↦ ⟨Or.inl hxB, hBS hxB⟩⟩
    · exact ⟨fun ⟨hx, hxS⟩ ↦ hx.elim (fun hxB ↦ (hxS (hBS hxB)).elim) id,
        fun hxC ↦ ⟨Or.inr hxC, (mem_sdiff.mp (hCS hxC)).2⟩⟩
  have hbij : #{A ∈ (univ : Finset (Fin n)).powersetCard k | #(A ∩ S) = i} =
      #(S.powersetCard i ×ˢ (univ \ S).powersetCard (k - i)) := by
    refine card_nbij' (fun A ↦ (A ∩ S, A \ S)) (fun p ↦ p.1 ∪ p.2) ?_ ?_ ?_ ?_
    · intro A hA
      rw [mem_coe, mem_filter, mem_powersetCard] at hA
      rw [mem_coe, mem_product, mem_powersetCard, mem_powersetCard]
      have hcu : #(A ∩ S) + #(A \ S) = #A := by
        rw [← card_union_of_disjoint (disjoint_sdiff_self_right.mono_left inter_subset_right),
          union_comm, sdiff_union_inter]
      refine ⟨⟨inter_subset_right, hA.2⟩, ⟨sdiff_subset_sdiff (subset_univ A) Subset.rfl, ?_⟩⟩
      dsimp only; rw [hA.1.2, hA.2] at hcu; omega
    · intro p hp
      rw [mem_coe, mem_product, mem_powersetCard, mem_powersetCard] at hp
      obtain ⟨hinter, _, hdisj⟩ := hinter_eq hp.1.1 hp.2.1
      rw [mem_coe, mem_filter, mem_powersetCard]
      refine ⟨⟨subset_univ _, ?_⟩, by rw [hinter, hp.1.2]⟩
      rw [card_union_of_disjoint hdisj, hp.1.2, hp.2.2]; exact Nat.add_sub_cancel' hik
    · intro A _; dsimp only; rw [union_comm, sdiff_union_inter]
    · intro p hp
      rw [mem_coe, mem_product, mem_powersetCard, mem_powersetCard] at hp
      obtain ⟨hinter, hsdiff, _⟩ := hinter_eq hp.1.1 hp.2.1
      exact Prod.ext hinter hsdiff
  rw [hbij, card_product, card_powersetCard, card_powersetCard, hScard, hUcard]

/-- For `2 ≤ s`, `1 ≤ ℓ`, and `1 ≤ c`, `exampFamily s ℓ c` is nonempty, `(ℓ + c)`-uniform,
cross-union, and has exact cardinality sum
`1 + s * n.choose k - ∑ i ∈ range (c + 1), k.choose i * (n - k).choose (k - i)`
where `k = ℓ + c` and `n = s * k + ℓ`. -/
theorem exampFamily_props {s ℓ c : ℕ} (hs : 2 ≤ s) (hℓ : 1 ≤ ℓ) (hc : 1 ≤ c) :
    let k := ℓ + c
    let n := s * k + ℓ
    (∀ i, (exampFamily s ℓ c i).Nonempty) ∧
    (∀ i, (exampFamily s ℓ c i : Set (Finset (Fin n))).Sized k) ∧
    IsCrossUnion (exampFamily s ℓ c) ∧
    ∑ i, #(exampFamily s ℓ c i) =
      1 + s * n.choose k - ∑ i ∈ range (c + 1), k.choose i * (n - k).choose (k - i) := by
  intro k n
  have hkn : k ≤ n := by dsimp only [n, k]; nlinarith
  let S : Finset (Fin n) := finInitialSegment n k
  have hScard : #S = k := card_finInitialSegment_of_le hkn
  have hS_pow : S ∈ (univ : Finset (Fin n)).powersetCard k := mem_powersetCard_univ.mpr hScard
  have hS_mem1 : S ∈ exampFamily s ℓ c 1 := by
    rw [exampFamily_one (by omega) ℓ c, mem_filter]
    exact ⟨hS_pow, by rw [inter_self, hScard]; dsimp only [k]; omega⟩
  have hne : ∀ i, (exampFamily s ℓ c i).Nonempty := fun i ↦ by
    by_cases hi0 : i.val = 0
    · obtain rfl : i = 0 := Fin.ext hi0
      exact ⟨S, by rw [exampFamily_zero]; exact mem_singleton_self S⟩
    · by_cases hi1 : i.val = 1
      · obtain rfl : i = 1 :=
          Fin.ext (by rw [hi1]; exact (Nat.mod_eq_of_lt (by omega : 1 < s + 1)).symm)
        exact ⟨S, hS_mem1⟩
      · rw [exampFamily_of_two_le (by omega)]; exact ⟨S, hS_pow⟩
  have hsz : ∀ i, (exampFamily s ℓ c i : Set (Finset (Fin n))).Sized k := fun i A hA ↦ by
    by_cases hi0 : i.val = 0
    · obtain rfl : i = 0 := Fin.ext hi0; rw [exampFamily_zero, mem_coe, mem_singleton] at hA
      rw [hA]; exact hScard
    · by_cases hi1 : i.val = 1
      · obtain rfl : i = 1 :=
          Fin.ext (by rw [hi1]; exact (Nat.mod_eq_of_lt (by omega : 1 < s + 1)).symm)
        rw [exampFamily_one (by omega) ℓ c, mem_coe, mem_filter, mem_powersetCard] at hA
        exact hA.1.2
      · rw [exampFamily_of_two_le (by omega), mem_coe, mem_powersetCard] at hA; exact hA.2
  have h01 : (0 : Fin (s + 1)) ≠ 1 := Fin.ext_iff.ne.mpr
    (by simp [Nat.mod_eq_of_lt (by omega : 1 < s + 1)])
  obtain ⟨huniv, h0_not, h1_not, hrest_card_raw⟩ := univ_eq_insert_insert_erase h01
  rw [Fintype.card_fin] at hrest_card_raw
  let rest : Finset (Fin (s + 1)) := (univ.erase 0).erase 1
  have hrest_card : #rest = s - 1 := by change #rest = s + 1 - 2 at hrest_card_raw; omega
  have hcu : IsCrossUnion (exampFamily s ℓ c) := fun F hF ↦ by
    have hF0 : F 0 = S := by have h := hF 0; rwa [exampFamily_zero, mem_singleton] at h
    have hF1 : c + 1 ≤ #(F 1 ∩ S) := by
      have h := hF 1; rw [exampFamily_one (by omega) ℓ c, mem_filter] at h; exact h.2
    have h01_le : #(F 0 ∪ F 1) ≤ 2 * k - (c + 1) := by
      have hu := card_union_add_card_inter (F 0) (F 1)
      have hc0 := hsz 0 (hF 0); have hc1 := hsz 1 (hF 1)
      rw [inter_comm] at hF1; rw [← hF0] at hF1; omega
    have hrest_le : #(rest.biUnion F) ≤ (s - 1) * k :=
      card_biUnion_le.trans (le_of_eq ((sum_congr rfl fun i _ ↦ hsz i (hF i)).trans
        (by rw [sum_const, hrest_card, smul_eq_mul])))
    have hmul : (s - 1) * k + k = s * k := by zify [show 1 ≤ s by omega]; ring
    have htot_lt : #(univ.biUnion F) < n := by
      have hle_u : #(univ.biUnion F) ≤ #(F 0 ∪ F 1) + #(rest.biUnion F) := by
        rw [huniv, biUnion_insert, biUnion_insert, ← union_assoc]; exact card_union_le _ _
      have hk_ge : c + 1 ≤ 2 * k := by dsimp only [k]; omega
      have hn_eq : n = s * k + ℓ := rfl; have hk_eq : k = ℓ + c := rfl; omega
    have hne_univ : univ.biUnion F ≠ univ := fun heq ↦ by
      have hcard : #(univ.biUnion F) = n := by simp [heq, n, k]
      omega
    obtain ⟨x, hx⟩ : ∃ x : Fin n, x ∉ univ.biUnion F := by
      by_contra! hall; exact hne_univ (eq_univ_of_forall hall)
    exact ⟨x, fun i hxi ↦ hx (mem_biUnion.mpr ⟨i, mem_univ i, hxi⟩)⟩
  let bad : Finset (Finset (Fin n)) :=
    {A ∈ (univ : Finset (Fin n)).powersetCard k | #(A ∩ S) ≤ c}
  have hbad_eq : bad = (range (c + 1)).biUnion fun i ↦
      {A ∈ (univ : Finset (Fin n)).powersetCard k | #(A ∩ S) = i} := by
    ext A; simp only [bad, mem_filter, mem_biUnion, mem_range]
    exact ⟨fun ⟨hAp, hle⟩ ↦ ⟨#(A ∩ S), Nat.lt_succ_of_le hle, hAp, rfl⟩,
      fun ⟨i, hi, hAp, h⟩ ↦ ⟨hAp, h ▸ Nat.lt_succ_iff.mp hi⟩⟩
  have hbad_disj : Set.PairwiseDisjoint (range (c + 1) : Set ℕ) fun i ↦
      {A ∈ (univ : Finset (Fin n)).powersetCard k | #(A ∩ S) = i} := by
    intro i _ j _ hij; rw [Function.onFun, Finset.disjoint_left]; intro A hAi hAj
    exact hij ((mem_filter.mp hAi).2.symm.trans (mem_filter.mp hAj).2)
  have hbad_card : #bad = ∑ i ∈ range (c + 1), k.choose i * (n - k).choose (k - i) := by
    rw [hbad_eq, card_biUnion hbad_disj]
    refine sum_congr rfl fun i hi ↦ card_filter_inter_eq_of_le hkn ?_
    have := mem_range.mp hi; dsimp only [k]; omega
  have hpow_card : #((univ : Finset (Fin n)).powersetCard k) = n.choose k := by
    rw [card_powersetCard, card_univ, Fintype.card_fin]
  have hbad_le : #bad ≤ n.choose k := (card_le_card (filter_subset _ _)).trans_eq hpow_card
  have hsplit1 : #(exampFamily s ℓ c 1) + #bad = n.choose k := by
    have hpart := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)).powersetCard k)
      fun A ↦ c + 1 ≤ #(A ∩ S)
    have hcomp : {A ∈ (univ : Finset (Fin n)).powersetCard k | ¬ (c + 1 ≤ #(A ∩ S))} = bad := by
      ext A; simp only [bad, mem_filter, not_le, Nat.lt_succ_iff]
    rw [hcomp, hpow_card] at hpart; rw [exampFamily_one (by omega) ℓ c]; exact hpart
  have hrest_sum : ∑ i ∈ rest, #(exampFamily s ℓ c i) = (s - 1) * n.choose k := by
    have hcon : ∀ i ∈ rest, #(exampFamily s ℓ c i) = n.choose k := fun i hi ↦ by
      have hi0 : i ≠ 0 := (mem_erase.mp (mem_of_mem_erase hi)).1
      have hi1 : i ≠ 1 := (mem_erase.mp hi).1
      have hi2 : 2 ≤ i.val := by
        have hv0 : i.val ≠ 0 := fun h ↦ hi0 (Fin.ext h)
        have hv1 : i.val ≠ 1 := fun h ↦ hi1 (Fin.ext (by
          rw [h]; exact (Nat.mod_eq_of_lt (by omega : 1 < s + 1)).symm))
        omega
      rw [exampFamily_of_two_le hi2, card_powersetCard, card_univ, Fintype.card_fin]
    rw [sum_congr rfl hcon, sum_const, hrest_card, smul_eq_mul]
  refine ⟨hne, hsz, hcu, ?_⟩
  have huniv_split : ∑ i : Fin (s + 1), #(exampFamily s ℓ c i) =
      #(exampFamily s ℓ c 0) + #(exampFamily s ℓ c 1) + ∑ i ∈ rest, #(exampFamily s ℓ c i) := by
    rw [huniv, sum_insert h0_not, sum_insert h1_not, add_assoc]
  rw [huniv_split, exampFamily_zero, card_singleton, hrest_sum]
  have hmul_s : n.choose k + (s - 1) * n.choose k = s * n.choose k := by
    zify [show 1 ≤ s by omega]; ring
  omega

private lemma choose_div_choose_eq_prod_mul_prod {s ℓ c i : ℕ} (hs : 2 ≤ s) (hℓ : 1 ≤ ℓ)
    (hic : i ≤ c) :
    let k := ℓ + c
    let n := s * k + ℓ
    ((n - k).choose (k - i) : ℝ) / (n.choose k : ℝ) =
      (∏ m ∈ range (k - i), ((n - k - m : ℕ) : ℝ) / ((n - m : ℕ) : ℝ)) *
        (∏ j ∈ range i, ((k - j : ℕ) : ℝ) / ((n - k + 1 + j : ℕ) : ℝ)) := by
  intro k n
  have h2kn : 2 * k ≤ n := by dsimp only [n, k]; nlinarith
  have hkn : k ≤ n := by omega
  have hik : i ≤ k := by dsimp only [k]; omega
  have h1 : (n.choose k : ℝ) = (∏ m ∈ range k, ((n - m : ℕ) : ℝ)) / (k.factorial : ℝ) := by
    have hnat : n.choose k * k ! = n.descFactorial k := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_comm]
    rw [Nat.descFactorial_eq_prod_range] at hnat
    exact eq_div_of_mul_eq (by positivity) (by exact_mod_cast hnat)
  have h2 : ((n - k).choose (k - i) : ℝ) =
      (∏ m ∈ range (k - i), ((n - k - m : ℕ) : ℝ)) / ((k - i).factorial : ℝ) := by
    have hnat : (n - k).choose (k - i) * (k - i)! = (n - k).descFactorial (k - i) := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_comm]
    rw [Nat.descFactorial_eq_prod_range] at hnat
    exact eq_div_of_mul_eq (by positivity) (by exact_mod_cast hnat)
  have hfac_split : (k.factorial : ℝ) =
      ((k - i).factorial : ℝ) * ∏ j ∈ range i, ((k - j : ℕ) : ℝ) := by
    have hnat : k ! = (k - i)! * k.descFactorial i := (Nat.factorial_mul_descFactorial hik).symm
    rw [Nat.descFactorial_eq_prod_range] at hnat; exact_mod_cast hnat
  have hden_split : (∏ m ∈ range k, ((n - m : ℕ) : ℝ)) =
      (∏ m ∈ range (k - i), ((n - m : ℕ) : ℝ)) *
        (∏ j ∈ range i, ((n - k + 1 + j : ℕ) : ℝ)) := by
    rw [← prod_range_mul_prod_Ico (fun m ↦ ((n - m : ℕ) : ℝ)) (by omega : k - i ≤ k)]
    congr 1
    refine prod_bij (fun m _ ↦ k - 1 - m) (fun m hm ↦ ?_) (fun m₁ hm₁ m₂ hm₂ heq ↦ ?_)
      (fun j hj ↦ ?_) (fun m hm ↦ ?_)
    · rw [mem_Ico] at hm; rw [mem_range]; omega
    · rw [mem_Ico] at hm₁ hm₂; omega
    · rw [mem_range] at hj; exact ⟨k - 1 - j, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · rw [mem_Ico] at hm; congr 1; omega
  have hden1_ne : (∏ m ∈ range (k - i), ((n - m : ℕ) : ℝ)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun m hm ↦ by
      have hmn : m < n := (mem_range.mp hm).trans_le (by omega)
      exact_mod_cast (by omega : n - m ≠ 0)
  have hden2_ne : (∏ j ∈ range i, ((n - k + 1 + j : ℕ) : ℝ)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j _ ↦ by exact_mod_cast (by omega : n - k + 1 + j ≠ 0)
  have hki_ne : ((k - i).factorial : ℝ) ≠ 0 := by positivity
  rw [prod_div_distrib, prod_div_distrib, h2, h1, hfac_split, hden_split]
  field_simp

private lemma exampFamily_choose_ratio_le {s ℓ c : ℕ} (hs : 2 ≤ s) (hℓ : 1 ≤ ℓ)
    (hsk_le : (s + 1) * (ℓ + c) ≤ s * (s * (ℓ + c) + ℓ - (ℓ + c))) :
    let k := ℓ + c
    let n := s * k + ℓ
    ∀ i ∈ range (c + 1), ((n - k).choose (k - i) : ℝ) / (n.choose k : ℝ) ≤
      ((s : ℝ) / ((s : ℝ) + 1)) ^ k := by
  intro k n i hi
  have h2kn : 2 * k ≤ n := by dsimp only [n, k]; nlinarith
  have hkn : k ≤ n := by omega
  have hs1_pos : (0 : ℝ) < (s : ℝ) + 1 := by positivity
  have hic : i ≤ c := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hik : i ≤ k := by dsimp only [k]; omega
  rw [choose_div_choose_eq_prod_mul_prod hs hℓ hic]
  have hfac1 : ∀ m ∈ range (k - i),
      ((n - k - m : ℕ) : ℝ) / ((n - m : ℕ) : ℝ) ≤ (s : ℝ) / ((s : ℝ) + 1) := fun m hm ↦ by
    have hmk := mem_range.mp hm
    rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < n - m)) hs1_pos]
    have hid_nat : (n - k - m) * (s + 1) ≤ s * (n - m) := by
      zify [show m ≤ n - k by omega, show m ≤ n by omega, hkn]
      have hn_z : (n : ℤ) = (s : ℤ) * (k : ℤ) + (ℓ : ℤ) := rfl
      have hk_z : (k : ℤ) = (ℓ : ℤ) + (c : ℤ) := rfl
      nlinarith
    exact_mod_cast hid_nat
  have hfac2 : ∀ j ∈ range i,
      ((k - j : ℕ) : ℝ) / ((n - k + 1 + j : ℕ) : ℝ) ≤ (s : ℝ) / ((s : ℝ) + 1) := fun j _ ↦ by
    rw [div_le_div_iff₀ (by positivity) hs1_pos]
    exact_mod_cast (show (k - j) * (s + 1) ≤ s * (n - k + 1 + j) from by
      calc (k - j) * (s + 1) ≤ (s + 1) * k := by
            rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
        _ ≤ s * (n - k) := hsk_le
        _ ≤ s * (n - k + 1 + j) := Nat.mul_le_mul_left _ (by omega))
  have hp1 : ∏ m ∈ range (k - i), ((n - k - m : ℕ) : ℝ) / ((n - m : ℕ) : ℝ) ≤
      ((s : ℝ) / ((s : ℝ) + 1)) ^ (k - i) :=
    (prod_le_prod₀ (fun _ _ ↦ by positivity) hfac1).trans_eq (by rw [prod_const, card_range])
  have hp2 : ∏ j ∈ range i, ((k - j : ℕ) : ℝ) / ((n - k + 1 + j : ℕ) : ℝ) ≤
      ((s : ℝ) / ((s : ℝ) + 1)) ^ i :=
    (prod_le_prod₀ (fun _ _ ↦ by positivity) hfac2).trans_eq (by rw [prod_const, card_range])
  exact (mul_le_mul hp1 hp2 (by positivity) (by positivity)).trans_eq
    (by rw [← pow_add, Nat.sub_add_cancel hik])

private lemma exampFamily_pow_lt_inv {s ℓ c : ℕ} (hk : 3 ≤ ℓ + c) (hℓ : 1 ≤ ℓ)
    (hs_lt : (s : ℝ) < ((ℓ + c : ℕ) : ℝ) / (((c : ℝ) + 2) * Real.log ((ℓ + c : ℕ) : ℝ)) - 1) :
    let k := ℓ + c
    let n := s * k + ℓ
    ((s : ℝ) / ((s : ℝ) + 1)) ^ k < 1 / (((c : ℝ) + 2) * (n : ℝ) * (k : ℝ) ^ c) := by
  intro k n
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hlog_gt1 : 1 < Real.log (k : ℝ) :=
    (Real.lt_log_iff_exp_lt hk_pos).mpr (Real.exp_one_lt_three.trans_le (by exact_mod_cast hk))
  have hc2_pos : (0 : ℝ) < (c : ℝ) + 2 := by positivity
  have hs1_pos : (0 : ℝ) < (s : ℝ) + 1 := by positivity
  have hprod_lt_k : ((s : ℝ) + 1) * (((c : ℝ) + 2) * Real.log (k : ℝ)) < (k : ℝ) :=
    (lt_div_iff₀ (mul_pos hc2_pos (by linarith))).mp (by linarith)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by dsimp only [n, k]; omega : 0 < n)
  have hbase_lt : (s : ℝ) / ((s : ℝ) + 1) < Real.exp (-(1 / ((s : ℝ) + 1))) := by
    have hexp := Real.add_one_lt_exp (neg_ne_zero.mpr (by positivity : 1 / ((s : ℝ) + 1) ≠ 0))
    rwa [show -(1 / ((s : ℝ) + 1)) + 1 = (s : ℝ) / ((s : ℝ) + 1) by field_simp; ring] at hexp
  have hpow1 : ((s : ℝ) / ((s : ℝ) + 1)) ^ k < Real.exp (-((k : ℝ) / ((s : ℝ) + 1))) := by
    have h := pow_lt_pow_left₀ hbase_lt (by positivity) (show k ≠ 0 by dsimp only [k]; omega)
    rwa [← Real.exp_nat_mul, show (k : ℝ) * -(1 / ((s : ℝ) + 1)) =
      -((k : ℝ) / ((s : ℝ) + 1)) by ring] at h
  have hexp_lt : Real.exp (-((k : ℝ) / ((s : ℝ) + 1))) < 1 / (k : ℝ) ^ (c + 2) := by
    have h := Real.exp_lt_exp.mpr (neg_lt_neg ((lt_div_iff₀ hs1_pos).mpr (by linarith) :
      ((c : ℝ) + 2) * Real.log (k : ℝ) < (k : ℝ) / ((s : ℝ) + 1)))
    conv_rhs at h =>
      rw [Real.exp_neg, show ((c : ℝ) + 2) * Real.log (k : ℝ) = ((c + 2 : ℕ) : ℝ) *
        Real.log (k : ℝ) by push_cast; ring, Real.exp_nat_mul, Real.exp_log hk_pos, ← one_div]
    exact h
  have hcs1_lt : ((c : ℝ) + 2) * ((s : ℝ) + 1) < (k : ℝ) := by
    have hmul : ((c : ℝ) + 2) * 1 < ((c : ℝ) + 2) * Real.log (k : ℝ) :=
      mul_lt_mul_of_pos_left hlog_gt1 hc2_pos
    exact (by nlinarith : ((c : ℝ) + 2) * ((s : ℝ) + 1) <
      ((s : ℝ) + 1) * (((c : ℝ) + 2) * Real.log (k : ℝ))).trans hprod_lt_k
  have hn_le : (n : ℝ) ≤ ((s : ℝ) + 1) * (k : ℝ) := by
    exact_mod_cast (by dsimp only [n, k]; nlinarith : n ≤ (s + 1) * k)
  have hcn_lt : ((c : ℝ) + 2) * (n : ℝ) < (k : ℝ) ^ 2 := by
    calc ((c : ℝ) + 2) * (n : ℝ) ≤ (((c : ℝ) + 2) * ((s : ℝ) + 1)) * (k : ℝ) := by
          nlinarith [mul_le_mul_of_nonneg_left hn_le hc2_pos.le]
      _ < (k : ℝ) * (k : ℝ) := mul_lt_mul_of_pos_right hcs1_lt hk_pos
      _ = (k : ℝ) ^ 2 := (sq _).symm
  have hden_lt : ((c : ℝ) + 2) * (n : ℝ) * (k : ℝ) ^ c < (k : ℝ) ^ (c + 2) :=
    (mul_lt_mul_of_pos_right hcn_lt (pow_pos hk_pos c)).trans_eq (by rw [add_comm, pow_add])
  exact hpow1.trans (hexp_lt.trans (one_div_lt_one_div_of_lt (by positivity) hden_lt))

private lemma exampFamily_bad_sum_lt {s k n c : ℕ} (hck : c ≤ k) (hk_pos : 0 < k) (hkn : k ≤ n)
    (hc : 1 ≤ c)
    (hratio_le : ∀ i ∈ range (c + 1),
      ((n - k).choose (k - i) : ℝ) / (n.choose k : ℝ) ≤ ((s : ℝ) / ((s : ℝ) + 1)) ^ k)
    (hpow_lt : ((s : ℝ) / ((s : ℝ) + 1)) ^ k <
      1 / (((c : ℝ) + 2) * (n : ℝ) * (k : ℝ) ^ c)) :
    (∑ i ∈ range (c + 1), (k.choose i * (n - k).choose (k - i) : ℝ)) <
      ((c : ℝ) / (n : ℝ)) * (n.choose k : ℝ) := by
  have hk_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hk_pos.trans_le hkn
  have hch_nk_pos : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
  have hsum_choose_le : ∑ i ∈ range (c + 1), k.choose i ≤ (c + 1) * k ^ c := by
    calc ∑ i ∈ range (c + 1), k.choose i ≤ ∑ _i ∈ range (c + 1), k ^ c :=
          sum_le_sum fun i hi ↦ by
            have hd := Nat.descFactorial_le_pow k i
            rw [Nat.descFactorial_eq_factorial_mul_choose] at hd
            exact ((Nat.le_mul_of_pos_left _ (Nat.factorial_pos i)).trans hd).trans
              (Nat.pow_le_pow_right hk_pos (Nat.lt_succ_iff.mp (mem_range.mp hi)))
      _ = (c + 1) * k ^ c := by simp
  have hle1 : (∑ i ∈ range (c + 1), (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ)) ≤
      (∑ i ∈ range (c + 1), (k.choose i : ℝ)) *
        (((s : ℝ) / ((s : ℝ) + 1)) ^ k * (n.choose k : ℝ)) := by
    rw [sum_mul]; exact sum_le_sum fun i hi ↦
      mul_le_mul_of_nonneg_left ((div_le_iff₀ hch_nk_pos).mp (hratio_le i hi)) (Nat.cast_nonneg _)
  have hsum_pos : 0 < ∑ i ∈ range (c + 1), (k.choose i : ℝ) := sum_pos (fun i hi ↦ by
    exact_mod_cast Nat.choose_pos (by have := mem_range.mp hi; omega)) ⟨0, by simp⟩
  have hlt2 : (∑ i ∈ range (c + 1), (k.choose i : ℝ)) *
        (((s : ℝ) / ((s : ℝ) + 1)) ^ k * (n.choose k : ℝ)) <
      (((c : ℝ) + 1) / (((c : ℝ) + 2) * (n : ℝ))) * (n.choose k : ℝ) := by
    have h1 := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hpow_lt hch_nk_pos) hsum_pos
    have h2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hsum_choose_le :
      (∑ i ∈ range (c + 1), (k.choose i : ℝ)) ≤ ((c : ℝ) + 1) * (k : ℝ) ^ c)
      (by positivity : 0 ≤ (1 / (((c : ℝ) + 2) * (n : ℝ) * (k : ℝ) ^ c)) * (n.choose k : ℝ))
    exact (h1.trans_le h2).trans_eq (by have : (k : ℝ) ^ c ≠ 0 := (pow_pos hk_r c).ne'; field_simp)
  have hc_cmp : ((c : ℝ) + 1) / (((c : ℝ) + 2) * (n : ℝ)) < (c : ℝ) / (n : ℝ) := by
    rw [div_lt_div_iff₀ (by positivity) hn_pos]
    have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    have hmul : (c : ℝ) + 1 < (c : ℝ) * ((c : ℝ) + 2) := by nlinarith
    nlinarith [mul_lt_mul_of_pos_right hmul hn_pos]
  simpa [Nat.cast_sum, Nat.cast_mul] using
    hle1.trans_lt (hlt2.trans (mul_lt_mul_of_pos_right hc_cmp hch_nk_pos))

/-- For `3 ≤ ℓ + c`, `1 ≤ ℓ`, `1 ≤ c`, `2 ≤ s`, and
`(s : ℝ) < ((ℓ + c : ℕ) : ℝ) / (((c : ℝ) + 2) * Real.log ((ℓ + c : ℕ) : ℝ)) - 1`,
`exampFamily s ℓ c` strictly exceeds the extremal benchmark `(s + 1) * (n - 1).choose k`. -/
theorem exampFamily_sum_gt {s ℓ c : ℕ} (hk : 3 ≤ ℓ + c) (hℓ : 1 ≤ ℓ) (hc : 1 ≤ c)
    (hs : 2 ≤ s)
    (hs_lt : (s : ℝ) < ((ℓ + c : ℕ) : ℝ) / (((c : ℝ) + 2) * Real.log ((ℓ + c : ℕ) : ℝ)) - 1) :
    let k := ℓ + c
    let n := s * k + ℓ
    ((s + 1) * (n - 1).choose k : ℝ) < (∑ i, #(exampFamily s ℓ c i) : ℝ) := by
  intro k n
  have hex_sum : ∑ i, #(exampFamily s ℓ c i) =
      1 + s * n.choose k - ∑ i ∈ range (c + 1), k.choose i * (n - k).choose (k - i) :=
    (exampFamily_props hs hℓ hc).2.2.2
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hlog_gt1 : 1 < Real.log (k : ℝ) :=
    (Real.lt_log_iff_exp_lt hk_pos).mpr (Real.exp_one_lt_three.trans_le (by exact_mod_cast hk))
  have hc2_pos : (0 : ℝ) < (c : ℝ) + 2 := by positivity
  have hprod_lt_k : ((s : ℝ) + 1) * (((c : ℝ) + 2) * Real.log (k : ℝ)) < (k : ℝ) :=
    (lt_div_iff₀ (mul_pos hc2_pos (by linarith))).mp (by linarith)
  have hkn : k ≤ n := by dsimp only [n, k]; nlinarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hch_nk_pos : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
  have hsk_le : (s + 1) * k ≤ s * (n - k) := by
    have hnk : n - k = (s - 1) * k + ℓ := by
      have hmul : (s - 1) * k + k = s * k := by zify [show 1 ≤ s by omega]; ring
      have hn_eq : n = s * k + ℓ := rfl; omega
    rw [hnk]
    rcases eq_or_lt_of_le hs with rfl | hs3
    · have h3c2 : 3 * (c + 2) < k := by
        have hmul : ((c : ℝ) + 2) * 1 < ((c : ℝ) + 2) * Real.log (k : ℝ) :=
          mul_lt_mul_of_pos_left hlog_gt1 hc2_pos
        have h3 : (3 : ℝ) * (((c : ℝ) + 2) * 1) < (3 : ℝ) * (((c : ℝ) + 2) * Real.log (k : ℝ)) :=
          mul_lt_mul_of_pos_left hmul (by norm_num)
        norm_num at hprod_lt_k
        exact_mod_cast (by linarith : 3 * ((c : ℝ) + 2) < (k : ℝ))
      dsimp only [k] at h3c2 ⊢; omega
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 3 ≤ s)
      have hs_sq : 3 + t + 1 ≤ (3 + t) * (3 + t - 1) := by
        rw [show 3 + t - 1 = 2 + t by omega]; nlinarith
      exact (Nat.mul_le_mul_right k hs_sq).trans
        (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  have hratio_le := exampFamily_choose_ratio_le hs hℓ hsk_le
  have hpow_lt := exampFamily_pow_lt_inv hk hℓ hs_lt
  have hbad_sum_lt := exampFamily_bad_sum_lt (by dsimp only [k]; omega)
    (by dsimp only [k]; omega) hkn hc hratio_le hpow_lt
  have hbad_le_sn :
      ∑ i ∈ range (c + 1), k.choose i * (n - k).choose (k - i) ≤ 1 + s * n.choose k := by
    have hc_n : (c : ℝ) / (n : ℝ) ≤ (s : ℝ) :=
      ((div_le_one hn_pos).mpr (by exact_mod_cast (by dsimp only [n, k]; nlinarith : c ≤ n))).trans
        (by exact_mod_cast (by omega : 1 ≤ s))
    have hnat : ∑ i ∈ range (c + 1), k.choose i * (n - k).choose (k - i) < s * n.choose k := by
      exact_mod_cast hbad_sum_lt.trans_le (mul_le_mul_of_nonneg_right hc_n hch_nk_pos.le)
    omega
  have hsum_cast : (∑ i, #(exampFamily s ℓ c i) : ℝ) =
      1 + (s : ℝ) * (n.choose k : ℝ) -
        ∑ i ∈ range (c + 1), (k.choose i * (n - k).choose (k - i) : ℝ) := by
    rw [← Nat.cast_sum, hex_sum, Nat.cast_sub hbad_le_sn]; push_cast; rfl
  have hlhs_eq : ((s + 1) * (n - 1).choose k : ℝ) =
      ((s : ℝ) - (c : ℝ) / (n : ℝ)) * (n.choose k : ℝ) := by
    have hreal := choose_sub_one_mul_real_eq (k := k) (by omega : 1 ≤ n) hkn
    have hid : ((s : ℝ) + 1) * ((n : ℝ) - (k : ℝ)) = (s : ℝ) * (n : ℝ) - (c : ℝ) := by
      have hn_eq : (n : ℝ) = (s : ℝ) * (k : ℝ) + (ℓ : ℝ) := by exact_mod_cast (rfl : n = s * k + ℓ)
      have hk_eq : (k : ℝ) = (ℓ : ℝ) + (c : ℝ) := by exact_mod_cast (rfl : k = ℓ + c)
      rw [hn_eq, hk_eq]; ring
    apply mul_right_cancel₀ hn_pos.ne'
    rw [mul_assoc, hreal, mul_comm (n.choose k : ℝ), ← mul_assoc, hid]; field_simp
  rw [hsum_cast, hlhs_eq]; linarith

end SmallSExample

/-! ### 3. Section 2 shadow level link -/

section ShadowLevel

/-- Characterization of the `(k - ℓ)`-th iterated lower shadow of a `k`-uniform family `ℱ`
(`ℓ ≤ k`) as the level-`ℓ` shadow `σ_ℓ(ℱ) = {B | #B = ℓ ∧ ∃ A ∈ ℱ, B ⊆ A}`. -/
theorem mem_shadow_iterate_iff_exists_subset_card {α : Type*} [DecidableEq α] {k ℓ : ℕ}
    (hℓk : ℓ ≤ k) {ℱ : Finset (Finset α)} (hsz : (ℱ : Set (Finset α)).Sized k)
    {B : Finset α} :
    B ∈ (∂)^[k - ℓ] ℱ ↔ #B = ℓ ∧ ∃ A ∈ ℱ, B ⊆ A := by
  rw [mem_shadow_iterate_iff_exists_mem_card_add]
  constructor
  · rintro ⟨A, hA, hBA, hcard⟩; have hAk := hsz hA; exact ⟨by omega, A, hA, hBA⟩
  · rintro ⟨hBℓ, A, hA, hBA⟩; have hAk := hsz hA; exact ⟨A, hA, hBA, by omega⟩

end ShadowLevel

/-! ### 4. Section 3 claims: nested shifting and lower bound on `𝒢 0` -/

section SectionThreeClaims

private lemma exists_greedy_inj_of_le_card {β : Type*} :
    ∀ (m : ℕ) (U : Fin m → Finset β), (∀ t : Fin m, t.val + 1 ≤ #(U t)) →
      ∃ g : Fin m → β, Function.Injective g ∧ ∀ t : Fin m, g t ∈ U t
  | 0, _, _ => ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | m + 1, U, hU => by
    classical
    obtain ⟨g, hg_inj, hg_mem⟩ :=
      exists_greedy_inj_of_le_card m (fun t : Fin m ↦ U t.castSucc) fun t ↦ by
        simpa using hU t.castSucc
    let used : Finset β := (univ : Finset (Fin m)).image g
    have hused_card : #used ≤ m := card_image_le.trans_eq (by simp)
    have hlast_gt : #used < #(U (Fin.last m)) := by
      have hlast := hU (Fin.last m); simp only [Fin.val_last] at hlast; omega
    obtain ⟨b, hbU, hb_not⟩ := exists_mem_notMem_of_card_lt_card hlast_gt
    refine ⟨Fin.snoc g b, ?_, ?_⟩
    · intro x y hxy
      induction x using Fin.lastCases with
      | last =>
        induction y using Fin.lastCases with
        | last => rfl
        | cast y' =>
          simp only [Fin.snoc_last, Fin.snoc_castSucc] at hxy
          exact (hb_not (hxy ▸ mem_image_of_mem g (mem_univ y'))).elim
      | cast x' =>
        induction y using Fin.lastCases with
        | last =>
          simp only [Fin.snoc_last, Fin.snoc_castSucc] at hxy
          exact (hb_not (hxy.symm ▸ mem_image_of_mem g (mem_univ x'))).elim
        | cast y' =>
          simp only [Fin.snoc_castSucc] at hxy
          exact congrArg Fin.castSucc (hg_inj hxy)
    · intro t
      induction t using Fin.lastCases with
      | last => simpa using hbU
      | cast t' => simpa using hg_mem t'

private lemma card_filter_le_val_eq {s m : ℕ} (hm : m ≤ s + 1) :
    #{i : Fin (s + 1) | s + 1 - i.val ≤ m} = m := by
  rw [← card_range m]
  refine card_bij (fun (i : Fin (s + 1)) _ ↦ s - i.val) (fun i hi ↦ ?_)
    (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_) (fun t ht ↦ ?_)
  · simp only [mem_filter, mem_univ, true_and, card_range] at hi; rw [mem_range]; omega
  · simp only [mem_filter, mem_univ, true_and, card_range] at hi₁ hi₂; exact Fin.ext (by omega)
  · simp only [mem_range, card_range] at ht ⊢
    exact ⟨⟨s - t, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩

/-- **Shifted Nested Reduction**: any tuple of nonempty `k`-uniform
cross-union families `ℱ : Fin (s + 1) → Finset (Finset α)` on a finite type `α` admits a
monotone nested tuple `𝒢 : Fin (s + 1) → Finset (Finset α)` with `(𝒢 0).Nonempty`,
`k`-uniformity, `IsCrossUnion 𝒢`, identical total cardinality `∑ i, #(𝒢 i) = ∑ i, #(ℱ i)`, and
non-constancy whenever the original families do not all have the same cardinality. -/
theorem exists_nested_isCrossUnion_of_isCrossUnion {α : Type*} [Finite α]
    {s k : ℕ} {ℱ : Fin (s + 1) → Finset (Finset α)} (hne : ∀ i, (ℱ i).Nonempty)
    (hsz : ∀ i, (ℱ i : Set (Finset α)).Sized k) (hcu : IsCrossUnion ℱ) :
    ∃ 𝒢 : Fin (s + 1) → Finset (Finset α),
      (𝒢 0).Nonempty ∧ Monotone 𝒢 ∧ (∀ i, (𝒢 i : Set (Finset α)).Sized k) ∧
      IsCrossUnion 𝒢 ∧ ∑ i, #(𝒢 i) = ∑ i, #(ℱ i) ∧
      ((∃ i j, #(ℱ i) ≠ #(ℱ j)) → ∃ i j, 𝒢 i ≠ 𝒢 j) := by
  cases nonempty_fintype α
  classical
  let n := Fintype.card α
  let e : α ≃ Fin n := Fintype.equivFin α
  let ℱ₀ : Fin (s + 1) → Finset (Finset (Fin n)) :=
    fun i ↦ (ℱ i).image (Finset.map e.toEmbedding)
  have hℱ₀_cu : IsCrossUnion ℱ₀ := (isCrossUnion_image_equiv e).mpr hcu
  have hℱ₀_sz : ∀ i, (ℱ₀ i : Set (Finset (Fin n))).Sized k := fun i B hB ↦ by
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hB; rw [card_map]; exact hsz i hA
  have hℱ₀_card : ∀ i, #(ℱ₀ i) = #(ℱ i) := fun i ↦
    card_image_of_injective _ (map_injective e.toEmbedding)
  obtain ⟨ℱ', hlc', hcu', hcard', hsz'⟩ := exists_tuple_isLeftCompressed_of_isCrossUnion hℱ₀_cu
  have hℱ'_sz : ∀ i, (ℱ' i : Set (Finset (Fin n))).Sized k := fun i ↦ hsz' i k (hℱ₀_sz i)
  have hℱ'_card : ∀ i, #(ℱ' i) = #(ℱ i) := fun i ↦ (hcard' i).trans (hℱ₀_card i)
  have hℱ'_ne : ∀ i, (ℱ' i).Nonempty := fun i ↦
    card_pos.mp ((hℱ'_card i).symm ▸ card_pos.mpr (hne i))
  have hkn : k ≤ n := by obtain ⟨A₀, hA₀⟩ := hne 0; rw [← hsz 0 hA₀]; exact A₀.card_le_univ
  have hseg : ∀ i : Fin (s + 1), finInitialSegment n k ∈ ℱ' i := fun i ↦
    finInitialSegment_mem_of_isLeftCompressed hkn (hlc' i) (hℱ'_ne i) (hℱ'_sz i)
  let U : Finset (Finset (Fin n)) := univ.biUnion ℱ'
  let m : Finset (Fin n) → ℕ := fun A ↦ #{j : Fin (s + 1) | A ∈ ℱ' j}
  let 𝒢' : Fin (s + 1) → Finset (Finset (Fin n)) :=
    fun i ↦ U.filter fun A ↦ s + 1 - i.val ≤ m A
  have h𝒢'0 : (𝒢' 0).Nonempty := by
    refine ⟨finInitialSegment n k, mem_filter.mpr ⟨mem_biUnion.mpr ⟨0, mem_univ 0, hseg 0⟩, ?_⟩⟩
    have hfilt : univ.filter (fun j : Fin (s + 1) ↦ finInitialSegment n k ∈ ℱ' j) = univ :=
      filter_true_of_mem fun j _ ↦ hseg j
    simp only [m, hfilt, card_univ, Fintype.card_fin, Fin.val_zero, Nat.sub_zero, le_rfl]
  have h𝒢'_mono : Monotone 𝒢' := fun i₁ i₂ hi A hA ↦ by
    rw [mem_filter] at hA ⊢
    exact ⟨hA.1, (by omega : s + 1 - i₂.val ≤ s + 1 - i₁.val).trans hA.2⟩
  have h𝒢'_sz : ∀ i, (𝒢' i : Set (Finset (Fin n))).Sized k := fun i A hA ↦ by
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp (mem_filter.mp (mem_coe.mp hA)).1
    exact hℱ'_sz j hj
  have h𝒢'_cu : IsCrossUnion 𝒢' := fun F hF ↦ by
    let T : Fin (s + 1) → Finset (Fin (s + 1)) := fun t ↦
      univ.filter fun j : Fin (s + 1) ↦ F ⟨s - t.val, by omega⟩ ∈ ℱ' j
    have hT : ∀ t : Fin (s + 1), t.val + 1 ≤ #(T t) := fun t ↦ by
      have ht := (mem_filter.mp (hF ⟨s - t.val, by omega⟩)).2
      dsimp only at ht
      simpa [T, m, show s + 1 - (s - t.val) = t.val + 1 by omega] using ht
    obtain ⟨g, hg_inj, hg_mem⟩ := exists_greedy_inj_of_le_card (s + 1) T hT
    let eg := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, rfl⟩)
    let G : Fin (s + 1) → Finset (Fin n) := fun j ↦ F ⟨s - (eg.symm j).val, by omega⟩
    have hG : ∀ j, G j ∈ ℱ' j := fun j ↦ by
      have hm := (mem_filter.mp (hg_mem (eg.symm j))).2
      have hgj : g (eg.symm j) = j := eg.apply_symm_apply j
      simpa [G, hgj] using hm
    obtain ⟨x, hx⟩ := hcu' G hG
    refine ⟨x, fun i hxi ↦ ?_⟩
    let t : Fin (s + 1) := ⟨s - i.val, by omega⟩
    have hsymm : eg.symm (g t) = t := eg.symm_apply_apply t
    have hGi : G (g t) = F i := congrArg F (Fin.ext (by
      change s - (eg.symm (g t)).val = i.val
      rw [hsymm]; dsimp only [t]; omega))
    exact hx (g t) (hGi ▸ hxi)
  have h𝒢'_sum : ∑ i : Fin (s + 1), #(𝒢' i) = ∑ i : Fin (s + 1), #(ℱ i) := by
    have hm_le : ∀ A : Finset (Fin n), m A ≤ s + 1 := fun A ↦
      (card_filter_le _ _).trans_eq (by simp)
    have h1 : ∑ i : Fin (s + 1), #(𝒢' i) = ∑ A ∈ U, m A := by
      calc ∑ i : Fin (s + 1), #(𝒢' i)
          = ∑ i : Fin (s + 1), ∑ A ∈ U, (if s + 1 - i.val ≤ m A then 1 else 0) :=
            sum_congr rfl fun i _ ↦ by rw [← card_filter]
        _ = ∑ A ∈ U, ∑ i : Fin (s + 1), (if s + 1 - i.val ≤ m A then 1 else 0) := sum_comm
        _ = ∑ A ∈ U, #{i : Fin (s + 1) | s + 1 - i.val ≤ m A} :=
            sum_congr rfl fun A _ ↦ by rw [card_filter]
        _ = ∑ A ∈ U, m A := sum_congr rfl fun A _ ↦ card_filter_le_val_eq (hm_le A)
    have h2 : ∑ j : Fin (s + 1), #(ℱ' j) = ∑ A ∈ U, m A := by
      calc ∑ j : Fin (s + 1), #(ℱ' j)
          = ∑ j : Fin (s + 1), ∑ A ∈ U, (if A ∈ ℱ' j then 1 else 0) :=
            sum_congr rfl fun j _ ↦ by
              have hsub : ℱ' j ⊆ U := subset_biUnion_of_mem ℱ' (mem_univ j)
              rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr hsub]
        _ = ∑ A ∈ U, ∑ j : Fin (s + 1), (if A ∈ ℱ' j then 1 else 0) := sum_comm
        _ = ∑ A ∈ U, m A := sum_congr rfl fun A _ ↦ by simp only [m, card_filter]
    exact h1.trans (h2.symm.trans (sum_congr rfl fun j _ ↦ hℱ'_card j))
  have h𝒢'_neq : (∃ i j, #(ℱ i) ≠ #(ℱ j)) → ∃ i j, 𝒢' i ≠ 𝒢' j := by
    rintro ⟨i, j, hij⟩; by_contra! halleq
    have hallU : ∀ t : Fin (s + 1), ℱ' t = U := fun t ↦
      Subset.antisymm (subset_biUnion_of_mem ℱ' (mem_univ t)) fun A hAU ↦ by
        obtain ⟨r, _, hr⟩ := mem_biUnion.mp hAU
        have hm1 : 1 ≤ m A := card_pos.mpr ⟨r, mem_filter.mpr ⟨mem_univ r, hr⟩⟩
        have hA0 : A ∈ 𝒢' 0 := halleq 0 (Fin.last s) ▸ mem_filter.mpr ⟨hAU, by simpa using hm1⟩
        have hm_full : m A = s + 1 := le_antisymm ((card_filter_le _ _).trans_eq (by simp))
          (by simpa using (mem_filter.mp hA0).2)
        have hfilt : univ.filter (fun r : Fin (s + 1) ↦ A ∈ ℱ' r) = univ :=
          eq_univ_of_card _ (by simpa [m] using hm_full)
        have ht : t ∈ univ.filter (fun r : Fin (s + 1) ↦ A ∈ ℱ' r) := hfilt.symm ▸ mem_univ t
        exact (mem_filter.mp ht).2
    exact hij (by rw [← hℱ'_card i, ← hℱ'_card j, hallU i, hallU j])
  let 𝒢 : Fin (s + 1) → Finset (Finset α) :=
    fun i ↦ (𝒢' i).image (Finset.map e.symm.toEmbedding)
  refine ⟨𝒢, h𝒢'0.image _, fun i₁ i₂ hi ↦ image_subset_image (h𝒢'_mono hi), fun i A hA ↦ ?_,
    (isCrossUnion_image_equiv e.symm).mpr h𝒢'_cu, ?_, ?_⟩
  · obtain ⟨B, hB, rfl⟩ := mem_image.mp (mem_coe.mp hA); rw [card_map]; exact h𝒢'_sz i hB
  · have hcardG : ∀ i, #(𝒢 i) = #(𝒢' i) := fun i ↦
      card_image_of_injective _ (map_injective e.symm.toEmbedding)
    simpa only [hcardG] using h𝒢'_sum
  · rintro ⟨i, j, hij⟩; obtain ⟨u, v, huv⟩ := h𝒢'_neq ⟨i, j, hij⟩
    refine ⟨u, v, fun heq ↦ huv ?_⟩
    ext B
    have hmem : B.map e.symm.toEmbedding ∈ 𝒢 u ↔ B.map e.symm.toEmbedding ∈ 𝒢 v := by rw [heq]
    simpa only [𝒢, mem_image, (map_injective e.symm.toEmbedding).eq_iff, exists_eq_right]
      using hmem

/-- **Lower Bound on `𝒢 0`**: for `1 ≤ s`, `ℓ ≤ k`, `Fintype.card α = k * s + ℓ`, any
`k`-uniform cross-union tuple `𝒢` with `(𝒢 0).Nonempty` and
`((s : ℝ) + 1) * ((Fintype.card α - 1).choose k : ℝ) ≤ ∑ i, (#(𝒢 i) : ℝ)` satisfies
`((s : ℝ) + 1) * ((Fintype.card α - 1).choose k : ℝ) - (s : ℝ) * ((Fintype.card α).choose k : ℝ) +
((k * s).choose k : ℝ) ≤ (#(𝒢 0) : ℝ)`. -/
theorem lower_bound_card_zero_of_isCrossUnion {α : Type*} [Fintype α] {k s ℓ : ℕ}
    (hs : 1 ≤ s) (hℓk : ℓ ≤ k) (hn : Fintype.card α = k * s + ℓ)
    {𝒢 : Fin (s + 1) → Finset (Finset α)} (hne₀ : (𝒢 0).Nonempty)
    (hsz : ∀ i, (𝒢 i : Set (Finset α)).Sized k) (hcu : IsCrossUnion 𝒢)
    (hsum : ((s : ℝ) + 1) * ((Fintype.card α - 1).choose k : ℝ) ≤
      ∑ i : Fin (s + 1), (#(𝒢 i) : ℝ)) :
    ((s : ℝ) + 1) * ((Fintype.card α - 1).choose k : ℝ) -
        (s : ℝ) * ((Fintype.card α).choose k : ℝ) + ((k * s).choose k : ℝ) ≤
      (#(𝒢 0) : ℝ) := by
  classical
  let n := Fintype.card α
  obtain ⟨G₀, hG₀⟩ := hne₀
  have hG₀_card : #G₀ = k := hsz 0 hG₀
  have hkl_le : k - ℓ ≤ #G₀ := by rw [hG₀_card]; exact Nat.sub_le k ℓ
  obtain ⟨T, hTG₀, hTcard⟩ := exists_subset_card_eq hkl_le
  let X : Finset α := (univ \ G₀) ∪ T
  have hdisj : Disjoint (univ \ G₀) T := disjoint_sdiff_self_left.mono_right hTG₀
  have hXcard : #X = k * s := by
    have hdiff : #(univ \ G₀) = k * s + ℓ - k := by
      rw [card_sdiff_of_subset (subset_univ G₀), card_univ, hn, hG₀_card]
    have hk_le_ks : k ≤ k * s := Nat.le_mul_of_pos_right k hs
    rw [card_union_of_disjoint hdisj, hdiff, hTcard]; omega
  have hcov : G₀ ∪ X = univ := by
    ext x; simp only [X, mem_union, mem_sdiff, mem_univ, true_and, iff_true]; tauto
  let β := {x : α // x ∈ X}
  let emb : β ↪ α := Function.Embedding.subtype _
  have hβcard : Fintype.card β = k * s := (Fintype.card_coe X).trans hXcard
  let ℋ : Fin s → Finset (Finset β) := fun j ↦ univ.filter fun B : Finset β ↦ B.map emb ∈ 𝒢 j.succ
  have hℋ_sz : ∀ j : Fin s, (ℋ j : Set (Finset β)).Sized k := fun j B hB ↦ by
    simpa [card_map] using hsz j.succ (mem_filter.mp (mem_coe.mp hB)).2
  have hℋ_cu : IsCrossUnion ℋ := fun H hH ↦ by
    let F : Fin (s + 1) → Finset α := Fin.cons G₀ fun j ↦ (H j).map emb
    have hF : ∀ i : Fin (s + 1), F i ∈ 𝒢 i := fun i ↦ by
      induction i using Fin.induction with
      | zero => exact hG₀
      | succ j => exact (mem_filter.mp (hH j)).2
    obtain ⟨x, hx⟩ := hcu F hF
    have hxX : x ∈ X := (mem_union.mp (hcov ▸ mem_univ x)).resolve_left (hx 0)
    refine ⟨⟨x, hxX⟩, fun j hj ↦ hx j.succ ?_⟩
    simpa [F] using (mem_map.mpr ⟨⟨x, hxX⟩, hj, rfl⟩ : x ∈ (H j).map emb)
  have hsum_k : Fintype.card β ≤ ∑ _j : Fin s, k := by
    rw [hβcard, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  have hkat := sum_card_div_choose_le_of_isCrossUnion hsum_k hℋ_sz hℋ_cu
  rw [Fintype.card_fin, hβcard] at hkat
  have hks_pos : (0 : ℝ) < ((k * s).choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_mul_of_pos_right k hs)
  have hℋ_sum_le : ∑ j : Fin s, #(ℋ j) ≤ (s - 1) * (k * s).choose k := by
    rw [← sum_div] at hkat
    exact_mod_cast (div_le_iff₀ hks_pos).mp hkat
  have hℋ_card_eq : ∀ j : Fin s, #(ℋ j) = #(𝒢 j.succ ∩ X.powersetCard k) := fun j ↦
    card_nbij (fun B ↦ B.map emb)
      (fun B hB ↦ by
        have hB' := (mem_filter.mp (mem_coe.mp hB)).2
        refine mem_coe.mpr (mem_inter.mpr ⟨hB', mem_powersetCard.mpr ⟨fun x hx ↦ ?_, ?_⟩⟩)
        · obtain ⟨y, _, rfl⟩ := mem_map.mp hx; exact y.2
        · simpa [card_map] using hsz j.succ hB')
      (fun _ _ _ _ h ↦ map_injective emb h)
      (fun A hA ↦ by
        rw [mem_coe, mem_inter, mem_powersetCard] at hA
        let B : Finset β := univ.filter fun y : β ↦ y.1 ∈ A
        have hBmap : B.map emb = A := by
          ext x; simp only [B, mem_map, mem_filter, mem_univ, true_and]
          exact ⟨fun ⟨y, hyA, hyx⟩ ↦ hyx ▸ hyA, fun hxA ↦ ⟨⟨x, hA.2.1 hxA⟩, hxA, rfl⟩⟩
        exact ⟨B, mem_coe.mpr (mem_filter.mpr ⟨mem_univ B, hBmap ▸ hA.1⟩), hBmap⟩)
  have h𝒢_succ_le : ∀ j : Fin s, #(𝒢 j.succ) + (k * s).choose k ≤ #(ℋ j) + n.choose k := fun j ↦ by
    have hpart := card_inter_add_card_sdiff (𝒢 j.succ) (X.powersetCard k)
    have hdiff_sub : 𝒢 j.succ \ X.powersetCard k ⊆ univ.powersetCard k \ X.powersetCard k :=
      sdiff_subset_sdiff (fun A hA ↦ mem_powersetCard_univ.mpr (hsz j.succ hA)) Subset.rfl
    have hdiff_le : #(𝒢 j.succ \ X.powersetCard k) ≤ n.choose k - (k * s).choose k :=
      (card_le_card hdiff_sub).trans_eq (by
        rw [card_sdiff_of_subset (powersetCard_mono (subset_univ X)), card_powersetCard,
          card_powersetCard, card_univ, hXcard])
    have hks_le_n : (k * s).choose k ≤ n.choose k :=
      Nat.choose_le_choose k (by dsimp only [n]; rw [hn]; exact Nat.le_add_right _ _)
    rw [hℋ_card_eq j]; omega
  have hsum_succ : ∑ j : Fin s, #(𝒢 j.succ) + s * (k * s).choose k ≤
      (s - 1) * (k * s).choose k + s * n.choose k := by
    have h1 := sum_le_sum fun j (_ : j ∈ univ) ↦ h𝒢_succ_le j
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h1
    omega
  have hsum_succ_le : ∑ j : Fin s, #(𝒢 j.succ) ≤ s * n.choose k - (k * s).choose k := by
    have hmul : (s - 1) * (k * s).choose k + (k * s).choose k = s * (k * s).choose k := by
      zify [hs]; ring
    omega
  have hle_sub : (k * s).choose k ≤ s * n.choose k :=
    (Nat.choose_le_choose k (by dsimp only [n]; rw [hn]; exact Nat.le_add_right _ _)).trans
      (Nat.le_mul_of_pos_left _ hs)
  have hsum_succ_real : (∑ j : Fin s, (#(𝒢 j.succ) : ℝ)) ≤
      (s : ℝ) * (n.choose k : ℝ) - ((k * s).choose k : ℝ) := by
    have hcast : ((s * n.choose k - (k * s).choose k : ℕ) : ℝ) =
        (s : ℝ) * (n.choose k : ℝ) - ((k * s).choose k : ℝ) := by
      rw [Nat.cast_sub hle_sub, Nat.cast_mul]
    rw [← hcast]; exact_mod_cast hsum_succ_le
  have hsum_real_split : ∑ i : Fin (s + 1), (#(𝒢 i) : ℝ) =
      (#(𝒢 0) : ℝ) + ∑ j : Fin s, (#(𝒢 j.succ) : ℝ) := by exact_mod_cast Fin.sum_univ_succ _
  linarith

end SectionThreeClaims

/-! ### 5. Nested upper bound, equality rigidity, main theorem, and Frankl's conjecture -/

section MainTheorem

private lemma lt_two_mul_hcond_of_lower_bound {k ℓ n : ℕ} {x₀ : ℝ}
    (hℓ₁ : 1 ≤ ℓ) (hℓk : ℓ < k) (hkn : k < n) (hx₀_hi : x₀ ≤ (n : ℝ) - 1)
    (hx₀_lo : (1 - 1 / (k : ℝ)) * (n : ℝ) + 1 ≤ x₀) :
    Ring.choose x₀ ℓ / (n.choose ℓ : ℝ) ≤
      ((k : ℝ) / (ℓ : ℝ)) * (Ring.choose x₀ k / (n.choose k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have h1k_nonneg : 0 ≤ 1 - 1 / (k : ℝ) := by
    have : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ k)) hk_pos.le
    linarith
  have hx₀_k : (k : ℝ) ≤ x₀ := by
    have h1 : (1 - 1 / (k : ℝ)) * (k : ℝ) + 1 ≤ (1 - 1 / (k : ℝ)) * (n : ℝ) + 1 :=
      add_le_add_left (mul_le_mul_of_nonneg_left (by exact_mod_cast hkn.le) h1k_nonneg) 1
    have hkeq : (1 - 1 / (k : ℝ)) * (k : ℝ) + 1 = (k : ℝ) := by field_simp; ring
    linarith
  have hch_x_ℓ_pos : 0 < Ring.choose x₀ ℓ := Ring.choose_real_pos_of_sub_one_lt hℓ₁
    ((by exact_mod_cast (by omega : ℓ - 1 < k) : ((ℓ - 1 : ℕ) : ℝ) < (k : ℝ)).trans_le hx₀_k)
  have hch_n_ℓ_pos : (0 : ℝ) < (n.choose ℓ : ℝ) := by
    exact_mod_cast Nat.choose_pos (hℓk.le.trans hkn.le)
  have hB_pos : 0 < Ring.choose x₀ ℓ / (n.choose ℓ : ℝ) := div_pos hch_x_ℓ_pos hch_n_ℓ_pos
  have hprod_x : Ring.choose x₀ k = Ring.choose x₀ ℓ *
      (((ℓ.factorial : ℝ) / (k.factorial : ℝ)) * ∏ i ∈ Ico ℓ k, (x₀ - (i : ℝ))) := by
    rw [Ring.choose_real_eq_prod x₀ k, Ring.choose_real_eq_prod x₀ ℓ,
      ← prod_range_mul_prod_Ico (fun i ↦ x₀ - (i : ℝ)) hℓk.le]
    have hℓf : (ℓ.factorial : ℝ) ≠ 0 := by positivity
    have hkf : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  have hprod_n : (n.choose k : ℝ) = (n.choose ℓ : ℝ) *
      (((ℓ.factorial : ℝ) / (k.factorial : ℝ)) * ∏ i ∈ Ico ℓ k, ((n : ℝ) - (i : ℝ))) := by
    rw [← Ring.choose_natCast, ← Ring.choose_natCast,
      Ring.choose_real_eq_prod (n : ℝ) k, Ring.choose_real_eq_prod (n : ℝ) ℓ,
      ← prod_range_mul_prod_Ico (fun i ↦ (n : ℝ) - (i : ℝ)) hℓk.le]
    have hℓf : (ℓ.factorial : ℝ) ≠ 0 := by positivity
    have hkf : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  have hprod_n_ne : ∏ i ∈ Ico ℓ k, ((n : ℝ) - (i : ℝ)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i hi ↦ by
      have hin : (i : ℝ) < (n : ℝ) := by exact_mod_cast ((mem_Ico.mp hi).2.trans hkn)
      linarith
  have hratio_eq :
      (Ring.choose x₀ k / (n.choose k : ℝ)) / (Ring.choose x₀ ℓ / (n.choose ℓ : ℝ)) =
        ∏ i ∈ Ico ℓ k, ((x₀ - (i : ℝ)) / ((n : ℝ) - (i : ℝ))) := by
    have hℓf : (ℓ.factorial : ℝ) ≠ 0 := by positivity
    have hkf : (k.factorial : ℝ) ≠ 0 := by positivity
    have hxℓ_ne : Ring.choose x₀ ℓ ≠ 0 := hch_x_ℓ_pos.ne'
    have hnℓ_ne : (n.choose ℓ : ℝ) ≠ 0 := hch_n_ℓ_pos.ne'
    rw [hprod_x, hprod_n, prod_div_distrib]; field_simp
  have hkn_r : (k : ℝ) < (n : ℝ) := by exact_mod_cast hkn
  have hbase_step : 1 - 1 / (k : ℝ) ≤ (x₀ - (k : ℝ)) / ((n : ℝ) - (k : ℝ)) := by
    rw [show 1 - 1 / (k : ℝ) = ((k : ℝ) - 1) / (k : ℝ) by field_simp,
      div_le_div_iff₀ hk_pos (by linarith)]
    have hmul : ((k : ℝ) - 1) * (n : ℝ) + (k : ℝ) ≤ (k : ℝ) * x₀ := by
      have h := mul_le_mul_of_nonneg_left hx₀_lo hk_pos.le
      have hid : (k : ℝ) * ((1 - 1 / (k : ℝ)) * (n : ℝ) + 1) =
          ((k : ℝ) - 1) * (n : ℝ) + (k : ℝ) := by field_simp
      linarith
    nlinarith
  have hfac_ge : ∀ i ∈ Ico ℓ k,
      1 - 1 / (k : ℝ) ≤ (x₀ - (i : ℝ)) / ((n : ℝ) - (i : ℝ)) := fun i hi ↦ by
    have hik : (i : ℝ) ≤ (k : ℝ) := by exact_mod_cast (mem_Ico.mp hi).2.le
    have hin : (i : ℝ) < (n : ℝ) := by exact_mod_cast ((mem_Ico.mp hi).2.trans hkn)
    have hstep : (x₀ - (k : ℝ)) / ((n : ℝ) - (k : ℝ)) ≤ (x₀ - (i : ℝ)) / ((n : ℝ) - (i : ℝ)) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith [mul_nonneg (by linarith : 0 ≤ (k : ℝ) - (i : ℝ))
        (by linarith : 0 ≤ (n : ℝ) - x₀)]
    exact hbase_step.trans hstep
  have hprod_ge : (1 - 1 / (k : ℝ)) ^ (k - ℓ) ≤
      (Ring.choose x₀ k / (n.choose k : ℝ)) / (Ring.choose x₀ ℓ / (n.choose ℓ : ℝ)) := by
    rw [hratio_eq]
    calc (1 - 1 / (k : ℝ)) ^ (k - ℓ) = ∏ _i ∈ Ico ℓ k, (1 - 1 / (k : ℝ)) := by
          rw [prod_const, Nat.card_Ico]
      _ ≤ ∏ i ∈ Ico ℓ k, ((x₀ - (i : ℝ)) / ((n : ℝ) - (i : ℝ))) :=
          prod_le_prod₀ (fun _ _ ↦ h1k_nonneg) hfac_ge
  have hbern : (ℓ : ℝ) / (k : ℝ) ≤ (1 - 1 / (k : ℝ)) ^ (k - ℓ) := by
    have hb := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -(1 / (k : ℝ))) (k - ℓ)
    have h1 : 1 + ((k - ℓ : ℕ) : ℝ) * -(1 / (k : ℝ)) = (ℓ : ℝ) / (k : ℝ) := by
      rw [Nat.cast_sub hℓk.le]; field_simp; ring
    rwa [h1, show 1 + -(1 / (k : ℝ)) = 1 - 1 / (k : ℝ) by ring] at hb
  have hratio_ge := (le_div_iff₀ hB_pos).mp (hbern.trans hprod_ge)
  have hmul := mul_le_mul_of_nonneg_left hratio_ge (div_nonneg hk_pos.le hℓ_pos.le)
  rwa [show ((k : ℝ) / (ℓ : ℝ)) * (((ℓ : ℝ) / (k : ℝ)) * (Ring.choose x₀ ℓ / (n.choose ℓ : ℝ))) =
    Ring.choose x₀ ℓ / (n.choose ℓ : ℝ) by field_simp] at hmul

private lemma monotone_isCrossUnion_hcond {s k ℓ n : ℕ} {x₀ : ℝ}
    (hℓ₁ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (hs : 4 * ℓ ≤ s) (hn : n = s * k + ℓ)
    (hx₀_k : (k : ℝ) ≤ x₀) (hx₀_hi : x₀ ≤ (n : ℝ) - 1)
    (hlower : ((s : ℝ) + 1) * ((n - 1).choose k : ℝ) - (s : ℝ) * (n.choose k : ℝ) +
      ((k * s).choose k : ℝ) ≤ Ring.choose x₀ k) :
    Ring.choose x₀ ℓ / (n.choose ℓ : ℝ) ≤
      ((k : ℝ) / (ℓ : ℝ)) * (Ring.choose x₀ k / (n.choose k : ℝ)) := by
  have hk₁ : 1 ≤ k := hℓ₁.trans hℓk
  have hkn : k < n := by rw [hn]; nlinarith
  have hch_nk_pos : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn.le
  have hch_nℓ_pos : (0 : ℝ) < (n.choose ℓ : ℝ) := by
    exact_mod_cast Nat.choose_pos (hℓk.trans hkn.le)
  have hx₀_sub1 : ((k - 1 : ℕ) : ℝ) ≤ x₀ :=
    (by exact_mod_cast Nat.sub_le k 1 : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ)).trans hx₀_k
  rcases eq_or_lt_of_le hℓk with hkℓ_eq | hℓk_lt
  · rw [← hkℓ_eq, div_self (by positivity), one_mul]
  · by_cases hk2ℓ : 2 * ℓ ≤ k
    · have hm := binom_margin_ge_div_of_two_mul_le hℓ₁ hk2ℓ hs
      dsimp only at hm; rw [show k * s + ℓ = n by rw [hn, mul_comm]] at hm
      have hright : 1 ≤ ((k : ℝ) / (ℓ : ℝ)) * (Ring.choose x₀ k / (n.choose k : ℝ)) := by
        have h2 := (le_div_iff₀ hch_nk_pos).mpr (hm.trans hlower)
        have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (k : ℝ) / (ℓ : ℝ))
        rwa [div_mul_div_cancel₀ (by positivity), div_self (by positivity)] at h3
      have hleft : Ring.choose x₀ ℓ / (n.choose ℓ : ℝ) ≤ 1 := by
        rw [div_le_one hch_nℓ_pos]
        have hn1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        have hmono_ℓ := (Ring.strictMonoOn_choose_real hℓ₁).monotoneOn
          (Set.mem_Ici.mpr ((by exact_mod_cast (by omega : ℓ - 1 ≤ k) :
            ((ℓ - 1 : ℕ) : ℝ) ≤ (k : ℝ)).trans hx₀_k))
          (Set.mem_Ici.mpr (by rw [← hn1_cast]; exact_mod_cast (by omega : ℓ - 1 ≤ n - 1)))
          hx₀_hi
        have hn_le : Ring.choose ((n : ℝ) - 1) ℓ ≤ (n.choose ℓ : ℝ) := by
          rw [← hn1_cast, Ring.choose_natCast]
          exact_mod_cast Nat.choose_le_choose ℓ (Nat.sub_le n 1)
        exact hmono_ℓ.trans hn_le
      exact hleft.trans hright
    · push Not at hk2ℓ
      have hm := binom_margin_ge_choose_of_lt_two_mul hℓ₁ hℓk hk2ℓ hs
      dsimp only at hm; rw [show k * s + ℓ = n by rw [hn, mul_comm]] at hm
      have hch_le := hm.trans hlower
      have hx₀_lo : (1 - 1 / (k : ℝ)) * (n : ℝ) + 1 ≤ x₀ := by
        have h1k_nonneg : 0 ≤ 1 - 1 / (k : ℝ) :=
          sub_nonneg.mpr (div_le_one_of_le₀ (by exact_mod_cast hk₁) (by positivity))
        have harg_lo : ((k - 1 : ℕ) : ℝ) ≤ (1 - 1 / (k : ℝ)) * (n : ℝ) + 1 := by
          have h1 : (1 - 1 / (k : ℝ)) * (k : ℝ) + 1 ≤ (1 - 1 / (k : ℝ)) * (n : ℝ) + 1 :=
            add_le_add_left (mul_le_mul_of_nonneg_left (by exact_mod_cast hkn.le) h1k_nonneg) 1
          have hkeq : (1 - 1 / (k : ℝ)) * (k : ℝ) + 1 = (k : ℝ) := by field_simp; ring
          linarith [(by exact_mod_cast Nat.sub_le k 1 : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ))]
        by_contra! hlt
        have hstrict := Ring.strictMonoOn_choose_real hk₁
          (Set.mem_Ici.mpr hx₀_sub1) (Set.mem_Ici.mpr harg_lo) hlt
        linarith
      exact lt_two_mul_hcond_of_lower_bound hℓ₁ hℓk_lt hkn hx₀_hi hx₀_lo

private lemma monotone_isCrossUnion_bound_and_eq_of_ge {α : Type*} [Fintype α] {s k ℓ : ℕ}
    (hℓ₁ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (hs : 4 * ℓ ≤ s) (hn : Fintype.card α = s * k + ℓ)
    {𝒢 : Fin (s + 1) → Finset (Finset α)} (hne₀ : (𝒢 0).Nonempty) (hmono : Monotone 𝒢)
    (hsz : ∀ i, (𝒢 i : Set (Finset α)).Sized k) (hcu : IsCrossUnion 𝒢)
    (hge : (s + 1) * (Fintype.card α - 1).choose k ≤ ∑ i, #(𝒢 i)) :
    ∑ i, #(𝒢 i) ≤ (s + 1) * (Fintype.card α - 1).choose k ∧
      (∑ i, #(𝒢 i) = (s + 1) * (Fintype.card α - 1).choose k →
        ∃ x₀ : ℝ, (k : ℝ) ≤ x₀ ∧ x₀ ≤ (Fintype.card α : ℝ) - 1 ∧
          Ring.choose x₀ k = (#(𝒢 0) : ℝ) ∧
          (ℓ = k ∨ (ℓ < k ∧ x₀ = (Fintype.card α : ℝ) - 1))) := by
  classical
  let n := Fintype.card α
  have hk₁ : 1 ≤ k := hℓ₁.trans hℓk
  have hkn : k < n := by dsimp only [n]; rw [hn]; nlinarith
  have hn_le_sk1 : Fintype.card α ≤ (s + 1) * k := by rw [hn]; nlinarith
  have h𝒢₀_le : #(𝒢 0) ≤ (n - 1).choose k :=
    card_le_choose_sub_one_of_isRWiseUnion hk₁ (by omega : 2 ≤ s + 1)
      hn_le_sk1 (hsz 0) (hcu.mono fun i ↦ hmono (Fin.zero_le i))
  obtain ⟨x₀, hx₀_sub1, hx₀_eq⟩ := Ring.exists_choose_real_eq hk₁ (Nat.cast_nonneg #(𝒢 0))
  have hx₀_k : (k : ℝ) ≤ x₀ := by
    by_contra! hlt
    have hstrict := Ring.strictMonoOn_choose_real hk₁ (Set.mem_Ici.mpr hx₀_sub1)
      (Set.mem_Ici.mpr (by exact_mod_cast Nat.sub_le k 1)) hlt
    dsimp only at hstrict
    rw [hx₀_eq, Ring.choose_natCast, Nat.choose_self, Nat.cast_one] at hstrict
    linarith [(by exact_mod_cast card_pos.mpr hne₀ : (1 : ℝ) ≤ (#(𝒢 0) : ℝ))]
  have hx₀_hi : x₀ ≤ (n : ℝ) - 1 := by
    have hn1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hn1_sub : ((k - 1 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : k - 1 ≤ n - 1)
    by_contra! hlt
    have hstrict := Ring.strictMonoOn_choose_real hk₁
      (Set.mem_Ici.mpr (hn1_cast ▸ hn1_sub)) (Set.mem_Ici.mpr hx₀_sub1) hlt
    dsimp only at hstrict
    rw [hx₀_eq, ← hn1_cast, Ring.choose_natCast] at hstrict
    linarith [(by exact_mod_cast h𝒢₀_le : (#(𝒢 0) : ℝ) ≤ ((n - 1).choose k : ℝ))]
  have hlov : Ring.choose x₀ ℓ ≤ (#((∂)^[k - ℓ] (𝒢 0)) : ℝ) := by
    have h := choose_sub_le_card_shadow_iterate (Nat.sub_le k ℓ) hx₀_k (hsz 0) hx₀_eq.le
    rwa [show k - (k - ℓ) = ℓ by omega] at h
  let kfun : Fin (s + 1) → ℕ := fun i ↦ if i = 0 then ℓ else k
  let ℋ : Fin (s + 1) → Finset (Finset α) := fun i ↦ if i = 0 then (∂)^[k - ℓ] (𝒢 0) else 𝒢 i
  have hℋ_sz : ∀ i, (ℋ i : Set (Finset α)).Sized (kfun i) := fun i ↦ by
    by_cases hi : i = 0
    · subst hi; simpa [ℋ, kfun, show k - (k - ℓ) = ℓ by omega] using
        (hsz 0).shadow_iterate (k := k - ℓ)
    · simpa [ℋ, kfun, hi] using hsz i
  have hsum_k : Fintype.card α ≤ ∑ i : Fin (s + 1), kfun i := by
    have hrest : ∑ j : Fin s, kfun j.succ = s * k := by
      rw [sum_congr rfl fun j _ ↦ show kfun j.succ = k by simp [kfun, Fin.succ_ne_zero j],
        sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    rw [Fin.sum_univ_succ, show kfun 0 = ℓ from rfl, hrest, add_comm]
    exact hn.le
  have hkat := sum_card_div_choose_le_of_isCrossUnion hsum_k hℋ_sz (hcu.shadow_head (k - ℓ))
  have hkat_split : (#((∂)^[k - ℓ] (𝒢 0)) : ℝ) / (n.choose ℓ : ℝ) +
      ∑ j : Fin s, (#(𝒢 j.succ) : ℝ) / (n.choose k : ℝ) ≤ (s : ℝ) := by
    rw [Fin.sum_univ_succ, Fintype.card_fin, Nat.add_sub_cancel] at hkat
    simpa [ℋ, kfun, Fin.succ_ne_zero] using hkat
  have hlower : ((s : ℝ) + 1) * ((n - 1).choose k : ℝ) - (s : ℝ) * (n.choose k : ℝ) +
      ((k * s).choose k : ℝ) ≤ Ring.choose x₀ k := by
    rw [hx₀_eq]
    exact lower_bound_card_zero_of_isCrossUnion (by omega : 1 ≤ s) hℓk
      (by rw [hn, mul_comm]) hne₀ hsz hcu (by exact_mod_cast hge)
  have hch_nk_pos : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn.le
  have hch_nℓ_pos : (0 : ℝ) < (n.choose ℓ : ℝ) := by
    exact_mod_cast Nat.choose_pos (hℓk.trans hkn.le)
  have hcond := monotone_isCrossUnion_hcond hℓ₁ hℓk hs hn hx₀_k hx₀_hi hlower
  have hdiff_le := choose_div_choose_add_le_choose_div_choose hℓ₁ hℓk hkn hx₀_k hx₀_hi hcond
  have hlov_div : Ring.choose x₀ ℓ / (n.choose ℓ : ℝ) ≤
      (#((∂)^[k - ℓ] (𝒢 0)) : ℝ) / (n.choose ℓ : ℝ) :=
    div_le_div_of_nonneg_right hlov hch_nℓ_pos.le
  have hsum_div_le : ∑ i : Fin (s + 1), (#(𝒢 i) : ℝ) / (n.choose k : ℝ) ≤
      (s : ℝ) - ((k : ℝ) - (ℓ : ℝ)) / (n : ℝ) := by
    rw [Fin.sum_univ_succ (fun i : Fin (s + 1) ↦ (#(𝒢 i) : ℝ) / (n.choose k : ℝ)), ← hx₀_eq]
    linarith
  have hid_rhs : ((s : ℝ) - ((k : ℝ) - (ℓ : ℝ)) / (n : ℝ)) * (n.choose k : ℝ) =
      ((s : ℝ) + 1) * ((n - 1).choose k : ℝ) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hreal := choose_sub_one_mul_real_eq (k := k) (by omega : 1 ≤ n) hkn.le
    have hid : (s : ℝ) * (n : ℝ) - ((k : ℝ) - (ℓ : ℝ)) = ((s : ℝ) + 1) * ((n : ℝ) - (k : ℝ)) := by
      rw [show (n : ℝ) = (s : ℝ) * (k : ℝ) + (ℓ : ℝ) by exact_mod_cast hn]; ring
    apply mul_right_cancel₀ hn_pos.ne'
    calc (((s : ℝ) - ((k : ℝ) - (ℓ : ℝ)) / (n : ℝ)) * (n.choose k : ℝ)) * (n : ℝ)
        = ((s : ℝ) * (n : ℝ) - ((k : ℝ) - (ℓ : ℝ))) * (n.choose k : ℝ) := by field_simp
      _ = (((s : ℝ) + 1) * ((n : ℝ) - (k : ℝ))) * (n.choose k : ℝ) := by rw [hid]
      _ = (((s : ℝ) + 1) * ((n - 1).choose k : ℝ)) * (n : ℝ) := by
          rw [mul_assoc, mul_comm _ (n.choose k : ℝ), ← hreal]; ring
  have hsum_real_le : (∑ i : Fin (s + 1), (#(𝒢 i) : ℝ)) ≤
      ((s : ℝ) + 1) * ((n - 1).choose k : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hsum_div_le hch_nk_pos.le
    rwa [← sum_div, div_mul_cancel₀ _ hch_nk_pos.ne', hid_rhs] at h1
  refine ⟨by exact_mod_cast hsum_real_le, fun heq ↦ ?_⟩
  have heq_real : (∑ i : Fin (s + 1), (#(𝒢 i) : ℝ)) =
      ((s : ℝ) + 1) * ((n - 1).choose k : ℝ) := by exact_mod_cast heq
  have heq_div : ∑ i : Fin (s + 1), (#(𝒢 i) : ℝ) / (n.choose k : ℝ) =
      (s : ℝ) - ((k : ℝ) - (ℓ : ℝ)) / (n : ℝ) := by
    rw [← sum_div, heq_real, ← hid_rhs, mul_div_cancel_right₀ _ hch_nk_pos.ne']
  have hdiff_eq : Ring.choose x₀ ℓ / (n.choose ℓ : ℝ) =
      Ring.choose x₀ k / (n.choose k : ℝ) + ((k : ℝ) - (ℓ : ℝ)) / (n : ℝ) := by
    rw [Fin.sum_univ_succ (fun i : Fin (s + 1) ↦ (#(𝒢 i) : ℝ) / (n.choose k : ℝ)),
      ← hx₀_eq] at heq_div
    linarith
  exact ⟨x₀, hx₀_k, hx₀_hi, hx₀_eq,
    (choose_div_choose_eq_iff hℓ₁ hℓk hkn hx₀_k hx₀_hi hcond).mp hdiff_eq⟩

/-- **Nested Upper Bound**: for `1 ≤ ℓ ≤ k`, `4 * ℓ ≤ s`, and `Fintype.card α = s * k + ℓ`, any
monotone nested tuple `𝒢` of `k`-uniform cross-union families with `(𝒢 0).Nonempty` obeys
`∑ i, #(𝒢 i) ≤ (s + 1) * (Fintype.card α - 1).choose k`. -/
theorem sum_card_le_of_monotone_isCrossUnion {α : Type*} [Fintype α] {s k ℓ : ℕ}
    (hℓ₁ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (hs : 4 * ℓ ≤ s) (hn : Fintype.card α = s * k + ℓ)
    {𝒢 : Fin (s + 1) → Finset (Finset α)} (hne₀ : (𝒢 0).Nonempty) (hmono : Monotone 𝒢)
    (hsz : ∀ i, (𝒢 i : Set (Finset α)).Sized k) (hcu : IsCrossUnion 𝒢) :
    ∑ i, #(𝒢 i) ≤ (s + 1) * (Fintype.card α - 1).choose k := by
  by_contra! hgt
  have hle := (monotone_isCrossUnion_bound_and_eq_of_ge hℓ₁ hℓk hs hn hne₀ hmono hsz hcu hgt.le).1
  omega

/-- **Nested Equality Characterization**: at equality
`∑ i, #(𝒢 i) = (s + 1) * (Fintype.card α - 1).choose k` for a monotone nested `k`-uniform
cross-union tuple `𝒢` (`1 ≤ ℓ ≤ k`, `4 * ℓ ≤ s`, `Fintype.card α = s * k + ℓ`), there exists
`x₀ ∈ [k, Fintype.card α - 1]` with `Ring.choose x₀ k = #(𝒢 0)` and either `ℓ = k` or
`ℓ < k ∧ x₀ = Fintype.card α - 1`. -/
theorem exists_choose_eq_of_monotone_isCrossUnion_sum_eq {α : Type*} [Fintype α] {s k ℓ : ℕ}
    (hℓ₁ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (hs : 4 * ℓ ≤ s) (hn : Fintype.card α = s * k + ℓ)
    {𝒢 : Fin (s + 1) → Finset (Finset α)} (hne₀ : (𝒢 0).Nonempty) (hmono : Monotone 𝒢)
    (hsz : ∀ i, (𝒢 i : Set (Finset α)).Sized k) (hcu : IsCrossUnion 𝒢)
    (heq : ∑ i, #(𝒢 i) = (s + 1) * (Fintype.card α - 1).choose k) :
    ∃ x₀ : ℝ, (k : ℝ) ≤ x₀ ∧ x₀ ≤ (Fintype.card α : ℝ) - 1 ∧
      Ring.choose x₀ k = (#(𝒢 0) : ℝ) ∧
      (ℓ = k ∨ (ℓ < k ∧ x₀ = (Fintype.card α : ℝ) - 1)) :=
  (monotone_isCrossUnion_bound_and_eq_of_ge hℓ₁ hℓk hs hn hne₀ hmono hsz hcu heq.ge).2 heq

private lemma false_of_sum_card_eq_of_exists_card_ne {α : Type*} [Fintype α]
    {s k ℓ : ℕ} (hℓ₁ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (hs : 4 * ℓ ≤ s)
    (hn : Fintype.card α = s * k + ℓ) {ℱ : Fin (s + 1) → Finset (Finset α)}
    (hne : ∀ i, (ℱ i).Nonempty) (hsz : ∀ i, (ℱ i : Set (Finset α)).Sized k)
    (hcu : IsCrossUnion ℱ) (heq : ∑ i, #(ℱ i) = (s + 1) * (Fintype.card α - 1).choose k)
    (hcard_ne : ∃ i j, #(ℱ i) ≠ #(ℱ j)) : False := by
  classical
  let n := Fintype.card α
  obtain ⟨𝒢, h𝒢₀, h𝒢_mono, h𝒢_sz, h𝒢_cu, h𝒢_sum, h𝒢_neq⟩ :=
    exists_nested_isCrossUnion_of_isCrossUnion hne hsz hcu
  obtain ⟨u, v, huv_ne⟩ := h𝒢_neq hcard_ne
  have h𝒢_sum_eq : ∑ i, #(𝒢 i) = (s + 1) * (n - 1).choose k := h𝒢_sum.trans heq
  obtain ⟨x₀, _, _, hx₀_eq, hcases⟩ :=
    exists_choose_eq_of_monotone_isCrossUnion_sum_eq hℓ₁ hℓk hs hn h𝒢₀ h𝒢_mono h𝒢_sz h𝒢_cu
      h𝒢_sum_eq
  rcases hcases with hℓk_eq | ⟨_, rfl⟩
  · have hn_sk : n = (s + 1) * k := by dsimp only [n]; rw [hn, hℓk_eq]; ring
    have hkn : k ≤ n := by rw [hn_sk]; exact Nat.le_mul_of_pos_left k (Nat.succ_pos s)
    have hch_pos : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      exact_mod_cast (by dsimp only [n]; rw [hn]; nlinarith : 0 < n)
    have hreal := choose_sub_one_mul_real_eq (k := k)
      (by dsimp only [n]; rw [hn]; nlinarith : 1 ≤ n) hkn
    have heq_kat : ∑ i : Fin (s + 1), (#(𝒢 i) : ℝ) / (n.choose k : ℝ) = (s : ℝ) := by
      rw [← sum_div, show (∑ i : Fin (s + 1), (#(𝒢 i) : ℝ)) =
        ((s : ℝ) + 1) * ((n - 1).choose k : ℝ) by exact_mod_cast h𝒢_sum_eq, div_eq_iff hch_pos.ne']
      apply mul_left_cancel₀ hn_pos.ne'
      have hn_real : (n : ℝ) = ((s : ℝ) + 1) * (k : ℝ) := by exact_mod_cast hn_sk
      calc (n : ℝ) * (((s : ℝ) + 1) * ((n - 1).choose k : ℝ))
          = ((s : ℝ) + 1) * (((n - 1).choose k : ℝ) * (n : ℝ)) := by ring
        _ = ((s : ℝ) + 1) * ((n.choose k : ℝ) * ((n : ℝ) - (k : ℝ))) := by rw [hreal]
        _ = (n : ℝ) * ((s : ℝ) * (n.choose k : ℝ)) := by rw [hn_real]; ring
    have hall := eq_of_sum_card_div_choose_eq_of_isCrossUnion (by omega : 2 ≤ s) hn_sk h𝒢_sz h𝒢_cu
      h𝒢₀ h𝒢_mono heq_kat
    exact huv_ne ((hall u).trans (hall v).symm)
  · have hn1_cast : (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by dsimp only [n]; rw [hn]; nlinarith), Nat.cast_one]
    rw [hn1_cast, Ring.choose_natCast] at hx₀_eq
    have h𝒢₀_card : #(𝒢 0) = (n - 1).choose k := by exact_mod_cast hx₀_eq.symm
    have h0last : 𝒢 0 ≠ 𝒢 (Fin.last s) := fun heq0 ↦ by
      have hall : ∀ i : Fin (s + 1), 𝒢 i = 𝒢 0 := fun i ↦
        Subset.antisymm (heq0 ▸ h𝒢_mono (Fin.le_last i)) (h𝒢_mono (Fin.zero_le i))
      exact huv_ne ((hall u).trans (hall v).symm)
    have hlt_last : #(𝒢 0) < #(𝒢 (Fin.last s)) :=
      card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h𝒢_mono (Fin.zero_le _), h0last⟩)
    have hsum_gt : (s + 1) * #(𝒢 0) < ∑ i : Fin (s + 1), #(𝒢 i) := by
      calc (s + 1) * #(𝒢 0) = ∑ _i : Fin (s + 1), #(𝒢 0) := by simp
        _ < ∑ i : Fin (s + 1), #(𝒢 i) := sum_lt_sum
            (fun i _ ↦ card_le_card (h𝒢_mono (Fin.zero_le i))) ⟨Fin.last s, mem_univ _, hlt_last⟩
    rw [h𝒢₀_card, h𝒢_sum_eq] at hsum_gt
    exact lt_irrefl _ hsum_gt

/-- **Equal-Families Rigidity**: for `1 ≤ ℓ ≤ k`, `4 * ℓ ≤ s`, and
`Fintype.card α = s * k + ℓ`, if nonempty `k`-uniform cross-union families `ℱ 0, ..., ℱ s` attain
`∑ i, #(ℱ i) = (s + 1) * (Fintype.card α - 1).choose k`, then `∀ i, ℱ i = ℱ 0`. -/
theorem all_eq_of_sum_card_eq_of_isCrossUnion {α : Type*} [Fintype α]
    {s k ℓ : ℕ} (hℓ₁ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (hs : 4 * ℓ ≤ s)
    (hn : Fintype.card α = s * k + ℓ) {ℱ : Fin (s + 1) → Finset (Finset α)}
    (hne : ∀ i, (ℱ i).Nonempty) (hsz : ∀ i, (ℱ i : Set (Finset α)).Sized k)
    (hcu : IsCrossUnion ℱ) (heq : ∑ i, #(ℱ i) = (s + 1) * (Fintype.card α - 1).choose k) :
    ∀ i : Fin (s + 1), ℱ i = ℱ 0 := by
  classical
  by_cases hcard_ne : ∃ i j : Fin (s + 1), #(ℱ i) ≠ #(ℱ j)
  · exact (false_of_sum_card_eq_of_exists_card_ne hℓ₁ hℓk hs hn hne hsz hcu heq hcard_ne).elim
  · push Not at hcard_ne
    by_contra! hnot
    obtain ⟨v, hv⟩ := hnot
    have hv0 : v ≠ 0 := fun h ↦ hv (congrArg ℱ h)
    let n := Fintype.card α
    have hcard_all : ∀ i : Fin (s + 1), #(ℱ i) = (n - 1).choose k := fun i ↦ by
      have hsum_eq : ∑ j : Fin (s + 1), #(ℱ j) = (s + 1) * #(ℱ i) :=
        (sum_congr rfl fun j _ ↦ hcard_ne j i).trans (by simp)
      exact Nat.mul_left_cancel (Nat.succ_pos s) (hsum_eq.symm.trans heq)
    have h2k_lt_n : 2 * k < n := by dsimp only [n]; rw [hn]; nlinarith
    have h2_choose_gt : n.choose k < 2 * (n - 1).choose k := by
      have hnat := choose_sub_one_mul_eq_nat (k := k) (by omega : 1 ≤ n)
      have hmul : n * n.choose k < n * (2 * (n - 1).choose k) := by
        calc n * n.choose k < 2 * (n - k) * n.choose k :=
              Nat.mul_lt_mul_of_pos_right (by omega) (Nat.choose_pos (by omega : k ≤ n))
          _ = n * (2 * (n - 1).choose k) := by rw [mul_assoc, mul_comm (n - k), ← hnat]; ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hu_le : #(ℱ 0 ∪ ℱ v) ≤ n.choose k :=
      (card_le_card (union_subset (fun A hA ↦ mem_powersetCard_univ.mpr (hsz 0 hA))
        (fun A hA ↦ mem_powersetCard_univ.mpr (hsz v hA)))).trans_eq
        (by rw [card_powersetCard, card_univ])
    have hinter_ne : (ℱ 0 ∩ ℱ v).Nonempty := by
      have hcu_i := card_union_add_card_inter (ℱ 0) (ℱ v)
      have h0 := hcard_all 0; have hv' := hcard_all v; exact card_pos.mp (by omega)
    let ℱ' : Fin (s + 1) → Finset (Finset α) :=
      fun i ↦ if i = 0 then ℱ 0 ∩ ℱ v else if i = v then ℱ 0 ∪ ℱ v else ℱ i
    have hℱ'_ne : ∀ i, (ℱ' i).Nonempty := fun i ↦ by
      dsimp only [ℱ']; split_ifs
      · exact hinter_ne
      · exact (hne 0).mono subset_union_left
      · exact hne i
    have hℱ'_sz : ∀ i, (ℱ' i : Set (Finset α)).Sized k := fun i A hA ↦ by
      dsimp only [ℱ'] at hA; split_ifs at hA
      · exact hsz 0 (mem_inter.mp hA).1
      · exact (mem_union.mp (mem_coe.mp hA)).elim (fun h ↦ hsz 0 h) (fun h ↦ hsz v h)
      · exact hsz i hA
    have hℱ'_cu : IsCrossUnion ℱ' := fun F' hF' ↦ by
      have h0 : F' 0 ∈ ℱ 0 ∧ F' 0 ∈ ℱ v := by simpa [ℱ'] using mem_inter.mp (hF' 0)
      have hv_mem : F' v ∈ ℱ 0 ∪ ℱ v := by simpa [ℱ', hv0] using hF' v
      rcases mem_union.mp hv_mem with hv_in0 | hv_inv
      · let F : Fin (s + 1) → Finset α := F' ∘ Equiv.swap 0 v
        have hF : ∀ i, F i ∈ ℱ i := fun i ↦ by
          by_cases hi0 : i = 0
          · subst hi0; simpa [F] using hv_in0
          · by_cases hiv : i = v
            · subst hiv; simpa [F] using h0.2
            · have hsw := Equiv.swap_apply_of_ne_of_ne hi0 hiv
              simpa [F, hsw, ℱ', hi0, hiv] using hF' i
        obtain ⟨x, hx⟩ := hcu F hF
        exact ⟨x, fun i hxi ↦ hx (Equiv.swap 0 v i) (by simpa [F] using hxi)⟩
      · exact hcu F' fun i ↦ by
          by_cases hi0 : i = 0
          · subst hi0; exact h0.1
          · by_cases hiv : i = v
            · subst hiv; exact hv_inv
            · simpa [ℱ', hi0, hiv] using hF' i
    obtain ⟨huniv, h0_not, hv_not, _⟩ := univ_eq_insert_insert_erase hv0.symm
    let rest : Finset (Fin (s + 1)) := (univ.erase 0).erase v
    have hℱ'_sum : ∑ i, #(ℱ' i) = (s + 1) * (n - 1).choose k := by
      have hcon : ∑ i ∈ rest, #(ℱ' i) = ∑ i ∈ rest, #(ℱ i) :=
        sum_congr rfl fun i hi ↦ by
          simp [ℱ', (mem_erase.mp (mem_of_mem_erase hi)).1, (mem_erase.mp hi).1]
      have h0v : #(ℱ' 0) + #(ℱ' v) = #(ℱ 0) + #(ℱ v) := by
        simp only [ℱ', ↓reduceIte, hv0]; rw [add_comm, card_union_add_card_inter]
      rw [← heq, huniv, sum_insert h0_not, sum_insert hv_not, sum_insert h0_not,
        sum_insert hv_not, ← add_assoc, ← add_assoc, h0v, hcon]
    have hℱ'_neq : #(ℱ' 0) ≠ #(ℱ' v) := by
      have hss : ℱ 0 ∩ ℱ v ⊂ ℱ 0 ∪ ℱ v := Finset.ssubset_iff_subset_ne.mpr
        ⟨inter_subset_left.trans subset_union_left, fun heq_iv ↦ hv (by
          ext A; exact ⟨fun h ↦ (mem_inter.mp (heq_iv ▸ mem_union_right _ h)).1,
            fun h ↦ (mem_inter.mp (heq_iv ▸ mem_union_left _ h)).2⟩)⟩
      simpa [ℱ', hv0] using (card_lt_card hss).ne
    exact false_of_sum_card_eq_of_exists_card_ne hℓ₁ hℓk hs hn hℱ'_ne hℱ'_sz hℱ'_cu hℱ'_sum
      ⟨0, v, hℱ'_neq⟩

/-- **Main Theorem (Sum Form)**: for `1 ≤ ℓ ≤ k`, `4 * ℓ ≤ s`, and
`Fintype.card α = s * k + ℓ`, any nonempty `k`-uniform cross-union families `ℱ 0, ..., ℱ s`
satisfy `∑ i, #(ℱ i) ≤ (s + 1) * (Fintype.card α - 1).choose k`. -/
theorem sum_card_le_of_isCrossUnion {α : Type*} [Fintype α] {s k ℓ : ℕ}
    (hℓ₁ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (hs : 4 * ℓ ≤ s) (hn : Fintype.card α = s * k + ℓ)
    {ℱ : Fin (s + 1) → Finset (Finset α)} (hne : ∀ i, (ℱ i).Nonempty)
    (hsz : ∀ i, (ℱ i : Set (Finset α)).Sized k) (hcu : IsCrossUnion ℱ) :
    ∑ i, #(ℱ i) ≤ (s + 1) * (Fintype.card α - 1).choose k := by
  obtain ⟨𝒢, h𝒢₀, h𝒢_mono, h𝒢_sz, h𝒢_cu, h𝒢_sum, -⟩ :=
    exists_nested_isCrossUnion_of_isCrossUnion hne hsz hcu
  rw [← h𝒢_sum]
  exact sum_card_le_of_monotone_isCrossUnion hℓ₁ hℓk hs hn h𝒢₀ h𝒢_mono h𝒢_sz h𝒢_cu

/-- **Main Theorem (Arithmetic Mean Form)**: for `1 ≤ ℓ ≤ k`, `4 * ℓ ≤ s`, and
`Fintype.card α = s * k + ℓ`, any nonempty `k`-uniform cross-union families `ℱ 0, ..., ℱ s`
satisfy `(∑ i, #(ℱ i) : ℝ) / ((s : ℝ) + 1) ≤ ((Fintype.card α - 1).choose k : ℝ)`. -/
theorem mean_card_le_of_isCrossUnion {α : Type*} [Fintype α] {s k ℓ : ℕ}
    (hℓ₁ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (hs : 4 * ℓ ≤ s) (hn : Fintype.card α = s * k + ℓ)
    {ℱ : Fin (s + 1) → Finset (Finset α)} (hne : ∀ i, (ℱ i).Nonempty)
    (hsz : ∀ i, (ℱ i : Set (Finset α)).Sized k) (hcu : IsCrossUnion ℱ) :
    (∑ i, #(ℱ i) : ℝ) / ((s : ℝ) + 1) ≤ ((Fintype.card α - 1).choose k : ℝ) := by
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (s : ℝ) + 1), mul_comm]
  exact_mod_cast sum_card_le_of_isCrossUnion hℓ₁ hℓk hs hn hne hsz hcu

/-- **Main Theorem (Uniqueness of Extremizers)**: under the hypotheses of
`sum_card_le_of_isCrossUnion`, equality
`∑ i, #(ℱ i) = (s + 1) * (Fintype.card α - 1).choose k` implies that every `ℱ i` equals the same
element-avoiding star family `avoidStarFamily x₀ k` for some `x₀ : α`. -/
theorem eq_avoidStarFamily_of_sum_card_eq_of_isCrossUnion {α : Type*} [Fintype α] [DecidableEq α]
    {s k ℓ : ℕ} (hℓ₁ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (hs : 4 * ℓ ≤ s)
    (hn : Fintype.card α = s * k + ℓ) {ℱ : Fin (s + 1) → Finset (Finset α)}
    (hne : ∀ i, (ℱ i).Nonempty) (hsz : ∀ i, (ℱ i : Set (Finset α)).Sized k)
    (hcu : IsCrossUnion ℱ) (heq : ∑ i, #(ℱ i) = (s + 1) * (Fintype.card α - 1).choose k) :
    ∃ x₀ : α, ∀ i : Fin (s + 1), ℱ i = avoidStarFamily x₀ k := by
  have hall := all_eq_of_sum_card_eq_of_isCrossUnion hℓ₁ hℓk hs hn hne hsz hcu heq
  have hru : IsRWiseUnion (s + 1) (ℱ 0) := by
    have heq_fn : (fun _ : Fin (s + 1) ↦ ℱ 0) = ℱ := funext fun i ↦ (hall i).symm
    rwa [isRWiseUnion_def, heq_fn]
  have hcard0 : #(ℱ 0) = (Fintype.card α - 1).choose k := by
    have hsum_eq : ∑ i : Fin (s + 1), #(ℱ i) = (s + 1) * #(ℱ 0) :=
      (sum_congr rfl fun i _ ↦ congrArg Finset.card (hall i)).trans (by simp)
    exact Nat.mul_left_cancel (Nat.succ_pos s) (hsum_eq.symm.trans heq)
  have hne_exc : ¬ (s + 1 = 2 ∧ Fintype.card α = 2 * k) := fun ⟨h, _⟩ ↦ by omega
  obtain ⟨x₀, hx₀⟩ := exists_avoidStarFamily_of_sized_isRWiseUnion_card_eq (hℓ₁.trans hℓk)
    (by omega : 2 ≤ s + 1) (by rw [hn]; omega) (by rw [hn]; nlinarith) hne_exc
    (hsz 0) hru hcard0
  exact ⟨x₀, fun i ↦ (hall i).trans hx₀⟩

/-- **Main Theorem (Combined Bound & Equality Characterization)**: under
`1 ≤ ℓ ≤ k`, `4 * ℓ ≤ s`, `Fintype.card α = s * k + ℓ`, nonemptiness, `k`-uniformity, and
`Finset.IsCrossUnion ℱ`, the arithmetic mean satisfies
`(∑ i, #(ℱ i) : ℝ) / ((s : ℝ) + 1) ≤ ((Fintype.card α - 1).choose k : ℝ)`, with equality if and
only if `∀ i, ℱ i = avoidStarFamily x₀ k` for some `x₀ : α`. -/
theorem mean_card_le_and_eq_iff_of_isCrossUnion {α : Type*} [Fintype α] [DecidableEq α]
    {s k ℓ : ℕ} (hℓ₁ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (hs : 4 * ℓ ≤ s)
    (hn : Fintype.card α = s * k + ℓ) {ℱ : Fin (s + 1) → Finset (Finset α)}
    (hne : ∀ i, (ℱ i).Nonempty) (hsz : ∀ i, (ℱ i : Set (Finset α)).Sized k)
    (hcu : IsCrossUnion ℱ) :
    (∑ i, #(ℱ i) : ℝ) / ((s : ℝ) + 1) ≤ ((Fintype.card α - 1).choose k : ℝ) ∧
      ((∑ i, #(ℱ i) : ℝ) / ((s : ℝ) + 1) = ((Fintype.card α - 1).choose k : ℝ) ↔
        ∃ x₀ : α, ∀ i : Fin (s + 1), ℱ i = avoidStarFamily x₀ k) := by
  refine ⟨mean_card_le_of_isCrossUnion hℓ₁ hℓk hs hn hne hsz hcu, ?_⟩
  have hs1 : (0 : ℝ) < (s : ℝ) + 1 := by positivity
  constructor
  · intro heq
    have hmul : (∑ i : Fin (s + 1), #(ℱ i) : ℝ) =
        ((s : ℝ) + 1) * ((Fintype.card α - 1).choose k : ℝ) := by
      rw [mul_comm]; exact (div_eq_iff hs1.ne').mp heq
    exact eq_avoidStarFamily_of_sum_card_eq_of_isCrossUnion hℓ₁ hℓk hs hn hne hsz hcu
      (by exact_mod_cast hmul)
  · rintro ⟨x₀, hx₀⟩
    have hcard : ∑ i : Fin (s + 1), #(ℱ i) = (s + 1) * (Fintype.card α - 1).choose k :=
      (sum_congr rfl fun i _ ↦ by rw [hx₀ i, card_avoidStarFamily]).trans (by simp)
    have hreal : (∑ i : Fin (s + 1), (#(ℱ i) : ℝ)) =
        ((Fintype.card α - 1).choose k : ℝ) * ((s : ℝ) + 1) := by
      have hcast := congrArg (Nat.cast (R := ℝ)) hcard
      push_cast at hcast; linarith
    exact (div_eq_iff hs1.ne').mpr (by simpa using hreal)

/-- Uniform linear threshold `s₀(ℓ) = 4 * ℓ` for Frankl's cross-union conjecture (`1 ≤ ℓ ≤ k`). -/
theorem franklCrossUnionConjecture_uniform_s₀ {ℓ : ℕ} (hℓ₁ : 1 ≤ ℓ) :
    2 ≤ 4 * ℓ ∧ ∀ k s : ℕ, ℓ ≤ k → 4 * ℓ ≤ s →
      let n := s * k + ℓ
      ∀ ℱ : Fin (s + 1) → Finset (Finset (Fin n)),
        (∀ i, (ℱ i).Nonempty) →
        (∀ i, (ℱ i : Set (Finset (Fin n))).Sized k) →
        IsCrossUnion ℱ →
        ((∑ i, #(ℱ i) : ℝ) / ((s : ℝ) + 1)) ≤ ((n - 1).choose k : ℝ) :=
  ⟨by omega, fun k s hℓk hs ℱ hne hsz hcu ↦ by
    simpa using mean_card_le_of_isCrossUnion hℓ₁ hℓk hs (Fintype.card_fin _) hne hsz hcu⟩

/-- **Proof of Frankl's Cross-Union Conjecture** under standard Lean axioms. -/
theorem franklCrossUnionConjecture : FranklCrossUnionConjecture :=
  fun ℓ hℓ₁ ↦
    ⟨4 * ℓ, (franklCrossUnionConjecture_uniform_s₀ hℓ₁).1,
      fun k s _ hℓk hs ↦ (franklCrossUnionConjecture_uniform_s₀ hℓ₁).2 k s hℓk hs⟩

end MainTheorem

/-! ### 6. Concrete witnesses -/

section Witnesses

/-- Concrete witnesses on `Fin 9` and `Fin 107`:
1. On `Fin 9` at `(k, ℓ, s) = (2, 1, 4)`, the constant avoiding-star tuple attains `140`.
2. Replacing coordinate `0` by `{{1, 2}}` yields non-equal cross-union families with sum `< 140`.
3. At `(s, ℓ, c) = (2, 35, 1)`, `exampFamily 2 35 1` exceeds `3 * (106).choose 36`. -/
theorem exists_crossUnionExtremal_witnesses :
    Nontrivial (Fin 9) ∧
      (let ℱ₁ : Fin (4 + 1) → Finset (Finset (Fin 9)) := fun _ ↦ avoidStarFamily (0 : Fin 9) 2
      Fintype.card (Fin 9) = 4 * 2 + 1 ∧
        (∀ i, (ℱ₁ i).Nonempty) ∧
        (∀ i, (ℱ₁ i : Set (Finset (Fin 9))).Sized 2) ∧
        IsCrossUnion ℱ₁ ∧
        ∑ i, #(ℱ₁ i) = (4 + 1) * (Fintype.card (Fin 9) - 1).choose 2 ∧
        ∑ i, #(ℱ₁ i) = 140) ∧
      (let ℱ₂ : Fin (4 + 1) → Finset (Finset (Fin 9)) :=
        fun i ↦ if i = 0 then {{1, 2}} else avoidStarFamily (0 : Fin 9) 2
      (∀ i, (ℱ₂ i).Nonempty) ∧
        (∀ i, (ℱ₂ i : Set (Finset (Fin 9))).Sized 2) ∧
        IsCrossUnion ℱ₂ ∧
        (∃ i j, ℱ₂ i ≠ ℱ₂ j) ∧
        ∑ i, #(ℱ₂ i) < 140) ∧
      ((2 : ℝ) < ((35 + 1 : ℕ) : ℝ) / (((1 : ℝ) + 2) * Real.log ((35 + 1 : ℕ) : ℝ)) - 1 ∧
        (∀ i, (exampFamily 2 35 1 i).Nonempty) ∧
        (∀ i, (exampFamily 2 35 1 i : Set (Finset (Fin (2 * (35 + 1) + 35)))).Sized (35 + 1)) ∧
        IsCrossUnion (exampFamily 2 35 1) ∧
        ((2 + 1) * (2 * (35 + 1) + 35 - 1).choose (35 + 1) : ℝ) <
          (∑ i, #(exampFamily 2 35 1 i) : ℝ)) := by
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · have hmem : ({1, 2} : Finset (Fin 9)) ∈ avoidStarFamily (0 : Fin 9) 2 :=
      mem_avoidStarFamily.mpr ⟨by decide, by decide⟩
    refine ⟨by decide, fun _ ↦ ⟨{1, 2}, hmem⟩, fun _ ↦ sized_avoidStarFamily 0 2,
      isCrossUnion_avoidStarFamily 0 2, by simp [card_avoidStarFamily], ?_⟩
    simp only [card_avoidStarFamily, Fintype.card_fin, Nat.add_one_sub_one, sum_const,
      card_univ, smul_eq_mul]; decide
  · have h12_av : ({1, 2} : Finset (Fin 9)) ∈ avoidStarFamily (0 : Fin 9) 2 :=
      mem_avoidStarFamily.mpr ⟨by decide, by decide⟩
    have h13_av : ({1, 3} : Finset (Fin 9)) ∈ avoidStarFamily (0 : Fin 9) 2 :=
      mem_avoidStarFamily.mpr ⟨by decide, by decide⟩
    have h01 : (0 : Fin (4 + 1)) ≠ 1 := by decide
    refine ⟨fun i ↦ ?_, fun i A hA ↦ ?_, ?_, ⟨0, 1, fun heq ↦ ?_⟩, ?_⟩
    · by_cases hi : i = 0 <;> [simp [hi]; simpa [hi] using ⟨{1, 2}, h12_av⟩]
    · by_cases hi : i = 0
      · simp only [hi, ↓reduceIte, mem_coe, mem_singleton] at hA; rw [hA]; decide
      · simp only [hi, ↓reduceIte] at hA; exact sized_avoidStarFamily (0 : Fin 9) 2 hA
    · refine (isCrossUnion_avoidStarFamily (0 : Fin 9) 2).mono fun i A hA ↦ ?_
      by_cases hi : i = 0
      · simp only [hi, ↓reduceIte, mem_singleton] at hA; exact hA ▸ h12_av
      · simpa [hi] using hA
    · have h13_mem : ({1, 3} : Finset (Fin 9)) ∈
          (fun i : Fin 5 ↦ if i = 0 then ({{1, 2}} : Finset (Finset (Fin 9)))
            else avoidStarFamily 0 2) 1 := by simp [h01.symm, h13_av]
      rw [← heq] at h13_mem; simp only [↓reduceIte, mem_singleton] at h13_mem
      revert h13_mem; decide
    · have h82 : (8 : ℕ).choose 2 = 28 := by decide
      rw [Fin.sum_univ_succ]
      simp only [↓reduceIte, card_singleton, Fin.succ_ne_zero, card_avoidStarFamily,
        Fintype.card_fin, Nat.add_one_sub_one, h82, sum_const, card_univ, smul_eq_mul]; decide
  · have hexp_lt : (36 : ℝ) < Real.exp 4 := by
      have hpow := pow_lt_pow_left₀ (lt_trans (by norm_num : (2.7 : ℝ) < 2.7182818283)
        Real.exp_one_gt_d9) (by norm_num) (by decide : 4 ≠ 0)
      rw [← Real.exp_nat_mul] at hpow
      norm_num at hpow; linarith [show (36 : ℝ) < (2.7 : ℝ) ^ 4 by norm_num]
    have hlog_lt : Real.log ((35 + 1 : ℕ) : ℝ) < 4 := Real.exp_lt_exp.mp (by
      rw [Real.exp_log (by norm_num)]; norm_num at hexp_lt ⊢; exact hexp_lt)
    have hlog_pos : 0 < Real.log ((35 + 1 : ℕ) : ℝ) := Real.log_pos (by norm_num)
    have hs_lt : ((2 : ℕ) : ℝ) <
        ((35 + 1 : ℕ) : ℝ) / (((1 : ℝ) + 2) * Real.log ((35 + 1 : ℕ) : ℝ)) - 1 := by
      rw [lt_sub_iff_add_lt, lt_div_iff₀ (by positivity)]; norm_num at hlog_lt ⊢; linarith
    have hprops := exampFamily_props (s := 2) (ℓ := 35) (c := 1) (by omega) (by omega) (by omega)
    have hgt := exampFamily_sum_gt (s := 2) (ℓ := 35) (c := 1) (by omega) (by omega) (by omega)
      (by omega) (by simpa using hs_lt)
    exact ⟨by simpa using hs_lt, hprops.1, hprops.2.1, hprops.2.2.1, hgt⟩

end Witnesses

end Papers.arxiv_2202_10365
