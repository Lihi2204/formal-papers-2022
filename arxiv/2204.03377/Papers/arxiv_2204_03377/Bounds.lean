module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Craig Miller,
   "The $\mathcal{R}$-height of semigroups and their bi-ideals", arXiv:2204.03377 (v2),
   https://arxiv.org/abs/2204.03377v2. Original paper copyright (c) 2022 Craig Miller, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import PaperLib.GroupTheory.Semigroup.BrandtExtension
public import Papers.arxiv_2204_03377.Preliminaries

import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Card

/-!
# Bounds on the $\mathcal{R}$-Height of Bi-Ideals, One-Sided Ideals, and Two-Sided Ideals

This module formalizes Section 3 (`sec:bounds`) of Craig Miller,
*"The $\mathcal{R}$-height of semigroups and their bi-ideals"* (`arXiv:2204.03377v2`), establishing
upper bounds on the $\mathcal{R}$-height of bi-ideals, right ideals, left ideals, and two-sided
ideals, equality criteria via local right identities and regularity, and the two Section 3
examples:

1. **Bi-ideals**: $\HR(B) \le 3n - 1$ (`biIdeal_rHeight_le`, Corollary `3\HR(S) - 1`), improved to
   $\HR(B) \le 3n - 2$ when $K(S)$ is completely simple
   (`biIdeal_rHeight_le_of_isCompletelySimple_kernel`, Corollary `3\HR(S) - 2`), and equality
   $\HR(B) = n$ when every element of $B$ has a local right identity in $B$ (`prop_lri`).
2. **Right ideals**: $\HR(A) \le 2n - 1$ (`rightIdeal_rHeight_le`, Corollary `2\HR(S) - 1`).
3. **Left ideals**: $\HR(A) \le 2n$ (`leftIdeal_rHeight_le`, Corollary `2\HR(S)`), improved to
   $\HR(A) \le 2n - 1$ when $K(S)$ is completely simple
   (`leftIdeal_rHeight_le_of_isCompletelySimple_kernel`, Corollary `2\HR(S) - 1`), and equality
   $\HR(A) = n$ when $A \subseteq \mathrm{Reg}(S)$ (`leftIdeal_rHeight_eq_of_subset_regular`),
   together with the $5$-element Brandt semigroup counterexample showing failure for right ideals
   (`ex_brandt_counterexample`).
4. **Two-sided ideals**: $\HR(A) \le n$ (`twoSidedIdeal_rHeight_le`, Corollary `\HR(S)`) and the
   null-ideal extension family (`NullIdealExtension`) achieving $h_{\subseteq}(N) = n + 1$ with
   $\HR(N) = 2$.

## Main declarations

- `Papers.arxiv_2204_03377.biIdeal_rHeight_le`,
  `Papers.arxiv_2204_03377.biIdeal_rHeight_le_three_mul_rHeight_sub_one`,
  `Papers.arxiv_2204_03377.biIdeal_rHeight_le_of_isCompletelySimple_kernel`,
  `Papers.arxiv_2204_03377.biIdeal_rHeight_le_three_mul_rHeight_sub_two_of_isCompletelySimple`,
  `Papers.arxiv_2204_03377.prop_lri`.
- `Papers.arxiv_2204_03377.rightIdeal_rHeight_le`,
  `Papers.arxiv_2204_03377.rightIdeal_rHeight_le_two_mul_rHeight_sub_one`.
- `Papers.arxiv_2204_03377.leftIdeal_rHeight_le`,
  `Papers.arxiv_2204_03377.leftIdeal_rHeight_le_two_mul_rHeight`,
  `Papers.arxiv_2204_03377.leftIdeal_rHeight_le_of_isCompletelySimple_kernel`,
  `Papers.arxiv_2204_03377.leftIdeal_rHeight_le_two_mul_rHeight_sub_one_of_isCompletelySimple`,
  `Papers.arxiv_2204_03377.leftIdeal_rHeight_eq_of_subset_regular`,
  `Papers.arxiv_2204_03377.ex_brandt_counterexample`.
- `Papers.arxiv_2204_03377.twoSidedIdeal_rHeight_le`,
  `Papers.arxiv_2204_03377.twoSidedIdeal_rHeight_le_rHeight`,
  `Papers.arxiv_2204_03377.NullIdealExtension`,
  `Papers.arxiv_2204_03377.nullIdealExtension_heights`.

## Source correspondence

- `main.tex` (`arXiv:2204.03377v2`, Section 3):
  - `\label{thm:bi-ideal,bound}`, `\label{cor:bi-ideal,bound}`:
    `biIdeal_rHeight_le`, `biIdeal_rHeight_le_three_mul_rHeight_sub_one`.
  - `\label{thm:bi-ideal,CS,bound}`, `\label{cor:bi-ideal,CS,bound}`:
    `biIdeal_rHeight_le_of_isCompletelySimple_kernel`,
    `biIdeal_rHeight_le_three_mul_rHeight_sub_two_of_isCompletelySimple`.
  - `\label{prop:lri}`: `prop_lri`.
  - `\label{thm:rightideal,bound}`, `\label{cor:rightideal,bound}`:
    `rightIdeal_rHeight_le`, `rightIdeal_rHeight_le_two_mul_rHeight_sub_one`.
  - `\label{thm:leftideal,bound}`, `\label{cor:leftideal,bound}`:
    `leftIdeal_rHeight_le`, `leftIdeal_rHeight_le_two_mul_rHeight`.
  - `\label{thm:leftideal,CS,bound}`, `\label{cor:leftideal,CS,bound}`:
    `leftIdeal_rHeight_le_of_isCompletelySimple_kernel`,
    `leftIdeal_rHeight_le_two_mul_rHeight_sub_one_of_isCompletelySimple`.
  - `\label{prop:left ideal,reg}`: `leftIdeal_rHeight_eq_of_subset_regular`.
  - `\label{ex:Brandt}`, `\label{fig:Brandt}`: `ex_brandt_counterexample`.
  - `\label{thm:ideal,bound}`, `\label{cor:ideal,bound}`:
    `twoSidedIdeal_rHeight_le`, `twoSidedIdeal_rHeight_le_rHeight`.
  - Section 3 final Example (`NullIdealExtension`): `nullIdealExtension_heights`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_03377

open Semigroup

/-! ### 1. Pigeonhole and Chain-Height Helpers -/

section Helpers

private lemma exists_nat_greenRSubsetHeight_eq {S : Type*} [Semigroup S]
    (hfin : rHeight S ≠ ⊤) {B : Set S} (hB : B.Nonempty) :
    ∃ n : ℕ, 1 ≤ n ∧ greenRSubsetHeight B = n := by
  have hne : greenRSubsetHeight B ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (greenRSubsetHeight_le_rHeight B)
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
  have h1 : 1 ≤ n := by
    have := hn ▸ one_le_greenRSubsetHeight hB
    exact_mod_cast this
  exact ⟨n, h1, hn.symm⟩

private lemma chainHeight_filter_gt_le {α : Type*} [PartialOrder α] {T₀ : Set α}
    {c₀ : α} (hc₀ : c₀ ∈ T₀) {N : ℕ} (hT : T₀.chainHeight (· < ·) ≤ N) :
    ({c ∈ T₀ | c₀ < c} : Set α).chainHeight (· < ·) ≤ ((N - 1 : ℕ) : ℕ∞) := by
  refine ENat.forall_natCast_le_iff_le.mp fun m hm ↦ ?_
  obtain ⟨g, hg_mem, hg_mono⟩ := Set.le_chainHeight_iff_exists_strictMono_fin.mp hm
  let g' : Fin (m + 1) → α := Fin.cons c₀ g
  have hg'_mem : ∀ i, g' i ∈ T₀ := fun i ↦
    Fin.cases hc₀ (fun j ↦ (hg_mem j).1) i
  have hg'_mono : StrictMono g' := by
    intro i j hij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd hij (lt_irrefl _)
      | succ j' => exact (hg_mem j').2
    | succ i' =>
      induction j using Fin.cases with
      | zero => exact absurd hij (Fin.succ_pos _).not_gt
      | succ j' => exact hg_mono (Fin.succ_lt_succ_iff.mp hij)
  have hle : ((m + 1 : ℕ) : ℕ∞) ≤ N :=
    (Set.le_chainHeight_iff_exists_strictMono_fin.mpr ⟨g', hg'_mem, hg'_mono⟩).trans hT
  have hm1 : m + 1 ≤ N := by exact_mod_cast hle
  exact_mod_cast (by omega : m ≤ N - 1)

private lemma exists_consecutive_eq_of_monotone {α : Type*} [PartialOrder α]
    {T : Set α} {N M k : ℕ} (hT : T.chainHeight (· < ·) ≤ N)
    (hkM : k * N < M) {f : Fin M → α} (hf_mem : ∀ i, f i ∈ T) (hf_mono : Monotone f) :
    ∃ i : Fin M, ∃ (hk : i.1 + k < M), ∀ (d : ℕ) (_ : d ≤ k),
      f i = f ⟨i.1 + d, by have := hk; omega⟩ := by
  classical
  let s : Finset (Fin M) := Finset.univ
  let t : Finset α := s.image f
  have ht_chain : IsChain (· < ·) (t : Set α) := by
    refine Set.isChain_lt_iff_le.mpr ?_
    intro x hx y hy _
    rw [Finset.mem_coe, Finset.mem_image] at hx hy
    obtain ⟨i, _, rfl⟩ := hx
    obtain ⟨j, _, rfl⟩ := hy
    rcases le_total i j with hij | hji
    · exact Or.inl (hf_mono hij)
    · exact Or.inr (hf_mono hji)
  have ht_sub : (t : Set α) ⊆ T := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_image] at hx
    obtain ⟨i, _, rfl⟩ := hx
    exact hf_mem i
  have ht_encard : (t.card : ℕ∞) ≤ N := by
    rw [← Set.encard_coe_eq_coe_finsetCard t]
    exact (Set.encard_le_chainHeight_of_isChain T (t : Set α) ht_sub ht_chain).trans hT
  have ht_card : t.card ≤ N := by exact_mod_cast ht_encard
  have hmul : t.card * k < s.card := by
    rw [Finset.card_univ, Fintype.card_fin, Nat.mul_comm]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left k ht_card) hkM
  obtain ⟨y, _, hy_card⟩ :=
    Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (fun i _ ↦ Finset.mem_image_of_mem f (Finset.mem_univ i)) hmul
  let fib : Finset (Fin M) := s.filter fun i ↦ f i = y
  have hfib_lt : k < fib.card := hy_card
  have hfib_pos : 0 < fib.card := lt_of_le_of_lt (Nat.zero_le k) hfib_lt
  have hfib_ne : fib.Nonempty := Finset.card_pos.mp hfib_pos
  let i₀ : Fin M := fib.min' hfib_ne
  let i₁ : Fin M := fib.max' hfib_ne
  have hfi₀ : f i₀ = y := (Finset.mem_filter.mp (fib.min'_mem hfib_ne)).2
  have hfi₁ : f i₁ = y := (Finset.mem_filter.mp (fib.max'_mem hfib_ne)).2
  have hle_icc : fib.card ≤ (Finset.Icc i₀ i₁).card :=
    Finset.card_le_card fun j hj ↦ Finset.mem_Icc.mpr ⟨fib.min'_le j hj, fib.le_max' j hj⟩
  have hicc_card : (Finset.Icc i₀ i₁).card ≤ i₁.1 - i₀.1 + 1 := by
    have hmap : ∀ j ∈ Finset.Icc i₀ i₁, j.1 - i₀.1 ∈ Finset.range (i₁.1 - i₀.1 + 1) := by
      intro j hj
      have hj' := Finset.mem_Icc.mp hj
      rw [Finset.mem_range]
      have h1 : j.1 ≤ i₁.1 := hj'.2
      omega
    calc (Finset.Icc i₀ i₁).card
        ≤ (Finset.range (i₁.1 - i₀.1 + 1)).card := by
          refine Finset.card_le_card_of_injOn (fun j ↦ j.1 - i₀.1) hmap ?_
          intro a ha b hb hab
          have ha' : i₀.1 ≤ a.1 := (Finset.mem_Icc.mp ha).1
          have hb' : i₀.1 ≤ b.1 := (Finset.mem_Icc.mp hb).1
          apply Fin.ext
          change a.1 - i₀.1 = b.1 - i₀.1 at hab
          omega
      _ = i₁.1 - i₀.1 + 1 := Finset.card_range _
  have hle_diff : fib.card ≤ i₁.1 - i₀.1 + 1 := hle_icc.trans hicc_card
  have hik : i₀.1 + k ≤ i₁.1 := by
    have hle_i : i₀.1 ≤ i₁.1 := fib.min'_le i₁ (fib.max'_mem hfib_ne)
    omega
  have hkM' : i₀.1 + k < M := lt_of_le_of_lt hik i₁.isLt
  refine ⟨i₀, hkM', fun d hd ↦ ?_⟩
  let j : Fin M := ⟨i₀.1 + d, by omega⟩
  have h1 : y ≤ f j := hfi₀ ▸ hf_mono (Fin.le_def.mpr (Nat.le_add_right i₀.1 d))
  have h2 : f j ≤ y := hfi₁ ▸ hf_mono (Fin.le_def.mpr (by change i₀.1 + d ≤ i₁.1; omega))
  change f i₀ = f j
  exact hfi₀.trans (le_antisymm h1 h2)

private lemma greenRLE_chain_monotone {S : Type*} [Semigroup S] {M : ℕ} (b : Fin M → S)
    (hb : ∀ ⦃i j : Fin M⦄, i < j → GreenRLE (b i) (b j)) :
    Monotone (fun i ↦ GreenRPoset.mk (b i)) := fun _ _ hij ↦
  (eq_or_lt_of_le hij).elim (fun h ↦ h ▸ le_rfl) fun hlt ↦ GreenRPoset.le_iff.mpr (hb hlt)

private lemma rHeight_le_of_not_le_succ {S : Type*} [Semigroup S] {k : ℕ}
    (hnot : ¬ ((k + 1 : ℕ) : ℕ∞) ≤ rHeight S) :
    rHeight S ≤ k ∧ rHeight S ≠ ⊤ := by
  have hlt : rHeight S < ((k + 1 : ℕ) : ℕ∞) := lt_of_not_ge hnot
  have hle : rHeight S ≤ k :=
    Order.le_of_lt_add_one (by simpa only [Nat.cast_add, Nat.cast_one] using hlt)
  exact ⟨hle, ne_top_of_le_ne_top (ENat.natCast_ne_top k) hle⟩

private lemma fin_mk_lt {M a b : ℕ} (ha : a < M) (hb : b < M) (hab : a < b) :
    (⟨a, ha⟩ : Fin M) < ⟨b, hb⟩ := hab

private lemma strictR_mul_eq {T : Type*} [Semigroup T] {a b : T}
    (h : GreenRLE a b ∧ ¬ GreenRLE b a) : ∃ c : T, b * c = a := by
  obtain ⟨u, hu⟩ := greenRLE_iff.mp h.1
  cases u with
  | one =>
    have hEq : b = a := WithOne.coe_inj.mp ((mul_one _).symm.trans hu)
    exact False.elim (h.2 (hEq ▸ GreenRLE.refl _))
  | coe c =>
    exact ⟨c, WithOne.coe_inj.mp ((WithOne.coe_mul _ _).trans hu)⟩

private lemma exists_greenRLE_backstep_of_greenRSubsetHeight {S : Type*} [Semigroup S]
    {B : Set S} {n M shift step : ℕ} (hn_eq : greenRSubsetHeight B = n)
    (hle : step * (n - 1) < M - shift) (h0 : 0 < M) (hshift : shift < M)
    {b : Fin M → S} (hb_mem : ∀ k, b k ∈ B)
    (hb_mono : ∀ ⦃i j : Fin M⦄, i < j → GreenRLE (b i) (b j))
    (hhead : GreenRLE (b ⟨0, h0⟩) (b ⟨shift, hshift⟩) ∧
      ¬ GreenRLE (b ⟨shift, hshift⟩) (b ⟨0, h0⟩)) :
    ∃ i : ℕ, ∃ (hi : i + shift + step < M),
      GreenRLE (b ⟨i + shift + step, hi⟩) (b ⟨i + shift, by omega⟩) := by
  let T₀ : Set (GreenRPoset S) := GreenRPoset.mk '' B
  let T : Set (GreenRPoset S) := {c ∈ T₀ | GreenRPoset.mk (b ⟨0, h0⟩) < c}
  have hc₀ : GreenRPoset.mk (b ⟨0, h0⟩) ∈ T₀ := ⟨b ⟨0, h0⟩, hb_mem ⟨0, h0⟩, rfl⟩
  have hT : T.chainHeight (· < ·) ≤ (n - 1 : ℕ) :=
    chainHeight_filter_gt_le hc₀ (hn_eq ▸ le_rfl)
  let f : Fin (M - shift) → GreenRPoset S := fun k ↦
    GreenRPoset.mk (b ⟨k.1 + shift, by omega⟩)
  have hf_mem : ∀ k, f k ∈ T := fun k ↦ by
    refine ⟨⟨b ⟨k.1 + shift, by omega⟩, hb_mem _, rfl⟩, ?_⟩
    rw [GreenRPoset.lt_iff]
    by_cases hk0 : k.1 = 0
    · have hEq : (⟨k.1 + shift, by omega⟩ : Fin M) = ⟨shift, hshift⟩ :=
        Fin.ext (by dsimp only; omega)
      simpa only [f, hEq] using hhead
    · have hlt : (⟨shift, hshift⟩ : Fin M) < ⟨k.1 + shift, by omega⟩ := by
        change shift < k.1 + shift; omega
      exact greenRLT_of_greenRLT_of_greenRLE hhead (hb_mono hlt)
  have hf_mono : Monotone f := fun i j hij ↦ by
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact GreenRPoset.le_iff.mpr
        (hb_mono (fin_mk_lt (by omega) (by omega) (by change i.1 < j.1 at hlt; omega)))
  obtain ⟨i, hi, heq⟩ := exists_consecutive_eq_of_monotone hT hle hf_mem hf_mono
  refine ⟨i.1, by omega, ?_⟩
  have hEq := (heq step (by omega)).symm
  dsimp only [f] at hEq
  have hIdx : (⟨i.1 + step + shift, by omega⟩ : Fin M) = ⟨i.1 + shift + step, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  rw [hIdx] at hEq
  exact (GreenRPoset.mk_eq_mk_iff.mp hEq).1

end Helpers

/-! ### 2. Bounds for Bi-Ideals -/

section BiIdealBounds

private lemma biIdeal_head_strictR_of_kernel {S : Type*} [Semigroup S]
    (hfin : rHeight S ≠ ⊤) (B : BiIdeal S) {K : Set S} (hK : IsKernel S K)
    {b₁ b₂ b₃ : B} (h₁₂ : GreenRLE b₁ b₂ ∧ ¬ GreenRLE b₂ b₁)
    (h₂₃ : GreenRLE b₂ b₃ ∧ ¬ GreenRLE b₃ b₂) (hb₁K : (b₁ : S) ∈ K) :
    GreenRLE (b₁ : S) (b₃ : S) ∧ ¬ GreenRLE (b₃ : S) (b₁ : S) := by
  refine ⟨(biIdeal_greenRLE_val h₁₂.1).trans (biIdeal_greenRLE_val h₂₃.1), fun h₃₁ ↦ ?_⟩
  have hS_ne : Nonempty S := ⟨(b₁ : S)⟩
  have hMin := IsKernel.isMin_greenRPoset_of_rHeight_ne_top hfin hK hb₁K
  have hsq : GreenRLE (b₁ : S) ((b₁ : S) * (b₁ : S)) :=
    GreenRPoset.le_iff.mp (hMin (GreenRPoset.le_iff.mpr (greenRLE_mul_right _ _)))
  have h₃sq : GreenRLE (b₃ : S) ((b₁ : S) * (b₁ : S)) := h₃₁.trans hsq
  obtain ⟨u, hu⟩ := greenRLE_iff.mp h₃sq
  obtain ⟨c, hbc_sub⟩ := strictR_mul_eq h₂₃
  have hbc : (b₃ : S) * (c : S) = (b₂ : S) := congrArg Subtype.val hbc_sub
  let w : WithOne S := u * (c : WithOne S)
  have hmul : ((b₁ : S) : WithOne S) * (((b₁ : S) : WithOne S) * w) =
      ((b₂ : S) : WithOne S) := by
    calc ((b₁ : S) : WithOne S) * (((b₁ : S) : WithOne S) * (u * (c : WithOne S)))
        = (((((b₁ : S) * (b₁ : S) : S) : WithOne S) * u) * (c : WithOne S)) := by
            rw [WithOne.coe_mul]; simp only [mul_assoc]
      _ = ((b₃ : S) : WithOne S) * (c : WithOne S) := by rw [hu]
      _ = ((b₂ : S) : WithOne S) := by rw [← WithOne.coe_mul, hbc]
  have hmem : ∃ d ∈ B, ((b₁ : S) : WithOne S) * w = (d : WithOne S) := by
    cases u with
    | one =>
      exact ⟨(b₁ : S) * (c : S), B.mul_mem' b₁.2 c.2, by
        simp only [w, one_mul, WithOne.coe_mul]⟩
    | coe s =>
      exact ⟨(b₁ : S) * s * (c : S), B.mul_mul_mem s b₁.2 c.2, by
        simp only [w, ← WithOne.coe_mul, mul_assoc]⟩
  obtain ⟨d, hdB, hdEq⟩ := hmem
  rw [hdEq, ← WithOne.coe_mul, WithOne.coe_inj] at hmul
  refine h₁₂.2 (greenRLE_iff.mpr ⟨(⟨d, hdB⟩ : B), ?_⟩)
  rw [← WithOne.coe_mul, WithOne.coe_inj]
  exact Subtype.ext hmul

private lemma biIdeal_quad_contradiction {S : Type*} [Semigroup S] (B : BiIdeal S)
    {b₀ b₁ b₂ b₃ : B} (h₀₁ : GreenRLE b₀ b₁ ∧ ¬ GreenRLE b₁ b₀)
    (h₁₂ : GreenRLE b₁ b₂ ∧ ¬ GreenRLE b₂ b₁) (h₂₃ : GreenRLE b₂ b₃ ∧ ¬ GreenRLE b₃ b₂)
    (h₃₀ : GreenRLE (b₃ : S) (b₀ : S)) : False := by
  obtain ⟨c, hbc_sub⟩ := strictR_mul_eq h₀₁
  obtain ⟨d, hbd_sub⟩ := strictR_mul_eq h₂₃
  have hbc : (b₁ : S) * (c : S) = (b₀ : S) := congrArg Subtype.val hbc_sub
  have hbd : (b₃ : S) * (d : S) = (b₂ : S) := congrArg Subtype.val hbd_sub
  obtain ⟨v, hv⟩ := greenRLE_iff.mp h₃₀
  have hb₃ : ∃ s : S, (b₀ : S) * s = (b₃ : S) := by
    cases v with
    | one =>
      have hEq : b₀ = b₃ :=
        Subtype.ext (WithOne.coe_inj.mp ((mul_one _).symm.trans hv))
      exact False.elim (h₀₁.2 (h₁₂.1.trans (h₂₃.1.trans (hEq ▸ GreenRLE.refl _))))
    | coe s =>
      exact ⟨s, WithOne.coe_inj.mp ((WithOne.coe_mul _ _).trans hv)⟩
  obtain ⟨s, hbs⟩ := hb₃
  have hmem : c.1 * s * d.1 ∈ B := B.mul_mul_mem s c.2 d.2
  refine h₁₂.2 (greenRLE_iff.mpr ⟨(⟨c.1 * s * d.1, hmem⟩ : B), ?_⟩)
  rw [← WithOne.coe_mul, WithOne.coe_inj]
  apply Subtype.ext
  calc (b₁ : S) * (c.1 * s * d.1) = (((b₁ : S) * c.1) * s) * d.1 := by simp only [mul_assoc]
    _ = ((b₀ : S) * s) * d.1 := by rw [hbc]
    _ = (b₃ : S) * d.1 := by rw [hbs]
    _ = (b₂ : S) := hbd

/-- **Theorem**: If $S$ has finite $\mathcal{R}$-height and
$B \le S$ is a nonempty bi-ideal, then $\HR(B) \le 3n - 1$, where $n = h_\cap(B)$ is the maximum
length of a chain of $\mathcal{R}_S$-classes intersecting $B$. -/
theorem biIdeal_rHeight_le {S : Type*} [Semigroup S] (hfin : rHeight S ≠ ⊤)
    (B : BiIdeal S) [Nonempty B] :
    rHeight B ≤ 3 * greenRSubsetHeight (B : Set S) - 1 ∧ rHeight B ≠ ⊤ := by
  have hBne : (B : Set S).Nonempty := let ⟨b⟩ := ‹Nonempty B›; ⟨b.1, b.2⟩
  obtain ⟨n, hn1, hn_eq⟩ := exists_nat_greenRSubsetHeight_eq hfin hBne
  rw [hn_eq]
  have hnot : ¬ ((3 * n : ℕ) : ℕ∞) ≤ rHeight B := by
    intro hle
    obtain ⟨K, hK, b, hb₀K, hb_mono⟩ :=
      biIdeal_exists_strictMono_fin_head_mem_kernel hfin B (by omega : 1 ≤ 3 * n) hle
    have h₀₂ : GreenRLE (b ⟨0, by omega⟩ : S) (b ⟨2, by omega⟩ : S) ∧
        ¬ GreenRLE (b ⟨2, by omega⟩ : S) (b ⟨0, by omega⟩ : S) :=
      biIdeal_head_strictR_of_kernel hfin B hK
        (hb_mono (fin_mk_lt (by omega) (by omega) (by omega : 0 < 1)))
        (hb_mono (fin_mk_lt (by omega) (by omega) (by omega : 1 < 2))) hb₀K
    by_cases hn_eq1 : n = 1
    · have h2le : ((2 : ℕ) : ℕ∞) ≤ greenRSubsetHeight (B : Set S) :=
        le_greenRSubsetHeight_iff.mpr ⟨fun k ↦ if k = 0 then (b ⟨0, by omega⟩ : S) else
          (b ⟨2, by omega⟩ : S), fun k ↦ by fin_cases k <;> exact Subtype.prop _,
          fun i j hij ↦ by
            fin_cases i <;> fin_cases j
            · exact absurd hij (by decide)
            · exact h₀₂
            · exact absurd hij (by decide)
            · exact absurd hij (by decide)⟩
      rw [hn_eq, hn_eq1] at h2le
      exact absurd h2le (by decide)
    · have hn2 : 2 ≤ n := by omega
      obtain ⟨i, hi, h30⟩ := exists_greenRLE_backstep_of_greenRSubsetHeight (S := S)
        (B := (B : Set S)) (M := 3 * n) (shift := 2) (step := 3) hn_eq
        (by omega : 3 * (n - 1) < 3 * n - 2) (by omega) (by omega)
        (fun k ↦ (b k).2) (fun _ _ hij ↦ biIdeal_greenRLE_val (hb_mono hij).1) h₀₂
      exact biIdeal_quad_contradiction B
        (hb_mono (fin_mk_lt (by omega) (by omega) (by omega : i + 2 < i + 3)))
        (hb_mono (fin_mk_lt (by omega) (by omega) (by omega : i + 3 < i + 4)))
        (hb_mono (fin_mk_lt (by omega) (by omega) (by omega : i + 4 < i + 5)))
        h30
  have hle_fin := rHeight_le_of_not_le_succ (show ¬ (((3 * n - 1) + 1 : ℕ) : ℕ∞) ≤ rHeight B from
    by rwa [show (3 * n - 1) + 1 = 3 * n by omega])
  refine ⟨hle_fin.1.trans_eq ?_, hle_fin.2⟩
  norm_cast

/-- **Corollary**: For a nonempty bi-ideal $B$ of a semigroup $S$
with finite $\mathcal{R}$-height, $\HR(B) \le 3\HR(S) - 1$. -/
theorem biIdeal_rHeight_le_three_mul_rHeight_sub_one {S : Type*} [Semigroup S]
    (hfin : rHeight S ≠ ⊤) (B : BiIdeal S) [Nonempty B] :
    rHeight B ≤ 3 * rHeight S - 1 ∧ rHeight B ≠ ⊤ := by
  have ⟨h1, h2⟩ := biIdeal_rHeight_le hfin B
  refine ⟨h1.trans ?_, h2⟩
  exact tsub_le_tsub_right (mul_le_mul_right (greenRSubsetHeight_le_rHeight (B : Set S)) 3) 1

/-- **Theorem**: If $S$ has finite $\mathcal{R}$-height and a
completely simple kernel $K$, and $B \le S$ is a nonempty bi-ideal, then $\HR(B) \le 3n - 2$,
where $n = h_\cap(B)$. -/
theorem biIdeal_rHeight_le_of_isCompletelySimple_kernel {S : Type*} [Semigroup S]
    (hfin : rHeight S ≠ ⊤) {K : TwoSidedIdeal S} (hCS : IsCompletelySimple K)
    (B : BiIdeal S) [Nonempty B] :
    rHeight B ≤ 3 * greenRSubsetHeight (B : Set S) - 2 ∧ rHeight B ≠ ⊤ := by
  have hBne : (B : Set S).Nonempty := let ⟨b⟩ := ‹Nonempty B›; ⟨b.1, b.2⟩
  obtain ⟨n, hn1, hn_eq⟩ := exists_nat_greenRSubsetHeight_eq hfin hBne
  have hK : IsKernel S K := twoSidedIdeal_isKernel_of_isCompletelySimple hCS
  rw [hn_eq]
  have hnot : ¬ ((3 * n - 1 : ℕ) : ℕ∞) ≤ rHeight B := by
    intro hle
    obtain ⟨b, hb₀K, hb_mono⟩ :=
      isKernel_exists_strictMono_fin_biIdeal_head_mem hK hfin B (by omega : 1 ≤ 3 * n - 1) hle
    have h₀₁ : GreenRLE (b ⟨0, by omega⟩ : S) (b ⟨1, by omega⟩ : S) ∧
        ¬ GreenRLE (b ⟨1, by omega⟩ : S) (b ⟨0, by omega⟩ : S) := by
      have hb₀₁ := hb_mono (fin_mk_lt (by omega) (by omega) (by omega : 0 < 1))
      refine ⟨biIdeal_greenRLE_val hb₀₁.1, fun h₁₀ ↦ hb₀₁.2 ?_⟩
      have hb₁K : (b ⟨1, by omega⟩ : S) ∈ (K : Set S) := by
        obtain ⟨u, hu⟩ := greenRLE_iff.mp h₁₀
        cases u with
        | one =>
          have hEq := WithOne.coe_inj.mp ((mul_one _).symm.trans hu)
          exact hEq ▸ hb₀K
        | coe s =>
          have hmul := WithOne.coe_inj.mp ((WithOne.coe_mul _ _).trans hu)
          exact hmul ▸ K.mul_right_mem hb₀K s
      have hCS' : IsCompletelySimple (TwoSidedIdeal.ofSet (K : Set S) hK.1) := hCS
      exact ((biIdeal_greenRLE_and_greenRLT_iff_of_kernel_cs hK hCS' B hb₁K hb₀K).1).mpr h₁₀
    by_cases hn_eq1 : n = 1
    · have h2le : ((2 : ℕ) : ℕ∞) ≤ greenRSubsetHeight (B : Set S) :=
        le_greenRSubsetHeight_iff.mpr ⟨fun k ↦ if k = 0 then (b ⟨0, by omega⟩ : S) else
          (b ⟨1, by omega⟩ : S), fun k ↦ by fin_cases k <;> exact Subtype.prop _,
          fun i j hij ↦ by
            fin_cases i <;> fin_cases j
            · exact absurd hij (by decide)
            · exact h₀₁
            · exact absurd hij (by decide)
            · exact absurd hij (by decide)⟩
      rw [hn_eq, hn_eq1] at h2le
      exact absurd h2le (by decide)
    · have hn2 : 2 ≤ n := by omega
      obtain ⟨i, hi, h30⟩ := exists_greenRLE_backstep_of_greenRSubsetHeight (S := S)
        (B := (B : Set S)) (M := 3 * n - 1) (shift := 1) (step := 3) hn_eq
        (by omega : 3 * (n - 1) < (3 * n - 1) - 1) (by omega) (by omega)
        (fun k ↦ (b k).2) (fun _ _ hij ↦ biIdeal_greenRLE_val (hb_mono hij).1) h₀₁
      exact biIdeal_quad_contradiction B
        (hb_mono (fin_mk_lt (by omega) (by omega) (by omega : i + 1 < i + 2)))
        (hb_mono (fin_mk_lt (by omega) (by omega) (by omega : i + 2 < i + 3)))
        (hb_mono (fin_mk_lt (by omega) (by omega) (by omega : i + 3 < i + 4)))
        h30
  have hle_fin := rHeight_le_of_not_le_succ (show ¬ (((3 * n - 2) + 1 : ℕ) : ℕ∞) ≤ rHeight B from
    by rwa [show (3 * n - 2) + 1 = 3 * n - 1 by omega])
  refine ⟨hle_fin.1.trans_eq ?_, hle_fin.2⟩
  norm_cast

/-- **Corollary**: If $S$ has finite $\mathcal{R}$-height and a
completely simple kernel, then $\HR(B) \le 3\HR(S) - 2$ for every nonempty bi-ideal $B$. -/
theorem biIdeal_rHeight_le_three_mul_rHeight_sub_two_of_isCompletelySimple {S : Type*}
    [Semigroup S] (hfin : rHeight S ≠ ⊤) {K : TwoSidedIdeal S} (hCS : IsCompletelySimple K)
    (B : BiIdeal S) [Nonempty B] :
    rHeight B ≤ 3 * rHeight S - 2 ∧ rHeight B ≠ ⊤ := by
  have ⟨h1, h2⟩ := biIdeal_rHeight_le_of_isCompletelySimple_kernel hfin hCS B
  refine ⟨h1.trans ?_, h2⟩
  exact tsub_le_tsub_right (mul_le_mul_right (greenRSubsetHeight_le_rHeight (B : Set S)) 3) 2

/-- **Proposition**: If $S$ has finite $\mathcal{R}$-height and $B$ is a
bi-ideal in which every element has a local right identity in $B$, then $\HR(B) = h_\cap(B)$. -/
theorem prop_lri {S : Type*} [Semigroup S] (hfin : rHeight S ≠ ⊤) (B : BiIdeal S)
    (hlri : ∀ b : B, HasLocalRightIdentity b) :
    rHeight B = greenRSubsetHeight (B : Set S) ∧ rHeight B ≠ ⊤ := by
  have hEq : rHeight B = greenRSubsetHeight (B : Set S) := by
    refine ENat.eq_of_forall_natCast_le_iff fun n ↦ ?_
    rw [le_rHeight_iff, le_greenRSubsetHeight_iff]
    constructor
    · rintro ⟨f, hf⟩
      refine ⟨fun i ↦ (f i).1, fun i ↦ (f i).2, fun i j hij ↦ ?_⟩
      exact ((biIdeal_greenRLE_and_greenRLT_iff_of_lri B (hlri (f i)) (hlri (f j))).2).mp (hf hij)
    · rintro ⟨f, hfB, hf⟩
      refine ⟨fun i ↦ ⟨f i, hfB i⟩, fun i j hij ↦ ?_⟩
      exact ((biIdeal_greenRLE_and_greenRLT_iff_of_lri B
        (hlri ⟨f i, hfB i⟩) (hlri ⟨f j, hfB j⟩)).2).mpr (hf hij)
  exact ⟨hEq, hEq ▸ ne_top_of_le_ne_top hfin (greenRSubsetHeight_le_rHeight _)⟩

end BiIdealBounds

/-! ### 3. Bounds for Right, Left, and Two-Sided Ideals -/

section OneAndTwoSidedIdealBounds

private lemma rightIdeal_triple_contradiction {S : Type*} [Semigroup S] (A : RightIdeal S)
    {a₀ a₁ a₂ : A} (h₀₁ : GreenRLE a₀ a₁ ∧ ¬ GreenRLE a₁ a₀)
    (h₁₂ : GreenRLE a₁ a₂ ∧ ¬ GreenRLE a₂ a₁) (h₂₀ : GreenRLE (a₂ : S) (a₀ : S)) : False := by
  obtain ⟨u, hu⟩ := greenRLE_iff.mp h₀₁.1
  obtain ⟨v, hv⟩ := greenRLE_iff.mp h₂₀
  have ha₀ : ∃ c ∈ A, (a₁ : S) * (c : S) = (a₀ : S) := by
    cases u with
    | one =>
      have hEq := Subtype.ext (congrArg Subtype.val
        (WithOne.coe_inj.mp ((mul_one _).symm.trans hu)))
      exact False.elim (h₀₁.2 (hEq ▸ GreenRLE.refl _))
    | coe c =>
      exact ⟨c, c.2, congrArg Subtype.val (WithOne.coe_inj.mp ((WithOne.coe_mul _ _).trans hu))⟩
  obtain ⟨c, hcA, hac⟩ := ha₀
  cases v with
  | one =>
    have hEq : a₀ = a₂ := Subtype.ext (WithOne.coe_inj.mp ((mul_one _).symm.trans hv))
    exact h₀₁.2 (h₁₂.1.trans (hEq ▸ GreenRLE.refl _))
  | coe s =>
    have hcs : (a₀ : S) * s = (a₂ : S) := WithOne.coe_inj.mp ((WithOne.coe_mul _ _).trans hv)
    have hmem : c * s ∈ A := A.mul_right_mem hcA s
    refine h₁₂.2 (greenRLE_iff.mpr ⟨(⟨c * s, hmem⟩ : A), ?_⟩)
    rw [← WithOne.coe_mul, WithOne.coe_inj]
    apply Subtype.ext
    calc (a₁ : S) * (c * s) = ((a₁ : S) * c) * s := (mul_assoc _ _ _).symm
      _ = (a₀ : S) * s := by rw [hac]
      _ = (a₂ : S) := hcs

/-- **Theorem**: If $S$ has finite $\mathcal{R}$-height and
$A \le S$ is a nonempty right ideal, then $\HR(A) \le 2n - 1$, where $n = h_{\subseteq}(A)$ is the
maximum length of a chain of $\mathcal{R}_S$-classes contained in $A$. -/
theorem rightIdeal_rHeight_le {S : Type*} [Semigroup S] (hfin : rHeight S ≠ ⊤)
    (A : RightIdeal S) [Nonempty A] :
    rHeight A ≤ 2 * greenRContainedHeight (A : Set S) - 1 ∧ rHeight A ≠ ⊤ := by
  have hAne : (A : Set S).Nonempty := let ⟨a⟩ := ‹Nonempty A›; ⟨a.1, a.2⟩
  rw [A.isRightIdealSet.greenRContainedHeight_eq_greenRSubsetHeight]
  obtain ⟨n, hn1, hn_eq⟩ := exists_nat_greenRSubsetHeight_eq hfin hAne
  rw [hn_eq]
  by_cases hn_eq1 : n = 1
  · have hS_ne : Nonempty S := let ⟨a, _⟩ := hAne; ⟨a⟩
    have hR1 : rHeight A = 1 := by
      refine (rHeight_eq_one_iff_eq_sUnion_minimalRightIdeals (S := A)).mpr ?_
      refine Set.Subset.antisymm (fun x _ ↦ ?_) (Set.subset_univ _)
      have hx_min : IsMin (GreenRPoset.mk (x : S)) := by
        intro c hc
        induction c using GreenRPoset.inductionOn with | h y =>
        have hyA : y ∈ (A : Set S) := by
          obtain ⟨u, hu⟩ := greenRLE_iff.mp (GreenRPoset.le_iff.mp hc)
          cases u with
          | one =>
            rw [mul_one, WithOne.coe_inj] at hu
            exact hu ▸ x.2
          | coe s =>
            rw [← WithOne.coe_mul, WithOne.coe_inj] at hu
            exact hu ▸ A.mul_right_mem x.2 s
        by_contra hnot
        have hlt : GreenRPoset.mk y < GreenRPoset.mk (x : S) :=
          lt_of_le_of_ne hc fun hEq ↦ hnot hEq.ge
        have h2 : ((2 : ℕ) : ℕ∞) ≤ greenRSubsetHeight (A : Set S) :=
          le_greenRSubsetHeight_iff.mpr ⟨fun k ↦ if k = 0 then y else (x : S),
            fun k ↦ by fin_cases k <;> [exact hyA; exact x.2],
            fun i j hij ↦ by
              fin_cases i <;> fin_cases j
              · exact absurd hij (by decide)
              · exact GreenRPoset.lt_iff.mp hlt
              · exact absurd hij (by decide)
              · exact absurd hij (by decide)⟩
        rw [hn_eq, hn_eq1] at h2
        exact absurd h2 (by decide)
      have hR_min : IsMinimalRightIdealSet (rightPrincipalIdeal (x : S)) :=
        (isMinimalRightIdealSet_rightPrincipalIdeal_iff_isMin (x : S)).mpr hx_min
      have hRA : rightPrincipalIdeal (x : S) ⊆ (A : Set S) := fun z hz ↦ by
        obtain ⟨u, hu⟩ := greenRLE_iff.mp (mem_rightPrincipalIdeal_iff.mp hz)
        cases u with
        | one => rw [mul_one, WithOne.coe_inj] at hu; exact hu ▸ x.2
        | coe s =>
          rw [← WithOne.coe_mul, WithOne.coe_inj] at hu
          exact hu ▸ A.mul_right_mem x.2 s
      refine ⟨(Subtype.val : A → S) ⁻¹' rightPrincipalIdeal (x : S),
        hR_min.isMinimalRightIdealSet_subtype hRA, ?_⟩
      exact mem_rightPrincipalIdeal_iff.mpr (GreenRLE.refl (x : S))
    rw [hn_eq1, hR1]
    exact ⟨by decide, ENat.natCast_ne_top 1⟩
  · have hn2 : 2 ≤ n := by omega
    have hnot : ¬ ((2 * n : ℕ) : ℕ∞) ≤ rHeight A := by
      intro hle
      obtain ⟨K, hK, a, ha₀K, ha_mono⟩ :=
        biIdeal_exists_strictMono_fin_head_mem_kernel hfin A.toBiIdeal (by omega : 1 ≤ 2 * n) hle
      have h₀₁ : GreenRLE (a ⟨0, by omega⟩ : S) (a ⟨1, by omega⟩ : S) ∧
          ¬ GreenRLE (a ⟨1, by omega⟩ : S) (a ⟨0, by omega⟩ : S) := by
        have ha₀₁ := ha_mono (fin_mk_lt (by omega) (by omega) (by omega : 0 < 1))
        refine ⟨(ha₀₁.1.map ({ toFun := Subtype.val, map_mul' := fun _ _ ↦ rfl } : A →ₙ* S)),
          fun h₁₀ ↦ ha₀₁.2 ?_⟩
        have hS_ne : Nonempty S := ⟨(a ⟨0, by omega⟩ : S)⟩
        have hMin := IsKernel.isMin_greenRPoset_of_rHeight_ne_top hfin hK ha₀K
        have hsq : GreenRLE (a ⟨0, by omega⟩ : S)
            ((a ⟨0, by omega⟩ : S) * (a ⟨0, by omega⟩ : S)) :=
          GreenRPoset.le_iff.mp (hMin (GreenRPoset.le_iff.mpr (greenRLE_mul_right _ _)))
        have h₁sq : GreenRLE (a ⟨1, by omega⟩ : S)
            ((a ⟨0, by omega⟩ : S) * (a ⟨0, by omega⟩ : S)) := h₁₀.trans hsq
        obtain ⟨u, hu⟩ := greenRLE_iff.mp h₁sq
        cases u with
        | one =>
          have hEq := WithOne.coe_inj.mp ((mul_one _).symm.trans hu)
          refine greenRLE_iff.mpr ⟨a ⟨0, by omega⟩, ?_⟩
          rw [← WithOne.coe_mul, WithOne.coe_inj]
          exact Subtype.ext hEq
        | coe s =>
          have hEq := WithOne.coe_inj.mp ((WithOne.coe_mul _ _).trans hu)
          have ha₀A : (a ⟨0, by omega⟩ : S) ∈ A := A.mem_toBiIdeal.mp (a ⟨0, by omega⟩).2
          have hmem : (a ⟨0, by omega⟩ : S) * s ∈ A.toBiIdeal :=
            A.mem_toBiIdeal.mpr (A.mul_right_mem ha₀A s)
          refine greenRLE_iff.mpr ⟨(⟨(a ⟨0, by omega⟩ : S) * s, hmem⟩ : A.toBiIdeal), ?_⟩
          rw [← WithOne.coe_mul, WithOne.coe_inj]
          apply Subtype.ext
          change (a ⟨0, by omega⟩ : S) * ((a ⟨0, by omega⟩ : S) * s) = (a ⟨1, by omega⟩ : S)
          rw [← mul_assoc]
          exact hEq
      obtain ⟨i, hi, h20⟩ := exists_greenRLE_backstep_of_greenRSubsetHeight (S := S)
        (B := (A : Set S)) (M := 2 * n) (shift := 1) (step := 2) hn_eq
        (by omega : 2 * (n - 1) < 2 * n - 1) (by omega) (by omega)
        (fun k ↦ (a k).2)
        (fun _ _ hij ↦
          (ha_mono hij).1.map ({ toFun := Subtype.val, map_mul' := fun _ _ ↦ rfl } : A →ₙ* S))
        h₀₁
      exact rightIdeal_triple_contradiction A
        (ha_mono (fin_mk_lt (by omega) (by omega) (by omega : i + 1 < i + 2)))
        (ha_mono (fin_mk_lt (by omega) (by omega) (by omega : i + 2 < i + 3)))
        h20
    have hle_fin := rHeight_le_of_not_le_succ (show ¬ (((2 * n - 1) + 1 : ℕ) : ℕ∞) ≤ rHeight A
      from by rwa [show (2 * n - 1) + 1 = 2 * n by omega])
    refine ⟨hle_fin.1.trans_eq ?_, hle_fin.2⟩
    norm_cast

/-- **Corollary**: For a nonempty right ideal $A$ of a semigroup
$S$ with finite $\mathcal{R}$-height, $\HR(A) \le 2\HR(S) - 1$. -/
theorem rightIdeal_rHeight_le_two_mul_rHeight_sub_one {S : Type*} [Semigroup S]
    (hfin : rHeight S ≠ ⊤) (A : RightIdeal S) [Nonempty A] :
    rHeight A ≤ 2 * rHeight S - 1 ∧ rHeight A ≠ ⊤ := by
  have ⟨h1, h2⟩ := rightIdeal_rHeight_le hfin A
  refine ⟨h1.trans ?_, h2⟩
  have hle : greenRContainedHeight (A : Set S) ≤ rHeight S :=
    (greenRContainedHeight_le_greenRSubsetHeight _).trans (greenRSubsetHeight_le_rHeight _)
  exact tsub_le_tsub_right (mul_le_mul_right hle 2) 1

private lemma leftIdeal_triple_contradiction {S : Type*} [Semigroup S] (A : LeftIdeal S)
    {a₀ a₁ a₂ : A} (h₀₁ : GreenRLE a₀ a₁ ∧ ¬ GreenRLE a₁ a₀)
    (h₁₂ : GreenRLE a₁ a₂ ∧ ¬ GreenRLE a₂ a₁) (h₂₀ : GreenRLE (a₂ : S) (a₀ : S)) : False := by
  obtain ⟨u, hu⟩ := greenRLE_iff.mp h₁₂.1
  obtain ⟨v, hv⟩ := greenRLE_iff.mp h₂₀
  have ha₁ : ∃ c ∈ A, (a₂ : S) * (c : S) = (a₁ : S) := by
    cases u with
    | one =>
      have hEq := Subtype.ext (congrArg Subtype.val
        (WithOne.coe_inj.mp ((mul_one _).symm.trans hu)))
      exact False.elim (h₁₂.2 (hEq ▸ GreenRLE.refl _))
    | coe c =>
      exact ⟨c, c.2, congrArg Subtype.val (WithOne.coe_inj.mp ((WithOne.coe_mul _ _).trans hu))⟩
  obtain ⟨c, hcA, hac⟩ := ha₁
  cases v with
  | one =>
    have hEq : a₀ = a₂ := Subtype.ext (WithOne.coe_inj.mp ((mul_one _).symm.trans hv))
    exact h₀₁.2 (h₁₂.1.trans (hEq ▸ GreenRLE.refl _))
  | coe s =>
    have hcs : (a₀ : S) * s = (a₂ : S) := WithOne.coe_inj.mp ((WithOne.coe_mul _ _).trans hv)
    have hmem : s * c ∈ A := A.mul_left_mem s hcA
    refine h₀₁.2 (greenRLE_iff.mpr ⟨(⟨s * c, hmem⟩ : A), ?_⟩)
    rw [← WithOne.coe_mul, WithOne.coe_inj]
    apply Subtype.ext
    calc (a₀ : S) * (s * c) = ((a₀ : S) * s) * c := (mul_assoc _ _ _).symm
      _ = (a₂ : S) * c := by rw [hcs]
      _ = (a₁ : S) := hac

/-- **Theorem**: If $S$ has finite $\mathcal{R}$-height and
$A \le S$ is a nonempty left ideal, then $\HR(A) \le 2n$, where $n = h_\cap(A)$ is the maximum
length of a chain of $\mathcal{R}_S$-classes intersecting $A$. -/
theorem leftIdeal_rHeight_le {S : Type*} [Semigroup S] (hfin : rHeight S ≠ ⊤)
    (A : LeftIdeal S) [Nonempty A] :
    rHeight A ≤ 2 * greenRSubsetHeight (A : Set S) ∧ rHeight A ≠ ⊤ := by
  have hAne : (A : Set S).Nonempty := let ⟨a⟩ := ‹Nonempty A›; ⟨a.1, a.2⟩
  obtain ⟨n, hn1, hn_eq⟩ := exists_nat_greenRSubsetHeight_eq hfin hAne
  rw [hn_eq]
  have hnot : ¬ ((2 * n + 1 : ℕ) : ℕ∞) ≤ rHeight A := by
    intro hle
    obtain ⟨a, ha_mono⟩ := le_rHeight_iff.mp hle
    let f : Fin (2 * n + 1) → GreenRPoset S := fun k ↦ GreenRPoset.mk (a k : S)
    have hf_mem : ∀ k, f k ∈ GreenRPoset.mk '' (A : Set S) := fun k ↦ ⟨(a k : S), (a k).2, rfl⟩
    have hf_mono : Monotone f := greenRLE_chain_monotone (fun k ↦ (a k : S)) fun _ _ hij ↦
      (ha_mono hij).1.map ({ toFun := Subtype.val, map_mul' := fun _ _ ↦ rfl } : A →ₙ* S)
    obtain ⟨i, hi, heq⟩ := exists_consecutive_eq_of_monotone (hn_eq ▸ le_rfl)
      (by omega : 2 * n < 2 * n + 1) hf_mem hf_mono
    have h20 : GreenRLE (a ⟨i.1 + 2, by omega⟩ : S) (a i : S) := by
      have hEq := (heq 2 (by omega)).symm
      change GreenRPoset.mk (a ⟨i.1 + 2, by omega⟩ : S) = GreenRPoset.mk (a i : S) at hEq
      exact (GreenRPoset.mk_eq_mk_iff.mp hEq).1
    exact leftIdeal_triple_contradiction A
      (ha_mono (fin_mk_lt (by omega) (by omega) (by omega : i.1 < i.1 + 1)))
      (ha_mono (fin_mk_lt (by omega) (by omega) (by omega : i.1 + 1 < i.1 + 2)))
      h20
  have hle_fin := rHeight_le_of_not_le_succ hnot
  refine ⟨hle_fin.1.trans_eq ?_, hle_fin.2⟩
  norm_cast

/-- **Corollary**: For a nonempty left ideal $A$ of a semigroup
$S$ with finite $\mathcal{R}$-height, $\HR(A) \le 2\HR(S)$. -/
theorem leftIdeal_rHeight_le_two_mul_rHeight {S : Type*} [Semigroup S]
    (hfin : rHeight S ≠ ⊤) (A : LeftIdeal S) [Nonempty A] :
    rHeight A ≤ 2 * rHeight S ∧ rHeight A ≠ ⊤ := by
  have ⟨h1, h2⟩ := leftIdeal_rHeight_le hfin A
  exact ⟨h1.trans (mul_le_mul_right (greenRSubsetHeight_le_rHeight (A : Set S)) 2), h2⟩

/-- **Theorem**: If $S$ has finite $\mathcal{R}$-height and a
completely simple kernel $K$, and $A \le S$ is a nonempty left ideal, then $\HR(A) \le 2n - 1$,
where $n = h_\cap(A)$. -/
theorem leftIdeal_rHeight_le_of_isCompletelySimple_kernel {S : Type*} [Semigroup S]
    (hfin : rHeight S ≠ ⊤) {K : TwoSidedIdeal S} (hCS : IsCompletelySimple K)
    (A : LeftIdeal S) [Nonempty A] :
    rHeight A ≤ 2 * greenRSubsetHeight (A : Set S) - 1 ∧ rHeight A ≠ ⊤ := by
  have hAne : (A : Set S).Nonempty := let ⟨a⟩ := ‹Nonempty A›; ⟨a.1, a.2⟩
  obtain ⟨n, hn1, hn_eq⟩ := exists_nat_greenRSubsetHeight_eq hfin hAne
  have hK : IsKernel S K := twoSidedIdeal_isKernel_of_isCompletelySimple hCS
  rw [hn_eq]
  have hnot : ¬ ((2 * n : ℕ) : ℕ∞) ≤ rHeight A := by
    intro hle
    obtain ⟨a, ha₀K, ha_mono⟩ := isKernel_exists_strictMono_fin_biIdeal_head_mem
      hK hfin A.toBiIdeal (by omega : 1 ≤ 2 * n) hle
    have h₀₁ : GreenRLE (a ⟨0, by omega⟩ : S) (a ⟨1, by omega⟩ : S) ∧
        ¬ GreenRLE (a ⟨1, by omega⟩ : S) (a ⟨0, by omega⟩ : S) := by
      have ha₀₁ := ha_mono (fin_mk_lt (by omega) (by omega) (by omega : 0 < 1))
      refine ⟨ha₀₁.1.map ({ toFun := Subtype.val, map_mul' := fun _ _ ↦ rfl } : A →ₙ* S),
        fun h₁₀ ↦ ha₀₁.2 ?_⟩
      have ha₁K : (a ⟨1, by omega⟩ : S) ∈ (K : Set S) := by
        obtain ⟨u, hu⟩ := greenRLE_iff.mp h₁₀
        cases u with
        | one => exact (WithOne.coe_inj.mp ((mul_one _).symm.trans hu)) ▸ ha₀K
        | coe s => exact (WithOne.coe_inj.mp ((WithOne.coe_mul _ _).trans hu)) ▸
            K.mul_right_mem ha₀K s
      have hCS' : IsCompletelySimple (TwoSidedIdeal.ofSet (K : Set S) hK.1) := hCS
      exact ((biIdeal_greenRLE_and_greenRLT_iff_of_kernel_cs
        hK hCS' A.toBiIdeal ha₁K ha₀K).1).mpr h₁₀
    by_cases hn_eq1 : n = 1
    · have h2le : ((2 : ℕ) : ℕ∞) ≤ greenRSubsetHeight (A : Set S) :=
        le_greenRSubsetHeight_iff.mpr ⟨fun k ↦ if k = 0 then (a ⟨0, by omega⟩ : S) else
          (a ⟨1, by omega⟩ : S), fun k ↦ by fin_cases k <;> exact Subtype.prop _,
          fun i j hij ↦ by
            fin_cases i <;> fin_cases j
            · exact absurd hij (by decide)
            · exact h₀₁
            · exact absurd hij (by decide)
            · exact absurd hij (by decide)⟩
      rw [hn_eq, hn_eq1] at h2le
      exact absurd h2le (by decide)
    · have hn2 : 2 ≤ n := by omega
      obtain ⟨i, hi, h20⟩ := exists_greenRLE_backstep_of_greenRSubsetHeight (S := S)
        (B := (A : Set S)) (M := 2 * n) (shift := 1) (step := 2) hn_eq
        (by omega : 2 * (n - 1) < 2 * n - 1) (by omega) (by omega)
        (fun k ↦ (a k).2)
        (fun _ _ hij ↦
          (ha_mono hij).1.map ({ toFun := Subtype.val, map_mul' := fun _ _ ↦ rfl } : A →ₙ* S))
        h₀₁
      exact leftIdeal_triple_contradiction A
        (ha_mono (fin_mk_lt (by omega) (by omega) (by omega : i + 1 < i + 2)))
        (ha_mono (fin_mk_lt (by omega) (by omega) (by omega : i + 2 < i + 3)))
        h20
  have hle_fin := rHeight_le_of_not_le_succ (show ¬ (((2 * n - 1) + 1 : ℕ) : ℕ∞) ≤ rHeight A
    from by rwa [show (2 * n - 1) + 1 = 2 * n by omega])
  refine ⟨hle_fin.1.trans_eq ?_, hle_fin.2⟩
  norm_cast

/-- **Corollary**: If $S$ has finite $\mathcal{R}$-height and a
completely simple kernel, then $\HR(A) \le 2\HR(S) - 1$ for every nonempty left ideal $A$. -/
theorem leftIdeal_rHeight_le_two_mul_rHeight_sub_one_of_isCompletelySimple {S : Type*}
    [Semigroup S] (hfin : rHeight S ≠ ⊤) {K : TwoSidedIdeal S} (hCS : IsCompletelySimple K)
    (A : LeftIdeal S) [Nonempty A] :
    rHeight A ≤ 2 * rHeight S - 1 ∧ rHeight A ≠ ⊤ := by
  have ⟨h1, h2⟩ := leftIdeal_rHeight_le_of_isCompletelySimple_kernel hfin hCS A
  exact ⟨h1.trans
    (tsub_le_tsub_right (mul_le_mul_right (greenRSubsetHeight_le_rHeight (A : Set S)) 2) 1), h2⟩

/-- **Proposition**: If $S$ has finite $\mathcal{R}$-height and $A$
is a left ideal of $S$ contained in the set of regular elements of $S$, then $\HR(A) = h_\cap(A)$.
-/
theorem leftIdeal_rHeight_eq_of_subset_regular {S : Type*} [Semigroup S]
    (hfin : rHeight S ≠ ⊤) (A : LeftIdeal S)
    (hreg : ∀ a : S, a ∈ A → IsVonNeumannRegularElem a) :
    rHeight A = greenRSubsetHeight (A : Set S) ∧ rHeight A ≠ ⊤ := by
  refine prop_lri hfin A.toBiIdeal fun a ↦ ?_
  obtain ⟨x, hx⟩ := hreg a.1 a.2
  refine ⟨⟨x * a.1, A.mul_left_mem x (A.mem_toBiIdeal.mp a.2)⟩, Subtype.ext ?_⟩
  change (a : S) * (x * (a : S)) = (a : S)
  rw [← mul_assoc]
  exact hx.eq

/-- **Example (`\label{ex:Brandt}` and `\label{fig:Brandt}`)**: The $5$-element Brandt semigroup
$S = \mathcal{B}^0(1, \{0, 1\})$ is regular (`IsRegular S`) with $\HR(S) = 2$, while its
principal right ideal $A = (0, (), 0) S^1 = \{(0, (), 0), (0, (), 1), 0\}$ satisfies
$\HR(A) = 3 > 2 = h_\cap(A)$, showing that Proposition `\label{prop:left ideal,reg}` fails for
right ideals. Also witnesses the $\mathcal{R}_S$-classes (`{(0,(),0),(0,(),1)}`,
`{(1,(),0),(1,(),1)}`, `{0}`) and the strict chain `0 <_A (0,(),1) <_A (0,(),0)` depicted in
Figure `\label{fig:Brandt}`. -/
theorem ex_brandt_counterexample :
    let S := BrandtSemigroup Unit (Fin 2)
    let A := RightIdeal.principal (BrandtSemigroup.mk (0 : Fin 2) () 0 : S)
    Nat.card S = 5 ∧ IsRegular S ∧ (∀ a : S, a ∈ A → IsVonNeumannRegularElem a) ∧
      (∀ x : S, x ∈ A ↔ x = BrandtSemigroup.mk 0 () 0 ∨ x = BrandtSemigroup.mk 0 () 1 ∨
        x = 0) ∧
      (GreenR (BrandtSemigroup.mk (0 : Fin 2) () 0) (BrandtSemigroup.mk 0 () 1) ∧
        GreenR (BrandtSemigroup.mk (1 : Fin 2) () 0) (BrandtSemigroup.mk 1 () 1) ∧
        ¬ GreenR (BrandtSemigroup.mk (0 : Fin 2) () 0) (BrandtSemigroup.mk 1 () 0)) ∧
      (∃ a0 a01 a00 : A, a0.1 = (0 : S) ∧ a01.1 = BrandtSemigroup.mk 0 () 1 ∧
        a00.1 = BrandtSemigroup.mk 0 () 0 ∧
        (GreenRLE a0 a01 ∧ ¬ GreenRLE a01 a0) ∧
        (GreenRLE a01 a00 ∧ ¬ GreenRLE a00 a01)) ∧
      rHeight S = 2 ∧ greenRSubsetHeight (A : Set S) = 2 ∧ rHeight A = 3 := by
  intro S A
  have hcard : Nat.card S = 5 := by
    let e : S ≃ Unit ⊕ (Fin 2 × Fin 2) :=
      { toFun
          | .zero => Sum.inl ()
          | .mk i _ j => Sum.inr (i, j)
        invFun
          | Sum.inl () => .zero
          | Sum.inr (i, j) => .mk i () j
        left_inv x := by cases x with | zero => rfl | mk i u j => cases u; rfl
        right_inv x := by rcases x with ⟨⟩ | ⟨i, j⟩ <;> rfl }
    rw [Nat.card_congr e, Nat.card_sum, Nat.card_eq_fintype_card, Fintype.card_unit,
      Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]
  have hreg : IsRegular S := fun a ↦ ⟨star a, InverseSemigroup.mul_star_mul_self a⟩
  have hAmem : ∀ x : S, x ∈ A ↔
      x = BrandtSemigroup.mk 0 () 0 ∨ x = BrandtSemigroup.mk 0 () 1 ∨ x = 0 := by
    intro x
    change GreenRLE x (BrandtSemigroup.mk (0 : Fin 2) () 0) ↔ _
    cases x with
    | zero =>
      rw [← BrandtSemigroup.zero_def]
      exact ⟨fun _ ↦ Or.inr (Or.inr rfl), fun _ ↦ BrandtSemigroup.zero_greenRLE _⟩
    | mk i u j =>
      cases u
      rw [BrandtSemigroup.greenRLE_mk_iff]
      fin_cases i <;> fin_cases j <;> simp only [exists_const] <;> decide
  have hfigS : GreenR (BrandtSemigroup.mk (0 : Fin 2) () 0) (BrandtSemigroup.mk 0 () 1) ∧
      GreenR (BrandtSemigroup.mk (1 : Fin 2) () 0) (BrandtSemigroup.mk 1 () 1) ∧
      ¬ GreenR (BrandtSemigroup.mk (0 : Fin 2) () 0) (BrandtSemigroup.mk 1 () 0) := by
    refine ⟨BrandtSemigroup.greenR_mk_iff.mpr rfl, BrandtSemigroup.greenR_mk_iff.mpr rfl, ?_⟩
    rw [BrandtSemigroup.greenR_mk_iff]
    decide
  let a0 : A := ⟨0, (hAmem 0).mpr (Or.inr (Or.inr rfl))⟩
  let a01 : A := ⟨BrandtSemigroup.mk 0 () 1, (hAmem _).mpr (Or.inr (Or.inl rfl))⟩
  let a00 : A := ⟨BrandtSemigroup.mk 0 () 0, (hAmem _).mpr (Or.inl rfl)⟩
  have hfigA : ∃ x0 x01 x00 : A, x0.1 = (0 : S) ∧ x01.1 = BrandtSemigroup.mk 0 () 1 ∧
      x00.1 = BrandtSemigroup.mk 0 () 0 ∧
      (GreenRLE x0 x01 ∧ ¬ GreenRLE x01 x0) ∧
      (GreenRLE x01 x00 ∧ ¬ GreenRLE x00 x01) := by
    refine ⟨a0, a01, a00, rfl, rfl, rfl, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · refine greenRLE_iff.mpr ⟨a0, ?_⟩
      rw [← WithOne.coe_mul, WithOne.coe_inj]
      exact Subtype.ext (BrandtSemigroup.mul_zero _)
    · rintro ⟨u, hu⟩
      cases u with
      | one =>
        have hEq := congrArg Subtype.val (WithOne.coe_inj.mp ((mul_one _).symm.trans hu))
        exact BrandtSemigroup.zero_ne_mk 0 () 1 hEq
      | coe b =>
        have hEq := congrArg Subtype.val (WithOne.coe_inj.mp ((WithOne.coe_mul a0 b).trans hu))
        change (0 : S) * b.1 = BrandtSemigroup.mk 0 () 1 at hEq
        rw [BrandtSemigroup.zero_mul] at hEq
        exact BrandtSemigroup.zero_ne_mk 0 () 1 hEq
    · refine greenRLE_iff.mpr ⟨a01, ?_⟩
      rw [← WithOne.coe_mul, WithOne.coe_inj]
      exact Subtype.ext (BrandtSemigroup.mk_mul_mk_same 0 0 1 () ())
    · rintro ⟨u, hu⟩
      cases u with
      | one =>
        have hEq := congrArg Subtype.val (WithOne.coe_inj.mp ((mul_one _).symm.trans hu))
        cases hEq
      | coe b =>
        have hEq := congrArg Subtype.val (WithOne.coe_inj.mp ((WithOne.coe_mul a01 b).trans hu))
        rcases (hAmem b.1).mp b.2 with hb | hb | hb <;>
          change BrandtSemigroup.mk 0 () 1 * b.1 = BrandtSemigroup.mk 0 () 0 at hEq <;>
          rw [hb] at hEq
        · rw [BrandtSemigroup.mk_mul_mk_of_ne (by decide)] at hEq; cases hEq
        · rw [BrandtSemigroup.mk_mul_mk_of_ne (by decide)] at hEq; cases hEq
        · rw [BrandtSemigroup.mul_zero] at hEq; cases hEq
  have hw := BrandtSemigroup.witness_brandt_unit_fin2
  have hsub_h : greenRSubsetHeight (A : Set S) = 2 := by
    refine le_antisymm ((greenRSubsetHeight_le_rHeight _).trans_eq hw.2.1) ?_
    refine le_greenRSubsetHeight_iff.mpr ⟨fun k ↦ if k = 0 then (0 : S) else
        BrandtSemigroup.mk 0 () 0,
      fun k ↦ by fin_cases k <;> exact (hAmem _).mpr (by simp),
      fun i j hij ↦ by
        fin_cases i <;> fin_cases j
        · exact absurd hij (by decide)
        · exact BrandtSemigroup.zero_greenRLT_mk 0 () 0
        · exact absurd hij (by decide)
        · exact absurd hij (by decide)⟩
  exact ⟨hcard, hreg, fun a _ ↦ hreg a, hAmem, hfigS, hfigA, hw.2.1, hsub_h, hw.2.2⟩

private lemma twoSidedIdeal_pair_contradiction {S : Type*} [Semigroup S] (A : TwoSidedIdeal S)
    {a₀ a₁ : A} (h₀₁ : GreenRLE a₀ a₁ ∧ ¬ GreenRLE a₁ a₀)
    (h₁₀ : GreenRLE (a₁ : S) (a₀ : S)) : False := by
  obtain ⟨u, hu⟩ := greenRLE_iff.mp h₀₁.1
  obtain ⟨v, hv⟩ := greenRLE_iff.mp h₁₀
  have ha₀ : ∃ c ∈ A, (a₁ : S) * (c : S) = (a₀ : S) := by
    cases u with
    | one =>
      have hEq := Subtype.ext (congrArg Subtype.val
        (WithOne.coe_inj.mp ((mul_one _).symm.trans hu)))
      exact False.elim (h₀₁.2 (hEq ▸ GreenRLE.refl _))
    | coe c =>
      exact ⟨c, c.2, congrArg Subtype.val (WithOne.coe_inj.mp ((WithOne.coe_mul _ _).trans hu))⟩
  obtain ⟨c, hcA, hac⟩ := ha₀
  cases v with
  | one =>
    have hEq : a₀ = a₁ := Subtype.ext (WithOne.coe_inj.mp ((mul_one _).symm.trans hv))
    exact h₀₁.2 (hEq ▸ GreenRLE.refl _)
  | coe s =>
    have hcs : (a₀ : S) * s = (a₁ : S) := WithOne.coe_inj.mp ((WithOne.coe_mul _ _).trans hv)
    have hmem : s * c * s ∈ A := A.mul_right_mem (A.mul_left_mem s hcA) s
    refine h₀₁.2 (greenRLE_iff.mpr ⟨(⟨s * c * s, hmem⟩ : A), ?_⟩)
    rw [← WithOne.coe_mul, WithOne.coe_inj]
    apply Subtype.ext
    calc (a₀ : S) * (s * c * s) = (((a₀ : S) * s) * c) * s := by simp only [mul_assoc]
      _ = ((a₁ : S) * c) * s := by rw [hcs]
      _ = (a₀ : S) * s := by rw [hac]
      _ = (a₁ : S) := hcs

/-- **Theorem**: If $S$ has finite $\mathcal{R}$-height and $A \le S$
is a two-sided ideal, then $\HR(A) \le n$, where $n = h_{\subseteq}(A)$ is the maximum length of a
chain of $\mathcal{R}_S$-classes contained in $A$. -/
theorem twoSidedIdeal_rHeight_le {S : Type*} [Semigroup S] (hfin : rHeight S ≠ ⊤)
    (A : TwoSidedIdeal S) :
    rHeight A ≤ greenRContainedHeight (A : Set S) ∧ rHeight A ≠ ⊤ := by
  by_cases hAne : (A : Set S).Nonempty
  · have hAR : IsRightIdealSet (A : Set S) := A.toRightIdeal.isRightIdealSet
    rw [hAR.greenRContainedHeight_eq_greenRSubsetHeight]
    obtain ⟨n, hn1, hn_eq⟩ := exists_nat_greenRSubsetHeight_eq hfin hAne
    rw [hn_eq]
    have hnot : ¬ ((n + 1 : ℕ) : ℕ∞) ≤ rHeight A := by
      intro hle
      obtain ⟨a, ha_mono⟩ := le_rHeight_iff.mp hle
      let f : Fin (n + 1) → GreenRPoset S := fun k ↦ GreenRPoset.mk (a k : S)
      have hf_mem : ∀ k, f k ∈ GreenRPoset.mk '' (A : Set S) := fun k ↦ ⟨(a k : S), (a k).2, rfl⟩
      have hf_mono : Monotone f := greenRLE_chain_monotone (fun k ↦ (a k : S)) fun _ _ hij ↦
        (ha_mono hij).1.map ({ toFun := Subtype.val, map_mul' := fun _ _ ↦ rfl } : A →ₙ* S)
      obtain ⟨i, hi, heq⟩ := exists_consecutive_eq_of_monotone (hn_eq ▸ le_rfl)
        (by omega : 1 * n < n + 1) hf_mem hf_mono
      have h10 : GreenRLE (a ⟨i.1 + 1, by omega⟩ : S) (a i : S) := by
        have hEq := (heq 1 (by omega)).symm
        change GreenRPoset.mk (a ⟨i.1 + 1, by omega⟩ : S) = GreenRPoset.mk (a i : S) at hEq
        exact (GreenRPoset.mk_eq_mk_iff.mp hEq).1
      exact twoSidedIdeal_pair_contradiction A
        (ha_mono (fin_mk_lt (by omega) (by omega) (by omega : i.1 < i.1 + 1)))
        h10
    have hle_fin := rHeight_le_of_not_le_succ hnot
    exact ⟨hle_fin.1, hle_fin.2⟩
  · have hEmpty : IsEmpty A := ⟨fun a ↦ hAne ⟨a.1, a.2⟩⟩
    have h0 : rHeight A = 0 := by
      rw [rHeight_def, Set.chainHeight_eq_zero_iff]
      ext c
      simp only [Set.mem_univ, Set.mem_empty_iff_false, iff_false]
      exact c.inductionOn fun a ↦ hEmpty.elim a
    rw [h0]
    exact ⟨bot_le, by simp⟩

/-- **Corollary**: For any two-sided ideal $A$ of a semigroup $S$
with finite $\mathcal{R}$-height, $\HR(A) \le \HR(S)$. -/
theorem twoSidedIdeal_rHeight_le_rHeight {S : Type*} [Semigroup S] (hfin : rHeight S ≠ ⊤)
    (A : TwoSidedIdeal S) : rHeight A ≤ rHeight S :=
  (twoSidedIdeal_rHeight_le hfin A).1.trans
    ((greenRContainedHeight_le_greenRSubsetHeight _).trans (greenRSubsetHeight_le_rHeight _))

/-! ### 4. Section 3 Null-Ideal Extension Example -/

/-- The semigroup $S = T \cup N$ extending a semigroup $T$ by a null ideal
$N = \{x_a : a \in T\} \cup \{0\}$ with $a x_b = x_a b = x_{ab}$, $N^2 = \{0\}$, and absorbing
$0$. -/
inductive NullIdealExtension (T : Type*) : Type _
  /-- An element $a \in T$. -/
  | base (a : T) : NullIdealExtension T
  /-- A shadow element $x_a \in N$ indexed by $a \in T$. -/
  | nul (a : T) : NullIdealExtension T
  /-- The zero element $0 \in N$. -/
  | zero : NullIdealExtension T
  deriving DecidableEq

namespace NullIdealExtension

section Ops

variable {T : Type*} [Semigroup T]

/-- Multiplication on `NullIdealExtension T`. -/
def mul : NullIdealExtension T → NullIdealExtension T → NullIdealExtension T
  | base a, base b => base (a * b)
  | base a, nul b => nul (a * b)
  | nul a, base b => nul (a * b)
  | _, _ => zero

instance instMul : Mul (NullIdealExtension T) := ⟨mul⟩

lemma mul_def (x y : NullIdealExtension T) : x * y = mul x y := rfl
@[simp, grind =] lemma base_mul_base (a b : T) : base a * base b = base (a * b) := by rfl
@[simp, grind =] lemma base_mul_nul (a b : T) : base a * nul b = nul (a * b) := by rfl
@[simp, grind =] lemma nul_mul_base (a b : T) : nul a * base b = nul (a * b) := by rfl
@[simp, grind =] lemma nul_mul_nul (a b : T) : (nul a : NullIdealExtension T) * nul b = zero := by
  rfl
@[simp, grind =] lemma zero_mul' (x : NullIdealExtension T) : zero * x = zero := by
  cases x <;> rfl
@[simp, grind =] lemma mul_zero' (x : NullIdealExtension T) : x * zero = zero := by
  cases x <;> rfl

instance instSemigroup : Semigroup (NullIdealExtension T) where
  mul := (· * ·)
  mul_assoc x y z := by
    cases x <;> cases y <;> cases z <;> simp only [mul_def, mul, mul_assoc]

end Ops

/-- The null ideal $N = \{x_a : a \in T\} \cup \{0\}$ as a bundled two-sided ideal of
`NullIdealExtension T`. -/
def nullIdeal (T : Type*) [Semigroup T] : TwoSidedIdeal (NullIdealExtension T) where
  carrier := {x | x = zero ∨ ∃ a : T, x = nul a}
  mul_mem' {x y} hx _ := by
    rcases hx with rfl | ⟨a, rfl⟩
    · exact Or.inl (zero_mul' y)
    · cases y with
      | base b => exact Or.inr ⟨a * b, rfl⟩
      | nul _ => exact Or.inl rfl
      | zero => exact Or.inl rfl
  mul_left_mem' s {x} hx := by
    rcases hx with rfl | ⟨a, rfl⟩
    · exact Or.inl (mul_zero' s)
    · cases s with
      | base b => exact Or.inr ⟨b * a, rfl⟩
      | nul _ => exact Or.inl rfl
      | zero => exact Or.inl rfl
  mul_right_mem' {x} s hx := by
    rcases hx with rfl | ⟨a, rfl⟩
    · exact Or.inl (zero_mul' s)
    · cases s with
      | base b => exact Or.inr ⟨a * b, rfl⟩
      | nul _ => exact Or.inl rfl
      | zero => exact Or.inl rfl

section Properties

variable {T : Type*} [Semigroup T]

@[simp, grind =] theorem mem_nullIdeal_iff {x : NullIdealExtension T} :
    x ∈ nullIdeal T ↔ x = zero ∨ ∃ a : T, x = nul a := Iff.rfl

theorem greenRLE_nul_iff {a b : T} :
    GreenRLE (nul a : NullIdealExtension T) (nul b) ↔ GreenRLE a b := by
  constructor
  · rintro ⟨u, hu⟩
    cases u with
    | one =>
      have hEq : b = a := by
        have := WithOne.coe_inj.mp
          ((mul_one ((nul b : NullIdealExtension T) : WithOne (NullIdealExtension T))).symm.trans
            hu)
        cases this; rfl
      exact hEq ▸ GreenRLE.refl a
    | coe s =>
      have hmul := WithOne.coe_inj.mp ((WithOne.coe_mul (nul b) s).trans hu)
      cases s with
      | base c =>
        change nul (b * c) = nul a at hmul
        cases hmul
        exact greenRLE_mul_right b c
      | nul _ => change zero = nul a at hmul; cases hmul
      | zero => change zero = nul a at hmul; cases hmul
  · rintro ⟨u, hu⟩
    cases u with
    | one =>
      have hEq := WithOne.coe_inj.mp ((mul_one (b : WithOne T)).symm.trans hu)
      exact hEq ▸ GreenRLE.refl _
    | coe c =>
      have hmul := WithOne.coe_inj.mp ((WithOne.coe_mul b c).trans hu)
      refine greenRLE_iff.mpr ⟨(base c : NullIdealExtension T), ?_⟩
      rw [← WithOne.coe_mul, WithOne.coe_inj]
      change nul (b * c) = nul a
      rw [hmul]

theorem zero_greenRLT_nul (a : T) :
    GreenRLE (zero : NullIdealExtension T) (nul a) ∧
      ¬ GreenRLE (nul a : NullIdealExtension T) zero := by
  refine ⟨greenRLE_iff.mpr ⟨(zero : NullIdealExtension T), by
      rw [← WithOne.coe_mul, mul_zero']⟩, fun h ↦ ?_⟩
  obtain ⟨u, hu⟩ := greenRLE_iff.mp h
  cases u with
  | one =>
    have hEq := WithOne.coe_inj.mp
      ((mul_one ((zero : NullIdealExtension T) : WithOne (NullIdealExtension T))).symm.trans hu)
    cases hEq
  | coe s =>
    have hmul := WithOne.coe_inj.mp ((WithOne.coe_mul zero s).trans hu)
    rw [zero_mul'] at hmul
    cases hmul

/-- **Section 3 Null-Ideal Example**: If $\HR(T) = n \ge 1$, then in
$S = \mathrm{NullIdealExtension}(T)$, the null ideal $N$ satisfies $h_{\subseteq}(N) = n + 1$
while $\HR(N) = 2$. -/
theorem nullIdealExtension_heights [Nonempty T] {n : ℕ} (hT : rHeight T = n) :
    greenRContainedHeight (nullIdeal T : Set (NullIdealExtension T)) = n + 1 ∧
      rHeight (nullIdeal T) = 2 := by
  have hN_right : IsRightIdealSet (nullIdeal T : Set (NullIdealExtension T)) :=
    (nullIdeal T).toRightIdeal.isRightIdealSet
  have hCont : greenRContainedHeight (nullIdeal T : Set (NullIdealExtension T)) = n + 1 := by
    rw [hN_right.greenRContainedHeight_eq_greenRSubsetHeight]
    refine ENat.eq_of_forall_natCast_le_iff fun m ↦ ?_
    cases m with
    | zero => simp
    | succ k =>
      have hk : ((k + 1 : ℕ) : ℕ∞) ≤ ((n : ℕ∞) + 1) ↔ (k : ℕ∞) ≤ n := by
        push_cast
        exact WithTop.add_le_add_iff_right (by decide : (1 : ℕ∞) ≠ ⊤)
      rw [hk, ← hT, le_greenRSubsetHeight_iff, le_rHeight_iff]
      constructor
      · rintro ⟨f, hfN, hf_mono⟩
        by_cases hk0 : k = 0
        · subst hk0; exact ⟨Fin.elim0, fun i ↦ i.elim0⟩
        · have hf_nul : ∀ j : Fin k, ∃ a : T, f j.succ = nul a := fun j ↦ by
            rcases (mem_nullIdeal_iff.mp (hfN j.succ)) with h0 | ⟨a, ha⟩
            · exfalso
              have h0j := hf_mono (Fin.succ_pos j)
              rw [h0] at h0j
              exact h0j.2 (greenRLE_iff.mpr ⟨(zero : NullIdealExtension T), by
                rw [← WithOne.coe_mul]; cases f 0 <;> rfl⟩)
            · exact ⟨a, ha⟩
          choose g hg using hf_nul
          refine ⟨g, fun i j hij ↦ ?_⟩
          have hlt := hf_mono (Fin.succ_lt_succ_iff.mpr hij)
          rw [hg i, hg j] at hlt
          simpa only [greenRLE_nul_iff] using hlt
      · rintro ⟨f, hf⟩
        let g : Fin (k + 1) → NullIdealExtension T := Fin.cons zero fun j ↦ nul (f j)
        refine ⟨g, fun i ↦ Fin.cases (Or.inl rfl) (fun j ↦ Or.inr ⟨f j, rfl⟩) i,
          fun i j hij ↦ ?_⟩
        induction i using Fin.cases with
        | zero =>
          induction j using Fin.cases with
          | zero => exact absurd hij (lt_irrefl _)
          | succ j' => exact zero_greenRLT_nul (f j')
        | succ i' =>
          induction j using Fin.cases with
          | zero => exact absurd hij (Fin.succ_pos _).not_gt
          | succ j' =>
            simpa only [g, Fin.cons_succ, greenRLE_nul_iff] using
              hf (Fin.succ_lt_succ_iff.mp hij)
  have hN_rHeight : rHeight (nullIdeal T) = 2 := by
    let zN : nullIdeal T := ⟨zero, Or.inl rfl⟩
    let xN : nullIdeal T := ⟨nul (Classical.arbitrary T), Or.inr ⟨_, rfl⟩⟩
    have hz_lt : GreenRLE zN xN ∧ ¬ GreenRLE xN zN := by
      refine ⟨greenRLE_iff.mpr ⟨zN, by
          rw [← WithOne.coe_mul, WithOne.coe_inj]
          exact Subtype.ext (mul_zero' _)⟩,
        fun h ↦ ?_⟩
      obtain ⟨u, hu⟩ := greenRLE_iff.mp h
      cases u with
      | one =>
        have hEq := congrArg Subtype.val
          (WithOne.coe_inj.mp ((mul_one (zN : WithOne (nullIdeal T))).symm.trans hu))
        cases hEq
      | coe w =>
        have hmul := congrArg Subtype.val (WithOne.coe_inj.mp ((WithOne.coe_mul zN w).trans hu))
        change zero * w.1 = nul (Classical.arbitrary T) at hmul
        rw [zero_mul'] at hmul
        cases hmul
    have hmul_zero : ∀ u v : nullIdeal T, u * v = zN := fun u v ↦ by
      apply Subtype.ext
      rcases u.2 with hu | ⟨a, ha⟩ <;> rcases v.2 with hv | ⟨b, hb⟩
      · change u.1 * v.1 = zero; rw [hu, zero_mul']
      · change u.1 * v.1 = zero; rw [hu, zero_mul']
      · change u.1 * v.1 = zero; rw [hv, mul_zero']
      · change u.1 * v.1 = zero; rw [ha, hb, nul_mul_nul]
    have hnot3 : ¬ ((3 : ℕ) : ℕ∞) ≤ rHeight (nullIdeal T) := by
      intro h3
      obtain ⟨f, hf⟩ := le_rHeight_iff.mp h3
      have h01 := hf (show (0 : Fin 3) < 1 by decide)
      have h12 := hf (show (1 : Fin 3) < 2 by decide)
      obtain ⟨u, hu⟩ := greenRLE_iff.mp h12.1
      cases u with
      | one =>
        have hEq := Subtype.ext
          (congrArg Subtype.val (WithOne.coe_inj.mp ((mul_one _).symm.trans hu)))
        exact h12.2 (hEq ▸ GreenRLE.refl _)
      | coe w =>
        have hEq : f 2 * w = f 1 := Subtype.ext (congrArg Subtype.val
          (WithOne.coe_inj.mp ((WithOne.coe_mul _ _).trans hu)))
        have hf1z : f 1 = zN := hEq.symm.trans (hmul_zero (f 2) w)
        obtain ⟨v, hv⟩ := greenRLE_iff.mp h01.1
        cases v with
        | one =>
          have hEq01 := Subtype.ext
            (congrArg Subtype.val (WithOne.coe_inj.mp ((mul_one _).symm.trans hv)))
          exact h01.2 (hEq01 ▸ GreenRLE.refl _)
        | coe w0 =>
          have hEq0 : f 1 * w0 = f 0 := Subtype.ext (congrArg Subtype.val
            (WithOne.coe_inj.mp ((WithOne.coe_mul _ _).trans hv)))
          have hf0z : f 0 = zN := hEq0.symm.trans (hmul_zero (f 1) w0)
          exact h01.2 (hf0z ▸ hf1z ▸ GreenRLE.refl _)
    have h2 : ((2 : ℕ) : ℕ∞) ≤ rHeight (nullIdeal T) :=
      le_rHeight_iff.mpr ⟨fun k ↦ if k = 0 then zN else xN, fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> dsimp only
        · exact absurd hij (by decide)
        · exact hz_lt
        · exact absurd hij (by decide)
        · exact absurd hij (by decide)⟩
    exact le_antisymm (rHeight_le_of_not_le_succ hnot3).1 h2
  exact ⟨hCont, hN_rHeight⟩

end Properties

/-- Concrete existence of the Section 3 null-ideal extension gap for every $n \ge 1$ using
`T = EndRight (Fin n)`. -/
theorem exists_nullIdealExtension_gap {n : ℕ} (hn1 : 1 ≤ n) :
    ∃ (S : Type) (_ : Semigroup S) (A : TwoSidedIdeal S),
      greenRContainedHeight (A : Set S) = n + 1 ∧ rHeight A = 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn1⟩⟩
  have hT : rHeight (EndRight (Fin n)) = n := by
    simpa only [Fintype.card_fin] using endOp_rHeight_eq_card (Fin n)
  obtain ⟨h1, h2⟩ := nullIdealExtension_heights (T := EndRight (Fin n)) hT
  exact ⟨NullIdealExtension (EndRight (Fin n)), inferInstance,
    nullIdeal (EndRight (Fin n)), h1, h2⟩

end NullIdealExtension

end OneAndTwoSidedIdealBounds

end Papers.arxiv_2204_03377
