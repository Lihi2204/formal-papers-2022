/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-
Source paper attribution (adapted work): Deepak Bal, Alan Frieze, and Paweł Prałat,
"Rainbow spanning trees in randomly coloured $G_{k-out}$", arXiv:2210.01327 (v2),
https://arxiv.org/abs/2210.01327. Copyright © 2022 Deepak Bal, Alan Frieze, and Paweł Prałat.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode). This Lean 4 formalization is an
AI-generated adaptation with modifications of the original preprint, provided without warranties
(CC BY 4.0 Section 5) and without endorsement by the authors.
-/

public import Papers.arxiv_2210_01327.Defs
public import PaperLib.Combinatorics.Graph.RainbowSpanningTreeExt
public import PaperLib.Probability.Combinatorics.RandomPermutation.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Colour Monotonicity, Counterexamples, and RST Reductions (Section 2.1)

Formalization of Section 2.1 of Deepak Bal, Alan Frieze, and Paweł Prałat,
*Rainbow spanning trees in randomly coloured $G_{k-out}$* (`arXiv:2210.01327v2`):

- `prob_rainbow_single_subset_mono`: repaired single-subset colour monotonicity for
  equitable colourings `q` vs `q + 1` via elementary symmetric polynomials and Robin Hood
  transfers.
- `section2_1_case2_counterexample`, `section2_1_case1_counterexample`: finite
  counterexamples (`N = 6, q = 2` and `N = 8, q = 3`) disproving the general multi-subset
  colour-monotonicity claim of Section 2.1.
- `prob_rainbowSpanningTree_ge_of_color_map`,
  `prob_rainbowSpanningTree_two_ge_of_n_le_two_mul_n`,
  `prob_rainbowSpanningTree_ge_of_le_mul`: deterministic colour-merging reductions for
  rainbow spanning trees in $G_{k,q}(n)$.

## Source correspondence

- `Rkout.tex`: Section 2.1 (lines 256–276).

## Formalization Notes

- Section 2.1: the claimed multi-subset colour monotonicity fails for `N = 6, q = 2` (Case 2) and
  `N = 8, q = 3` (Case 1); single-subset monotonicity and deterministic colour-merging reductions
  hold unconditionally.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace Papers.arxiv_2210_01327

open Graph
open scoped Papers.arxiv_2210_01327

/-! ### Section 2.1: Single-Subset Colour Monotonicity and Counterexamples -/

section ColourMonotonicity

private def elemSymm {m : ℕ} (s : ℕ) (b : Fin m → ℕ) : ℕ :=
  ∑ J ∈ (Finset.univ : Finset (Fin m)).powersetCard s, ∏ j ∈ J, b j

private lemma elemSymm_snoc_zero {q : ℕ} (s : ℕ) (b : Fin q → ℕ) :
    elemSymm s (Fin.snoc b 0 : Fin (q + 1) → ℕ) = elemSymm s b := by
  classical
  have hzero :
      ∑ J ∈ (Finset.univ.powersetCard s : Finset (Finset (Fin (q + 1)))).filter
        (Fin.last q ∈ ·), ∏ j ∈ J, (Fin.snoc b 0 : Fin (q + 1) → ℕ) j = 0 :=
    Finset.sum_eq_zero fun J hJ ↦ Finset.prod_eq_zero (Finset.mem_filter.mp hJ).2 (by simp)
  have hcast (x : Fin (q + 1)) (hx : x ≠ Fin.last q) : ∃ y : Fin q, Fin.castSuccEmb y = x :=
    ⟨⟨x.1, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp x.2) (fun h ↦ hx (Fin.ext h))⟩, Fin.ext rfl⟩
  have himg (J : Finset (Fin (q + 1))) (hlast : Fin.last q ∉ J) :
      (J.preimage Fin.castSuccEmb Fin.castSuccEmb.injective.injOn).map Fin.castSuccEmb = J := by
    ext x; simp only [Finset.mem_map, Finset.mem_preimage]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦
      let ⟨y, hy⟩ := hcast x (fun h ↦ hlast (h ▸ hx))
      ⟨y, hy ▸ hx, hy⟩⟩
  rw [elemSymm, ← Finset.sum_filter_add_sum_filter_not _ (Fin.last q ∈ ·), hzero, zero_add,
    elemSymm]
  refine Finset.sum_bij (fun J _ ↦ J.preimage Fin.castSuccEmb Fin.castSuccEmb.injective.injOn)
    (fun J hJ ↦ ?_) (fun J₁ hJ₁ J₂ hJ₂ h ↦ ?_) (fun K hK ↦ ?_) (fun J hJ ↦ ?_)
  · have hJ' := Finset.mem_filter.mp hJ
    have hsub : (J : Set (Fin (q + 1))) ⊆ Set.range Fin.castSuccEmb :=
      fun x hx ↦ hcast x (fun h ↦ hJ'.2 (h ▸ hx))
    rw [Finset.mem_powersetCard, Finset.card_preimage, Finset.filter_eq_self.mpr fun x hx ↦ hsub hx]
    exact ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp hJ'.1).2⟩
  · rw [← himg J₁ (Finset.mem_filter.mp hJ₁).2, ← himg J₂ (Finset.mem_filter.mp hJ₂).2, h]
  · refine ⟨K.map Fin.castSuccEmb, Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        by simpa using (Finset.mem_powersetCard.mp hK).2⟩, by simp⟩, ?_⟩
    ext x; simp
  · conv_lhs => rw [← himg J (Finset.mem_filter.mp hJ).2, Finset.prod_map]
    simp

private lemma elemSymm_comp_perm {m : ℕ} (s : ℕ) (b : Fin m → ℕ) (π : Equiv.Perm (Fin m)) :
    elemSymm s (b ∘ π) = elemSymm s b := by
  classical
  rw [elemSymm, elemSymm]
  refine Finset.sum_bij (fun J _ ↦ J.map π.toEmbedding) (fun J hJ ↦ by simpa using hJ)
    (fun _ _ _ _ h ↦ Finset.map_injective π.toEmbedding h)
    (fun K hK ↦ ⟨K.map π.symm.toEmbedding, by simpa using hK, by ext x; simp⟩)
    (fun J _ ↦ by simp [Finset.prod_map, Function.comp_apply])

private lemma elemSymm_robin_hood {m : ℕ} (s : ℕ) (b : Fin m → ℕ) {j₁ j₂ : Fin m}
    (hne : j₁ ≠ j₂) (hstep : b j₂ + 2 ≤ b j₁) :
    let b' : Fin m → ℕ := fun j ↦ if j = j₁ then b j₁ - 1 else if j = j₂ then b j₂ + 1 else b j
    elemSymm s b ≤ elemSymm s b' ∧ ∑ j, b' j = ∑ j, b j ∧ ∑ j, b' j ^ 2 < ∑ j, b j ^ 2 := by
  classical
  intro b'
  let P := (Finset.univ : Finset (Fin m)).powersetCard s
  let sw := Equiv.swap j₁ j₂
  let T : Finset (Fin m) → Finset (Fin m) := (·.map sw.toEmbedding)
  have hT_mem {J : Finset (Fin m)} : T J ∈ P ↔ J ∈ P := by simp [T, P]
  have hT_invol (J : Finset (Fin m)) : T (T J) = J := by ext x; simp [T, sw]
  have htwo (f : Fin m → ℕ) :
      2 * elemSymm s f = ∑ J ∈ P, (∏ j ∈ J, f j + ∏ j ∈ T J, f j) := by
    have hswap : ∑ J ∈ P, ∏ j ∈ T J, f j = elemSymm s f :=
      Finset.sum_bij (fun J _ ↦ T J) (fun _ hJ ↦ hT_mem.mpr hJ)
        (fun _ _ _ _ h ↦ Finset.map_injective sw.toEmbedding h)
        (fun K hK ↦ ⟨T K, hT_mem.mpr hK, hT_invol K⟩) (fun _ _ ↦ rfl)
    rw [two_mul]; conv_lhs => arg 2; rw [← hswap]
    rw [elemSymm, ← Finset.sum_add_distrib]
  have hb1 : b' j₁ = b j₁ - 1 := by simp [b']
  have hb2 : b' j₂ = b j₂ + 1 := by simp [b', hne.symm]
  have hterm : ∀ J ∈ P, ∏ j ∈ J, b j + ∏ j ∈ T J, b j ≤ ∏ j ∈ J, b' j + ∏ j ∈ T J, b' j := by
    intro J _
    have hsw_id (hiff : j₁ ∈ J ↔ j₂ ∈ J) : T J = J := by
      have hmem_sw (z : Fin m) (hz : z ∈ J) : sw z ∈ J := by
        by_cases hz1 : z = j₁
        · subst hz1; simp only [sw, Equiv.swap_apply_left]; exact hiff.mp hz
        · by_cases hz2 : z = j₂
          · subst hz2; simp only [sw, Equiv.swap_apply_right]; exact hiff.mpr hz
          · simpa [sw, Equiv.swap_apply_of_ne_of_ne hz1 hz2] using hz
      ext x; simp only [T, Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hmem_sw y hy,
        fun hx ↦ ⟨sw x, hmem_sw x hx, by simp [sw]⟩⟩
    have hT_prod (K : Finset (Fin m)) (a₁ a₂ : Fin m) (h1 : a₁ ∈ K) (h2 : a₂ ∉ K)
        (hsw12 : Equiv.swap a₁ a₂ = sw) (f : Fin m → ℕ) :
        ∏ j ∈ K, f j + ∏ j ∈ T K, f j = (f a₁ + f a₂) * ∏ j ∈ K.erase a₁, f j := by
      have her : (T K).erase a₂ = K.erase a₁ := by
        ext x; simp only [T, Finset.mem_erase, Finset.mem_map, Equiv.coe_toEmbedding, ← hsw12]
        refine ⟨?_, fun ⟨hx1, hxK⟩ ↦ ⟨fun h ↦ h2 (h ▸ hxK), x, hxK,
          Equiv.swap_apply_of_ne_of_ne hx1 (fun h ↦ h2 (h ▸ hxK))⟩⟩
        rintro ⟨hx2, y, hy, rfl⟩
        have hy1 : y ≠ a₁ := fun h ↦ hx2 (by simp [h])
        have hy2 : y ≠ a₂ := fun h ↦ h2 (h ▸ hy)
        rw [Equiv.swap_apply_of_ne_of_ne hy1 hy2]; exact ⟨hy1, hy⟩
      have h1' := Finset.mul_prod_erase K f h1
      have h2' : f a₂ * ∏ x ∈ (T K).erase a₂, f x = ∏ x ∈ T K, f x :=
        Finset.mul_prod_erase _ f (Finset.mem_map.mpr ⟨a₁, h1, by simp [← hsw12]⟩)
      rw [← h1', ← h2', her]; ring
    by_cases h1 : j₁ ∈ J <;> by_cases h2 : j₂ ∈ J
    · have hTJ : T J = J := hsw_id ⟨fun _ ↦ h2, fun _ ↦ h1⟩
      rw [hTJ, ← two_mul, ← two_mul]
      refine Nat.mul_le_mul_left 2 ?_
      let K := (J.erase j₁).erase j₂
      have hKp (f : Fin m → ℕ) : ∏ j ∈ J, f j = f j₁ * f j₂ * ∏ j ∈ K, f j := by
        rw [← Finset.mul_prod_erase J f h1,
          ← Finset.mul_prod_erase (J.erase j₁) f (Finset.mem_erase.mpr ⟨hne.symm, h2⟩), mul_assoc]
      have hKb : ∏ j ∈ K, b j = ∏ j ∈ K, b' j := Finset.prod_congr rfl fun j hj ↦ by
        simp [b', Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj), Finset.ne_of_mem_erase hj]
      rw [hKp b, hKp b', hKb, hb1, hb2]
      refine Nat.mul_le_mul_right _ ?_
      obtain ⟨k, hk⟩ : ∃ k, b j₁ = k + 1 := ⟨b j₁ - 1, by omega⟩
      rw [hk, Nat.add_sub_cancel]; nlinarith
    · rw [hT_prod J j₁ j₂ h1 h2 rfl b, hT_prod J j₁ j₂ h1 h2 rfl b']
      have hKb : ∏ j ∈ J.erase j₁, b j = ∏ j ∈ J.erase j₁, b' j := Finset.prod_congr rfl fun j hj ↦
        by simp [b', Finset.ne_of_mem_erase hj,
          show j ≠ j₂ from fun h ↦ h2 (h ▸ Finset.mem_of_mem_erase hj)]
      rw [hKb, show b' j₁ + b' j₂ = b j₁ + b j₂ by rw [hb1, hb2]; omega]
    · rw [hT_prod J j₂ j₁ h2 h1 (Equiv.swap_comm _ _) b,
        hT_prod J j₂ j₁ h2 h1 (Equiv.swap_comm _ _) b']
      have hKb : ∏ j ∈ J.erase j₂, b j = ∏ j ∈ J.erase j₂, b' j := Finset.prod_congr rfl fun j hj ↦
        by simp [b', show j ≠ j₁ from fun h ↦ h1 (h ▸ Finset.mem_of_mem_erase hj),
          Finset.ne_of_mem_erase hj]
      rw [hKb, show b' j₂ + b' j₁ = b j₂ + b j₁ by rw [hb1, hb2]; omega]
    · have hTJ : T J = J := hsw_id ⟨fun h ↦ absurd h h1, fun h ↦ absurd h h2⟩
      have hJb : ∏ j ∈ J, b j = ∏ j ∈ J, b' j := Finset.prod_congr rfl fun j hj ↦ by
        simp [b', show j ≠ j₁ from fun h ↦ h1 (h ▸ hj), show j ≠ j₂ from fun h ↦ h2 (h ▸ hj)]
      rw [hTJ, hJb]
  have hsplit (f : Fin m → ℕ) (g : ℕ → ℕ) :
      ∑ j, g (f j) = g (f j₁) + g (f j₂) + ∑ j ∈ (Finset.univ.erase j₁).erase j₂, g (f j) := by
    have hj2' : j₂ ∈ Finset.univ.erase j₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ (fun j ↦ g (f j)) (Finset.mem_univ j₁),
      ← Finset.add_sum_erase _ (fun j ↦ g (f j)) hj2', add_assoc]
  have hrest (g : ℕ → ℕ) :
      ∑ j ∈ (Finset.univ.erase j₁).erase j₂, g (b' j) =
        ∑ j ∈ (Finset.univ.erase j₁).erase j₂, g (b j) :=
    Finset.sum_congr rfl fun j hj ↦ by
      simp [b', Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj), Finset.ne_of_mem_erase hj]
  refine ⟨Nat.le_of_mul_le_mul_left (by rw [htwo b, htwo b']; exact Finset.sum_le_sum hterm)
      (by decide), ?_, ?_⟩
  · have h1 := hsplit b' id; have h2 := hsplit b id; have hr := hrest id
    simp only [id] at h1 h2 hr; rw [h1, h2, hr, hb1, hb2]; omega
  · rw [hsplit b' (· ^ 2), hsplit b (· ^ 2), hrest (· ^ 2), hb1, hb2]
    nlinarith [show 1 ≤ b j₁ by omega, show b j₁ - 1 + 1 = b j₁ by omega]

private lemma elemSymm_eq_of_equitable {N m : ℕ} (hm : 0 < m) (s : ℕ) (b : Fin m → ℕ)
    (hsum : ∑ j, b j = N) (heq : ∀ j₁ j₂ : Fin m, b j₁ ≤ b j₂ + 1) :
    elemSymm s b =
      elemSymm s (fun j : Fin m ↦
        (Finset.univ.filter fun i : Fin N ↦ equitableColor N m hm i = j).card) := by
  classical
  let c : Fin m → ℕ := fun j ↦
    (Finset.univ.filter fun i : Fin N ↦ equitableColor N m hm i = j).card
  have hrange (j : Fin m) : b j = N / m ∨ b j = N / m + 1 := by
    by_contra hnot
    rcases show b j < N / m ∨ N / m + 1 < b j by omega with hlt | hgt
    · have hs := Finset.sum_lt_sum (fun k _ ↦ show b k ≤ N / m by have := heq k j; omega)
        ⟨j, Finset.mem_univ _, hlt⟩
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hsum] at hs
      have := Nat.div_mul_le_self N m; nlinarith
    · have hs := Finset.sum_lt_sum (fun k _ ↦ show N / m + 1 ≤ b k by have := heq j k; omega)
        ⟨j, Finset.mem_univ _, hgt⟩
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hsum] at hs
      have := Nat.lt_div_mul_add hm (a := N); nlinarith
  let B₁ := Finset.univ.filter fun j : Fin m ↦ b j = N / m + 1
  let C₁ := Finset.univ.filter fun j : Fin m ↦ c j = N / m + 1
  have hB_card : B₁.card = N % m := by
    have h1 : ∑ j : Fin m, b j = ∑ j : Fin m, (N / m + if j ∈ B₁ then 1 else 0) :=
      Finset.sum_congr rfl fun j _ ↦ by
        simp only [B₁, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hrange j with h | h <;> simp [h]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Finset.sum_boole, Nat.cast_id] at h1
    have hfilt : Finset.univ.filter (fun j : Fin m ↦ j ∈ B₁) = B₁ := by ext; simp
    rw [hfilt] at h1
    have := (Nat.div_add_mod N m).symm; omega
  have hC_card : C₁.card = N % m := by
    have hCeq : C₁ = Finset.univ.filter fun j : Fin m ↦ j.1 < N % m := by
      ext j; simp only [C₁, c, Finset.mem_filter, Finset.mem_univ, true_and,
        card_filter_equitableColor]; split_ifs with h <;> simp [h]
    rw [hCeq]
    refine (Finset.card_bij (fun j _ ↦ j.1) (fun _ hj ↦ Finset.mem_range.mpr
      (Finset.mem_filter.mp hj).2) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, lt_trans (Finset.mem_range.mp hk) (Nat.mod_lt N hm)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)).trans
      (Finset.card_range _)
  let e₁ := Fintype.equivOfCardEq (by simp [Fintype.card_subtype, hC_card, hB_card] :
    Fintype.card {j : Fin m // j ∈ C₁} = Fintype.card {j : Fin m // j ∈ B₁})
  let e₀ := Fintype.equivOfCardEq (by simp [Fintype.card_subtype_compl, hC_card, hB_card] :
    Fintype.card {j : Fin m // j ∉ C₁} = Fintype.card {j : Fin m // j ∉ B₁})
  let π : Equiv.Perm (Fin m) :=
    (Equiv.sumCompl (· ∈ C₁)).symm.trans ((Equiv.sumCongr e₁ e₀).trans (Equiv.sumCompl (· ∈ B₁)))
  have hbπ : b ∘ π = c := by
    ext j; simp only [Function.comp_apply, π, Equiv.trans_apply]
    by_cases hj : j ∈ C₁
    · rw [Equiv.sumCompl_symm_apply_of_pos (p := (· ∈ C₁)) hj, Equiv.sumCongr_apply,
        Sum.map_inl, Equiv.sumCompl_apply_inl]
      exact (Finset.mem_filter.mp (e₁ ⟨j, hj⟩).2).2.trans (Finset.mem_filter.mp hj).2.symm
    · rw [Equiv.sumCompl_symm_apply_of_neg (p := (· ∈ C₁)) hj, Equiv.sumCongr_apply,
        Sum.map_inr, Equiv.sumCompl_apply_inr]
      have hnb : (e₀ ⟨j, hj⟩).1 ∉ B₁ := (e₀ ⟨j, hj⟩).2
      have hcnot : c j ≠ N / m + 1 := fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hbnot : b (e₀ ⟨j, hj⟩).1 ≠ N / m + 1 := fun h ↦
        hnb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      rcases hrange (e₀ ⟨j, hj⟩).1 with hb | hb
      · dsimp [c] at hcnot ⊢; rw [card_filter_equitableColor] at hcnot ⊢
        split_ifs at hcnot ⊢ <;> omega
      · exact absurd hb hbnot
  change elemSymm s b = elemSymm s c
  rw [← hbπ, elemSymm_comp_perm]

private lemma elemSymm_le_equitable {N m : ℕ} (hm : 0 < m) (s : ℕ) (b : Fin m → ℕ)
    (hsum : ∑ j, b j = N) :
    elemSymm s b ≤
      elemSymm s (fun j : Fin m ↦
        (Finset.univ.filter fun i : Fin N ↦ equitableColor N m hm i = j).card) := by
  have hmain : ∀ E : ℕ, ∀ b : Fin m → ℕ, ∑ j, b j = N → ∑ j, b j ^ 2 = E →
      elemSymm s b ≤
        elemSymm s (fun j : Fin m ↦
          (Finset.univ.filter fun i : Fin N ↦ equitableColor N m hm i = j).card) := by
    intro E; induction E using Nat.strong_induction_on with
    | ind E ih =>
      intro b hsum hE
      by_cases heq : ∀ j₁ j₂ : Fin m, b j₁ ≤ b j₂ + 1
      · rw [elemSymm_eq_of_equitable hm s b hsum heq]
      · push Not at heq; obtain ⟨j₁, j₂, hstep⟩ := heq
        have hne : j₁ ≠ j₂ := fun h ↦ by subst h; omega
        obtain ⟨hle_es, hsum', hlt_E⟩ := elemSymm_robin_hood s b hne (by omega)
        let b' : Fin m → ℕ :=
          fun j ↦ if j = j₁ then b j₁ - 1 else if j = j₂ then b j₂ + 1 else b j
        exact hle_es.trans (ih (∑ j, b' j ^ 2) (hE ▸ hlt_E) b' (hsum'.trans hsum) rfl)
  exact hmain (∑ j, b j ^ 2) b hsum rfl

private lemma card_powersetCard_injOn_eq_elemSymm {N m : ℕ} (c : Fin N → Fin m) (s : ℕ) :
    (((Finset.univ : Finset (Fin N)).powersetCard s).filter
        fun T : Finset (Fin N) ↦ (T : Set (Fin N)).InjOn c).card =
      elemSymm s (fun j : Fin m ↦ (Finset.univ.filter fun i : Fin N ↦ c i = j).card) := by
  classical
  let S : Finset (Finset (Fin N)) :=
    ((Finset.univ : Finset (Fin N)).powersetCard s).filter fun T ↦ (T : Set (Fin N)).InjOn c
  have hmaps : Set.MapsTo (fun T : Finset (Fin N) ↦ T.image c) S
      ((Finset.univ : Finset (Fin m)).powersetCard s) := fun T hT ↦ by
    obtain ⟨hT_card, hT_inj⟩ := Finset.mem_filter.mp hT
    exact Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, (Finset.card_image_of_injOn hT_inj).trans
        (Finset.mem_powersetCard.mp hT_card).2⟩)
  rw [Finset.card_eq_sum_card_fiberwise hmaps, elemSymm]
  refine Finset.sum_congr rfl fun J hJ ↦ ?_
  let fib := S.filter fun T ↦ T.image c = J
  let e : fib ≃ (∀ j : J, {i : Fin N // c i = j.1}) :=
    { toFun := fun ⟨T, hT⟩ j ↦
        have hex : ∃ i ∈ T, c i = j.1 :=
          Finset.mem_image.mp ((Finset.mem_filter.mp hT).2 ▸ j.2)
        ⟨hex.choose, hex.choose_spec.2⟩
      invFun := fun f ↦
        let T : Finset (Fin N) := Finset.univ.image (fun j : J ↦ (f j).1)
        have hfinj : Function.Injective (fun j : J ↦ (f j).1) := fun j₁ j₂ heq ↦
          Subtype.ext ((f j₁).2.symm.trans ((congrArg c heq).trans (f j₂).2))
        ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
            ⟨Finset.subset_univ _, by rw [Finset.card_image_of_injective _ hfinj,
              Finset.card_univ, Fintype.card_coe, (Finset.mem_powersetCard.mp hJ).2]⟩,
            fun x hx y hy hxy ↦ by
              obtain ⟨j₁, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
              obtain ⟨j₂, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
              have hj : j₁ = j₂ := Subtype.ext ((f j₁).2.symm.trans (hxy.trans (f j₂).2))
              subst hj; rfl⟩,
          by ext k; simp only [T, Finset.mem_image, Finset.mem_univ, true_and]
             exact ⟨by rintro ⟨_, ⟨a, rfl⟩, rfl⟩; rw [(f a).2]; exact a.2,
               fun hk ↦ ⟨(f ⟨k, hk⟩).1, ⟨⟨k, hk⟩, rfl⟩, (f ⟨k, hk⟩).2⟩⟩⟩⟩
      left_inv := fun ⟨T, hT⟩ ↦ Subtype.ext <| by
        have hT1 := Finset.mem_filter.mp hT
        ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        refine ⟨fun ⟨j, hj⟩ ↦ hj ▸ (Finset.mem_image.mp (hT1.2 ▸ j.2)).choose_spec.1, fun hi ↦ ?_⟩
        have hci : c i ∈ J := hT1.2 ▸ Finset.mem_image_of_mem c hi
        have hex : ∃ i' ∈ T, c i' = (⟨c i, hci⟩ : J).1 := Finset.mem_image.mp (hT1.2 ▸ hci)
        exact ⟨⟨c i, hci⟩, (Finset.mem_filter.mp hT1.1).2 hex.choose_spec.1 hi hex.choose_spec.2⟩
      right_inv := fun f ↦ funext fun j ↦ by
        have hex : ∃ i ∈ Finset.univ.image (fun j' : J ↦ (f j').1), c i = j.1 :=
          ⟨(f j).1, Finset.mem_image_of_mem _ (Finset.mem_univ _), (f j).2⟩
        obtain ⟨j', -, hj'⟩ := Finset.mem_image.mp hex.choose_spec.1
        have hj_eq : j' = j :=
          Subtype.ext (((f j').2.symm.trans (congrArg c hj')).trans hex.choose_spec.2)
        subst hj_eq; exact Subtype.ext hj'.symm }
  rw [← Fintype.card_coe fib, Fintype.card_congr e, Fintype.card_pi, ← Finset.prod_coe_sort J]
  exact Finset.prod_congr rfl fun j _ ↦ Fintype.card_subtype _

private lemma prob_injOn_perm_eq {N m : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin N))] [MeasurableSingletonClass (Equiv.Perm (Fin N))]
    (c : Fin N → Fin m) (A : Finset (Fin N)) :
    (Equiv.Perm.uniformMeasure (Fin N)).real
        {σ : Equiv.Perm (Fin N) | (A : Set (Fin N)).InjOn (fun i ↦ c (σ.symm i))} =
      ((elemSymm A.card (fun j : Fin m ↦
        (Finset.univ.filter fun i : Fin N ↦ c i = j).card) : ℕ) : ℝ) /
        (N.choose A.card : ℝ) := by
  classical
  let _ : MeasurableSpace (Finset (Fin N)) := ⊤
  let _ : MeasurableSingletonClass (Finset (Fin N)) := ⟨fun _ ↦ trivial⟩
  have h1 :
      {σ : Equiv.Perm (Fin N) | (A : Set (Fin N)).InjOn (fun i ↦ c (σ.symm i))} =
        (·⁻¹) ⁻¹' ((fun σ : Equiv.Perm (Fin N) ↦ A.map σ.toEmbedding) ⁻¹'
          {T : Finset (Fin N) | (T : Set (Fin N)).InjOn c}) := by
    ext σ; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.InjOn, Finset.mem_coe,
      Finset.mem_map, Equiv.coe_toEmbedding]
    have hinv (i : Fin N) : σ.symm i = σ⁻¹ i := rfl
    simp_rw [hinv]
    constructor
    · rintro h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ heq
      exact congrArg (⇑σ⁻¹) (h hx hy heq)
    · intro h x hx y hy heq
      exact σ⁻¹.injective (h ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ heq)
  rw [measureReal_def, h1, ← Measure.map_apply (measurable_of_finite _)
    (Set.Finite.measurableSet (Set.toFinite _)), Equiv.Perm.map_inv_uniformMeasure]
  have hmeas_eq :
      (Equiv.Perm.uniformMeasure (Fin N))
          ((fun σ : Equiv.Perm (Fin N) ↦ A.map σ.toEmbedding) ⁻¹'
            {T : Finset (Fin N) | (T : Set (Fin N)).InjOn c}) =
        (ProbabilityTheory.uniformOn (Set.powersetCard (Fin N) A.card))
          {T : Finset (Fin N) | (T : Set (Fin N)).InjOn c} := by
    rw [← Equiv.Perm.map_finset_uniformMeasure (α := Fin N) A,
      Measure.map_apply (measurable_of_finite _) (Set.Finite.measurableSet (Set.toFinite _))]
  have hcoe : Set.powersetCard (Fin N) A.card =
      ((Finset.univ.powersetCard A.card : Finset (Finset (Fin N))) : Set (Finset (Fin N))) := by
    ext T; simp [Set.powersetCard, Finset.mem_powersetCard]
  rw [hmeas_eq, hcoe, Finset.uniformOn_coe_finset_eq_uniformOfFinset, Measure.uniformOfFinset_apply]
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]
  congr 2; convert card_powersetCard_injOn_eq_elemSymm c A.card using 2; ext; simp

/-- **Repaired single-subset colour monotonicity** (Section 2.1): for any `0 < q`, `N : ℕ`, and
fixed subset `A : Finset (Fin N)`, replacing `q` equitable colours by `q + 1` equitable colours
cannot decrease the probability that `A` receives pairwise distinct colours under a uniformly
random bijection `σ : Equiv.Perm (Fin N)`. -/
theorem prob_rainbow_single_subset_mono (N : ℕ) {q : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin N))] [MeasurableSingletonClass (Equiv.Perm (Fin N))]
    (hq : 0 < q) (A : Finset (Fin N)) :
    (Equiv.Perm.uniformMeasure (Fin N)).real
        {σ : Equiv.Perm (Fin N) |
          (A : Set (Fin N)).InjOn (fun i ↦ equitableColor N q hq (σ.symm i))} ≤
      (Equiv.Perm.uniformMeasure (Fin N)).real
        {σ : Equiv.Perm (Fin N) |
          (A : Set (Fin N)).InjOn
            (fun i ↦ equitableColor N (q + 1) (Nat.succ_pos q) (σ.symm i))} := by
  rw [prob_injOn_perm_eq, prob_injOn_perm_eq]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  norm_cast
  let b : Fin q → ℕ := fun j ↦
    (Finset.univ.filter fun i : Fin N ↦ equitableColor N q hq i = j).card
  have hsum_b : ∑ j : Fin q, b j = N := by
    have h := Finset.card_eq_sum_card_fiberwise (f := equitableColor N q hq)
      (s := (Finset.univ : Finset (Fin N))) (t := (Finset.univ : Finset (Fin q)))
      (fun _ _ ↦ Finset.mem_univ _)
    simpa [b] using h.symm
  rw [← elemSymm_snoc_zero A.card b]
  exact elemSymm_le_equitable (Nat.succ_pos q) A.card (Fin.snoc b 0)
    (by simpa [Fin.sum_univ_castSucc] using hsum_b)

private lemma exists_injOn_of_partition_pairs_odd {N q : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin N))] [MeasurableSingletonClass (Equiv.Perm (Fin N))]
    (hq : 0 < q) (𝒳 : Finset (Finset (Fin N))) (hpair : ∀ P ∈ 𝒳, P.card = 2)
    (hdisj : (𝒳 : Set (Finset (Fin N))).PairwiseDisjoint id)
    (hcov : ∀ i : Fin N, ∃ P ∈ 𝒳, i ∈ P)
    (hodd : ∃ c₀ : Fin q,
      (Finset.univ.filter fun i : Fin N ↦ equitableColor N q hq i = c₀).card % 2 = 1) :
    (Equiv.Perm.uniformMeasure (Fin N)).real
        {σ : Equiv.Perm (Fin N) |
          ∃ P ∈ 𝒳, (P : Set (Fin N)).InjOn (fun i ↦ equitableColor N q hq (σ.symm i))} = 1 := by
  obtain ⟨c₀, hc₀⟩ := hodd
  have hall : ∀ σ : Equiv.Perm (Fin N),
      ∃ P ∈ 𝒳, (P : Set (Fin N)).InjOn (fun i ↦ equitableColor N q hq (σ.symm i)) := by
    intro σ; by_contra hnone; push Not at hnone
    let f : Fin N → Fin q := fun i ↦ equitableColor N q hq (σ.symm i)
    have hconst : ∀ P ∈ 𝒳, ∀ x ∈ P, ∀ y ∈ P, f x = f y := by
      intro P hP x hx y hy; by_contra hne; apply hnone P hP
      obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp (hpair P hP)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      have hfab : f a ≠ f b := by
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
          first | exact absurd rfl hne | exact hne | exact Ne.symm hne
      intro u hu v hv huv
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
        first | rfl | exact absurd huv hfab | exact absurd huv.symm hfab
    let S₀ : Finset (Fin N) := Finset.univ.filter (f · = c₀)
    let 𝒳₀ : Finset (Finset (Fin N)) := 𝒳.filter fun P ↦ ∀ i ∈ P, f i = c₀
    have hS₀_eq : S₀ = 𝒳₀.biUnion id := by
      ext i; simp only [S₀, 𝒳₀, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion, id]
      exact ⟨fun hi ↦ let ⟨P, hP, hiP⟩ := hcov i
          ⟨P, ⟨hP, fun j hj ↦ (hconst P hP j hj i hiP).trans hi⟩, hiP⟩,
        fun ⟨_, ⟨_, hPc⟩, hiP⟩ ↦ hPc i hiP⟩
    have hcard_S₀ : S₀.card = 2 * 𝒳₀.card := by
      rw [hS₀_eq, Finset.card_biUnion (hdisj.subset (Finset.filter_subset _ _))]
      simp only [id]
      rw [Finset.sum_congr rfl fun P hP ↦ hpair P (Finset.mem_filter.mp hP).1,
        Finset.sum_const, smul_eq_mul]; ring
    have hcard_c₀ : S₀.card = (Finset.univ.filter (equitableColor N q hq · = c₀)).card :=
      Finset.card_bij (fun i _ ↦ σ.symm i)
        (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ _ _ h ↦ σ.symm.injective h)
        (fun j hj ↦ ⟨σ j, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simpa [f] using (Finset.mem_filter.mp hj).2⟩, by simp⟩)
    omega
  have huniv :
      {σ : Equiv.Perm (Fin N) |
        ∃ P ∈ 𝒳, (P : Set (Fin N)).InjOn (fun i ↦ equitableColor N q hq (σ.symm i))} =
      Set.univ := Set.eq_univ_iff_forall.mpr hall
  rw [huniv, measureReal_def, measure_univ, ENNReal.toReal_one]

private def pairMergePerm (m : ℕ) (hm : 0 < m) : Equiv.Perm (Fin (2 * m)) where
  toFun i := ⟨2 * (i.1 % m) + i.1 / m, by
    have h1 : i.1 % m < m := Nat.mod_lt _ hm
    have h2 : i.1 / m < 2 := Nat.div_lt_of_lt_mul (by omega)
    omega⟩
  invFun j := ⟨j.1 / 2 + m * (j.1 % 2), by
    have h1 : j.1 / 2 < m := Nat.div_lt_of_lt_mul (by omega)
    have h2 : j.1 % 2 < 2 := Nat.mod_lt _ (by decide)
    nlinarith⟩
  left_inv i := Fin.ext <| by
    dsimp only; have h2 : i.1 / m < 2 := Nat.div_lt_of_lt_mul (by omega)
    rw [Nat.mul_add_div (by decide : 0 < 2), Nat.div_eq_of_lt h2, add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt h2, Nat.mod_add_div]
  right_inv j := Fin.ext <| by
    dsimp only; have h1 : j.1 / 2 < m := Nat.div_lt_of_lt_mul (by omega)
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1,
      Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt h1, zero_add, Nat.div_add_mod]

private lemma uniformMeasure_real_lt_one_of_not_mem_pairMerge {m : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin (2 * m)))]
    [MeasurableSingletonClass (Equiv.Perm (Fin (2 * m)))] (hm : 0 < m)
    (𝒳 : Finset (Finset (Fin (2 * m)))) (hpair : ∀ P ∈ 𝒳, P.card = 2)
    (hmono : ∀ P ∈ 𝒳, ∀ x ∈ P, ∀ y ∈ P, x.1 / 2 = y.1 / 2) :
    (Equiv.Perm.uniformMeasure (Fin (2 * m))).real
        {σ : Equiv.Perm (Fin (2 * m)) |
          ∃ P ∈ 𝒳, (P : Set (Fin (2 * m))).InjOn (fun i ↦ equitableColor (2 * m) m hm (σ.symm i))} ≤
      1 - (((2 * m).factorial : ℝ)⁻¹) := by
  let σ₀ := pairMergePerm m hm
  have hnot : σ₀ ∉ {σ : Equiv.Perm (Fin (2 * m)) |
      ∃ P ∈ 𝒳, (P : Set (Fin (2 * m))).InjOn (fun i ↦ equitableColor (2 * m) m hm (σ.symm i))} := by
    rintro ⟨P, hP, hinj⟩
    have hex : ∀ x ∈ P, ∀ y ∈ P, x = y := fun x hx y hy ↦ by
      apply hinj hx hy; apply Fin.ext
      have hval (z : Fin (2 * m)) : (equitableColor (2 * m) m hm (σ₀.symm z)).1 = z.1 / 2 := by
        simp only [equitableColor_val, σ₀, pairMergePerm, Equiv.coe_fn_symm_mk]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by omega))]
      rw [hval x, hval y, hmono P hP x hx y hy]
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (hpair P hP)
    exact hab (hex a (by simp) b (by simp))
  have hsub : {σ : Equiv.Perm (Fin (2 * m)) |
      ∃ P ∈ 𝒳, (P : Set (Fin (2 * m))).InjOn (fun i ↦ equitableColor (2 * m) m hm (σ.symm i))} ⊆
      ({σ₀} : Set (Equiv.Perm (Fin (2 * m))))ᶜ :=
    fun σ hσ heq ↦ hnot ((Set.mem_singleton_iff.mp heq) ▸ hσ)
  calc _ ≤ (Equiv.Perm.uniformMeasure (Fin (2 * m))).real ({σ₀}ᶜ) := measureReal_mono hsub
    _ = 1 - (Equiv.Perm.uniformMeasure (Fin (2 * m))).real {σ₀} := by
        rw [measureReal_compl (measurableSet_singleton σ₀), measureReal_def, measure_univ,
          ENNReal.toReal_one]
    _ = 1 - (((2 * m).factorial : ℝ)⁻¹) := by
        rw [Equiv.Perm.uniformMeasure_real_singleton, Fintype.card_fin]

/-- **Section 2.1 Case 2 counterexample** (`N = 6, q = 2`): on `𝒳 = {{0, 1}, {2, 3}, {4, 5}}`,
every `2`-colouring makes at least one pair rainbow (probability `1`), whereas `q = 3` allows all
three pairs to be monochromatic (probability `≤ 1 - (6!)⁻¹ < 1`). -/
theorem section2_1_case2_counterexample :
    let 𝒳 : Finset (Finset (Fin 6)) := {{0, 1}, {2, 3}, {4, 5}}
    (@Equiv.Perm.uniformMeasure (Fin 6) ⊤).real
        {σ : Equiv.Perm (Fin 6) |
          ∃ P ∈ 𝒳, (P : Set (Fin 6)).InjOn (fun i ↦ equitableColor 6 2 (by decide) (σ.symm i))} =
        1 ∧
      (@Equiv.Perm.uniformMeasure (Fin 6) ⊤).real
        {σ : Equiv.Perm (Fin 6) |
          ∃ P ∈ 𝒳, (P : Set (Fin 6)).InjOn (fun i ↦ equitableColor 6 3 (by decide) (σ.symm i))} ≤
        1 - ((Nat.factorial 6 : ℝ)⁻¹) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin 6)) := ⊤
  let _ : MeasurableSingletonClass (Equiv.Perm (Fin 6)) := ⟨fun _ ↦ trivial⟩
  intro 𝒳
  have hdisj : (𝒳 : Set (Finset (Fin 6))).PairwiseDisjoint id := by
    intro P₁ hP₁ P₂ hP₂ hne
    simp only [𝒳, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hP₁ hP₂
    rcases hP₁ with rfl | rfl | rfl <;> rcases hP₂ with rfl | rfl | rfl <;>
      first | exact absurd rfl hne | exact by decide
  refine ⟨?_, ?_⟩
  · refine exists_injOn_of_partition_pairs_odd (by decide) 𝒳 (by decide) hdisj
      (fun i ↦ by fin_cases i <;> simp [𝒳]) ⟨0, by rw [card_filter_equitableColor]; decide⟩
  · refine uniformMeasure_real_lt_one_of_not_mem_pairMerge (m := 3) (by decide) 𝒳 (by decide) ?_
    intro P hP x hx y hy
    simp only [𝒳, Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with rfl | rfl | rfl <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy <;>
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide

/-- **Section 2.1 Case 1 counterexample** (`N = 8, q = 3`): on `𝒳 = {{0, 1}, {2, 3}, {4, 5},
{6, 7}}`, two colour classes have odd size `3`, so every `3`-colouring makes at least one pair
rainbow (probability `1`), whereas `q = 4` allows all four pairs to be monochromatic (probability
`≤ 1 - (8!)⁻¹ < 1`). -/
theorem section2_1_case1_counterexample :
    let 𝒳 : Finset (Finset (Fin 8)) := {{0, 1}, {2, 3}, {4, 5}, {6, 7}}
    (@Equiv.Perm.uniformMeasure (Fin 8) ⊤).real
        {σ : Equiv.Perm (Fin 8) |
          ∃ P ∈ 𝒳, (P : Set (Fin 8)).InjOn (fun i ↦ equitableColor 8 3 (by decide) (σ.symm i))} =
        1 ∧
      (@Equiv.Perm.uniformMeasure (Fin 8) ⊤).real
        {σ : Equiv.Perm (Fin 8) |
          ∃ P ∈ 𝒳, (P : Set (Fin 8)).InjOn (fun i ↦ equitableColor 8 4 (by decide) (σ.symm i))} ≤
        1 - ((Nat.factorial 8 : ℝ)⁻¹) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin 8)) := ⊤
  let _ : MeasurableSingletonClass (Equiv.Perm (Fin 8)) := ⟨fun _ ↦ trivial⟩
  intro 𝒳
  have hdisj : (𝒳 : Set (Finset (Fin 8))).PairwiseDisjoint id := by
    intro P₁ hP₁ P₂ hP₂ hne
    simp only [𝒳, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hP₁ hP₂
    rcases hP₁ with rfl | rfl | rfl | rfl <;> rcases hP₂ with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hne | exact by decide
  have hpair : ∀ P ∈ 𝒳, P.card = 2 := by
    intro P hP; simp only [𝒳, Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with rfl | rfl | rfl | rfl <;> decide
  refine ⟨?_, ?_⟩
  · refine exists_injOn_of_partition_pairs_odd (by decide) 𝒳 hpair hdisj
      (fun i ↦ by fin_cases i <;> simp [𝒳]) ⟨0, by rw [card_filter_equitableColor]; decide⟩
  · refine uniformMeasure_real_lt_one_of_not_mem_pairMerge (m := 4) (by decide) 𝒳 hpair ?_
    intro P hP x hx y hy
    simp only [𝒳, Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with rfl | rfl | rfl | rfl <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy <;>
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide

/-- **Deterministic colour-merging reduction**: if `f : Fin q₁ → Fin q₂` and `τ : Perm (Fin (k*n))`
transport the `q₁`-equitable colouring onto the `q₂`-equitable colouring (`f ∘ c₁ = c₂ ∘ τ`), then
the rainbow spanning tree probability for `q₁` colours is at least that for `q₂` colours. -/
theorem prob_rainbowSpanningTree_ge_of_color_map {n k q₁ q₂ : ℕ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hkn : k ≤ n - 1)
    (f : Fin q₁ → Fin q₂) (τ : Equiv.Perm (Fin (k * n)))
    (hf : ∀ i : Fin (k * n),
      f (equitableColor (k * n) q₁ hq₁ i) = equitableColor (k * n) q₂ hq₂ (τ i)) :
    (colouredOutProb n k).real
        {ω | (outGraph ω.1).HasRainbowSpanningTree (colouredOutColoring hq₂ ω)} ≤
      (colouredOutProb n k).real
        {ω | (outGraph ω.1).HasRainbowSpanningTree (colouredOutColoring hq₁ ω)} := by
  classical
  rw [colouredOutProb_real_setOf hkn, colouredOutProb_real_setOf hkn]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  norm_cast
  let φ : ColouredOutConfig n k → ColouredOutConfig n k := fun ω ↦ (ω.1, τ.trans ω.2)
  refine Finset.card_le_card_of_injOn φ ?_ ?_
  · intro ω hω
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    rcases hω with ⟨T, ⟨hTE, hTinj⟩, hST⟩
    refine ⟨T, ⟨hTE, fun e₁ he₁ e₂ he₂ hceq ↦ hTinj he₁ he₂ ?_⟩, hST⟩
    simp only [colouredOutColoring_def, φ, Equiv.symm_trans_apply] at hceq ⊢
    have h1 := hf (τ.symm (ω.2.symm e₁)); have h2 := hf (τ.symm (ω.2.symm e₂))
    simp only [Equiv.apply_symm_apply] at h1 h2; rw [← h1, ← h2, hceq]
  · intro ω₁ _ ω₂ _ heq
    dsimp [φ] at heq; obtain ⟨h1, h2⟩ := Prod.mk.inj heq
    refine Prod.ext h1 (Equiv.ext fun i ↦ by simpa using Equiv.ext_iff.mp h2 (τ.symm i))

private lemma exists_perm_comp_eq_of_card_filter_eq {α β : Type*} [Fintype α] [DecidableEq β]
    (g₁ g₂ : α → β)
    (h : ∀ b, (Finset.univ.filter (g₁ · = b)).card = (Finset.univ.filter (g₂ · = b)).card) :
    ∃ τ : Equiv.Perm α, ∀ a, g₁ a = g₂ (τ a) := by
  classical
  let eFib (b : β) := Fintype.equivOfCardEq (by simpa [Fintype.card_subtype] using h b :
    Fintype.card {a : α // g₁ a = b} = Fintype.card {a : α // g₂ a = b})
  let τ : Equiv.Perm α :=
    (Equiv.sigmaFiberEquiv g₁).symm.trans ((Equiv.sigmaCongrRight eFib).trans
      (Equiv.sigmaFiberEquiv g₂))
  refine ⟨τ, fun a ↦ ?_⟩
  let p := Equiv.sigmaCongrRight eFib ((Equiv.sigmaFiberEquiv g₁).symm a)
  exact (p.2.2 : g₂ (Equiv.sigmaFiberEquiv g₂ p) = p.1).symm

/-- **Monotonicity of RST probability for $k = 2$ on $n \le q \le 2n$**: the rainbow spanning tree
probability for $G_{2,q}(n)$ is at least that for $G_{2,n}(n)$ via an explicit pairing of the
$2(q - n)$ singleton colours into $q - n$ pairs of size $2$. -/
theorem prob_rainbowSpanningTree_two_ge_of_n_le_two_mul_n {n q : ℕ}
    (hn : 0 < n) (hnq : n ≤ q) (hq2n : q ≤ 2 * n) :
    (colouredOutProb n 2).real
        {ω | (outGraph ω.1).HasRainbowSpanningTree (colouredOutColoring hn ω)} ≤
      (colouredOutProb n 2).real
        {ω | (outGraph ω.1).HasRainbowSpanningTree
          (colouredOutColoring (lt_of_lt_of_le hn hnq) ω)} := by
  have hq : 0 < q := lt_of_lt_of_le hn hnq
  by_cases hn3 : n < 3
  · have hemp : IsEmpty (OutChoice n 2) := by
      rw [← Fintype.card_eq_zero_iff, card_outChoice, Nat.choose_eq_zero_of_lt (by omega),
        zero_pow hn.ne']
    have hzero : colouredOutProb n 2 = 0 := by
      rw [colouredOutProb_def, Set.univ_eq_empty_iff.mpr ⟨fun ω ↦ hemp.false ω.1⟩]
      exact ProbabilityTheory.uniformOn_eq_zero.mpr (Or.inr rfl)
    simp [hzero]
  · have hkn : 2 ≤ n - 1 := by omega
    by_cases heq : q = n
    · subst heq; exact le_rfl
    have hlt : n < q := lt_of_le_of_ne hnq (Ne.symm heq)
    let r : ℕ := 2 * n - q
    let f : Fin q → Fin n := fun c ↦
      if hc : c.1 < r then ⟨c.1, by omega⟩ else ⟨r + (c.1 - r) / 2, by omega⟩
    let g₁ : Fin (2 * n) → Fin n := fun i ↦ f (equitableColor (2 * n) q hq i)
    let g₂ : Fin (2 * n) → Fin n := equitableColor (2 * n) n hn
    have hdiv : 2 * n / q = 1 :=
      Nat.le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hq).mpr (by omega)))
        (Nat.div_pos hq2n hq)
    have hmod : 2 * n % q = r := by
      have := (Nat.div_add_mod (2 * n) q).symm; rw [hdiv, mul_one] at this; omega
    have hcard_eq : ∀ d : Fin n,
        (Finset.univ.filter (g₁ · = d)).card = (Finset.univ.filter (g₂ · = d)).card := by
      intro d
      have hr2 : (Finset.univ.filter (g₂ · = d)).card = 2 := by
        dsimp [g₂]; rw [card_filter_equitableColor, mul_comm 2 n, Nat.mul_div_right _ hn,
          Nat.mul_mod_right, ite_eq_right (Nat.not_lt_zero _)]
      rw [hr2]
      have hmaps : Set.MapsTo (equitableColor (2 * n) q hq) (Finset.univ.filter (g₁ · = d))
          (Finset.univ.filter (f · = d)) := fun i hi ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      have hfib_sum :
          ∑ c ∈ Finset.univ.filter (f · = d), ((Finset.univ.filter (g₁ · = d)).filter
            (equitableColor (2 * n) q hq · = c)).card =
          ∑ c ∈ Finset.univ.filter (f · = d), if c.1 < r then 2 else 1 := by
        refine Finset.sum_congr rfl fun c hc ↦ ?_
        have hflt : (Finset.univ.filter (g₁ · = d)).filter (equitableColor (2 * n) q hq · = c) =
            Finset.univ.filter (equitableColor (2 * n) q hq · = c) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
          intro hic; dsimp [g₁]; rw [hic, (Finset.mem_filter.mp hc).2]
        rw [hflt, card_filter_equitableColor, hdiv, hmod]
      rw [hfib_sum]
      by_cases hdr : d.1 < r
      · have hfilt : Finset.univ.filter (f · = d) = {⟨d.1, by omega⟩} := by
          ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, f]
          split_ifs with hc
          · simp [Fin.ext_iff]
          · simp only [Fin.ext_iff]; exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
        rw [hfilt, Finset.sum_singleton, ite_eq_left hdr]
      · let c₁ : Fin q := ⟨r + 2 * (d.1 - r), by omega⟩
        let c₂ : Fin q := ⟨r + 2 * (d.1 - r) + 1, by omega⟩
        have hcne : c₁ ≠ c₂ := by simp [c₁, c₂, Fin.ext_iff]
        have hfilt : Finset.univ.filter (f · = d) = {c₁, c₂} := by
          ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, f]
          split_ifs with hc <;> simp only [Fin.ext_iff]
          · exact ⟨fun h ↦ by omega,
              fun h ↦ by rcases h with h | h <;> simp only [c₁, c₂] at h <;> omega⟩
          · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
            · have : (c.1 - r) = 2 * (d.1 - r) ∨ (c.1 - r) = 2 * (d.1 - r) + 1 := by omega
              rcases this with h0 | h1 <;> [left; right] <;> simp only [c₁, c₂] <;> omega
            · rcases h with h | h <;> simp only [c₁, c₂] at h <;> omega
        rw [hfilt, Finset.sum_pair hcne, ite_eq_right (by simp [c₁]),
          ite_eq_right (by simp [c₂]; omega)]
    obtain ⟨τ, hτ⟩ := exists_perm_comp_eq_of_card_filter_eq g₁ g₂ hcard_eq
    exact prob_rainbowSpanningTree_ge_of_color_map hq hn hkn f τ hτ

/-- **Sufficient-colour RST reduction**: whenever `k ≤ n - 1` and `k * n ≤ q`, every connected
realization of $G_{k\text{-out}}(n)$ admits a rainbow spanning tree under `equitableColor`. -/
theorem prob_rainbowSpanningTree_ge_of_le_mul {n k q : ℕ} (hq : 0 < q) (hkn : k ≤ n - 1)
    (hknq : k * n ≤ q) :
    (kOutProb n k).real {S | (outGraph S).Connected} ≤
      (colouredOutProb n k).real
        {ω | (outGraph ω.1).HasRainbowSpanningTree (colouredOutColoring hq ω)} := by
  classical
  have hprob : IsProbabilityMeasure (colouredOutProb n k) :=
    isProbabilityMeasure_colouredOutProb hkn
  have hinj_eq := equitableColor_injective_of_le hq hknq
  have hcol_inj : ∀ ω : ColouredOutConfig n k, Function.Injective (colouredOutColoring hq ω) :=
    fun ω _ _ heq ↦ by
      rw [colouredOutColoring_def, colouredOutColoring_def] at heq
      exact ω.2.symm.injective (hinj_eq heq)
  have hsub :
      {ω : ColouredOutConfig n k | (outGraph ω.1).Connected} ⊆
        {ω | (outGraph ω.1).HasRainbowSpanningTree (colouredOutColoring hq ω)} := by
    intro ω hconn; obtain ⟨T, hT⟩ := Connected.exists_isSpanningTree hconn
    have hres_eq : (outGraph ω.1).restrict E(T) = T := by
      refine Graph.ext (by rw [vertexSet_restrict, hT.vertexSet_eq]) fun e x y ↦ ?_
      rw [restrict_isLink, hT.le.isLink_iff', and_comm]
    refine ⟨E(T), ⟨hT.le.edgeSet_mono, (hcol_inj ω).injOn⟩, ?_⟩
    rw [hres_eq]; exact hT
  have hpush :
      (kOutProb n k).real {S | (outGraph S).Connected} =
        (colouredOutProb n k).real {ω : ColouredOutConfig n k | (outGraph ω.1).Connected} := by
    rw [kOutProb_real_setOf hkn, colouredOutProb_real_setOf hkn]
    have hprod_card :
        (Finset.univ.filter fun ω : ColouredOutConfig n k ↦ (outGraph ω.1).Connected).card =
          (Finset.univ.filter fun S : OutChoice n k ↦ (outGraph S).Connected).card *
            Fintype.card (ColorAssign n k) := by
      have hset :
          (Finset.univ.filter fun ω : ColouredOutConfig n k ↦ (outGraph ω.1).Connected) =
            (Finset.univ.filter fun S : OutChoice n k ↦ (outGraph S).Connected) ×ˢ Finset.univ := by
        ext ⟨S, π⟩; simp
      rw [hset, Finset.card_product, Finset.card_univ]
    rw [hprod_card, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul]
    have hne : (Fintype.card (ColorAssign n k) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr (nonempty_colorAssign n k)).ne'
    exact (mul_div_mul_right _ _ hne).symm
  rw [hpush]; exact measureReal_mono hsub (measure_ne_top _ _)

end ColourMonotonicity

end Papers.arxiv_2210_01327
