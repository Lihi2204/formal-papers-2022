/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-
Source paper attribution (adapted work): Deepak Bal, Alan Frieze, and Paweł Prałat,
"Rainbow spanning trees in randomly coloured $G_{k-out}$", arXiv:2210.01327 (v1),
https://arxiv.org/abs/2210.01327. Copyright © 2022 Deepak Bal, Alan Frieze, and Paweł Prałat.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode). This Lean 4 formalization is an
AI-generated adaptation with modifications of the original preprint, provided without warranties
(CC BY 4.0 Section 5) and without endorsement by the authors.
-/

public import Papers.arxiv_2210_01327.Defs
public import Papers.arxiv_2210_01327.BadColorEvents
public import Papers.arxiv_2210_01327.ExpansionSmall

import Papers.arxiv_2210_01327.OutGraphProb
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Large Bad-Colour Helpers for $k = 2$: Tokens, Cut Probabilities, and Disjoint Partitions

Combinatorial and probabilistic building blocks for Section 3.3 (`Rkout.tex`, lines 485–648) of
Deepak Bal, Alan Frieze, and Paweł Prałat, *Rainbow spanning trees in
randomly coloured $G_{k-out}$* (`arXiv:2210.01327v1`):

- `compTokensTwo`, `compTokensTwo_def`, `mem_compTokensTwo_of_mem`,
  `card_compTokensTwo`: padded token set of size $2|J| + (2n - 2q)$ containing all tokens
  receiving colours in `J` for $q \in \{n - 1, n\}$.
- `colorAssign_subset_image_prob_le`: upper bound on
  `(colorAssignProb n 2).real {π | C ⊆ T.image π} / n^(2n - |C|)` in terms of
  `(4m + 4)^2 / ((2n choose 2m) * n^(2n - 2m))`.
- `outChoice_part_prob_le`: exact component-cut probability bound in $G_{2\text{-out}}(n)$.
- `card_disjoint_tuples_mul_factorial_le`: exact multinomial bound on ordered tuples of disjoint
  vertex subsets.

## Source correspondence

- `Rkout.tex` (Section 3.3, lines 485–648): `compTokensTwo`,
  `colorAssign_subset_image_prob_le`, `outChoice_part_prob_le`,
  `card_disjoint_tuples_mul_factorial_le`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators Graph

namespace Papers.arxiv_2210_01327

open Graph
open scoped Papers.arxiv_2210_01327

section LargeRegimeTwoHelpers

/-- Padded token set in `Fin (2 * n)` containing all tokens whose equitable colour lies in `J`
together with any surplus tokens `i ≥ 2 * q`. -/
@[expose] def compTokensTwo (n : ℕ) {q : ℕ} (hq : 0 < q) (J : Finset (Fin q)) :
    Finset (Fin (2 * n)) :=
  ((Finset.univ : Finset (Fin (2 * n))).filter fun i ↦ 2 * q ≤ i.1) ∪
    ((Finset.univ : Finset (Fin (2 * n))).filter fun i ↦
      i.1 < 2 * q ∧ equitableColor (2 * n) q hq i ∈ J)

/-- Unfolding characterization of `compTokensTwo`. -/
theorem compTokensTwo_def (n : ℕ) {q : ℕ} (hq : 0 < q) (J : Finset (Fin q)) :
    compTokensTwo n hq J =
      ((Finset.univ : Finset (Fin (2 * n))).filter fun i ↦ 2 * q ≤ i.1) ∪
        ((Finset.univ : Finset (Fin (2 * n))).filter fun i ↦
          i.1 < 2 * q ∧ equitableColor (2 * n) q hq i ∈ J) := rfl

/-- Any token coloured in `J` belongs to `compTokensTwo n hq J`. -/
theorem mem_compTokensTwo_of_mem {n q : ℕ} (hq : 0 < q) {J : Finset (Fin q)}
    {i : Fin (2 * n)} (hi : equitableColor (2 * n) q hq i ∈ J) :
    i ∈ compTokensTwo n hq J := by
  rw [compTokensTwo_def, Finset.mem_union]
  by_cases hlt : i.1 < 2 * q
  · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hi⟩)
  · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_not_lt hlt⟩)

/-- Exact cardinality of `compTokensTwo n hq J` for `3 ≤ n` and `q ∈ {n - 1, n}`. -/
theorem card_compTokensTwo {n q : ℕ} (hn3 : 3 ≤ n) (hq : 0 < q)
    (hq_cases : q = n - 1 ∨ q = n) (J : Finset (Fin q)) :
    (compTokensTwo n hq J).card = 2 * J.card + (2 * n - 2 * q) := by
  classical
  have hdisj : Disjoint
      ((Finset.univ : Finset (Fin (2 * n))).filter fun i ↦ 2 * q ≤ i.1)
      ((Finset.univ : Finset (Fin (2 * n))).filter fun i ↦
        i.1 < 2 * q ∧ equitableColor (2 * n) q hq i ∈ J) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    have h1 := (Finset.mem_filter.mp hi1).2
    have h2 := (Finset.mem_filter.mp hi2).2.1
    omega
  have hsp : ((Finset.univ : Finset (Fin (2 * n))).filter fun i ↦ 2 * q ≤ i.1).card =
      2 * n - 2 * q := by
    have hq_le : q ≤ n := by omega
    refine (Finset.card_bij (fun i _ ↦ i.1 - 2 * q)
      (fun i hi ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hi).2; omega))
      (fun _ hi₁ _ hi₂ heq ↦ Fin.ext (by
        have h1 := (Finset.mem_filter.mp hi₁).2
        have h2 := (Finset.mem_filter.mp hi₂).2
        omega))
      (fun t ht ↦ ⟨⟨2 * q + t, by have := Finset.mem_range.mp ht; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by simp⟩)).trans
      (Finset.card_range _)
  have hnon_eq : ((Finset.univ : Finset (Fin (2 * n))).filter fun i ↦
      i.1 < 2 * q ∧ equitableColor (2 * n) q hq i ∈ J).card = 2 * J.card := by
    let F := (Finset.univ : Finset (Fin (2 * n))).filter fun i ↦
      i.1 < 2 * q ∧ equitableColor (2 * n) q hq i ∈ J
    have hpart : F.card = ∑ c ∈ J, (F.filter fun i ↦ equitableColor (2 * n) q hq i = c).card :=
      Finset.card_eq_sum_card_fiberwise fun i hi ↦ (Finset.mem_filter.mp hi).2.2
    have hfib : ∀ c ∈ J, (F.filter fun i ↦ equitableColor (2 * n) q hq i = c).card = 2 :=
      fun c hc ↦ by
        have hq_le : q ≤ n := by omega
        have heq : (F.filter fun i ↦ equitableColor (2 * n) q hq i = c) =
            {⟨c.1, by omega⟩, ⟨c.1 + q, by omega⟩} := by
          ext i
          simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff, equitableColor_val]
          constructor
          · rintro ⟨⟨hi1, _⟩, hci⟩
            have hq2 : i.1 < q ∨ (q ≤ i.1 ∧ i.1 < 2 * q) := by omega
            rcases hq2 with hlt | ⟨hle, hlt2⟩
            · left; rw [← hci, Nat.mod_eq_of_lt hlt]
            · right
              have hmod : i.1 % q = i.1 - q := by
                rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (by omega)]
              omega
          · rintro (hi | hi)
            · refine ⟨⟨by omega, ?_⟩, ?_⟩
              · have hc_eq : equitableColor (2 * n) q hq i = c :=
                  Fin.ext (by simp [hi, Nat.mod_eq_of_lt c.2])
                simpa [hc_eq] using hc
              · simp [hi, Nat.mod_eq_of_lt c.2]
            · have hmod : (c.1 + q) % q = c.1 := by
                rw [Nat.add_mod_right, Nat.mod_eq_of_lt c.2]
              refine ⟨⟨by omega, ?_⟩, by simp only [hi, hmod]⟩
              have hc_eq : equitableColor (2 * n) q hq i = c := Fin.ext (by simp [hi, hmod])
              simpa [hc_eq] using hc
        have hne : (⟨c.1, by omega⟩ : Fin (2 * n)) ≠ ⟨c.1 + q, by omega⟩ := by
          intro h; have hval := congrArg Fin.val h; dsimp at hval; omega
        rw [heq, Finset.card_pair hne]
    rw [hpart, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [compTokensTwo_def, Finset.card_union_of_disjoint hdisj, hsp, hnon_eq, add_comm]

private lemma card_perm_mem_image_eq {n : ℕ} (T : Finset (Fin (2 * n)))
    (W : Finset (Fin n × Fin 2)) (hTW : T.card = W.card) :
    (Finset.univ.filter fun π : ColorAssign n 2 ↦ T.image π = W).card =
      W.card.factorial * (2 * n - W.card).factorial := by
  classical
  have hle : W.card ≤ 2 * n := by rw [← hTW]; simpa using T.card_le_univ
  let e₀ : Fin n × Fin 2 ≃ Fin (2 * n) := Fintype.equivOfCardEq (by simp [mul_comm])
  let W' : Finset (Fin (2 * n)) := W.image e₀
  have hW'c : W'.card = W.card := Finset.card_image_of_injective _ e₀.injective
  let e_bij : Fin (2 * n) ≃ Fin (2 * n) := by
    have hTc : Fintype.card T = Fintype.card W' := by simp [hTW, hW'c]
    have hTc' : Fintype.card (Finset.univ \ T : Finset (Fin (2 * n))) =
        Fintype.card (Finset.univ \ W' : Finset (Fin (2 * n))) := by
      simp [hTW, hW'c]
    let e₁ := Fintype.equivOfCardEq hTc
    let e₂ := Fintype.equivOfCardEq hTc'
    exact
      { toFun := fun i ↦ if hi : i ∈ T then (e₁ ⟨i, hi⟩).1 else
            (e₂ ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩).1
        invFun := fun j ↦ if hj : j ∈ W' then (e₁.symm ⟨j, hj⟩).1 else
            (e₂.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩⟩).1
        left_inv := fun i ↦ by
          by_cases hi : i ∈ T
          · have h1 : (e₁ ⟨i, hi⟩).1 ∈ W' := (e₁ ⟨i, hi⟩).2
            simp [hi, h1]
          · have h2 : (e₂ ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩).1 ∉ W' :=
              (Finset.mem_sdiff.mp (e₂ _).2).2
            simp [hi, h2]
        right_inv := fun j ↦ by
          by_cases hj : j ∈ W'
          · have h1 : (e₁.symm ⟨j, hj⟩).1 ∈ T := (e₁.symm ⟨j, hj⟩).2
            simp [hj, h1]
          · have h2 : (e₂.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩⟩).1 ∉ T :=
              (Finset.mem_sdiff.mp (e₂.symm _).2).2
            simp [hj, h2] }
  let π₀ : ColorAssign n 2 := e_bij.trans e₀.symm
  have hπ₀ : T.image π₀ = W := by
    ext x; simp only [π₀, Finset.mem_image, Equiv.trans_apply]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have hmem : e_bij i ∈ W' := by simp [e_bij, hi]
      obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp hmem
      rwa [← heq, Equiv.symm_apply_apply]
    · intro hx
      have hmem : e₀ x ∈ W' := Finset.mem_image_of_mem _ hx
      refine ⟨e_bij.symm (e₀ x), ?_, ?_⟩
      · simp [e_bij, hmem]
      · simp
  let Stab : Finset (Equiv.Perm (Fin (2 * n))) :=
    Finset.univ.filter fun σ ↦ ∀ j ∈ W', σ j ∈ W'
  have hStab_card : Stab.card = W.card.factorial * (2 * n - W.card).factorial := by
    have hperm_inv : ∀ σ : Equiv.Perm (Fin (2 * n)), (∀ j ∈ W', σ j ∈ W') →
        ∀ j ∈ W', σ.symm j ∈ W' := fun σ hσ j hj ↦ by
      have him : W'.image σ = W' := Finset.eq_of_subset_of_card_le
        (fun y hy ↦ by obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy; exact hσ z hz)
        (by rw [Finset.card_image_of_injective _ σ.injective])
      obtain ⟨z, hz, hzeq⟩ := Finset.mem_image.mp (him.symm ▸ hj)
      exact (σ.injective (hzeq.trans (σ.apply_symm_apply j).symm)) ▸ hz
    let eStab : Stab ≃ Equiv.Perm W' × Equiv.Perm (Finset.univ \ W' : Finset (Fin (2 * n))) :=
      { toFun := fun ⟨σ, hσ⟩ ↦
          (⟨fun x ↦ ⟨σ x.1, (Finset.mem_filter.mp hσ).2 x.1 x.2⟩,
            fun x ↦ ⟨σ.symm x.1, hperm_inv σ (Finset.mem_filter.mp hσ).2 x.1 x.2⟩,
            fun x ↦ Subtype.ext (σ.symm_apply_apply x.1),
            fun x ↦ Subtype.ext (σ.apply_symm_apply x.1)⟩,
           ⟨fun x ↦ ⟨σ x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem ↦
              (Finset.mem_sdiff.mp x.2).2 (by
                simpa using hperm_inv σ (Finset.mem_filter.mp hσ).2 (σ x.1) hmem)⟩⟩,
            fun x ↦ ⟨σ.symm x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem ↦
              (Finset.mem_sdiff.mp x.2).2 (by
                simpa using (Finset.mem_filter.mp hσ).2 _ hmem)⟩⟩,
            fun x ↦ Subtype.ext (σ.symm_apply_apply x.1),
            fun x ↦ Subtype.ext (σ.apply_symm_apply x.1)⟩)
        invFun := fun ⟨α, β⟩ ↦
          ⟨{ toFun := fun i ↦ if hi : i ∈ W' then (α ⟨i, hi⟩).1 else
                (β ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩).1
             invFun := fun i ↦ if hi : i ∈ W' then (α.symm ⟨i, hi⟩).1 else
                (β.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩).1
             left_inv := fun i ↦ by
               by_cases hi : i ∈ W'
               · simp [hi, (α ⟨i, hi⟩).2]
               · simp [hi, (Finset.mem_sdiff.mp (β _).2).2]
             right_inv := fun i ↦ by
               by_cases hi : i ∈ W'
               · simp [hi, (α.symm ⟨i, hi⟩).2]
               · simp [hi, (Finset.mem_sdiff.mp (β.symm _).2).2] },
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj ↦ by simp [hj]⟩⟩
        left_inv := fun ⟨σ, hσ⟩ ↦ Subtype.ext (Equiv.ext fun i ↦ by by_cases hi : i ∈ W' <;> simp)
        right_inv := fun ⟨α, β⟩ ↦ Prod.ext
          (Equiv.ext fun x ↦ Subtype.ext (by simp))
          (Equiv.ext fun x ↦ Subtype.ext (by
            have hx : (x : Fin (2 * n)) ∉ W' := (Finset.mem_sdiff.mp x.2).2
            simp [hx])) }
    rw [← Fintype.card_coe Stab, Fintype.card_congr eStab, Fintype.card_prod, Fintype.card_perm,
      Fintype.card_perm, Fintype.card_coe, Fintype.card_coe, hW'c,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hW'c]
  have hbij : (Finset.univ.filter fun π : ColorAssign n 2 ↦ T.image π = W).card = Stab.card := by
    refine Finset.card_bij (fun π _ ↦ (π₀.trans e₀).symm.trans (π.trans e₀))
      (fun π hπ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj ↦ by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hj
        simp only [Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.symm_apply_apply]
        have him : x ∈ T.image π₀ := hπ₀.symm ▸ hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp him
        rw [Equiv.symm_apply_apply]
        exact Finset.mem_image_of_mem _
          ((Finset.mem_filter.mp hπ).2 ▸ Finset.mem_image_of_mem _ hi)⟩)
      (fun π₁ _ π₂ _ h ↦ Equiv.ext fun i ↦ by
        have h' := congrArg (fun σ : Equiv.Perm (Fin (2 * n)) ↦ e₀.symm (σ (e₀ (π₀ i)))) h
        simpa using h')
      (fun σ hσ ↦ ⟨π₀.trans (e₀.trans (σ.trans e₀.symm)),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩)
    · ext x
      simp only [Finset.mem_image, Equiv.trans_apply]
      constructor
      · rintro ⟨i, hi, rfl⟩
        have hmem : π₀ i ∈ W := hπ₀ ▸ Finset.mem_image_of_mem _ hi
        have hmemW' : σ (e₀ (π₀ i)) ∈ W' :=
          (Finset.mem_filter.mp hσ).2 _ (Finset.mem_image_of_mem _ hmem)
        obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp hmemW'
        rwa [← heq, Equiv.symm_apply_apply]
      · intro hx
        have hxW' : e₀ x ∈ W' := Finset.mem_image_of_mem _ hx
        have him : W'.image σ = W' := Finset.eq_of_subset_of_card_le
          (fun y hy ↦ by obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
                         exact (Finset.mem_filter.mp hσ).2 z hz)
          (by rw [Finset.card_image_of_injective _ σ.injective])
        obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp (him.symm ▸ hxW')
        obtain ⟨x', hx', hxe⟩ := Finset.mem_image.mp hw
        obtain ⟨i, hi, hπi⟩ := Finset.mem_image.mp (hπ₀.symm ▸ hx')
        exact ⟨i, hi, by rw [hπi, hxe, heq, Equiv.symm_apply_apply]⟩
    · ext x; simp
  rw [hbij, hStab_card]

private lemma colorAssign_tokens_prob_eq {n r : ℕ} (hr : r ≤ 2 * n)
    (T : Finset (Fin (2 * n))) (hT : T.card = r) (W : Finset (Fin n × Fin 2)) (hW : W.card = r) :
    (colorAssignProb n 2).real {π : ColorAssign n 2 | T.image π = W} =
      1 / (((2 * n).choose r : ℕ) : ℝ) := by
  classical
  rw [show {π : ColorAssign n 2 | T.image π = W} =
      ((Finset.univ.filter fun π : ColorAssign n 2 ↦ T.image π = W : Finset _) : Set _) from by
        ext π; simp,
    colorAssignProb_real_finset, card_perm_mem_image_eq T W (hT.trans hW.symm), hW]
  have hden : Fintype.card (ColorAssign n 2) =
      (2 * n).choose r * (r.factorial * (2 * n - r).factorial) := by
    let e₀ : Fin n × Fin 2 ≃ Fin (2 * n) := Fintype.equivOfCardEq (by simp [mul_comm])
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) e₀), Fintype.card_perm,
      Fintype.card_fin, ← Nat.choose_mul_factorial_mul_factorial hr, mul_assoc]
  have hfac_pos : ((r.factorial * (2 * n - r).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)).ne'
  have hch_ne : (((2 * n).choose r : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hr).ne'
  rw [hden, Nat.cast_mul, Nat.cast_mul]
  field_simp [hfac_pos, hch_ne]
  push_cast; ring

private lemma two_pow_div_factorial_le_two (d : ℕ) :
    (2 : ℝ) ^ d / (d.factorial : ℝ) ≤ 2 := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    rcases eq_or_lt_of_le (Nat.zero_le d) with rfl | hd
    · norm_num
    · have h2d : (2 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ d + 1)
      have hdiv : (2 : ℝ) / ((d + 1 : ℕ) : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr h2d
      rw [pow_succ, Nat.factorial_succ, Nat.cast_mul,
        show (2 : ℝ) ^ d * 2 / (((d + 1 : ℕ) : ℝ) * (d.factorial : ℝ)) =
          (2 : ℝ) / ((d + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ d / (d.factorial : ℝ)) by ring]
      exact (mul_le_mul hdiv ih (by positivity) (by positivity)).trans_eq (one_mul _)

/-- Exact colour-subset containment bound normalized by `n^(2n - |C|)` for Section 3.3. -/
theorem colorAssign_subset_image_prob_le {n q m : ℕ} (hn3 : 3 ≤ n) (hm : 1 ≤ m)
    (h90 : 90 * m ≤ n) (hq : 0 < q) (hq_cases : q = n - 1 ∨ q = n) (J : Finset (Fin q))
    (hJ : J.card = m) (C : Finset (Fin n × Fin 2))
    (hC_le : C.card ≤ (compTokensTwo n hq J).card) :
    (colorAssignProb n 2).real {π : ColorAssign n 2 | C ⊆ (compTokensTwo n hq J).image π} /
        ((n : ℝ) ^ (2 * n - C.card)) ≤
      (4 * (m : ℝ) + 4) ^ 2 / (((2 * n).choose (2 * m) : ℕ) : ℝ) /
        ((n : ℝ) ^ (2 * n - 2 * m)) := by
  classical
  let T := compTokensTwo n hq J
  let r := T.card
  let c := C.card
  have hr_eq : r = 2 * m + (2 * n - 2 * q) := by
    change (compTokensTwo n hq J).card = 2 * m + (2 * n - 2 * q)
    rw [card_compTokensTwo hn3 hq hq_cases J, hJ]
  have hr_cases : r = 2 * m ∨ r = 2 * m + 2 := by
    rcases hq_cases with rfl | rfl <;> [right; left] <;> omega
  have hr_le : r ≤ 2 * n := by
    have : 2 * m + 2 ≤ 2 * n := by omega
    rcases hr_cases with h | h <;> omega
  have hc_le_r : c ≤ r := hC_le
  let 𝒲 := ((Finset.univ : Finset (Fin n × Fin 2)) \ C).powersetCard (r - c) |>.image (· ∪ C)
  have hsub : {π : ColorAssign n 2 | C ⊆ T.image π} ⊆
      ⋃ W ∈ 𝒲, {π : ColorAssign n 2 | T.image π = W} := by
    intro π hπ
    have him_card : (T.image π).card = r := Finset.card_image_of_injective T π.injective
    have hsdiff_card : (T.image π \ C).card = r - c := by
      rw [Finset.card_sdiff_of_subset hπ, him_card]
    have hmemW : T.image π \ C ∈
        ((Finset.univ : Finset (Fin n × Fin 2)) \ C).powersetCard (r - c) :=
      Finset.mem_powersetCard.mpr
        ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl, hsdiff_card⟩
    exact Set.mem_biUnion (Finset.mem_image.mpr ⟨_, hmemW, Finset.sdiff_union_of_subset hπ⟩) rfl
  have hW_card : ∀ W ∈ 𝒲, W.card = r := fun W hW ↦ by
    obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hW
    obtain ⟨hUsub, hUc⟩ := Finset.mem_powersetCard.mp hU
    have hdisj : Disjoint U C := Disjoint.mono_left hUsub Finset.sdiff_disjoint
    rw [Finset.card_union_of_disjoint hdisj, hUc, Nat.sub_add_cancel hc_le_r]
  have h𝒲_card : 𝒲.card ≤ (2 * n - c).choose (r - c) := by
    refine Finset.card_image_le.trans ?_
    simp only [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, mul_comm n 2]
    exact le_rfl
  have : IsProbabilityMeasure (colorAssignProb n 2) := isProbabilityMeasure_colorAssignProb n 2
  have hprob_le : (colorAssignProb n 2).real {π : ColorAssign n 2 | C ⊆ T.image π} ≤
      ((2 * n - c).choose (r - c) : ℝ) / (((2 * n).choose r : ℕ) : ℝ) := by
    calc (colorAssignProb n 2).real {π : ColorAssign n 2 | C ⊆ T.image π}
        ≤ ∑ W ∈ 𝒲, (colorAssignProb n 2).real {π : ColorAssign n 2 | T.image π = W} :=
          (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
      _ = ∑ _W ∈ 𝒲, (1 / (((2 * n).choose r : ℕ) : ℝ)) :=
          sum_congr rfl fun W hW ↦ colorAssign_tokens_prob_eq hr_le T rfl W (hW_card W hW)
      _ = (𝒲.card : ℝ) * (1 / (((2 * n).choose r : ℕ) : ℝ)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ((2 * n - c).choose (r - c) : ℝ) / (((2 * n).choose r : ℕ) : ℝ) := by
          rw [mul_one_div]
          exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h𝒲_card) (by positivity)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hch_rc : ((2 * n - c).choose (r - c) : ℝ) / (n : ℝ) ^ (r - c) ≤ 2 := by
    have h1 : (2 * n - c).choose (r - c) * (r - c).factorial ≤ (2 * n) ^ (r - c) := by
      have h2 := Nat.descFactorial_le_pow (2 * n - c) (r - c)
      rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm] at h2
      exact h2.trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
    have h1r : ((2 * n - c).choose (r - c) : ℝ) * ((r - c).factorial : ℝ) ≤
        (2 : ℝ) ^ (r - c) * (n : ℝ) ^ (r - c) := by
      have := (Nat.cast_le (α := ℝ)).mpr h1
      push_cast at this; rwa [mul_pow] at this
    have h2 : ((2 * n - c).choose (r - c) : ℝ) / (n : ℝ) ^ (r - c) ≤
        (2 : ℝ) ^ (r - c) / ((r - c).factorial : ℝ) := by
      rw [div_le_div_iff₀ (pow_pos hn_pos _) (Nat.cast_pos.mpr (Nat.factorial_pos _))]
      exact h1r
    exact h2.trans (two_pow_div_factorial_le_two (r - c))
  have hratio : 2 / (((2 * n).choose r : ℕ) : ℝ) / (n : ℝ) ^ (2 * n - r) ≤
      (4 * (m : ℝ) + 4) ^ 2 / (((2 * n).choose (2 * m) : ℕ) : ℝ) / (n : ℝ) ^ (2 * n - 2 * m) := by
    rcases hr_cases with hr0 | hr2
    · rw [hr0]
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have h64 : (2 : ℝ) ≤ (4 * (m : ℝ) + 4) ^ 2 := by nlinarith
      gcongr
    · rw [hr2]
      have hch : (2 * n).choose (2 * m + 2) * ((2 * m + 1) * (2 * m + 2)) =
          (2 * n).choose (2 * m) * ((2 * n - 2 * m) * (2 * n - 2 * m - 1)) := by
        have hc1 := Nat.choose_succ_right_eq (2 * n) (2 * m)
        have hc2 := Nat.choose_succ_right_eq (2 * n) (2 * m + 1)
        rw [show 2 * n - (2 * m + 1) = 2 * n - 2 * m - 1 by omega,
          show 2 * m + 1 + 1 = 2 * m + 2 by omega] at hc2
        calc (2 * n).choose (2 * m + 2) * ((2 * m + 1) * (2 * m + 2))
            = ((2 * n).choose (2 * m + 2) * (2 * m + 2)) * (2 * m + 1) := by ring
          _ = (2 * n).choose (2 * m + 1) * (2 * n - 2 * m - 1) * (2 * m + 1) := by rw [hc2]
          _ = ((2 * n).choose (2 * m + 1) * (2 * m + 1)) * (2 * n - 2 * m - 1) := by ring
          _ = (2 * n).choose (2 * m) * (2 * n - 2 * m) * (2 * n - 2 * m - 1) := by rw [hc1]
          _ = (2 * n).choose (2 * m) * ((2 * n - 2 * m) * (2 * n - 2 * m - 1)) := by ring
      have hden_ge : n * n ≤ (2 * n - 2 * m) * (2 * n - 2 * m - 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hnum_le : (2 * m + 1) * (2 * m + 2) ≤ (2 * m + 2) ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
      have hnat_le : (2 * n).choose (2 * m) * n ^ 2 ≤
          (2 * n).choose (2 * m + 2) * (2 * m + 2) ^ 2 := by
        calc (2 * n).choose (2 * m) * n ^ 2
            = (2 * n).choose (2 * m) * (n * n) := by ring
          _ ≤ (2 * n).choose (2 * m) * ((2 * n - 2 * m) * (2 * n - 2 * m - 1)) :=
              Nat.mul_le_mul_left _ hden_ge
          _ = (2 * n).choose (2 * m + 2) * ((2 * m + 1) * (2 * m + 2)) := hch.symm
          _ ≤ (2 * n).choose (2 * m + 2) * (2 * m + 2) ^ 2 :=
              Nat.mul_le_mul_left _ hnum_le
      have hreal_le : (((2 * n).choose (2 * m) : ℕ) : ℝ) * (n : ℝ) ^ 2 ≤
          (((2 * n).choose (2 * m + 2) : ℕ) : ℝ) * ((2 * (m : ℝ) + 2) ^ 2) := by
        exact_mod_cast hnat_le
      have h2m_pos : (0 : ℝ) < (((2 * n).choose (2 * m) : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have h2m2_pos : (0 : ℝ) < (((2 * n).choose (2 * m + 2) : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hpow_eq : (n : ℝ) ^ (2 * n - 2 * m) = (n : ℝ) ^ (2 * n - (2 * m + 2)) * (n : ℝ) ^ 2 := by
        rw [show 2 * n - 2 * m = (2 * n - (2 * m + 2)) + 2 by omega, pow_add]
      have hsq_le : 2 * (2 * (m : ℝ) + 2) ^ 2 ≤ (4 * (m : ℝ) + 4) ^ 2 := by
        nlinarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]
      rw [div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity), hpow_eq]
      calc 2 * ((((2 * n).choose (2 * m) : ℕ) : ℝ) *
              ((n : ℝ) ^ (2 * n - (2 * m + 2)) * (n : ℝ) ^ 2))
          = 2 * (n : ℝ) ^ (2 * n - (2 * m + 2)) *
              ((((2 * n).choose (2 * m) : ℕ) : ℝ) * (n : ℝ) ^ 2) := by ring
        _ ≤ 2 * (n : ℝ) ^ (2 * n - (2 * m + 2)) *
              ((((2 * n).choose (2 * m + 2) : ℕ) : ℝ) * (2 * (m : ℝ) + 2) ^ 2) := by gcongr
        _ = (2 * (2 * (m : ℝ) + 2) ^ 2) *
              ((((2 * n).choose (2 * m + 2) : ℕ) : ℝ) *
                (n : ℝ) ^ (2 * n - (2 * m + 2))) := by ring
        _ ≤ (4 * (m : ℝ) + 4) ^ 2 *
              ((((2 * n).choose (2 * m + 2) : ℕ) : ℝ) *
                (n : ℝ) ^ (2 * n - (2 * m + 2))) := by gcongr
  have hpow_c : (n : ℝ) ^ (2 * n - c) = (n : ℝ) ^ (2 * n - r) * (n : ℝ) ^ (r - c) := by
    rw [← pow_add, show (2 * n - r) + (r - c) = 2 * n - c by omega]
  calc (colorAssignProb n 2).real {π : ColorAssign n 2 | C ⊆ T.image π} / (n : ℝ) ^ (2 * n - c)
      ≤ (((2 * n - c).choose (r - c) : ℝ) / (((2 * n).choose r : ℕ) : ℝ)) /
          (n : ℝ) ^ (2 * n - c) := div_le_div_of_nonneg_right hprob_le (by positivity)
    _ = (((2 * n - c).choose (r - c) : ℝ) / (n : ℝ) ^ (r - c)) /
          (((2 * n).choose r : ℕ) : ℝ) / (n : ℝ) ^ (2 * n - r) := by
        rw [hpow_c]; ring
    _ ≤ 2 / (((2 * n).choose r : ℕ) : ℝ) / (n : ℝ) ^ (2 * n - r) := by gcongr
    _ ≤ (4 * (m : ℝ) + 4) ^ 2 / (((2 * n).choose (2 * m) : ℕ) : ℝ) / (n : ℝ) ^ (2 * n - 2 * m) :=
        hratio

private lemma card_filter_emb_subset_le_two {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Finset α) (T : Finset β) :
    (Finset.univ.filter fun g : α ↪ β ↦ ∀ a ∈ A, g a ∈ T).card ≤ T.card.descFactorial A.card *
      (Fintype.card β - A.card).descFactorial (Fintype.card α - A.card) := by
  classical
  let X := {g : α ↪ β // ∀ a ∈ A, g a ∈ T}
  let res (g : X) : ↥A ↪ ↥T := ⟨fun x ↦ ⟨g.1 x.1, g.2 x.1 x.2⟩,
    fun _ _ h ↦ Subtype.ext (g.1.injective (congrArg Subtype.val h))⟩
  rw [← Fintype.card_subtype, ← card_univ, card_eq_sum_card_fiberwise (f := res)
    (fun _ _ ↦ Finset.mem_univ _)]
  have hfib (g₁ : ↥A ↪ ↥T) : (Finset.univ.filter fun g : X ↦ res g = g₁).card ≤
      (Fintype.card β - A.card).descFactorial (Fintype.card α - A.card) := by
    let compA : Finset α := Finset.univ \ A
    let remB : Finset β := Finset.univ \ Finset.univ.image fun x : ↥A ↦ (g₁ x).1
    let ψ (g : {g : X // res g = g₁}) : ↥compA ↪ ↥remB := ⟨fun y ↦ ⟨g.1.1 y.1,
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm ↦ by
        obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hm
        exact (Finset.mem_sdiff.mp y.2).2 (g.1.1.injective
          ((congrArg Subtype.val (DFunLike.congr_fun g.2 x)).trans hx) ▸ x.2)⟩⟩,
      fun _ _ h ↦ Subtype.ext (g.1.1.injective (congrArg Subtype.val h))⟩
    have hψ : Function.Injective ψ := fun g_a g_b h ↦ Subtype.ext (Subtype.ext (DFunLike.ext'
      (funext fun a ↦ if ha : a ∈ A then (congrArg Subtype.val
          (DFunLike.congr_fun g_a.2 ⟨a, ha⟩)).trans
            (congrArg Subtype.val (DFunLike.congr_fun g_b.2 ⟨a, ha⟩)).symm
        else congrArg Subtype.val (DFunLike.congr_fun h
          ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha⟩⟩))))
    have him : (Finset.univ.image fun x : ↥A ↦ (g₁ x).1).card = A.card := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ g₁.injective (Subtype.ext h)), card_univ,
        Fintype.card_coe]
    rw [← Fintype.card_subtype]; refine (Fintype.card_le_of_injective ψ hψ).trans_eq ?_
    rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_coe,
      card_sdiff_of_subset (Finset.subset_univ _), card_sdiff_of_subset (Finset.subset_univ _),
      card_univ, card_univ, him]
  refine (sum_le_sum fun g₁ _ ↦ hfib g₁).trans_eq ?_
  rw [sum_const, card_univ, smul_eq_mul, Fintype.card_embedding_eq, Fintype.card_coe,
    Fintype.card_coe]

/-- Exact component-cut probability bound in $G_{2\text{-out}}(n)$ for an indexed partition `V`. -/
theorem outChoice_part_prob_le {n p : ℕ} (hn3 : 3 ≤ n)
    (V : Fin p → Finset (Fin n)) (hV_ne : ∀ i, 1 ≤ (V i).card)
    (hV_disj : Pairwise (fun i j ↦ Disjoint (V i) (V j)))
    (Δ : Fin p → ℕ) (hΔ : ∀ i, Δ i ≤ 2 * (V i).card) :
    (kOutProb n 2).real {S : OutChoice n 2 | ∀ i : Fin p,
      ((Finset.univ : Finset (Fin n × Fin 2)).filter fun e ↦
        e.1 ∈ V i ∧ outNeighbor S e.1 e.2 ∉ V i).card = Δ i} ≤
      ∏ i : Fin p, ((Nat.choose (2 * (V i).card) (Δ i) : ℝ) *
        (((V i).card : ℝ) / (n : ℝ)) ^ (2 * (V i).card - Δ i)) := by
  classical
  have hn2 : 2 ≤ n - 1 := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1n_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpre : forgetOrder ⁻¹' {S : OutChoice n 2 | ∀ i : Fin p,
        ((Finset.univ : Finset (Fin n × Fin 2)).filter fun e ↦
          e.1 ∈ V i ∧ outNeighbor S e.1 e.2 ∉ V i).card = Δ i} ⊆
      {f : OutInjChoice n 2 | ∀ i : Fin p,
        ((Finset.univ : Finset (Fin n × Fin 2)).filter fun e ↦
          e.1 ∈ V i ∧ (f e.1 e.2).1 ∉ V i).card = Δ i} := by
    intro f hf i
    have hi := hf i
    have hbij : ((Finset.univ : Finset (Fin n × Fin 2)).filter fun e ↦
          e.1 ∈ V i ∧ outNeighbor (forgetOrder f) e.1 e.2 ∉ V i).card =
        ((Finset.univ : Finset (Fin n × Fin 2)).filter fun e ↦
          e.1 ∈ V i ∧ (f e.1 e.2).1 ∉ V i).card :=
      Finset.card_bij (fun e _ ↦ (e.1, (injOrderPerm f e.1).symm e.2))
        (fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have h := (Finset.mem_filter.mp he).2
          have hnb : outNeighbor (forgetOrder f) e.1 e.2 =
              (f e.1 ((injOrderPerm f e.1).symm e.2)).1 := by
            simpa using outNeighbor_forgetOrder_injOrderPerm f e.1 ((injOrderPerm f e.1).symm e.2)
          simpa [hnb] using h⟩)
        (fun e₁ _ e₂ _ h ↦ by
          have h1 : e₁.1 = e₂.1 := (Prod.ext_iff.mp h).1
          have h2 := (Prod.ext_iff.mp h).2; dsimp at h2; rw [h1] at h2
          exact Prod.ext h1 ((injOrderPerm f e₂.1).symm.injective h2))
        (fun e he ↦ ⟨(e.1, injOrderPerm f e.1 e.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [outNeighbor_forgetOrder_injOrderPerm] using (Finset.mem_filter.mp he).2⟩, by simp⟩)
    exact hbij.symm.trans hi
  rw [kOutProb_real_eq_kOutInjProb hn2]
  have : IsProbabilityMeasure (kOutInjProb n 2) := isProbabilityMeasure_kOutInjProb hn2
  refine (measureReal_mono hpre (measure_ne_top _ _)).trans ?_
  let Boxes : Finset (Fin p → Finset (Fin n × Fin 2)) :=
    Fintype.piFinset fun i : Fin p ↦
      (V i ×ˢ (Finset.univ : Finset (Fin 2))).powersetCard (2 * (V i).card - Δ i)
  have hsub_ex : {f : OutInjChoice n 2 | ∀ i : Fin p,
        ((Finset.univ : Finset (Fin n × Fin 2)).filter fun e ↦
          e.1 ∈ V i ∧ (f e.1 e.2).1 ∉ V i).card = Δ i} ⊆
      ⋃ A ∈ Boxes, {f : OutInjChoice n 2 | ∀ i : Fin p, ∀ e ∈ A i, (f e.1 e.2).1 ∈ V i} := by
    intro f hf
    have hex : ∀ i : Fin p, ∃ B ∈ (V i ×ˢ (Finset.univ : Finset (Fin 2))).powersetCard
        (2 * (V i).card - Δ i), ∀ e ∈ B, (f e.1 e.2).1 ∈ V i := fun i ↦ by
      let slots := V i ×ˢ (Finset.univ : Finset (Fin 2))
      have hslots : slots.card = 2 * (V i).card := by
        rw [card_product, card_univ, Fintype.card_fin, mul_comm]
      let Sin := slots.filter fun e ↦ (f e.1 e.2).1 ∈ V i
      have hadd := card_filter_add_card_filter_not (s := slots) (fun e ↦ (f e.1 e.2).1 ∈ V i)
      have hcut : (slots.filter fun e ↦ (f e.1 e.2).1 ∉ V i).card = Δ i := by
        have hEq : slots.filter (fun e ↦ (f e.1 e.2).1 ∉ V i) =
            Finset.univ.filter fun e : Fin n × Fin 2 ↦ e.1 ∈ V i ∧ (f e.1 e.2).1 ∉ V i := by
          ext e; simp [slots]
        rw [hEq]; exact hf i
      rw [hslots, hcut] at hadd
      change Sin.card + Δ i = 2 * (V i).card at hadd
      have hSin_eq : Sin.card = 2 * (V i).card - Δ i := by omega
      exact ⟨Sin, mem_powersetCard.mpr ⟨filter_subset _ _, hSin_eq⟩,
        fun e he ↦ (mem_filter.mp he).2⟩
    choose A hA_mem hA_prop using hex
    exact Set.mem_biUnion (Fintype.mem_piFinset.mpr hA_mem) hA_prop
  have hprod_A : ∀ A ∈ Boxes,
      (kOutInjProb n 2).real {f : OutInjChoice n 2 | ∀ i : Fin p, ∀ e ∈ A i, (f e.1 e.2).1 ∈ V i} ≤
        ∏ i : Fin p, (((V i).card : ℝ) / (n : ℝ)) ^ (2 * (V i).card - Δ i) := fun A hA ↦ by
    have hAm : ∀ i : Fin p, A i ⊆ V i ×ˢ (Finset.univ : Finset (Fin 2)) ∧
        (A i).card = 2 * (V i).card - Δ i := fun i ↦
      mem_powersetCard.mp (Fintype.mem_piFinset.mp hA i)
    let owner (v : Fin n) : ℝ :=
      ∏ i : Fin p, if v ∈ V i then (((V i).card : ℝ) / (n : ℝ)) ^
        ((Finset.univ : Finset (Fin 2)).filter fun j ↦ (v, j) ∈ A i).card else 1
    let P (v : Fin n) (g : Fin 2 ↪ {u : Fin n // u ≠ v}) : Prop :=
      ∀ i : Fin p, ∀ j : Fin 2, (v, j) ∈ A i → (g j).1 ∈ V i
    have heq : {f : OutInjChoice n 2 | ∀ i : Fin p, ∀ e ∈ A i, (f e.1 e.2).1 ∈ V i} =
        {f : OutInjChoice n 2 | ∀ v : Fin n, P v (f v)} := by
      ext f; simp only [Set.mem_ofPred_eq, P]
      exact ⟨fun h v i j hj ↦ h i (v, j) hj, fun h i ⟨v, j⟩ hj ↦ h v i j hj⟩
    have hb (v : Fin n) :
        ((Finset.univ.filter (P v)).card : ℝ) / (((n - 1).descFactorial 2 : ℕ) : ℝ) ≤ owner v := by
      by_cases hex_i : ∃ i : Fin p, v ∈ V i
      · obtain ⟨i₀, hi₀⟩ := hex_i
        have hother : ∀ i : Fin p, i ≠ i₀ → v ∉ V i := fun i hne hvi ↦
          Finset.disjoint_left.mp (hV_disj hne) hvi hi₀
        have hA_other : ∀ i : Fin p, i ≠ i₀ → ∀ j : Fin 2, (v, j) ∉ A i := fun i hne j hj ↦
          hother i hne (mem_product.mp ((hAm i).1 hj)).1
        have hown_eq : owner v = (((V i₀).card : ℝ) / (n : ℝ)) ^
            ((Finset.univ : Finset (Fin 2)).filter fun j ↦ (v, j) ∈ A i₀).card := by
          dsimp [owner]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), ite_eq_left hi₀,
            Finset.prod_eq_one (fun i hi ↦ ite_eq_right (hother i (Finset.ne_of_mem_erase hi))),
            mul_one]
        let Av0 : Finset (Fin 2) := Finset.univ.filter fun j ↦ (v, j) ∈ A i₀
        let Tv0 : Finset {u : Fin n // u ≠ v} := (V i₀).subtype (· ≠ v)
        have hTv0 : Tv0.card = (V i₀).card - 1 := by
          rw [card_subtype, show (V i₀).filter (· ≠ v) = (V i₀).erase v from by
            ext u; simp [mem_erase, and_comm], card_erase_of_mem hi₀]
        have hPv_iff : ∀ g : Fin 2 ↪ {u : Fin n // u ≠ v},
            P v g ↔ ∀ j ∈ Av0, g j ∈ Tv0 := fun g ↦ by
          simp only [P, Av0, Tv0, mem_filter, Finset.mem_univ, true_and, mem_subtype]
          constructor
          · intro h j hj; exact h i₀ j hj
          · intro h i j hj
            by_cases hie : i = i₀
            · subst hie; exact h j hj
            · exact absurd hj (hA_other i hie j)
        have hcard_emb : (Finset.univ.filter (P v)).card ≤
            ((V i₀).card - 1).descFactorial Av0.card *
              (n - 1 - Av0.card).descFactorial (2 - Av0.card) := by
          have hc0 := card_filter_emb_subset_le_two Av0 Tv0
          rw [hTv0, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin,
            Fintype.card_subtype_eq] at hc0
          exact (congrArg card (by ext g; simp [hPv_iff g])).trans_le hc0
        have ha_le : Av0.card ≤ 2 := (card_le_univ _).trans_eq (Fintype.card_fin 2)
        have htn : (V i₀).card ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)
        have hsplit : (n - 1).descFactorial 2 = (n - 1).descFactorial Av0.card *
            (n - 1 - Av0.card).descFactorial (2 - Av0.card) := by
          rw [← descFactorial_split, Nat.add_sub_cancel' ha_le]
        have hpos_rem : (0 : ℝ) <
            (((n - 1 - Av0.card).descFactorial (2 - Av0.card) : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
        rw [hown_eq, hsplit, Nat.cast_mul]
        refine ((div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_emb) (by positivity)).trans_eq
          (by rw [Nat.cast_mul, mul_div_mul_right _ _ hpos_rem.ne'])).trans
          ((descFactorial_div_le_pow (by omega) (ha_le.trans hn2)).trans
            (pow_le_pow_left₀ (by positivity) ((div_le_div_iff₀ h1n_pos hn_pos).mpr ?_) _))
        have hVne0 := hV_ne i₀
        exact_mod_cast (by zify [hVne0, show 1 ≤ n by omega]; nlinarith :
          ((V i₀).card - 1) * n ≤ (V i₀).card * (n - 1))
      · push Not at hex_i
        have hown_eq : owner v = 1 := by
          dsimp [owner]; exact Finset.prod_eq_one fun i _ ↦ ite_eq_right (hex_i i)
        have hle1 : (Finset.univ.filter (P v)).card ≤ (n - 1).descFactorial 2 :=
          (card_le_univ _).trans_eq (by rw [Fintype.card_embedding_eq, Fintype.card_fin,
            Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq])
        simpa [hown_eq] using (div_le_one (Nat.cast_pos.mpr
          (Nat.descFactorial_pos.mpr hn2))).mpr (Nat.cast_le.mpr hle1)
    have hpi_le := heq ▸ kOutInjProb_pi_le hn2 P owner hb
    refine hpi_le.trans_eq ?_
    calc ∏ v : Fin n, owner v
        = ∏ v : Fin n, ∏ i : Fin p, if v ∈ V i then (((V i).card : ℝ) / (n : ℝ)) ^
            ((Finset.univ : Finset (Fin 2)).filter fun j ↦ (v, j) ∈ A i).card else 1 := rfl
      _ = ∏ i : Fin p, ∏ v : Fin n, if v ∈ V i then (((V i).card : ℝ) / (n : ℝ)) ^
            ((Finset.univ : Finset (Fin 2)).filter fun j ↦ (v, j) ∈ A i).card else 1 :=
          Finset.prod_comm
      _ = ∏ i : Fin p, (((V i).card : ℝ) / (n : ℝ)) ^ (2 * (V i).card - Δ i) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_pow_eq_pow_sum]
          congr 1
          have hsum_A : ∑ v ∈ Finset.univ.filter (· ∈ V i),
                ((Finset.univ : Finset (Fin 2)).filter fun j ↦ (v, j) ∈ A i).card =
              (A i).card := by
            rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
            have hpart := Finset.card_eq_sum_card_fiberwise
              (s := A i) (t := V i) (f := Prod.fst) fun e he ↦ (mem_product.mp ((hAm i).1 he)).1
            rw [hpart]
            refine Finset.sum_congr rfl fun v _ ↦ (Finset.card_bij (fun e _ ↦ e.2)
              (fun e he ↦ mem_filter.mpr ⟨Finset.mem_univ _, by
                have he' := mem_filter.mp he
                have heq : (v, e.2) = e := Prod.ext he'.2.symm rfl
                exact heq ▸ he'.1⟩)
              (fun e₁ he₁ e₂ he₂ heq ↦ Prod.ext
                ((mem_filter.mp he₁).2.trans (mem_filter.mp he₂).2.symm) heq)
              (fun j hj ↦ ⟨(v, j), mem_filter.mpr ⟨(mem_filter.mp hj).2, rfl⟩, rfl⟩)).symm
          rw [hsum_A, (hAm i).2]
  calc (kOutInjProb n 2).real {f : OutInjChoice n 2 | ∀ i : Fin p,
          ((Finset.univ : Finset (Fin n × Fin 2)).filter fun e ↦
            e.1 ∈ V i ∧ (f e.1 e.2).1 ∉ V i).card = Δ i}
      ≤ ∑ A ∈ Boxes, (kOutInjProb n 2).real
          {f : OutInjChoice n 2 | ∀ i : Fin p, ∀ e ∈ A i, (f e.1 e.2).1 ∈ V i} :=
        (measureReal_mono (by
          intro f hf
          obtain ⟨A, hA, hfA⟩ := Set.mem_iUnion₂.mp (hsub_ex hf)
          exact Set.mem_biUnion hA hfA) (measure_ne_top _ _)).trans
          (measureReal_biUnion_finset_le _ _)
    _ ≤ ∑ _A ∈ Boxes, ∏ i : Fin p, (((V i).card : ℝ) / (n : ℝ)) ^ (2 * (V i).card - Δ i) :=
        sum_le_sum hprod_A
    _ = (Boxes.card : ℝ) * ∏ i : Fin p, (((V i).card : ℝ) / (n : ℝ)) ^ (2 * (V i).card - Δ i) := by
        rw [sum_const, nsmul_eq_mul]
    _ = (∏ i : Fin p, (Nat.choose (2 * (V i).card) (Δ i) : ℝ)) *
          ∏ i : Fin p, (((V i).card : ℝ) / (n : ℝ)) ^ (2 * (V i).card - Δ i) := by
        congr 1
        dsimp [Boxes]
        rw [Fintype.card_piFinset, Nat.cast_prod]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [Finset.card_powersetCard, card_product, card_univ, Fintype.card_fin, mul_comm,
          Nat.choose_symm (hΔ i)]
    _ = ∏ i : Fin p, ((Nat.choose (2 * (V i).card) (Δ i) : ℝ) *
          (((V i).card : ℝ) / (n : ℝ)) ^ (2 * (V i).card - Δ i)) := by
        rw [← Finset.prod_mul_distrib]

/-- Exact multinomial identity upper bound on the number of ordered tuples of pairwise disjoint
subsets of `U` with prescribed cardinalities `c : Fin q → ℕ`. -/
theorem card_disjoint_tuples_mul_factorial_le {n q : ℕ} (U : Finset (Fin n)) (c : Fin q → ℕ)
    (hc_sum : ∑ j : Fin q, c j ≤ U.card) :
    Nat.card {V : Fin q → Finset (Fin n) //
        Pairwise (fun i j ↦ Disjoint (V i) (V j)) ∧
        (∀ j, V j ⊆ U ∧ (V j).card = c j)} *
      ((U.card - ∑ j : Fin q, c j).factorial * ∏ j : Fin q, (c j).factorial) ≤
      U.card.factorial := by
  classical
  let P (U : Finset (Fin n)) {q : ℕ} (c : Fin q → ℕ) (V : Fin q → Finset (Fin n)) : Prop :=
    Pairwise (fun i j ↦ Disjoint (V i) (V j)) ∧ (∀ j, V j ⊆ U ∧ (V j).card = c j)
  change Nat.card {V : Fin q → Finset (Fin n) // P U c V} *
      ((U.card - ∑ j : Fin q, c j).factorial * ∏ j : Fin q, (c j).factorial) ≤
    U.card.factorial
  have hcard_eq : ∀ (U' : Finset (Fin n)) (q' : ℕ) (c' : Fin q' → ℕ),
      Nat.card {V : Fin q' → Finset (Fin n) // P U' c' V} =
        (Finset.univ.filter fun V : Fin q' → Finset (Fin n) ↦ P U' c' V).card := fun U' q' c' ↦ by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  induction q generalizing U with
  | zero =>
    rw [hcard_eq]
    have hcard1 : (Finset.univ.filter fun V : Fin 0 → Finset (Fin n) ↦ P U c V).card ≤ 1 :=
      Finset.card_le_one.mpr fun V₁ _ V₂ _ ↦ funext fun j ↦ Fin.elim0 j
    simpa using (Nat.mul_le_mul_right U.card.factorial hcard1).trans_eq (one_mul _)
  | succ q ih =>
    rw [hcard_eq]
    let S := Finset.univ.filter fun V : Fin (q + 1) → Finset (Fin n) ↦ P U c V
    have hmaps : ∀ V ∈ S, V 0 ∈ U.powersetCard (c 0) := fun V hV ↦
      Finset.mem_powersetCard.mpr ((Finset.mem_filter.mp hV).2.2 0)
    have hpart := Finset.card_eq_sum_card_fiberwise hmaps
    rw [Fin.sum_univ_succ] at hc_sum ⊢
    rw [Fin.prod_univ_succ]
    let c' : Fin q → ℕ := fun j ↦ c j.succ
    have hfib : ∀ A ∈ U.powersetCard (c 0),
        (S.filter fun V ↦ V 0 = A).card *
          ((U.card - (c 0 + ∑ j : Fin q, c' j)).factorial * ∏ j : Fin q, (c' j).factorial) ≤
          (U.card - c 0).factorial := fun A hA ↦ by
      obtain ⟨hAU, hAc⟩ := Finset.mem_powersetCard.mp hA
      have hUAc : (U \ A).card = U.card - c 0 := by
        rw [Finset.card_sdiff_of_subset hAU, hAc]
      have hc'_sum : ∑ j : Fin q, c' j ≤ (U \ A).card := by
        change ∑ j : Fin q, c j.succ ≤ (U \ A).card
        rw [hUAc]; omega
      let S' := Finset.univ.filter fun V' : Fin q → Finset (Fin n) ↦ P (U \ A) c' V'
      have hinj : (S.filter fun V ↦ V 0 = A).card ≤ S'.card :=
        Finset.card_le_card_of_injOn (t := S') (fun V j ↦ V j.succ)
          (fun V hV ↦ by
            obtain ⟨hVS, hV0⟩ := Finset.mem_filter.mp hV
            obtain ⟨hdisj, hsub⟩ := (Finset.mem_filter.mp hVS).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              fun i j hij ↦ hdisj (Fin.succ_injective _ |>.ne hij), fun j ↦ ⟨?_, (hsub j.succ).2⟩⟩
            have hdisj0 : Disjoint (V j.succ) (V 0) := hdisj (Fin.succ_ne_zero j)
            rw [hV0] at hdisj0
            exact Finset.subset_sdiff.mpr ⟨(hsub j.succ).1, hdisj0⟩)
          (fun V₁ hV₁ V₂ hV₂ heq ↦ funext (Fin.cases
            ((Finset.mem_filter.mp hV₁).2.trans (Finset.mem_filter.mp hV₂).2.symm)
            (fun j ↦ congrFun heq j)))
      have h_ih := ih (U \ A) c' hc'_sum
      rw [hcard_eq, hUAc] at h_ih
      change S'.card * ((U.card - c 0 - ∑ j : Fin q, c' j).factorial *
          ∏ j : Fin q, (c' j).factorial) ≤ (U.card - c 0).factorial at h_ih
      rw [show U.card - (c 0 + ∑ j : Fin q, c' j) = U.card - c 0 - ∑ j : Fin q, c' j by omega]
      exact (Nat.mul_le_mul_right _ hinj).trans h_ih
    have hmul_sum : S.card *
          ((U.card - (c 0 + ∑ j : Fin q, c' j)).factorial * ∏ j : Fin q, (c' j).factorial) ≤
        (U.powersetCard (c 0)).card * (U.card - c 0).factorial := by
      rw [hpart, Finset.sum_mul]
      exact (Finset.sum_le_sum fun A hA ↦ hfib A hA).trans_eq
        (by rw [Finset.sum_const, smul_eq_mul])
    have hch : (U.powersetCard (c 0)).card * (U.card - c 0).factorial * (c 0).factorial =
        U.card.factorial := by
      rw [Finset.card_powersetCard, mul_right_comm,
        Nat.choose_mul_factorial_mul_factorial (by omega)]
    calc S.card * ((U.card - (c 0 + ∑ j : Fin q, c' j)).factorial *
            ((c 0).factorial * ∏ j : Fin q, (c' j).factorial))
        = (S.card * ((U.card - (c 0 + ∑ j : Fin q, c' j)).factorial *
            ∏ j : Fin q, (c' j).factorial)) * (c 0).factorial := by ring
      _ ≤ ((U.powersetCard (c 0)).card * (U.card - c 0).factorial) * (c 0).factorial :=
          Nat.mul_le_mul_right _ hmul_sum
      _ = U.card.factorial := hch

end LargeRegimeTwoHelpers

end Papers.arxiv_2210_01327
