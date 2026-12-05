module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor Kuyanov and Alexey Slizkov,
   "Feynman checkers: number-theoretic properties", arXiv:2210.07306 (main.tex),
   https://arxiv.org/abs/2210.07306v1 (Reviews in Mathematical Physics, 2023,
   DOI: https://doi.org/10.1142/S0129055X23500228). Original paper copyright (c) 2022-2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or copyright holders is implied. See
   README.md. -/


public import Papers.arxiv_2210_07306.Defs

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum

/-!
# Feynman Checkers: Parity Vanishing, Binomial Sums, and Boundary Values

This module formalizes the unit-step (`ε = 1`) binomial sum representations of the Feynman checkers
wave function `a(x, t, m, ε)` and auxiliary functions `ã_1`, `ã_2`, together with light-cone
vanishing and boundary values (Example 1).

## Main declarations

- `Papers.arxiv_2210_07306.waveFunction_eps1_eq_zero_of_even_add`
- `Papers.arxiv_2210_07306.tildeA1_eps1_eq_zero_of_even_add`
- `Papers.arxiv_2210_07306.tildeA2_eps1_eq_zero_of_odd_add`
- `Papers.arxiv_2210_07306.tildeA1_eps1_eq_sum`,
  `Papers.arxiv_2210_07306.tildeA1_eps1_eq_sum_min`
- `Papers.arxiv_2210_07306.tildeA2_eps1_eq_sum`, `Papers.arxiv_2210_07306.tildeA2_eps1_diag`,
  `Papers.arxiv_2210_07306.tildeA2_eps1_neg_diag`
- `Papers.arxiv_2210_07306.waveFunction_diag`,
  `Papers.arxiv_2210_07306.waveFunction_out_of_cone`,
  `Papers.arxiv_2210_07306.waveFunction_two_eps_sub`,
  `Papers.arxiv_2210_07306.waveFunction_sub_two_eps`

## Source correspondence

- §2, Example 1: `waveFunction_diag`,
  `waveFunction_out_of_cone`, `waveFunction_two_eps_sub`, `waveFunction_sub_two_eps`.

## Formalization Notes

- In Example 1, the formulas for `a(2ε - t, t, m, ε)` and
  `a(t - 2ε, t, m, ε)` require `t ≥ 2ε` (`2 ≤ nt`): at `t = ε`, `a(ε, ε, m, ε) = i(1 + m²ε²)⁰`
  whereas the stated formula evaluates to `mε`, and `a(-ε, ε, m, ε) = 0` whereas the stated
  formula evaluates to `mε + i m²ε²`.
-/

public section

namespace Papers.arxiv_2210_07306

/-! ### Private combinatorial bridge for unit-step checker paths -/

private def boolSnoc {n : ℕ} (τ : Fin n → Bool) (b : Bool) : Fin (n + 1) → Bool :=
  Fin.snoc (α := fun _ ↦ Bool) τ b

private lemma boolSnoc_castSucc {n : ℕ} (τ : Fin n → Bool) (b : Bool) (i : Fin n) :
    boolSnoc τ b i.castSucc = τ i :=
  by simp [boolSnoc]

private lemma boolSnoc_last {n : ℕ} (τ : Fin n → Bool) (b : Bool) :
    boolSnoc τ b (Fin.last n) = b :=
  by simp [boolSnoc]

private lemma boolSnoc_apply_zero {n : ℕ} (τ : Fin (n + 1) → Bool) (b : Bool) :
    boolSnoc τ b 0 = τ 0 :=
  by simp [boolSnoc]

private lemma init_boolSnoc {n : ℕ} (τ : Fin n → Bool) (b : Bool) :
    Fin.init (boolSnoc τ b) = τ :=
  by simp [boolSnoc]

private lemma boolSnoc_init_self {n : ℕ} (σ : Fin (n + 1) → Bool) :
    boolSnoc (Fin.init σ) (σ (Fin.last n)) = σ :=
  Fin.snoc_init_self σ

private lemma boolSnoc_injective {n : ℕ} (b : Bool) :
    Function.Injective (fun τ : Fin n → Bool ↦ boolSnoc τ b) := by
  intro τ₁ τ₂ h
  have := congr_arg Fin.init h
  simpa [init_boolSnoc] using this

private def signTurns {n : ℕ} (σ : Fin n → Bool) : ℕ :=
  ((Finset.range (n - 1)).filter fun j ↦
    if hj : j + 1 < n then decide (σ ⟨j + 1, hj⟩ ≠ σ ⟨j, by omega⟩) else false).card

private def trueCount {n : ℕ} (σ : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ σ i = true).card

private lemma turns_pathOfSigns_eq_signTurns {n : ℕ} (σ : Fin n → Bool) :
    turns (pathOfSigns 1 σ) = signTurns σ := by
  classical
  rw [turns_pathOfSigns one_ne_zero σ, signTurns]
  refine Finset.card_bij (fun j _ ↦ j - 1) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    rcases hj with ⟨hjn, h1, h2, hne⟩
    have hlt : j - 1 + 1 < n := by omega
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    rw [dite_eq_left hlt, decide_eq_true_eq]
    have hi1 : (⟨j - 1 + 1, hlt⟩ : Fin n) = ⟨j, h2⟩ := Fin.ext (by simp; omega)
    rw [hi1]
    exact hne
  · intro j₁ hj₁ j₂ hj₂ h
    simp only [Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
    rcases hj₁ with ⟨_, h1₁, _⟩
    rcases hj₂ with ⟨_, h1₂, _⟩
    omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    rcases hj with ⟨hjn, hcond⟩
    have hj1 : j + 1 < n := by omega
    rw [dite_eq_left hj1, decide_eq_true_eq] at hcond
    refine ⟨j + 1, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨hj1, by omega, hj1, hcond⟩

private lemma signTurns_le {n : ℕ} (σ : Fin n → Bool) : signTurns σ ≤ n := by
  calc signTurns σ
      ≤ (Finset.range (n - 1)).card := Finset.card_filter_le _ _
    _ = n - 1 := Finset.card_range _
    _ ≤ n := Nat.sub_le n 1

private lemma signTurns_zero {σ : Fin 1 → Bool} : signTurns σ = 0 := by
  simp [signTurns]

private lemma signTurns_snoc {n : ℕ} (τ : Fin (n + 1) → Bool) (b : Bool) :
    signTurns (boolSnoc τ b) =
      signTurns τ + if b ≠ τ ⟨n, Nat.lt_succ_self n⟩ then 1 else 0 := by
  have hsub : (n + 2) - 1 = n + 1 := by omega
  have hsub' : (n + 1) - 1 = n := by omega
  rw [signTurns, signTurns, hsub, hsub', Finset.range_add_one, Finset.filter_insert]
  have hcast : ∀ j (hj : j + 1 < n + 1),
      (boolSnoc τ b ⟨j + 1, by omega⟩ ≠ boolSnoc τ b ⟨j, by omega⟩) ↔
        (τ ⟨j + 1, hj⟩ ≠ τ ⟨j, by omega⟩) := by
    intro j hj
    have h1 : boolSnoc τ b ⟨j + 1, by omega⟩ = τ ⟨j + 1, hj⟩ :=
      boolSnoc_castSucc τ b ⟨j + 1, hj⟩
    have h2 : boolSnoc τ b ⟨j, by omega⟩ = τ ⟨j, by omega⟩ :=
      boolSnoc_castSucc τ b ⟨j, by omega⟩
    rw [h1, h2]
  have hf : (Finset.range n).filter (fun j ↦
      if hj : j + 1 < n + 2 then
        decide (boolSnoc τ b ⟨j + 1, hj⟩ ≠ boolSnoc τ b ⟨j, by omega⟩)
      else false) =
      (Finset.range n).filter (fun j ↦
        if hj : j + 1 < n + 1 then
          decide (τ ⟨j + 1, hj⟩ ≠ τ ⟨j, by omega⟩)
        else false) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hj, hcond⟩
      have hj1 : j + 1 < n + 1 := by omega
      have hj2 : j + 1 < n + 2 := by omega
      rw [dite_eq_left hj2, decide_eq_true_eq] at hcond
      refine ⟨hj, ?_⟩
      rw [dite_eq_left hj1, decide_eq_true_eq]
      exact (hcast j hj1).mp hcond
    · rintro ⟨hj, hcond⟩
      have hj1 : j + 1 < n + 1 := by omega
      have hj2 : j + 1 < n + 2 := by omega
      rw [dite_eq_left hj1, decide_eq_true_eq] at hcond
      refine ⟨hj, ?_⟩
      rw [dite_eq_left hj2, decide_eq_true_eq]
      exact (hcast j hj1).mpr hcond
  have hlast1 : boolSnoc τ b ⟨n + 1, by omega⟩ = b := boolSnoc_last τ b
  have hlast0 : boolSnoc τ b ⟨n, by omega⟩ = τ ⟨n, Nat.lt_succ_self n⟩ :=
    boolSnoc_castSucc τ b ⟨n, Nat.lt_succ_self n⟩
  by_cases hne : b ≠ τ ⟨n, Nat.lt_succ_self n⟩
  · have hcond : (if hj : n + 1 < n + 2 then
        decide (boolSnoc τ b ⟨n + 1, hj⟩ ≠ boolSnoc τ b ⟨n, by omega⟩) else false) = true := by
      rw [dite_eq_left (by omega), decide_eq_true_eq, hlast1, hlast0]
      exact hne
    rw [ite_eq_left hcond, Finset.card_insert_of_notMem (by simp), hf, ite_eq_left hne]
  · have hcond : (if hj : n + 1 < n + 2 then
        decide (boolSnoc τ b ⟨n + 1, hj⟩ ≠ boolSnoc τ b ⟨n, by omega⟩) else false) = false := by
      rw [dite_eq_left (by omega), decide_eq_false_iff_not, hlast1, hlast0]
      exact hne
    rw [ite_eq_right (fun h ↦ by simp [hlast1, hlast0, hne] at h), hf, ite_eq_right hne, add_zero]

private lemma trueCount_le {n : ℕ} (σ : Fin n → Bool) : trueCount σ ≤ n := by
  calc trueCount σ
      ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := Finset.card_fin n

private lemma trueCount_pos_of_zero {n : ℕ} (hn : 0 < n) {σ : Fin n → Bool}
    (h0 : σ ⟨0, hn⟩ = true) : 1 ≤ trueCount σ := by
  refine Finset.card_pos.mpr ⟨⟨0, hn⟩, ?_⟩
  simp [h0]

private lemma trueCount_snoc {n : ℕ} (τ : Fin n → Bool) (b : Bool) :
    trueCount (boolSnoc τ b) = trueCount τ + if b = true then 1 else 0 := by
  classical
  have huniv : (Finset.univ : Finset (Fin (n + 1))) =
      insert (Fin.last n) ((Finset.univ : Finset (Fin n)).map Fin.castSuccEmb) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply,
      true_iff]
    refine Fin.lastCases (Or.inl rfl) (fun j ↦ Or.inr ⟨j, trivial, rfl⟩) i
  have hnot : Fin.last n ∉ (Finset.univ : Finset (Fin n)).map Fin.castSuccEmb := by
    simp only [Finset.mem_map, Finset.mem_univ, Fin.castSuccEmb_apply, true_and, not_exists]
    intro j hj
    have hval : (j : ℕ) = n := congr_arg Fin.val hj
    omega
  rw [trueCount, huniv, Finset.filter_insert]
  have hmap : ((Finset.univ : Finset (Fin n)).map Fin.castSuccEmb).filter
      (fun i ↦ boolSnoc τ b i = true) =
      ((Finset.univ : Finset (Fin n)).filter (fun j ↦ τ j = true)).map Fin.castSuccEmb := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_map, Fin.castSuccEmb_apply, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, htrue⟩
      refine ⟨j, ?_, rfl⟩
      simpa [boolSnoc_castSucc] using htrue
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, rfl⟩, by simpa [boolSnoc_castSucc] using hj⟩
  by_cases hb : b = true
  · have hlast : boolSnoc τ b (Fin.last n) = true := by rw [boolSnoc_last, hb]
    have hnot' : Fin.last n ∉ ((Finset.univ : Finset (Fin n)).map Fin.castSuccEmb).filter
        (fun i ↦ boolSnoc τ b i = true) := fun hmem ↦ hnot (Finset.mem_filter.mp hmem).1
    rw [ite_eq_left hlast, Finset.card_insert_of_notMem hnot', hmap, Finset.card_map,
      ← trueCount, ite_eq_left hb]
  · have hlast : ¬ (boolSnoc τ b (Fin.last n) = true) := by rw [boolSnoc_last]; exact hb
    rw [ite_eq_right hlast, hmap, Finset.card_map, ← trueCount, ite_eq_right hb, add_zero]

private lemma sum_signs_eq {n : ℕ} (σ : Fin n → Bool) :
    (∑ i : Fin n, (if σ i then (1 : ℝ) else -1)) = 2 * (trueCount σ : ℝ) - (n : ℝ) := by
  have hterm : ∀ i : Fin n, (if σ i then (1 : ℝ) else -1) =
      (if σ i = true then (2 : ℝ) else 0) - 1 := by
    intro i
    cases σ i <;> norm_num
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← Finset.sum_filter]
  simp [trueCount, mul_comm]

private lemma signTurns_even_iff_last {n : ℕ} :
    ∀ (σ : Fin (n + 1) → Bool),
      σ ⟨0, Nat.zero_lt_succ n⟩ = true →
      (Even (signTurns σ) ↔ σ ⟨n, Nat.lt_succ_self n⟩ = true) := by
  induction n with
  | zero =>
    intro σ h0
    have h0' : σ 0 = true := h0
    simp [signTurns_zero, h0']
  | succ n ih =>
    intro σ h0
    have hsplit : σ = boolSnoc (Fin.init σ) (σ (Fin.last (n + 1))) :=
      (boolSnoc_init_self σ).symm
    set τ := Fin.init σ
    set b := σ (Fin.last (n + 1))
    have hτ0 : τ ⟨0, Nat.zero_lt_succ n⟩ = true := by
      simpa [τ, Fin.init_def] using h0
    have ihτ := ih τ hτ0
    have hturns : signTurns σ =
        signTurns τ + if b ≠ τ ⟨n, Nat.lt_succ_self n⟩ then 1 else 0 := by
      conv_lhs => rw [hsplit]
      exact signTurns_snoc τ b
    have hlast : σ ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ = b := rfl
    rw [hturns, hlast]
    cases hb : b <;> cases hτn : τ ⟨n, Nat.lt_succ_self n⟩
    · simp only [ne_eq, Bool.false_eq_true, not_true_eq_false, ↓reduceIte, add_zero, iff_false]
      rw [hτn] at ihτ
      exact fun hev ↦ Bool.false_ne_true (ihτ.mp hev)
    · simp only [ne_eq, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, iff_false]
      rw [hτn] at ihτ
      rcases ihτ.mpr rfl with ⟨m, hm⟩
      rw [hm]
      rintro ⟨k, hk⟩
      omega
    · simp only [ne_eq, Bool.true_eq_false, not_false_eq_true, ↓reduceIte, iff_true]
      rw [hτn] at ihτ
      have hodd : Odd (signTurns τ) := Nat.not_even_iff_odd.mp fun hev ↦
        Bool.false_ne_true (ihτ.mp hev)
      rcases hodd with ⟨m, hm⟩
      exact ⟨m + 1, by omega⟩
    · simp only [ne_eq, not_true_eq_false, ↓reduceIte, add_zero, iff_true]
      rw [hτn] at ihτ
      exact ihτ.mpr rfl

private lemma admissiblePaths_eq_image (x : ℝ) (n : ℕ) :
    admissiblePaths x (n : ℝ) 1 =
      ((Finset.univ : Finset (Fin n → Bool)).filter
        (fun σ ↦ (∑ i : Fin n, (if σ i then (1 : ℝ) else -1)) = x ∧
          ∃ hn : 0 < n, σ ⟨0, hn⟩ = true)).image (pathOfSigns 1) := by
  classical
  ext s
  rw [mem_admissiblePaths_iff zero_lt_one, Finset.mem_image]
  constructor
  · intro hs
    have hsdef := (isAdmissibleCheckerPath_def x (n : ℝ) 1 s).mp hs
    obtain ⟨σ', hs_eq⟩ := eq_pathOfSigns_of_isCheckerPath zero_lt_one hsdef.1 hsdef.2.1
    have hadm := (isAdmissibleCheckerPath_pathOfSigns_iff zero_lt_one σ').mp (hs_eq ▸ hs)
    have hlen : s.length - 1 = n := by
      have h1 : ((s.length - 1 : ℕ) : ℝ) = (n : ℝ) := by
        simpa using hadm.2.1
      exact Nat.cast_injective h1
    let σ : Fin n → Bool := fun i ↦ σ' (Fin.cast hlen.symm i)
    have hpath : pathOfSigns 1 σ = s := by
      rw [hs_eq]
      generalize hlen = h at σ
      subst h
      rfl
    refine ⟨σ, ?_, hpath⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hadm' := (isAdmissibleCheckerPath_pathOfSigns_iff zero_lt_one σ).mp (hpath ▸ hs)
    exact ⟨hadm'.1, hadm'.2.2⟩
  · rintro ⟨σ, hσ, rfl⟩
    rw [Finset.mem_filter] at hσ
    exact (isAdmissibleCheckerPath_pathOfSigns_iff zero_lt_one σ).mpr
      ⟨hσ.2.1, by simp, hσ.2.2⟩

private def admissibleSignFinset (n k : ℕ) : Finset (Fin (n + 1) → Bool) :=
  Finset.univ.filter fun σ ↦
    σ ⟨0, Nat.zero_lt_succ n⟩ = true ∧ trueCount σ = k + 1

private def evenTurnFinset (n k r : ℕ) : Finset (Fin (n + 1) → Bool) :=
  (admissibleSignFinset n k).filter fun σ ↦ signTurns σ = 2 * r

private def oddTurnFinset (n k r : ℕ) : Finset (Fin (n + 1) → Bool) :=
  (admissibleSignFinset n k).filter fun σ ↦ signTurns σ = 2 * r + 1

private lemma mem_admissibleSignFinset_iff {n k : ℕ} {σ : Fin (n + 1) → Bool} :
    σ ∈ admissibleSignFinset n k ↔
      σ ⟨0, Nat.zero_lt_succ n⟩ = true ∧ trueCount σ = k + 1 := by
  simp only [admissibleSignFinset, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma mem_evenTurnFinset_iff {n k r : ℕ} {σ : Fin (n + 1) → Bool} :
    σ ∈ evenTurnFinset n k r ↔
      σ ⟨0, Nat.zero_lt_succ n⟩ = true ∧ trueCount σ = k + 1 ∧ signTurns σ = 2 * r := by
  simp [evenTurnFinset, mem_admissibleSignFinset_iff, and_assoc]

private lemma mem_oddTurnFinset_iff {n k r : ℕ} {σ : Fin (n + 1) → Bool} :
    σ ∈ oddTurnFinset n k r ↔
      σ ⟨0, Nat.zero_lt_succ n⟩ = true ∧ trueCount σ = k + 1 ∧ signTurns σ = 2 * r + 1 := by
  simp [oddTurnFinset, mem_admissibleSignFinset_iff, and_assoc]

private lemma card_even_odd_turnFinset :
    ∀ n k r : ℕ,
      (evenTurnFinset n k r).card =
          (if k < n then
            if r = 0 then 0 else Nat.choose k r * Nat.choose (n - k - 1) (r - 1)
          else if k = n ∧ r = 0 then 1 else 0) ∧
        (oddTurnFinset n k r).card =
          (if k < n then Nat.choose k r * Nat.choose (n - k - 1) r else 0) := by
  intro n
  induction n with
  | zero =>
    intro k r
    constructor
    · by_cases hk : k = 0
      · subst hk
        by_cases hr : r = 0
        · subst hr
          have hset : evenTurnFinset 0 0 0 = {fun _ ↦ true} := by
            ext σ
            rw [mem_evenTurnFinset_iff, Finset.mem_singleton]
            constructor
            · rintro ⟨h0, _, _⟩
              ext i
              fin_cases i
              exact h0
            · rintro rfl
              refine ⟨rfl, ?_, signTurns_zero⟩
              simp [trueCount]
          simp [hset]
        · have hset : evenTurnFinset 0 0 r = ∅ := by
            ext σ
            simp only [mem_evenTurnFinset_iff, Finset.notMem_empty, iff_false, not_and]
            intro _ _ hturns
            have := signTurns_zero (σ := σ)
            omega
          simp [hset, hr]
      · have hset : evenTurnFinset 0 k r = ∅ := by
          ext σ
          simp only [mem_evenTurnFinset_iff, Finset.notMem_empty, iff_false, not_and]
          intro _ htc _
          have hle := trueCount_le σ
          omega
        simp [hset, hk]
    · have hset : oddTurnFinset 0 k r = ∅ := by
        ext σ
        simp only [mem_oddTurnFinset_iff, Finset.notMem_empty, iff_false, not_and]
        intro _ _ hturns
        have := signTurns_zero (σ := σ)
        omega
      simp [hset]
  | succ n ih =>
    intro k r
    constructor
    · cases k with
      | zero =>
        have hset : evenTurnFinset (n + 1) 0 r = ∅ := by
          ext σ
          simp only [mem_evenTurnFinset_iff, Finset.notMem_empty, iff_false, not_and]
          intro h0 htc hturns
          have hlast : σ ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ = true :=
            (signTurns_even_iff_last σ h0).mp ⟨r, by omega⟩
          have hsplit : σ = boolSnoc (Fin.init σ) true := by
            simpa [Fin.last, hlast] using (boolSnoc_init_self σ).symm
          have htc' : trueCount σ = trueCount (Fin.init σ) + 1 := by
            conv_lhs => rw [hsplit]
            rw [trueCount_snoc]
            rfl
          have hτ0 : (Fin.init σ) ⟨0, Nat.zero_lt_succ n⟩ = true := by
            simpa [Fin.init_def] using h0
          have hpos := trueCount_pos_of_zero (Nat.zero_lt_succ n) hτ0
          omega
        rw [hset, Finset.card_empty]
        cases r <;> simp
      | succ k =>
        cases r with
        | zero =>
          have hset : evenTurnFinset (n + 1) (k + 1) 0 =
              (evenTurnFinset n k 0).image (fun τ ↦ boolSnoc τ true) := by
            ext σ
            rw [mem_evenTurnFinset_iff, Finset.mem_image]
            constructor
            · rintro ⟨h0, htc, hturns⟩
              have hlast : σ ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ = true :=
                (signTurns_even_iff_last σ h0).mp ⟨0, by omega⟩
              have hsplit : σ = boolSnoc (Fin.init σ) true := by
                simpa [Fin.last, hlast] using (boolSnoc_init_self σ).symm
              refine ⟨Fin.init σ, ?_, hsplit.symm⟩
              rw [mem_evenTurnFinset_iff]
              have hτ0 : (Fin.init σ) ⟨0, Nat.zero_lt_succ n⟩ = true := by
                simpa [Fin.init_def] using h0
              have htc' : trueCount (Fin.init σ) = k + 1 := by
                have htc_snoc : trueCount σ = trueCount (Fin.init σ) + 1 := by
                  conv_lhs => rw [hsplit]
                  rw [trueCount_snoc]
                  rfl
                omega
              have hturns' : signTurns (Fin.init σ) = 0 := by
                have hs_snoc : signTurns σ =
                    signTurns (Fin.init σ) +
                      if true ≠ (Fin.init σ) ⟨n, Nat.lt_succ_self n⟩ then 1 else 0 := by
                  conv_lhs => rw [hsplit]
                  exact signTurns_snoc (Fin.init σ) true
                omega
              exact ⟨hτ0, htc', hturns'⟩
            · rintro ⟨τ, hτ, rfl⟩
              rw [mem_evenTurnFinset_iff] at hτ
              refine ⟨?_, ?_, ?_⟩
              · simpa [boolSnoc_apply_zero] using hτ.1
              · rw [trueCount_snoc, ite_eq_left rfl, hτ.2.1]
              · have hτlast : τ ⟨n, Nat.lt_succ_self n⟩ = true :=
                  (signTurns_even_iff_last τ hτ.1).mp ⟨0, by omega⟩
                rw [signTurns_snoc, hτlast, hτ.2.2]
                simp
          rw [hset, Finset.card_image_of_injective _ (boolSnoc_injective true), (ih k 0).1]
          by_cases hkn : k < n
          · simp [hkn]
          · by_cases hke : k = n
            · simp [hke]
            · have h1 : ¬ (k + 1 < n + 1) := by omega
              have h2 : ¬ (k + 1 = n + 1) := by omega
              simp [hkn, hke, h1]
        | succ r =>
          have hdisj : Disjoint (evenTurnFinset n k (r + 1)) (oddTurnFinset n k r) := by
            rw [Finset.disjoint_left]
            intro τ h1 h2
            rw [mem_evenTurnFinset_iff] at h1
            rw [mem_oddTurnFinset_iff] at h2
            omega
          have hset : evenTurnFinset (n + 1) (k + 1) (r + 1) =
              ((evenTurnFinset n k (r + 1)) ∪ (oddTurnFinset n k r)).image
                (fun τ ↦ boolSnoc τ true) := by
            ext σ
            rw [mem_evenTurnFinset_iff, Finset.mem_image]
            constructor
            · rintro ⟨h0, htc, hturns⟩
              have hlast : σ ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ = true :=
                (signTurns_even_iff_last σ h0).mp ⟨r + 1, by omega⟩
              have hsplit : σ = boolSnoc (Fin.init σ) true := by
                simpa [Fin.last, hlast] using (boolSnoc_init_self σ).symm
              have hτ0 : (Fin.init σ) ⟨0, Nat.zero_lt_succ n⟩ = true := by
                simpa [Fin.init_def] using h0
              have htc' : trueCount (Fin.init σ) = k + 1 := by
                have htc_snoc : trueCount σ = trueCount (Fin.init σ) + 1 := by
                  conv_lhs => rw [hsplit]
                  rw [trueCount_snoc]
                  rfl
                omega
              have hturns' : signTurns σ = signTurns (Fin.init σ) +
                  if true ≠ (Fin.init σ) ⟨n, Nat.lt_succ_self n⟩ then 1 else 0 := by
                conv_lhs => rw [hsplit]
                exact signTurns_snoc (Fin.init σ) true
              refine ⟨Fin.init σ, ?_, hsplit.symm⟩
              rw [Finset.mem_union, mem_evenTurnFinset_iff, mem_oddTurnFinset_iff]
              cases hτlast : (Fin.init σ) ⟨n, Nat.lt_succ_self n⟩
              · right
                rw [hτlast] at hturns'
                have h1 : (if true ≠ false then 1 else 0) = 1 := rfl
                rw [h1] at hturns'
                exact ⟨hτ0, htc', by omega⟩
              · left
                rw [hτlast] at hturns'
                have h0' : (if true ≠ true then 1 else 0) = 0 := rfl
                rw [h0', add_zero] at hturns'
                exact ⟨hτ0, htc', by omega⟩
            · rintro ⟨τ, hτ, rfl⟩
              rw [Finset.mem_union, mem_evenTurnFinset_iff, mem_oddTurnFinset_iff] at hτ
              rcases hτ with hτ | hτ
              · have hτlast : τ ⟨n, Nat.lt_succ_self n⟩ = true :=
                  (signTurns_even_iff_last τ hτ.1).mp ⟨r + 1, by omega⟩
                refine ⟨by simpa [boolSnoc_apply_zero] using hτ.1, ?_, ?_⟩
                · rw [trueCount_snoc, ite_eq_left rfl, hτ.2.1]
                · rw [signTurns_snoc, hτlast, hτ.2.2]
                  simp
              · have hτlast : τ ⟨n, Nat.lt_succ_self n⟩ ≠ true := by
                  intro ht
                  have hev := (signTurns_even_iff_last τ hτ.1).mpr ht
                  rcases hev with ⟨m, hm⟩
                  omega
                refine ⟨by simpa [boolSnoc_apply_zero] using hτ.1, ?_, ?_⟩
                · rw [trueCount_snoc, ite_eq_left rfl, hτ.2.1]
                · rw [signTurns_snoc, ite_eq_left hτlast.symm, hτ.2.2]
                  ring
          rw [hset, Finset.card_image_of_injective _ (boolSnoc_injective true),
            Finset.card_union_of_disjoint hdisj, (ih k (r + 1)).1, (ih k r).2]
          by_cases hkn : k < n
          · have hk1n1 : k + 1 < n + 1 := by omega
            have hsub2 : n + 1 - (k + 1) - 1 = n - k - 1 := by omega
            simp only [hk1n1, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
              Nat.add_sub_cancel, hkn, hsub2]
            rw [← Nat.add_mul, Nat.add_comm (Nat.choose k (r + 1)), ← Nat.choose_succ_succ']
          · have hk1n1 : ¬ (k + 1 < n + 1) := by omega
            by_cases hke : k = n
            · simp [hke]
            · simp [hkn, hke]
    · have hdisj : Disjoint (evenTurnFinset n k r) (oddTurnFinset n k r) := by
        rw [Finset.disjoint_left]
        intro τ h1 h2
        rw [mem_evenTurnFinset_iff] at h1
        rw [mem_oddTurnFinset_iff] at h2
        omega
      have hset : oddTurnFinset (n + 1) k r =
          ((evenTurnFinset n k r) ∪ (oddTurnFinset n k r)).image
            (fun τ ↦ boolSnoc τ false) := by
        ext σ
        rw [mem_oddTurnFinset_iff, Finset.mem_image]
        constructor
        · rintro ⟨h0, htc, hturns⟩
          have hlast : σ ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ = false := by
            have hne : ¬ Even (signTurns σ) := by
              rw [Nat.not_even_iff_odd]
              exact ⟨r, hturns⟩
            have hnt : σ ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ ≠ true :=
              mt (signTurns_even_iff_last σ h0).mpr hne
            cases hb : σ ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
            · rfl
            · exact (hnt hb).elim
          have hsplit : σ = boolSnoc (Fin.init σ) false := by
            simpa [Fin.last, hlast] using (boolSnoc_init_self σ).symm
          have hτ0 : (Fin.init σ) ⟨0, Nat.zero_lt_succ n⟩ = true := by
            simpa [Fin.init_def] using h0
          have htc' : trueCount (Fin.init σ) = k + 1 := by
            have htc_snoc : trueCount σ = trueCount (Fin.init σ) := by
              conv_lhs => rw [hsplit]
              rw [trueCount_snoc]
              rfl
            omega
          have hturns' : signTurns σ = signTurns (Fin.init σ) +
              if false ≠ (Fin.init σ) ⟨n, Nat.lt_succ_self n⟩ then 1 else 0 := by
            conv_lhs => rw [hsplit]
            exact signTurns_snoc (Fin.init σ) false
          refine ⟨Fin.init σ, ?_, hsplit.symm⟩
          rw [Finset.mem_union, mem_evenTurnFinset_iff, mem_oddTurnFinset_iff]
          cases hτlast : (Fin.init σ) ⟨n, Nat.lt_succ_self n⟩
          · right
            rw [hτlast] at hturns'
            have h0' : (if false ≠ false then 1 else 0) = 0 := rfl
            rw [h0', add_zero] at hturns'
            exact ⟨hτ0, htc', by omega⟩
          · left
            rw [hτlast] at hturns'
            have h1' : (if false ≠ true then 1 else 0) = 1 := rfl
            rw [h1'] at hturns'
            exact ⟨hτ0, htc', by omega⟩
        · rintro ⟨τ, hτ, rfl⟩
          rw [Finset.mem_union, mem_evenTurnFinset_iff, mem_oddTurnFinset_iff] at hτ
          rcases hτ with hτ | hτ
          · have hτlast : τ ⟨n, Nat.lt_succ_self n⟩ = true :=
              (signTurns_even_iff_last τ hτ.1).mp ⟨r, by omega⟩
            refine ⟨by simpa [boolSnoc_apply_zero] using hτ.1, ?_, ?_⟩
            · rw [trueCount_snoc]
              simpa using hτ.2.1
            · rw [signTurns_snoc, hτlast, ite_eq_left (by decide), hτ.2.2]
          · have hτlast : τ ⟨n, Nat.lt_succ_self n⟩ = false := by
              have hne : ¬ Even (signTurns τ) := by
                rw [Nat.not_even_iff_odd]
                exact ⟨r, hτ.2.2⟩
              have hnt : τ ⟨n, Nat.lt_succ_self n⟩ ≠ true :=
                mt (signTurns_even_iff_last τ hτ.1).mpr hne
              cases hb : τ ⟨n, Nat.lt_succ_self n⟩
              · rfl
              · exact (hnt hb).elim
            refine ⟨by simpa [boolSnoc_apply_zero] using hτ.1, ?_, ?_⟩
            · rw [trueCount_snoc]
              simpa using hτ.2.1
            · rw [signTurns_snoc, hτlast, ite_eq_right (by decide), add_zero, hτ.2.2]
      rw [hset, Finset.card_image_of_injective _ (boolSnoc_injective false),
        Finset.card_union_of_disjoint hdisj, (ih k r).1, (ih k r).2]
      by_cases hkn : k < n
      · have hk1n1 : k < n + 1 := by omega
        simp only [hkn, ↓reduceIte, hk1n1]
        cases r with
        | zero =>
          simp only [↓reduceIte, Nat.choose_zero_right, mul_one, zero_add]
        | succ r =>
          have hsub : n - k - 1 + 1 = n - k := by omega
          have hsub2 : n + 1 - k - 1 = n - k := by omega
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
            hsub2]
          rw [Nat.add_comm (Nat.choose k (r + 1) * _), ← Nat.mul_add,
            Nat.add_comm ((n - k - 1).choose (r + 1)), ← Nat.choose_succ_succ' (n - k - 1) r, hsub]
      · by_cases hke : k = n
        · subst hke
          have hkn1 : k < k + 1 := Nat.lt_succ_self k
          simp only [lt_self_iff_false, ↓reduceIte, true_and, hkn1]
          cases r with
          | zero => simp
          | succ r => simp
        · have hkn1 : ¬ (k < n + 1) := by omega
          simp [hkn, hke, hkn1]

private lemma sum_admissibleSignFinset_eq (n k : ℕ) (m : ℝ) :
    Complex.I * ∑ σ ∈ admissibleSignFinset n k, (-Complex.I * (m : ℂ)) ^ signTurns σ =
      ((∑ r ∈ Finset.range (n + 1),
          ((oddTurnFinset n k r).card : ℝ) * m * (-m ^ 2) ^ r : ℝ) : ℂ) +
        Complex.I * ((∑ r ∈ Finset.range (n + 1),
          ((evenTurnFinset n k r).card : ℝ) * (-m ^ 2) ^ r : ℝ) : ℂ) := by
  have hpart :
      ∑ σ ∈ admissibleSignFinset n k, (-Complex.I * (m : ℂ)) ^ signTurns σ =
        ∑ r ∈ Finset.range (n + 1),
          (((evenTurnFinset n k r).card : ℂ) * (-Complex.I * (m : ℂ)) ^ (2 * r) +
            ((oddTurnFinset n k r).card : ℂ) * (-Complex.I * (m : ℂ)) ^ (2 * r + 1)) := by
    have hsplit : ∑ σ ∈ admissibleSignFinset n k, (-Complex.I * (m : ℂ)) ^ signTurns σ =
        ∑ c ∈ Finset.range (2 * (n + 1)),
          (((admissibleSignFinset n k).filter (fun σ ↦ signTurns σ = c)).card : ℂ) *
            (-Complex.I * (m : ℂ)) ^ c := by
      have hfib := Finset.sum_fiberwise_of_maps_to' (s := admissibleSignFinset n k)
        (t := Finset.range (2 * (n + 1))) (g := fun σ ↦ signTurns σ)
        (fun σ _ ↦ Finset.mem_range.mpr (by have := signTurns_le σ; omega))
        (fun c ↦ (-Complex.I * (m : ℂ)) ^ c)
      rw [← hfib]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hsplit]
    have hpair : ∀ N : ℕ, ∀ f : ℕ → ℂ,
        ∑ c ∈ Finset.range (2 * N), f c =
          ∑ r ∈ Finset.range N, (f (2 * r) + f (2 * r + 1)) := by
      intro N f
      induction N with
      | zero => simp
      | succ N ihN =>
        rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ihN,
          Finset.sum_range_succ]
        ring
    rw [hpair]
    rfl
  rw [hpart, Finset.mul_sum]
  have heven_term : ∀ r : ℕ,
      Complex.I * (((evenTurnFinset n k r).card : ℂ) * (-Complex.I * (m : ℂ)) ^ (2 * r)) =
        Complex.I * (((evenTurnFinset n k r).card : ℝ) * (-m ^ 2) ^ r : ℝ) := by
    intro r
    have hsq : (-Complex.I * (m : ℂ)) ^ 2 = ((-(m ^ 2) : ℝ) : ℂ) := by
      push_cast
      calc (-Complex.I * (m : ℂ)) ^ 2 = Complex.I ^ 2 * (m : ℂ) ^ 2 := by ring
        _ = -(m : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
    rw [pow_mul, hsq]
    push_cast
    ring
  have hodd_term : ∀ r : ℕ,
      Complex.I * (((oddTurnFinset n k r).card : ℂ) * (-Complex.I * (m : ℂ)) ^ (2 * r + 1)) =
        (((oddTurnFinset n k r).card : ℝ) * m * (-m ^ 2) ^ r : ℝ) := by
    intro r
    have hsq : (-Complex.I * (m : ℂ)) ^ 2 = ((-(m ^ 2) : ℝ) : ℂ) := by
      push_cast
      calc (-Complex.I * (m : ℂ)) ^ 2 = Complex.I ^ 2 * (m : ℂ) ^ 2 := by ring
        _ = -(m : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
    rw [pow_succ, pow_mul, hsq]
    push_cast
    calc Complex.I * (((oddTurnFinset n k r).card : ℂ) *
            ((-(m : ℂ) ^ 2) ^ r * (-Complex.I * (m : ℂ))))
        = (-Complex.I ^ 2) * (((oddTurnFinset n k r).card : ℂ) * (m : ℂ) *
            (-(m : ℂ) ^ 2) ^ r) := by ring
      _ = ((oddTurnFinset n k r).card : ℂ) * (m : ℂ) * (-(m : ℂ) ^ 2) ^ r := by
        rw [Complex.I_sq]; ring
  simp_rw [mul_add, heven_term, hodd_term, Finset.sum_add_distrib, ← Finset.mul_sum]
  push_cast
  ring

private lemma waveFunction_eps1_grid_eq (t k : ℕ) (m : ℝ) :
    waveFunction (-(t : ℤ) + 2 * (k : ℤ) + 1 : ℤ) ((t + 1 : ℕ) : ℝ) m 1 =
      ((1 + m ^ 2 : ℝ) ^ (-(t : ℝ) / 2) : ℝ) *
        (((∑ r ∈ Finset.range (t + 1),
            ((oddTurnFinset t k r).card : ℝ) * m * (-m ^ 2) ^ r : ℝ) : ℂ) +
          Complex.I * ((∑ r ∈ Finset.range (t + 1),
            ((evenTurnFinset t k r).card : ℝ) * (-m ^ 2) ^ r : ℝ) : ℂ)) := by
  rw [waveFunction_def]
  have hexp : (1 - ((t + 1 : ℕ) : ℝ) / 1) / 2 = -(t : ℝ) / 2 := by
    push_cast
    ring
  have hcone : (1 + m ^ 2 * (1 : ℝ) ^ 2 : ℝ) = 1 + m ^ 2 := by ring
  rw [hexp, hcone, admissiblePaths_eq_image _ (t + 1)]
  have hinj : Set.InjOn (pathOfSigns 1)
      (((Finset.univ : Finset (Fin (t + 1) → Bool)).filter
        (fun σ ↦ (∑ i : Fin (t + 1), (if σ i then (1 : ℝ) else -1)) =
            ((-(t : ℤ) + 2 * (k : ℤ) + 1 : ℤ) : ℝ) ∧
          ∃ hn : 0 < t + 1, σ ⟨0, hn⟩ = true)) : Set (Fin (t + 1) → Bool)) :=
    fun _ _ _ _ h ↦ pathOfSigns_injective one_ne_zero h
  rw [Finset.sum_image hinj]
  have hfilt : ((Finset.univ : Finset (Fin (t + 1) → Bool)).filter
      (fun σ ↦ (∑ i : Fin (t + 1), (if σ i then (1 : ℝ) else -1)) =
          ((-(t : ℤ) + 2 * (k : ℤ) + 1 : ℤ) : ℝ) ∧
        ∃ hn : 0 < t + 1, σ ⟨0, hn⟩ = true)) = admissibleSignFinset t k := by
    ext σ
    rw [Finset.mem_filter, mem_admissibleSignFinset_iff]
    simp only [Finset.mem_univ, true_and, sum_signs_eq]
    constructor
    · rintro ⟨hsum, ⟨_, h0⟩⟩
      refine ⟨h0, ?_⟩
      have hcast : (2 * (trueCount σ : ℝ) - ((t + 1 : ℕ) : ℝ)) =
          (-(t : ℝ) + 2 * (k : ℝ) + 1) := by
        simpa using hsum
      have hreal : (trueCount σ : ℝ) = ((k + 1 : ℕ) : ℝ) := by
        push_cast at hcast ⊢
        linarith
      exact Nat.cast_injective hreal
    · rintro ⟨h0, htc⟩
      refine ⟨?_, ⟨Nat.zero_lt_succ t, h0⟩⟩
      rw [htc]
      push_cast
      ring
  rw [hfilt]
  have hsum : ∑ σ ∈ admissibleSignFinset t k,
      (-Complex.I * (m : ℂ) * ((1 : ℝ) : ℂ)) ^ turns (pathOfSigns 1 σ) =
      ∑ σ ∈ admissibleSignFinset t k, (-Complex.I * (m : ℂ)) ^ signTurns σ := by
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [turns_pathOfSigns_eq_signTurns]
    simp
  rw [hsum, mul_assoc, sum_admissibleSignFinset_eq]

private lemma real_mul_real_add_I_re (c a b : ℝ) :
    ((c : ℂ) * ((a : ℂ) + Complex.I * (b : ℂ))).re = c * a := by
  simp

private lemma real_mul_real_add_I_im (c a b : ℝ) :
    ((c : ℂ) * ((a : ℂ) + Complex.I * (b : ℂ))).im = c * b := by
  simp

/-! ### Section 2: Parity vanishing and explicit binomial sum representations (`ε = 1`) -/

/-- For `ε = 1`, `waveFunction x (t + 1) m 1` vanishes whenever `x + t` is even. -/
theorem waveFunction_eps1_eq_zero_of_even_add {x : ℤ} {t : ℕ} {m : ℝ}
    (h : Even (x + (t : ℤ))) :
    waveFunction x (t + 1 : ℕ) m 1 = 0 := by
  rw [waveFunction_def, admissiblePaths_eq_image _ (t + 1)]
  have hempty : ((Finset.univ : Finset (Fin (t + 1) → Bool)).filter
      (fun σ ↦ (∑ i : Fin (t + 1), (if σ i then (1 : ℝ) else -1)) = (x : ℝ) ∧
        ∃ hn : 0 < t + 1, σ ⟨0, hn⟩ = true)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro σ _ ⟨hsum, _⟩
    rw [sum_signs_eq] at hsum
    have hint : (2 * (trueCount σ : ℤ) - ((t + 1 : ℕ) : ℤ) : ℤ) = x := by
      exact_mod_cast hsum
    rcases h with ⟨q, hq⟩
    omega
  rw [hempty, Finset.image_empty, Finset.sum_empty, mul_zero]

/-- For `ε = 1`, `ã_1(x, t, m, 1)` vanishes whenever `x + t` is even. -/
theorem tildeA1_eps1_eq_zero_of_even_add {x : ℤ} {t : ℕ} {m : ℝ}
    (h : Even (x + (t : ℤ))) :
    tildeA1 x t m 1 = 0 := by
  rw [tildeA1_def]
  have ht : (t : ℝ) + 1 = ((t + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [ht, waveFunction_eps1_eq_zero_of_even_add h, Complex.zero_re]

/-- For `ε = 1`, `ã_2(x, t, m, 1)` vanishes whenever `x + t` is odd. -/
theorem tildeA2_eps1_eq_zero_of_odd_add {x : ℤ} {t : ℕ} {m : ℝ}
    (h : Odd (x + (t : ℤ))) :
    tildeA2 x t m 1 = 0 := by
  rw [tildeA2_def]
  have hx : (x : ℝ) + 1 = ((x + 1 : ℤ) : ℝ) := by push_cast; ring
  have ht : (t : ℝ) + 1 = ((t + 1 : ℕ) : ℝ) := by push_cast; ring
  have hev : Even ((x + 1) + (t : ℤ)) := by
    rcases h with ⟨q, hq⟩
    exact ⟨q + 1, by omega⟩
  rw [hx, ht, waveFunction_eps1_eq_zero_of_even_add hev, Complex.zero_im]

/-- Explicit binomial sum formula for `ã_1(-t + 2k + 1, t, m, 1)` when `k < t`. -/
theorem tildeA1_eps1_eq_sum {k t : ℕ} {m : ℝ} (hk : k < t) :
    tildeA1 (-(t : ℤ) + 2 * k + 1 : ℤ) (t : ℝ) m 1 =
      (1 + m ^ 2) ^ (-(t : ℝ) / 2) * m *
        ∑ r ∈ Finset.range (k + 1),
          (-m ^ 2) ^ r * (Nat.choose k r : ℝ) * (Nat.choose (t - k - 1) r : ℝ) := by
  rw [tildeA1_def]
  have ht : (t : ℝ) + 1 = ((t + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [ht]
  have hcast : ((-(t : ℤ) + 2 * k + 1 : ℤ) : ℝ) = ((-(t : ℤ) + 2 * (k : ℤ) + 1 : ℤ) : ℝ) :=
    rfl
  rw [hcast, waveFunction_eps1_grid_eq t k m, real_mul_real_add_I_re]
  have hsum : ∑ r ∈ Finset.range (t + 1), ((oddTurnFinset t k r).card : ℝ) * m * (-m ^ 2) ^ r =
      m * ∑ r ∈ Finset.range (k + 1),
        (-m ^ 2) ^ r * (Nat.choose k r : ℝ) * (Nat.choose (t - k - 1) r : ℝ) := by
    rw [Finset.mul_sum]
    have hcard : ∀ r : ℕ, ((oddTurnFinset t k r).card : ℝ) * m * (-m ^ 2) ^ r =
        m * ((-m ^ 2) ^ r * (Nat.choose k r : ℝ) * (Nat.choose (t - k - 1) r : ℝ)) := by
      intro r
      rw [(card_even_odd_turnFinset t k r).2, ite_eq_left hk]
      push_cast
      ring
    simp_rw [hcard]
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun r _ hr ↦ ?_
    rw [Finset.mem_range, not_lt] at hr
    rw [Nat.choose_eq_zero_of_lt hr]
    simp
  rw [hsum]
  ring

/-- Variant of `tildeA1_eps1_eq_sum` summing up to `min k (t - k - 1) + 1`. -/
theorem tildeA1_eps1_eq_sum_min {k t : ℕ} {m : ℝ} (hk : k < t) :
    tildeA1 (-(t : ℤ) + 2 * k + 1 : ℤ) (t : ℝ) m 1 =
      (1 + m ^ 2) ^ (-(t : ℝ) / 2) * m *
        ∑ r ∈ Finset.range (min k (t - k - 1) + 1),
          (-m ^ 2) ^ r * (Nat.choose k r : ℝ) * (Nat.choose (t - k - 1) r : ℝ) := by
  rw [tildeA1_eps1_eq_sum hk]
  congr 1
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun r _ hr ↦ ?_
  rw [Finset.mem_range, not_lt] at hr
  rcases lt_or_ge k r with hrk | hkr
  · rw [Nat.choose_eq_zero_of_lt hrk]; simp
  · have hrb : t - k - 1 < r := by omega
    rw [Nat.choose_eq_zero_of_lt hrb]; simp

/-- Explicit binomial sum formula for `ã_2(-t + 2k, t, m, 1)` for `k < t` (in particular
`1 ≤ k < t` and `1 ≤ t`). -/
theorem tildeA2_eps1_eq_sum {k t : ℕ} {m : ℝ} (hk : k < t) :
    tildeA2 (-(t : ℤ) + 2 * k : ℤ) (t : ℝ) m 1 =
      (1 + m ^ 2) ^ (-(t : ℝ) / 2) *
        ∑ r ∈ Finset.Icc 1 (min k (t - k)),
          (-m ^ 2) ^ r * (Nat.choose k r : ℝ) * (Nat.choose (t - k - 1) (r - 1) : ℝ) := by
  rw [tildeA2_def]
  have hx : (((-(t : ℤ) + 2 * k : ℤ) : ℝ) + 1) =
      (((-(t : ℤ) + 2 * (k : ℤ) + 1 : ℤ) : ℝ)) := by
    push_cast
    ring
  have ht : (t : ℝ) + 1 = ((t + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hx, ht, waveFunction_eps1_grid_eq t k m, real_mul_real_add_I_im]
  congr 1
  have hterm : ∑ r ∈ Finset.range (t + 1), ((evenTurnFinset t k r).card : ℝ) * (-m ^ 2) ^ r =
      ∑ r ∈ Finset.range (t + 1),
        if r = 0 then 0 else
          (-m ^ 2) ^ r * (Nat.choose k r : ℝ) * (Nat.choose (t - k - 1) (r - 1) : ℝ) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [(card_even_odd_turnFinset t k r).1, ite_eq_left hk]
    by_cases hr0 : r = 0
    · simp [hr0]
    · rw [ite_eq_right hr0, ite_eq_right hr0]
      push_cast
      ring
  rw [hterm]
  symm
  have hsub : Finset.Icc 1 (min k (t - k)) ⊆ Finset.range (t + 1) := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    rw [Finset.mem_range]
    omega
  calc ∑ r ∈ Finset.Icc 1 (min k (t - k)),
        (-m ^ 2) ^ r * (Nat.choose k r : ℝ) * (Nat.choose (t - k - 1) (r - 1) : ℝ)
      = ∑ r ∈ Finset.Icc 1 (min k (t - k)),
          if r = 0 then 0 else
            (-m ^ 2) ^ r * (Nat.choose k r : ℝ) * (Nat.choose (t - k - 1) (r - 1) : ℝ) := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [Finset.mem_Icc] at hr
        rw [ite_eq_right (by omega)]
    _ = ∑ r ∈ Finset.range (t + 1),
          if r = 0 then 0 else
            (-m ^ 2) ^ r * (Nat.choose k r : ℝ) * (Nat.choose (t - k - 1) (r - 1) : ℝ) := by
        refine Finset.sum_subset hsub fun r _ hnot ↦ ?_
        rw [Finset.mem_Icc] at hnot
        by_cases hr0 : r = 0
        · simp [hr0]
        · rw [ite_eq_right hr0]
          have hlt : min k (t - k) < r := by omega
          rcases min_lt_iff.mp hlt with h1 | h2
          · rw [Nat.choose_eq_zero_of_lt h1]; simp
          · have h2' : t - k - 1 < r - 1 := by omega
            rw [Nat.choose_eq_zero_of_lt h2']; simp

/-- Diagonal value `ã_2(t, t, m, 1) = (1 + m^2)^(-t/2)` for all `t : ℕ`. -/
theorem tildeA2_eps1_diag (t : ℕ) (m : ℝ) :
    tildeA2 t t m 1 = (1 + m ^ 2) ^ (-(t : ℝ) / 2) := by
  rw [tildeA2_def]
  have hx : (t : ℝ) + 1 = ((t + 1 : ℕ) : ℝ) := by push_cast; ring
  have hgrid : ((t + 1 : ℕ) : ℝ) = ((-(t : ℤ) + 2 * (t : ℤ) + 1 : ℤ) : ℝ) := by
    push_cast
    ring
  rw [hx]
  nth_rw 1 [hgrid]
  rw [waveFunction_eps1_grid_eq t t m, real_mul_real_add_I_im]
  have hsum : ∑ r ∈ Finset.range (t + 1), ((evenTurnFinset t t r).card : ℝ) * (-m ^ 2) ^ r = 1 := by
    rw [Finset.sum_eq_single 0]
    · rw [(card_even_odd_turnFinset t t 0).1]
      simp
    · intro r _ hr0
      rw [(card_even_odd_turnFinset t t r).1]
      simp [hr0]
    · intro h0
      exact (h0 (Finset.mem_range.mpr (Nat.zero_lt_succ t))).elim
  rw [hsum, mul_one]

/-- Anti-diagonal value `ã_2(-t, t, m, 1) = 0` for `1 ≤ t`. -/
theorem tildeA2_eps1_neg_diag {t : ℕ} {m : ℝ} (ht : 1 ≤ t) :
    tildeA2 (-(t : ℝ)) t m 1 = 0 := by
  have h0 : 0 < t := ht
  have heq : (-(t : ℝ)) = ((-(t : ℤ) + 2 * (0 : ℕ) : ℤ) : ℝ) := by
    push_cast
    ring
  rw [heq, tildeA2_eps1_eq_sum h0]
  simp

/-! ### Example 1: Boundary values and vanishing outside the light cone -/

/-- Upper light-cone diagonal value (Example 1): for `ε > 0`
and `0 < nt`, `a(nt·ε, nt·ε, m, ε) = i (1 + m^2 ε^2)^((1 - nt)/2)`. -/
theorem waveFunction_diag {m ε : ℝ} (hε : 0 < ε) {nt : ℤ} (hnt : 0 < nt) :
    waveFunction (nt * ε) (nt * ε) m ε =
      Complex.I * ((1 + m ^ 2 * ε ^ 2 : ℝ) ^ ((1 - (nt : ℝ)) / 2) : ℝ) := by
  rw [waveFunction_eps_scaling hε]
  have hdiv : ((nt : ℝ) * ε) / ε = (nt : ℝ) := mul_div_cancel_right₀ _ hε.ne'
  rw [hdiv]
  obtain ⟨t, ht_eq⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ nt - 1)
  have hnt_nat : nt = ((t + 1 : ℕ) : ℤ) := by omega
  have hnt_real : (nt : ℝ) = ((t + 1 : ℕ) : ℝ) := by exact_mod_cast hnt_nat
  have hx_real : (nt : ℝ) = ((-(t : ℤ) + 2 * (t : ℤ) + 1 : ℤ) : ℝ) := by
    rw [hnt_real]
    push_cast
    ring
  rw [hnt_real]
  nth_rw 1 [show ((t + 1 : ℕ) : ℝ) = ((-(t : ℤ) + 2 * (t : ℤ) + 1 : ℤ) : ℝ) by
    push_cast; ring]
  rw [waveFunction_eps1_grid_eq t t (m * ε)]
  have hodd : ∑ r ∈ Finset.range (t + 1),
      ((oddTurnFinset t t r).card : ℝ) * (m * ε) * (-(m * ε) ^ 2) ^ r = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [(card_even_odd_turnFinset t t r).2]
    simp
  have heven : ∑ r ∈ Finset.range (t + 1),
      ((evenTurnFinset t t r).card : ℝ) * (-(m * ε) ^ 2) ^ r = 1 := by
    rw [Finset.sum_eq_single 0]
    · rw [(card_even_odd_turnFinset t t 0).1]; simp
    · intro r _ hr0; rw [(card_even_odd_turnFinset t t r).1]; simp [hr0]
    · intro h0; exact (h0 (Finset.mem_range.mpr (Nat.zero_lt_succ t))).elim
  rw [hodd, heven]
  have hpow : (-(t : ℝ) / 2) = (1 - ((t + 1 : ℕ) : ℝ)) / 2 := by
    push_cast
    ring
  rw [hpow]
  have hm : (m * ε) ^ 2 = m ^ 2 * ε ^ 2 := by ring
  rw [hm]
  push_cast
  ring

/-- Vanishing outside the light cone (Example 1): for `ε > 0`
and `x > t ∨ x ≤ -t` (generalizing `0 < t`), `a(x, t, m, ε) = 0`. -/
theorem waveFunction_out_of_cone {x t m ε : ℝ} (hε : 0 < ε) (hx : x > t ∨ x ≤ -t) :
    waveFunction x t m ε = 0 := by
  rw [waveFunction_eps_scaling hε, waveFunction_def]
  have hempty : admissiblePaths (x / ε) (t / ε) 1 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro s hs
    rw [mem_admissiblePaths_iff zero_lt_one] at hs
    have hsdef := (isAdmissibleCheckerPath_def (x / ε) (t / ε) 1 s).mp hs
    obtain ⟨σ, hs_eq⟩ := eq_pathOfSigns_of_isCheckerPath zero_lt_one hsdef.1 hsdef.2.1
    obtain ⟨hsum, ht_eq, hn, h0⟩ :=
      (isAdmissibleCheckerPath_pathOfSigns_iff zero_lt_one σ).mp (hs_eq ▸ hs)
    rw [sum_signs_eq] at hsum
    rw [mul_one] at ht_eq
    have hpos : 1 ≤ trueCount σ := trueCount_pos_of_zero hn h0
    have hle : trueCount σ ≤ s.length - 1 := trueCount_le σ
    have hpos_r : (1 : ℝ) ≤ (trueCount σ : ℝ) := by exact_mod_cast hpos
    have hle_r : (trueCount σ : ℝ) ≤ ((s.length - 1 : ℕ) : ℝ) := by exact_mod_cast hle
    have hx_le : x / ε ≤ t / ε := by linarith
    have hx_gt : -(t / ε) < x / ε := by linarith
    rcases hx with hgt | hle_neg
    · have : t / ε < x / ε := div_lt_div_of_pos_right hgt hε
      linarith
    · have : x / ε ≤ -(t / ε) := by
        calc x / ε ≤ (-t) / ε := div_le_div_of_nonneg_right hle_neg hε.le
          _ = -(t / ε) := neg_div ε t
      linarith
  rw [hempty, Finset.sum_empty, mul_zero]

/-- Lower-boundary interior value (Example 1): for `ε > 0`
and `2 ≤ nt`, `a(2ε - nt·ε, nt·ε, m, ε) = mε (1 + m^2 ε^2)^((1 - nt)/2)`. -/
theorem waveFunction_two_eps_sub {m ε : ℝ} (hε : 0 < ε) {nt : ℤ} (hnt : 2 ≤ nt) :
    waveFunction (2 * ε - nt * ε) (nt * ε) m ε =
      ((m * ε * (1 + m ^ 2 * ε ^ 2) ^ ((1 - (nt : ℝ)) / 2) : ℝ) : ℂ) := by
  rw [waveFunction_eps_scaling hε]
  have hxdiv : (2 * ε - (nt : ℝ) * ε) / ε = 2 - (nt : ℝ) := by
    field_simp [hε.ne']
  have htdiv : ((nt : ℝ) * ε) / ε = (nt : ℝ) := mul_div_cancel_right₀ _ hε.ne'
  rw [hxdiv, htdiv]
  obtain ⟨t, ht_eq⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ nt - 1)
  have ht_pos : 0 < t := by omega
  have hnt_nat : nt = ((t + 1 : ℕ) : ℤ) := by omega
  have hnt_real : (nt : ℝ) = ((t + 1 : ℕ) : ℝ) := by exact_mod_cast hnt_nat
  have hx_real : 2 - (nt : ℝ) = ((-(t : ℤ) + 2 * (0 : ℕ) + 1 : ℤ) : ℝ) := by
    rw [hnt_real]
    push_cast
    ring
  rw [hx_real, hnt_real, waveFunction_eps1_grid_eq t 0 (m * ε)]
  have hodd : ∑ r ∈ Finset.range (t + 1),
      ((oddTurnFinset t 0 r).card : ℝ) * (m * ε) * (-(m * ε) ^ 2) ^ r = m * ε := by
    rw [Finset.sum_eq_single 0]
    · rw [(card_even_odd_turnFinset t 0 0).2, ite_eq_left ht_pos]
      simp
    · intro r _ hr0
      rw [(card_even_odd_turnFinset t 0 r).2, ite_eq_left ht_pos]
      simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hr0)]
    · intro h0
      exact (h0 (Finset.mem_range.mpr (Nat.zero_lt_succ t))).elim
  have heven : ∑ r ∈ Finset.range (t + 1),
      ((evenTurnFinset t 0 r).card : ℝ) * (-(m * ε) ^ 2) ^ r = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [(card_even_odd_turnFinset t 0 r).1, ite_eq_left ht_pos]
    by_cases hr0 : r = 0
    · simp [hr0]
    · rw [ite_eq_right hr0, Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hr0)]
      simp
  rw [hodd, heven]
  have hpow : (-(t : ℝ) / 2) = (1 - ((t + 1 : ℕ) : ℝ)) / 2 := by
    push_cast
    ring
  rw [hpow]
  have hm : (m * ε) ^ 2 = m ^ 2 * ε ^ 2 := by ring
  rw [hm]
  push_cast
  ring

/-- Upper-boundary interior value (Example 1): for `ε > 0`
and `2 ≤ nt`, `a(nt·ε - 2ε, nt·ε, m, ε) = (mε + i(2 - nt)m^2 ε^2)(1 + m^2 ε^2)^((1 - nt)/2)`. -/
theorem waveFunction_sub_two_eps {m ε : ℝ} (hε : 0 < ε) {nt : ℤ} (hnt : 2 ≤ nt) :
    waveFunction (nt * ε - 2 * ε) (nt * ε) m ε =
      ((m * ε : ℂ) + Complex.I * ((2 - (nt : ℝ)) * m ^ 2 * ε ^ 2 : ℝ)) *
        ((1 + m ^ 2 * ε ^ 2 : ℝ) ^ ((1 - (nt : ℝ)) / 2) : ℝ) := by
  rw [waveFunction_eps_scaling hε]
  have hxdiv : ((nt : ℝ) * ε - 2 * ε) / ε = (nt : ℝ) - 2 := by
    field_simp [hε.ne']
  have htdiv : ((nt : ℝ) * ε) / ε = (nt : ℝ) := mul_div_cancel_right₀ _ hε.ne'
  rw [hxdiv, htdiv]
  obtain ⟨t, ht_eq⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ nt - 1)
  have ht_pos : 0 < t := by omega
  have hnt_nat : nt = ((t + 1 : ℕ) : ℤ) := by omega
  have hnt_real : (nt : ℝ) = ((t + 1 : ℕ) : ℝ) := by exact_mod_cast hnt_nat
  have hk_lt : t - 1 < t := Nat.sub_lt ht_pos zero_lt_one
  have hx_real : (nt : ℝ) - 2 = ((-(t : ℤ) + 2 * ((t - 1 : ℕ) : ℤ) + 1 : ℤ) : ℝ) := by
    rw [hnt_real]
    have h1 : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
      rw [Nat.cast_sub ht_pos]
      norm_num
    push_cast
    rw [h1]
    ring
  rw [hx_real, hnt_real, waveFunction_eps1_grid_eq t (t - 1) (m * ε)]
  have hsub : t - (t - 1) - 1 = 0 := by omega
  have hodd : ∑ r ∈ Finset.range (t + 1),
      ((oddTurnFinset t (t - 1) r).card : ℝ) * (m * ε) * (-(m * ε) ^ 2) ^ r = m * ε := by
    rw [Finset.sum_eq_single 0]
    · rw [(card_even_odd_turnFinset t (t - 1) 0).2, ite_eq_left hk_lt]
      simp
    · intro r _ hr0
      rw [(card_even_odd_turnFinset t (t - 1) r).2, ite_eq_left hk_lt, hsub]
      simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hr0)]
    · intro h0
      exact (h0 (Finset.mem_range.mpr (Nat.zero_lt_succ t))).elim
  have heven : ∑ r ∈ Finset.range (t + 1),
      ((evenTurnFinset t (t - 1) r).card : ℝ) * (-(m * ε) ^ 2) ^ r =
      (2 - ((t + 1 : ℕ) : ℝ)) * (m * ε) ^ 2 := by
    by_cases ht1 : t = 1
    · subst ht1
      have h0 : ∑ r ∈ Finset.range 2,
          ((evenTurnFinset 1 0 r).card : ℝ) * (-(m * ε) ^ 2) ^ r = 0 := by
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        rw [(card_even_odd_turnFinset 1 0 r).1, ite_eq_left Nat.one_pos]
        by_cases hr0 : r = 0
        · simp [hr0]
        · rw [ite_eq_right hr0, Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hr0)]
          simp
      rw [h0]
      norm_num
    · have ht2 : 2 ≤ t := by omega
      rw [Finset.sum_eq_single 1]
      · rw [(card_even_odd_turnFinset t (t - 1) 1).1, ite_eq_left hk_lt, hsub]
        simp only [one_ne_zero, ↓reduceIte, Nat.choose_one_right, Nat.sub_self,
          Nat.choose_zero_right, mul_one, pow_one]
        rw [Nat.cast_sub ht_pos]
        push_cast
        ring
      · intro r _ hr1
        rw [(card_even_odd_turnFinset t (t - 1) r).1, ite_eq_left hk_lt, hsub]
        by_cases hr0 : r = 0
        · simp [hr0]
        · rw [ite_eq_right hr0, Nat.choose_eq_zero_of_lt (by omega : 0 < r - 1)]
          simp
      · intro h1
        exact (h1 (Finset.mem_range.mpr (by omega))).elim
  rw [hodd, heven]
  have hpow : (-(t : ℝ) / 2) = (1 - ((t + 1 : ℕ) : ℝ)) / 2 := by
    push_cast
    ring
  rw [hpow]
  have hm : (m * ε) ^ 2 = m ^ 2 * ε ^ 2 := by ring
  rw [hm]
  push_cast
  ring

end Papers.arxiv_2210_07306
