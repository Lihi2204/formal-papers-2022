module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhihan Jin, István Tomon, "Ramsey numbers
   of semi-algebraic and semi-linear hypergraphs", arXiv:2208.01010,
   https://arxiv.org/abs/2208.01010, DOI: https://doi.org/10.1016/j.jctb.2023.07.002. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_01010.AlternatingClique

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Alternating Semi-Linear Lower Bound: Independence Bound and Theorem 4 (Section 3.5)

This module completes Section 3.5 ("Constructions — Proof of Theorem 4") of Jin and Tomon
(`arXiv:2208.01010`) under standard Lean axioms inside `namespace Papers.arxiv_2208_01010`,
building on `Papers/arxiv_2208_01010/AlternatingClique.lean`:

1. **Lemma 18 (`indepNum_altSemiLinearHypergraph_le`)**: upper bound on `α(H)` for the alternating
   semi-linear hypergraph `altSemiLinearHypergraph q N (altWeights s)`.
2. **Last-coordinate padding (`padLastHypergraph`)**: lifts any `r'`-uniform order-fixed
   semi-linear (or primitive) hypergraph to an `(r' + 1)`-uniform hypergraph with clique and
   independence numbers increasing by at most `1`, enabling the odd-uniformity reduction.
3. **Theorem 4 (`exists_pow_le_semiAlgRamsey_one_one_one`)**: for every `r ≥ 4`, there exists
   `c > 0` such that `R_r^{1,1,1}(n, n) ≥ 2 ^ (c * n ^ (r / 2 - 1))` for all `n ≥ 2` (note that
   `n = 0, 1` are trivially excluded since `R_r^{1,1,1}(1, 1) = 1 < 2 ^ c`). We also export
   `exists_primitive_alt_witness` for fixed-description `(r, 1, 1)` lower bounds.
-/

public section

open Finset MvPolynomial SignType TauCeti TauCeti.UniformHypergraph

namespace Papers.arxiv_2208_01010

/-! ### 4. Lemma 18: Upper Bound on Independence Number -/

section Lemma18

private lemma exists_indep_seq {q n : ℕ} {s : Fin q → ℝ} {b : ℕ → ℝ}
    (hq : 1 ≤ q) (hs : StrictAnti s) (hsq : (10 ^ 6 : ℝ) ≤ s ⟨q - 1, by omega⟩)
    (hb_pos : ∀ i < n / 2, 0 < b i)
    (hb_anti : ∀ i j, i < j → j < n / 2 → b j < b i)
    (hbound : 5 * ∑ i : Fin (q / 2),
        Real.log (s ⟨2 * i.1, by omega⟩) / Real.log (s ⟨2 * i.1 + 1, by omega⟩) < (n / 2 : ℕ)) :
    ∀ p : ℕ, (hp : p ≤ q / 2) →
      ∃ k : Fin (p + 1) → ℕ,
        k ⟨0, by omega⟩ = 0 ∧
        (∀ j : ℕ, (hj : j < p) →
          k ⟨j, by omega⟩ + 2 ≤ k ⟨j + 1, by omega⟩ ∧
          (b (k ⟨j + 1, by omega⟩ - 1) < s ⟨2 * j + 1, by omega⟩ / 2 * b (k ⟨j + 1, by omega⟩) ∨
           2 * s ⟨2 * j, by omega⟩ * b (k ⟨j + 1, by omega⟩ - 1) < b (k ⟨j, by omega⟩))) ∧
        (k ⟨p, by omega⟩ : ℝ) ≤ 5 * ∑ i : Fin p,
          Real.log (s ⟨2 * i.1, by omega⟩) / Real.log (s ⟨2 * i.1 + 1, by omega⟩) := by
  let g : ℕ → ℝ := fun i ↦
    if hi : i < q / 2 then
      Real.log (s ⟨2 * i, by omega⟩) / Real.log (s ⟨2 * i + 1, by omega⟩)
    else 0
  have hg_nn : ∀ i : ℕ, 0 ≤ g i := by
    intro i
    dsimp only [g]
    split_ifs with hi
    · exact div_nonneg
        (Real.log_pos (by linarith [param_ge_million hq hs hsq ⟨2 * i, by omega⟩])).le
        (Real.log_pos (by linarith [param_ge_million hq hs hsq ⟨2 * i + 1, by omega⟩])).le
    · exact le_rfl
  have hg_sum : ∀ m : ℕ, (hm : m ≤ q / 2) →
      ∑ i : Fin m, Real.log (s ⟨2 * i.1, by omega⟩) / Real.log (s ⟨2 * i.1 + 1, by omega⟩) =
        ∑ i ∈ range m, g i := by
    intro m hm
    rw [← Fin.sum_univ_eq_sum_range g m]
    refine sum_congr rfl fun i _ ↦ ?_
    have hi : i.1 < q / 2 := lt_of_lt_of_le i.2 hm
    simp only [g, hi, ↓reduceDIte]
  intro p hp
  induction p with
  | zero =>
    exact ⟨fun _ ↦ 0, rfl, fun j hj ↦ (Nat.not_lt_zero j hj).elim, by simp⟩
  | succ p ih =>
    rcases ih (by omega) with ⟨k, hk0, hstep, hkp⟩
    have hpart_le : ∑ i : Fin (p + 1),
        Real.log (s ⟨2 * i.1, by omega⟩) / Real.log (s ⟨2 * i.1 + 1, by omega⟩) ≤
        ∑ i : Fin (q / 2),
          Real.log (s ⟨2 * i.1, by omega⟩) / Real.log (s ⟨2 * i.1 + 1, by omega⟩) := by
      rw [hg_sum (p + 1) hp, hg_sum _ le_rfl]
      exact sum_le_sum_of_subset_of_nonneg (range_mono hp) fun i _ _ ↦ hg_nn i
    have hsum_succ : ∑ i : Fin (p + 1),
        Real.log (s ⟨2 * i.1, by omega⟩) / Real.log (s ⟨2 * i.1 + 1, by omega⟩) =
        (∑ i : Fin p,
          Real.log (s ⟨2 * i.1, by omega⟩) / Real.log (s ⟨2 * i.1 + 1, by omega⟩)) +
        Real.log (s ⟨2 * p, by omega⟩) / Real.log (s ⟨2 * p + 1, by omega⟩) := by
      rw [Fin.sum_univ_castSucc]
      rfl
    have hnext_bound : (k ⟨p, by omega⟩ : ℝ) +
        5 * (Real.log (s ⟨2 * p, by omega⟩) / Real.log (s ⟨2 * p + 1, by omega⟩)) <
        (n / 2 : ℕ) := by
      linarith
    have hvu : s ⟨2 * p + 1, by omega⟩ < s ⟨2 * p, by omega⟩ :=
      hs (Fin.mk_lt_mk.mpr (by omega))
    rcases exists_next_step hb_pos hb_anti hvu
        (param_ge_million hq hs hsq ⟨2 * p + 1, by omega⟩) hnext_bound with
      ⟨nxt, hnxt_ge, hnxt_le, hnxt_cond⟩
    let k' : Fin (p + 2) → ℕ := fun i ↦ if hi : i.1 ≤ p then k ⟨i.1, by omega⟩ else nxt
    refine ⟨k', ?_, ?_, ?_⟩
    · simp only [k', Nat.zero_le, ↓reduceDIte]; exact hk0
    · intro j hj
      by_cases hjp : j < p
      · have h1 : k' ⟨j, by omega⟩ = k ⟨j, by omega⟩ := by
          simp only [k', show j ≤ p by omega, ↓reduceDIte]
        have h2 : k' ⟨j + 1, by omega⟩ = k ⟨j + 1, by omega⟩ := by
          simp only [k', show j + 1 ≤ p by omega, ↓reduceDIte]
        rw [h1, h2]
        exact hstep j hjp
      · have hjeq : j = p := by omega
        subst hjeq
        have h1 : k' ⟨j, by omega⟩ = k ⟨j, by omega⟩ := by
          simp only [k', le_rfl, ↓reduceDIte]
        have h2 : k' ⟨j + 1, by omega⟩ = nxt := by
          simp only [k', show ¬j + 1 ≤ j by omega, ↓reduceDIte]
        rw [h1, h2]
        exact ⟨hnxt_ge, hnxt_cond⟩
    · have hlast : k' ⟨p + 1, by omega⟩ = nxt := by
        simp only [k', show ¬p + 1 ≤ p by omega, ↓reduceDIte]
      rw [hlast, hsum_succ]
      linarith

private lemma indep_telescope {q p : ℕ} {s : Fin q → ℝ} {b : ℕ → ℝ} {k : Fin (p + 1) → ℕ}
    (hp : 2 * p ≤ q) (hs_pos : ∀ j : Fin q, 0 < s j)
    (hk0 : k ⟨0, by omega⟩ = 0)
    (hb_pos : ∀ j : Fin (p + 1), 0 < b (k j))
    (hstep : ∀ j : ℕ, (hj : j < p) →
      b (k ⟨j + 1, by omega⟩ - 1) < s ⟨2 * j + 1, by omega⟩ / 2 * b (k ⟨j + 1, by omega⟩) ∨
      2 * s ⟨2 * j, by omega⟩ * b (k ⟨j + 1, by omega⟩ - 1) < b (k ⟨j, by omega⟩)) :
    ∀ l : ℕ, (hl : l ≤ p) →
      altWeights s ⟨2 * l, by omega⟩ / 2 * b (k ⟨l, by omega⟩) <
        b 0 - ∑ i : Fin l,
          (altWeights s ⟨2 * i.1 + 1, by omega⟩ * b (k ⟨i.1 + 1, by omega⟩ - 1) -
           altWeights s ⟨2 * i.1 + 2, by omega⟩ * b (k ⟨i.1 + 1, by omega⟩)) := by
  intro l hl
  induction l with
  | zero =>
    simp only [Nat.mul_zero, Fin.sum_univ_zero, sub_zero, hk0]
    have ht0 : altWeights s ⟨0, by omega⟩ = 1 := altWeights_zero s
    have hb0 : 0 < b 0 := by
      have h := hb_pos ⟨0, by omega⟩
      rwa [hk0] at h
    rw [ht0]
    linarith
  | succ l ih =>
    rw [Fin.sum_univ_castSucc]
    have hih := ih (by omega)
    have ht_prev_pos : 0 < altWeights s ⟨2 * l, by omega⟩ :=
      altWeights_pos hs_pos ⟨2 * l, by omega⟩
    have ht_odd_pos : 0 < altWeights s ⟨2 * l + 1, by omega⟩ :=
      altWeights_pos hs_pos ⟨2 * l + 1, by omega⟩
    have ht_even_pos : 0 < altWeights s ⟨2 * l + 2, by omega⟩ :=
      altWeights_pos hs_pos ⟨2 * l + 2, by omega⟩
    have hb_prev_pos : 0 < b (k ⟨l, by omega⟩) := hb_pos ⟨l, by omega⟩
    have hb_cur_pos : 0 < b (k ⟨l + 1, by omega⟩) := hb_pos ⟨l + 1, by omega⟩
    have ht_odd_eq : altWeights s ⟨2 * l + 1, by omega⟩ =
        s ⟨2 * l, by omega⟩ * altWeights s ⟨2 * l, by omega⟩ :=
      altWeights_succ s (2 * l) (by omega)
    have ht_even_eq : altWeights s ⟨2 * l + 2, by omega⟩ =
        s ⟨2 * l + 1, by omega⟩ * altWeights s ⟨2 * l + 1, by omega⟩ :=
      altWeights_succ s (2 * l + 1) (by omega)
    have h2l : (⟨2 * (l + 1), by omega⟩ : Fin (q + 1)) = ⟨2 * l + 2, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [h2l]
    simp only [Fin.val_castSucc, Fin.val_last]
    rcases hstep l (by omega) with hcase1 | hcase2
    · have hih0 : 0 < b 0 - ∑ i : Fin l,
          (altWeights s ⟨2 * i.1 + 1, by omega⟩ * b (k ⟨i.1 + 1, by omega⟩ - 1) -
           altWeights s ⟨2 * i.1 + 2, by omega⟩ * b (k ⟨i.1 + 1, by omega⟩)) := by
        nlinarith
      have hterm : altWeights s ⟨2 * l + 1, by omega⟩ * b (k ⟨l + 1, by omega⟩ - 1) <
          altWeights s ⟨2 * l + 2, by omega⟩ / 2 * b (k ⟨l + 1, by omega⟩) := by
        have hmul := mul_lt_mul_of_pos_left hcase1 ht_odd_pos
        rw [ht_even_eq]
        linarith
      linarith
    · have hterm : altWeights s ⟨2 * l + 1, by omega⟩ * b (k ⟨l + 1, by omega⟩ - 1) <
          altWeights s ⟨2 * l, by omega⟩ / 2 * b (k ⟨l, by omega⟩) := by
        have hmul := mul_lt_mul_of_pos_left hcase2 ht_prev_pos
        rw [ht_odd_eq]
        linarith
      have hpos_last : 0 < altWeights s ⟨2 * l + 2, by omega⟩ * b (k ⟨l + 1, by omega⟩) :=
        mul_pos ht_even_pos hb_cur_pos
      linarith

/-- **Lemma 18** (`lemma:independent`): upper bound on the independence number of
`altSemiLinearHypergraph q N (altWeights s)`. -/
theorem indepNum_altSemiLinearHypergraph_le {q N : ℕ} {s : Fin q → ℝ}
    (hq : 1 ≤ q) (hs : StrictAnti s) (hsq : (10 ^ 6 : ℝ) ≤ s ⟨q - 1, by omega⟩) :
    ((altSemiLinearHypergraph q N (altWeights s)).indepNum : ℝ) ≤
      10 * (s ⟨q - 1, by omega⟩ + 2 +
        ∑ i : Fin (q / 2),
          Real.log (s ⟨2 * i.1, by omega⟩) / Real.log (s ⟨2 * i.1 + 1, by omega⟩)) := by
  classical
  have hr : 1 ≤ 2 * q + 2 := by omega
  obtain ⟨I, hI⟩ := (altSemiLinearHypergraph q N (altWeights s)).exists_isNStrongIndep_indepNum hr
  set n : ℕ := #I
  have hcard : (altSemiLinearHypergraph q N (altWeights s)).indepNum = n := hI.card_eq.symm
  rw [hcard]
  by_contra hgt
  push Not at hgt
  set p : ℕ := q / 2
  set S_sum : ℝ := ∑ i : Fin (q / 2),
    Real.log (s ⟨2 * i.1, by omega⟩) / Real.log (s ⟨2 * i.1 + 1, by omega⟩)
  have hS_nn : 0 ≤ S_sum := sum_nonneg fun i _ ↦ div_nonneg
    (Real.log_pos (by linarith [param_ge_million hq hs hsq ⟨2 * i.1, by omega⟩])).le
    (Real.log_pos (by linarith [param_ge_million hq hs hsq ⟨2 * i.1 + 1, by omega⟩])).le
  have hn_large : (10 * s ⟨q - 1, by omega⟩ + 20 : ℝ) < (n : ℝ) := by linarith
  let emb : Fin n ↪o Fin N := I.orderEmbOfFin rfl
  let a : Fin n → ℝ := fun i ↦ ((emb i).1 : ℝ)
  have ha_strict : StrictMono a := fun i j hij ↦
    Nat.cast_lt.mpr (Fin.lt_def.mp (emb.strictMono hij))
  let b : ℕ → ℝ := fun i ↦
    if h : i < n / 2 then a ⟨n - 1 - i, by omega⟩ - a ⟨i, by omega⟩ else 0
  have hb_pos : ∀ i < n / 2, 0 < b i := by
    intro i hi
    simp only [b, hi, ↓reduceDIte]
    have := ha_strict (show (⟨i, by omega⟩ : Fin n) < ⟨n - 1 - i, by omega⟩ from
      Fin.mk_lt_mk.mpr (by omega))
    linarith
  have hb_anti : ∀ i j, i < j → j < n / 2 → b j < b i := by
    intro i j hij hj
    simp only [b, hij.trans hj, hj, ↓reduceDIte]
    have h1 : a ⟨i, by omega⟩ < a ⟨j, by omega⟩ := ha_strict (Fin.mk_lt_mk.mpr hij)
    have h2 : a ⟨n - 1 - j, by omega⟩ < a ⟨n - 1 - i, by omega⟩ :=
      ha_strict (Fin.mk_lt_mk.mpr (by omega))
    linarith
  have hhalf_ge : (n : ℝ) / 2 - 1 < (n / 2 : ℕ) := by
    have hdiv : n ≤ 2 * (n / 2) + 1 := by omega
    have hcast : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hdiv
    linarith
  have hbound : 5 * S_sum < (n / 2 : ℕ) := by linarith
  obtain ⟨k, hk0, hstep, hkp⟩ :=
    exists_indep_seq hq hs hsq hb_pos hb_anti hbound p le_rfl
  have hk_mono : ∀ i j : Fin (p + 1), i < j → k i + 2 ≤ k j := by
    intro i j hij
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    have hij' : i < j := hij
    have hrec : ∀ d : ℕ, (hd : i + d + 1 < p + 1) →
        k ⟨i, hi⟩ + 2 ≤ k ⟨i + d + 1, hd⟩ := by
      intro d
      induction d with
      | zero =>
        intro hd
        exact (hstep i (by omega)).1
      | succ d ih =>
        intro hd
        have h1 := ih (by omega)
        have h2 := (hstep (i + d + 1) (by omega)).1
        have heq : (⟨i + d + 1 + 1, hd⟩ : Fin (p + 1)) = ⟨i + (d + 1) + 1, hd⟩ := by
          ext; dsimp; omega
        rw [heq] at h2
        omega
    have hres := hrec (j - i - 1) (by omega)
    have hjeq : (⟨i + (j - i - 1) + 1, by omega⟩ : Fin (p + 1)) = ⟨j, hj⟩ := by
      ext; dsimp; omega
    rwa [hjeq] at hres
  have hkp_lt : k ⟨p, by omega⟩ < n / 2 := by
    have : (k ⟨p, by omega⟩ : ℝ) < (n / 2 : ℕ) := hkp.trans_lt hbound
    exact_mod_cast this
  have hk_lt : ∀ j : Fin (p + 1), k j < n / 2 := by
    intro j
    by_cases hjp : j.1 < p
    · have := hk_mono j ⟨p, by omega⟩ (Fin.mk_lt_mk.mpr hjp)
      omega
    · have hjeq : j = ⟨p, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hjeq]; exact hkp_lt
  have hs_pos : ∀ j : Fin q, 0 < s j := fun j ↦ by linarith [param_ge_million hq hs hsq j]
  have hb_k_pos : ∀ j : Fin (p + 1), 0 < b (k j) := fun j ↦ hb_pos (k j) (hk_lt j)
  have htele := indep_telescope (by omega : 2 * p ≤ q) hs_pos hk0 hb_k_pos
    (fun j hj ↦ (hstep j hj).2) p le_rfl
  let leftIdx : Fin (2 * p + 1) → ℕ := fun i ↦
    if i.1 = 0 then 0
    else if i.1 % 2 = 1 then k ⟨(i.1 + 1) / 2, by omega⟩ - 1
    else k ⟨i.1 / 2, by omega⟩
  have hleft_strict : StrictMono leftIdx := by
    intro i j hij
    simp only [leftIdx]
    by_cases hi0 : i.1 = 0
    · have hj0 : j.1 ≠ 0 := by omega
      simp only [hi0, ↓reduceIte, hj0]
      split_ifs with hjp
      · have := hk_mono ⟨0, by omega⟩ ⟨(j.1 + 1) / 2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
        omega
      · have := hk_mono ⟨0, by omega⟩ ⟨j.1 / 2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
        omega
    · have hj0 : j.1 ≠ 0 := by omega
      simp only [hi0, hj0, ↓reduceIte]
      split_ifs with hip hjp hjp
      · have hlt := hk_mono ⟨(i.1 + 1) / 2, by omega⟩ ⟨(j.1 + 1) / 2, by omega⟩
          (Fin.mk_lt_mk.mpr (by omega))
        omega
      · by_cases heq : (i.1 + 1) / 2 = j.1 / 2
        · have hfin : (⟨(i.1 + 1) / 2, by omega⟩ : Fin (p + 1)) = ⟨j.1 / 2, by omega⟩ :=
            Fin.ext heq
          have hkpos := hk_mono ⟨0, by omega⟩ ⟨j.1 / 2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
          rw [hfin]; omega
        · have hlt := hk_mono ⟨(i.1 + 1) / 2, by omega⟩ ⟨j.1 / 2, by omega⟩
            (Fin.mk_lt_mk.mpr (by omega))
          omega
      · have hlt := hk_mono ⟨i.1 / 2, by omega⟩ ⟨(j.1 + 1) / 2, by omega⟩
          (Fin.mk_lt_mk.mpr (by omega))
        omega
      · have hlt := hk_mono ⟨i.1 / 2, by omega⟩ ⟨j.1 / 2, by omega⟩
          (Fin.mk_lt_mk.mpr (by omega))
        omega
  have hleft_le_kp : ∀ i : Fin (2 * p + 1), leftIdx i ≤ k ⟨p, by omega⟩ := by
    intro i
    simp only [leftIdx]
    split_ifs with hi0 hip
    · exact Nat.zero_le _
    · by_cases hlt : (i.1 + 1) / 2 < p
      · have := hk_mono ⟨(i.1 + 1) / 2, by omega⟩ ⟨p, by omega⟩ (Fin.mk_lt_mk.mpr hlt)
        omega
      · have heq : (⟨(i.1 + 1) / 2, by omega⟩ : Fin (p + 1)) = ⟨p, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [heq]; omega
    · by_cases hlt : i.1 / 2 < p
      · have := hk_mono ⟨i.1 / 2, by omega⟩ ⟨p, by omega⟩ (Fin.mk_lt_mk.mpr hlt)
        omega
      · have heq : (⟨i.1 / 2, by omega⟩ : Fin (p + 1)) = ⟨p, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq]
  have hsum_even_part :
      ∑ i : Fin (2 * p + 1),
        (-1 : ℝ) ^ i.1 * altWeights s ⟨i.1, by omega⟩ * b (leftIdx i) =
      b 0 - ∑ j : Fin p,
        (altWeights s ⟨2 * j.1 + 1, by omega⟩ * b (k ⟨j.1 + 1, by omega⟩ - 1) -
         altWeights s ⟨2 * j.1 + 2, by omega⟩ * b (k ⟨j.1 + 1, by omega⟩)) := by
    rw [Fin.sum_univ_succ]
    have hfirst : (-1 : ℝ) ^ (0 : Fin (2 * p + 1)).1 *
        altWeights s ⟨(0 : Fin (2 * p + 1)).1, by omega⟩ * b (leftIdx 0) = b 0 := by
      simp [leftIdx]
    rw [hfirst]
    let g : ℕ → ℝ := fun i ↦
      if hi : i < 2 * p then
        (-1 : ℝ) ^ (i + 1) * altWeights s ⟨i + 1, by omega⟩ * b (leftIdx ⟨i + 1, by omega⟩)
      else 0
    have hrest : ∑ i : Fin (2 * p),
        (-1 : ℝ) ^ (i.succ).1 * altWeights s ⟨(i.succ).1, by omega⟩ * b (leftIdx i.succ) =
        -∑ j : Fin p,
          (altWeights s ⟨2 * j.1 + 1, by omega⟩ * b (k ⟨j.1 + 1, by omega⟩ - 1) -
           altWeights s ⟨2 * j.1 + 2, by omega⟩ * b (k ⟨j.1 + 1, by omega⟩)) := by
      have h1 : ∑ i : Fin (2 * p),
          (-1 : ℝ) ^ (i.succ).1 * altWeights s ⟨(i.succ).1, by omega⟩ * b (leftIdx i.succ) =
          ∑ i : Fin (2 * p), g i.1 := by
        refine sum_congr rfl fun i _ ↦ ?_
        simp only [g, i.2, ↓reduceDIte, Fin.val_succ]
        rfl
      rw [h1, sum_fin_two_mul, ← sum_neg_distrib]
      refine sum_congr rfl fun j _ ↦ ?_
      simp only [g, show 2 * j.1 < 2 * p by omega, show 2 * j.1 + 1 < 2 * p by omega, ↓reduceDIte]
      have hpow1 : (-1 : ℝ) ^ (2 * j.1 + 1) = -1 := by simp [pow_succ, pow_mul]
      have hpow2 : (-1 : ℝ) ^ (2 * j.1 + 1 + 1) = 1 := by
        rw [show 2 * j.1 + 1 + 1 = 2 * (j.1 + 1) by omega]; simp [pow_mul]
      have hl1 : leftIdx ⟨2 * j.1 + 1, by omega⟩ = k ⟨j.1 + 1, by omega⟩ - 1 := by
        simp only [leftIdx, show 2 * j.1 + 1 ≠ 0 by omega, show (2 * j.1 + 1) % 2 = 1 by omega,
          ↓reduceIte]
        have hdiv : (⟨(2 * j.1 + 1 + 1) / 2, by omega⟩ : Fin (p + 1)) = ⟨j.1 + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hdiv]
      have hl2 : leftIdx ⟨2 * j.1 + 1 + 1, by omega⟩ = k ⟨j.1 + 1, by omega⟩ := by
        simp only [leftIdx, show 2 * j.1 + 1 + 1 ≠ 0 by omega,
          show (2 * j.1 + 1 + 1) % 2 ≠ 1 by omega, ↓reduceIte]
        have hdiv : (⟨(2 * j.1 + 1 + 1) / 2, by omega⟩ : Fin (p + 1)) = ⟨j.1 + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hdiv]
      have ht2 : (⟨2 * j.1 + 1 + 1, by omega⟩ : Fin (q + 1)) = ⟨2 * j.1 + 2, by omega⟩ :=
        Fin.ext rfl
      rw [hpow1, hpow2, hl1, hl2, ht2]
      ring
    rw [hrest]; ring
  by_cases hqeven : q % 2 = 0
  · have hqeq : q = 2 * p := by omega
    let v : Fin (2 * q + 2) → Fin N := fun idx ↦
      if h : idx.1 < q + 1 then
        emb ⟨leftIdx ⟨idx.1, by omega⟩, by have := hleft_le_kp ⟨idx.1, by omega⟩; omega⟩
      else
        emb ⟨n - 1 - leftIdx ⟨2 * q + 1 - idx.1, by omega⟩,
          by have := hleft_le_kp ⟨2 * q + 1 - idx.1, by omega⟩; omega⟩
    have hv_strict : StrictMono v := by
      intro x y hxy
      simp only [v]
      split_ifs with hx hy hy
      · exact emb.strictMono (Fin.mk_lt_mk.mpr (hleft_strict (Fin.mk_lt_mk.mpr hxy)))
      · have h1 := hleft_le_kp ⟨x.1, by omega⟩
        have h2 := hleft_le_kp ⟨2 * q + 1 - y.1, by omega⟩
        exact emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
      · omega
      · have hlt := hleft_strict (show (⟨2 * q + 1 - y.1, by omega⟩ : Fin (2 * p + 1)) <
          ⟨2 * q + 1 - x.1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
        have h1 := hleft_le_kp ⟨2 * q + 1 - x.1, by omega⟩
        exact emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
    have hv_sub : univ.image v ⊆ I := by
      intro w hw
      rcases mem_image.mp hw with ⟨idx, _, rfl⟩
      simp only [v]
      split_ifs <;> exact orderEmbOfFin_mem I rfl _
    have hnot : univ.image v ∉ (altSemiLinearHypergraph q N (altWeights s)).edges :=
      fun hm ↦ isStrongIndep_iff.mp hI.isStrongIndep _ hm hv_sub
    rw [image_mem_altSemiLinearHypergraph_edges_of_strictMono hv_strict] at hnot
    have hval : altLinForm (altWeights s) (fun idx ↦ ((v idx).1 : ℝ)) =
        b 0 - ∑ j : Fin p,
          (altWeights s ⟨2 * j.1 + 1, by omega⟩ * b (k ⟨j.1 + 1, by omega⟩ - 1) -
           altWeights s ⟨2 * j.1 + 2, by omega⟩ * b (k ⟨j.1 + 1, by omega⟩)) := by
      rw [← hsum_even_part, altLinForm_apply]
      refine sum_nbij' (fun i ↦ ⟨i.1, by omega⟩) (fun i ↦ ⟨i.1, by omega⟩)
        (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _) (fun _ _ ↦ Fin.ext rfl)
        (fun _ _ ↦ Fin.ext rfl) fun i _ ↦ ?_
      have hli : leftIdx ⟨i.1, by omega⟩ < n / 2 :=
        lt_of_le_of_lt (hleft_le_kp ⟨i.1, by omega⟩) hkp_lt
      simp only [v, show ¬2 * q + 1 - i.1 < q + 1 by omega, i.2, b, hli, ↓reduceDIte, a]
      have hsub : 2 * q + 1 - (2 * q + 1 - i.1) = i.1 := by omega
      have hfin : (⟨2 * q + 1 - (2 * q + 1 - i.1), by omega⟩ : Fin (2 * p + 1)) =
          ⟨i.1, by omega⟩ := Fin.ext hsub
      simp only [hfin]
    have hpos : 0 < altWeights s ⟨2 * p, by omega⟩ / 2 * b (k ⟨p, by omega⟩) :=
      mul_pos (half_pos (altWeights_pos hs_pos ⟨2 * p, by omega⟩)) (hb_k_pos ⟨p, by omega⟩)
    linarith only [hnot, hval, htele, hpos]
  · have hqeq : q = 2 * p + 1 := by omega
    have hgap_cond : (2 * k ⟨p, by omega⟩ : ℝ) + 2 * s ⟨q - 1, by omega⟩ + 3 ≤ (n : ℝ) := by
      linarith only [hgt, hkp, hsq]
    have hkn : 2 * k ⟨p, by omega⟩ + 3 ≤ n := by
      have : (2 * k ⟨p, by omega⟩ + 3 : ℝ) ≤ (n : ℝ) := by
        linarith only [hgap_cond, hsq]
      exact_mod_cast this
    obtain ⟨idx, hidx_lo, hidx_hi, hidx_gap⟩ :=
      exists_small_gap ha_strict (by linarith only [hsq]) hkn hgap_cond
    let v : Fin (2 * q + 2) → Fin N := fun j ↦
      if h1 : j.1 < q then
        emb ⟨leftIdx ⟨j.1, by omega⟩, by have := hleft_le_kp ⟨j.1, by omega⟩; omega⟩
      else if h2 : j.1 = q then
        emb ⟨idx, by omega⟩
      else if h3 : j.1 = q + 1 then
        emb ⟨idx + 1, by omega⟩
      else
        emb ⟨n - 1 - leftIdx ⟨2 * q + 1 - j.1, by omega⟩,
          by have := hleft_le_kp ⟨2 * q + 1 - j.1, by omega⟩; omega⟩
    have hv_strict : StrictMono v := by
      intro x y hxy
      dsimp only [v]
      by_cases hx1 : x.1 < q
      · rw [dite_eq_left hx1]
        have hx_le := hleft_le_kp ⟨x.1, by omega⟩
        by_cases hy1 : y.1 < q
        · rw [dite_eq_left hy1]
          exact emb.strictMono (Fin.mk_lt_mk.mpr (hleft_strict (Fin.mk_lt_mk.mpr hxy)))
        · rw [dite_eq_right hy1]
          by_cases hy2 : y.1 = q
          · rw [dite_eq_left hy2]
            exact emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
          · rw [dite_eq_right hy2]
            by_cases hy3 : y.1 = q + 1
            · rw [dite_eq_left hy3]
              exact emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
            · rw [dite_eq_right hy3]
              have hy_le := hleft_le_kp ⟨2 * q + 1 - y.1, by omega⟩
              exact emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
      · rw [dite_eq_right hx1, dite_eq_right (show ¬y.1 < q by omega)]
        by_cases hx2 : x.1 = q
        · rw [dite_eq_left hx2, dite_eq_right (show y.1 ≠ q by omega)]
          by_cases hy3 : y.1 = q + 1
          · rw [dite_eq_left hy3]
            exact emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
          · rw [dite_eq_right hy3]
            have hy_le := hleft_le_kp ⟨2 * q + 1 - y.1, by omega⟩
            exact emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
        · rw [dite_eq_right hx2, dite_eq_right (show y.1 ≠ q by omega),
            dite_eq_right (show y.1 ≠ q + 1 by omega)]
          by_cases hx3 : x.1 = q + 1
          · rw [dite_eq_left hx3]
            have hy_le := hleft_le_kp ⟨2 * q + 1 - y.1, by omega⟩
            exact emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
          · rw [dite_eq_right hx3]
            have hlt := hleft_strict (show (⟨2 * q + 1 - y.1, by omega⟩ : Fin (2 * p + 1)) <
              ⟨2 * q + 1 - x.1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
            have hx_le := hleft_le_kp ⟨2 * q + 1 - x.1, by omega⟩
            exact emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
    have hv_sub : univ.image v ⊆ I := by
      intro w hw
      rcases mem_image.mp hw with ⟨j, _, rfl⟩
      simp only [v]
      split_ifs <;> exact orderEmbOfFin_mem I rfl _
    have hnot : univ.image v ∉ (altSemiLinearHypergraph q N (altWeights s)).edges :=
      fun hm ↦ isStrongIndep_iff.mp hI.isStrongIndep _ hm hv_sub
    rw [image_mem_altSemiLinearHypergraph_edges_of_strictMono hv_strict] at hnot
    have hval : altLinForm (altWeights s) (fun j ↦ ((v j).1 : ℝ)) =
        (b 0 - ∑ j : Fin p,
          (altWeights s ⟨2 * j.1 + 1, by omega⟩ * b (k ⟨j.1 + 1, by omega⟩ - 1) -
           altWeights s ⟨2 * j.1 + 2, by omega⟩ * b (k ⟨j.1 + 1, by omega⟩))) -
        altWeights s ⟨q, by omega⟩ * (a ⟨idx + 1, by omega⟩ - a ⟨idx, by omega⟩) := by
      rw [altLinForm_apply, Fin.sum_univ_castSucc]
      have hlast : (-1 : ℝ) ^ (Fin.last q).1 * altWeights s (Fin.last q) *
          (((v ⟨2 * q + 1 - (Fin.last q).1, by omega⟩).1 : ℝ) -
            ((v ⟨(Fin.last q).1, by omega⟩).1 : ℝ)) =
          -(altWeights s ⟨q, by omega⟩ * (a ⟨idx + 1, by omega⟩ - a ⟨idx, by omega⟩)) := by
        have hqodd : (-1 : ℝ) ^ q = -1 := by
          rw [hqeq]; simp [pow_succ, pow_mul]
        have hv1 : v ⟨2 * q + 1 - q, by omega⟩ = emb ⟨idx + 1, by omega⟩ := by
          have hidx : (⟨2 * q + 1 - q, by omega⟩ : Fin (2 * q + 2)) = ⟨q + 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx]
          simp only [v, show ¬q + 1 < q by omega, show q + 1 ≠ q by omega, ↓reduceDIte]
        have hv0 : v ⟨q, by omega⟩ = emb ⟨idx, by omega⟩ := by
          simp only [v, show ¬q < q by omega, ↓reduceDIte]
        change (-1 : ℝ) ^ q * altWeights s ⟨q, by omega⟩ *
          (((v ⟨2 * q + 1 - q, by omega⟩).1 : ℝ) - ((v ⟨q, by omega⟩).1 : ℝ)) = _
        rw [hqodd, hv1, hv0]
        simp only [a]; ring
      rw [hlast]
      have hfront : ∑ i : Fin q,
          (-1 : ℝ) ^ (Fin.castSucc i).1 * altWeights s (Fin.castSucc i) *
            (((v ⟨2 * q + 1 - (Fin.castSucc i).1, by omega⟩).1 : ℝ) -
              ((v ⟨(Fin.castSucc i).1, by omega⟩).1 : ℝ)) =
          b 0 - ∑ j : Fin p,
            (altWeights s ⟨2 * j.1 + 1, by omega⟩ * b (k ⟨j.1 + 1, by omega⟩ - 1) -
             altWeights s ⟨2 * j.1 + 2, by omega⟩ * b (k ⟨j.1 + 1, by omega⟩)) := by
        rw [← hsum_even_part]
        refine sum_nbij' (fun i ↦ ⟨i.1, by omega⟩) (fun i ↦ ⟨i.1, by omega⟩)
          (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _) (fun _ _ ↦ Fin.ext rfl)
          (fun _ _ ↦ Fin.ext rfl) fun i _ ↦ ?_
        have hli : leftIdx ⟨i.1, by omega⟩ < n / 2 :=
          lt_of_le_of_lt (hleft_le_kp ⟨i.1, by omega⟩) hkp_lt
        simp only [Fin.val_castSucc, v, i.2,
          show ¬2 * q + 1 - i.1 < q by omega, show 2 * q + 1 - i.1 ≠ q by omega,
          show 2 * q + 1 - i.1 ≠ q + 1 by omega, b, hli, ↓reduceDIte, a]
        have hsub : 2 * q + 1 - (2 * q + 1 - i.1) = i.1 := by omega
        have hfin : (⟨2 * q + 1 - (2 * q + 1 - i.1), by omega⟩ : Fin (2 * p + 1)) =
            ⟨i.1, by omega⟩ := Fin.ext hsub
        have hcast : i.castSucc = ⟨i.1, by omega⟩ := Fin.ext rfl
        simp only [hfin, hcast]
      rw [hfront]; ring
    have htq : altWeights s ⟨q, by omega⟩ =
        s ⟨q - 1, by omega⟩ * altWeights s ⟨2 * p, by omega⟩ := by
      have h1 : (⟨q, by omega⟩ : Fin (q + 1)) = ⟨(q - 1) + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have h2 : (⟨2 * p, by omega⟩ : Fin (q + 1)) = ⟨q - 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [h1, h2]
      exact altWeights_succ s (q - 1) (by omega)
    have hgap_t : altWeights s ⟨q, by omega⟩ * (a ⟨idx + 1, by omega⟩ - a ⟨idx, by omega⟩) <
        altWeights s ⟨2 * p, by omega⟩ / 2 * b (k ⟨p, by omega⟩) := by
      have ht_pos : 0 < altWeights s ⟨2 * p, by omega⟩ :=
        altWeights_pos hs_pos ⟨2 * p, by omega⟩
      have hb_eq : b (k ⟨p, by omega⟩) =
          a ⟨n - 1 - k ⟨p, by omega⟩, by omega⟩ - a ⟨k ⟨p, by omega⟩, by omega⟩ := by
        simp only [b, hkp_lt, ↓reduceDIte]
      rw [htq, hb_eq]
      have hmul := mul_lt_mul_of_pos_left hidx_gap ht_pos
      linarith only [hmul]
    linarith only [hnot, hval, htele, hgap_t]

end Lemma18

/-! ### 5. Last-Coordinate Padding and Proof of Theorem 4 -/

section Theorem4

/-- Lift an `r'`-uniform hypergraph `H` on a finite linear order `V` to an `(r' + 1)`-uniform
hypergraph by testing `H`-membership on the `r'` smallest elements of each `(r' + 1)`-subset. -/
noncomputable def padLastHypergraph {r' : ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    (H : UniformHypergraph r' V) : UniformHypergraph (r' + 1) V := by
  classical
  exact ⟨(univ.powersetCard (r' + 1)).attach.filter
      (fun e ↦ univ.image (fun i : Fin r' ↦
        e.1.orderEmbOfFin (mem_powersetCard.mp e.2).2 i.castSucc) ∈ H.edges)
      |>.map ⟨Subtype.val, Subtype.val_injective⟩,
    fun _ he ↦ by
      rcases mem_map.mp he with ⟨⟨e, he_card⟩, _, rfl⟩
      exact (mem_powersetCard.mp he_card).2⟩

/-- Definitional unfolding of `padLastHypergraph`. -/
lemma padLastHypergraph_def {r' : ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    (H : UniformHypergraph r' V) :
    (padLastHypergraph H).edges =
      (by
        classical
        exact ((univ.powersetCard (r' + 1)).attach.filter
          (fun e ↦ univ.image (fun i : Fin r' ↦
            e.1.orderEmbOfFin (mem_powersetCard.mp e.2).2 i.castSucc) ∈ H.edges)
          |>.map ⟨Subtype.val, Subtype.val_injective⟩)) := by
  rfl

/-- Edge membership characterization for `padLastHypergraph`. -/
@[simp, grind =] lemma mem_padLastHypergraph_edges_iff {r' : ℕ} {V : Type*} [Fintype V]
    [LinearOrder V] {H : UniformHypergraph r' V} {e : Finset V} :
    e ∈ (padLastHypergraph H).edges ↔
      ∃ he : #e = r' + 1,
        univ.image (fun i : Fin r' ↦ e.orderEmbOfFin he i.castSucc) ∈ H.edges := by
  classical
  simp only [padLastHypergraph, mem_map, mem_filter, mem_attach,
    Function.Embedding.coeFn_mk, true_and, Subtype.exists]
  constructor
  · rintro ⟨e', he', hm, rfl⟩
    exact ⟨(mem_powersetCard.mp he').2, hm⟩
  · rintro ⟨he, hm⟩
    exact ⟨e, mem_powersetCard.mpr ⟨subset_univ e, he⟩, hm, rfl⟩

/-- Edge membership in `padLastHypergraph` when `#e = r' + 1` is known. -/
lemma mem_padLastHypergraph_edges_of_card {r' : ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    {H : UniformHypergraph r' V} {e : Finset V} (he : #e = r' + 1) :
    e ∈ (padLastHypergraph H).edges ↔
      univ.image (fun i : Fin r' ↦ e.orderEmbOfFin he i.castSucc) ∈ H.edges := by
  rw [mem_padLastHypergraph_edges_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨he, h⟩⟩

/-- Padding preserves order-fixed semi-algebraic complexity `(d, D, m)`. -/
theorem padLastHypergraph_isSemiAlgOrder {r' d D m : ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    {H : UniformHypergraph r' V} (hH : H.IsSemiAlgOrder d D m) :
    (padLastHypergraph H).IsSemiAlgOrder d D m := by
  rcases hH with ⟨P, f, Φ, hdeg, rfl⟩
  let ι : Fin r' × Fin d → Fin (r' + 1) × Fin d := fun p ↦ (p.1.castSucc, p.2)
  refine ⟨P, fun j ↦ MvPolynomial.rename ι (f j), Φ,
    fun j ↦ (totalDegree_rename_le ι (f j)).trans (hdeg j), ?_⟩
  ext e
  by_cases he : #e = r' + 1
  · rw [mem_padLastHypergraph_edges_of_card he, mem_semiAlgHypergraph_edges_of_card he]
    have hsm : StrictMono (fun i : Fin r' ↦ e.orderEmbOfFin he i.castSucc) :=
      (e.orderEmbOfFin he).strictMono.comp Fin.strictMono_castSucc
    rw [image_mem_semiAlgHypergraph_edges_of_strictMono hsm]
    refine iff_of_eq (congrArg (fun u ↦ Φ u = true) (funext fun j ↦ ?_))
    simp only [semiAlgSignVec_apply, semiAlgEval_def, MvPolynomial.eval_rename]
    rfl
  · simp [he]

/-- Padding preserves order-fixed semi-linear complexity `(d, m)`. -/
theorem padLastHypergraph_isSemiLinearOrder {r' d m : ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    {H : UniformHypergraph r' V} (hH : H.IsSemiLinearOrder d m) :
    (padLastHypergraph H).IsSemiLinearOrder d m :=
  padLastHypergraph_isSemiAlgOrder hH

/-- Padding preserves primitive semi-linear structure by appending a zero row to the witness
matrix. -/
theorem padLastHypergraph_primitive {r' : ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    {H : UniformHypergraph r' V} {P : Matrix (Fin r') V ℝ}
    (hP : ∀ e : Finset V, e ∈ H.edges ↔
      ∃ he : #e = r', ∑ k : Fin r', P k (e.orderEmbOfFin he k) < 0) :
    ∃ Q : Matrix (Fin (r' + 1)) V ℝ,
      ∀ e : Finset V, e ∈ (padLastHypergraph H).edges ↔
        ∃ he : #e = r' + 1, ∑ k : Fin (r' + 1), Q k (e.orderEmbOfFin he k) < 0 := by
  let Q : Matrix (Fin (r' + 1)) V ℝ := fun k v ↦
    if hk : k.1 < r' then P ⟨k.1, hk⟩ v else 0
  refine ⟨Q, fun e ↦ ?_⟩
  rw [mem_padLastHypergraph_edges_iff]
  refine exists_congr fun he ↦ ?_
  have hsm : StrictMono (fun i : Fin r' ↦ e.orderEmbOfFin he i.castSucc) :=
    (e.orderEmbOfFin he).strictMono.comp Fin.strictMono_castSucc
  have hcard : #(univ.image (fun i : Fin r' ↦ e.orderEmbOfFin he i.castSucc)) = r' := by
    rw [card_image_of_injective univ hsm.injective, card_fin]
  have hemb : (univ.image (fun i : Fin r' ↦ e.orderEmbOfFin he i.castSucc)).orderEmbOfFin hcard =
      (fun i : Fin r' ↦ e.orderEmbOfFin he i.castSucc) :=
    (orderEmbOfFin_unique hcard (fun i ↦ mem_image_of_mem _ (mem_univ i)) hsm).symm
  rw [hP]
  constructor
  · rintro ⟨he', hsum⟩
    rw [Fin.sum_univ_castSucc]
    have hlast : Q (Fin.last r') (e.orderEmbOfFin he (Fin.last r')) = 0 := by
      simp [Q]
    rw [hlast, add_zero]
    have hfe : ∑ i : Fin r', Q i.castSucc (e.orderEmbOfFin he i.castSucc) =
        ∑ i : Fin r', P i ((univ.image (fun j : Fin r' ↦
          e.orderEmbOfFin he j.castSucc)).orderEmbOfFin he' i) := by
      refine sum_congr rfl fun i _ ↦ ?_
      simp only [Q, Fin.val_castSucc, i.2, ↓reduceDIte, Fin.eta]
      exact congrArg (P i) (congrFun hemb i).symm
    rwa [hfe]
  · intro hsum
    refine ⟨hcard, ?_⟩
    rw [Fin.sum_univ_castSucc] at hsum
    have hlast : Q (Fin.last r') (e.orderEmbOfFin he (Fin.last r')) = 0 := by
      simp [Q]
    rw [hlast, add_zero] at hsum
    have hfe : ∑ i : Fin r', Q i.castSucc (e.orderEmbOfFin he i.castSucc) =
        ∑ i : Fin r', P i ((univ.image (fun j : Fin r' ↦
          e.orderEmbOfFin he j.castSucc)).orderEmbOfFin hcard i) := by
      refine sum_congr rfl fun i _ ↦ ?_
      simp only [Q, Fin.val_castSucc, i.2, ↓reduceDIte, Fin.eta]
      exact congrArg (P i) (congrFun hemb i).symm
    rwa [← hfe]

private lemma image_castSucc_insert_max {r' : ℕ} {V : Type*} [LinearOrder V]
    {e' : Finset V} {vmax : V} (he' : #e' = r') (hlt : ∀ x ∈ e', x < vmax) :
    ∃ he : #(insert vmax e') = r' + 1,
      univ.image (fun i : Fin r' ↦ (insert vmax e').orderEmbOfFin he i.castSucc) = e' := by
  have hnot : vmax ∉ e' := fun hm ↦ (hlt vmax hm).false
  have he : #(insert vmax e') = r' + 1 := by rw [card_insert_of_notMem hnot, he']
  refine ⟨he, ?_⟩
  let g : Fin (r' + 1) → V := fun i ↦
    if h : i.1 < r' then e'.orderEmbOfFin he' ⟨i.1, h⟩ else vmax
  have hg_strict : StrictMono g := by
    intro i j hij
    simp only [g]
    split_ifs with hi hj hj
    · exact (e'.orderEmbOfFin he').strictMono (Fin.mk_lt_mk.mpr hij)
    · exact hlt _ (orderEmbOfFin_mem e' he' _)
    · omega
    · omega
  have hg_mem : ∀ i, g i ∈ insert vmax e' := by
    intro i
    simp only [g]
    split_ifs with hi
    · exact mem_insert_of_mem (orderEmbOfFin_mem e' he' _)
    · exact mem_insert_self vmax e'
  have hemb : (insert vmax e').orderEmbOfFin he = g :=
    (orderEmbOfFin_unique he hg_mem hg_strict).symm
  ext x
  simp only [mem_image, mem_univ, true_and, hemb]
  constructor
  · rintro ⟨i, rfl⟩
    simp only [g, Fin.val_castSucc, i.2, ↓reduceDIte, Fin.eta]
    exact orderEmbOfFin_mem e' he' i
  · intro hx
    have hrange := range_orderEmbOfFin e' he'
    rw [← mem_coe, ← hrange] at hx
    rcases Set.mem_range.mp hx with ⟨i, hi⟩
    exact ⟨i, by simp only [g, Fin.val_castSucc, i.2, ↓reduceDIte, Fin.eta]; exact hi⟩

/-- Padding increases the clique number by at most `1`. -/
theorem cliqueNum_padLastHypergraph_le {r' : ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    (H : UniformHypergraph r' V) :
    (padLastHypergraph H).cliqueNum ≤ H.cliqueNum + 1 := by
  refine cliqueNum_le_iff.mpr fun C hC ↦ ?_
  by_cases hC0 : C = ∅
  · subst hC0; simp
  · have hne : C.Nonempty := nonempty_iff_ne_empty.mpr hC0
    let vmax := C.max' hne
    let C' := C.erase vmax
    have hC'_clique : H.IsClique C' := by
      rw [isClique_iff]
      intro e' he' he'sub
      have hlt : ∀ x ∈ e', x < vmax := fun x hx ↦
        lt_of_le_of_ne (le_max' C x (mem_of_mem_erase (he'sub hx)))
          (ne_of_mem_erase (he'sub hx))
      obtain ⟨he, himg⟩ := image_castSucc_insert_max he' hlt
      have hsub : insert vmax e' ⊆ C :=
        insert_subset (max'_mem C hne) (he'sub.trans (erase_subset vmax C))
      have hedge := isClique_iff.mp hC he hsub
      rw [mem_padLastHypergraph_edges_of_card he, himg] at hedge
      exact hedge
    have hle := hC'_clique.card_le_cliqueNum
    have hcard : #C' + 1 = #C := card_erase_add_one (max'_mem C hne)
    omega

/-- Padding increases the independence number by at most `1`. -/
theorem indepNum_padLastHypergraph_le {r' : ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    (H : UniformHypergraph r' V) :
    (padLastHypergraph H).indepNum ≤ H.indepNum + 1 := by
  refine indepNum_le_iff.mpr fun I hI ↦ ?_
  by_cases hI0 : I = ∅
  · subst hI0; simp
  · have hne : I.Nonempty := nonempty_iff_ne_empty.mpr hI0
    let vmax := I.max' hne
    let I' := I.erase vmax
    have hI'_indep : H.IsStrongIndep I' := by
      rw [isStrongIndep_iff]
      intro e' he'_edge he'sub
      have he' : #e' = r' := H.edge_card e' he'_edge
      have hlt : ∀ x ∈ e', x < vmax := fun x hx ↦
        lt_of_le_of_ne (le_max' I x (mem_of_mem_erase (he'sub hx)))
          (ne_of_mem_erase (he'sub hx))
      obtain ⟨he, himg⟩ := image_castSucc_insert_max he' hlt
      have hsub : insert vmax e' ⊆ I :=
        insert_subset (max'_mem I hne) (he'sub.trans (erase_subset vmax I))
      have hedge : insert vmax e' ∈ (padLastHypergraph H).edges := by
        rw [mem_padLastHypergraph_edges_of_card he, himg]
        exact he'_edge
      exact isStrongIndep_iff.mp hI _ hedge hsub
    have hle := hI'_indep.card_le_indepNum
    have hcard : #I' + 1 = #I := card_erase_add_one (max'_mem I hne)
    omega

private lemma exists_even_alt_witness {q m : ℕ} (hq : 1 ≤ q) (hm : 20 * q * 10 ^ 7 ≤ m) :
    let u : ℝ := (m : ℝ) / (20 * (q : ℝ))
    let N : ℕ := Nat.floor (Real.exp (u ^ q))
    ∃ s : Fin q → ℝ,
      (altSemiLinearHypergraph q N (altWeights s)).cliqueNum < m ∧
      (altSemiLinearHypergraph q N (altWeights s)).indepNum < m := by
  intro u N
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hu_ge : (10 ^ 7 : ℝ) ≤ u := by
    have hmR : (20 * (q : ℝ) * 10 ^ 7 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have h20q : (0 : ℝ) < 20 * (q : ℝ) := by positivity
    rw [le_div_iff₀ h20q]
    linarith
  have hu_gt_one : (1 : ℝ) < u := by linarith
  let s : Fin q → ℝ := fun i ↦
    if i.1 < q - 1 then Real.exp (u ^ (q - 1 - i.1)) else (10 ^ 6 : ℝ)
  have hsq : s ⟨q - 1, by omega⟩ = (10 ^ 6 : ℝ) := by
    simp [s]
  have hs_anti : StrictAnti s := by
    intro i j hij
    have hij' : i.1 < j.1 := hij
    simp only [s]
    split_ifs with hi hj hj
    · apply Real.exp_lt_exp.mpr
      exact pow_lt_pow_right₀ hu_gt_one (by omega)
    · omega
    · have hexp_ge : 1 + u ^ (q - 1 - i.1) ≤ Real.exp (u ^ (q - 1 - i.1)) := by
        linarith [Real.add_one_le_exp (u ^ (q - 1 - i.1))]
      have hpow_ge : u ≤ u ^ (q - 1 - i.1) := by
        have h1 : u ^ 1 ≤ u ^ (q - 1 - i.1) :=
          pow_le_pow_right₀ hu_gt_one.le (by omega)
        simpa using h1
      linarith
    · omega
  have hN_gt_s0 : s ⟨0, by omega⟩ < (N : ℝ) := by
    have hN_gt : Real.exp (u ^ q) - 1 < (N : ℝ) := Nat.sub_one_lt_floor _
    by_cases hq1 : q = 1
    · subst hq1
      have hs0 : s ⟨0, by omega⟩ = (10 ^ 6 : ℝ) := by simp [s]
      have hexp : 1 + u ≤ Real.exp (u ^ 1) := by
        rw [pow_one]
        linarith [Real.add_one_le_exp u]
      linarith
    · have hs0 : s ⟨0, by omega⟩ = Real.exp (u ^ (q - 1)) := by
        simp only [s, show 0 < q - 1 by omega, ↓reduceIte, Nat.sub_zero]
      have hdiff : u ^ (q - 1) + 2 ≤ u ^ q := by
        have hpow_eq : u ^ q = u ^ (q - 1) * u := by
          conv_lhs => rw [show q = (q - 1) + 1 by omega, pow_succ]
        have hge1 : 1 ≤ u ^ (q - 1) := one_le_pow₀ hu_gt_one.le
        have h3u : 3 * u ^ (q - 1) ≤ u ^ (q - 1) * u := by
          rw [mul_comm (3 : ℝ)]
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      have hmul : Real.exp (u ^ (q - 1)) * Real.exp 2 ≤ Real.exp (u ^ q) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr hdiff
      have he2 : (3 : ℝ) ≤ Real.exp 2 := by
        have := Real.add_one_le_exp (2 : ℝ); linarith
      have hes0 : (1 : ℝ) ≤ Real.exp (u ^ (q - 1)) :=
        Real.one_le_exp (by positivity)
      have h3e : 3 * Real.exp (u ^ (q - 1)) ≤ Real.exp (u ^ (q - 1)) * Real.exp 2 := by
        rw [mul_comm (3 : ℝ)]
        exact mul_le_mul_of_nonneg_left he2 (Real.exp_pos _).le
      rw [hs0]
      linarith
  have hN_le : (N : ℝ) ≤ Real.exp (u ^ q) := Nat.floor_le (Real.exp_pos _).le
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_trans
    (by linarith [param_ge_million hq hs_anti (by rw [hsq]) ⟨0, by omega⟩]) hN_gt_s0
  have hlog_N : Real.log (N : ℝ) ≤ u ^ q := by
    calc Real.log (N : ℝ) ≤ Real.log (Real.exp (u ^ q)) := Real.log_le_log hN_pos hN_le
      _ = u ^ q := Real.log_exp _
  have hratio_top : Real.log (N : ℝ) / Real.log (s ⟨0, by omega⟩) ≤ u := by
    by_cases hq1 : q = 1
    · subst hq1
      have hs0 : s ⟨0, by omega⟩ = (10 ^ 6 : ℝ) := by simp [s]
      rw [hs0]
      have h1 : (1 : ℝ) < Real.log (10 ^ 6 : ℝ) := one_lt_log_of_million_le le_rfl
      rw [div_le_iff₀ (by linarith)]
      have hlog1 : Real.log (N : ℝ) ≤ u := by simpa using hlog_N
      exact hlog1.trans (le_mul_of_one_le_right (by linarith) h1.le)
    · have hs0 : s ⟨0, by omega⟩ = Real.exp (u ^ (q - 1)) := by
        simp only [s, show 0 < q - 1 by omega, ↓reduceIte, Nat.sub_zero]
      rw [hs0, Real.log_exp]
      have hpos : 0 < u ^ (q - 1) := by positivity
      rw [div_le_iff₀ hpos]
      have hpow_eq : u * u ^ (q - 1) = u ^ q := by
        conv_rhs => rw [show q = (q - 1) + 1 by omega, pow_succ']
      linarith
  have hratio_step : ∀ k : ℕ, (hk : k + 1 < q) →
      Real.log (s ⟨k, by omega⟩) / Real.log (s ⟨k + 1, hk⟩) ≤ u := by
    intro k hk
    have hk_lt : k < q - 1 := by omega
    have hsk : s ⟨k, by omega⟩ = Real.exp (u ^ (q - 1 - k)) := by simp [s, hk_lt]
    rw [hsk, Real.log_exp]
    by_cases hk1 : k + 1 < q - 1
    · have hsk1 : s ⟨k + 1, hk⟩ = Real.exp (u ^ (q - 1 - (k + 1))) := by simp [s, hk1]
      rw [hsk1, Real.log_exp]
      have hpos : 0 < u ^ (q - 1 - (k + 1)) := by positivity
      rw [div_le_iff₀ hpos]
      have hpow_eq : u * u ^ (q - 1 - (k + 1)) = u ^ (q - 1 - k) := by
        rw [← pow_succ', show q - 1 - (k + 1) + 1 = q - 1 - k by omega]
      linarith
    · have hsk1 : s ⟨k + 1, hk⟩ = (10 ^ 6 : ℝ) := by simp [s, hk1]
      have hexp1 : q - 1 - k = 1 := by omega
      rw [hsk1, hexp1, pow_one]
      have h1 : (1 : ℝ) < Real.log (10 ^ 6 : ℝ) := one_lt_log_of_million_le le_rfl
      rw [div_le_iff₀ (by linarith)]
      exact le_mul_of_one_le_right (by linarith) h1.le
  refine ⟨s, ?_, ?_⟩
  · have hcl := cliqueNum_altSemiLinearHypergraph_le hq hs_anti (by rw [hsq]) hN_gt_s0
    have hsum_le : ∑ i : Fin ((q - 1) / 2),
        Real.log (s ⟨2 * i.1 + 1, by omega⟩) / Real.log (s ⟨2 * i.1 + 2, by omega⟩) ≤
        (((q - 1) / 2 : ℕ) : ℝ) * u := by
      calc ∑ i : Fin ((q - 1) / 2),
            Real.log (s ⟨2 * i.1 + 1, by omega⟩) / Real.log (s ⟨2 * i.1 + 2, by omega⟩)
          ≤ ∑ _i : Fin ((q - 1) / 2), u :=
            sum_le_sum fun i _ ↦ hratio_step (2 * i.1 + 1) (by omega)
        _ = (((q - 1) / 2 : ℕ) : ℝ) * u := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hhalf_le : (((q - 1) / 2 : ℕ) : ℝ) + 1 ≤ (q : ℝ) := by
      have : (q - 1) / 2 + 1 ≤ q := by omega
      exact_mod_cast this
    have hbound_lt : ((altSemiLinearHypergraph q N (altWeights s)).cliqueNum : ℝ) < (m : ℝ) := by
      have hm_eq : (m : ℝ) = 20 * (q : ℝ) * u := by
        dsimp only [u]; field_simp
      have hmul_le : (((q - 1) / 2 : ℕ) : ℝ) * u + u ≤ (q : ℝ) * u := by
        calc (((q - 1) / 2 : ℕ) : ℝ) * u + u
            = ((((q - 1) / 2 : ℕ) : ℝ) + 1) * u := by ring
          _ ≤ (q : ℝ) * u := mul_le_mul_of_nonneg_right hhalf_le (by linarith only [hu_gt_one])
      have hqu : u ≤ (q : ℝ) * u := le_mul_of_one_le_left (by linarith only [hu_gt_one]) hqR
      rw [hsq] at hcl
      linarith only [hcl, hratio_top, hsum_le, hmul_le, hqu, hm_eq, hu_ge]
    exact_mod_cast hbound_lt
  · have hin := indepNum_altSemiLinearHypergraph_le (N := N) hq hs_anti (by rw [hsq])
    have hsum_le : ∑ i : Fin (q / 2),
        Real.log (s ⟨2 * i.1, by omega⟩) / Real.log (s ⟨2 * i.1 + 1, by omega⟩) ≤
        ((q / 2 : ℕ) : ℝ) * u := by
      calc ∑ i : Fin (q / 2),
            Real.log (s ⟨2 * i.1, by omega⟩) / Real.log (s ⟨2 * i.1 + 1, by omega⟩)
          ≤ ∑ _i : Fin (q / 2), u :=
            sum_le_sum fun i _ ↦ hratio_step (2 * i.1) (by omega)
        _ = ((q / 2 : ℕ) : ℝ) * u := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hhalf_le : ((q / 2 : ℕ) : ℝ) ≤ (q : ℝ) := by
      have : q / 2 ≤ q := Nat.div_le_self q 2
      exact_mod_cast this
    have hbound_lt : ((altSemiLinearHypergraph q N (altWeights s)).indepNum : ℝ) < (m : ℝ) := by
      have hm_eq : (m : ℝ) = 20 * (q : ℝ) * u := by
        dsimp only [u]; field_simp
      have hmul_le : ((q / 2 : ℕ) : ℝ) * u ≤ (q : ℝ) * u :=
        mul_le_mul_of_nonneg_right hhalf_le (by linarith only [hu_gt_one])
      have hqu : u ≤ (q : ℝ) * u := le_mul_of_one_le_left (by linarith only [hu_gt_one]) hqR
      rw [hsq] at hin
      linarith only [hin, hsum_le, hmul_le, hqu, hm_eq, hu_ge]
    exact_mod_cast hbound_lt

private lemma two_rpow_le_exp_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    (2 : ℝ) ^ x ≤ Real.exp x := by
  rw [Real.rpow_def_of_pos (by norm_num)]
  apply Real.exp_le_exp.mpr
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  nlinarith

/-- For every `r ≥ 4` and every sufficiently large `n`, there exists a primitive and `(1, 1)`
order-fixed semi-linear `r`-uniform hypergraph on `Fin N` with `N ≥ 2 ^ (c * n ^ (r / 2 - 1))`,
`ω(H) < n`, and `α(H) < n`. Exported for fixed-description `(r, 1, 1)` lower bounds. -/
theorem exists_primitive_alt_witness {r : ℕ} (hr : 4 ≤ r) :
    ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ ∀ n : ℕ, N₀ ≤ n →
      ∃ (N : ℕ) (H : UniformHypergraph r (Fin N)) (P : Matrix (Fin r) (Fin N) ℝ),
        (2 : ℝ) ^ (c * (n : ℝ) ^ (r / 2 - 1)) < (N + 1 : ℝ) ∧
        H.IsSemiLinearOrder 1 1 ∧
        (∀ e : Finset (Fin N), e ∈ H.edges ↔
          ∃ he : #e = r, ∑ k : Fin r, P k (e.orderEmbOfFin he k) < 0) ∧
        H.cliqueNum < n ∧ H.indepNum < n := by
  obtain ⟨q, hq_def⟩ : ∃ q : ℕ, q = r / 2 - 1 := ⟨r / 2 - 1, rfl⟩
  have hq : 1 ≤ q := by omega
  let c : ℝ := 1 / (40 * (q : ℝ)) ^ q
  let N₀ : ℕ := 20 * q * 10 ^ 7 + 2
  have hc_pos : 0 < c := by positivity
  refine ⟨c, N₀, hc_pos, fun n hn ↦ ?_⟩
  by_cases hreven : r % 2 = 0
  · have hreq : r = 2 * q + 2 := by omega
    subst hreq
    set u : ℝ := (n : ℝ) / (20 * (q : ℝ))
    set N : ℕ := Nat.floor (Real.exp (u ^ q))
    obtain ⟨s, hcl, hin⟩ := exists_even_alt_witness hq (le_trans (Nat.le_add_right _ 2) hn)
    obtain ⟨P, hP⟩ := altSemiLinearHypergraph_primitive q N (altWeights s)
    refine ⟨N, altSemiLinearHypergraph q N (altWeights s), P, ?_,
      altSemiLinearHypergraph_isSemiLinearOrder q N (altWeights s), hP, hcl, hin⟩
    have hexp_le : c * (n : ℝ) ^ ((2 * q + 2) / 2 - 1) ≤ u ^ q := by
      have hqeq : (2 * q + 2) / 2 - 1 = q := by omega
      rw [hqeq]
      have hu_ge : (n : ℝ) / (40 * (q : ℝ)) ≤ u := by
        dsimp only [u]
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity)
          (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg q))
      calc c * (n : ℝ) ^ q
          = ((n : ℝ) / (40 * (q : ℝ))) ^ q := by dsimp only [c]; rw [div_pow]; ring
        _ ≤ u ^ q := pow_le_pow_left₀ (by positivity) hu_ge q
    have h2le : (2 : ℝ) ^ (c * (n : ℝ) ^ ((2 * q + 2) / 2 - 1)) ≤ Real.exp (u ^ q) :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le).trans
        (two_rpow_le_exp_of_nonneg (by positivity))
    exact lt_of_le_of_lt h2le (Nat.lt_floor_add_one _)
  · have hreq : r = (2 * q + 2) + 1 := by omega
    subst hreq
    set m : ℕ := n - 1
    set u : ℝ := (m : ℝ) / (20 * (q : ℝ))
    set N : ℕ := Nat.floor (Real.exp (u ^ q))
    have hm_ge : 20 * q * 10 ^ 7 ≤ m :=
      Nat.le_sub_of_add_le ((Nat.add_le_add_left (by decide : 1 ≤ 2) _).trans hn)
    obtain ⟨s, hcl, hin⟩ := exists_even_alt_witness hq hm_ge
    obtain ⟨P0, hP0⟩ := altSemiLinearHypergraph_primitive q N (altWeights s)
    obtain ⟨P, hP⟩ := padLastHypergraph_primitive hP0
    let H := padLastHypergraph (altSemiLinearHypergraph q N (altWeights s))
    refine ⟨N, H, P, ?_,
      padLastHypergraph_isSemiLinearOrder
        (altSemiLinearHypergraph_isSemiLinearOrder q N (altWeights s)),
      hP, ?_, ?_⟩
    · have hexp_le : c * (n : ℝ) ^ (((2 * q + 2) + 1) / 2 - 1) ≤ u ^ q := by
        have hqeq : ((2 * q + 2) + 1) / 2 - 1 = q := by omega
        rw [hqeq]
        have hn2 : 2 ≤ n := (Nat.le_add_left 2 _).trans hn
        have hm_add : m + 1 = n := Nat.sub_add_cancel (Nat.le_of_succ_le hn2)
        have hm1 : 1 ≤ m := Nat.le_sub_of_add_le hn2
        have hm_half : (n : ℝ) / 2 ≤ (m : ℝ) := by
          have : n ≤ 2 * m := by
            calc n = m + 1 := hm_add.symm
              _ ≤ m + m := Nat.add_le_add_left hm1 m
              _ = 2 * m := (two_mul m).symm
          have hcast : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast this
          linarith only [hcast]
        have hu_ge : (n : ℝ) / (40 * (q : ℝ)) ≤ u := by
          calc (n : ℝ) / (40 * (q : ℝ))
              = ((n : ℝ) / 2) / (20 * (q : ℝ)) := by ring
            _ ≤ (m : ℝ) / (20 * (q : ℝ)) :=
                div_le_div_of_nonneg_right hm_half (by positivity)
        calc c * (n : ℝ) ^ q
            = ((n : ℝ) / (40 * (q : ℝ))) ^ q := by dsimp only [c]; rw [div_pow]; ring
          _ ≤ u ^ q := pow_le_pow_left₀ (by positivity) hu_ge q
      have h2le : (2 : ℝ) ^ (c * (n : ℝ) ^ (((2 * q + 2) + 1) / 2 - 1)) ≤ Real.exp (u ^ q) :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le).trans
          (two_rpow_le_exp_of_nonneg (by positivity))
      exact lt_of_le_of_lt h2le (Nat.lt_floor_add_one _)
    · have h1 := cliqueNum_padLastHypergraph_le (altSemiLinearHypergraph q N (altWeights s))
      have hn2 : 2 ≤ n := (Nat.le_add_left 2 _).trans hn
      have hm_add : m + 1 = n := Nat.sub_add_cancel (Nat.le_of_succ_le hn2)
      exact (h1.trans (Nat.succ_le_of_lt hcl)).trans_lt (hm_add ▸ Nat.lt_succ_self m)
    · have h1 := indepNum_padLastHypergraph_le (altSemiLinearHypergraph q N (altWeights s))
      have hn2 : 2 ≤ n := (Nat.le_add_left 2 _).trans hn
      have hm_add : m + 1 = n := Nat.sub_add_cancel (Nat.le_of_succ_le hn2)
      exact (h1.trans (Nat.succ_le_of_lt hin)).trans_lt (hm_add ▸ Nat.lt_succ_self m)

private lemma le_semiAlgRamsey_diag {r n : ℕ} (hr : 1 ≤ r) :
    n ≤ semiAlgRamsey r 1 1 1 n n := by
  by_cases hnr : n < r
  · rw [semiAlgRamsey_eq_min_of_lt (Or.inl hnr), min_self]
  · have hrn : r ≤ n := by omega
    calc n = semiAlgRamsey r 1 1 1 r n := (semiAlgRamsey_self_left hr hrn).symm
      _ ≤ semiAlgRamsey r 1 1 1 n n := semiAlgRamsey_mono le_rfl le_rfl le_rfl hrn le_rfl

/-- **Theorem 4** (`thm:lin_constr`): for every `r ≥ 4`, there exists `c > 0` such that
`R_r^{1,1,1}(n, n) ≥ 2 ^ (c * n ^ (r / 2 - 1))` for all `n ≥ 2`. -/
theorem exists_pow_le_semiAlgRamsey_one_one_one {r : ℕ} (hr : 4 ≤ r) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n →
      (2 : ℝ) ^ (c * (n : ℝ) ^ (r / 2 - 1)) ≤ (semiAlgRamsey r 1 1 1 n n : ℝ) := by
  obtain ⟨c₁, N₀, hc₁, hwit⟩ := exists_primitive_alt_witness hr
  let q : ℕ := r / 2 - 1
  have hq : 1 ≤ q := by omega
  let c : ℝ := min c₁ (1 / ((max N₀ 2 : ℕ) : ℝ) ^ q)
  have hc_pos : 0 < c := lt_min hc₁ (by positivity)
  refine ⟨c, hc_pos, fun n hn ↦ ?_⟩
  by_cases hn_ge : N₀ ≤ n
  · obtain ⟨N, H, _, hpow, hlin, _, hcl, hin⟩ := hwit n hn_ge
    have hlt : N < semiAlgRamsey r 1 1 1 n n :=
      lt_semiAlgRamsey_iff.mpr ⟨H, hlin.isSemiAlg, hcl, hin⟩
    have hle_nat : N + 1 ≤ semiAlgRamsey r 1 1 1 n n := hlt
    have hle_real : (N + 1 : ℝ) ≤ (semiAlgRamsey r 1 1 1 n n : ℝ) := by exact_mod_cast hle_nat
    have hexp : c * (n : ℝ) ^ (r / 2 - 1) ≤ c₁ * (n : ℝ) ^ (r / 2 - 1) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
    exact ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp).trans hpow.le).trans hle_real
  · have hn_le : n ≤ max N₀ 2 := by omega
    have hpow_le : (n : ℝ) ^ q ≤ ((max N₀ 2 : ℕ) : ℝ) ^ q :=
      pow_le_pow_left₀ (Nat.cast_nonneg n) (by exact_mod_cast hn_le) q
    have hexp_le : c * (n : ℝ) ^ (r / 2 - 1) ≤ 1 := by
      have h1 : c ≤ 1 / ((max N₀ 2 : ℕ) : ℝ) ^ q := min_le_right _ _
      have hpos : (0 : ℝ) < ((max N₀ 2 : ℕ) : ℝ) ^ q := by positivity
      calc c * (n : ℝ) ^ q
          ≤ (1 / ((max N₀ 2 : ℕ) : ℝ) ^ q) * ((max N₀ 2 : ℕ) : ℝ) ^ q :=
            mul_le_mul h1 hpow_le (by positivity) (by positivity)
        _ = 1 := by field_simp
    have h2le : (2 : ℝ) ^ (c * (n : ℝ) ^ (r / 2 - 1)) ≤ 2 := by
      calc (2 : ℝ) ^ (c * (n : ℝ) ^ (r / 2 - 1))
          ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
        _ = 2 := Real.rpow_one 2
    have hR_ge : (2 : ℝ) ≤ (semiAlgRamsey r 1 1 1 n n : ℝ) := by
      have : 2 ≤ semiAlgRamsey r 1 1 1 n n := hn.trans (le_semiAlgRamsey_diag (by omega))
      exact_mod_cast this
    exact h2le.trans hR_ge

end Theorem4

end Papers.arxiv_2208_01010
