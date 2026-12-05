module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyang Lu, Yiwei Zhang,
   "t-Deletion-s-Insertion-Burst Correcting Codes", arXiv:2201.10259,
   https://arxiv.org/abs/2201.10259, DOI: https://doi.org/10.1109/tit.2023.3289055. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_10259.ThreeOneZeroPatterns

import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal `(3, 1)`-Burst Correcting Codes and Redundancy Bound

This module completes Section 6 of Lu and Zhang under standard Lean axioms, proving that
`c31Code n a b c d` corrects the symmetric `(3, 1)`-burst error patterns (`111 → 0`,
`101 → 0`), establishing `(3, 1)`-burst correction for every block length `n`, and deriving the
pigeonhole redundancy bound `< log₂ n + 9` for `1 ≤ n`.

## Main declarations

* `c31Code_corrects_p111_0`, `c31Code_corrects_p101_0`: the symmetric `111 → 0` and `101 → 0`
  lemmas, proved directly at `i = 0` (where `prependZero` breaks bitwise symmetry) and reduced to
  `c31Code_corrects_p000_1` and `c31Code_corrects_p010_1` via bitwise complementation when
  `0 < i` and `0 < j`.
* `c31Code_isBurstCorrecting`: `c31Code n a b c d` is `(3, 1)`-burst correcting for all `n`.
* `exists_c31Code_redundancy_lt`: Theorem 7, proving existence of nonempty `(3, 1)`-burst
  correcting `c31Code n a b c d` with redundancy strictly below `Real.logb 2 n + 9` for `1 ≤ n`.
* `c31Code_witness`: nontrivial two-codeword witness at `n = 8`.

## Source correspondence (`main.tex`, `arXiv:2201.10259`)

* Section 6 (, `main.tex:724-898`): symmetric `111 → 0` and `101 → 0`
  lemmas (`main.tex:725, 890`) and Theorem 7 (`main.tex:895-897`).

## Formalization Notes

None for this module. The distinct boundary arithmetic for `111 → 0` and `101 → 0` at `i = 0`
(where bitwise complementation does not preserve `runSyndrome (prependZero x) mod 4n`) is proved
explicitly.
-/

public section

namespace Papers.arxiv_2201_10259

open InformationTheory.Coding

/-! ### Internal helpers for boundary `i = 0` arithmetic and bitwise complementation -/

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by decide +revert

private lemma zmod2_val_cases (u : ZMod 2) : (u.val : ℤ) = 0 ∨ (u.val : ℤ) = 1 := by
  revert u; decide

private lemma ite_eq_self_z (u : ZMod 2) : (if u = u then (0 : ℤ) else 1) = 0 := by simp

private lemma ite_01_z : (if (0 : ZMod 2) = 1 then (0 : ℤ) else 1) = 1 := by decide

private lemma ite_10_z : (if (1 : ZMod 2) = 0 then (0 : ℤ) else 1) = 1 := by decide

private lemma ite_eq0_z (u : ZMod 2) :
    (if u = 0 then (0 : ℤ) else 1) = (u.val : ℤ) := by revert u; decide

private lemma ite_0eq_z (u : ZMod 2) :
    (if (0 : ZMod 2) = u then (0 : ℤ) else 1) = (u.val : ℤ) := by revert u; decide

private lemma ite_eq1_z (u : ZMod 2) :
    (if u = 1 then (0 : ℤ) else 1) = 1 - (u.val : ℤ) := by revert u; decide

private lemma ite_1eq_z (u : ZMod 2) :
    (if (1 : ZMod 2) = u then (0 : ℤ) else 1) = 1 - (u.val : ℤ) := by revert u; decide

private lemma eq_of_burstEdit_three_one_same_idx {n : ℕ} {x y : Fin n → ZMod 2} {i : ℕ}
    (hi : i + 3 ≤ n) {y₁ y₂ : ZMod 2}
    (hx0 : x ⟨i, by omega⟩ = y ⟨i, by omega⟩)
    (hx1 : x ⟨i + 1, by omega⟩ = y ⟨i + 1, by omega⟩)
    (hx2 : x ⟨i + 2, by omega⟩ = y ⟨i + 2, by omega⟩)
    (hburst : burstEdit (t := 3) x i ![y₁] = burstEdit (t := 3) y i ![y₂]) : x = y := by
  ext k
  rcases lt_or_ge k.1 i with hk | hk
  · have hq := congrFun hburst ⟨k.1, by omega⟩
    rw [burstEdit_apply_lt x i ![y₁] hi hk, burstEdit_apply_lt y i ![y₂] hi hk] at hq
    exact hq
  · rcases lt_or_ge k.1 (i + 3) with hk3 | hk3
    · have hk_cases : k.1 = i ∨ k.1 = i + 1 ∨ k.1 = i + 2 := by omega
      rcases hk_cases with h | h | h
      · have hfe : k = ⟨i, by omega⟩ := Fin.ext h
        rw [hfe]; exact hx0
      · have hfe : k = ⟨i + 1, by omega⟩ := Fin.ext h
        rw [hfe]; exact hx1
      · have hfe : k = ⟨i + 2, by omega⟩ := Fin.ext h
        rw [hfe]; exact hx2
    · have hq := congrFun hburst ⟨k.1 - 2, by omega⟩
      rw [burstEdit_apply_ge x i ![y₁] hi (by dsimp; omega),
        burstEdit_apply_ge y i ![y₂] hi (by dsimp; omega)] at hq
      simpa [Fin.ext_iff, show k.1 - 2 + 3 - 1 = k.1 by omega] using hq

private lemma rx_step {n : ℕ} (x : Fin n → ZMod 2) {k : ℕ} (hk : k < n) :
    (prependZeroRunIdx x (k + 1) : ℤ) =
      (prependZeroRunIdx x k : ℤ) + if prependZeroBit x k = x ⟨k, hk⟩ then 0 else 1 := by
  rw [prependZeroRunIdx_succ x hk, prependZeroBit_succ x hk]; push_cast; rfl

private lemma rx_step_at {n : ℕ} (x : Fin n → ZMod 2) {k m : ℕ} (hm : m = k + 1) (hk : k < n) :
    (prependZeroRunIdx x m : ℤ) =
      (prependZeroRunIdx x k : ℤ) + if prependZeroBit x k = x ⟨k, hk⟩ then 0 else 1 := by
  subst hm; exact rx_step x hk

private lemma prependZeroBit_of_pos {n : ℕ} (x : Fin n → ZMod 2) {k : ℕ}
    (hk0 : 0 < k) (hk : k ≤ n) : prependZeroBit x k = x ⟨k - 1, by omega⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0.ne'
  exact prependZeroBit_succ x (by omega)

private lemma rsyn_sub_zmod_eq_zero {n : ℕ} {x y : Fin n → ZMod 2}
    (hrs : (runSyndrome (prependZero x) : ZMod (4 * n)) =
      (runSyndrome (prependZero y) : ZMod (4 * n))) :
    (((runSyndrome (prependZero x) : ℤ) - (runSyndrome (prependZero y) : ℤ) : ℤ) :
      ZMod (4 * n)) = 0 := by
  push_cast; exact sub_eq_zero.mpr hrs

private lemma runCount_sub_eq_of_abs_lt_five {n m : ℕ} {x y : Fin n → ZMod 2}
    (z : Fin m → ZMod 2)
    (hrc : ((List.ofFn x).runCount : ZMod 5) = ((List.ofFn y).runCount : ZMod 5))
    (hlt : |((List.ofFn x).runCount : ℤ) - ((List.ofFn z).runCount : ℤ) -
      (((List.ofFn y).runCount : ℤ) - ((List.ofFn z).runCount : ℤ))| < 5) :
    ((List.ofFn x).runCount : ℤ) - ((List.ofFn z).runCount : ℤ) =
      ((List.ofFn y).runCount : ℤ) - ((List.ofFn z).runCount : ℤ) := by
  have h5 : (((((List.ofFn x).runCount : ℤ) - ((List.ofFn z).runCount : ℤ)) -
      (((List.ofFn y).runCount : ℤ) - ((List.ofFn z).runCount : ℤ)) : ℤ) : ZMod 5) = 0 := by
    push_cast
    have : (((List.ofFn x).runCount : ZMod 5) - ((List.ofFn y).runCount : ZMod 5)) = 0 :=
      sub_eq_zero.mpr hrc
    linear_combination this
  rw [abs_lt] at hlt
  have h0 := (intCast_zmod_eq_zero_iff_eq_zero_of_abs_lt hlt.1 hlt.2).mp h5
  omega

private lemma runCount_sub_zero_z {n : ℕ} (hn : 4 ≤ n) (x : Fin n → ZMod 2) (y₁ : ZMod 2) :
    ((List.ofFn x).runCount : ℤ) -
      ((List.ofFn (burstEdit (t := 3) x 0 ![y₁])).runCount : ℤ) =
      (if x ⟨0, by omega⟩ = x ⟨1, by omega⟩ then 0 else 1) +
        (if x ⟨1, by omega⟩ = x ⟨2, by omega⟩ then 0 else 1) +
        (if x ⟨2, by omega⟩ = x ⟨3, by omega⟩ then 0 else 1) -
        (if y₁ = x ⟨3, by omega⟩ then 0 else 1) := by
  have h := congrArg (Nat.cast (R := ℤ)) (runCount_burstEdit_three_one_zero hn x y₁)
  push_cast at h; omega

private lemma runCount_sub_end_z {n : ℕ} (x : Fin n → ZMod 2) {i : ℕ} (hi0 : 0 < i)
    (hi : i + 3 = n) (y₁ : ZMod 2) :
    ((List.ofFn x).runCount : ℤ) -
      ((List.ofFn (burstEdit (t := 3) x i ![y₁])).runCount : ℤ) =
      (if x ⟨i - 1, by omega⟩ = x ⟨i, by omega⟩ then 0 else 1) +
        (if x ⟨i, by omega⟩ = x ⟨i + 1, by omega⟩ then 0 else 1) +
        (if x ⟨i + 1, by omega⟩ = x ⟨i + 2, by omega⟩ then 0 else 1) -
        (if x ⟨i - 1, by omega⟩ = y₁ then 0 else 1) := by
  have h := congrArg (Nat.cast (R := ℤ)) (runCount_burstEdit_three_one_end x hi0 hi y₁)
  push_cast at h; omega

private lemma runCount_sub_mid_z {n : ℕ} (x : Fin n → ZMod 2) {i : ℕ} (hi0 : 0 < i)
    (hi : i + 3 < n) (y₁ : ZMod 2) :
    ((List.ofFn x).runCount : ℤ) -
      ((List.ofFn (burstEdit (t := 3) x i ![y₁])).runCount : ℤ) =
      (if x ⟨i - 1, by omega⟩ = x ⟨i, by omega⟩ then 0 else 1) +
        (if x ⟨i, by omega⟩ = x ⟨i + 1, by omega⟩ then 0 else 1) +
        (if x ⟨i + 1, by omega⟩ = x ⟨i + 2, by omega⟩ then 0 else 1) +
        (if x ⟨i + 2, by omega⟩ = x ⟨i + 3, by omega⟩ then 0 else 1) -
        (if x ⟨i - 1, by omega⟩ = y₁ then 0 else 1) -
        (if y₁ = x ⟨i + 3, by omega⟩ then 0 else 1) := by
  have h := congrArg (Nat.cast (R := ℤ)) (runCount_burstEdit_three_one_mid x hi0 hi y₁)
  push_cast at h; omega

private def compWord {n : ℕ} (x : Fin n → ZMod 2) : Fin n → ZMod 2 := fun k ↦ x k + 1

private lemma oddPosSum_compWord_mod4 {n : ℕ} (x y : Fin n → ZMod 2)
    (hodd : (oddPosSum x : ZMod 4) = (oddPosSum y : ZMod 4)) :
    (oddPosSum (compWord x) : ZMod 4) = (oddPosSum (compWord y) : ZMod 4) := by
  have hsum : ∀ u : Fin n → ZMod 2,
      (oddPosSum (compWord u) : ZMod 4) + (oddPosSum u : ZMod 4) =
        ∑ k : Fin n, if k.1 % 2 = 0 then (1 : ZMod 4) else 0 := fun u ↦ by
    rw [oddPosSum_def, oddPosSum_def]; push_cast; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k.1 % 2 = 0
    · simp only [hk, ↓reduceIte, compWord]
      rcases zmod2_cases (u k) with h | h <;> (rw [h]; decide)
    · simp [hk]
  have hx := hsum x; have hy := hsum y; rw [hodd] at hx
  exact add_right_cancel (hx.trans hy.symm)

private lemma evenPosSum_compWord_mod4 {n : ℕ} (x y : Fin n → ZMod 2)
    (heven : (evenPosSum x : ZMod 4) = (evenPosSum y : ZMod 4)) :
    (evenPosSum (compWord x) : ZMod 4) = (evenPosSum (compWord y) : ZMod 4) := by
  have hsum : ∀ u : Fin n → ZMod 2,
      (evenPosSum (compWord u) : ZMod 4) + (evenPosSum u : ZMod 4) =
        ∑ k : Fin n, if k.1 % 2 = 1 then (1 : ZMod 4) else 0 := fun u ↦ by
    rw [evenPosSum_def, evenPosSum_def]; push_cast; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k.1 % 2 = 1
    · simp only [hk, ↓reduceIte, compWord]
      rcases zmod2_cases (u k) with h | h <;> (rw [h]; decide)
    · simp [hk]
  have hx := hsum x; have hy := hsum y; rw [heven] at hx
  exact add_right_cancel (hx.trans hy.symm)

private lemma runCount_compWord {n : ℕ} (hn : 0 < n) (x : Fin n → ZMod 2) :
    (List.ofFn (compWord x)).runCount = (List.ofFn x).runCount := by
  rw [runCount_ofFn_eq_one_add_sum hn, runCount_ofFn_eq_one_add_sum hn]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : k + 1 < n
  · simp only [hk, ↓reduceDIte, compWord, add_left_inj]
  · simp [hk]

private lemma prependZeroRunIdx_compWord_sub {n : ℕ} (x : Fin n → ZMod 2)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ n) :
    (prependZeroRunIdx (compWord x) k : ℤ) - (prependZeroRunIdx x k : ℤ) =
      (prependZeroRunIdx (compWord x) 1 : ℤ) - (prependZeroRunIdx x 1 : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk1
  induction m with
  | zero => simp
  | succ m ih =>
    have ihm := ih (by omega)
    rw [show 1 + (m + 1) = (1 + m) + 1 by omega, rx_step (compWord x) (by omega),
      rx_step x (by omega), prependZeroBit_of_pos (compWord x) (by omega) (by omega),
      prependZeroBit_of_pos x (by omega) (by omega)]
    simp only [compWord, add_left_inj]; omega

private lemma runSyndrome_prependZero_compWord_sub {n : ℕ} (hn : 0 < n) (x y : Fin n → ZMod 2)
    (h0 : x ⟨0, hn⟩ = y ⟨0, hn⟩) :
    (runSyndrome (prependZero (compWord x)) : ℤ) -
      (runSyndrome (prependZero (compWord y)) : ℤ) =
      (runSyndrome (prependZero x) : ℤ) - (runSyndrome (prependZero y) : ℤ) := by
  have hsingle : ∀ u : Fin n → ZMod 2,
      (runSyndrome (prependZero (compWord u)) : ℤ) - (runSyndrome (prependZero u) : ℤ) =
        (n : ℤ) * ((prependZeroRunIdx (compWord u) 1 : ℤ) - (prependZeroRunIdx u 1 : ℤ)) := by
    intro u
    rw [runSyndrome_prependZero_eq_sum (compWord u), runSyndrome_prependZero_eq_sum u,
      ← Finset.sum_range_add_sum_Ico _ (by omega : 1 ≤ n + 1)]
    push_cast
    rw [← Finset.sum_range_add_sum_Ico (fun k ↦ (prependZeroRunIdx u k : ℤ)) (by omega : 1 ≤ n + 1)]
    simp only [Finset.sum_range_one, prependZeroRunIdx_zero, Nat.cast_zero, zero_add]
    rw [← Finset.sum_sub_distrib]
    have hcongr : ∑ k ∈ Finset.Ico 1 (n + 1),
        ((prependZeroRunIdx (compWord u) k : ℤ) - (prependZeroRunIdx u k : ℤ)) =
        ∑ _ ∈ Finset.Ico 1 (n + 1),
          ((prependZeroRunIdx (compWord u) 1 : ℤ) - (prependZeroRunIdx u 1 : ℤ)) :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [Finset.mem_Ico] at hk; exact prependZeroRunIdx_compWord_sub u hk.1 (by omega)
    rw [hcongr, Finset.sum_const, Nat.card_Ico, show n + 1 - 1 = n by omega, nsmul_eq_mul]
  have h1 : prependZeroRunIdx (compWord x) 1 = prependZeroRunIdx (compWord y) 1 ∧
      prependZeroRunIdx x 1 = prependZeroRunIdx y 1 := by
    simp only [prependZeroRunIdx_succ _ hn, prependZeroRunIdx_zero, prependZeroBit_zero,
      prependZeroBit_succ _ hn, zero_add, compWord, h0, and_self]
  have hx := hsingle x; have hy := hsingle y; rw [h1.1, h1.2] at hx; linarith

private lemma burstEdit_three_one_compWord {n : ℕ} (x : Fin n → ZMod 2) {i : ℕ} (hi : i + 3 ≤ n)
    (y₁ : ZMod 2) :
    burstEdit (t := 3) (compWord x) i ![y₁ + 1] = compWord (burstEdit (t := 3) x i ![y₁]) := by
  ext k; simp only [compWord]
  rcases lt_or_ge k.1 i with hk | hk
  · rw [burstEdit_apply_lt (compWord x) i _ hi hk, burstEdit_apply_lt x i _ hi hk]; rfl
  · rcases lt_or_ge k.1 (i + 1) with hk1 | hk1
    · rw [burstEdit_apply_mid (compWord x) i _ hi hk hk1,
        burstEdit_apply_mid x i _ hi hk hk1]
      have hidx : (⟨k.1 - i, by omega⟩ : Fin 1) = 0 := Subsingleton.elim _ 0
      rw [hidx]; simp
    · rw [burstEdit_apply_ge (compWord x) i _ hi hk1, burstEdit_apply_ge x i _ hi hk1]; rfl

private lemma compWord_burst_reduction {n : ℕ} {a : ZMod (4 * n)} {b c : ZMod 4} {d : ZMod 5}
    {x y : Fin n → ZMod 2} (hx : x ∈ c31Code n a b c d) (hy : y ∈ c31Code n a b c d)
    {i j : ℕ} (hi0 : 0 < i) (hj0 : 0 < j) (hi : i + 3 ≤ n) (hj : j + 3 ≤ n)
    (hburst : burstEdit (t := 3) x i ![0] = burstEdit (t := 3) y j ![0]) :
    ∃ (a' : ZMod (4 * n)) (b' c' : ZMod 4) (d' : ZMod 5),
      compWord x ∈ c31Code n a' b' c' d' ∧
      compWord y ∈ c31Code n a' b' c' d' ∧
      burstEdit (t := 3) (compWord x) i ![1] = burstEdit (t := 3) (compWord y) j ![1] := by
  rw [mem_c31Code_iff] at hx hy
  have hn0 : 0 < n := by omega
  have h0 : x ⟨0, hn0⟩ = y ⟨0, hn0⟩ := by
    have hq := congrFun hburst ⟨0, by omega⟩
    rwa [burstEdit_apply_lt x i ![0] hi hi0, burstEdit_apply_lt y j ![0] hj hj0] at hq
  have hrs' : (runSyndrome (prependZero (compWord x)) : ZMod (4 * n)) =
      (runSyndrome (prependZero (compWord y)) : ZMod (4 * n)) := by
    have hs := runSyndrome_prependZero_compWord_sub hn0 x y h0
    have h0z := rsyn_sub_zmod_eq_zero (hx.1.trans hy.1.symm); rw [← hs] at h0z
    have hsub0 : ((runSyndrome (prependZero (compWord x)) : ZMod (4 * n)) -
        (runSyndrome (prependZero (compWord y)) : ZMod (4 * n))) = 0 := by
      push_cast at h0z; exact h0z
    exact sub_eq_zero.mp hsub0
  have hodd' := oddPosSum_compWord_mod4 x y (hx.2.1.trans hy.2.1.symm)
  have heven' := evenPosSum_compWord_mod4 x y (hx.2.2.1.trans hy.2.2.1.symm)
  have hrc' : ((List.ofFn (compWord x)).runCount : ZMod 5) =
      ((List.ofFn (compWord y)).runCount : ZMod 5) := by
    rw [runCount_compWord hn0 x, runCount_compWord hn0 y]; exact hx.2.2.2.trans hy.2.2.2.symm
  have hburst' : burstEdit (t := 3) (compWord x) i ![1] =
      burstEdit (t := 3) (compWord y) j ![1] := by
    have hb1 := burstEdit_three_one_compWord x (i := i) hi 0
    have hb2 := burstEdit_three_one_compWord y (i := j) hj 0
    rw [show (0 : ZMod 2) + 1 = 1 by decide] at hb1 hb2
    exact hb1.trans ((congrArg compWord hburst).trans hb2.symm)
  refine ⟨_, _, _, _, mem_c31Code_iff.mpr ⟨rfl, rfl, rfl, rfl⟩, ?_, hburst'⟩
  exact mem_c31Code_iff.mpr ⟨hrs'.symm, hodd'.symm, heven'.symm, hrc'.symm⟩

/-! ### Symmetric error-pattern lemmas (`111 → 0` and `101 → 0`) -/

private lemma p111_0_zero_lt_contradiction {n : ℕ} {a : ZMod (4 * n)} {b c : ZMod 4} {d : ZMod 5}
    {x y : Fin n → ZMod 2} (hx : x ∈ c31Code n a b c d) (hy : y ∈ c31Code n a b c d)
    {j : ℕ} (hj0 : 0 < j) (hj : j + 3 ≤ n)
    (hx_pat : x ⟨0, by omega⟩ = 1 ∧ x ⟨1, by omega⟩ = 1 ∧ x ⟨2, by omega⟩ = 1)
    (hy_pat : y ⟨j, by omega⟩ = 1 ∧ y ⟨j + 1, by omega⟩ = 1 ∧ y ⟨j + 2, by omega⟩ = 1)
    (hburst : burstEdit (t := 3) x 0 ![0] = burstEdit (t := 3) y j ![0]) : False := by
  rw [mem_c31Code_iff] at hx hy
  have hrs := hx.1.trans hy.1.symm
  have hodd := hx.2.1.trans hy.2.1.symm
  have heven := hx.2.2.1.trans hy.2.2.1.symm
  have hrc := hx.2.2.2.trans hy.2.2.2.symm
  rcases hx_pat with ⟨hx0, hx1, hx2⟩
  rcases hy_pat with ⟨hy0, hy1, hy2⟩
  obtain ⟨hpref, hyi, hmid, hxj2, hsuf⟩ := burstEdit_three_one_splice x y hj0 hj hburst
  obtain ⟨_, hij2⟩ := even_sub_of_splice_of_pattern x y hj0 hj hodd heven hpref hmid hsuf
    (by decide : (1 : ZMod 2) ≠ 0) hx0 hx2 hyi
  have hn5 : 5 ≤ n := by omega
  have hrs0 := rsyn_sub_zmod_eq_zero hrs
  have hsub := runSyndrome_prependZero_sub_eq x y hij2 hj hpref hmid hsuf
  simp only [Nat.zero_add, tsub_zero] at hsub
  have hb_lo : (prependZeroRunIdx x 4 : ℤ) ≤ (prependZeroRunIdx x (j + 2) : ℤ) :=
    Int.ofNat_le.mpr (prependZeroRunIdx_monotone x (by omega) (by omega))
  have hb_hi : (prependZeroRunIdx x (j + 2) : ℤ) ≤
      (prependZeroRunIdx x 4 : ℤ) + ((j - 2 : ℕ) : ℤ) := by
    have h := prependZeroRunIdx_sub_le x (a := 4) (b := j + 2) (by omega) (by omega)
    rw [show j + 2 - 4 = j - 2 by omega] at h; exact_mod_cast h
  have hmid_sub := prependZeroRunIdx_mid_sub_eq x y hj hmid j (by omega) le_rfl
  simp only [Nat.zero_add] at hmid_sub
  have hxi3 : x ⟨3, by omega⟩ = y ⟨1, by omega⟩ := hmid 1 le_rfl (by omega)
  have hxj1 : x ⟨j + 1, by omega⟩ = y ⟨j - 1, by omega⟩ :=
    (congrArg x (Fin.ext (by dsimp; omega))).trans (hmid (j - 1) (by omega) (by omega))
  have hrx_13 : (prependZeroRunIdx x 1 : ℤ) = 1 ∧ (prependZeroRunIdx x 2 : ℤ) = 1 ∧
      (prependZeroRunIdx x 3 : ℤ) = 1 := by
    have h1 := rx_step_at x (k := 0) (m := 1) rfl (by omega)
    have h2 := rx_step_at x (k := 1) (m := 2) rfl (by omega)
    have h3 := rx_step_at x (k := 2) (m := 3) rfl (by omega)
    rw [prependZeroRunIdx_zero, prependZeroBit_zero, hx0, ite_01_z] at h1
    rw [prependZeroBit_succ x (k := 0) (by omega), hx0, hx1, ite_eq_self_z] at h2
    rw [prependZeroBit_succ x (k := 1) (by omega), hx1, hx2, ite_eq_self_z] at h3
    exact ⟨by omega, by omega, by omega⟩
  have hrx_4 : (prependZeroRunIdx x 4 : ℤ) = 2 - ((x ⟨3, by omega⟩).val : ℤ) := by
    have h := rx_step_at x (k := 3) (m := 4) rfl (by omega)
    rw [prependZeroBit_succ x (k := 2) (by omega), hx2, ite_1eq_z] at h; omega
  have hry_1 : (prependZeroRunIdx y 1 : ℤ) = 0 := by
    have h := rx_step_at y (k := 0) (m := 1) rfl (by omega)
    rw [prependZeroRunIdx_zero, prependZeroBit_zero, hyi, ite_eq_self_z] at h; omega
  have hry_2 : (prependZeroRunIdx y 2 : ℤ) = ((x ⟨3, by omega⟩).val : ℤ) := by
    have h := rx_step_at y (k := 1) (m := 2) rfl (by omega)
    rw [prependZeroBit_succ y (k := 0) (by omega), hyi, ← hxi3, ite_0eq_z] at h; omega
  have hry_13 : (prependZeroRunIdx y (j + 1) : ℤ) =
      (prependZeroRunIdx y j : ℤ) + (1 - ((y ⟨j - 1, by omega⟩).val : ℤ)) ∧
      (prependZeroRunIdx y (j + 2) : ℤ) = (prependZeroRunIdx y (j + 1) : ℤ) ∧
      (prependZeroRunIdx y (j + 3) : ℤ) = (prependZeroRunIdx y (j + 1) : ℤ) := by
    have h1 := rx_step_at y (k := j) (m := j + 1) (by omega) (by omega)
    have h2 := rx_step_at y (k := j + 1) (m := j + 2) (by omega) (by omega)
    have h3 := rx_step_at y (k := j + 2) (m := j + 3) (by omega) (by omega)
    rw [prependZeroBit_of_pos y (by omega) (by omega), hy0, ite_eq1_z] at h1
    rw [prependZeroBit_succ y (k := j) (by omega), hy0, hy1, ite_eq_self_z] at h2
    rw [prependZeroBit_succ y (k := j + 1) (by omega), hy1, hy2, ite_eq_self_z] at h3
    exact ⟨h1, by omega, by omega⟩
  have hrx_j3 : (prependZeroRunIdx x (j + 3) : ℤ) =
      (prependZeroRunIdx x (j + 2) : ℤ) + ((y ⟨j - 1, by omega⟩).val : ℤ) := by
    have h := rx_step_at x (k := j + 2) (m := j + 3) (by omega) (by omega)
    rw [prependZeroBit_succ x (k := j + 1) (by omega), hxj1, hxj2, ite_eq0_z] at h; exact h
  set z := burstEdit (t := 3) x 0 ![0]
  have hz_x : burstEdit (t := 3) x 0 ![0] = z := rfl
  have hz_y : burstEdit (t := 3) y j ![0] = z := hburst.symm
  have hrx0 := runCount_sub_zero_z (by omega) x 0
  rw [hz_x, hx0, hx1, hx2, ite_eq_self_z, ite_1eq_z, ite_0eq_z] at hrx0
  have hrcx_bounds : -2 ≤ ((List.ofFn x).runCount : ℤ) - ((List.ofFn z).runCount : ℤ) ∧
      ((List.ofFn x).runCount : ℤ) - ((List.ofFn z).runCount : ℤ) ≤ 2 := by
    have := ZMod.val_lt (x ⟨3, by omega⟩); omega
  have hrcy_bounds : -2 ≤ ((List.ofFn y).runCount : ℤ) - ((List.ofFn z).runCount : ℤ) ∧
      ((List.ofFn y).runCount : ℤ) - ((List.ofFn z).runCount : ℤ) ≤ 2 := by
    rcases eq_or_lt_of_le hj with hje | hjl
    · have h := runCount_sub_end_z y (by omega) hje 0
      rw [hz_y, hy0, hy1, hy2, ite_eq1_z, ite_eq_self_z, ite_eq0_z] at h
      have := ZMod.val_lt (y ⟨j - 1, by omega⟩); omega
    · have h := runCount_sub_mid_z y (by omega) hjl 0
      rw [hz_y, hy0, hy1, hy2, ite_eq1_z, ite_eq_self_z, ite_1eq_z, ite_eq0_z, ite_0eq_z] at h
      have := ZMod.val_lt (y ⟨j - 1, by omega⟩)
      have := ZMod.val_lt (y ⟨j + 3, hjl⟩); omega
  have hrc_eq := runCount_sub_eq_of_abs_lt_five z hrc (by rw [abs_lt]; omega)
  set b_val : ℤ := (prependZeroRunIdx x (j + 2) : ℤ)
  rcases eq_or_lt_of_le hj with hje | hjl
  · have hry_e := runCount_sub_end_z y (by omega) hje 0
    rw [hz_y, hy0, hy1, hy2, ite_eq1_z, ite_eq_self_z, ite_eq0_z] at hry_e
    have hnot : ¬ j + 3 < n := by omega
    simp only [hnot, ↓reduceIte, mul_zero, add_zero] at hsub
    have hxy3 : ((y ⟨j - 1, by omega⟩).val : ℤ) = ((x ⟨3, by omega⟩).val : ℤ) := by omega
    rcases zmod2_val_cases (x ⟨3, by omega⟩) with hx3 | hx3
    · have hmd : (prependZeroRunIdx x 4 : ℤ) - (prependZeroRunIdx y 2 : ℤ) = 2 := by omega
      rw [hmd] at hsub hmid_sub
      have hdiff : (runSyndrome (prependZero x) : ℤ) - (runSyndrome (prependZero y) : ℤ) =
          2 * (n : ℤ) - 2 * b_val - 2 := by
        have : ((j - 1 : ℕ) : ℤ) = (n : ℤ) - 4 := by omega
        rw [this] at hsub; omega
      rw [hdiff] at hrs0
      exact intCast_zmod_ne_zero_of_pos_lt (m := 4 * n) (by omega) (by push_cast; omega) hrs0
    · have hmd : (prependZeroRunIdx x 4 : ℤ) - (prependZeroRunIdx y 2 : ℤ) = 0 := by omega
      rw [hmd] at hsub hmid_sub
      have hmod_b := prependZeroRunIdx_mod_two x (k := j + 2) (by omega)
      rw [prependZeroBit_succ x (k := j + 1) (by omega), hxj1] at hmod_b
      have hdiff : (runSyndrome (prependZero x) : ℤ) - (runSyndrome (prependZero y) : ℤ) =
          -2 * b_val + 4 := by omega
      rw [hdiff] at hrs0
      rcases show b_val = 1 ∨ 3 ≤ b_val by omega with h1 | h3
      · exact intCast_zmod_ne_zero_of_pos_lt (m := 4 * n) (by omega)
          (by push_cast; omega) hrs0
      · exact intCast_zmod_ne_zero_of_neg_lt (m := 4 * n) (by push_cast; omega)
          (by omega) hrs0
  · have hry_m := runCount_sub_mid_z y (by omega) hjl 0
    rw [hz_y, hy0, hy1, hy2, ite_eq1_z, ite_eq_self_z, ite_1eq_z, ite_eq0_z, ite_0eq_z] at hry_m
    omega

/-- Symmetric lemma (`main.tex:725, 890`): `c31Code n a b c d` corrects any `(3, 1)`-burst error
of the form `111 → 0`. -/
theorem c31Code_corrects_p111_0 {n : ℕ} {a : ZMod (4 * n)} {b c : ZMod 4} {d : ZMod 5}
    {x y : Fin n → ZMod 2} (hx : x ∈ c31Code n a b c d) (hy : y ∈ c31Code n a b c d)
    {i j : ℕ} (hi : i + 3 ≤ n) (hj : j + 3 ≤ n) {y₁ y₂ : ZMod 2}
    (hx_pat : x ⟨i, by omega⟩ = 1 ∧ x ⟨i + 1, by omega⟩ = 1 ∧ x ⟨i + 2, by omega⟩ = 1 ∧
      y₁ = 0)
    (hy_pat : y ⟨j, by omega⟩ = 1 ∧ y ⟨j + 1, by omega⟩ = 1 ∧ y ⟨j + 2, by omega⟩ = 1 ∧
      y₂ = 0)
    (hburst : burstEdit (t := 3) x i ![y₁] = burstEdit (t := 3) y j ![y₂]) : x = y := by
  rcases hx_pat with ⟨hx0, hx1, hx2, rfl⟩
  rcases hy_pat with ⟨hy0, hy1, hy2, rfl⟩
  rcases eq_or_ne i j with rfl | hne
  · exact eq_of_burstEdit_three_one_same_idx hi (hx0.trans hy0.symm) (hx1.trans hy1.symm)
      (hx2.trans hy2.symm) hburst
  · rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact absurd (p111_0_zero_lt_contradiction hx hy (by omega) hj ⟨hx0, hx1, hx2⟩
        ⟨hy0, hy1, hy2⟩ hburst) False.elim
    · rcases Nat.eq_zero_or_pos j with rfl | hj0
      · exact absurd (p111_0_zero_lt_contradiction hy hx hi0 hi ⟨hy0, hy1, hy2⟩
          ⟨hx0, hx1, hx2⟩ hburst.symm) False.elim
      · obtain ⟨a', b', c', d', hcx, hcy, hburst'⟩ :=
          compWord_burst_reduction hx hy hi0 hj0 hi hj hburst
        have hcomp := c31Code_corrects_p000_1 hcx hcy hi hj
          ⟨by simp only [compWord, hx0]; decide, by simp only [compWord, hx1]; decide,
           by simp only [compWord, hx2]; decide, rfl⟩
          ⟨by simp only [compWord, hy0]; decide, by simp only [compWord, hy1]; decide,
           by simp only [compWord, hy2]; decide, rfl⟩
          hburst'
        ext k; exact add_right_cancel (congrFun hcomp k)

private lemma p101_0_zero_lt_contradiction {n : ℕ} {a : ZMod (4 * n)} {b c : ZMod 4} {d : ZMod 5}
    {x y : Fin n → ZMod 2} (hx : x ∈ c31Code n a b c d) (hy : y ∈ c31Code n a b c d)
    {j : ℕ} (hj0 : 0 < j) (hj : j + 3 ≤ n)
    (hx_pat : x ⟨0, by omega⟩ = 1 ∧ x ⟨1, by omega⟩ = 0 ∧ x ⟨2, by omega⟩ = 1)
    (hy_pat : y ⟨j, by omega⟩ = 1 ∧ y ⟨j + 1, by omega⟩ = 0 ∧ y ⟨j + 2, by omega⟩ = 1)
    (hburst : burstEdit (t := 3) x 0 ![0] = burstEdit (t := 3) y j ![0]) : False := by
  rw [mem_c31Code_iff] at hx hy
  have hrs := hx.1.trans hy.1.symm
  have hodd := hx.2.1.trans hy.2.1.symm
  have heven := hx.2.2.1.trans hy.2.2.1.symm
  have hrc := hx.2.2.2.trans hy.2.2.2.symm
  rcases hx_pat with ⟨hx0, hx1, hx2⟩
  rcases hy_pat with ⟨hy0, hy1, hy2⟩
  obtain ⟨hpref, hyi, hmid, hxj2, hsuf⟩ := burstEdit_three_one_splice x y hj0 hj hburst
  obtain ⟨_, hij2⟩ := even_sub_of_splice_of_pattern x y hj0 hj hodd heven hpref hmid hsuf
    (by decide : (1 : ZMod 2) ≠ 0) hx0 hx2 hyi
  have hn5 : 5 ≤ n := by omega
  have hrs0 := rsyn_sub_zmod_eq_zero hrs
  have hsub := runSyndrome_prependZero_sub_eq x y hij2 hj hpref hmid hsuf
  simp only [Nat.zero_add, tsub_zero] at hsub
  have hb_lo : (prependZeroRunIdx x 4 : ℤ) ≤ (prependZeroRunIdx x (j + 2) : ℤ) :=
    Int.ofNat_le.mpr (prependZeroRunIdx_monotone x (by omega) (by omega))
  have hb_hi : (prependZeroRunIdx x (j + 2) : ℤ) ≤
      (prependZeroRunIdx x 4 : ℤ) + ((j - 2 : ℕ) : ℤ) := by
    have h := prependZeroRunIdx_sub_le x (a := 4) (b := j + 2) (by omega) (by omega)
    rw [show j + 2 - 4 = j - 2 by omega] at h; exact_mod_cast h
  have hmid_sub := prependZeroRunIdx_mid_sub_eq x y hj hmid j (by omega) le_rfl
  simp only [Nat.zero_add] at hmid_sub
  have hxi3 : x ⟨3, by omega⟩ = y ⟨1, by omega⟩ := hmid 1 le_rfl (by omega)
  have hxj1 : x ⟨j + 1, by omega⟩ = y ⟨j - 1, by omega⟩ :=
    (congrArg x (Fin.ext (by dsimp; omega))).trans (hmid (j - 1) (by omega) (by omega))
  have hrx_13 : (prependZeroRunIdx x 1 : ℤ) = 1 ∧ (prependZeroRunIdx x 2 : ℤ) = 2 ∧
      (prependZeroRunIdx x 3 : ℤ) = 3 := by
    have h1 := rx_step_at x (k := 0) (m := 1) rfl (by omega)
    have h2 := rx_step_at x (k := 1) (m := 2) rfl (by omega)
    have h3 := rx_step_at x (k := 2) (m := 3) rfl (by omega)
    rw [prependZeroRunIdx_zero, prependZeroBit_zero, hx0, ite_01_z] at h1
    rw [prependZeroBit_succ x (k := 0) (by omega), hx0, hx1, ite_10_z] at h2
    rw [prependZeroBit_succ x (k := 1) (by omega), hx1, hx2, ite_01_z] at h3
    exact ⟨by omega, by omega, by omega⟩
  have hrx_4 : (prependZeroRunIdx x 4 : ℤ) = 4 - ((x ⟨3, by omega⟩).val : ℤ) := by
    have h := rx_step_at x (k := 3) (m := 4) rfl (by omega)
    rw [prependZeroBit_succ x (k := 2) (by omega), hx2, ite_1eq_z] at h; omega
  have hry_1 : (prependZeroRunIdx y 1 : ℤ) = 0 := by
    have h := rx_step_at y (k := 0) (m := 1) rfl (by omega)
    rw [prependZeroRunIdx_zero, prependZeroBit_zero, hyi, ite_eq_self_z] at h; omega
  have hry_2 : (prependZeroRunIdx y 2 : ℤ) = ((x ⟨3, by omega⟩).val : ℤ) := by
    have h := rx_step_at y (k := 1) (m := 2) rfl (by omega)
    rw [prependZeroBit_succ y (k := 0) (by omega), hyi, ← hxi3, ite_0eq_z] at h; omega
  have hry_13 : (prependZeroRunIdx y (j + 1) : ℤ) =
      (prependZeroRunIdx y j : ℤ) + (1 - ((y ⟨j - 1, by omega⟩).val : ℤ)) ∧
      (prependZeroRunIdx y (j + 2) : ℤ) = (prependZeroRunIdx y (j + 1) : ℤ) + 1 ∧
      (prependZeroRunIdx y (j + 3) : ℤ) = (prependZeroRunIdx y (j + 1) : ℤ) + 2 := by
    have h1 := rx_step_at y (k := j) (m := j + 1) (by omega) (by omega)
    have h2 := rx_step_at y (k := j + 1) (m := j + 2) (by omega) (by omega)
    have h3 := rx_step_at y (k := j + 2) (m := j + 3) (by omega) (by omega)
    rw [prependZeroBit_of_pos y (by omega) (by omega), hy0, ite_eq1_z] at h1
    rw [prependZeroBit_succ y (k := j) (by omega), hy0, hy1, ite_10_z] at h2
    rw [prependZeroBit_succ y (k := j + 1) (by omega), hy1, hy2, ite_01_z] at h3
    exact ⟨h1, by omega, by omega⟩
  have hrx_j3 : (prependZeroRunIdx x (j + 3) : ℤ) =
      (prependZeroRunIdx x (j + 2) : ℤ) + ((y ⟨j - 1, by omega⟩).val : ℤ) := by
    have h := rx_step_at x (k := j + 2) (m := j + 3) (by omega) (by omega)
    rw [prependZeroBit_succ x (k := j + 1) (by omega), hxj1, hxj2, ite_eq0_z] at h; exact h
  set z := burstEdit (t := 3) x 0 ![0]
  have hz_x : burstEdit (t := 3) x 0 ![0] = z := rfl
  have hz_y : burstEdit (t := 3) y j ![0] = z := hburst.symm
  have hrx0 := runCount_sub_zero_z (by omega) x 0
  rw [hz_x, hx0, hx1, hx2, ite_10_z, ite_01_z, ite_1eq_z, ite_0eq_z] at hrx0
  have hrcx_bounds : 0 ≤ ((List.ofFn x).runCount : ℤ) - ((List.ofFn z).runCount : ℤ) ∧
      ((List.ofFn x).runCount : ℤ) - ((List.ofFn z).runCount : ℤ) ≤ 4 := by
    have := ZMod.val_lt (x ⟨3, by omega⟩); omega
  have hrcy_bounds : 0 ≤ ((List.ofFn y).runCount : ℤ) - ((List.ofFn z).runCount : ℤ) ∧
      ((List.ofFn y).runCount : ℤ) - ((List.ofFn z).runCount : ℤ) ≤ 4 := by
    rcases eq_or_lt_of_le hj with hje | hjl
    · have h := runCount_sub_end_z y (by omega) hje 0
      rw [hz_y, hy0, hy1, hy2, ite_eq1_z, ite_10_z, ite_01_z, ite_eq0_z] at h
      have := ZMod.val_lt (y ⟨j - 1, by omega⟩); omega
    · have h := runCount_sub_mid_z y (by omega) hjl 0
      rw [hz_y, hy0, hy1, hy2, ite_eq1_z, ite_10_z, ite_01_z, ite_1eq_z, ite_eq0_z,
        ite_0eq_z] at h
      have := ZMod.val_lt (y ⟨j - 1, by omega⟩)
      have := ZMod.val_lt (y ⟨j + 3, hjl⟩); omega
  have hrc_eq := runCount_sub_eq_of_abs_lt_five z hrc (by rw [abs_lt]; omega)
  set b_val : ℤ := (prependZeroRunIdx x (j + 2) : ℤ)
  rcases eq_or_lt_of_le hj with hje | hjl
  · have hry_e := runCount_sub_end_z y (by omega) hje 0
    rw [hz_y, hy0, hy1, hy2, ite_eq1_z, ite_10_z, ite_01_z, ite_eq0_z] at hry_e
    have hnot : ¬ j + 3 < n := by omega
    simp only [hnot, ↓reduceIte, mul_zero, add_zero] at hsub
    have hxy3 : ((y ⟨j - 1, by omega⟩).val : ℤ) = ((x ⟨3, by omega⟩).val : ℤ) := by omega
    rcases zmod2_val_cases (x ⟨3, by omega⟩) with hx3 | hx3
    · have hmd : (prependZeroRunIdx x 4 : ℤ) - (prependZeroRunIdx y 2 : ℤ) = 4 := by omega
      rw [hmd] at hsub hmid_sub
      have hdiff : (runSyndrome (prependZero x) : ℤ) - (runSyndrome (prependZero y) : ℤ) =
          4 * (n : ℤ) - 2 * b_val - 4 := by
        have : ((j - 1 : ℕ) : ℤ) = (n : ℤ) - 4 := by omega
        rw [this] at hsub; omega
      rw [hdiff] at hrs0
      exact intCast_zmod_ne_zero_of_pos_lt (m := 4 * n) (by omega) (by push_cast; omega) hrs0
    · have hmd : (prependZeroRunIdx x 4 : ℤ) - (prependZeroRunIdx y 2 : ℤ) = 2 := by omega
      rw [hmd] at hsub hmid_sub
      have hdiff : (runSyndrome (prependZero x) : ℤ) - (runSyndrome (prependZero y) : ℤ) =
          2 * (n : ℤ) - 2 * b_val + 2 := by
        have : ((j - 1 : ℕ) : ℤ) = (n : ℤ) - 4 := by omega
        rw [this] at hsub; omega
      rw [hdiff] at hrs0
      exact intCast_zmod_ne_zero_of_pos_lt (m := 4 * n) (by omega) (by push_cast; omega) hrs0
  · have hry_m := runCount_sub_mid_z y (by omega) hjl 0
    rw [hz_y, hy0, hy1, hy2, ite_eq1_z, ite_10_z, ite_01_z, ite_1eq_z, ite_eq0_z,
      ite_0eq_z] at hry_m
    omega

/-- Symmetric lemma (`main.tex:725, 890`): `c31Code n a b c d` corrects any `(3, 1)`-burst error
of the form `101 → 0`. -/
theorem c31Code_corrects_p101_0 {n : ℕ} {a : ZMod (4 * n)} {b c : ZMod 4} {d : ZMod 5}
    {x y : Fin n → ZMod 2} (hx : x ∈ c31Code n a b c d) (hy : y ∈ c31Code n a b c d)
    {i j : ℕ} (hi : i + 3 ≤ n) (hj : j + 3 ≤ n) {y₁ y₂ : ZMod 2}
    (hx_pat : x ⟨i, by omega⟩ = 1 ∧ x ⟨i + 1, by omega⟩ = 0 ∧ x ⟨i + 2, by omega⟩ = 1 ∧
      y₁ = 0)
    (hy_pat : y ⟨j, by omega⟩ = 1 ∧ y ⟨j + 1, by omega⟩ = 0 ∧ y ⟨j + 2, by omega⟩ = 1 ∧
      y₂ = 0)
    (hburst : burstEdit (t := 3) x i ![y₁] = burstEdit (t := 3) y j ![y₂]) : x = y := by
  rcases hx_pat with ⟨hx0, hx1, hx2, rfl⟩
  rcases hy_pat with ⟨hy0, hy1, hy2, rfl⟩
  rcases eq_or_ne i j with rfl | hne
  · exact eq_of_burstEdit_three_one_same_idx hi (hx0.trans hy0.symm) (hx1.trans hy1.symm)
      (hx2.trans hy2.symm) hburst
  · rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact absurd (p101_0_zero_lt_contradiction hx hy (by omega) hj ⟨hx0, hx1, hx2⟩
        ⟨hy0, hy1, hy2⟩ hburst) False.elim
    · rcases Nat.eq_zero_or_pos j with rfl | hj0
      · exact absurd (p101_0_zero_lt_contradiction hy hx hi0 hi ⟨hy0, hy1, hy2⟩
          ⟨hx0, hx1, hx2⟩ hburst.symm) False.elim
      · obtain ⟨a', b', c', d', hcx, hcy, hburst'⟩ :=
          compWord_burst_reduction hx hy hi0 hj0 hi hj hburst
        have hcomp := c31Code_corrects_p010_1 hcx hcy hi hj
          ⟨by simp only [compWord, hx0]; decide, by simp only [compWord, hx1]; decide,
           by simp only [compWord, hx2]; decide, rfl⟩
          ⟨by simp only [compWord, hy0]; decide, by simp only [compWord, hy1]; decide,
           by simp only [compWord, hy2]; decide, rfl⟩
          hburst'
        ext k; exact add_right_cancel (congrFun hcomp k)

/-! ### Theorem 7 (`main.tex:895-897`): `(3, 1)`-burst correction and redundancy bound -/

/-- `c31Code n a b c d` is a `(3, 1)`-burst correcting code for every block length `n`. -/
theorem c31Code_isBurstCorrecting (n : ℕ) (a : ZMod (4 * n)) (b c : ZMod 4) (d : ZMod 5) :
    IsBurstCorrecting (c31Code n a b c d : Set (Fin n → ZMod 2)) 3 1 := by
  rw [isBurstCorrecting_iff_unique]
  intro x hx y hy z hzx hzy
  rw [Finset.mem_coe] at hx hy
  rw [mem_burstBall_iff] at hzx hzy
  rcases hzx with ⟨i, hi, p₁, hpx⟩
  rcases hzy with ⟨j, hj, p₂, hpy⟩
  have hp1 : p₁ = ![p₁ 0] := by ext k; fin_cases k; rfl
  have hp2 : p₂ = ![p₂ 0] := by ext k; fin_cases k; rfl
  rw [hp1] at hpx; rw [hp2] at hpy
  have hburst : burstEdit (t := 3) x i ![p₁ 0] = burstEdit (t := 3) y j ![p₂ 0] :=
    hpx.trans hpy.symm
  have hkind := threeOneErrorKind_eq_of_burstEdit_eq hx hy hi hj hburst
  cases hkx : classifyThreeOneBurst
      (x ⟨i, by omega⟩) (x ⟨i + 1, by omega⟩) (x ⟨i + 2, by omega⟩) (p₁ 0) with
  | twoBurstDel =>
    have hky : classifyThreeOneBurst
        (y ⟨j, by omega⟩) (y ⟨j + 1, by omega⟩) (y ⟨j + 2, by omega⟩) (p₂ 0) = .twoBurstDel :=
      hkind.symm.trans hkx
    rw [classifyThreeOneBurst_twoBurstDel_iff] at hkx hky
    obtain ⟨k₁, hk₁, hdel₁⟩ := burstEdit_three_one_eq_twoBurstDelete x hi hkx
    obtain ⟨k₂, hk₂, hdel₂⟩ := burstEdit_three_one_eq_twoBurstDelete y hj hky
    have hdel : burstDeleteAt x 2 k₁ = burstDeleteAt y 2 k₂ := by
      ext r
      have hr := congrFun (hdel₁.symm.trans (hburst.trans hdel₂))
        ((finCongr (by omega : n - 3 + 1 = n - 2)).symm r)
      simpa using hr
    exact levenshteinTwoBurstCode_corrects_twoBurst (by omega : 2 ≤ n)
      (c31Code_subset_levenshteinTwoBurstCode hx)
      (c31Code_subset_levenshteinTwoBurstCode hy) hk₁ hk₂ hdel
  | p000_1 =>
    have hky : classifyThreeOneBurst
        (y ⟨j, by omega⟩) (y ⟨j + 1, by omega⟩) (y ⟨j + 2, by omega⟩) (p₂ 0) = .p000_1 :=
      hkind.symm.trans hkx
    rw [classifyThreeOneBurst_p000_1_iff] at hkx hky
    exact c31Code_corrects_p000_1 hx hy hi hj hkx hky hburst
  | p010_1 =>
    have hky : classifyThreeOneBurst
        (y ⟨j, by omega⟩) (y ⟨j + 1, by omega⟩) (y ⟨j + 2, by omega⟩) (p₂ 0) = .p010_1 :=
      hkind.symm.trans hkx
    rw [classifyThreeOneBurst_p010_1_iff] at hkx hky
    exact c31Code_corrects_p010_1 hx hy hi hj hkx hky hburst
  | p111_0 =>
    have hky : classifyThreeOneBurst
        (y ⟨j, by omega⟩) (y ⟨j + 1, by omega⟩) (y ⟨j + 2, by omega⟩) (p₂ 0) = .p111_0 :=
      hkind.symm.trans hkx
    rw [classifyThreeOneBurst_p111_0_iff] at hkx hky
    exact c31Code_corrects_p111_0 hx hy hi hj hkx hky hburst
  | p101_0 =>
    have hky : classifyThreeOneBurst
        (y ⟨j, by omega⟩) (y ⟨j + 1, by omega⟩) (y ⟨j + 2, by omega⟩) (p₂ 0) = .p101_0 :=
      hkind.symm.trans hkx
    rw [classifyThreeOneBurst_p101_0_iff] at hkx hky
    exact c31Code_corrects_p101_0 hx hy hi hj hkx hky hburst

/-- Theorem 7 (`main.tex:895-897`): for every `1 ≤ n`, there exist parameters
`a : ZMod (4 * n)`, `b c : ZMod 4`, and `d : ZMod 5` such that `c31Code n a b c d` is nonempty,
`(3, 1)`-burst correcting, and has redundancy strictly below `Real.logb 2 n + 9`. -/
theorem exists_c31Code_redundancy_lt {n : ℕ} (hn : 1 ≤ n) :
    ∃ (a : ZMod (4 * n)) (b c : ZMod 4) (d : ZMod 5),
      (c31Code n a b c d).Nonempty ∧
      IsBurstCorrecting (c31Code n a b c d : Set (Fin n → ZMod 2)) 3 1 ∧
      redundancy (c31Code n a b c d) < Real.logb 2 n + 9 := by
  have : NeZero (4 * n) := ⟨by omega⟩
  let f : (Fin n → ZMod 2) → ZMod (4 * n) × ZMod 4 × ZMod 4 × ZMod 5 := fun x ↦
    ((runSyndrome (prependZero x) : ZMod (4 * n)), (oddPosSum x : ZMod 4),
      (evenPosSum x : ZMod 4), ((List.ofFn x).runCount : ZMod 5))
  let t : Finset (ZMod (4 * n) × ZMod 4 × ZMod 4 × ZMod 5) := Finset.univ
  let bound : ℝ := (2 : ℝ) ^ ((n : ℝ) - (Real.logb 2 n + 9))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hbound_pos : 0 < bound := by positivity
  have hcard_t : (t.card : ℝ) = 320 * (n : ℝ) := by
    simp only [t, Finset.card_univ, Fintype.card_prod, ZMod.card, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hlt_pow : 320 * (n : ℝ) < (2 : ℝ) ^ (Real.logb 2 (n : ℝ) + 9) := by
    have hlog := Real.rpow_logb (b := 2) (by norm_num) (by norm_num) hn_pos
    have h2_9 : (2 : ℝ) ^ (Real.logb 2 (n : ℝ) + 9) = 512 * (n : ℝ) := by
      rw [Real.rpow_add (by norm_num), hlog]; norm_num; ring
    rw [h2_9]; linarith
  have hmul_lt : (t.card : ℝ) * bound < ((Finset.univ : Finset (Fin n → ZMod 2)).card : ℝ) := by
    have hpow_eq : (2 : ℝ) ^ (Real.logb 2 (n : ℝ) + 9) * bound = (2 : ℝ) ^ (n : ℕ) := by
      dsimp only [bound]
      rw [← Real.rpow_add (by norm_num),
        show (Real.logb 2 (n : ℝ) + 9) + ((n : ℝ) - (Real.logb 2 (n : ℝ) + 9)) = (n : ℝ) by ring,
        Real.rpow_natCast]
    calc (t.card : ℝ) * bound < (2 : ℝ) ^ (Real.logb 2 (n : ℝ) + 9) * bound := by
          rw [hcard_t]; exact mul_lt_mul_of_pos_right hlt_pow hbound_pos
      _ = (2 : ℝ) ^ (n : ℕ) := hpow_eq
      _ = ((Finset.univ : Finset (Fin n → ZMod 2)).card : ℝ) := by simp [ZMod.card]
  have hlt_sum :
      t.card • bound < ∑ _ ∈ (Finset.univ : Finset (Fin n → ZMod 2)), (1 : ℝ) := by
    simpa [nsmul_eq_mul] using hmul_lt
  obtain ⟨⟨a, b, c, d⟩, _, hfib⟩ := Finset.exists_lt_sum_fiber_of_maps_to_of_nsmul_lt_sum
    (fun _ _ ↦ Finset.mem_univ _) hlt_sum
  have hfilt : (Finset.univ.filter fun x ↦ f x = (a, b, c, d)) = c31Code n a b c d := by
    ext x; rw [Finset.mem_filter, c31Code_def, Finset.mem_filter]; simp [f, Prod.ext_iff]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, hfilt] at hfib
  have hpos_card : 0 < (c31Code n a b c d).card := by
    by_contra h0; have heq0 : (c31Code n a b c d).card = 0 := by omega
    rw [heq0, Nat.cast_zero] at hfib; linarith
  exact ⟨a, b, c, d, Finset.card_pos.mp hpos_card, c31Code_isBurstCorrecting n a b c d,
    (redundancy_lt_iff_lt_card hpos_card (Real.logb 2 n + 9)).mpr hfib⟩

/-! ### Non-vacuity witness at `n = 8` -/

private lemma ofFn_prependZero_eight (x : Fin 8 → ZMod 2) :
    List.ofFn (prependZero x) = [0, x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7] := by
  refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
  simp only [List.length_ofFn] at hk₁
  rw [List.getElem_ofFn, prependZero_def]
  interval_cases k <;> rfl

private lemma ofFn_eight (x : Fin 8 → ZMod 2) :
    List.ofFn x = [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7] := by
  refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
  simp only [List.length_ofFn] at hk₁
  rw [List.getElem_ofFn]
  interval_cases k <;> rfl

/-- Concrete non-vacuity witness at `n = 8`: `c31Code 8 22 0 2 0` contains two distinct
codewords `![0, 1, 0, 1, 0, 0, 0, 0]` and `![1, 1, 1, 0, 1, 0, 1, 1]` whose `(3, 1)`-burst
error balls are disjoint. -/
theorem c31Code_witness :
    let x : Fin 8 → ZMod 2 := ![0, 1, 0, 1, 0, 0, 0, 0]
    let y : Fin 8 → ZMod 2 := ![1, 1, 1, 0, 1, 0, 1, 1]
    x ∈ c31Code 8 22 0 2 0 ∧ y ∈ c31Code 8 22 0 2 0 ∧ x ≠ y ∧
      IsBurstCorrecting (c31Code 8 22 0 2 0 : Set (Fin 8 → ZMod 2)) 3 1 ∧
      Disjoint (burstBall x 3 1) (burstBall y 3 1) := by
  intro x y
  have hx : x ∈ c31Code 8 22 0 2 0 := by
    rw [mem_c31Code_iff, runSyndrome_def, runSyndromeList_def, ofFn_prependZero_eight,
      oddPosSum_def, evenPosSum_def, Fin.sum_univ_eight, ofFn_eight]
    simp only [runIndexList_cons_cons, runIndexList_singleton]
    decide
  have hy : y ∈ c31Code 8 22 0 2 0 := by
    rw [mem_c31Code_iff, runSyndrome_def, runSyndromeList_def, ofFn_prependZero_eight,
      oddPosSum_def, evenPosSum_def, Fin.sum_univ_eight, ofFn_eight]
    simp only [runIndexList_cons_cons, runIndexList_singleton]
    decide
  have hne : x ≠ y := fun h ↦ by have h0 := congrFun h 0; revert h0; decide
  have hcorr := c31Code_isBurstCorrecting 8 22 0 2 0
  exact ⟨hx, hy, hne, hcorr,
    (isBurstCorrecting_def _ 3 1).mp hcorr x (Finset.mem_coe.mpr hx) y
      (Finset.mem_coe.mpr hy) hne⟩

end Papers.arxiv_2201_10259
