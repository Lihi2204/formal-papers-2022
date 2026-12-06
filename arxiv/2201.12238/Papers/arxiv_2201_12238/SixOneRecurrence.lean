module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Wang, Ziyang Lu, Zhaojun Lan, Gennian
   Ge, Yiwei Zhang, "Coding schemes for locally balanced constraints", arXiv:2201.12238 (v1),
   https://arxiv.org/abs/2201.12238. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_12238.SixOnePrefixLemmas

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Linear Recurrence for $(6, 1)$-Locally Balanced Binary Words

This module completes the proof of the order-$12$ linear recurrence relation for binary
$(6, 1)$-locally balanced words from Wang, Lu, Lan, Ge, and Zhang (`arXiv:2201.12238v1`) under
standard Lean axioms, together with a $5$-bit sliding-window dynamic program establishing exact
counts up to length $17$ and the exact equivalence characterizing all lengths where the recurrence
holds.

## Main declarations

- `Papers.arxiv_2201_12238.sixOneCount_recurrence`,
  `Papers.arxiv_2201_12238.sixOneCount_recurrence_nat`:
  the order-$12$ linear recurrence relation for `f_n = |Σ^n(6, 1)|` valid for all `n ≥ 6`.
- `Papers.arxiv_2201_12238.sixOneDPStep`, `Papers.arxiv_2201_12238.sixOneDP`,
  `Papers.arxiv_2201_12238.sixOneCount_add_five`:
  $5$-bit sliding-window dynamic program proving `sixOneCount (k + 5) = (sixOneDP k).sum` for
  all `k : ℕ`.
- `Papers.arxiv_2201_12238.sixOneCount_recurrence_iff`,
  `Papers.arxiv_2201_12238.sixOneCount_eq_prefix_three_iff`,
  `Papers.arxiv_2201_12238.sixOneCount_eq_prefix_four_iff`,
  `Papers.arxiv_2201_12238.prefixBalancedCount_one_one_zero_iff`,
  `Papers.arxiv_2201_12238.prefixBalancedCount_zero_zero_one_iff`,
  `Papers.arxiv_2201_12238.prefixBalancedCount_zero_four_iff`,
  `Papers.arxiv_2201_12238.prefixBalancedCount_one_four_iff`,
  `Papers.arxiv_2201_12238.sixOneCount_recurrence_diff_iff`:
  exact length characterizations across all `n : ℕ` for the order-$12$ recurrence
  (`6 ≤ n ∨ n = 3 ∨ n = 4`) and for each of the auxiliary identities from Lemmas 2–5
  (with counterexamples at all failing small lengths).

## Source correspondence

Corresponds to the main recurrence theorem (Theorem 2, lines 314–317 and
lines 369–395) of Section V in
`Coding-for-locally-balanced-ISIT.tex`.

## Formalization Notes

Theorem 2 in Section V is stated without a lower bound on `n`. While the
deduction holds for every `n ≥ 6` (and the numerical identity also holds at `n = 3` and `n = 4`),
the order-$12$ recurrence fails at `n = 0` (`1662 ≠ 1661`), `n = 1` (`2974 ≠ 2970`), `n = 2`
(`5326 ≠ 5322`), and `n = 5` (`30604 ≠ 30606`).
-/

public section

namespace Papers.arxiv_2201_12238

section MainLinearRecurrence

private lemma prefixBalancedWords_subset_prefix {m p : ℕ} (z : Fin p → ZMod 2) (b : ZMod 2) :
    prefixBalancedWords m (p + 1) (Fin.snoc z b) ⊆ prefixBalancedWords m p z := by
  intro x hx
  rw [mem_prefixBalancedWords, hasWordPrefix_iff] at hx ⊢
  rcases hx with ⟨hlb, hle, hslice⟩
  refine ⟨hlb, Nat.le_of_succ_le hle, ?_⟩
  ext i
  have hi := congr_fun hslice i.castSucc
  simpa [Coding.wordSlice_apply, Fin.snoc_castSucc] using hi

private lemma prefixBalancedCount_split_bit (m p : ℕ) (hp : p + 1 ≤ m) (z : Fin p → ZMod 2) :
    prefixBalancedCount m p z =
      prefixBalancedCount m (p + 1) (Fin.snoc z 0) +
        prefixBalancedCount m (p + 1) (Fin.snoc z 1) := by
  have hdisj : Disjoint (prefixBalancedWords m (p + 1) (Fin.snoc z 0))
      (prefixBalancedWords m (p + 1) (Fin.snoc z 1)) := by
    rw [Finset.disjoint_left]
    intro x hx0 hx1
    rw [mem_prefixBalancedWords, hasWordPrefix_iff_of_le hp] at hx0 hx1
    have h0 := congr_fun hx0.2 (Fin.last p)
    have h1 := congr_fun hx1.2 (Fin.last p)
    simp only [Fin.snoc_last] at h0 h1
    rw [h0] at h1
    exact absurd h1 (by decide)
  rw [prefixBalancedCount_def, prefixBalancedCount_def, prefixBalancedCount_def,
    ← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext x
  rw [Finset.mem_union]
  constructor
  · intro hx
    rw [mem_prefixBalancedWords, hasWordPrefix_iff_of_le (by omega : p ≤ m)] at hx
    rcases Coding.zmod_two_eq_zero_or_one (x ⟨p, by omega⟩) with hp0 | hp1
    · left
      rw [mem_prefixBalancedWords, hasWordPrefix_iff_of_le hp]
      refine ⟨hx.1, ?_⟩
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa [Coding.wordSlice_apply, Fin.snoc_last] using hp0
      · have hj := congr_fun hx.2 j
        simpa [Coding.wordSlice_apply, Fin.snoc_castSucc] using hj
    · right
      rw [mem_prefixBalancedWords, hasWordPrefix_iff_of_le hp]
      refine ⟨hx.1, ?_⟩
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa [Coding.wordSlice_apply, Fin.snoc_last] using hp1
      · have hj := congr_fun hx.2 j
        simpa [Coding.wordSlice_apply, Fin.snoc_castSucc] using hj
  · rintro (hx | hx)
    · exact prefixBalancedWords_subset_prefix z 0 hx
    · exact prefixBalancedWords_subset_prefix z 1 hx

private lemma prefixBalancedCount_zero_eq_sixOneCount (m : ℕ) :
    prefixBalancedCount m 0 Fin.elim0 = sixOneCount m := by
  rw [prefixBalancedCount_def, sixOneCount_def]
  congr 1
  ext x
  simp only [mem_prefixBalancedWords, Coding.mem_locallyBalancedWords,
    hasWordPrefix_iff_of_le (Nat.zero_le m), and_iff_left_iff_imp]
  intro _
  ext i
  exact Fin.elim0 i

private lemma prefixBalancedCount_four_le_one (n : ℕ) :
    prefixBalancedCount n 4 ![0, 1, 1, 1] ≤ prefixBalancedCount n 1 ![0] ∧
      prefixBalancedCount n 4 ![1, 0, 0, 0] ≤ prefixBalancedCount n 1 ![1] := by
  by_cases hn4 : 4 ≤ n
  · refine ⟨Finset.card_le_card fun x hx ↦ ?_, Finset.card_le_card fun x hx ↦ ?_⟩
    · rw [mem_prefixBalancedWords, hasWordPrefix_iff_of_le hn4] at hx
      rw [mem_prefixBalancedWords, hasWordPrefix_iff_of_le (by omega : 1 ≤ n)]
      refine ⟨hx.1, ?_⟩
      ext i; fin_cases i
      simpa [Coding.wordSlice_apply] using congr_fun hx.2 0
    · rw [mem_prefixBalancedWords, hasWordPrefix_iff_of_le hn4] at hx
      rw [mem_prefixBalancedWords, hasWordPrefix_iff_of_le (by omega : 1 ≤ n)]
      refine ⟨hx.1, ?_⟩
      ext i; fin_cases i
      simpa [Coding.wordSlice_apply] using congr_fun hx.2 0
  · have h0 : prefixBalancedWords n 4 ![0, 1, 1, 1] = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rw [mem_prefixBalancedWords, hasWordPrefix_iff] at hx
      rcases hx with ⟨_, h, _⟩
      omega
    have h1 : prefixBalancedWords n 4 ![1, 0, 0, 0] = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rw [mem_prefixBalancedWords, hasWordPrefix_iff] at hx
      rcases hx with ⟨_, h, _⟩
      omega
    simp [prefixBalancedCount_def, h0, h1]

private lemma snoc_elim0 (b : ZMod 2) : Fin.snoc (Fin.elim0 : Fin 0 → ZMod 2) b = ![b] := by
  ext i; fin_cases i; rfl

private lemma snoc_one_vec (a b : ZMod 2) : Fin.snoc ![a] b = ![a, b] := by
  ext i; fin_cases i <;> rfl

private lemma snoc_two_vec (a b c : ZMod 2) : Fin.snoc ![a, b] c = ![a, b, c] := by
  ext i; fin_cases i <;> rfl

/-- Order-`12` linear recurrence for `f_n = |Σ^n(6, 1)|`, valid for all `n ≥ 6`:
`f_{n+12} = f_{n+11} + f_{n+10} + f_{n+9} - f_{n+6} - f_{n+4} - f_{n+3} + f_n`. -/
theorem sixOneCount_recurrence {n : ℕ} (hn : 6 ≤ n) :
    (sixOneCount (n + 12) : ℤ) =
      sixOneCount (n + 11) + sixOneCount (n + 10) + sixOneCount (n + 9) -
        sixOneCount (n + 6) - sixOneCount (n + 4) - sixOneCount (n + 3) + sixOneCount n := by
  have hL1_n := sixOneCount_eq_prefix_four hn
  have hL2_0 : prefixBalancedCount (n + 6) 3 ![1, 1, 0] =
      prefixBalancedCount (n + 4) 1 ![0] - prefixBalancedCount (n + 4) 4 ![0, 1, 1, 1] :=
    prefixBalancedCount_one_one_zero (n := n + 4) (by omega)
  have hL2_1 : prefixBalancedCount (n + 6) 3 ![0, 0, 1] =
      prefixBalancedCount (n + 4) 1 ![1] - prefixBalancedCount (n + 4) 4 ![1, 0, 0, 0] :=
    prefixBalancedCount_zero_zero_one (n := n + 4) (by omega)
  have hL1_3 : sixOneCount (n + 3) =
      prefixBalancedCount (n + 6) 3 ![0, 0, 0] + prefixBalancedCount (n + 6) 3 ![1, 1, 1] :=
    sixOneCount_eq_prefix_three (n := n + 3) (by omega)
  have hL1_6 : sixOneCount (n + 6) =
      prefixBalancedCount (n + 9) 3 ![0, 0, 0] + prefixBalancedCount (n + 9) 3 ![1, 1, 1] :=
    sixOneCount_eq_prefix_three (n := n + 6) (by omega)
  have hL3_0 : prefixBalancedCount (n + 10) 4 ![0, 0, 0, 0] =
      prefixBalancedCount (n + 6) 2 ![1, 1] :=
    prefixBalancedCount_zero_four (n := n + 6) (by omega)
  have hL3_1 : prefixBalancedCount (n + 10) 4 ![1, 1, 1, 1] =
      prefixBalancedCount (n + 6) 2 ![0, 0] :=
    prefixBalancedCount_one_four (n := n + 6) (by omega)
  have hL4 : (sixOneCount (n + 12) : ℤ) - sixOneCount (n + 11) -
      sixOneCount (n + 10) - sixOneCount (n + 9) =
      -(prefixBalancedCount (n + 10) 4 ![0, 0, 0, 0] : ℤ) -
        prefixBalancedCount (n + 10) 4 ![1, 1, 1, 1] -
        prefixBalancedCount (n + 9) 3 ![0, 0, 0] -
        prefixBalancedCount (n + 9) 3 ![1, 1, 1] :=
    sixOneCount_recurrence_diff (n := n + 9) (by omega)
  have hsplit_4 : sixOneCount (n + 4) =
      prefixBalancedCount (n + 4) 1 ![0] + prefixBalancedCount (n + 4) 1 ![1] := by
    have h := prefixBalancedCount_split_bit (n + 4) 0 (by omega) Fin.elim0
    rwa [prefixBalancedCount_zero_eq_sixOneCount, snoc_elim0, snoc_elim0] at h
  have hsplit_6 : sixOneCount (n + 6) =
      prefixBalancedCount (n + 6) 1 ![0] + prefixBalancedCount (n + 6) 1 ![1] := by
    have h := prefixBalancedCount_split_bit (n + 6) 0 (by omega) Fin.elim0
    rwa [prefixBalancedCount_zero_eq_sixOneCount, snoc_elim0, snoc_elim0] at h
  have hsplit_6_0 : prefixBalancedCount (n + 6) 1 ![0] =
      prefixBalancedCount (n + 6) 2 ![0, 0] + prefixBalancedCount (n + 6) 2 ![0, 1] := by
    have h := prefixBalancedCount_split_bit (n + 6) 1 (by omega) ![0]
    rwa [snoc_one_vec, snoc_one_vec] at h
  have hsplit_6_1 : prefixBalancedCount (n + 6) 1 ![1] =
      prefixBalancedCount (n + 6) 2 ![1, 0] + prefixBalancedCount (n + 6) 2 ![1, 1] := by
    have h := prefixBalancedCount_split_bit (n + 6) 1 (by omega) ![1]
    rwa [snoc_one_vec, snoc_one_vec] at h
  have hsplit_6_00 : prefixBalancedCount (n + 6) 2 ![0, 0] =
      prefixBalancedCount (n + 6) 3 ![0, 0, 0] + prefixBalancedCount (n + 6) 3 ![0, 0, 1] := by
    have h := prefixBalancedCount_split_bit (n + 6) 2 (by omega) ![0, 0]
    rwa [snoc_two_vec, snoc_two_vec] at h
  have hsplit_6_11 : prefixBalancedCount (n + 6) 2 ![1, 1] =
      prefixBalancedCount (n + 6) 3 ![1, 1, 0] + prefixBalancedCount (n + 6) 3 ![1, 1, 1] := by
    have h := prefixBalancedCount_split_bit (n + 6) 2 (by omega) ![1, 1]
    rwa [snoc_two_vec, snoc_two_vec] at h
  have hle4 := prefixBalancedCount_four_le_one (n + 4)
  zify [hle4.1, hle4.2] at hL1_n hL2_0 hL2_1 hL1_3 hL1_6 hL3_0 hL3_1
  zify at hsplit_4 hsplit_6 hsplit_6_0 hsplit_6_1 hsplit_6_00 hsplit_6_11
  omega

/-- Pure natural-number form of `sixOneCount_recurrence` for all `n ≥ 6`. -/
theorem sixOneCount_recurrence_nat {n : ℕ} (hn : 6 ≤ n) :
    sixOneCount (n + 12) + sixOneCount (n + 6) + sixOneCount (n + 4) + sixOneCount (n + 3) =
      sixOneCount (n + 11) + sixOneCount (n + 10) + sixOneCount (n + 9) + sixOneCount n := by
  have h := sixOneCount_recurrence hn
  omega

end MainLinearRecurrence

section FiveBitDynamicProgram

/-- Big-endian 5-bit encoding `Fin 5 → ZMod 2` into `0 ..< 32`. -/
def bitsToNat5 (u : Fin 5 → ZMod 2) : ℕ :=
  (u 0).val * 16 + (u 1).val * 8 + (u 2).val * 4 + (u 3).val * 2 + (u 4).val

/-- Big-endian 5-bit decoding from `0 ..< 32` into `Fin 5 → ZMod 2`. -/
def natToBits5 (σ : ℕ) : Fin 5 → ZMod 2 :=
  ![((σ / 16 % 2 : ℕ) : ZMod 2), ((σ / 8 % 2 : ℕ) : ZMod 2),
    ((σ / 4 % 2 : ℕ) : ZMod 2), ((σ / 2 % 2 : ℕ) : ZMod 2), ((σ % 2 : ℕ) : ZMod 2)]

/-- Hamming weight of the 5-bit integer encoding `σ < 32`. -/
def popcount5 (σ : ℕ) : ℕ :=
  (σ / 16) % 2 + (σ / 8) % 2 + (σ / 4) % 2 + (σ / 2) % 2 + σ % 2

/-- Local-balance window transition check for prepending bit `b ∈ {0, 1}` to 5-bit prefix `σ`. -/
def sixOneStepOk (σ b : ℕ) : Bool :=
  let w := popcount5 σ + b
  2 ≤ w && w ≤ 4

/-- One `5`-bit sliding-window DP transition step over a `32`-element count list. -/
def sixOneDPStep (v : List ℕ) : List ℕ :=
  (List.range 32).map fun τ ↦
    let b := τ / 16
    let s0 := 2 * (τ % 16)
    let s1 := s0 + 1
    (if sixOneStepOk s0 b then v.getD s0 0 else 0) +
      (if sixOneStepOk s1 b then v.getD s1 0 else 0)

/-- `k`-step `5`-bit sliding-window DP state vector counting `(6, 1)`-locally balanced words of
length `5 + k` grouped by their `5`-bit prefix. -/
def sixOneDP : ℕ → List ℕ
  | 0 => List.replicate 32 1
  | k + 1 => sixOneDPStep (sixOneDP k)

private lemma bitsToNat5_lt (u : Fin 5 → ZMod 2) : bitsToNat5 u < 32 := by
  have h0 := Coding.zmod_two_val_le_one (u 0)
  have h1 := Coding.zmod_two_val_le_one (u 1)
  have h2 := Coding.zmod_two_val_le_one (u 2)
  have h3 := Coding.zmod_two_val_le_one (u 3)
  have h4 := Coding.zmod_two_val_le_one (u 4)
  dsimp only [bitsToNat5]
  omega

private lemma natToBits5_bitsToNat5 (u : Fin 5 → ZMod 2) : natToBits5 (bitsToNat5 u) = u := by
  revert u
  decide

private lemma bitsToNat5_natToBits5 (σ : Fin 32) : bitsToNat5 (natToBits5 σ.1) = σ.1 := by
  revert σ
  decide

private lemma cons_five_window_prop (u : Fin 5 → ZMod 2) (b : ZMod 2) :
    (2 ≤ hammingNorm (Fin.cons b u : Fin 6 → ZMod 2) ∧
        hammingNorm (Fin.cons b u : Fin 6 → ZMod 2) ≤ 4 ↔
      sixOneStepOk (bitsToNat5 u) b.val = true) ∧
    bitsToNat5 (fun i : Fin 5 ↦
      (Fin.cons b u : Fin 6 → ZMod 2) i.castSucc) =
      b.val * 16 + bitsToNat5 u / 2 := by
  revert u b
  decide

private lemma isLocallyBalanced_six_one_cons_iff {n : ℕ} (hn : 5 ≤ n) (b : ZMod 2)
    (x : Fin n → ZMod 2) :
    Coding.IsLocallyBalanced 6 1 (Fin.cons b x) ↔
      Coding.IsLocallyBalanced 6 1 x ∧
        sixOneStepOk (bitsToNat5 (Coding.wordSlice x 0 5 (by omega))) b.val = true := by
  rw [Coding.isLocallyBalanced_six_one_iff, Coding.isLocallyBalanced_six_one_iff]
  have hwin := (cons_five_window_prop (Coding.wordSlice x 0 5 (by omega)) b).1
  have hslice0 : Coding.wordSlice (Fin.cons b x) 0 6 (by omega) =
      Fin.cons b (Coding.wordSlice x 0 5 (by omega)) := by
    ext i
    refine Fin.cases rfl (fun j ↦ ?_) i
    rfl
  constructor
  · intro h
    refine ⟨fun i hi ↦ ?_, hwin.mp ?_⟩
    · have hs := h (i + 1) (by omega)
      have hsub : Coding.wordSlice (Fin.cons b x) (i + 1) 6 (by omega) =
          Coding.wordSlice x i 6 hi := by
        ext j
        rw [Coding.wordSlice_apply, Coding.wordSlice_apply]
        have hidx : (⟨i + 1 + j.1, by omega⟩ : Fin (n + 1)) =
            Fin.succ ⟨i + j.1, by omega⟩ := Fin.ext (by simp; omega)
        rw [hidx, Fin.cons_succ]
      rwa [hsub] at hs
    · have h0 := h 0 (by omega)
      rwa [hslice0] at h0
  · rintro ⟨hx, hok⟩ i hi
    cases i with
    | zero => rw [hslice0]; exact hwin.mpr hok
      | succ i' =>
          have hi' : i' + 6 ≤ n := by omega
          have hsub : Coding.wordSlice (Fin.cons b x) (i' + 1) 6 hi =
              Coding.wordSlice x i' 6 hi' := by
            ext j
            rw [Coding.wordSlice_apply, Coding.wordSlice_apply]
            have hidx : (⟨i' + 1 + j.1, by omega⟩ : Fin (n + 1)) =
                Fin.succ ⟨i' + j.1, by omega⟩ := Fin.ext (by simp; omega)
            rw [hidx, Fin.cons_succ]
          rw [hsub]
          exact hx i' hi'

private def prefix32Words (k σ : ℕ) : Finset (Fin (k + 5) → ZMod 2) :=
  (Coding.locallyBalancedWords (k + 5) 6 1).filter
    fun x ↦ bitsToNat5 (Coding.wordSlice x 0 5 (by omega)) = σ

private lemma sixOneDP_length (k : ℕ) : (sixOneDP k).length = 32 := by
  induction k with
  | zero => simp [sixOneDP]
  | succ k _ => simp [sixOneDP, sixOneDPStep]

private lemma list_getD_map {α β : Type*} (l : List α) (f : α → β) (i : ℕ) (d : β)
    (hi : i < l.length) :
    (l.map f).getD i d = f l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
      cases i with
      | zero => rfl
      | succ i' =>
          simp only [List.map_cons, List.getD_cons_succ, List.getElem_cons_succ]
          exact ih i' (by simpa using hi)

private lemma list_getD_replicate {α : Type*} (n : ℕ) (a d : α) (i : ℕ) (hi : i < n) :
    (List.replicate n a).getD i d = a := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
      cases i with
      | zero => rfl
      | succ i' =>
          simp only [List.replicate_succ, List.getD_cons_succ]
          exact ih i' (by omega)

private lemma sixOneDP_getD (k σ : ℕ) (hσ : σ < 32) :
    (sixOneDP k).getD σ 0 = (prefix32Words k σ).card := by
  induction k generalizing σ with
  | zero =>
      rw [sixOneDP, list_getD_replicate 32 1 0 σ hσ]
      symm
      rw [Finset.card_eq_one]
      refine ⟨natToBits5 σ, ?_⟩
      ext x
      simp only [prefix32Words, Finset.mem_filter, Coding.mem_locallyBalancedWords,
        Finset.mem_singleton]
      have hlb : Coding.IsLocallyBalanced 6 1 x := Coding.isLocallyBalanced_of_lt (by omega) x
      have hs : Coding.wordSlice x 0 5 (by omega) = x := by
        ext j
        simp [Coding.wordSlice_apply]
      rw [hs]
      constructor
      · rintro ⟨_, hx⟩
        rw [← hx, natToBits5_bitsToNat5]
      · rintro rfl
        exact ⟨hlb, bitsToNat5_natToBits5 ⟨σ, hσ⟩⟩
  | succ k ih =>
      rw [sixOneDP, sixOneDPStep, list_getD_map _ _ _ _ (by simpa using hσ)]
      have hrange : (List.range 32)[σ]'(by simpa using hσ) = σ := List.getElem_range _
      rw [hrange]
      dsimp only
      set b : ℕ := σ / 16
      set q : ℕ := σ % 16
      set s0 : ℕ := 2 * q
      set s1 : ℕ := s0 + 1
      have hs0_lt : s0 < 32 := by omega
      have hs1_lt : s1 < 32 := by omega
      have hb_lt : b < 2 := by omega
      rw [ih s0 hs0_lt, ih s1 hs1_lt]
      set T0 : Finset (Fin (k + 5) → ZMod 2) := if sixOneStepOk s0 b then prefix32Words k s0 else ∅
      set T1 : Finset (Fin (k + 5) → ZMod 2) := if sixOneStepOk s1 b then prefix32Words k s1 else ∅
      have hdisj : Disjoint T0 T1 := by
        rw [Finset.disjoint_left]
        intro x hx0 hx1
        dsimp only [T0, T1] at hx0 hx1
        split_ifs at hx0 hx1 with ok0 ok1
        · simp only [prefix32Words, Finset.mem_filter] at hx0 hx1
          omega
        all_goals exact False.elim (Finset.notMem_empty _ (by assumption))
      have hcard_union : (T0 ∪ T1).card =
          (if sixOneStepOk s0 b then (prefix32Words k s0).card else 0) +
            (if sixOneStepOk s1 b then (prefix32Words k s1).card else 0) := by
        rw [Finset.card_union_of_disjoint hdisj]
        congr 1 <;> [ (dsimp only [T0]; split_ifs <;> simp); (dsimp only [T1]; split_ifs <;> simp) ]
      rw [← hcard_union]
      symm
      have hlen : k + 1 + 5 = (k + 5) + 1 := by omega
      refine Finset.card_bij
        (fun (y : Fin (k + 1 + 5) → ZMod 2) _ ↦ Fin.tail (y ∘ Fin.cast hlen.symm)) ?_ ?_ ?_
      · intro y hy
        simp only [prefix32Words, Finset.mem_filter, Coding.mem_locallyBalancedWords] at hy
        rcases hy with ⟨hlb, hbits⟩
        set y' : Fin ((k + 5) + 1) → ZMod 2 := y ∘ Fin.cast hlen.symm
        have hlb' : Coding.IsLocallyBalanced 6 1 y' := by
          rw [Coding.isLocallyBalanced_six_one_iff] at hlb ⊢
          intro i hi
          have hslice : Coding.wordSlice y' i 6 hi = Coding.wordSlice y i 6 (by omega) := by
            ext j; rfl
          rw [hslice]
          exact hlb i (by omega)
        have hbits' : bitsToNat5 (Coding.wordSlice y' 0 5 (by omega)) = σ := hbits
        have hy_eq : Fin.cons (y' 0) (Fin.tail y') = y' := Fin.cons_self_tail y'
        rw [← hy_eq, isLocallyBalanced_six_one_cons_iff (by omega)] at hlb'
        have hstep := (cons_five_window_prop
          (Coding.wordSlice (Fin.tail y') 0 5 (by omega)) (y' 0)).2
        have hslice_eq : (fun i : Fin 5 ↦ (Fin.cons (y' 0)
            (Coding.wordSlice (Fin.tail y') 0 5 (by omega)) : Fin 6 → ZMod 2) i.castSucc) =
            Coding.wordSlice y' 0 5 (by omega) := by
          ext i
          refine Fin.cases rfl (fun j ↦ rfl) i
        rw [hslice_eq, hbits'] at hstep
        have hy0_eq : (y' 0).val = b := by
          have hdiv := congr_arg (· / 16) hstep
          have hlt16 : bitsToNat5 (Coding.wordSlice (Fin.tail y') 0 5 (by omega)) / 2 < 16 := by
            have := bitsToNat5_lt (Coding.wordSlice (Fin.tail y') 0 5 (by omega))
            omega
          omega
        have hdiv2 : bitsToNat5 (Coding.wordSlice (Fin.tail y') 0 5 (by omega)) / 2 = q := by
          omega
        rw [hy0_eq] at hlb'
        rw [Finset.mem_union]
        by_cases hpar : bitsToNat5 (Coding.wordSlice (Fin.tail y') 0 5 (by omega)) % 2 = 0
        · left
          have hs0_eq : bitsToNat5 (Coding.wordSlice (Fin.tail y') 0 5 (by omega)) = s0 := by
            omega
          dsimp only [T0]
          have hok0 : sixOneStepOk s0 b = true := by simpa [hs0_eq] using hlb'.2
          rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hok0)]
          simp only [prefix32Words, Finset.mem_filter, Coding.mem_locallyBalancedWords]
          exact ⟨hlb'.1, hs0_eq⟩
        · right
          have hs1_eq : bitsToNat5 (Coding.wordSlice (Fin.tail y') 0 5 (by omega)) = s1 := by
            omega
          dsimp only [T1]
          have hok1 : sixOneStepOk s1 b = true := by simpa [hs1_eq] using hlb'.2
          rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hok1)]
          simp only [prefix32Words, Finset.mem_filter, Coding.mem_locallyBalancedWords]
          exact ⟨hlb'.1, hs1_eq⟩
      · intro y₁ hy₁ y₂ hy₂ htail
        simp only [prefix32Words, Finset.mem_filter, Coding.mem_locallyBalancedWords] at hy₁ hy₂
        have hy0 : ∀ y : Fin (k + 1 + 5) → ZMod 2,
            bitsToNat5 (Coding.wordSlice y 0 5 (by omega)) = σ → y 0 = (b : ZMod 2) := by
          intro y hyb
          have hb_val : (y 0).val = b := by
            have hdef : bitsToNat5 (Coding.wordSlice y 0 5 (by omega)) =
                (y 0).val * 16 + (y ⟨1, by omega⟩).val * 8 + (y ⟨2, by omega⟩).val * 4 +
                  (y ⟨3, by omega⟩).val * 2 + (y ⟨4, by omega⟩).val :=
              rfl
            have h1 := Coding.zmod_two_val_le_one (y ⟨1, by omega⟩)
            have h2 := Coding.zmod_two_val_le_one (y ⟨2, by omega⟩)
            have h3 := Coding.zmod_two_val_le_one (y ⟨3, by omega⟩)
            have h4 := Coding.zmod_two_val_le_one (y ⟨4, by omega⟩)
            omega
          rw [← hb_val, ZMod.natCast_zmod_val]
        have h0eq : y₁ 0 = y₂ 0 := (hy0 y₁ hy₁.2).trans (hy0 y₂ hy₂.2).symm
        ext i
        rcases i with ⟨_ | j, hi⟩
        · exact h0eq
        · exact congr_fun htail ⟨j, by omega⟩
      · intro x hx
        have hx_case : (sixOneStepOk s0 b = true ∧ x ∈ prefix32Words k s0) ∨
            (sixOneStepOk s1 b = true ∧ x ∈ prefix32Words k s1) := by
          rw [Finset.mem_union] at hx
          rcases hx with hx | hx
          · left
            dsimp only [T0] at hx
            split_ifs at hx with h
            · exact ⟨h, hx⟩
            · exact False.elim (Finset.notMem_empty _ hx)
          · right
            dsimp only [T1] at hx
            split_ifs at hx with h
            · exact ⟨h, hx⟩
            · exact False.elim (Finset.notMem_empty _ hx)
        have bval : ((b : ZMod 2)).val = b := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hb_lt]
        set y' : Fin ((k + 5) + 1) → ZMod 2 := Fin.cons (b : ZMod 2) x
        refine ⟨y' ∘ Fin.cast hlen, ?_, ?_⟩
        · simp only [prefix32Words, Finset.mem_filter, Coding.mem_locallyBalancedWords]
          have hstep := (cons_five_window_prop
            (Coding.wordSlice x 0 5 (by omega)) (b : ZMod 2)).2
          have hslice_eq : (fun i : Fin 5 ↦ (Fin.cons (b : ZMod 2)
              (Coding.wordSlice x 0 5 (by omega)) : Fin 6 → ZMod 2) i.castSucc) =
              Coding.wordSlice (y' ∘ Fin.cast hlen) 0 5 (by omega) := by
            ext i; refine Fin.cases rfl (fun j ↦ rfl) i
          have hlb_cast : Coding.IsLocallyBalanced 6 1 (y' ∘ Fin.cast hlen) ↔
              Coding.IsLocallyBalanced 6 1 y' := by
            rw [Coding.isLocallyBalanced_six_one_iff, Coding.isLocallyBalanced_six_one_iff]
            constructor
            · intro h i hi
              have hs : Coding.wordSlice y' i 6 hi =
                  Coding.wordSlice (y' ∘ Fin.cast hlen) i 6 (by omega) := by ext j; rfl
              rw [hs]; exact h i (by omega)
            · intro h i hi
              have hs : Coding.wordSlice (y' ∘ Fin.cast hlen) i 6 hi =
                  Coding.wordSlice y' i 6 (by omega) := by ext j; rfl
              rw [hs]; exact h i (by omega)
          rcases hx_case with ⟨hok, hmem⟩ | ⟨hok, hmem⟩
          · simp only [prefix32Words, Finset.mem_filter, Coding.mem_locallyBalancedWords] at hmem
            refine ⟨hlb_cast.mpr ((isLocallyBalanced_six_one_cons_iff (by omega)
              (b : ZMod 2) x).mpr ⟨hmem.1, by simpa [bval, hmem.2] using hok⟩), ?_⟩
            rw [← hslice_eq, hstep, bval, hmem.2]
            omega
          · simp only [prefix32Words, Finset.mem_filter, Coding.mem_locallyBalancedWords] at hmem
            refine ⟨hlb_cast.mpr ((isLocallyBalanced_six_one_cons_iff (by omega)
              (b : ZMod 2) x).mpr ⟨hmem.1, by simpa [bval, hmem.2] using hok⟩), ?_⟩
            rw [← hslice_eq, hstep, bval, hmem.2]
            omega
        · ext j
          rfl

private lemma list_sum_eq_sum_range_getD (l : List ℕ) :
    l.sum = ∑ i ∈ Finset.range l.length, l.getD i 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
      rw [List.sum_cons, List.length_cons, Finset.sum_range_succ', add_comm, ih]
      rfl

/-- Exact evaluation of `sixOneCount (k + 5)` via the `5`-bit sliding-window DP sum for all
`k : ℕ`. -/
theorem sixOneCount_add_five (k : ℕ) : sixOneCount (k + 5) = (sixOneDP k).sum := by
  rw [list_sum_eq_sum_range_getD, sixOneDP_length]
  let m : ℕ := 32
  have hm : m = 32 := rfl
  change sixOneCount (k + 5) = ∑ σ ∈ Finset.range m, (sixOneDP k).getD σ 0
  have hcongr : ∑ σ ∈ Finset.range m, (sixOneDP k).getD σ 0 =
      ∑ σ ∈ Finset.range m, (prefix32Words k σ).card := by
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    exact sixOneDP_getD k σ (hm ▸ Finset.mem_range.mp hσ)
  rw [hcongr]
  have hdisj : Set.PairwiseDisjoint (Finset.range m : Set ℕ) (prefix32Words k) := by
    intro a _ b _ hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hxa hxb
    simp only [prefix32Words, Finset.mem_filter] at hxa hxb
    exact hab (hxa.2.symm.trans hxb.2)
  rw [← Finset.card_biUnion hdisj, sixOneCount_def]
  refine congr_arg Finset.card (Finset.ext fun x ↦ ?_)
  rw [Finset.mem_biUnion]
  constructor
  · intro hx
    exact ⟨bitsToNat5 (Coding.wordSlice x 0 5 (by omega)),
      Finset.mem_range.mpr (hm.symm ▸ bitsToNat5_lt _),
      Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
  · rintro ⟨σ, _, hx⟩
    exact (Finset.mem_filter.mp hx).1

private lemma sixOneCount_eq_two_pow_of_lt {n : ℕ} (hn : n < 6) :
    sixOneCount n = 2 ^ n := by
  have huniv : Coding.locallyBalancedWords n 6 1 = Finset.univ := by
    ext x
    simp [Coding.isLocallyBalanced_of_lt hn x]
  rw [sixOneCount_def, huniv]
  simp

private lemma sixOneDP_step_list :
    sixOneDP 0 = [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
      1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ∧
    sixOneDP 1 = [0, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 1,
      1, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 1, 2, 1, 1, 0] := by
  decide

private lemma sixOneDP_eval_table :
    (sixOneDP 0).sum = 32 ∧ (sixOneDP 1).sum = 50 ∧ (sixOneDP 2).sum = 90 ∧
      (sixOneDP 3).sum = 162 ∧ (sixOneDP 4).sum = 290 ∧ (sixOneDP 5).sum = 518 ∧
      (sixOneDP 6).sum = 926 ∧ (sixOneDP 7).sum = 1662 ∧ (sixOneDP 8).sum = 2974 ∧
      (sixOneDP 9).sum = 5326 ∧ (sixOneDP 10).sum = 9540 ∧ (sixOneDP 11).sum = 17086 ∧
      (sixOneDP 12).sum = 30604 := by
  have h1 : sixOneDP 1 = [0, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 1,
      1, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 1, 2, 1, 1, 0] := sixOneDP_step_list.2
  have h2 : sixOneDP 2 = [0, 2, 2, 4, 2, 4, 4, 3, 2, 4, 4, 3, 4, 3, 3, 1,
      1, 3, 3, 4, 3, 4, 4, 2, 3, 4, 4, 2, 4, 2, 2, 0] := by rw [sixOneDP, h1]; decide
  have h3 : sixOneDP 3 = [0, 4, 4, 7, 4, 7, 7, 4, 3, 7, 7, 6, 7, 6, 6, 2,
      2, 6, 6, 7, 6, 7, 7, 3, 4, 7, 7, 4, 7, 4, 4, 0] := by rw [sixOneDP, h2]; decide
  have h4 : sixOneDP 4 = [0, 7, 7, 11, 7, 13, 13, 8, 6, 13, 13, 10, 11, 11, 11, 4,
      4, 11, 11, 11, 10, 13, 13, 6, 8, 13, 13, 7, 11, 7, 7, 0] := by
    rw [sixOneDP, h3]; decide
  have h5 : sixOneDP 5 = [0, 11, 13, 21, 13, 23, 22, 15, 11, 22, 23, 19, 21, 20, 18, 7,
      7, 18, 20, 21, 19, 23, 22, 11, 15, 22, 23, 13, 21, 13, 11, 0] := by
    rw [sixOneDP, h4]; decide
  have h6 : sixOneDP 6 = [0, 21, 23, 37, 22, 42, 41, 25, 18, 41, 42, 33, 37, 36, 34, 11,
      11, 34, 36, 37, 33, 42, 41, 18, 25, 41, 42, 22, 37, 23, 21, 0] := by
    rw [sixOneDP, h5]; decide
  have h7 : sixOneDP 7 = [0, 37, 42, 66, 41, 75, 73, 45, 34, 73, 75, 59, 66, 64, 60, 21,
      21, 60, 64, 66, 59, 75, 73, 34, 45, 73, 75, 41, 66, 42, 37, 0] := by
    rw [sixOneDP, h6]; decide
  have h8 : sixOneDP 8 = [0, 66, 75, 118, 73, 134, 130, 81, 60, 130, 134, 107, 118, 116,
      108, 37, 37, 108, 116, 118, 107, 134, 130, 60, 81, 130, 134, 73, 118, 75, 66, 0] := by
    rw [sixOneDP, h7]; decide
  have h9 : sixOneDP 9 = [0, 118, 134, 211, 130, 241, 234, 145, 108, 234, 241, 190, 211,
      207, 193, 66, 66, 193, 207, 211, 190, 241, 234, 108, 145, 234, 241, 130, 211, 134,
      118, 0] := by
    rw [sixOneDP, h8]; decide
  have h10 : sixOneDP 10 = [0, 211, 241, 379, 234, 431, 418, 259, 193, 418, 431, 342,
      379, 371, 345, 118, 118, 345, 371, 379, 342, 431, 418, 193, 259, 418, 431, 234, 379,
      241, 211, 0] := by
    rw [sixOneDP, h9]; decide
  have h11 : sixOneDP 11 = [0, 379, 431, 677, 418, 773, 750, 463, 345, 750, 773, 611,
      677, 665, 620, 211, 211, 620, 665, 677, 611, 773, 750, 345, 463, 750, 773, 418, 677,
      431, 379, 0] := by
    rw [sixOneDP, h10]; decide
  have h12 : sixOneDP 12 = [0, 677, 773, 1213, 750, 1384, 1342, 831, 620, 1342, 1384,
      1095, 1213, 1191, 1108, 379, 379, 1108, 1191, 1213, 1095, 1384, 1342, 620, 831, 1342,
      1384, 750, 1213, 773, 677, 0] := by
    rw [sixOneDP, h11]; decide
  rw [sixOneDP_step_list.1, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
  decide

private lemma sixOneCount_values_le_seventeen :
    sixOneCount 0 = 1 ∧ sixOneCount 1 = 2 ∧ sixOneCount 2 = 4 ∧ sixOneCount 3 = 8 ∧
      sixOneCount 4 = 16 ∧ sixOneCount 5 = 32 ∧ sixOneCount 6 = 50 ∧ sixOneCount 7 = 90 ∧
      sixOneCount 8 = 162 ∧ sixOneCount 9 = 290 ∧ sixOneCount 10 = 518 ∧
      sixOneCount 11 = 926 ∧ sixOneCount 12 = 1662 ∧ sixOneCount 13 = 2974 ∧
      sixOneCount 14 = 5326 ∧ sixOneCount 15 = 9540 ∧ sixOneCount 16 = 17086 ∧
      sixOneCount 17 = 30604 := by
  rcases sixOneDP_eval_table with ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12⟩
  refine ⟨by rw [sixOneCount_eq_two_pow_of_lt (by decide)]; rfl,
    by rw [sixOneCount_eq_two_pow_of_lt (by decide)]; rfl,
    by rw [sixOneCount_eq_two_pow_of_lt (by decide)]; rfl,
    by rw [sixOneCount_eq_two_pow_of_lt (by decide)]; rfl,
    by rw [sixOneCount_eq_two_pow_of_lt (by decide)]; rfl,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (sixOneCount_add_five 0).trans d0
  · exact (sixOneCount_add_five 1).trans d1
  · exact (sixOneCount_add_five 2).trans d2
  · exact (sixOneCount_add_five 3).trans d3
  · exact (sixOneCount_add_five 4).trans d4
  · exact (sixOneCount_add_five 5).trans d5
  · exact (sixOneCount_add_five 6).trans d6
  · exact (sixOneCount_add_five 7).trans d7
  · exact (sixOneCount_add_five 8).trans d8
  · exact (sixOneCount_add_five 9).trans d9
  · exact (sixOneCount_add_five 10).trans d10
  · exact (sixOneCount_add_five 11).trans d11
  · exact (sixOneCount_add_five 12).trans d12

/-- Exact validity of the order-`12` linear recurrence at `n = 3` (`9540 = 9540`). -/
theorem sixOneCount_recurrence_at_three :
    (sixOneCount 15 : ℤ) =
      sixOneCount 14 + sixOneCount 13 + sixOneCount 12 -
        sixOneCount 9 - sixOneCount 7 - sixOneCount 6 + sixOneCount 3 := by
  have h := sixOneCount_values_le_seventeen
  omega

/-- Exact validity of the order-`12` linear recurrence at `n = 4` (`17086 = 17086`). -/
theorem sixOneCount_recurrence_at_four :
    (sixOneCount 16 : ℤ) =
      sixOneCount 15 + sixOneCount 14 + sixOneCount 13 -
        sixOneCount 10 - sixOneCount 8 - sixOneCount 7 + sixOneCount 4 := by
  have h := sixOneCount_values_le_seventeen
  omega

/-- Counterexample at `n = 0` for the order-`12` recurrence (`1662 ≠ 1661`). -/
theorem sixOneCount_recurrence_ne_zero :
    (sixOneCount 12 : ℤ) ≠
      sixOneCount 11 + sixOneCount 10 + sixOneCount 9 -
        sixOneCount 6 - sixOneCount 4 - sixOneCount 3 + sixOneCount 0 := by
  have h := sixOneCount_values_le_seventeen
  omega

/-- Counterexample at `n = 1` for the order-`12` recurrence (`2974 ≠ 2970`). -/
theorem sixOneCount_recurrence_ne_one :
    (sixOneCount 13 : ℤ) ≠
      sixOneCount 12 + sixOneCount 11 + sixOneCount 10 -
        sixOneCount 7 - sixOneCount 5 - sixOneCount 4 + sixOneCount 1 := by
  have h := sixOneCount_values_le_seventeen
  omega

/-- Counterexample at `n = 2` for the order-`12` recurrence (`5326 ≠ 5322`). -/
theorem sixOneCount_recurrence_ne_two :
    (sixOneCount 14 : ℤ) ≠
      sixOneCount 13 + sixOneCount 12 + sixOneCount 11 -
        sixOneCount 8 - sixOneCount 6 - sixOneCount 5 + sixOneCount 2 := by
  have h := sixOneCount_values_le_seventeen
  omega

/-- Counterexample at `n = 5` for the order-`12` recurrence (`30604 ≠ 30606`). -/
theorem sixOneCount_recurrence_ne_five :
    (sixOneCount 17 : ℤ) ≠
      sixOneCount 16 + sixOneCount 15 + sixOneCount 14 -
        sixOneCount 11 - sixOneCount 9 - sixOneCount 8 + sixOneCount 5 := by
  have h := sixOneCount_values_le_seventeen
  omega

/-- Exact characterization of the lengths `n` satisfying the order-`12` linear recurrence for
`sixOneCount`: it holds if and only if `6 ≤ n ∨ n = 3 ∨ n = 4`. -/
theorem sixOneCount_recurrence_iff (n : ℕ) :
    ((sixOneCount (n + 12) : ℤ) =
      sixOneCount (n + 11) + sixOneCount (n + 10) + sixOneCount (n + 9) -
        sixOneCount (n + 6) - sixOneCount (n + 4) - sixOneCount (n + 3) + sixOneCount n) ↔
      6 ≤ n ∨ n = 3 ∨ n = 4 := by
  constructor
  · intro heq
    by_contra hnot
    have hlt : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 5 := by omega
    rcases hlt with rfl | rfl | rfl | rfl
    · exact sixOneCount_recurrence_ne_zero heq
    · exact sixOneCount_recurrence_ne_one heq
    · exact sixOneCount_recurrence_ne_two heq
    · exact sixOneCount_recurrence_ne_five heq
  · rintro (hn | rfl | rfl)
    · exact sixOneCount_recurrence hn
    · exact sixOneCount_recurrence_at_three
    · exact sixOneCount_recurrence_at_four

/-- Exact characterization of the lengths `n` satisfying the first prefix-extension identity
(Lemma 2): `f_n = f_{n+3}(000) + f_{n+3}(111)` holds if and only if `6 ≤ n ∨ n = 3 ∨ n = 4`. -/
theorem sixOneCount_eq_prefix_three_iff (n : ℕ) :
    (sixOneCount n = prefixBalancedCount (n + 3) 3 ![0, 0, 0] +
      prefixBalancedCount (n + 3) 3 ![1, 1, 1]) ↔ 6 ≤ n ∨ n = 3 ∨ n = 4 := by
  constructor
  · intro heq
    by_contra hnot
    have hlt : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 5 := by omega
    rcases hlt with rfl | rfl | rfl | rfl
    · exact sixOneCount_ne_prefix_three_zero heq
    · exact sixOneCount_ne_prefix_three_one heq
    · exact sixOneCount_ne_prefix_three_two heq
    · exact sixOneCount_ne_prefix_three_five heq
  · rintro (hn | rfl | rfl)
    · exact sixOneCount_eq_prefix_three hn
    · exact sixOneCount_eq_prefix_three_at_three
    · exact sixOneCount_eq_prefix_three_at_four

/-- Exact characterization of the lengths `n` satisfying the four-bit prefix-extension identity
(Lemma 2): `f_n = f_{n+4}(1000) + f_{n+4}(0111)` holds if and only if `6 ≤ n ∨ n = 3 ∨ n = 4`. -/
theorem sixOneCount_eq_prefix_four_iff (n : ℕ) :
    (sixOneCount n = prefixBalancedCount (n + 4) 4 ![1, 0, 0, 0] +
      prefixBalancedCount (n + 4) 4 ![0, 1, 1, 1]) ↔ 6 ≤ n ∨ n = 3 ∨ n = 4 := by
  constructor
  · intro heq
    by_contra hnot
    have hlt : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 5 := by omega
    rcases hlt with rfl | rfl | rfl | rfl
    · exact sixOneCount_ne_prefix_four_zero heq
    · exact sixOneCount_ne_prefix_four_one heq
    · exact sixOneCount_ne_prefix_four_two heq
    · exact sixOneCount_ne_prefix_four_five heq
  · rintro (hn | rfl | rfl)
    · exact sixOneCount_eq_prefix_four hn
    · exact sixOneCount_eq_prefix_four_at_three
    · exact sixOneCount_eq_prefix_four_at_four

/-- Exact characterization of the lengths `n` satisfying the second prefix-extension identity
(Lemma 3): `f_{n+2}(110) = f_n(0) - f_n(0111)` holds if and only if `n ≠ 5`. -/
theorem prefixBalancedCount_one_one_zero_iff (n : ℕ) :
    prefixBalancedCount (n + 2) 3 ![1, 1, 0] =
      prefixBalancedCount n 1 ![0] - prefixBalancedCount n 4 ![0, 1, 1, 1] ↔ n ≠ 5 := by
  constructor
  · intro heq h5
    subst h5
    exact prefixBalancedCount_one_one_zero_ne_five heq
  · intro hne
    by_cases hn6 : 6 ≤ n
    · exact prefixBalancedCount_one_one_zero hn6
    · have hlt : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
      rcases hlt with rfl | rfl | rfl | rfl | rfl
      · decide
      · decide
      · decide
      · decide
      · rw [show (4 + 2 : ℕ) = 3 + 3 by rfl,
          prefixBalancedCount_add_of_lt (by decide : 3 < 6)]
        decide

/-- Exact characterization of the lengths `n` satisfying the complementary second prefix-extension
identity (Lemma 3): `f_{n+2}(001) = f_n(1) - f_n(1000)` holds if and only if `n ≠ 5`. -/
theorem prefixBalancedCount_zero_zero_one_iff (n : ℕ) :
    prefixBalancedCount (n + 2) 3 ![0, 0, 1] =
      prefixBalancedCount n 1 ![1] - prefixBalancedCount n 4 ![1, 0, 0, 0] ↔ n ≠ 5 := by
  have hc1 : prefixBalancedCount (n + 2) 3 ![0, 0, 1] =
      prefixBalancedCount (n + 2) 3 ![1, 1, 0] := by
    rw [← prefixBalancedCount_complement (n + 2) 3 ![1, 1, 0]]
    congr 1; ext i; fin_cases i <;> decide
  have hc2 : prefixBalancedCount n 1 ![1] = prefixBalancedCount n 1 ![0] := by
    rw [← prefixBalancedCount_complement n 1 ![0]]
    congr 1; ext i; fin_cases i; decide
  have hc3 : prefixBalancedCount n 4 ![1, 0, 0, 0] =
      prefixBalancedCount n 4 ![0, 1, 1, 1] := by
    rw [← prefixBalancedCount_complement n 4 ![0, 1, 1, 1]]
    congr 1; ext i; fin_cases i <;> decide
  rw [hc1, hc2, hc3]
  exact prefixBalancedCount_one_one_zero_iff n

/-- Exact characterization of the lengths `n` satisfying the third prefix-extension identity
(Lemma 4): `f_{n+4}(0000) = f_n(11)` holds if and only if `6 ≤ n ∨ n = 2 ∨ n = 3 ∨ n = 4`. -/
theorem prefixBalancedCount_zero_four_iff (n : ℕ) :
    prefixBalancedCount (n + 4) 4 ![0, 0, 0, 0] = prefixBalancedCount n 2 ![1, 1] ↔
      6 ≤ n ∨ n = 2 ∨ n = 3 ∨ n = 4 := by
  constructor
  · intro heq
    by_contra hnot
    have hlt : n = 0 ∨ n = 1 ∨ n = 5 := by omega
    rcases hlt with rfl | rfl | rfl
    · exact prefixBalancedCount_zero_four_ne_zero heq
    · exact prefixBalancedCount_zero_four_ne_one heq
    · exact prefixBalancedCount_zero_four_ne_five heq
  · rintro (hn | rfl | rfl | rfl)
    · exact prefixBalancedCount_zero_four hn
    · rw [show (2 + 4 : ℕ) = 4 + 2 by rfl,
        prefixBalancedCount_add_of_lt (by decide : 2 < 6)]
      decide
    · rw [show (3 + 4 : ℕ) = 4 + 3 by rfl,
        prefixBalancedCount_add_of_lt (by decide : 3 < 6)]
      decide
    · rw [show (4 + 4 : ℕ) = 4 + 4 by rfl,
        prefixBalancedCount_add_of_lt (by decide : 4 < 6)]
      decide

/-- Exact characterization of the lengths `n` satisfying the complementary third prefix-extension
identity (Lemma 4): `f_{n+4}(1111) = f_n(00)` holds if and only if
`6 ≤ n ∨ n = 2 ∨ n = 3 ∨ n = 4`. -/
theorem prefixBalancedCount_one_four_iff (n : ℕ) :
    prefixBalancedCount (n + 4) 4 ![1, 1, 1, 1] = prefixBalancedCount n 2 ![0, 0] ↔
      6 ≤ n ∨ n = 2 ∨ n = 3 ∨ n = 4 := by
  have hc1 : prefixBalancedCount (n + 4) 4 ![1, 1, 1, 1] =
      prefixBalancedCount (n + 4) 4 ![0, 0, 0, 0] := by
    rw [← prefixBalancedCount_complement (n + 4) 4 ![0, 0, 0, 0]]
    congr 1; ext i; fin_cases i <;> decide
  have hc2 : prefixBalancedCount n 2 ![0, 0] = prefixBalancedCount n 2 ![1, 1] := by
    rw [← prefixBalancedCount_complement n 2 ![1, 1]]
    congr 1; ext i; fin_cases i <;> decide
  rw [hc1, hc2]
  exact prefixBalancedCount_zero_four_iff n

/-- Exact characterization of the lengths `n` satisfying the fourth prefix-extension identity
(Lemma 5): it holds if and only if `4 ≤ n`. -/
theorem sixOneCount_recurrence_diff_iff (n : ℕ) :
    ((sixOneCount (n + 3) : ℤ) - sixOneCount (n + 2) - sixOneCount (n + 1) - sixOneCount n =
      -(prefixBalancedCount (n + 1) 4 ![0, 0, 0, 0] : ℤ) -
        prefixBalancedCount (n + 1) 4 ![1, 1, 1, 1] -
        prefixBalancedCount n 3 ![0, 0, 0] -
        prefixBalancedCount n 3 ![1, 1, 1]) ↔ 4 ≤ n := by
  constructor
  · intro heq
    by_contra hnot
    have hlt : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases hlt with rfl | rfl | rfl | rfl
    · exact sixOneCount_recurrence_diff_ne_zero heq
    · exact sixOneCount_recurrence_diff_ne_one heq
    · exact sixOneCount_recurrence_diff_ne_two heq
    · exact sixOneCount_recurrence_diff_ne_three heq
  · intro hn
    exact sixOneCount_recurrence_diff hn

end FiveBitDynamicProgram

end Papers.arxiv_2201_12238
