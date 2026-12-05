module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rob Burns, "The appearance function for
   paper-folding words", arXiv:2210.14719 (v1, 2022-10-22), https://arxiv.org/abs/2210.14719.
   Original paper copyright (c) 2022 Rob Burns, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2210_14719.UpperBounds

/-!
# Small-Length Formulas for $S_f(n)$ and $A_f(n)$ ($1 \le n \le 6$)

This module formalizes the exact small-length formulas in Section 4 of Rob Burns, *The appearance
function for paper-folding words* (`arXiv:2210.14719v1`, dated `2022-10-22`):

1. **Finite decision engine (`1 ≤ n ≤ 6`)**: reduces `pfStartApp f n` for `1 ≤ n ≤ 6` to a finite
   boolean computation over the initial folding instructions `(f 0, ..., f 5)` using the global
   upper bound `6 * pfPhi n`.
2. **Exact closed-form formulas for `1 ≤ n ≤ 6`**: explicit expressions for `pfStartApp f n` and
   `pfApp f n` for `n ∈ {1, 2, 3, 4, 5, 6}` in terms of `f 0, ..., f 5`, including the
   `(f 0, f 1, f 2)` triple-set characterizations for `n = 2`, the coincidence `S_f(4) = S_f(3)`,
   and the exact coordinate dependencies on `(f 1, f 3, f 4)` for `n ∈ {3, 4}`,
   `(f 1, f 2, f 4, f 5)` for `n = 5`, and `(f 0, f 1, f 2, f 4, f 5)` for `n = 6`.

## Main declarations

* `Papers.«arxiv-2210.14719».pfStartApp_one`, `Papers.«arxiv-2210.14719».pfApp_one`,
  `Papers.«arxiv-2210.14719».pfStartApp_two`, `Papers.«arxiv-2210.14719».pfApp_two`,
  `Papers.«arxiv-2210.14719».pfStartApp_three`, `Papers.«arxiv-2210.14719».pfApp_three`,
  `Papers.«arxiv-2210.14719».pfStartApp_four`, `Papers.«arxiv-2210.14719».pfApp_four`,
  `Papers.«arxiv-2210.14719».pfStartApp_five`, `Papers.«arxiv-2210.14719».pfApp_five`,
  `Papers.«arxiv-2210.14719».pfStartApp_six`, `Papers.«arxiv-2210.14719».pfApp_six`.
* `Papers.«arxiv-2210.14719».pfStartApp_two_eq_four_iff`,
  `Papers.«arxiv-2210.14719».pfStartApp_two_eq_five_iff`,
  `Papers.«arxiv-2210.14719».pfStartApp_two_eq_six_iff`.
* `Papers.«arxiv-2210.14719».pfStartApp_four_eq_three`.
* `Papers.«arxiv-2210.14719».pfStartApp_three_congr`,
  `Papers.«arxiv-2210.14719».pfStartApp_four_congr`,
  `Papers.«arxiv-2210.14719».pfStartApp_five_congr`,
  `Papers.«arxiv-2210.14719».pfStartApp_six_congr`.

## Source correspondence

* Section 4 (`n = 1, 2` explicit characterizations): `Papers.«arxiv-2210.14719».pfStartApp_one`,
  `Papers.«arxiv-2210.14719».pfApp_one`, `Papers.«arxiv-2210.14719».pfStartApp_two`,
  `Papers.«arxiv-2210.14719».pfApp_two`, `Papers.«arxiv-2210.14719».pfStartApp_two_eq_four_iff`,
  `Papers.«arxiv-2210.14719».pfStartApp_two_eq_five_iff`,
  `Papers.«arxiv-2210.14719».pfStartApp_two_eq_six_iff`.
* Section 4 (`n = 3, 4, 5, 6` formulas and coordinate dependencies):
  `Papers.«arxiv-2210.14719».pfStartApp_three`, `Papers.«arxiv-2210.14719».pfApp_three`,
  `Papers.«arxiv-2210.14719».pfStartApp_four`, `Papers.«arxiv-2210.14719».pfStartApp_four_eq_three`,
  `Papers.«arxiv-2210.14719».pfApp_four`, `Papers.«arxiv-2210.14719».pfStartApp_three_congr`,
  `Papers.«arxiv-2210.14719».pfStartApp_four_congr`, `Papers.«arxiv-2210.14719».pfStartApp_five`,
  `Papers.«arxiv-2210.14719».pfApp_five`, `Papers.«arxiv-2210.14719».pfStartApp_five_congr`,
  `Papers.«arxiv-2210.14719».pfStartApp_six`, `Papers.«arxiv-2210.14719».pfApp_six`,
  `Papers.«arxiv-2210.14719».pfStartApp_six_congr`.
-/

public section

namespace Papers.arxiv_2210_14719

/-! ### 1. Finite Reduction Engine for Small Lengths `1 ≤ n ≤ 6` -/

section FiniteDecision

private inductive PFTag where
  | p0 | n0 | p1 | n1 | p2 | n2 | p3 | n3 | p4 | n4 | p5 | n5
  deriving DecidableEq

private def PFTag.s : PFTag → ℕ
  | .p0 | .n0 => 0
  | .p1 | .n1 => 1
  | .p2 | .n2 => 2
  | .p3 | .n3 => 3
  | .p4 | .n4 => 4
  | .p5 | .n5 => 5

private def PFTag.pos : PFTag → Bool
  | .p0 | .p1 | .p2 | .p3 | .p4 | .p5 => true
  | .n0 | .n1 | .n2 | .n3 | .n4 | .n5 => false

private def evalTag (b0 b1 b2 b3 b4 b5 : Bool) : PFTag → Bool
  | .p0 => b0 | .n0 => !b0
  | .p1 => b1 | .n1 => !b1
  | .p2 => b2 | .n2 => !b2
  | .p3 => b3 | .n3 => !b3
  | .p4 => b4 | .n4 => !b4
  | .p5 => b5 | .n5 => !b5

private def boolToSign (c : Bool) : ℤ := if c then 1 else -1

private lemma boolToSign_injective : Function.Injective boolToSign := by
  intro a b hab
  cases a <;> cases b <;> simp [boolToSign] at hab ⊢

private lemma boolToSign_not (c : Bool) : boolToSign (!c) = -boolToSign c := by
  cases c <;> simp [boolToSign]

private lemma boolToSign_decide_eq_one {x : ℤ} (hx : x = 1 ∨ x = -1) :
    boolToSign (decide (x = 1)) = x := by
  rcases hx with rfl | rfl <;> simp [boolToSign]

private lemma decide_eq_one_beq {x y : ℤ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    (decide (x = 1) == decide (y = 1)) = decide (x = y) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide

private lemma decide_eq_one_bne {x y : ℤ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    (decide (x = 1) != decide (y = 1)) = decide (x ≠ y) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide

private def tags53 : List PFTag :=
  [ .p0, .p1, .n0, .p2, .p0, .n1, .n0, .p3, .p0, .p1, .n0, .n2, .p0, .n1, .n0, .p4,
    .p0, .p1, .n0, .p2, .p0, .n1, .n0, .n3, .p0, .p1, .n0, .n2, .p0, .n1, .n0, .p5,
    .p0, .p1, .n0, .p2, .p0, .n1, .n0, .p3, .p0, .p1, .n0, .n2, .p0, .n1, .n0, .n4,
    .p0, .p1, .n0, .p2, .p0 ]

private def twoSplitAux : ℕ → ℕ → ℕ × ℕ
  | 0, k => (0, k)
  | fuel + 1, k =>
    if k % 2 = 0 then
      let p := twoSplitAux fuel (k / 2)
      (p.1 + 1, p.2)
    else (0, k)

private lemma twoSplitAux_spec :
    ∀ fuel k : ℕ, 1 ≤ k → k < 2 ^ fuel →
      k = 2 ^ (twoSplitAux fuel k).1 * (twoSplitAux fuel k).2 ∧
        Odd (twoSplitAux fuel k).2 ∧ (twoSplitAux fuel k).1 < fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro k hk1 hklt
    simp at hklt
    omega
  | succ fuel ih =>
    intro k hk1 hklt
    by_cases hmod : k % 2 = 0
    · have hk2_ge : 1 ≤ k / 2 := by omega
      have hk2_lt : k / 2 < 2 ^ fuel := by
        rw [pow_succ'] at hklt
        omega
      obtain ⟨heq, hodd, hlt⟩ := ih (k / 2) hk2_ge hk2_lt
      simp only [twoSplitAux, hmod, ↓reduceIte]
      refine ⟨?_, hodd, by omega⟩
      calc
        k = 2 * (k / 2) := by omega
        _ = 2 * (2 ^ (twoSplitAux fuel (k / 2)).1 * (twoSplitAux fuel (k / 2)).2) := by rw [← heq]
        _ = 2 ^ ((twoSplitAux fuel (k / 2)).1 + 1) * (twoSplitAux fuel (k / 2)).2 := by
          rw [pow_succ']; ring
    · simp only [twoSplitAux, hmod, ↓reduceIte]
      exact ⟨by simp, Nat.odd_iff.2 (by omega), Nat.succ_pos fuel⟩

private lemma tags53_length : tags53.length = 53 := by decide

private lemma tags53_spec :
    ∀ i : Fin 53,
      let t := tags53[i.1]'(by rw [tags53_length]; exact i.2)
      let p := twoSplitAux 6 (i.1 + 1)
      t.s = p.1 ∧ t.pos = decide (p.2 % 4 = 1) := by
  decide

private lemma paperfoldingSeq_eq_evalTag {f : ℕ → ℤ} (hf : ∀ s, f s = 1 ∨ f s = -1)
    {k : ℕ} (hk1 : 1 ≤ k) (hk53 : k ≤ 53) :
    paperfoldingSeq f k =
      boolToSign (evalTag (decide (f 0 = 1)) (decide (f 1 = 1)) (decide (f 2 = 1))
        (decide (f 3 = 1)) (decide (f 4 = 1)) (decide (f 5 = 1))
        (tags53[k - 1]'(by rw [tags53_length]; omega))) := by
  have hk64 : k < 2 ^ 6 := by omega
  obtain ⟨hk_eq, hodd, hs6⟩ := twoSplitAux_spec 6 k hk1 hk64
  set p := twoSplitAux 6 k
  have hi_spec := tags53_spec ⟨k - 1, by omega⟩
  have hk_sub : k - 1 + 1 = k := by omega
  simp only [hk_sub] at hi_spec
  obtain ⟨hs_eq, hpos_eq⟩ := hi_spec
  set t := tags53[k - 1]'(by rw [tags53_length]; omega)
  have hseq : paperfoldingSeq f k = if p.2 % 4 = 1 then f p.1 else -f p.1 := by
    conv_lhs => rw [hk_eq]
    exact paperfoldingSeq_two_pow_mul_odd f p.1 hodd
  have hbit :
      ∀ b0 b1 b2 b3 b4 b5 : Bool,
        evalTag b0 b1 b2 b3 b4 b5 t =
          let bit := match t.s with
            | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | _ => b5
          if t.pos then bit else !bit := by
    intro b0 b1 b2 b3 b4 b5
    cases t <;> rfl
  have hmatch :
      boolToSign (match p.1 with
        | 0 => decide (f 0 = 1)
        | 1 => decide (f 1 = 1)
        | 2 => decide (f 2 = 1)
        | 3 => decide (f 3 = 1)
        | 4 => decide (f 4 = 1)
        | _ => decide (f 5 = 1)) = f p.1 := by
    rcases (show p.1 = 0 ∨ p.1 = 1 ∨ p.1 = 2 ∨ p.1 = 3 ∨ p.1 = 4 ∨ p.1 = 5 by omega) with
      h | h | h | h | h | h <;> rw [h] <;> exact boolToSign_decide_eq_one (hf _)
  change t.s = p.1 at hs_eq
  change t.pos = decide (p.2 % 4 = 1) at hpos_eq
  rw [hseq, hbit, hs_eq, hpos_eq]
  by_cases hp : p.2 % 4 = 1
  · simp [hp, hmatch]
  · simp [hp, boolToSign_not, hmatch]

private def windows : ℕ → ℕ → List Bool → List (List Bool)
  | _, 0, _ => []
  | n, m + 1, xs => xs.take n :: windows n m xs.tail

private lemma length_windows (n m : ℕ) (xs : List Bool) :
    (windows n m xs).length = m := by
  induction m generalizing xs with
  | zero => simp [windows]
  | succ m ih => simp [windows, ih]

private lemma drop_succ_eq_tail_drop (xs : List Bool) (j : ℕ) :
    xs.tail.drop j = xs.drop (j + 1) := by
  cases xs <;> simp

private lemma getElem_windows {n m : ℕ} (xs : List Bool) {j : ℕ} (hj : j < m) :
    (windows n m xs)[j]'(by rw [length_windows]; exact hj) = (xs.drop j).take n := by
  induction m generalizing j xs with
  | zero => omega
  | succ m ih =>
    cases j with
    | zero => simp [windows]
    | succ j =>
      simp only [windows, List.getElem_cons_succ]
      rw [ih (xs := xs.tail) (by omega), drop_succ_eq_tail_drop]

private def checkWin (b0 b1 b2 b3 b4 b5 : Bool) (n bound t : ℕ) : Bool :=
  let pref := (tags53.take (bound + n - 1)).map (evalTag b0 b1 b2 b3 b4 b5)
  let facs := windows n bound pref
  let seen := facs.take t
  let rest := facs.drop t
  let earlier := facs.take (t - 1)
  let target := (pref.drop (t - 1)).take n
  decide (0 < t) && decide (t ≤ bound) &&
    rest.all (fun u ↦ seen.contains u) && !earlier.contains target

private lemma pfStartApp_eq_of_checkWin {f : ℕ → ℤ} (hf : ∀ s, f s = 1 ∨ f s = -1)
    {n t : ℕ} (hn1 : 1 ≤ n) (hn53 : 6 * pfPhi n + n - 1 ≤ 53)
    (hchk : checkWin (decide (f 0 = 1)) (decide (f 1 = 1)) (decide (f 2 = 1))
      (decide (f 3 = 1)) (decide (f 4 = 1)) (decide (f 5 = 1)) n (6 * pfPhi n) t = true) :
    pfStartApp f n = t := by
  set b0 := decide (f 0 = 1)
  set b1 := decide (f 1 = 1)
  set b2 := decide (f 2 = 1)
  set b3 := decide (f 3 = 1)
  set b4 := decide (f 4 = 1)
  set b5 := decide (f 5 = 1)
  set bound := 6 * pfPhi n
  set pref := (tags53.take (bound + n - 1)).map (evalTag b0 b1 b2 b3 b4 b5)
  set facs := windows n bound pref
  simp only [checkWin, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hchk
  obtain ⟨⟨⟨ht0, htb⟩, hrest⟩, hearly⟩ := hchk
  have hpref_len : pref.length = bound + n - 1 := by
    rw [List.length_map, List.length_take, tags53_length]
    omega
  have hwin_eq : ∀ a : ℕ, a < bound →
      ((pref.drop a).take n).map boolToSign = paperfoldingFactor f (a + 1) n := by
    intro a ha
    have hlen_sub : ((pref.drop a).take n).length = n := by
      rw [List.length_take, List.length_drop, hpref_len]
      omega
    refine List.ext_getElem (by rw [List.length_map, hlen_sub, length_paperfoldingFactor])
      fun r hr _ ↦ ?_
    rw [List.length_map, hlen_sub] at hr
    rw [List.getElem_map, List.getElem_take, List.getElem_drop,
      getElem_paperfoldingFactor]
    have har : a + r < bound + n - 1 := by omega
    have hpref_get : pref[a + r]'(by rw [hpref_len]; exact har) =
        evalTag b0 b1 b2 b3 b4 b5 (tags53[a + r]'(by rw [tags53_length]; omega)) := by
      simp [pref]
    rw [hpref_get, show a + 1 + r = a + r + 1 by omega,
      paperfoldingSeq_eq_evalTag hf (k := a + r + 1) (by omega) (by omega)]
    simp [b0, b1, b2, b3, b4, b5]
  have hmap_eq : ∀ a b : ℕ, a < bound → b < bound →
      ((pref.drop a).take n = (pref.drop b).take n ↔
        paperfoldingFactor f (a + 1) n = paperfoldingFactor f (b + 1) n) := by
    intro a b ha hb
    refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
    · rw [← hwin_eq a ha, ← hwin_eq b hb, heq]
    · apply List.map_injective_iff.2 boolToSign_injective
      rw [hwin_eq a ha, hwin_eq b hb, heq]
  have hle : pfStartApp f n ≤ t := by
    refine pfStartApp_le f fun i hi ↦ ?_
    obtain ⟨i', hi'1, hi'b, hi'_eq⟩ :=
      exists_le_six_mul_pfPhi_paperfoldingFactor_eq hf hn1 hi
    change i' ≤ bound at hi'b
    by_cases hlt : i' - 1 < t
    · exact ⟨i', hi'1, by omega, hi'_eq⟩
    · have ht_le : t ≤ i' - 1 := Nat.le_of_not_lt hlt
      have hfacs_len : facs.length = bound := length_windows n bound pref
      have hu_mem : facs[i' - 1]'(by rw [hfacs_len]; omega) ∈ facs.drop t := by
        rw [List.mem_iff_getElem]
        refine ⟨i' - 1 - t, by simp [hfacs_len]; omega, ?_⟩
        simp [Nat.add_sub_cancel' ht_le]
      have hcont : (facs.take t).contains (facs[i' - 1]'(by rw [hfacs_len]; omega)) = true :=
        List.all_eq_true.1 hrest _ hu_mem
      have hmem_seen : facs[i' - 1]'(by rw [hfacs_len]; omega) ∈ facs.take t :=
        List.contains_iff_mem.1 hcont
      obtain ⟨j0, hj0_lt, hj0_eq⟩ := List.mem_iff_getElem.1 hmem_seen
      have hj0_min : j0 < min t bound := by simpa [List.length_take, hfacs_len] using hj0_lt
      have hj0_t : j0 < t := lt_of_lt_of_le hj0_min (min_le_left _ _)
      have hj0_b : j0 < bound := lt_of_lt_of_le hj0_min (min_le_right _ _)
      rw [List.getElem_take, getElem_windows pref hj0_b, getElem_windows pref (by omega)] at hj0_eq
      have hfac_eq := (hmap_eq j0 (i' - 1) hj0_b (by omega)).1 hj0_eq
      rw [Nat.sub_add_cancel hi'1] at hfac_eq
      exact ⟨j0 + 1, Nat.succ_pos j0, hj0_t, hfac_eq.trans hi'_eq⟩
  have hge : t - 1 < pfStartApp f n := by
    refine lt_pfStartApp hf ht0 fun j hj1 hjt heq ↦ ?_
    have hj_lt : j - 1 < t - 1 := by omega
    have hfacs_len : facs.length = bound := length_windows n bound pref
    have hj_mem : facs[j - 1]'(by rw [hfacs_len]; omega) ∈ facs.take (t - 1) := by
      rw [List.mem_iff_getElem]
      refine ⟨j - 1, by simp [List.length_take, hfacs_len]; omega, by simp⟩
    have hwin_eq_j : (pref.drop (j - 1)).take n = (pref.drop (t - 1)).take n := by
      rw [hmap_eq (j - 1) (t - 1) (by omega) (by omega),
        Nat.sub_add_cancel hj1, Nat.sub_add_cancel ht0, heq]
    have hmem_target : ((pref.drop (t - 1)).take n) ∈ facs.take (t - 1) := by
      rwa [← hwin_eq_j, ← getElem_windows (m := bound) pref (by omega)]
    have hcont : (facs.take (t - 1)).contains ((pref.drop (t - 1)).take n) = true :=
      List.contains_iff_mem.2 hmem_target
    change (facs.take (t - 1)).contains ((pref.drop (t - 1)).take n) = false at hearly
    rw [hcont] at hearly
    exact Bool.false_ne_true hearly.symm
  omega

private lemma chk1 : ∀ b0 b1 b2 : Bool,
    checkWin b0 b1 b2 false false false 1 6 (if b0 != b1 then 2 else 3) = true := by decide

private lemma chk2 : ∀ b0 b1 b2 b3 : Bool,
    checkWin b0 b1 b2 b3 false false 2 12
      (if b1 != b2 then 4 else if b0 != b1 then 5 else 6) = true := by decide

private lemma chk3 : ∀ b0 b1 b2 b3 b4 : Bool,
    checkWin b0 b1 b2 b3 b4 false 3 24
      (if b3 != b4 then (if b1 == b3 then 14 else 16)
        else (if b1 == b3 then 22 else 24)) = true := by decide

private lemma chk4 : ∀ b0 b1 b2 b3 b4 : Bool,
    checkWin b0 b1 b2 b3 b4 false 4 24
      (if b3 != b4 then (if b1 == b3 then 14 else 16)
        else (if b1 == b3 then 22 else 24)) = true := by decide

private lemma chk5 : ∀ b0 b1 b2 b3 b4 b5 : Bool,
    checkWin b0 b1 b2 b3 b4 b5 5 48
      (if b4 != b5 then (if b1 != b2 && b1 == b4 then 28 else 32)
        else (if b1 != b2 && b1 == b4 then 44 else 48)) = true := by decide

private lemma chk6 : ∀ b0 b1 b2 b3 b4 b5 : Bool,
    checkWin b0 b1 b2 b3 b4 b5 6 48
      (if b4 != b5 then (if b0 == b1 && b1 != b2 && b1 == b4 then 31 else 32)
        else (if b0 == b1 && b1 != b2 && b1 == b4 then 47 else 48)) = true := by decide

private lemma tags53_take6_s_lt : ∀ u ∈ tags53.take 6, u.s < 3 := by decide
private lemma tags53_take13_s_lt : ∀ u ∈ tags53.take 13, u.s < 4 := by decide
private lemma tags53_take26_s_lt : ∀ u ∈ tags53.take 26, u.s < 5 := by decide
private lemma tags53_take27_s_lt : ∀ u ∈ tags53.take 27, u.s < 5 := by decide

private lemma checkWin_eq_of_tags_s_lt {n bound t k : ℕ}
    (hk : ∀ u ∈ tags53.take (bound + n - 1), u.s < k)
    {b0 b1 b2 b3 b4 b5 c0 c1 c2 c3 c4 c5 : Bool}
    (h0 : 0 < k → b0 = c0) (h1 : 1 < k → b1 = c1) (h2 : 2 < k → b2 = c2)
    (h3 : 3 < k → b3 = c3) (h4 : 4 < k → b4 = c4) (h5 : 5 < k → b5 = c5) :
    checkWin b0 b1 b2 b3 b4 b5 n bound t = checkWin c0 c1 c2 c3 c4 c5 n bound t := by
  have hmap : (tags53.take (bound + n - 1)).map (evalTag b0 b1 b2 b3 b4 b5) =
      (tags53.take (bound + n - 1)).map (evalTag c0 c1 c2 c3 c4 c5) := by
    refine List.map_congr_left fun u hu ↦ ?_
    have hus := hk u hu
    cases u <;> simp_all [PFTag.s, evalTag]
  simp only [checkWin, hmap]

end FiniteDecision

/-! ### 2. Exact Closed-Form Formulas for `1 ≤ n ≤ 6` (Section 4) -/

section ExactSmallFormulas

private lemma pfPhi_one : pfPhi 1 = 1 := by rw [pfPhi_def]; decide
private lemma pfPhi_two : pfPhi 2 = 2 := by rw [pfPhi_def]; decide
private lemma pfPhi_three : pfPhi 3 = 4 := by rw [pfPhi_def]; decide
private lemma pfPhi_four : pfPhi 4 = 4 := by rw [pfPhi_def]; decide
private lemma pfPhi_five : pfPhi 5 = 8 := by rw [pfPhi_def]; decide
private lemma pfPhi_six : pfPhi 6 = 8 := by rw [pfPhi_def]; decide

/-- Exact start-appearance at `n = 1`: `S_f(1) = 2` when `f 0 ≠ f 1` and `3` when `f 0 = f 1`. -/
theorem pfStartApp_one {f : ℕ → ℤ} (hf : ∀ s, f s = 1 ∨ f s = -1) :
    pfStartApp f 1 = if f 0 ≠ f 1 then 2 else 3 := by
  refine pfStartApp_eq_of_checkWin hf le_rfl (by rw [pfPhi_one]; decide) ?_
  rw [pfPhi_one, checkWin_eq_of_tags_s_lt tags53_take6_s_lt
    (c0 := decide (f 0 = 1)) (c1 := decide (f 1 = 1)) (c2 := decide (f 2 = 1))
    (c3 := false) (c4 := false) (c5 := false)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (by omega) (by omega) (by omega)]
  have h1 := chk1 (decide (f 0 = 1)) (decide (f 1 = 1)) (decide (f 2 = 1))
  simpa only [decide_eq_one_bne (hf 0) (hf 1), decide_eq_true_eq] using h1

/-- Exact appearance at `n = 1`: `A_f(1) = 2` when `f 0 ≠ f 1` and `3` when `f 0 = f 1`. -/
theorem pfApp_one {f : ℕ → ℤ} (hf : ∀ s, f s = 1 ∨ f s = -1) :
    pfApp f 1 = if f 0 ≠ f 1 then 2 else 3 := by
  rw [pfApp_eq_pfStartApp_add_sub_one hf 1, pfStartApp_one hf]
  split_ifs <;> rfl

/-- Exact start-appearance at `n = 2`: `S_f(2) = 4` when `f 1 ≠ f 2`, `5` when `f 1 = f 2` and
`f 0 ≠ f 1`, and `6` when `f 0 = f 1 = f 2`. -/
theorem pfStartApp_two {f : ℕ → ℤ} (hf : ∀ s, f s = 1 ∨ f s = -1) :
    pfStartApp f 2 = if f 1 ≠ f 2 then 4 else if f 0 ≠ f 1 then 5 else 6 := by
  refine pfStartApp_eq_of_checkWin hf (by decide) (by rw [pfPhi_two]; decide) ?_
  rw [pfPhi_two, checkWin_eq_of_tags_s_lt tags53_take13_s_lt
    (c0 := decide (f 0 = 1)) (c1 := decide (f 1 = 1)) (c2 := decide (f 2 = 1))
    (c3 := decide (f 3 = 1)) (c4 := false) (c5 := false)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (by omega) (by omega)]
  have h2 := chk2 (decide (f 0 = 1)) (decide (f 1 = 1)) (decide (f 2 = 1)) (decide (f 3 = 1))
  simpa only [decide_eq_one_bne (hf 0) (hf 1), decide_eq_one_bne (hf 1) (hf 2),
    decide_eq_true_eq] using h2

/-- Exact appearance at `n = 2`: `A_f(2) = 5` when `f 1 ≠ f 2`, `6` when `f 1 = f 2` and
`f 0 ≠ f 1`, and `7` when `f 0 = f 1 = f 2`. -/
theorem pfApp_two {f : ℕ → ℤ} (hf : ∀ s, f s = 1 ∨ f s = -1) :
    pfApp f 2 = if f 1 ≠ f 2 then 5 else if f 0 ≠ f 1 then 6 else 7 := by
  rw [pfApp_eq_pfStartApp_add_sub_one hf 2, pfStartApp_two hf]
  split_ifs <;> rfl

/-- Explicit `(f 0, f 1, f 2)` triple-set characterization for `S_f(2) = 4`. -/
theorem pfStartApp_two_eq_four_iff {f : ℕ → ℤ} (hf : ∀ s, f s = 1 ∨ f s = -1) :
    pfStartApp f 2 = 4 ↔
      (f 0, f 1, f 2) ∈
        ({(-1, -1, 1), (-1, 1, -1), (1, -1, 1), (1, 1, -1)} : Set (ℤ × ℤ × ℤ)) := by
  rw [pfStartApp_two hf]
  rcases hf 0 with h0 | h0 <;> rcases hf 1 with h1 | h1 <;> rcases hf 2 with h2 | h2 <;>
    simp [h0, h1, h2]

/-- Explicit `(f 0, f 1, f 2)` triple-set characterization for `S_f(2) = 5`. -/
theorem pfStartApp_two_eq_five_iff {f : ℕ → ℤ} (hf : ∀ s, f s = 1 ∨ f s = -1) :
    pfStartApp f 2 = 5 ↔
      (f 0, f 1, f 2) ∈ ({(-1, 1, 1), (1, -1, -1)} : Set (ℤ × ℤ × ℤ)) := by
  rw [pfStartApp_two hf]
  rcases hf 0 with h0 | h0 <;> rcases hf 1 with h1 | h1 <;> rcases hf 2 with h2 | h2 <;>
    simp [h0, h1, h2]

/-- Explicit `(f 0, f 1, f 2)` triple-set characterization for `S_f(2) = 6`. -/
theorem pfStartApp_two_eq_six_iff {f : ℕ → ℤ} (hf : ∀ s, f s = 1 ∨ f s = -1) :
    pfStartApp f 2 = 6 ↔
      (f 0, f 1, f 2) ∈ ({(-1, -1, -1), (1, 1, 1)} : Set (ℤ × ℤ × ℤ)) := by
  rw [pfStartApp_two hf]
  rcases hf 0 with h0 | h0 <;> rcases hf 1 with h1 | h1 <;> rcases hf 2 with h2 | h2 <;>
    simp [h0, h1, h2]

/-- Exact formula for `S_f(3)` in terms of `(f 1, f 3, f 4)`. -/
theorem pfStartApp_three {f : ℕ → ℤ} (hf : ∀ s, f s = 1 ∨ f s = -1) :
    pfStartApp f 3 =
      if f 3 ≠ f 4 then (if f 1 = f 3 then 14 else 16)
      else (if f 1 = f 3 then 22 else 24) := by
  refine pfStartApp_eq_of_checkWin hf (by decide) (by rw [pfPhi_three]; decide) ?_
  rw [pfPhi_three, checkWin_eq_of_tags_s_lt tags53_take26_s_lt
    (c0 := decide (f 0 = 1)) (c1 := decide (f 1 = 1)) (c2 := decide (f 2 = 1))
    (c3 := decide (f 3 = 1)) (c4 := decide (f 4 = 1)) (c5 := false)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (by omega)]
  have h3 := chk3 (decide (f 0 = 1)) (decide (f 1 = 1)) (decide (f 2 = 1))
    (decide (f 3 = 1)) (decide (f 4 = 1))
  simpa only [decide_eq_one_bne (hf 3) (hf 4), decide_eq_one_beq (hf 1) (hf 3),
    decide_eq_true_eq] using h3

/-- Exact formula for `A_f(3) = S_f(3) + 2`. -/
theorem pfApp_three {f : ℕ → ℤ} (hf : ∀ s, f s = 1 ∨ f s = -1) :
    pfApp f 3 =
      if f 3 ≠ f 4 then (if f 1 = f 3 then 16 else 18)
      else (if f 1 = f 3 then 24 else 26) := by
  rw [pfApp_eq_pfStartApp_add_sub_one hf 3, pfStartApp_three hf]
  split_ifs <;> rfl

/-- Exact formula for `S_f(4)` in terms of `(f 1, f 3, f 4)`. -/
theorem pfStartApp_four {f : ℕ → ℤ} (hf : ∀ s, f s = 1 ∨ f s = -1) :
    pfStartApp f 4 =
      if f 3 ≠ f 4 then (if f 1 = f 3 then 14 else 16)
      else (if f 1 = f 3 then 22 else 24) := by
  refine pfStartApp_eq_of_checkWin hf (by decide) (by rw [pfPhi_four]; decide) ?_
  rw [pfPhi_four, checkWin_eq_of_tags_s_lt tags53_take27_s_lt
    (c0 := decide (f 0 = 1)) (c1 := decide (f 1 = 1)) (c2 := decide (f 2 = 1))
    (c3 := decide (f 3 = 1)) (c4 := decide (f 4 = 1)) (c5 := false)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (by omega)]
  have h4 := chk4 (decide (f 0 = 1)) (decide (f 1 = 1)) (decide (f 2 = 1))
    (decide (f 3 = 1)) (decide (f 4 = 1))
  simpa only [decide_eq_one_bne (hf 3) (hf 4), decide_eq_one_beq (hf 1) (hf 3),
    decide_eq_true_eq] using h4

/-- Coincidence `S_f(4) = S_f(3)` for every folding instruction set `f`. -/
theorem pfStartApp_four_eq_three {f : ℕ → ℤ} (hf : ∀ s, f s = 1 ∨ f s = -1) :
    pfStartApp f 4 = pfStartApp f 3 := by
  rw [pfStartApp_four hf, pfStartApp_three hf]

/-- Exact formula for `A_f(4) = S_f(4) + 3`. -/
theorem pfApp_four {f : ℕ → ℤ} (hf : ∀ s, f s = 1 ∨ f s = -1) :
    pfApp f 4 =
      if f 3 ≠ f 4 then (if f 1 = f 3 then 17 else 19)
      else (if f 1 = f 3 then 25 else 27) := by
  rw [pfApp_eq_pfStartApp_add_sub_one hf 4, pfStartApp_four hf]
  split_ifs <;> rfl

/-- `S_f(3)` depends only on `(f 1, f 3, f 4)` (and hence on `(f 1, f 2, f 3, f 4)`). -/
theorem pfStartApp_three_congr {f g : ℕ → ℤ} (hf : ∀ s, f s = 1 ∨ f s = -1)
    (hg : ∀ s, g s = 1 ∨ g s = -1) (h1 : f 1 = g 1) (h3 : f 3 = g 3) (h4 : f 4 = g 4) :
    pfStartApp f 3 = pfStartApp g 3 := by
  rw [pfStartApp_three hf, pfStartApp_three hg, h1, h3, h4]

/-- `S_f(4)` depends only on `(f 1, f 3, f 4)` (and hence on `(f 1, f 2, f 3, f 4)`). -/
theorem pfStartApp_four_congr {f g : ℕ → ℤ} (hf : ∀ s, f s = 1 ∨ f s = -1)
    (hg : ∀ s, g s = 1 ∨ g s = -1) (h1 : f 1 = g 1) (h3 : f 3 = g 3) (h4 : f 4 = g 4) :
    pfStartApp f 4 = pfStartApp g 4 := by
  rw [pfStartApp_four hf, pfStartApp_four hg, h1, h3, h4]

/-- Exact formula for `S_f(5)` in terms of `(f 1, f 2, f 4, f 5)`. -/
theorem pfStartApp_five {f : ℕ → ℤ} (hf : ∀ s, f s = 1 ∨ f s = -1) :
    pfStartApp f 5 =
      if f 4 ≠ f 5 then (if f 1 ≠ f 2 ∧ f 1 = f 4 then 28 else 32)
      else (if f 1 ≠ f 2 ∧ f 1 = f 4 then 44 else 48) := by
  refine pfStartApp_eq_of_checkWin hf (by decide) (by rw [pfPhi_five]; decide) ?_
  rw [pfPhi_five]
  have h5 := chk5 (decide (f 0 = 1)) (decide (f 1 = 1)) (decide (f 2 = 1))
    (decide (f 3 = 1)) (decide (f 4 = 1)) (decide (f 5 = 1))
  simpa only [decide_eq_one_bne (hf 4) (hf 5), decide_eq_one_bne (hf 1) (hf 2),
    decide_eq_one_beq (hf 1) (hf 4), ← Bool.decide_and, decide_eq_true_eq] using h5

/-- Exact formula for `A_f(5) = S_f(5) + 4`. -/
theorem pfApp_five {f : ℕ → ℤ} (hf : ∀ s, f s = 1 ∨ f s = -1) :
    pfApp f 5 =
      if f 4 ≠ f 5 then (if f 1 ≠ f 2 ∧ f 1 = f 4 then 32 else 36)
      else (if f 1 ≠ f 2 ∧ f 1 = f 4 then 48 else 52) := by
  rw [pfApp_eq_pfStartApp_add_sub_one hf 5, pfStartApp_five hf]
  split_ifs <;> rfl

/-- `S_f(5)` depends only on `(f 1, f 2, f 4, f 5)` (and hence on `(f 1, f 2, f 3, f 4, f 5)`). -/
theorem pfStartApp_five_congr {f g : ℕ → ℤ} (hf : ∀ s, f s = 1 ∨ f s = -1)
    (hg : ∀ s, g s = 1 ∨ g s = -1)
    (h1 : f 1 = g 1) (h2 : f 2 = g 2) (h4 : f 4 = g 4) (h5 : f 5 = g 5) :
    pfStartApp f 5 = pfStartApp g 5 := by
  rw [pfStartApp_five hf, pfStartApp_five hg, h1, h2, h4, h5]

/-- Exact formula for `S_f(6)` in terms of `(f 0, f 1, f 2, f 4, f 5)`. -/
theorem pfStartApp_six {f : ℕ → ℤ} (hf : ∀ s, f s = 1 ∨ f s = -1) :
    pfStartApp f 6 =
      if f 4 ≠ f 5 then (if f 0 = f 1 ∧ f 1 ≠ f 2 ∧ f 1 = f 4 then 31 else 32)
      else (if f 0 = f 1 ∧ f 1 ≠ f 2 ∧ f 1 = f 4 then 47 else 48) := by
  refine pfStartApp_eq_of_checkWin hf (by decide) (by rw [pfPhi_six]) ?_
  rw [pfPhi_six]
  have h6 := chk6 (decide (f 0 = 1)) (decide (f 1 = 1)) (decide (f 2 = 1))
    (decide (f 3 = 1)) (decide (f 4 = 1)) (decide (f 5 = 1))
  simpa only [decide_eq_one_bne (hf 4) (hf 5), decide_eq_one_beq (hf 0) (hf 1),
    decide_eq_one_bne (hf 1) (hf 2), decide_eq_one_beq (hf 1) (hf 4), ← Bool.decide_and,
    and_assoc, decide_eq_true_eq] using h6

/-- Exact formula for `A_f(6) = S_f(6) + 5`. -/
theorem pfApp_six {f : ℕ → ℤ} (hf : ∀ s, f s = 1 ∨ f s = -1) :
    pfApp f 6 =
      if f 4 ≠ f 5 then (if f 0 = f 1 ∧ f 1 ≠ f 2 ∧ f 1 = f 4 then 36 else 37)
      else (if f 0 = f 1 ∧ f 1 ≠ f 2 ∧ f 1 = f 4 then 52 else 53) := by
  rw [pfApp_eq_pfStartApp_add_sub_one hf 6, pfStartApp_six hf]
  split_ifs <;> rfl

/-- `S_f(6)` depends only on `(f 0, f 1, f 2, f 4, f 5)` (and hence on
`(f 0, f 1, f 2, f 3, f 4, f 5)`). -/
theorem pfStartApp_six_congr {f g : ℕ → ℤ} (hf : ∀ s, f s = 1 ∨ f s = -1)
    (hg : ∀ s, g s = 1 ∨ g s = -1) (h0 : f 0 = g 0) (h1 : f 1 = g 1)
    (h2 : f 2 = g 2) (h4 : f 4 = g 4) (h5 : f 5 = g 5) :
    pfStartApp f 6 = pfStartApp g 6 := by
  rw [pfStartApp_six hf, pfStartApp_six hg, h0, h1, h2, h4, h5]

end ExactSmallFormulas

end Papers.arxiv_2210_14719
