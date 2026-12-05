module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Carton, Sylvain Perifel,
   "Deterministic pushdown automata can compress some normal sequences", arXiv:2205.00734,
   https://arxiv.org/abs/2205.00734, DOI: https://doi.org/10.46298/lmcs-20(3:15)2024. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00734.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lexicographic Concatenation, Cyclic Occurrences, and Unit Blocks (Lemma `lem:oddblocks`)

This module analyzes the lexicographic concatenation `lexWord k n` ($w_n$) and palindrome block
`blockWord k n` ($w_n \widetilde{w}_n$) from Sections 2–3 of Olivier Carton and Sylvain Perifel,
*Deterministic pushdown automata can compress some normal sequences* (`arXiv:2205.00734`,
`main.tex` lines 277–283, 450–477):

* `baseWord` and `wordVal`: exact base-`k` digit encoding and decoding of words of length `n` over
  `Fin k`, identifying `allWordsLex k n` with `List.ofFn (baseWord hk n)` and giving closed-form
  random access `getElem_lexWord`.
* `cyclicOccurrences_lexWord_eq_n` (Alvarez–Becher–Ferrari–Yuhjtman 2016, Theorem 5, proved
  unconditionally under standard Lean axioms): for `k ≥ 1`, `n ≥ 1`, every word of length `n` has
  exact cyclic occurrence count `n` in `w_n`.
* `cyclicOccurrences_lexWord_of_le`: for `1 ≤ ℓ ≤ n`, every word of length `ℓ` has exact cyclic
  occurrence count `n * k^(n - ℓ)` in `w_n`.
* `unitBlockCount_blockWord` (Lemma `lem:oddblocks`, `main.tex:450–456`): for `k ≥ 1` and `n ≥ 3`,
  the number of blocks of length `1` in `w_n w̃_n` is `((k - 1)^2 / k^2) * |w_n w̃_n|`.
-/

public section

namespace Papers.arxiv_2205_00734

/-! ## Base-`k` Encoding of Lexicographically Ordered Words -/

/-- The length-`n` base-`k` expansion of `m` (most significant digit first) over `Fin k`. -/
def baseWord {k : ℕ} (hk : 0 < k) (n m : ℕ) : List (Fin k) :=
  List.ofFn (fun j : Fin n ↦ ⟨(m / k ^ (n - 1 - j.val)) % k, Nat.mod_lt _ hk⟩)

@[simp]
theorem length_baseWord {k : ℕ} (hk : 0 < k) (n m : ℕ) :
    (baseWord hk n m).length = n := by
  simp [baseWord]

theorem getElem_baseWord {k : ℕ} (hk : 0 < k) (n m j : ℕ) (hj : j < (baseWord hk n m).length) :
    (baseWord hk n m)[j]'hj =
      ⟨(m / k ^ (n - 1 - j)) % k, Nat.mod_lt _ hk⟩ := by
  simp [baseWord]

theorem baseWord_zero {k : ℕ} (hk : 0 < k) (m : ℕ) : baseWord hk 0 m = [] := by
  simp [baseWord]

theorem baseWord_succ_eq_cons {k : ℕ} (hk : 0 < k) (n : ℕ) {a r : ℕ} (ha : a < k)
    (hr : r < k ^ n) :
    baseWord hk (n + 1) (a * k ^ n + r) = ⟨a, ha⟩ :: baseWord hk n r := by
  apply List.ext_getElem
  · simp
  · intro j h₁ h₂
    rw [getElem_baseWord]
    cases j with
    | zero =>
      simp only [Nat.add_sub_cancel, Nat.sub_zero, List.getElem_cons_zero]
      ext
      dsimp only
      have hdiv : (a * k ^ n + r) / k ^ n = a := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (pow_pos hk n), Nat.div_eq_of_lt hr,
          Nat.zero_add]
      rw [hdiv, Nat.mod_eq_of_lt ha]
    | succ j' =>
      simp only [List.getElem_cons_succ, getElem_baseWord]
      have hj' : j' < n := by simp at h₁; omega
      ext
      dsimp only
      have hexp : n + 1 - 1 - (j' + 1) = n - 1 - j' := by omega
      rw [hexp]
      have hpow : k ^ n = k ^ (n - 1 - j') * k ^ (j' + 1) := by
        rw [← pow_add]
        congr 1
        omega
      have hdiv : (a * k ^ n + r) / k ^ (n - 1 - j') =
          a * k ^ (j' + 1) + r / k ^ (n - 1 - j') := by
        rw [hpow, ← mul_assoc, mul_comm a (k ^ (n - 1 - j')), mul_assoc,
          Nat.mul_add_div (pow_pos hk _)]
      have hmul : a * k ^ (j' + 1) = k * (a * k ^ j') := by ring
      rw [hdiv, hmul, Nat.mul_add_mod]

/-- Big-endian base-`k` numerical value of a word `w : List (Fin k)`. -/
def wordVal {k : ℕ} : List (Fin k) → ℕ
  | [] => 0
  | a :: ws => a.val * k ^ ws.length + wordVal ws

@[simp]
theorem wordVal_nil (k : ℕ) : wordVal ([] : List (Fin k)) = 0 := by rfl

theorem wordVal_cons {k : ℕ} (a : Fin k) (ws : List (Fin k)) :
    wordVal (a :: ws) = a.val * k ^ ws.length + wordVal ws := by rfl

theorem wordVal_lt {k : ℕ} (w : List (Fin k)) :
    wordVal w < k ^ w.length := by
  induction w with
  | nil => simp
  | cons a ws ih =>
    rw [wordVal_cons, List.length_cons, pow_succ']
    have ha : a.val + 1 ≤ k := a.isLt
    have hmul : (a.val + 1) * k ^ ws.length ≤ k * k ^ ws.length :=
      Nat.mul_le_mul_right _ ha
    linarith

theorem wordVal_append {k : ℕ} (u v : List (Fin k)) :
    wordVal (u ++ v) = wordVal u * k ^ v.length + wordVal v := by
  induction u with
  | nil => simp
  | cons a us ih =>
    rw [List.cons_append, wordVal_cons, wordVal_cons, List.length_append, ih, pow_add]
    ring

theorem baseWord_wordVal {k : ℕ} (hk : 0 < k) (w : List (Fin k)) :
    baseWord hk w.length (wordVal w) = w := by
  induction w with
  | nil => exact baseWord_zero hk 0
  | cons a ws ih =>
    rw [List.length_cons, wordVal_cons,
      baseWord_succ_eq_cons hk ws.length a.isLt (wordVal_lt ws), ih]

theorem wordVal_baseWord {k : ℕ} (hk : 0 < k) {n m : ℕ} (hm : m < k ^ n) :
    wordVal (baseWord hk n m) = m := by
  induction n generalizing m with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hm
    subst hm
    simp [baseWord_zero]
  | succ n ih =>
    have hdiv : m / k ^ n < k := by
      rw [Nat.div_lt_iff_lt_mul (pow_pos hk n), ← pow_succ']
      exact hm
    have hmod : m % k ^ n < k ^ n := Nat.mod_lt _ (pow_pos hk n)
    have hsplit : m = (m / k ^ n) * k ^ n + m % k ^ n := by
      have := Nat.div_add_mod m (k ^ n)
      linarith
    conv_lhs => rw [hsplit]
    rw [baseWord_succ_eq_cons hk n hdiv hmod, wordVal_cons, length_baseWord, ih hmod, ← hsplit]

theorem baseWord_subword {k : ℕ} (hk : 0 < k) {n m t ℓ : ℕ} (htl : t + ℓ ≤ n) :
    ((baseWord hk n m).drop t).take ℓ =
      baseWord hk ℓ ((m / k ^ (n - t - ℓ)) % k ^ ℓ) := by
  apply List.ext_getElem
  · simp; omega
  · intro j h₁ h₂
    have hj : j < ℓ := by simpa using h₂
    rw [List.getElem_take, List.getElem_drop, getElem_baseWord, getElem_baseWord]
    ext
    dsimp only
    have hpow : k ^ ℓ = k ^ (ℓ - 1 - j) * k * k ^ j := by
      rw [← pow_succ, ← pow_add]
      congr 1
      omega
    have hmod_div :
        ((m / k ^ (n - t - ℓ)) % k ^ ℓ) / k ^ (ℓ - 1 - j) % k =
          ((m / k ^ (n - t - ℓ)) / k ^ (ℓ - 1 - j)) % k := by
      set x := m / k ^ (n - t - ℓ)
      have hdiv_mod : x % (k ^ (ℓ - 1 - j) * (k * k ^ j)) / k ^ (ℓ - 1 - j) =
          (x / k ^ (ℓ - 1 - j)) % (k * k ^ j) := by
        rw [Nat.mod_mul_right_div_self]
      have hpow' : k ^ ℓ = k ^ (ℓ - 1 - j) * (k * k ^ j) := by
        rw [hpow, mul_assoc]
      rw [hpow', hdiv_mod, Nat.mod_mul_right_mod]
    rw [hmod_div, Nat.div_div_eq_div_mul, ← pow_add]
    congr 2
    congr 1
    omega

/-- `allWordsLex k n` equals the list of base-`k` expansions of `0, 1, ..., k^n - 1`. -/
theorem allWordsLex_eq_ofFn {k : ℕ} (hk : 0 < k) (n : ℕ) :
    allWordsLex k n = List.ofFn (fun m : Fin (k ^ n) ↦ baseWord hk n m.val) := by
  induction n with
  | zero =>
    apply List.ext_getElem
    · simp [allWordsLex_zero]
    · intro i h₁ h₂
      have hi : i = 0 := by simp [allWordsLex_zero] at h₁; omega
      subst hi
      simp [allWordsLex_zero, baseWord_zero]
  | succ n ih =>
    apply List.ext_getElem
    · simp [length_allWordsLex]
    · intro m h₁ h₂
      have hm : m < k ^ (n + 1) := by simpa using h₂
      rw [List.getElem_ofFn]
      have hdiv : m / k ^ n < k := by
        rw [Nat.div_lt_iff_lt_mul (pow_pos hk n), ← pow_succ']
        exact hm
      have hmod : m % k ^ n < k ^ n := Nat.mod_lt _ (pow_pos hk n)
      have hsplit : m = (m / k ^ n) * k ^ n + m % k ^ n := by
        have := Nat.div_add_mod m (k ^ n)
        linarith
      have hget : (allWordsLex k (n + 1))[m]'h₁ =
          ⟨m / k ^ n, hdiv⟩ :: baseWord hk n (m % k ^ n) := by
        have hlen_each : ∀ a ∈ List.finRange k,
            ((allWordsLex k n).map (a :: ·)).length = k ^ n := fun _ _ ↦ by
          simp [length_allWordsLex]
        -- Compute index in `flatMap` of equal-length blocks
        have hflat : ∀ (as : List (Fin k)) (idx : ℕ)
            (hidx : idx < (as.flatMap (fun a ↦ (allWordsLex k n).map (a :: ·))).length),
            (as.flatMap (fun a ↦ (allWordsLex k n).map (a :: ·)))[idx]'hidx =
              as[idx / k ^ n]'(by
                have hL : (as.flatMap (fun a ↦ (allWordsLex k n).map (a :: ·))).length =
                    as.length * k ^ n := by
                  simp [List.length_flatMap, length_allWordsLex]
                rw [hL] at hidx
                exact (Nat.div_lt_iff_lt_mul (pow_pos hk n)).mpr hidx) ::
                (allWordsLex k n)[idx % k ^ n]'(by
                  rw [length_allWordsLex]; exact Nat.mod_lt _ (pow_pos hk n)) := by
          intro as
          induction as with
          | nil =>
            intro idx hidx
            simp at hidx
          | cons a rest ihr =>
            intro idx hidx
            simp only [List.flatMap_cons]
            by_cases hlt : idx < k ^ n
            · rw [List.getElem_append_left (by simp [length_allWordsLex, hlt])]
              simp [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
            · rw [List.getElem_append_right (by simp [length_allWordsLex]; omega)]
              have hsub : idx - ((allWordsLex k n).map (a :: ·)).length = idx - k ^ n := by
                simp [length_allWordsLex]
              simp only [hsub]
              have hr := ihr (idx - k ^ n) (by
                simp only [List.flatMap_cons, List.length_append, List.length_map,
                  length_allWordsLex] at hidx
                omega)
              rw [hr]
              have hdiv_s : idx / k ^ n = (idx - k ^ n) / k ^ n + 1 := by
                have hle : k ^ n ≤ idx := Nat.le_of_not_lt hlt
                exact Nat.div_eq_sub_div (pow_pos hk n) hle
              have hmod_s : idx % k ^ n = (idx - k ^ n) % k ^ n := by
                have hle : k ^ n ≤ idx := Nat.le_of_not_lt hlt
                exact Nat.mod_eq_sub_mod hle
              simp [hdiv_s, hmod_s]
        have hstep := hflat (List.finRange k) m (by simpa [allWordsLex_succ] using h₁)
        simpa [allWordsLex_succ, ih] using hstep
      rw [hget]
      dsimp only
      conv_rhs => rw [hsplit]
      exact (baseWord_succ_eq_cons hk n hdiv hmod).symm

/-- Closed-form random access into `lexWord k n`: position `q * n + r` (`q < k^n`, `r < n`)
holds the `r`-th base-`k` digit of `q`. -/
theorem getElem_lexWord {k : ℕ} (hk : 0 < k) {n p : ℕ} (hp : p < (lexWord k n).length) :
    (lexWord k n)[p]'hp =
      ⟨((p / n) / k ^ (n - 1 - p % n)) % k, Nat.mod_lt _ hk⟩ := by
  have hn_pos : 0 < n := by
    rw [length_lexWord] at hp
    cases n with
    | zero => simp at hp
    | succ _ => exact Nat.succ_pos _
  have hflat : ∀ (ws : List (List (Fin k))) (hws : ∀ w ∈ ws, w.length = n) (idx : ℕ)
      (hidx : idx < ws.flatten.length),
      ws.flatten[idx]'hidx =
        (ws[idx / n]'(by
          have hL : ws.flatten.length = ws.length * n := by
            rw [List.length_flatten]
            have hm : ws.map List.length = List.replicate ws.length n :=
              List.eq_replicate_iff.mpr ⟨by simp, fun l hl ↦ by
                rcases List.mem_map.mp hl with ⟨w, hw, rfl⟩
                exact hws w hw⟩
            rw [hm, List.sum_replicate, smul_eq_mul]
          rw [hL] at hidx
          exact (Nat.div_lt_iff_lt_mul hn_pos).mpr hidx))[idx % n]'(by
            rw [hws _ (List.getElem_mem _)]
            exact Nat.mod_lt _ hn_pos) := by
    intro ws
    induction ws with
    | nil =>
      intro _ idx hidx
      simp at hidx
    | cons w rest ih =>
      intro hws idx hidx
      have hw : w.length = n := hws w List.mem_cons_self
      simp only [List.flatten_cons]
      by_cases hlt : idx < n
      · rw [List.getElem_append_left (by omega)]
        simp [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
      · rw [List.getElem_append_right (by omega)]
        have hr := ih (fun u hu ↦ hws u (List.mem_cons_of_mem _ hu)) (idx - n) (by
          simp only [List.flatten_cons, List.length_append, hw] at hidx
          omega)
        have hdiv_s : idx / n = (idx - n) / n + 1 :=
          Nat.div_eq_sub_div hn_pos (Nat.le_of_not_lt hlt)
        have hmod_s : idx % n = (idx - n) % n := Nat.mod_eq_sub_mod (Nat.le_of_not_lt hlt)
        simpa [hw, hdiv_s, hmod_s] using hr
  have hp' : p < (allWordsLex k n).flatten.length := by rwa [← lexWord_eq_flatten]
  have h1 := hflat (allWordsLex k n) (fun w hw ↦ mem_allWordsLex_iff.mp hw) p hp'
  have hq : p / n < k ^ n := by
    rw [length_lexWord] at hp
    exact (Nat.div_lt_iff_lt_mul hn_pos).mpr (by rwa [mul_comm])
  have hall : (allWordsLex k n)[p / n]'(by rw [length_allWordsLex]; exact hq) =
      baseWord hk n (p / n) := by
    simp [allWordsLex_eq_ofFn hk n]
  have hget_eq : (lexWord k n)[p]'hp = (allWordsLex k n).flatten[p]'hp' := by
    simp [lexWord_eq_flatten]
  rw [hget_eq, h1]
  simp only [hall, getElem_baseWord]

theorem getElem_lexWord_mul_add {k : ℕ} (hk : 0 < k) {n q r : ℕ} (hq : q < k ^ n) (hr : r < n) :
    (lexWord k n)[q * n + r]'(by
      rw [length_lexWord]
      have : (q + 1) * n ≤ k ^ n * n := Nat.mul_le_mul_right n hq
      linarith) =
      ⟨(q / k ^ (n - 1 - r)) % k, Nat.mod_lt _ hk⟩ := by
  have hn : 0 < n := by omega
  rw [getElem_lexWord hk]
  have hdiv : (q * n + r) / n = q := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hr, Nat.zero_add]
  have hmod : (q * n + r) % n = r := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  rw [hdiv, hmod]

/-! ## Cyclic Occurrences and Theorem 5 of [AlBeFeYu16] -/

/-- The cyclic substring of length `ℓ` starting at position `p` in a nonempty word `w`. -/
def cyclicSubword {A : Type*} (w : List A) (hw : 0 < w.length) (p ℓ : ℕ) : List A :=
  List.ofFn (fun j : Fin ℓ ↦ w[(p + j.val) % w.length]'(Nat.mod_lt _ hw))

@[simp]
theorem length_cyclicSubword {A : Type*} (w : List A) (hw : 0 < w.length) (p ℓ : ℕ) :
    (cyclicSubword w hw p ℓ).length = ℓ := by
  simp [cyclicSubword]

theorem take_cyclicSubword {A : Type*} (w : List A) (hw : 0 < w.length) (p ℓ₁ ℓ₂ : ℕ)
    (hle : ℓ₁ ≤ ℓ₂) :
    (cyclicSubword w hw p ℓ₂).take ℓ₁ = cyclicSubword w hw p ℓ₁ := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left hle]
  · intro j h₁ h₂
    simp [cyclicSubword]

/-- The number of cyclic occurrences of `u` in `w` (`main.tex` lines 465–471). -/
def cyclicOccurrences {A : Type*} [DecidableEq A] (u w : List A) : ℕ :=
  if hw : 0 < w.length then
    ((Finset.range w.length).filter (fun p ↦ cyclicSubword w hw p u.length = u)).card
  else
    0

theorem occurrences_le_cyclicOccurrences {A : Type*} [DecidableEq A] {u w : List A}
    (hu : u ≠ []) (hw : 0 < w.length) :
    occurrences u w ≤ cyclicOccurrences u w := by
  rw [occurrences_eq_card_range_length hu]
  unfold cyclicOccurrences
  simp only [hw, ↓reduceDIte]
  refine Finset.card_le_card fun p hp ↦ ?_
  rcases Finset.mem_filter.mp hp with ⟨hpr, hpre⟩
  rw [Finset.mem_range] at hpr
  have hfit : p + u.length ≤ w.length := by
    have := hpre.length_le
    rw [List.length_drop] at this
    omega
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpr, ?_⟩
  rcases hpre with ⟨t, ht⟩
  have htake : (w.drop p).take u.length = u := by
    have h := congrArg (List.take u.length) ht
    simpa [List.take_left'] using h.symm
  rw [← htake]
  apply List.ext_getElem
  · simp [Nat.min_eq_left (show u.length ≤ w.length - p by omega)]
  · intro j h₁ h₂
    have hj : j < u.length := by
      simp only [List.length_take, List.length_drop] at h₂
      omega
    simp only [cyclicSubword, List.getElem_ofFn, List.getElem_take, List.getElem_drop]
    congr 1
    exact Nat.mod_eq_of_lt (by omega)

theorem cyclicOccurrences_le_occurrences_add {A : Type*} [DecidableEq A] {u w : List A}
    (hu : u ≠ []) (hw : 0 < w.length) :
    cyclicOccurrences u w ≤ occurrences u w + u.length := by
  rw [occurrences_eq_card_range_length hu]
  unfold cyclicOccurrences
  simp only [hw, ↓reduceDIte]
  set S_cyc := (Finset.range w.length).filter (fun p ↦ cyclicSubword w hw p u.length = u)
  set S_ord := (Finset.range w.length).filter (fun p ↦ u <+: w.drop p)
  set Wrap := Finset.Ico (w.length - u.length) w.length
  have hsub : S_cyc ⊆ S_ord ∪ Wrap := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpr, heq⟩
    rw [Finset.mem_range] at hpr
    by_cases hfit : p + u.length ≤ w.length
    · apply Finset.mem_union_left
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpr, ?_⟩
      have htake : (w.drop p).take u.length = u := by
        rw [← heq]
        apply List.ext_getElem
        · simp; omega
        · intro j h₁ h₂
          have hj : j < u.length := by simpa using h₂
          simp only [cyclicSubword, List.getElem_ofFn, List.getElem_take, List.getElem_drop]
          congr 1
          exact (Nat.mod_eq_of_lt (by omega)).symm
      have happ := List.take_append_drop u.length (w.drop p)
      rw [htake] at happ
      exact ⟨_, happ⟩
    · apply Finset.mem_union_right
      exact Finset.mem_Ico.mpr ⟨by omega, hpr⟩
  calc
    S_cyc.card ≤ (S_ord ∪ Wrap).card := Finset.card_le_card hsub
    _ ≤ S_ord.card + Wrap.card := Finset.card_union_le _ _
    _ ≤ S_ord.card + u.length := by
      have hW : Wrap.card ≤ u.length := by simp only [Wrap, Nat.card_Ico]; omega
      omega

private theorem cyclicSubword_lexWord_eq {k : ℕ} (hk : 0 < k) {n : ℕ} (hn : 0 < n)
    {q r : ℕ} (hq : q < k ^ n) (hr : r < n) :
    cyclicSubword (lexWord k n)
        (by rw [length_lexWord]; exact Nat.mul_pos hn (pow_pos hk n))
        (q * n + r) n =
      baseWord hk (n - r) (q % k ^ (n - r)) ++
        baseWord hk r (((q + 1) % k ^ n) / k ^ (n - r)) := by
  have hlen : (lexWord k n).length = n * k ^ n := length_lexWord k n
  have hw : 0 < (lexWord k n).length := by rw [hlen]; exact Nat.mul_pos hn (pow_pos hk n)
  apply List.ext_getElem
  · simp; omega
  · intro j h₁ h₂
    have hj : j < n := by simpa using h₁
    simp only [cyclicSubword, List.getElem_ofFn]
    by_cases hlt : j < n - r
    · rw [List.getElem_append_left (by simp; omega), getElem_baseWord]
      have hidx_lt : q * n + r + j < n * k ^ n := by
        have hq1 : (q + 1) * n ≤ n * k ^ n := by
          rw [mul_comm n (k ^ n)]
          exact Nat.mul_le_mul_right n hq
        have hrj : r + j < n := by omega
        linarith
      have hmod : (q * n + r + j) % (lexWord k n).length = q * n + (r + j) := by
        rw [hlen, Nat.mod_eq_of_lt hidx_lt, Nat.add_assoc]
      have hget := getElem_lexWord_mul_add hk hq (show r + j < n by omega)
      simp only [hmod]
      rw [hget]
      ext
      dsimp only
      have hpow : k ^ (n - r) = k ^ (n - r - 1 - j) * (k * k ^ j) := by
        rw [← mul_assoc, ← pow_succ, ← pow_add]
        congr 1
        omega
      have h1 : (q % k ^ (n - r)) / k ^ (n - r - 1 - j) % k =
          (q / k ^ (n - r - 1 - j)) % k := by
        rw [hpow, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]
      rw [h1]
      congr 3
      omega
    · rw [List.getElem_append_right (by simp; omega), getElem_baseWord]
      set j' := j - (n - r)
      have hj' : j' < r := by omega
      have hsum : q * n + r + j = (q + 1) * n + j' := by
        have : r + j = n + j' := by omega
        linarith
      have hmod : (q * n + r + j) % (lexWord k n).length = ((q + 1) % k ^ n) * n + j' := by
        rw [hlen, hsum]
        by_cases hq1 : q + 1 < k ^ n
        · rw [Nat.mod_eq_of_lt hq1]
          apply Nat.mod_eq_of_lt
          have : (q + 2) * n ≤ n * k ^ n := by
            rw [mul_comm n (k ^ n)]
            exact Nat.mul_le_mul_right n hq1
          linarith
        · have hqeq : q + 1 = k ^ n := by omega
          rw [hqeq, Nat.mod_self, Nat.zero_mul, Nat.zero_add, mul_comm (k ^ n) n,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by
              have : 1 ≤ k ^ n := Nat.one_le_pow n k hk
              nlinarith)]
      simp only [hmod]
      rw [getElem_lexWord_mul_add hk (Nat.mod_lt _ (pow_pos hk n)) (by omega)]
      ext
      dsimp only
      rw [Nat.div_div_eq_div_mul, ← pow_add]
      congr 3
      have hsub : (baseWord hk (n - r) (q % k ^ (n - r))).length = n - r := length_baseWord hk _ _
      simp only [hsub]
      omega

/-- Theorem 5 of Alvarez–Becher–Ferrari–Yuhjtman (2016), proved unconditionally under standard
Lean axioms (`main.tex` lines 467–469): for `k ≥ 1` and `n ≥ 1`, every word of length `n` has
exact cyclic occurrence count `n` in `w_n`. -/
theorem cyclicOccurrences_lexWord_eq_n {k : ℕ} (hk : 0 < k) {n : ℕ} (hn : 0 < n)
    {u : List (Fin k)} (hu : u.length = n) :
    cyclicOccurrences u (lexWord k n) = n := by
  have hlen : (lexWord k n).length = n * k ^ n := length_lexWord k n
  have hw : 0 < (lexWord k n).length := by rw [hlen]; exact Nat.mul_pos hn (pow_pos hk n)
  unfold cyclicOccurrences
  simp only [hw, ↓reduceDIte, hu]
  trans (Finset.range n).card
  swap
  · exact Finset.card_range n
  -- Biject matching positions `p ∈ [0, n * k^n)` with remainders `r ∈ Finset.range n`.
  refine Finset.card_bij (fun p _ ↦ p % n) ?_ ?_ ?_
  · intro p _
    exact Finset.mem_range.mpr (Nat.mod_lt p hn)
  · intro p₁ hp₁ p₂ hp₂ hrem
    rcases Finset.mem_filter.mp hp₁ with ⟨hr₁, heq₁⟩
    rcases Finset.mem_filter.mp hp₂ with ⟨hr₂, heq₂⟩
    rw [Finset.mem_range, hlen] at hr₁ hr₂
    set r := p₁ % n
    have hr : r < n := Nat.mod_lt p₁ hn
    set q₁ := p₁ / n
    set q₂ := p₂ / n
    have hq₁ : q₁ < k ^ n := (Nat.div_lt_iff_lt_mul hn).mpr (by rwa [mul_comm])
    have hq₂ : q₂ < k ^ n := (Nat.div_lt_iff_lt_mul hn).mpr (by rwa [mul_comm])
    have hp₁_eq : p₁ = q₁ * n + r := by
      dsimp only [q₁, r]
      rw [mul_comm]
      exact (Nat.div_add_mod p₁ n).symm
    have hp₂_eq : p₂ = q₂ * n + r := by
      rw [hrem]
      dsimp only [q₂]
      rw [mul_comm]
      exact (Nat.div_add_mod p₂ n).symm
    rw [hp₁_eq, cyclicSubword_lexWord_eq hk hn hq₁ hr] at heq₁
    rw [hp₂_eq, cyclicSubword_lexWord_eq hk hn hq₂ hr] at heq₂
    have heq := heq₁.trans heq₂.symm
    have hbot_w : baseWord hk (n - r) (q₁ % k ^ (n - r)) =
        baseWord hk (n - r) (q₂ % k ^ (n - r)) := by
      have h := congrArg (List.take (n - r)) heq
      simpa [List.take_left'] using h
    have htop_w : baseWord hk r (((q₁ + 1) % k ^ n) / k ^ (n - r)) =
        baseWord hk r (((q₂ + 1) % k ^ n) / k ^ (n - r)) := by
      have h := congrArg (List.drop (n - r)) heq
      simpa [List.drop_left'] using h
    have hbot : q₁ % k ^ (n - r) = q₂ % k ^ (n - r) := by
      have h1 := congrArg wordVal hbot_w
      rw [wordVal_baseWord hk (Nat.mod_lt _ (pow_pos hk _)),
        wordVal_baseWord hk (Nat.mod_lt _ (pow_pos hk _))] at h1
      exact h1
    have htop_lt : ∀ q : ℕ, ((q + 1) % k ^ n) / k ^ (n - r) < k ^ r := fun q ↦ by
      rw [Nat.div_lt_iff_lt_mul (pow_pos hk _), ← pow_add, Nat.add_sub_cancel' hr.le]
      exact Nat.mod_lt _ (pow_pos hk n)
    have htop : ((q₁ + 1) % k ^ n) / k ^ (n - r) = ((q₂ + 1) % k ^ n) / k ^ (n - r) := by
      have h1 := congrArg wordVal htop_w
      rw [wordVal_baseWord hk (htop_lt q₁), wordVal_baseWord hk (htop_lt q₂)] at h1
      exact h1
    have hq_eq : q₁ = q₂ := by
      set B := k ^ (n - r)
      have hB : 0 < B := pow_pos hk _
      have hR : 0 < k ^ r := pow_pos hk r
      have hpow : k ^ n = k ^ r * B := by
        rw [← pow_add, Nat.add_sub_cancel' hr.le]
      have hdiv_lt : ∀ q, q < k ^ n → q / B < k ^ r := fun q hq ↦ by
        rw [Nat.div_lt_iff_lt_mul hB, ← hpow]; exact hq
      have hcarry : ∀ q, q < k ^ n →
          ((q + 1) % k ^ n) / B =
            if q % B + 1 < B then q / B else (q / B + 1) % k ^ r := by
        intro q hq
        have hqsplit : q = (q / B) * B + q % B := by have := Nat.div_add_mod q B; linarith
        split_ifs with hnc
        · have hlt_kn : q + 1 < k ^ n := by
            have h1 : q / B + 1 ≤ k ^ r := hdiv_lt q hq
            have h2 : (q / B + 1) * B ≤ k ^ r * B := Nat.mul_le_mul_right B h1
            nlinarith
          rw [Nat.mod_eq_of_lt hlt_kn]
          have : q + 1 = (q / B) * B + (q % B + 1) := by omega
          rw [this, Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hnc, Nat.zero_add]
        · have hmod_eq : q % B + 1 = B := by have := Nat.mod_lt q hB; omega
          have hsum : q + 1 = (q / B + 1) * B := by nlinarith
          rw [hsum, hpow, Nat.mul_mod_mul_right, Nat.mul_div_cancel _ hB]
      rw [hcarry q₁ hq₁, hcarry q₂ hq₂, ← hbot] at htop
      have hqdiv : q₁ / B = q₂ / B := by
        split_ifs at htop
        · exact htop
        · have h1 := hdiv_lt q₁ hq₁
          have h2 := hdiv_lt q₂ hq₂
          by_cases hc₁ : q₁ / B + 1 = k ^ r <;> by_cases hc₂ : q₂ / B + 1 = k ^ r
          · omega
          · have hlt₂ : q₂ / B + 1 < k ^ r := lt_of_le_of_ne h2 hc₂
            rw [hc₁, Nat.mod_self, Nat.mod_eq_of_lt hlt₂] at htop
            exact absurd htop.symm (Nat.succ_ne_zero _)
          · have hlt₁ : q₁ / B + 1 < k ^ r := lt_of_le_of_ne h1 hc₁
            rw [hc₂, Nat.mod_self, Nat.mod_eq_of_lt hlt₁] at htop
            exact absurd htop (Nat.succ_ne_zero _)
          · have hlt₁ : q₁ / B + 1 < k ^ r := lt_of_le_of_ne h1 hc₁
            have hlt₂ : q₂ / B + 1 < k ^ r := lt_of_le_of_ne h2 hc₂
            rw [Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at htop
            omega
      have hs₁ := Nat.div_add_mod q₁ B
      have hs₂ := Nat.div_add_mod q₂ B
      rw [hqdiv, hbot] at hs₁
      omega
    rw [hp₁_eq, hp₂_eq, hq_eq]
  · intro r hr
    rw [Finset.mem_range] at hr
    set B := k ^ (n - r)
    have hB : 0 < B := pow_pos hk _
    have hR : 0 < k ^ r := pow_pos hk r
    have hpow : k ^ n = k ^ r * B := by rw [← pow_add, Nat.add_sub_cancel' hr.le]
    set s := wordVal (u.take (n - r))
    set t := wordVal (u.drop (n - r))
    have hlen_take : (u.take (n - r)).length = n - r := by simp [hu]
    have hlen_drop : (u.drop (n - r)).length = r := by simp [hu]; omega
    have hs : s < B := by simpa [hlen_take] using wordVal_lt (u.take (n - r))
    have ht : t < k ^ r := by simpa [hlen_drop] using wordVal_lt (u.drop (n - r))
    set p_top := if s + 1 < B then t else (t + k ^ r - 1) % k ^ r
    have hp_top : p_top < k ^ r := by
      dsimp only [p_top]
      split_ifs
      · exact ht
      · exact Nat.mod_lt _ hR
    set q := p_top * B + s
    have hq : q < k ^ n := by
      rw [hpow]
      dsimp only [q]
      have h1 : (p_top + 1) * B ≤ k ^ r * B := Nat.mul_le_mul_right B hp_top
      nlinarith
    have hp_lt : q * n + r < (lexWord k n).length := by
      rw [hlen]
      have h1 : (q + 1) * n ≤ n * k ^ n := by
        rw [mul_comm n (k ^ n)]
        exact Nat.mul_le_mul_right n hq
      nlinarith
    refine ⟨q * n + r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp_lt, ?_⟩, ?_⟩
    · rw [cyclicSubword_lexWord_eq hk hn hq hr]
      have hqmod : q % B = s := by
        dsimp only [q]
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]
      have hqtop : ((q + 1) % k ^ n) / B = t := by
        by_cases hnc : s + 1 < B
        · have hp_eq : p_top = t := by simp [p_top, hnc]
          have hq1_lt : q + 1 < k ^ n := by
            rw [hpow]
            dsimp only [q]
            have h1 : (p_top + 1) * B ≤ k ^ r * B := Nat.mul_le_mul_right B hp_top
            nlinarith
          rw [Nat.mod_eq_of_lt hq1_lt]
          have : q + 1 = p_top * B + (s + 1) := by dsimp only [q]; omega
          rw [this, Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hnc,
            Nat.zero_add, hp_eq]
        · have hs_eq : s + 1 = B := by omega
          have hp_eq : p_top = (t + k ^ r - 1) % k ^ r := by simp [p_top, hnc]
          have hsum : q + 1 = (p_top + 1) * B := by dsimp only [q]; nlinarith
          rw [hsum, hpow, Nat.mul_mod_mul_right, Nat.mul_div_cancel _ hB, hp_eq]
          rw [Nat.mod_add_mod]
          have hsub1 : t + k ^ r - 1 + 1 = t + k ^ r := by omega
          rw [hsub1, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
      rw [hqmod, hqtop]
      have h1 : baseWord hk (n - r) s = u.take (n - r) := by
        simpa [hlen_take] using baseWord_wordVal hk (u.take (n - r))
      have h2 : baseWord hk r t = u.drop (n - r) := by
        simpa [hlen_drop] using baseWord_wordVal hk (u.drop (n - r))
      rw [h1, h2, List.take_append_drop]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

/-- For `1 ≤ ℓ ≤ n`, every word `v` of length `ℓ` has exact cyclic occurrence count
`n * k^(n - ℓ)` in `w_n` (`main.tex` lines 465–471). -/
theorem cyclicOccurrences_lexWord_of_le {k : ℕ} (hk : 0 < k) {n ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hℓn : ℓ ≤ n) {v : List (Fin k)} (hv : v.length = ℓ) :
    cyclicOccurrences v (lexWord k n) = n * k ^ (n - ℓ) := by
  have hn : 0 < n := by omega
  have hlen : (lexWord k n).length = n * k ^ n := length_lexWord k n
  have hw : 0 < (lexWord k n).length := by rw [hlen]; exact Nat.mul_pos hn (pow_pos hk n)
  unfold cyclicOccurrences
  simp only [hw, ↓reduceDIte, hv]
  set S := (Finset.range (lexWord k n).length).filter
    (fun p ↦ cyclicSubword (lexWord k n) hw p ℓ = v)
  set F : Finset (List (Fin k)) := (allWordsLex k (n - ℓ)).toFinset
  have hcard_F : F.card = k ^ (n - ℓ) := by
    have hnd : (allWordsLex k (n - ℓ)).Nodup := by
      have hne_lex : ∀ {x y : List (Fin k)}, List.Lex (· < ·) x y → x ≠ y := by
        intro x y h hxy
        subst hxy
        induction x with
        | nil => cases h
        | cons a xs ih =>
          cases h with
          | rel hlt => exact lt_irrefl a hlt
          | cons htail => exact ih htail
      exact (pairwise_lex_allWordsLex k (n - ℓ)).imp hne_lex
    rw [List.toFinset_card_of_nodup hnd, length_allWordsLex]
  have hmaps : ∀ p ∈ S, (cyclicSubword (lexWord k n) hw p n).drop ℓ ∈ F := by
    intro p _
    rw [List.mem_toFinset, mem_allWordsLex_iff]
    simp
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfiber : ∀ suf ∈ F,
      (S.filter (fun p ↦ (cyclicSubword (lexWord k n) hw p n).drop ℓ = suf)).card = n := by
    intro suf hsuf
    rw [List.mem_toFinset, mem_allWordsLex_iff] at hsuf
    have hlen_u : (v ++ suf).length = n := by simp [hv, hsuf]; omega
    have heq_set :
        S.filter (fun p ↦ (cyclicSubword (lexWord k n) hw p n).drop ℓ = suf) =
        (Finset.range (lexWord k n).length).filter
          (fun p ↦ cyclicSubword (lexWord k n) hw p n = v ++ suf) := by
      ext p
      simp only [S, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hr, htake⟩, hdrop⟩
        refine ⟨hr, ?_⟩
        rw [← List.take_append_drop ℓ (cyclicSubword (lexWord k n) hw p n),
          take_cyclicSubword _ _ _ _ _ hℓn, htake, hdrop]
      · rintro ⟨hr, hfull⟩
        refine ⟨⟨hr, ?_⟩, ?_⟩
        · rw [← take_cyclicSubword _ _ _ _ _ hℓn, hfull]
          simp [hv]
        · rw [hfull]
          simp [hv]
    rw [heq_set]
    have hcyc := cyclicOccurrences_lexWord_eq_n hk hn hlen_u
    unfold cyclicOccurrences at hcyc
    simpa [hw, hlen_u] using hcyc
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, hcard_F, mul_comm]

/-! ## Lemma `lem:oddblocks`: Exact Count of Unit Blocks in `w_n w̃_n` -/

private theorem lexWord_prefix_zero_and_suffix_max {k : ℕ} (hk : 0 < k) (n : ℕ) :
    (∀ i, i < n → (lexWord k n)[i]? = some ⟨0, hk⟩) ∧
    (∀ i, i < n → (lexWord k n)[(lexWord k n).length - n + i]? = some ⟨k - 1, by omega⟩) := by
  have hlen : (lexWord k n).length = n * k ^ n := length_lexWord k n
  constructor
  · intro i hi
    have hilt : i < (lexWord k n).length := by
      rw [hlen]
      have : 1 ≤ k ^ n := Nat.one_le_pow n k hk
      nlinarith
    rw [List.getElem?_eq_getElem hilt]
    have hget := getElem_lexWord_mul_add hk (q := 0) (r := i) (pow_pos hk n) hi
    simp only [Nat.zero_mul, Nat.zero_add, Nat.zero_div, Nat.zero_mod] at hget
    rw [hget]
  · intro i hi
    have hkn : 0 < k ^ n := pow_pos hk n
    have hidx : (lexWord k n).length - n + i = (k ^ n - 1) * n + i := by
      rw [hlen, Nat.sub_mul, Nat.one_mul, mul_comm]
    have hilt : (lexWord k n).length - n + i < (lexWord k n).length := by
      rw [hlen]
      have hge : n ≤ n * k ^ n := Nat.le_mul_of_pos_right n hkn
      omega
    rw [List.getElem?_eq_getElem hilt]
    simp only [hidx]
    rw [getElem_lexWord_mul_add hk (by omega) hi]
    congr 1
    ext
    have hmax : ((k ^ n - 1) / k ^ (n - 1 - i)) % k = k - 1 := by
      have hpow : k ^ n = k ^ (n - 1 - i) * k ^ (i + 1) := by
        rw [← pow_add]; congr 1; omega
      have hdiv : (k ^ n - 1) / k ^ (n - 1 - i) = k ^ (i + 1) - 1 := by
        have hpos1 : 0 < k ^ (n - 1 - i) := pow_pos hk _
        have hpos2 : 0 < k ^ (i + 1) := pow_pos hk _
        have h1 : k ^ n - 1 = (k ^ (i + 1) - 1) * k ^ (n - 1 - i) + (k ^ (n - 1 - i) - 1) := by
          rw [hpow, Nat.sub_mul, Nat.one_mul, mul_comm (k ^ (i + 1))]
          have : k ^ (n - 1 - i) ≤ k ^ (n - 1 - i) * k ^ (i + 1) :=
            Nat.le_mul_of_pos_right _ hpos2
          omega
        rw [h1, Nat.add_comm, Nat.add_mul_div_right _ _ hpos1,
          Nat.div_eq_of_lt (by omega), Nat.zero_add]
      rw [hdiv, pow_succ]
      have hpos3 : 0 < k ^ i := pow_pos hk i
      have h2 : k ^ i * k - 1 = (k ^ i - 1) * k + (k - 1) := by
        rw [Nat.sub_mul, Nat.one_mul]
        have : k ≤ k ^ i * k := Nat.le_mul_of_pos_left k hpos3
        omega
      rw [h2, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    exact hmax

private theorem occurrences_triple_lexWord {k n : ℕ} (hk : 0 < k) (hn : 3 ≤ n)
    {a b c : Fin k} (hab : a ≠ b) (hbc : b ≠ c) :
    occurrences [a, b, c] (lexWord k n) = n * k ^ (n - 3) := by
  have hlen : (lexWord k n).length = n * k ^ n := length_lexWord k n
  have hw : 0 < (lexWord k n).length := by rw [hlen]; exact Nat.mul_pos (by omega) (pow_pos hk n)
  have hcyc := cyclicOccurrences_lexWord_of_le hk (n := n) (ℓ := 3) (by omega) hn
    (v := [a, b, c]) rfl
  rw [← hcyc, occurrences_eq_card_range_length (by simp)]
  unfold cyclicOccurrences
  simp only [hw, ↓reduceDIte, List.length_cons, List.length_nil, Nat.zero_add]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_range]
  refine and_congr_right fun hp ↦ ?_
  have hborder := lexWord_prefix_zero_and_suffix_max hk n
  by_cases hfit : p + 3 ≤ (lexWord k n).length
  · have hsub : cyclicSubword (lexWord k n) hw p 3 = ((lexWord k n).drop p).take 3 := by
      apply List.ext_getElem
      · simp; omega
      · intro j h₁ h₂
        have hj : j < 3 := by simpa using h₁
        simp only [cyclicSubword, List.getElem_ofFn, List.getElem_take, List.getElem_drop]
        congr 1
        exact Nat.mod_eq_of_lt (by omega)
    rw [hsub]
    constructor
    · rintro ⟨t, ht⟩
      have h := congrArg (List.take 3) ht
      simpa [List.take_left'] using h.symm
    · intro htake
      have happ := List.take_append_drop 3 ((lexWord k n).drop p)
      rw [htake] at happ
      exact ⟨_, happ⟩
  · -- Wrapping positions `p = L - 2` or `p = L - 1` cannot match `[a, b, c]` with `a ≠ b ≠ c`.
    have hnot1 : ¬ ([a, b, c] <+: (lexWord k n).drop p) := by
      intro hpre
      have hle := hpre.length_le
      simp only [List.length_cons, List.length_nil, List.length_drop] at hle
      omega
    have hnot2 : cyclicSubword (lexWord k n) hw p 3 ≠ [a, b, c] := by
      intro heq
      have hL3 : 3 ≤ (lexWord k n).length := by
        rw [hlen]
        have : 1 ≤ k ^ n := Nat.one_le_pow n k hk
        nlinarith
      have hLn : n ≤ (lexWord k n).length := by
        rw [hlen]
        exact Nat.le_mul_of_pos_right n (pow_pos hk n)
      have hget0 := congrArg (fun l ↦ l[0]?) heq
      have hget1 := congrArg (fun l ↦ l[1]?) heq
      have hget2 := congrArg (fun l ↦ l[2]?) heq
      simp only [cyclicSubword, List.getElem?_ofFn, Nat.reduceLT, ↓reduceDIte,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hget0 hget1 hget2
      have hcases : p = (lexWord k n).length - 2 ∨ p = (lexWord k n).length - 1 := by omega
      rcases hcases with hp2 | hp1
      · -- `p = L - 2`: positions `L - 2` and `L - 1` both equal `k - 1`, contradicting `a ≠ b`.
        have h0 : (p + 0) % (lexWord k n).length = (lexWord k n).length - n + (n - 2) := by
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        have h1 : (p + 1) % (lexWord k n).length = (lexWord k n).length - n + (n - 1) := by
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hv0 := hborder.2 (n - 2) (by omega)
        have hv1 := hborder.2 (n - 1) (by omega)
        rw [List.getElem?_eq_getElem (by omega)] at hv0 hv1
        have ha_eq : a = ⟨k - 1, by omega⟩ := by
          rw [← hget0]; simp only [h0]; exact Option.some.inj hv0
        have hb_eq : b = ⟨k - 1, by omega⟩ := by
          rw [← hget1]; simp only [h1]; exact Option.some.inj hv1
        exact hab (ha_eq.trans hb_eq.symm)
      · -- `p = L - 1`: positions `(L - 1 + 1) % L = 0` and `(L - 1 + 2) % L = 1` both equal `0`.
        have h1 : (p + 1) % (lexWord k n).length = 0 := by
          have : p + 1 = (lexWord k n).length := by omega
          rw [this, Nat.mod_self]
        have h2 : (p + 2) % (lexWord k n).length = 1 := by
          have : p + 2 = (lexWord k n).length + 1 := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have hv1 := hborder.1 0 (by omega)
        have hv2 := hborder.1 1 (by omega)
        rw [List.getElem?_eq_getElem (by omega)] at hv1 hv2
        have hb_eq : b = ⟨0, hk⟩ := by
          rw [← hget1]; simp only [h1]; exact Option.some.inj hv1
        have hc_eq : c = ⟨0, hk⟩ := by
          rw [← hget2]; simp only [h2]; exact Option.some.inj hv2
        exact hbc (hb_eq.trans hc_eq.symm)
    exact iff_of_false hnot1 hnot2

private theorem unitBlockCount_lexWord {k n : ℕ} (hk : 0 < k) (hn : 3 ≤ n) :
    unitBlockCount (lexWord k n) = n * (k - 1) ^ 2 * k ^ (n - 2) := by
  have hlen : (lexWord k n).length = n * k ^ n := length_lexWord k n
  have hL3 : 3 ≤ (lexWord k n).length := by
    rw [hlen]
    have : 1 ≤ k ^ n := Nat.one_le_pow n k hk
    nlinarith
  have hborder := lexWord_prefix_zero_and_suffix_max hk n
  rw [unitBlockCount_eq_card_filter]
  set w := lexWord k n
  set U := (Finset.univ : Finset (Fin w.length)).filter (fun i ↦ IsUnitBlock w i)
  -- Border positions `0` and `w.length - 1` cannot be unit blocks since `w` starts `0, 0` and ends
  -- `k - 1, k - 1`.
  have hmem_interior : ∀ i ∈ U, 0 < i.val ∧ i.val + 1 < w.length := by
    intro i hi
    have hu := (isUnitBlock_iff w i).mp (Finset.mem_filter.mp hi).2
    have hLn : n ≤ w.length := by
      rw [hlen]
      exact Nat.le_mul_of_pos_right n (pow_pos hk n)
    constructor
    · by_contra h0
      have hi0 : i.val = 0 := by omega
      have hneq := hu.2 (by omega)
      rw [hi0, hborder.1 0 (by omega), hborder.1 1 (by omega)] at hneq
      exact hneq rfl
    · by_contra hlast
      have hil : i.val = w.length - 1 := by omega
      have hneq := hu.1 (by omega)
      have hv1 : w[i.val - 1]? = some ⟨k - 1, by omega⟩ := by
        have : i.val - 1 = w.length - n + (n - 2) := by omega
        rw [this]; exact hborder.2 (n - 2) (by omega)
      have hv2 : w[i.val]? = some ⟨k - 1, by omega⟩ := by
        have : i.val = w.length - n + (n - 1) := by omega
        rw [this]; exact hborder.2 (n - 1) (by omega)
      rw [hv1, hv2] at hneq
      exact hneq rfl
  -- Partition `U` by the surrounding triple `(w[i-1], w[i], w[i+1])` with `a ≠ b ∧ b ≠ c`.
  set Triples := (Finset.univ : Finset (Fin k × Fin k × Fin k)).filter
    (fun t ↦ t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2)
  have hcard_Triples : Triples.card = k * (k - 1) ^ 2 := by
    have hbij : Triples.card =
        ∑ b : Fin k, ((Finset.univ.filter (· ≠ b)).card * (Finset.univ.filter (· ≠ b)).card) := by
      have hEq : Triples =
          Finset.univ.biUnion (fun b : Fin k ↦
            ((Finset.univ.filter (· ≠ b)) ×ˢ (Finset.univ.filter (· ≠ b))).image
              (fun ac ↦ (ac.1, b, ac.2))) := by
        ext ⟨a, b, c⟩
        simp only [Triples, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_image, Finset.mem_product, Prod.mk.injEq]
        constructor
        · rintro ⟨hab, hbc⟩
          exact ⟨b, ⟨a, c⟩, ⟨hab, hbc.symm⟩, rfl, rfl, rfl⟩
        · rintro ⟨b', ⟨a', c'⟩, ⟨ha', hc'⟩, rfl, rfl, rfl⟩
          exact ⟨ha', hc'.symm⟩
      rw [hEq, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.card_image_of_injective, Finset.card_product]
        intro ⟨a₁, c₁⟩ ⟨a₂, c₂⟩ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1 h.2.2
      · intro b₁ _ b₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        rcases Finset.mem_image.mp hx₁ with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hx₂ with ⟨_, _, heq⟩
        exact hne (congrArg (fun p ↦ p.2.1) heq).symm
    rw [hbij]
    have hne_card : ∀ b : Fin k, (Finset.univ.filter (fun x : Fin k ↦ x ≠ b)).card = k - 1 := by
      intro b
      have : Finset.univ.filter (fun x : Fin k ↦ x ≠ b) = Finset.univ.erase b := by
        ext x; simp [Finset.mem_erase]
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_fin]
    simp [hne_card, sq]
  let tripleOf (i : Fin w.length) : Fin k × Fin k × Fin k :=
    if h : 0 < i.val ∧ i.val + 1 < w.length then
      (w[i.val - 1]'(by omega), w[i.val]'i.isLt, w[i.val + 1]'h.2)
    else
      (⟨0, hk⟩, ⟨0, hk⟩, ⟨0, hk⟩)
  have hmaps : ∀ i ∈ U, tripleOf i ∈ Triples := by
    intro i hi
    have hint := hmem_interior i hi
    have hu := (isUnitBlock_iff w i).mp (Finset.mem_filter.mp hi).2
    simp only [tripleOf, hint, and_self, ↓reduceDIte, Triples, Finset.mem_filter, Finset.mem_univ,
      true_and]
    have hL := hu.1 hint.1
    have hR := hu.2 hint.2
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem i.isLt] at hL
    rw [List.getElem?_eq_getElem i.isLt, List.getElem?_eq_getElem hint.2] at hR
    exact ⟨fun h ↦ hL (congrArg some h), fun h ↦ hR (congrArg some h)⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfiber : ∀ t ∈ Triples,
      (U.filter (fun i ↦ tripleOf i = t)).card = n * k ^ (n - 3) := by
    rintro ⟨a, b, c⟩ ht
    rcases (Finset.mem_filter.mp ht).2 with ⟨hab, hbc⟩
    change a ≠ b at hab
    change b ≠ c at hbc
    rw [← occurrences_triple_lexWord hk hn hab hbc,
      occurrences_eq_card_range_length (by simp)]
    refine Finset.card_bij (fun i _ ↦ i.val - 1) ?_ ?_ ?_
    · intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hiU, htr⟩
      have hint := hmem_interior i hiU
      simp only [tripleOf, hint, and_self, ↓reduceDIte, Prod.mk.injEq] at htr
      rcases htr with ⟨ha, hb, hc⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
        change i.val - 1 < w.length; omega), ?_⟩
      have htake : (w.drop (i.val - 1)).take 3 = [a, b, c] := by
        apply List.ext_getElem
        · simp; omega
        · intro j hj₁ hj₂
          have hj : j < 3 := by simpa using hj₂
          rw [List.getElem_take, List.getElem_drop]
          rcases j with _ | _ | _ | j'
          · simpa using ha
          · simpa [show i.val - 1 + 1 = i.val by omega] using hb
          · simpa [show i.val - 1 + 2 = i.val + 1 by omega] using hc
          · omega
      have happ := List.take_append_drop 3 (w.drop (i.val - 1))
      rw [htake] at happ
      exact ⟨_, happ⟩
    · intro i₁ hi₁ i₂ hi₂ heq
      have h₁ := hmem_interior i₁ (Finset.mem_filter.mp hi₁).1
      have h₂ := hmem_interior i₂ (Finset.mem_filter.mp hi₂).1
      exact Fin.ext (by omega)
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpr, hpre⟩
      have hp_lt : p < w.length := Finset.mem_range.mp hpr
      have hplen : 3 ≤ w.length - p := by simpa using hpre.length_le
      have hp3 : p + 3 ≤ w.length := by omega
      rcases hpre with ⟨tail, htail⟩
      have hget : ∀ j (hj : j < 3), w[p + j]'(by omega) = ([a, b, c] : List (Fin k))[j]'hj := by
        intro j hj
        have h := congrArg (fun l ↦ l[j]?) htail
        have hpj : p + j < w.length := by omega
        rw [List.getElem?_append_left hj, List.getElem?_eq_getElem hj,
          List.getElem?_drop, List.getElem?_eq_getElem hpj] at h
        exact (Option.some.inj h).symm
      have h0 : w[p]'(by omega) = a := by exact hget 0 (by omega)
      have h1 : w[p + 1]'(by omega) = b := by exact hget 1 (by omega)
      have h2 : w[p + 2]'(by omega) = c := by exact hget 2 (by omega)
      refine ⟨⟨p + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (isUnitBlock_iff w ⟨p + 1, by omega⟩).mpr ⟨?_, ?_⟩⟩, ?_⟩,
        by dsimp only; omega⟩
      · intro _
        simp only [Nat.add_sub_cancel, List.getElem?_eq_getElem (show p < w.length by omega),
          List.getElem?_eq_getElem (show p + 1 < w.length by omega), h0, h1]
        exact fun h ↦ hab (Option.some.inj h)
      · intro _
        simp only [List.getElem?_eq_getElem (show p + 1 < w.length by omega),
          List.getElem?_eq_getElem (show p + 2 < w.length by omega), h1, h2]
        exact fun h ↦ hbc (Option.some.inj h)
      · have hint : 0 < p + 1 ∧ p + 1 + 1 < w.length := by omega
        simp only [tripleOf, hint, and_self, ↓reduceDIte, Nat.add_sub_cancel, h0, h1, h2]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, hcard_Triples]
  have hpow : k * k ^ (n - 3) = k ^ (n - 2) := by
    rw [← pow_succ']
    congr 1
    omega
  calc
    k * (k - 1) ^ 2 * (n * k ^ (n - 3)) = n * (k - 1) ^ 2 * (k * k ^ (n - 3)) := by ring
    _ = n * (k - 1) ^ 2 * k ^ (n - 2) := by rw [hpow]

/-- Exact integer count of blocks of length `1` in `w_n w̃_n` for `k ≥ 1` and `n ≥ 3`. -/
theorem unitBlockCount_blockWord_nat {k n : ℕ} (hk : 0 < k) (hn : 3 ≤ n) :
    unitBlockCount (blockWord k n) = 2 * n * (k - 1) ^ 2 * k ^ (n - 2) := by
  set w := lexWord k n
  have hlen : w.length = n * k ^ n := length_lexWord k n
  have hL3 : 3 ≤ w.length := by
    rw [hlen]
    have : 1 ≤ k ^ n := Nat.one_le_pow n k hk
    nlinarith
  have hborder := lexWord_prefix_zero_and_suffix_max hk n
  have hblk_len : (blockWord k n).length = 2 * w.length := by
    simp [blockWord_eq_append_reverse, two_mul, w]
  -- Helper: `blockWord k n` values on left half and right half.
  have hgetL : ∀ j, j < w.length → (blockWord k n)[j]? = w[j]? := fun j hj ↦ by
    rw [blockWord_eq_append_reverse]
    exact List.getElem?_append_left hj
  have hgetR : ∀ j, j < w.length →
      (blockWord k n)[w.length + j]? = w[w.length - 1 - j]? := by
    intro j hj
    rw [blockWord_eq_append_reverse, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, List.getElem?_reverse (by omega)]
  have hLn : n ≤ w.length := by
    rw [hlen]
    exact Nat.le_mul_of_pos_right n (pow_pos hk n)
  rw [unitBlockCount_eq_card_filter]
  set B := (Finset.univ : Finset (Fin (blockWord k n).length)).filter
    (fun i ↦ IsUnitBlock (blockWord k n) i)
  set BL := B.filter (fun i ↦ i.val < w.length)
  set BR := B.filter (fun i ↦ w.length ≤ i.val)
  have hdisj : Disjoint BL BR := by
    rw [Finset.disjoint_left]
    intro i h₁ h₂
    have := (Finset.mem_filter.mp h₁).2
    have := (Finset.mem_filter.mp h₂).2
    omega
  have hunion : B = BL ∪ BR := by
    ext i
    simp only [BL, BR, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hi
      by_cases hlt : i.val < w.length
      · exact Or.inl ⟨hi, hlt⟩
      · exact Or.inr ⟨hi, Nat.le_of_not_lt hlt⟩
    · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
  -- Show `BL.card = unitBlockCount w` and `BR.card = unitBlockCount w`.
  have hcard_L : BL.card = unitBlockCount w := by
    rw [unitBlockCount_eq_card_filter]
    refine Finset.card_bij (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
    · intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hiB, hilt⟩
      have hu := (isUnitBlock_iff (blockWord k n) i).mp (Finset.mem_filter.mp hiB).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (isUnitBlock_iff w ⟨i.val, hilt⟩).mpr ⟨?_, ?_⟩⟩
      · intro hpos
        have hL := hu.1 hpos
        rw [hgetL (i.val - 1) (by omega), hgetL i.val hilt] at hL
        exact hL
      · intro hlt1
        have hR := hu.2 (by omega)
        rw [hgetL i.val hilt, hgetL (i.val + 1) hlt1] at hR
        exact hR
    · intro i₁ _ i₂ _ h
      exact Fin.ext (congrArg (Fin.val : Fin w.length → ℕ) h)
    · intro j hj
      have hu := (isUnitBlock_iff w j).mp (Finset.mem_filter.mp hj).2
      -- `j` cannot be `w.length - 1` because `w` ends with `k - 1, k - 1`.
      have hj_lt : j.val + 1 < w.length := by
        by_contra hlast
        have hjeq : j.val = w.length - 1 := by omega
        have hneq := hu.1 (by omega)
        have hv1 : w[j.val - 1]? = some ⟨k - 1, by omega⟩ := by
          have : j.val - 1 = w.length - n + (n - 2) := by omega
          rw [this]; exact hborder.2 (n - 2) (by omega)
        have hv2 : w[j.val]? = some ⟨k - 1, by omega⟩ := by
          have : j.val = w.length - n + (n - 1) := by omega
          rw [this]; exact hborder.2 (n - 1) (by omega)
        rw [hv1, hv2] at hneq
        exact hneq rfl
      refine ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (isUnitBlock_iff (blockWord k n) ⟨j.val, by omega⟩).mpr ⟨?_, ?_⟩⟩,
        j.isLt⟩, rfl⟩
      · intro hpos
        rw [hgetL (j.val - 1) (by omega), hgetL j.val j.isLt]
        exact hu.1 hpos
      · intro _
        rw [hgetL j.val j.isLt, hgetL (j.val + 1) hj_lt]
        exact hu.2 hj_lt
  have hcard_R : BR.card = unitBlockCount w := by
    rw [unitBlockCount_eq_card_filter]
    refine Finset.card_bij (fun i hi ↦ ⟨2 * w.length - 1 - i.val, by
      have := (Finset.mem_filter.mp hi).2
      have := i.isLt
      omega⟩) ?_ ?_ ?_
    · intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hiB, hige⟩
      have hu := (isUnitBlock_iff (blockWord k n) i).mp (Finset.mem_filter.mp hiB).2
      have hilt : i.val < 2 * w.length := by omega
      -- `i` cannot be `w.length` since positions `w.length - 1` and `w.length` both equal `k - 1`.
      have higt : w.length < i.val := by
        by_contra hnot
        have hieq : i.val = w.length := by omega
        have hL := hu.1 (by omega)
        rw [hieq] at hL
        have hv1 : (blockWord k n)[w.length - 1]? = some ⟨k - 1, by omega⟩ := by
          rw [hgetL (w.length - 1) (by omega)]
          have : w.length - 1 = w.length - n + (n - 1) := by omega
          rw [this]; exact hborder.2 (n - 1) (by omega)
        have hv2 : (blockWord k n)[w.length]? = some ⟨k - 1, by omega⟩ := by
          have := hgetR 0 (by omega)
          simp only [Nat.add_zero, Nat.sub_zero] at this
          rw [this]
          have : w.length - 1 = w.length - n + (n - 1) := by omega
          rw [this]; exact hborder.2 (n - 1) (by omega)
        rw [hv1, hv2] at hL
        exact hL rfl
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (isUnitBlock_iff w ⟨2 * w.length - 1 - i.val, by omega⟩).mpr ⟨?_, ?_⟩⟩
      · intro hpos
        dsimp only at hpos ⊢
        have hR := hu.2 (by omega)
        have h1 : (blockWord k n)[i.val]? = w[2 * w.length - 1 - i.val]? := by
          have := hgetR (i.val - w.length) (by omega)
          have ha : w.length + (i.val - w.length) = i.val := by omega
          have hb : w.length - 1 - (i.val - w.length) = 2 * w.length - 1 - i.val := by omega
          rwa [ha, hb] at this
        have h2 : (blockWord k n)[i.val + 1]? = w[2 * w.length - 1 - i.val - 1]? := by
          have := hgetR (i.val + 1 - w.length) (by omega)
          have ha : w.length + (i.val + 1 - w.length) = i.val + 1 := by omega
          have hb : w.length - 1 - (i.val + 1 - w.length) = 2 * w.length - 1 - i.val - 1 := by
            omega
          rwa [ha, hb] at this
        rw [h1, h2] at hR
        exact hR.symm
      · intro hlt1
        dsimp only at hlt1 ⊢
        have hL := hu.1 (by omega)
        have h1 : (blockWord k n)[i.val - 1]? = w[2 * w.length - 1 - i.val + 1]? := by
          have := hgetR (i.val - 1 - w.length) (by omega)
          have ha : w.length + (i.val - 1 - w.length) = i.val - 1 := by omega
          have hb : w.length - 1 - (i.val - 1 - w.length) = 2 * w.length - 1 - i.val + 1 := by
            omega
          rwa [ha, hb] at this
        have h2 : (blockWord k n)[i.val]? = w[2 * w.length - 1 - i.val]? := by
          have := hgetR (i.val - w.length) (by omega)
          have ha : w.length + (i.val - w.length) = i.val := by omega
          have hb : w.length - 1 - (i.val - w.length) = 2 * w.length - 1 - i.val := by omega
          rwa [ha, hb] at this
        rw [h1, h2] at hL
        exact hL.symm
    · intro i₁ _ i₂ _ h
      have h₁ := i₁.isLt
      have h₂ := i₂.isLt
      have hval : 2 * w.length - 1 - i₁.val = 2 * w.length - 1 - i₂.val :=
        congrArg (Fin.val : Fin w.length → ℕ) h
      exact Fin.ext (by omega)
    · intro j hj
      have hu := (isUnitBlock_iff w j).mp (Finset.mem_filter.mp hj).2
      have hj_pos : 0 < j.val := by
        by_contra h0
        have hj0 : j.val = 0 := by omega
        have hneq := hu.2 (by omega)
        rw [hj0, hborder.1 0 (by omega), hborder.1 1 (by omega)] at hneq
        exact hneq rfl
      have hj_lt : j.val + 1 < w.length := by
        by_contra hlast
        have hjeq : j.val = w.length - 1 := by omega
        have hneq := hu.1 (by omega)
        have hv1 : w[j.val - 1]? = some ⟨k - 1, by omega⟩ := by
          have : j.val - 1 = w.length - n + (n - 2) := by omega
          rw [this]; exact hborder.2 (n - 2) (by omega)
        have hv2 : w[j.val]? = some ⟨k - 1, by omega⟩ := by
          have : j.val = w.length - n + (n - 1) := by omega
          rw [this]; exact hborder.2 (n - 1) (by omega)
        rw [hv1, hv2] at hneq
        exact hneq rfl
      set idx := 2 * w.length - 1 - j.val
      refine ⟨⟨idx, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,
          (isUnitBlock_iff (blockWord k n) ⟨idx, by omega⟩).mpr ⟨?_, ?_⟩⟩, by dsimp only; omega⟩,
        Fin.ext (show 2 * w.length - 1 - idx = j.val by omega)⟩
      · intro _
        have h1 : (blockWord k n)[idx - 1]? = w[j.val + 1]? := by
          have := hgetR (idx - 1 - w.length) (by omega)
          have ha : w.length + (idx - 1 - w.length) = idx - 1 := by omega
          have hb : w.length - 1 - (idx - 1 - w.length) = j.val + 1 := by omega
          rwa [ha, hb] at this
        have h2 : (blockWord k n)[idx]? = w[j.val]? := by
          have := hgetR (idx - w.length) (by omega)
          have ha : w.length + (idx - w.length) = idx := by omega
          have hb : w.length - 1 - (idx - w.length) = j.val := by omega
          rwa [ha, hb] at this
        rw [h1, h2]
        exact (hu.2 hj_lt).symm
      · intro _
        have h1 : (blockWord k n)[idx]? = w[j.val]? := by
          have := hgetR (idx - w.length) (by omega)
          have ha : w.length + (idx - w.length) = idx := by omega
          have hb : w.length - 1 - (idx - w.length) = j.val := by omega
          rwa [ha, hb] at this
        have h2 : (blockWord k n)[idx + 1]? = w[j.val - 1]? := by
          have := hgetR (idx + 1 - w.length) (by omega)
          have ha : w.length + (idx + 1 - w.length) = idx + 1 := by omega
          have hb : w.length - 1 - (idx + 1 - w.length) = j.val - 1 := by omega
          rwa [ha, hb] at this
        rw [h1, h2]
        exact (hu.1 hj_pos).symm
  rw [hunion, Finset.card_union_of_disjoint hdisj, hcard_L, hcard_R, unitBlockCount_lexWord hk hn]
  ring

/-- Lemma `lem:oddblocks` (`main.tex` lines 450–456): for `k ≥ 1` and `n ≥ 3`, the number of
blocks of length `1` in `w_n w̃_n` is `((k - 1)^2 / k^2) * |w_n w̃_n|`. -/
theorem unitBlockCount_blockWord {k n : ℕ} (hk : 0 < k) (hn : 3 ≤ n) :
    (unitBlockCount (blockWord k n) : ℝ) =
      (((k : ℝ) - 1) ^ 2 / (k : ℝ) ^ 2) * ((blockWord k n).length : ℝ) := by
  rw [unitBlockCount_blockWord_nat hk hn, length_blockWord]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one]
  have hpow : (k : ℝ) ^ n = (k : ℝ) ^ (n - 2) * (k : ℝ) ^ 2 := by
    rw [← pow_add]
    congr 1
    omega
  push_cast
  rw [hcast, hpow]
  field_simp

end Papers.arxiv_2205_00734
