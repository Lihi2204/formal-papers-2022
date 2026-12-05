module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, "Intertwining of
   Complementary Thue-Morse Factors", arXiv:2203.02917 (v1), https://arxiv.org/abs/2203.02917.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02917.BaseCases

import PaperLib.Combinatorics.Words.Antipower.ThueMorseOverlap

/-!
# Dyadic Scaling Law and Main Intertwining Classification Theorems

Proof of the dyadic synchronization and scaling laws and the main classification and realization
theorems from Section 2 of Jeffrey Shallit, *Intertwining of Complementary Thue-Morse Factors*
(`arXiv:2203.02917v1`).

Using `TauCeti.not_thueMorse_three_consec`, we establish parity synchronization for all factors of
length `m ≥ 4` and prove the four-branch dyadic scaling law for `n ≥ 2`:
`I(t[2i..2i+2n-1]) = I(t[i..i+n-1])` and `I(t[2i+b_i..2i+b_i+2n+b_n-1]) = I(t[i..i+n])` whenever
`(b_i, b_n) ≠ (0, 0)`. Strong induction on length then proves the six-case classification theorem
(`\label{main}`), `baabpat_iff_intertwiningSeq_eq_patBAAB`, `checkeach`, the length-`2` dichotomy,
`checklen`, and realization of all four periodic stems at every length `n ≥ 3`.

## Main declarations

- `Papers.«arxiv-2203.02917».not_odd_occ_of_even_slice`,
  `Papers.«arxiv-2203.02917».not_even_occ_of_odd_slice`,
  `Papers.«arxiv-2203.02917».infSlice_even_even_eq_iff`,
  `Papers.«arxiv-2203.02917».infSlice_even_odd_eq_iff`,
  `Papers.«arxiv-2203.02917».infSlice_odd_even_eq_iff`,
  `Papers.«arxiv-2203.02917».infSlice_odd_odd_eq_iff`: parity synchronization and dyadic
  slice-equality equivalences.
- `Papers.«arxiv-2203.02917».intertwiningSeq_infSlice_even_even`,
  `Papers.«arxiv-2203.02917».intertwiningSeq_infSlice_even_odd`,
  `Papers.«arxiv-2203.02917».intertwiningSeq_infSlice_odd_even`,
  `Papers.«arxiv-2203.02917».intertwiningSeq_infSlice_odd_odd`: dyadic scaling law for `n ≥ 2`.
- `Papers.«arxiv-2203.02917».intertwiningSeq_classification`,
  `Papers.«arxiv-2203.02917».baabpat_iff_intertwiningSeq_eq_patBAAB`,
  `Papers.«arxiv-2203.02917».checkeach`,
  `Papers.«arxiv-2203.02917».intertwiningSeq_of_length_two`: main six-case theorem (`\label{main}`)
  and length-`2` dichotomy.
- `Papers.«arxiv-2203.02917».checklen`,
  `Papers.«arxiv-2203.02917».exists_factor_of_length_with_repeatPattern`: realization of all four
  periodic patterns at every length `n ≥ 3`.

## Source correspondence

- `int-arxiv.tex`, lines 156–343 (`\label{main}`, `checkeach`, and
  length-`2` dichotomy): `intertwiningSeq_classification`,
  `baabpat_iff_intertwiningSeq_eq_patBAAB`, `checkeach`, `intertwiningSeq_of_length_two`.
- `int-arxiv.tex`, lines 345–359 (realization for `n ≥ 3` and
  `checklen`): `checklen`, `exists_factor_of_length_with_repeatPattern`.
-/

public section

namespace Papers.arxiv_2203_02917

open InfiniteWord TauCeti

/-! ### 1. Parity Synchronization and Dyadic Scaling for `n ≥ 2` -/

private lemma append_eq_append_iff {α : Type*} {u₁ u₂ v₁ v₂ : List α}
    (h : u₁.length = u₂.length) : u₁ ++ v₁ = u₂ ++ v₂ ↔ u₁ = u₂ ∧ v₁ = v₂ :=
  ⟨fun heq ↦ List.append_inj heq h, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩

private lemma thueMorse_not_three_consec (j : ℕ) :
    ¬ (thueMorse j = thueMorse (j + 1) ∧ thueMorse (j + 1) = thueMorse (j + 2)) := by
  rintro ⟨h01, h12⟩
  rcases Nat.even_or_odd' j with ⟨q, rfl | rfl⟩
  · rw [thueMorse_two_mul, thueMorse_two_mul_add_one] at h01
    cases thueMorse q <;> simp at h01
  · rw [show 2 * q + 1 + 1 = 2 * (q + 1) by omega,
      show 2 * q + 1 + 2 = 2 * (q + 1) + 1 by omega,
      thueMorse_two_mul, thueMorse_two_mul_add_one] at h12
    cases thueMorse (q + 1) <;> simp at h12

/-- No factor of length `m ≥ 4` occurring at an even index `2 * i` in `thueMorse` can occur (or
have its complement occur) at an odd index `2 * j + 1`. -/
theorem not_odd_occ_of_even_slice {i j m : ℕ} (hm : 4 ≤ m)
    (h : isOccOrCompl (InfiniteWord.infSlice thueMorse (2 * i) m) (2 * j + 1)) : False := by
  rw [isOccOrCompl_iff, length_infSlice, infSlice_bitCompl] at h
  have pair_opp : ∀ r : ℕ, 2 * r + 1 < m →
      thueMorse (2 * j + 1 + 2 * r) ≠ thueMorse (2 * j + 1 + (2 * r + 1)) := fun r hr ↦ by
    have extract : ∀ f : Bool → Bool,
        InfiniteWord.infSlice thueMorse (2 * j + 1) m =
          InfiniteWord.infSlice (fun k ↦ f (thueMorse k)) (2 * i) m →
        (∀ a : Bool, f (!a) ≠ f a) →
        thueMorse (2 * j + 1 + 2 * r) ≠ thueMorse (2 * j + 1 + (2 * r + 1)) := by
      intro f heq hf
      have e0 := congrArg (fun l ↦ l[2 * r]?) heq
      have e1 := congrArg (fun l ↦ l[2 * r + 1]?) heq
      rw [List.getElem?_eq_getElem (by simpa using by omega),
        List.getElem?_eq_getElem (by simpa using by omega),
        getElem_infSlice, getElem_infSlice] at e0
      rw [List.getElem?_eq_getElem (by simpa using hr),
        List.getElem?_eq_getElem (by simpa using hr),
        getElem_infSlice, getElem_infSlice] at e1
      rw [Option.some.inj e0, Option.some.inj e1,
        show 2 * i + 2 * r = 2 * (i + r) by omega,
        show 2 * i + (2 * r + 1) = 2 * (i + r) + 1 by omega,
        thueMorse_two_mul, thueMorse_two_mul_add_one]
      exact (hf (thueMorse (i + r))).symm
    rcases h with heq | heq
    · exact extract id heq (fun a ↦ by cases a <;> decide)
    · exact extract (!·) heq (fun a ↦ by cases a <;> decide)
  have c0 := pair_opp 0 (by omega)
  have c1 := pair_opp 1 (by omega)
  rw [Nat.add_zero, thueMorse_two_mul_add_one,
    show 2 * j + 1 + 1 = 2 * (j + 1) by omega, thueMorse_two_mul] at c0
  rw [show 2 * j + 1 + 2 * 1 = 2 * (j + 1) + 1 by omega, thueMorse_two_mul_add_one,
    show 2 * j + 1 + (2 * 1 + 1) = 2 * (j + 2) by omega, thueMorse_two_mul] at c1
  apply thueMorse_not_three_consec j
  exact ⟨by cases h_a : thueMorse j <;> cases h_b : thueMorse (j + 1) <;> simp_all,
    by cases h_a : thueMorse (j + 1) <;> cases h_b : thueMorse (j + 2) <;> simp_all⟩

/-- No factor of length `m ≥ 4` occurring at an odd index `2 * i + 1` in `thueMorse` can occur (or
have its complement occur) at an even index `2 * j`. -/
theorem not_even_occ_of_odd_slice {i j m : ℕ} (hm : 4 ≤ m)
    (h : isOccOrCompl (InfiniteWord.infSlice thueMorse (2 * i + 1) m) (2 * j)) : False := by
  refine not_odd_occ_of_even_slice (i := j) (j := i) hm ?_
  rw [isOccOrCompl_iff, length_infSlice] at h ⊢
  rcases h with heq | heq
  · exact Or.inl heq.symm
  · exact Or.inr (by simpa only [List.bitCompl_bitCompl] using (congrArg List.bitCompl heq).symm)

private lemma infSlice_two_mul_two_mul_eq_iff (f : Bool → Bool)
    (hf : ∀ a b, ((!a) = f (!b)) ↔ (a = f b)) (i j n : ℕ) :
    InfiniteWord.infSlice thueMorse (2 * j) (2 * n) =
      InfiniteWord.infSlice (fun k ↦ f (thueMorse k)) (2 * i) (2 * n) ↔
      InfiniteWord.infSlice thueMorse j n =
        InfiniteWord.infSlice (fun k ↦ f (thueMorse k)) i n := by
  constructor
  · intro h
    refine List.ext_getElem (by simp) fun r hr _ ↦ ?_
    rw [length_infSlice] at hr
    have e := congrArg (fun l ↦ l[2 * r]?) h
    rw [List.getElem?_eq_getElem (by simpa using by omega),
      List.getElem?_eq_getElem (by simpa using by omega),
      getElem_infSlice, getElem_infSlice] at e
    have b := Option.some.inj e
    rw [show 2 * j + 2 * r = 2 * (j + r) by omega,
      show 2 * i + 2 * r = 2 * (i + r) by omega,
      thueMorse_two_mul, thueMorse_two_mul] at b
    simpa [getElem_infSlice] using b
  · intro h
    refine List.ext_getElem (by simp) fun k hk _ ↦ ?_
    rw [length_infSlice] at hk
    rw [getElem_infSlice, getElem_infSlice]
    rcases Nat.even_or_odd' k with ⟨r, rfl | rfl⟩
    · have hr : r < n := by omega
      have e := congrArg (fun l ↦ l[r]?) h
      rw [List.getElem?_eq_getElem (by simpa using hr),
        List.getElem?_eq_getElem (by simpa using hr),
        getElem_infSlice, getElem_infSlice] at e
      simpa [show 2 * j + 2 * r = 2 * (j + r) by omega,
        show 2 * i + 2 * r = 2 * (i + r) by omega, thueMorse_two_mul] using Option.some.inj e
    · have hr : r < n := by omega
      have e := congrArg (fun l ↦ l[r]?) h
      rw [List.getElem?_eq_getElem (by simpa using hr),
        List.getElem?_eq_getElem (by simpa using hr),
        getElem_infSlice, getElem_infSlice] at e
      rw [show 2 * j + (2 * r + 1) = 2 * (j + r) + 1 by omega,
        show 2 * i + (2 * r + 1) = 2 * (i + r) + 1 by omega,
        thueMorse_two_mul_add_one, thueMorse_two_mul_add_one]
      exact (hf _ _).2 (Option.some.inj e)

private lemma infSlice_even_odd_fun_iff (f : Bool → Bool)
    (hf : ∀ a b, ((!a) = f (!b)) ↔ (a = f b)) (i j n : ℕ) :
    InfiniteWord.infSlice thueMorse (2 * j) (2 * n + 1) =
      InfiniteWord.infSlice (fun k ↦ f (thueMorse k)) (2 * i) (2 * n + 1) ↔
      InfiniteWord.infSlice thueMorse j (n + 1) =
        InfiniteWord.infSlice (fun k ↦ f (thueMorse k)) i (n + 1) := by
  rw [infSlice_add _ (2 * j) (2 * n) 1, infSlice_add _ (2 * i) (2 * n) 1,
    infSlice_add _ j n 1, infSlice_add _ i n 1,
    append_eq_append_iff (by simp), append_eq_append_iff (by simp),
    infSlice_two_mul_two_mul_eq_iff f hf i j n]
  simp [show 2 * j + 2 * n = 2 * (j + n) by omega,
    show 2 * i + 2 * n = 2 * (i + n) by omega, thueMorse_two_mul]

private lemma infSlice_odd_even_fun_iff (f : Bool → Bool)
    (hf : ∀ a b, ((!a) = f (!b)) ↔ (a = f b)) (i j : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    InfiniteWord.infSlice thueMorse (2 * j + 1) (2 * n) =
      InfiniteWord.infSlice (fun k ↦ f (thueMorse k)) (2 * i + 1) (2 * n) ↔
      InfiniteWord.infSlice thueMorse j (n + 1) =
        InfiniteWord.infSlice (fun k ↦ f (thueMorse k)) i (n + 1) := by
  have hsplit : 2 * n = 1 + (2 * (n - 1) + 1) := by omega
  rw [hsplit, infSlice_add _ (2 * j + 1) 1, infSlice_add _ (2 * i + 1) 1,
    append_eq_append_iff (by simp),
    show 2 * j + 1 + 1 = 2 * (j + 1) by omega, show 2 * i + 1 + 1 = 2 * (i + 1) by omega,
    infSlice_add _ (2 * (j + 1)) (2 * (n - 1)) 1,
    infSlice_add _ (2 * (i + 1)) (2 * (n - 1)) 1,
    append_eq_append_iff (by simp),
    infSlice_two_mul_two_mul_eq_iff f hf (i + 1) (j + 1) (n - 1)]
  have hn1 : n + 1 = 1 + ((n - 1) + 1) := by omega
  rw [hn1, infSlice_add _ j 1, infSlice_add _ i 1, append_eq_append_iff (by simp),
    infSlice_add _ (j + 1) (n - 1) 1, infSlice_add _ (i + 1) (n - 1) 1,
    append_eq_append_iff (by simp)]
  simp only [infSlice_one, List.cons.injEq, and_true, thueMorse_two_mul_add_one, hf,
    show 2 * (j + 1) + 2 * (n - 1) = 2 * (j + 1 + (n - 1)) by omega,
    show 2 * (i + 1) + 2 * (n - 1) = 2 * (i + 1 + (n - 1)) by omega, thueMorse_two_mul]

private lemma infSlice_odd_odd_fun_iff (f : Bool → Bool)
    (hf : ∀ a b, ((!a) = f (!b)) ↔ (a = f b)) (i j n : ℕ) :
    InfiniteWord.infSlice thueMorse (2 * j + 1) (2 * n + 1) =
      InfiniteWord.infSlice (fun k ↦ f (thueMorse k)) (2 * i + 1) (2 * n + 1) ↔
      InfiniteWord.infSlice thueMorse j (n + 1) =
        InfiniteWord.infSlice (fun k ↦ f (thueMorse k)) i (n + 1) := by
  have hsplit : 2 * n + 1 = 1 + 2 * n := by omega
  rw [hsplit, infSlice_add _ (2 * j + 1) 1 (2 * n), infSlice_add _ (2 * i + 1) 1 (2 * n),
    append_eq_append_iff (by simp),
    show 2 * j + 1 + 1 = 2 * (j + 1) by omega, show 2 * i + 1 + 1 = 2 * (i + 1) by omega,
    infSlice_two_mul_two_mul_eq_iff f hf (i + 1) (j + 1) n]
  have hn1 : n + 1 = 1 + n := by omega
  rw [hn1, infSlice_add _ j 1 n, infSlice_add _ i 1 n, append_eq_append_iff (by simp)]
  simp only [infSlice_one, List.cons.injEq, and_true, thueMorse_two_mul_add_one, hf]

/-- Equality of even-starting even-length Thue-Morse slices reduces to halving
`(2i, 2n) ↦ (i, n)`. -/
theorem infSlice_even_even_eq_iff (i j n : ℕ) :
    InfiniteWord.infSlice thueMorse (2 * j) (2 * n) =
      InfiniteWord.infSlice thueMorse (2 * i) (2 * n) ↔
      InfiniteWord.infSlice thueMorse j n = InfiniteWord.infSlice thueMorse i n :=
  infSlice_two_mul_two_mul_eq_iff id (fun a b ↦ by cases a <;> cases b <;> simp) i j n

/-- Equality of even-starting odd-length Thue-Morse slices reduces to `(2i, 2n+1) ↦ (i, n+1)`. -/
theorem infSlice_even_odd_eq_iff (i j n : ℕ) :
    InfiniteWord.infSlice thueMorse (2 * j) (2 * n + 1) =
      InfiniteWord.infSlice thueMorse (2 * i) (2 * n + 1) ↔
      InfiniteWord.infSlice thueMorse j (n + 1) = InfiniteWord.infSlice thueMorse i (n + 1) :=
  infSlice_even_odd_fun_iff id (fun a b ↦ by cases a <;> cases b <;> simp) i j n

/-- Equality of odd-starting even-length Thue-Morse slices (`1 ≤ n`) reduces to `(i, n+1)`. -/
theorem infSlice_odd_even_eq_iff (i j : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    InfiniteWord.infSlice thueMorse (2 * j + 1) (2 * n) =
      InfiniteWord.infSlice thueMorse (2 * i + 1) (2 * n) ↔
      InfiniteWord.infSlice thueMorse j (n + 1) = InfiniteWord.infSlice thueMorse i (n + 1) :=
  infSlice_odd_even_fun_iff id (fun a b ↦ by cases a <;> cases b <;> simp) i j hn

/-- Equality of odd-starting odd-length Thue-Morse slices reduces to `(2i+1, 2n+1) ↦ (i, n+1)`. -/
theorem infSlice_odd_odd_eq_iff (i j n : ℕ) :
    InfiniteWord.infSlice thueMorse (2 * j + 1) (2 * n + 1) =
      InfiniteWord.infSlice thueMorse (2 * i + 1) (2 * n + 1) ↔
      InfiniteWord.infSlice thueMorse j (n + 1) = InfiniteWord.infSlice thueMorse i (n + 1) :=
  infSlice_odd_odd_fun_iff id (fun a b ↦ by cases a <;> cases b <;> simp) i j n

private lemma intertwiningSeq_infSlice_of_dyadic {i₁ n₁ i₂ n₂ : ℕ} {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hiff : ∀ (f : Bool → Bool), (∀ a b, ((!a) = f (!b)) ↔ (a = f b)) → ∀ j,
      InfiniteWord.infSlice thueMorse (φ j) n₁ =
        InfiniteWord.infSlice (fun k ↦ f (thueMorse k)) i₁ n₁ ↔
        InfiniteWord.infSlice thueMorse j n₂ =
          InfiniteWord.infSlice (fun k ↦ f (thueMorse k)) i₂ n₂)
    (hsurj : ∀ k, isOccOrCompl (InfiniteWord.infSlice thueMorse i₁ n₁) k → ∃ j, φ j = k) :
    intertwiningSeq (InfiniteWord.infSlice thueMorse i₁ n₁) =
      intertwiningSeq (InfiniteWord.infSlice thueMorse i₂ n₂) := by
  refine intertwiningSeq_eq_of_strictMono_map ⟨i₁, by simp⟩ ⟨i₂, by simp⟩ hφ
    (fun j ↦ by
      simpa [length_infSlice] using hiff id (fun a b ↦ by cases a <;> cases b <;> simp) j)
    (fun j ↦ by
      simpa [length_infSlice, infSlice_bitCompl] using
        hiff (!·) (fun a b ↦ by cases a <;> cases b <;> simp) j)
    hsurj

/-- Dyadic scaling for `(2 * i, 2 * n)` (`n ≥ 2`): `I(t[2i .. 2i+2n-1]) = I(t[i .. i+n-1])`. -/
theorem intertwiningSeq_infSlice_even_even (i : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    intertwiningSeq (InfiniteWord.infSlice thueMorse (2 * i) (2 * n)) =
      intertwiningSeq (InfiniteWord.infSlice thueMorse i n) :=
  intertwiningSeq_infSlice_of_dyadic (φ := fun q ↦ 2 * q) (fun a b hab ↦ by dsimp; omega)
    (fun f hf j ↦ infSlice_two_mul_two_mul_eq_iff f hf i j n) fun k hk ↦ by
      rcases Nat.even_or_odd' k with ⟨q, rfl | rfl⟩
      · exact ⟨q, rfl⟩
      · exact False.elim (not_odd_occ_of_even_slice (by omega) hk)

/-- Dyadic scaling for `(2 * i, 2 * n + 1)` (`n ≥ 2`): `I(t[2i .. 2i+2n]) = I(t[i .. i+n])`. -/
theorem intertwiningSeq_infSlice_even_odd (i : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    intertwiningSeq (InfiniteWord.infSlice thueMorse (2 * i) (2 * n + 1)) =
      intertwiningSeq (InfiniteWord.infSlice thueMorse i (n + 1)) :=
  intertwiningSeq_infSlice_of_dyadic (φ := fun q ↦ 2 * q) (fun a b hab ↦ by dsimp; omega)
    (fun f hf j ↦ infSlice_even_odd_fun_iff f hf i j n) fun k hk ↦ by
      rcases Nat.even_or_odd' k with ⟨q, rfl | rfl⟩
      · exact ⟨q, rfl⟩
      · exact False.elim (not_odd_occ_of_even_slice (by omega) hk)

/-- Dyadic scaling for `(2 * i + 1, 2 * n)` (`n ≥ 2`): `I(t[2i+1 .. 2i+2n]) = I(t[i .. i+n])`. -/
theorem intertwiningSeq_infSlice_odd_even (i : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    intertwiningSeq (InfiniteWord.infSlice thueMorse (2 * i + 1) (2 * n)) =
      intertwiningSeq (InfiniteWord.infSlice thueMorse i (n + 1)) :=
  intertwiningSeq_infSlice_of_dyadic (φ := fun q ↦ 2 * q + 1) (fun a b hab ↦ by dsimp; omega)
    (fun f hf j ↦ infSlice_odd_even_fun_iff f hf i j (by omega)) fun k hk ↦ by
      rcases Nat.even_or_odd' k with ⟨q, rfl | rfl⟩
      · exact False.elim (not_even_occ_of_odd_slice (by omega) hk)
      · exact ⟨q, rfl⟩

/-- Dyadic scaling for `(2 * i + 1, 2 * n + 1)` (`n ≥ 2`):
`I(t[2i+1 .. 2i+2n+1]) = I(t[i .. i+n])`. -/
theorem intertwiningSeq_infSlice_odd_odd (i : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    intertwiningSeq (InfiniteWord.infSlice thueMorse (2 * i + 1) (2 * n + 1)) =
      intertwiningSeq (InfiniteWord.infSlice thueMorse i (n + 1)) :=
  intertwiningSeq_infSlice_of_dyadic (φ := fun q ↦ 2 * q + 1) (fun a b hab ↦ by dsimp; omega)
    (fun f hf j ↦ infSlice_odd_odd_fun_iff f hf i j n) fun k hk ↦ by
      rcases Nat.even_or_odd' k with ⟨q, rfl | rfl⟩
      · exact False.elim (not_even_occ_of_odd_slice (by omega) hk)
      · exact ⟨q, rfl⟩

/-! ### 2. Main Classification Theorem (`\label{main}`), `checkeach`, and Realization -/

/-- Every length-`2` Thue-Morse factor has intertwining sequence `(AB)^ω` or `(BA)^ω`. -/
theorem intertwiningSeq_of_length_two {x : List Bool}
    (hx : x ∈ oneSidedLanguageOfLength thueMorse 2) :
    intertwiningSeq x = patAB ∨ intertwiningSeq x = patBA := by
  obtain ⟨i, rfl⟩ := hx
  rw [infSlice_two_eq_pair]
  cases thueMorse i <;> cases thueMorse (i + 1)
  · exact Or.inr intertwiningSeq_00
  · exact Or.inl intertwiningSeq_01
  · exact Or.inr intertwiningSeq_10
  · exact Or.inl intertwiningSeq_11

private lemma intertwiningSeq_of_length_three (i : ℕ) :
    ∃ p : RepeatPattern, intertwiningSeq (InfiniteWord.infSlice thueMorse i 3) = p.toSeq := by
  have hnc := thueMorse_not_three_consec i
  rw [infSlice_three_eq_triple]
  cases h0 : thueMorse i <;> cases h1 : thueMorse (i + 1) <;> cases h2 : thueMorse (i + 2)
  · exact False.elim (hnc ⟨by rw [h0, h1], by rw [h1, h2]⟩)
  · exact ⟨.BA, by simpa using intertwiningSeq_001⟩
  · exact ⟨.BAAB, by simpa using intertwiningSeq_010⟩
  · exact ⟨.AB, by simpa using intertwiningSeq_011⟩
  · exact ⟨.BA, by simpa using intertwiningSeq_100⟩
  · exact ⟨.ABBA, by simpa using intertwiningSeq_101⟩
  · exact ⟨.AB, by simpa using intertwiningSeq_110⟩
  · exact False.elim (hnc ⟨by rw [h0, h1], by rw [h1, h2]⟩)

/-- Every Thue-Morse slice of length `n ≥ 2` has intertwining sequence `p^ω` for a unique
`p ∈ {AB, BA, ABBA, BAAB}`. -/
theorem exists_repeatPattern_infSlice (i : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    ∃ p : RepeatPattern, intertwiningSeq (InfiniteWord.infSlice thueMorse i n) = p.toSeq := by
  induction n using Nat.strongRecOn generalizing i with
  | ind n ih =>
    by_cases hn2 : n = 2
    · subst hn2
      rcases intertwiningSeq_of_length_two ⟨i, rfl⟩ with h | h
      · exact ⟨.AB, by simpa using h⟩
      · exact ⟨.BA, by simpa using h⟩
    · by_cases hn3 : n = 3
      · subst hn3; exact intertwiningSeq_of_length_three i
      · have hn4 : 4 ≤ n := by omega
        rcases Nat.even_or_odd' i with ⟨qi, rfl | rfl⟩ <;>
          rcases Nat.even_or_odd' n with ⟨qn, rfl | rfl⟩
        · rw [intertwiningSeq_infSlice_even_even qi (by omega)]
          exact ih qn (by omega) qi (by omega)
        · rw [intertwiningSeq_infSlice_even_odd qi (by omega)]
          exact ih (qn + 1) (by omega) qi (by omega)
        · rw [intertwiningSeq_infSlice_odd_even qi (by omega)]
          exact ih (qn + 1) (by omega) qi (by omega)
        · rw [intertwiningSeq_infSlice_odd_odd qi (by omega)]
          exact ih (qn + 1) (by omega) qi (by omega)

/-- Main classification (`\label{main}`): for every finite nonempty factor `x` of `thueMorse`,
`intertwiningSeq x` is one of `thueMorseAB`, `thueMorseBA`, `patAB`, `patBA`, `patABBA`, `patBAAB`,
with `thueMorseAB` occurring iff `x = [false]` and `thueMorseBA` occurring iff `x = [true]`. -/
theorem intertwiningSeq_classification {x : List Bool}
    (hx : x ∈ oneSidedWordFactors thueMorse) (hne : x ≠ []) :
    (intertwiningSeq x = thueMorseAB ∨ intertwiningSeq x = thueMorseBA ∨
      intertwiningSeq x = patAB ∨ intertwiningSeq x = patBA ∨
      intertwiningSeq x = patABBA ∨ intertwiningSeq x = patBAAB) ∧
      (intertwiningSeq x = thueMorseAB ↔ x = [false]) ∧
      (intertwiningSeq x = thueMorseBA ↔ x = [true]) := by
  have hlen_pos : 0 < x.length := List.length_pos_iff.2 hne
  by_cases hlen1 : x.length = 1
  · obtain ⟨b, rfl⟩ : ∃ b, x = [b] := List.length_eq_one_iff.1 hlen1
    cases b
    · refine ⟨Or.inl intertwiningSeq_zero_singleton, ⟨fun _ ↦ rfl,
        fun _ ↦ intertwiningSeq_zero_singleton⟩, ⟨fun h ↦ ?_, fun h ↦ by cases h⟩⟩
      exact False.elim (thueMorseAB_ne_thueMorseBA (intertwiningSeq_zero_singleton.symm.trans h))
    · refine ⟨Or.inr (Or.inl intertwiningSeq_one_singleton),
        ⟨fun h ↦ ?_, fun h ↦ by cases h⟩,
        ⟨fun _ ↦ rfl, fun _ ↦ intertwiningSeq_one_singleton⟩⟩
      exact False.elim
        (thueMorseAB_ne_thueMorseBA.symm (intertwiningSeq_one_singleton.symm.trans h))
  · have hlen2 : 2 ≤ x.length := by omega
    obtain ⟨i, hi⟩ := hx
    obtain ⟨p, hp⟩ := exists_repeatPattern_infSlice i hlen2
    rw [hi] at hp
    have hne_tmAB : intertwiningSeq x ≠ thueMorseAB := by
      rw [hp]; exact (thueMorseAB_ne_repeatPattern p).symm
    have hne_tmBA : intertwiningSeq x ≠ thueMorseBA := by
      rw [hp]; exact (thueMorseBA_ne_repeatPattern p).symm
    have hx_ne0 : x ≠ [false] := fun h ↦ by rw [h] at hlen2; simp at hlen2
    have hx_ne1 : x ≠ [true] := fun h ↦ by rw [h] at hlen2; simp at hlen2
    refine ⟨?_, ⟨fun h ↦ False.elim (hne_tmAB h), fun h ↦ False.elim (hx_ne0 h)⟩,
      ⟨fun h ↦ False.elim (hne_tmBA h), fun h ↦ False.elim (hx_ne1 h)⟩⟩
    cases p <;> simp_all

/-- Exact logical equivalence between `baabpat(i, n)` and `I(t[i..i+n-1]) = (BAAB)^ω` over all
`(i, n)`. -/
theorem baabpat_iff_intertwiningSeq_eq_patBAAB (i n : ℕ) :
    baabpat i n ↔ 0 < n ∧ intertwiningSeq (InfiniteWord.infSlice thueMorse i n) = patBAAB := by
  refine ⟨fun hba ↦ ?_, fun ⟨hn, hseq⟩ ↦ baabpat_of_intertwiningSeq_eq_patBAAB hn hseq⟩
  have hba' := hba; rw [baabpat_def] at hba'
  obtain ⟨hn, hnotabf, htrip⟩ := hba'
  refine ⟨hn, ?_⟩
  let x := InfiniteWord.infSlice thueMorse i n
  have hx : x ∈ oneSidedWordFactors thueMorse := ⟨i, by simp [x]⟩
  have hne : x ≠ [] := List.length_pos_iff.1 (by simpa [x] using hn)
  have not_alt_triple : ∀ s : ℕ → IntertwiningLetter,
      (s 0 = .A ∧ s 1 = .B ∧ s 2 = .A) ∨ (s 0 = .B ∧ s 1 = .A ∧ s 2 = .B) →
      intertwiningSeq x ≠ s := by
    intro s hs hseq
    have hc1 : consec i (occPos x 0) (occPos x 1) n :=
      (consec_iff_exists_occPos i _ _ n).2 ⟨0, rfl, rfl⟩
    have hc2_i : consec i (occPos x 1) (occPos x 2) n :=
      (consec_iff_exists_occPos i _ _ n).2 ⟨1, rfl, rfl⟩
    have hc1_d := hc1; rw [consec_def] at hc1_d
    have hc2_d := hc2_i; rw [consec_def] at hc2_d
    have hc2 : consec (occPos x 0) (occPos x 1) (occPos x 2) n := by
      rw [consec_def]
      exact ⟨hc2_d.1, (either_congr_left hc1_d.2.1).2 hc2_d.2.1,
        (either_congr_left hc1_d.2.1).2 hc2_d.2.2.1, fun r hr hre ↦
          hc2_d.2.2.2 r hr ((either_congr_left hc1_d.2.1).1 hre)⟩
    have htr := htrip _ _ _ ⟨hc1, hc2⟩
    rw [baa_def, aab_def, abb_def, bba_def] at htr
    have toA : ∀ r, feq i (occPos x r) n → s r = .A := fun r hr ↦ by
      rw [← hseq]; exact (intertwiningSeq_eq_A_iff x r).2
        (by simpa [x] using (feq_iff_infSlice_eq i _ n).1 hr)
    have toB : ∀ r, feqc i (occPos x r) n → s r = .B := fun r hr ↦ by
      rw [← hseq]; exact (intertwiningSeq_eq_B_iff hx hne r).2
        (by simpa [x] using (feqc_iff_infSlice_eq_bitCompl i _ n).1 hr)
    rcases htr with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ <;>
      rcases hs with ⟨s0, s1, s2⟩ | ⟨s0, s1, s2⟩
    · have := toB 0 ha; rw [s0] at this; exact IntertwiningLetter.noConfusion this
    · have := toA 2 hc; rw [s2] at this; exact IntertwiningLetter.noConfusion this
    · have := toA 1 hb; rw [s1] at this; exact IntertwiningLetter.noConfusion this
    · have := toA 0 ha; rw [s0] at this; exact IntertwiningLetter.noConfusion this
    · have := toB 2 hc; rw [s2] at this; exact IntertwiningLetter.noConfusion this
    · have := toA 0 ha; rw [s0] at this; exact IntertwiningLetter.noConfusion this
    · have := toB 0 ha; rw [s0] at this; exact IntertwiningLetter.noConfusion this
    · have := toB 1 hb; rw [s1] at this; exact IntertwiningLetter.noConfusion this
  have not_n1 : n ≠ 1 := by
    intro hn1; subst hn1
    have h5 : thueMorse 5 = false := thueMorse_small_vals.2.2.2.2.2.1
    have h6 : thueMorse 6 = false := thueMorse_small_vals.2.2.2.2.2.2.1
    have h10 : thueMorse 10 = false := by simpa [h5] using thueMorse_two_mul 5
    have h11 : thueMorse 11 = true := by simpa [h5] using thueMorse_two_mul_add_one 5
    have h12 : thueMorse 12 = false := by simpa [h6] using thueMorse_two_mul 6
    have hc1 : consec i 10 11 1 :=
      (consec_iff_exists_occPos i 10 11 1).2 ⟨10, by simp [occPos_singleton_bool],
        by simp [occPos_singleton_bool]⟩
    have hc2_i : consec i 11 12 1 :=
      (consec_iff_exists_occPos i 11 12 1).2 ⟨11, by simp [occPos_singleton_bool],
        by simp [occPos_singleton_bool]⟩
    have hc1_d := hc1; rw [consec_def] at hc1_d
    have hc2_d := hc2_i; rw [consec_def] at hc2_d
    have hc2 : consec 10 11 12 1 := by
      rw [consec_def]
      exact ⟨hc2_d.1, (either_congr_left hc1_d.2.1).2 hc2_d.2.1,
        (either_congr_left hc1_d.2.1).2 hc2_d.2.2.1, fun r hr hre ↦
          hc2_d.2.2.2 r hr ((either_congr_left hc1_d.2.1).1 hre)⟩
    have htr := htrip 10 11 12 ⟨hc1, hc2⟩
    rw [baa_def, aab_def, abb_def, bba_def] at htr
    simp only [feq_def, feqc_def] at htr
    rcases htr with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
    · have b1 := hb 0 (by omega); have b2 := hc 0 (by omega)
      simp only [Nat.add_zero, h11, h12] at b1 b2; rw [b1] at b2; exact Bool.noConfusion b2
    · have b0 := ha 0 (by omega); have b1 := hb 0 (by omega)
      simp only [Nat.add_zero, h10, h11] at b0 b1; rw [b0] at b1; exact Bool.noConfusion b1
    · have b1 := hb 0 (by omega); have b2 := hc 0 (by omega)
      simp only [Nat.add_zero, h11, h12] at b1 b2; cases thueMorse (i + 0) <;> simp_all
    · have b0 := ha 0 (by omega); have b1 := hb 0 (by omega)
      simp only [Nat.add_zero, h10, h11] at b0 b1; cases thueMorse (i + 0) <;> simp_all
  have hn2 : 2 ≤ n := by omega
  obtain ⟨p, hp⟩ := exists_repeatPattern_infSlice i hn2
  cases p with
  | AB =>
    simp only [RepeatPattern.toSeq_AB] at hp
    exact False.elim (not_alt_triple patAB (Or.inl ⟨by simp, by simp, by simp⟩) hp)
  | BA =>
    simp only [RepeatPattern.toSeq_BA] at hp
    exact False.elim (not_alt_triple patBA (Or.inr ⟨by simp, by simp, by simp⟩) hp)
  | ABBA =>
    simp only [RepeatPattern.toSeq_ABBA] at hp
    exact False.elim (hnotabf ((abfirst_iff_first_two_AB hn).2
      ⟨(congrFun hp 0).trans (by simp), (congrFun hp 1).trans (by simp)⟩))
  | BAAB =>
    simpa using hp

/-- Section 2 universal Walnut assertion `checkeach`: for all `i` and all `n ≥ 2`, one of
`abpat(i, n)`, `bapat(i, n)`, `abbapat(i, n)`, or `baabpat(i, n)` holds. -/
theorem checkeach (i : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    abpat i n ∨ bapat i n ∨ abbapat i n ∨ baabpat i n := by
  obtain ⟨p, hp⟩ := exists_repeatPattern_infSlice i hn
  cases p
  · simp only [RepeatPattern.toSeq_AB] at hp
    exact Or.inl ((abpat_iff_intertwiningSeq_eq_patAB i n).2 ⟨by omega, hp⟩)
  · simp only [RepeatPattern.toSeq_BA] at hp
    exact Or.inr (Or.inl ((bapat_iff_intertwiningSeq_eq_patBA i n).2 ⟨by omega, hp⟩))
  · simp only [RepeatPattern.toSeq_ABBA] at hp
    exact Or.inr (Or.inr (Or.inl ((abbapat_iff_intertwiningSeq_eq_patABBA i n).2 ⟨by omega, hp⟩)))
  · simp only [RepeatPattern.toSeq_BAAB] at hp
    exact Or.inr (Or.inr (Or.inr ((baabpat_iff_intertwiningSeq_eq_patBAAB i n).2 ⟨by omega, hp⟩)))

/-- Section 2 realization assertion `checklen`: for every `n ≥ 3`, there exist starting indices
`i, j, k, l` witnessing all four patterns `abpat`, `bapat`, `abbapat`, and `baabpat` at length
`n`. -/
theorem checklen {n : ℕ} (hn : 3 ≤ n) :
    ∃ i j k l : ℕ, abpat i n ∧ bapat j n ∧ abbapat k n ∧ baabpat l n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn3 : n = 3
    · subst hn3
      obtain ⟨h0, h1, h2, _, h4, h5, h6, _⟩ := thueMorse_small_vals
      refine ⟨0, 4, 2, 3, ?_, ?_, alloccur.2.2.1, alloccur.2.2.2⟩
      · rw [abpat_iff_intertwiningSeq_eq_patAB]
        have s03 : InfiniteWord.infSlice thueMorse 0 3 = [false, true, true] := by
          rw [infSlice_three_eq_triple]; simp [h0, h1, h2]
        exact ⟨by omega, by rw [s03, intertwiningSeq_011]⟩
      · rw [bapat_iff_intertwiningSeq_eq_patBA]
        have s43 : InfiniteWord.infSlice thueMorse 4 3 = [true, false, false] := by
          rw [infSlice_three_eq_triple]; simp [h4, h5, h6]
        exact ⟨by omega, by rw [s43, intertwiningSeq_100]⟩
    · by_cases hn4 : n = 4
      · subst hn4
        refine ⟨0, 4, 5, 7, ?_, ?_, ?_, ?_⟩
        · rw [abpat_iff_intertwiningSeq_eq_patAB]
          exact ⟨by omega, (intertwiningSeq_infSlice_even_even 0 (by omega : 2 ≤ 2)).trans
            ((abpat_iff_intertwiningSeq_eq_patAB 0 2).1 abpat_zero_two).2⟩
        · rw [bapat_iff_intertwiningSeq_eq_patBA]
          have s22 : InfiniteWord.infSlice thueMorse 2 2 = [true, false] := by
            obtain ⟨_, _, h2, h3, _, _, _, _⟩ := thueMorse_small_vals
            rw [infSlice_two_eq_pair]; simp [h2, h3]
          exact ⟨by omega, (intertwiningSeq_infSlice_even_even 2 (by omega : 2 ≤ 2)).trans
            (by rw [s22, intertwiningSeq_10])⟩
        · rw [abbapat_iff_intertwiningSeq_eq_patABBA]
          exact ⟨by omega, (intertwiningSeq_infSlice_odd_even 2 (by omega : 2 ≤ 2)).trans
            ((abbapat_iff_intertwiningSeq_eq_patABBA 2 3).1 alloccur.2.2.1).2⟩
        · rw [baabpat_iff_intertwiningSeq_eq_patBAAB]
          exact ⟨by omega, (intertwiningSeq_infSlice_odd_even 3 (by omega : 2 ≤ 2)).trans
            ((baabpat_iff_intertwiningSeq_eq_patBAAB 3 3).1 alloccur.2.2.2).2⟩
      · have hn5 : 5 ≤ n := by omega
        rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
        · obtain ⟨i, j, k, l, hi, hj, hk, hl⟩ := ih m (by omega) (by omega)
          refine ⟨2 * i, 2 * j, 2 * k, 2 * l, ?_, ?_, ?_, ?_⟩
          · rw [abpat_iff_intertwiningSeq_eq_patAB] at hi ⊢
            exact ⟨by omega, (intertwiningSeq_infSlice_even_even i (by omega)).trans hi.2⟩
          · rw [bapat_iff_intertwiningSeq_eq_patBA] at hj ⊢
            exact ⟨by omega, (intertwiningSeq_infSlice_even_even j (by omega)).trans hj.2⟩
          · rw [abbapat_iff_intertwiningSeq_eq_patABBA] at hk ⊢
            exact ⟨by omega, (intertwiningSeq_infSlice_even_even k (by omega)).trans hk.2⟩
          · rw [baabpat_iff_intertwiningSeq_eq_patBAAB] at hl ⊢
            exact ⟨by omega, (intertwiningSeq_infSlice_even_even l (by omega)).trans hl.2⟩
        · obtain ⟨i, j, k, l, hi, hj, hk, hl⟩ := ih (m + 1) (by omega) (by omega)
          refine ⟨2 * i, 2 * j, 2 * k, 2 * l, ?_, ?_, ?_, ?_⟩
          · rw [abpat_iff_intertwiningSeq_eq_patAB] at hi ⊢
            exact ⟨by omega, (intertwiningSeq_infSlice_even_odd i (by omega)).trans hi.2⟩
          · rw [bapat_iff_intertwiningSeq_eq_patBA] at hj ⊢
            exact ⟨by omega, (intertwiningSeq_infSlice_even_odd j (by omega)).trans hj.2⟩
          · rw [abbapat_iff_intertwiningSeq_eq_patABBA] at hk ⊢
            exact ⟨by omega, (intertwiningSeq_infSlice_even_odd k (by omega)).trans hk.2⟩
          · rw [baabpat_iff_intertwiningSeq_eq_patBAAB] at hl ⊢
            exact ⟨by omega, (intertwiningSeq_infSlice_even_odd l (by omega)).trans hl.2⟩

/-- Realization theorem from Section 2: for every `n ≥ 3` and every repeating pattern stem
`p ∈ {AB, BA, ABBA, BAAB}`, there exists a length-`n` factor `x` of `thueMorse` whose intertwining
sequence is `p^ω`. -/
theorem exists_factor_of_length_with_repeatPattern {n : ℕ} (hn : 3 ≤ n) (p : RepeatPattern) :
    ∃ x ∈ oneSidedLanguageOfLength thueMorse n, intertwiningSeq x = p.toSeq := by
  obtain ⟨i, j, k, l, hi, hj, hk, hl⟩ := checklen hn
  cases p
  · exact ⟨_, ⟨i, rfl⟩, by simpa using ((abpat_iff_intertwiningSeq_eq_patAB i n).1 hi).2⟩
  · exact ⟨_, ⟨j, rfl⟩, by simpa using ((bapat_iff_intertwiningSeq_eq_patBA j n).1 hj).2⟩
  · exact ⟨_, ⟨k, rfl⟩, by simpa using ((abbapat_iff_intertwiningSeq_eq_patABBA k n).1 hk).2⟩
  · exact ⟨_, ⟨l, rfl⟩, by simpa using ((baabpat_iff_intertwiningSeq_eq_patBAAB l n).1 hl).2⟩

end Papers.arxiv_2203_02917
