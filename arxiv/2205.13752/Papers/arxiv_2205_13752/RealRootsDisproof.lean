module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Teimoori Faal, "On Lyndon-Word
   Representable Graphs", arXiv:2205.13752, https://arxiv.org/abs/2205.13752. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_13752.StirlingAndConjectures
public import Mathlib.NumberTheory.Divisors

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Nat.Choose.Sum

/-!
# Witt's Lyndon-Word Counting Identity and Disproof of the Real-Roots Conjecture

Proves Witt's divisor-sum identity for Lyndon words over any finite linearly ordered alphabet,
evaluates `S_7(x)` at `(N, n) = (7, 4)`, and unconditionally disproves
`GeneralizedStirlingRealRootsConjecture` (`main.tex:449-454`) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2205.13752».sum_divisors_mul_card_lyndonWords`:
  Witt's identity `∑ d ∈ m.divisors, d * (List.lyndonWords α d).card = Fintype.card α ^ m`.
- `Papers.«arxiv-2205.13752».card_lyndonWords_fin4_le_seven`:
  exact Lyndon word counts `(4, 6, 20, 60, 204, 670, 2340)` over `Fin 4` for `1 ≤ d ≤ 7`.
- `Papers.«arxiv-2205.13752».genStirlingStrict_seven_four`,
  `Papers.«arxiv-2205.13752».genStirlingPoly_seven_four`:
  exact coefficients `(0, 2340, 5104, 3724, 1040, 80, 0, 0)` and factorization of `S_7(x)` at
  `n = 4`.
- `Papers.«arxiv-2205.13752».not_splits_cubic_seven_four`,
  `Papers.«arxiv-2205.13752».not_splits_genStirlingPoly_seven_four`,
  `Papers.«arxiv-2205.13752».not_generalizedStirlingRealRootsConjecture`:
  unconditional disproof of real-rootedness at `(N, n) = (7, 4)` and refutation of
  `GeneralizedStirlingRealRootsConjecture`.
-/

public section

namespace Papers.arxiv_2205_13752

open List Polynomial

/-! ### Witt's Lyndon-Word Counting Identity -/

section WittIdentity

private lemma wordPow_rotate {α : Type*} (u : List α) (q g : ℕ) :
    (u.wordPow q).rotate g = (u.rotate g).wordPow q := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  · rcases eq_or_ne u [] with rfl | hu
    · simp only [List.rotate_nil, List.wordPow_nil]
    · refine List.ext_getElem (by simp) fun i _ _ ↦ ?_
      rw [List.getElem_rotate, List.getElem_wordPow, List.getElem_wordPow, List.getElem_rotate]
      congr 1; rw [List.length_wordPow, List.length_rotate,
        Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left u.length q), Nat.mod_add_mod]

private lemma wordPow_take {α : Type*} (u : List α) {q : ℕ} (hq : 1 ≤ q) :
    (u.wordPow q).take u.length = u := by
  obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_le' hq; rw [List.wordPow_succ, List.take_left]

private lemma wordPow_rotate_eq_iff {α : Type*} {u : List α} {q g : ℕ} (hq : 1 ≤ q) :
    (u.wordPow q).rotate g = u.wordPow q ↔ u.rotate g = u := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [wordPow_rotate, h]⟩
  rw [wordPow_rotate] at h
  have ht := congrArg (List.take u.length) h
  have hlen : (u.rotate g).length = u.length := List.length_rotate u g
  rw [← hlen, wordPow_take _ hq, hlen, wordPow_take _ hq] at ht; exact ht

private lemma rotate_eq_of_rotate_add_eq {α : Type*} {w : List α} {a b : ℕ}
    (h : w.rotate (a + b) = w.rotate a) : w.rotate b = w := by
  rcases Nat.eq_zero_or_pos w.length with h0 | hpos
  · simp [List.length_eq_zero_iff.mp h0]
  · have hstep := congrArg (fun l ↦ l.rotate (w.length - a % w.length)) h
    rw [List.rotate_rotate, List.rotate_rotate] at hstep
    have hmod : (a + (w.length - a % w.length)) % w.length = 0 := by
      rw [← Nat.mod_add_mod, Nat.add_sub_cancel' (Nat.mod_lt a hpos).le, Nat.mod_self]
    have hmod2 : (a + b + (w.length - a % w.length)) % w.length = b % w.length := by
      rw [Nat.add_right_comm, ← Nat.mod_add_mod, hmod, Nat.zero_add]
    rw [← List.rotate_mod w (a + b + _), hmod2, List.rotate_mod,
      ← List.rotate_mod w (a + _), hmod, List.rotate_zero] at hstep
    exact hstep

private lemma rotate_mul_eq_self {α : Type*} {w : List α} {d : ℕ}
    (h : w.rotate d = w) : ∀ k : ℕ, w.rotate (d * k) = w
  | 0 => by simp
  | k + 1 => by rw [Nat.mul_succ, ← List.rotate_rotate, rotate_mul_eq_self h k, h]

private lemma rotate_gcd_eq_self {α : Type*} {w : List α} :
    ∀ a b : ℕ, w.rotate a = w → w.rotate b = w → w.rotate (Nat.gcd a b) = w := by
  intro a; induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro b ha hb
    rcases Nat.eq_zero_or_pos a with rfl | hpos
    · simpa using hb
    · rw [Nat.gcd_rec]
      have hmod : w.rotate (b % a) = w := by
        calc w.rotate (b % a) = (w.rotate (a * (b / a))).rotate (b % a) := by
              rw [rotate_mul_eq_self ha]
          _ = w := by rw [List.rotate_rotate, Nat.div_add_mod, hb]
      exact ih (b % a) (Nat.mod_lt b hpos) a hmod ha

private lemma eq_wordPow_take_of_dvd {α : Type*} {w : List α} {d : ℕ}
    (hd : 0 < d) (hdvd : d ∣ w.length) (hrot : w.rotate d = w) :
    w = (w.take d).wordPow (w.length / d) := by
  rcases Nat.eq_zero_or_pos w.length with hw0 | hwpos
  · rw [List.length_eq_zero_iff.mp hw0]; simp
  · have htle : d ≤ w.length := Nat.le_of_dvd hwpos hdvd
    have htl : (w.take d).length = d := List.length_take_of_le htle
    refine List.ext_getElem (by rw [List.length_wordPow, htl, Nat.div_mul_cancel hdvd])
      fun i hi₁ _ ↦ ?_
    rw [List.getElem_wordPow]; simp only [htl, List.getElem_take]
    have hidx : i % d < w.length := (Nat.mod_lt i hd).trans_le htle
    have hget : (w.rotate (d * (i / d)))[i % d]'(by simpa using hidx) = w[i % d]'hidx := by
      simp [rotate_mul_eq_self hrot (i / d)]
    rw [List.getElem_rotate] at hget
    simpa [show (i % d + d * (i / d)) % w.length = i by
      rw [Nat.add_comm, Nat.div_add_mod, Nat.mod_eq_of_lt hi₁]] using hget

private lemma witt_wordPow_inj {α : Type*} [LinearOrder α] {m d₁ d₂ : ℕ} (hm : 1 ≤ m)
    {l₁ l₂ : List α} {r₁ : Fin d₁} {r₂ : Fin d₂}
    (hd₁ : d₁ ∣ m) (hlen₁ : l₁.length = d₁) (hly₁ : List.IsLyndon l₁)
    (hd₂ : d₂ ∣ m) (hlen₂ : l₂.length = d₂) (hly₂ : List.IsLyndon l₂)
    (heq : (l₁.rotate r₁.val).wordPow (m / d₁) = (l₂.rotate r₂.val).wordPow (m / d₂)) :
    (⟨d₁, (l₁, r₁)⟩ : (d : ℕ) × List α × Fin d) = ⟨d₂, (l₂, r₂)⟩ := by
  have hd₁_pos : 0 < d₁ := Nat.pos_of_dvd_of_pos hd₁ hm
  have hd₂_pos : 0 < d₂ := Nat.pos_of_dvd_of_pos hd₂ hm
  have hq₁ : 1 ≤ m / d₁ := Nat.div_pos (Nat.le_of_dvd hm hd₁) hd₁_pos
  have hq₂ : 1 ≤ m / d₂ := Nat.div_pos (Nat.le_of_dvd hm hd₂) hd₂_pos
  let u₁ := l₁.rotate r₁.val; let u₂ := l₂.rotate r₂.val
  have hrot_iff (k : ℕ) : u₁.rotate k = u₁ ↔ u₂.rotate k = u₂ := by
    rw [← wordPow_rotate_eq_iff hq₁, heq, wordPow_rotate_eq_iff hq₂]
  have hd_eq : d₁ = d₂ := by
    rcases lt_trichotomy d₁ d₂ with hlt | rfl | hgt
    · exact False.elim ((List.isPrimitive_iff.mp (hly₂.isPrimitive.rotate r₂.val)).2
        d₁ hd₁_pos (by simpa [u₂, hlen₂] using hlt) ((hrot_iff d₁).mp
          (by simpa [u₁, hlen₁] using List.rotate_length u₁)))
    · rfl
    · exact False.elim ((List.isPrimitive_iff.mp (hly₁.isPrimitive.rotate r₁.val)).2
        d₂ hd₂_pos (by simpa [u₁, hlen₁] using hgt) ((hrot_iff d₂).mpr
          (by simpa [u₂, hlen₂] using List.rotate_length u₂)))
  subst hd_eq
  have hu_eq : u₁ = u₂ := by
    have ht := congrArg (List.take d₁) heq
    have ht1 : (u₁.wordPow (m / d₁)).take d₁ = u₁ := by
      nth_rw 1 [show d₁ = u₁.length by simp [u₁, hlen₁]]; exact wordPow_take u₁ hq₁
    have ht2 : (u₂.wordPow (m / d₁)).take d₁ = u₂ := by
      nth_rw 1 [show d₁ = u₂.length by simp [u₂, hlen₂]]; exact wordPow_take u₂ hq₂
    exact ht1.symm.trans (ht.trans ht2)
  have hconj₁₂ : l₁ ~r l₂ :=
    (List.IsRotated.forall l₁ r₁.val).symm.trans
      (by change u₁ ~r l₂; rw [hu_eq]; exact List.IsRotated.forall l₂ r₂.val)
  have hl_eq : l₁ = l₂ := by
    by_contra hne
    exact lt_asymm ((isLyndon_iff_isPrimitive_and_min_conjugate.mp hly₁).2 l₂
      hconj₁₂.symm (Ne.symm hne))
      ((isLyndon_iff_isPrimitive_and_min_conjugate.mp hly₂).2 l₁ hconj₁₂ hne)
  subst hl_eq
  have hr_eq : r₁ = r₂ := by
    apply Fin.ext; rcases lt_trichotomy r₁.val r₂.val with hlt | heq' | hgt
    · exact False.elim ((List.isPrimitive_iff.mp hly₁.isPrimitive).2 (r₂.val - r₁.val)
        (by omega) (by omega) (rotate_eq_of_rotate_add_eq
          (by rw [show r₁.val + (r₂.val - r₁.val) = r₂.val by omega]; exact hu_eq.symm)))
    · exact heq'
    · exact False.elim ((List.isPrimitive_iff.mp hly₁.isPrimitive).2 (r₁.val - r₂.val)
        (by omega) (by omega) (rotate_eq_of_rotate_add_eq
          (by rw [show r₂.val + (r₁.val - r₂.val) = r₁.val by omega]; exact hu_eq)))
  subst hr_eq; rfl

private lemma witt_wordPow_surj {α : Type*} [LinearOrder α] {m : ℕ} (hm : 1 ≤ m)
    {w : List α} (hw : w.length = m) :
    ∃ (d : ℕ) (l : List α) (r : Fin d),
      d ∣ m ∧ l.length = d ∧ List.IsLyndon l ∧ (l.rotate r.val).wordPow (m / d) = w := by
  classical
  have hex : ∃ k, 0 < k ∧ w.rotate k = w := ⟨m, hm, by rw [← hw]; exact List.rotate_length w⟩
  let d := Nat.find hex
  have hd_spec : 0 < d ∧ w.rotate d = w := Nat.find_spec hex
  have hd_min : ∀ k < d, ¬ (0 < k ∧ w.rotate k = w) := fun k hk ↦ Nat.find_min hex hk
  have hdvd : d ∣ m := by
    let g := Nat.gcd d m
    have hgd : g = d := by
      by_contra hne
      exact hd_min g (lt_of_le_of_ne (Nat.gcd_le_left m hd_spec.1) hne)
        ⟨Nat.gcd_pos_of_pos_left m hd_spec.1,
          rotate_gcd_eq_self d m hd_spec.2 (by rw [← hw]; exact List.rotate_length w)⟩
    exact hgd ▸ Nat.gcd_dvd_right d m
  have hd_le : d ≤ m := Nat.le_of_dvd hm hdvd
  let u := w.take d
  have hu_len : u.length = d := List.length_take_of_le (hw ▸ hd_le)
  have hw_pow : w = u.wordPow (m / d) := by
    simpa [hw] using eq_wordPow_take_of_dvd hd_spec.1 (hw ▸ hdvd) hd_spec.2
  have hu_prim : List.IsPrimitive u := by
    rw [List.isPrimitive_iff]
    refine ⟨fun h0 ↦ by simp [h0] at hu_len; omega, fun k hk0 hkl hrot ↦ ?_⟩
    rw [hu_len] at hkl
    exact hd_min k hkl ⟨hk0, by rw [hw_pow]; exact (wordPow_rotate_eq_iff
      (Nat.div_pos hd_le hd_spec.1)).mpr hrot⟩
  let C : Finset (List α) := (Finset.range d).image u.rotate
  have hC_ne : C.Nonempty :=
    ⟨u.rotate 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hd_spec.1, rfl⟩⟩
  obtain ⟨j, hj_lt, hj_eq⟩ := Finset.mem_image.mp (Finset.min'_mem C hC_ne)
  rw [Finset.mem_range] at hj_lt
  have hl_ly : List.IsLyndon (C.min' hC_ne) := by
    rw [List.isLyndon_iff_isPrimitive_and_lt_rotation]
    refine ⟨hj_eq ▸ hu_prim.rotate j, fun v hv hne ↦ ?_⟩
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hv
    refine lt_of_le_of_ne (Finset.min'_le C _ (Finset.mem_image.mpr
      ⟨(j + k) % d, Finset.mem_range.mpr (Nat.mod_lt _ hd_spec.1), ?_⟩)) hne.symm
    rw [← hj_eq, List.rotate_rotate, ← List.rotate_mod u (j + k), hu_len]
  let rval := (d - j) % d
  have hrot_back : (C.min' hC_ne).rotate rval = u := by
    rw [← hj_eq, List.rotate_rotate, ← List.rotate_mod u, hu_len,
      show (j + (d - j) % d) % d = 0 by
        rw [Nat.add_mod_mod, Nat.add_sub_cancel' hj_lt.le, Nat.mod_self], List.rotate_zero]
  exact ⟨d, C.min' hC_ne, ⟨rval, Nat.mod_lt _ hd_spec.1⟩, hdvd,
    by rw [← hj_eq, List.length_rotate, hu_len], hl_ly, by rw [hrot_back, ← hw_pow]⟩

/-- **Witt's Lyndon-word counting identity**: for any finite linearly ordered alphabet `α` and any
`m ≥ 1`, `∑ d ∈ m.divisors, d * (List.lyndonWords α d).card = Fintype.card α ^ m`. -/
theorem sum_divisors_mul_card_lyndonWords (α : Type*) [Fintype α] [LinearOrder α]
    {m : ℕ} (hm : 1 ≤ m) :
    ∑ d ∈ m.divisors, d * (List.lyndonWords α d).card = Fintype.card α ^ m := by
  classical
  let S : Finset ((d : ℕ) × (List α × Fin d)) :=
    m.divisors.sigma fun d ↦ List.lyndonWords α d ×ˢ (Finset.univ : Finset (Fin d))
  have hS_card : S.card = ∑ d ∈ m.divisors, d * (List.lyndonWords α d).card := by
    rw [Finset.card_sigma]; refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
  rw [← hS_card, ← card_wordsOfLength α m]
  refine Finset.card_bij (fun x _ ↦ (x.2.1.rotate x.2.2.val).wordPow (m / x.1)) ?_ ?_ ?_
  · rintro ⟨d, l, r⟩ hx
    rw [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_product, mem_lyndonWords_iff] at hx
    rw [mem_wordsOfLength, List.length_wordPow, List.length_rotate, hx.2.1.1,
      Nat.div_mul_cancel hx.1.1]
  · rintro ⟨d₁, l₁, r₁⟩ hx₁ ⟨d₂, l₂, r₂⟩ hx₂ heq
    rw [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_product, mem_lyndonWords_iff] at hx₁ hx₂
    exact witt_wordPow_inj hm hx₁.1.1 hx₁.2.1.1 hx₁.2.1.2 hx₂.1.1 hx₂.2.1.1 hx₂.2.1.2 heq
  · intro w hw; rw [mem_wordsOfLength] at hw
    obtain ⟨d, l, r, hdvd, hlen, hly, hpow⟩ := witt_wordPow_surj hm hw
    refine ⟨⟨d, l, r⟩, ?_, hpow⟩
    rw [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_product, mem_lyndonWords_iff]
    exact ⟨⟨hdvd, by omega⟩, ⟨hlen, hly⟩, Finset.mem_univ _⟩

private def card_lyndonWords_fin4_val : ℕ → ℕ
  | 1 => 4 | 2 => 6 | 3 => 20 | 4 => 60 | 5 => 204 | 6 => 670 | 7 => 2340 | _ => 0

private lemma card_lyndonWords_fin4_eq (d : ℕ) (hd1 : 1 ≤ d) (hd7 : d ≤ 7) :
    (List.lyndonWords (Fin 4) d).card = card_lyndonWords_fin4_val d := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    have hw := sum_divisors_mul_card_lyndonWords (Fin 4) hd1
    have hsplit : ∑ k ∈ d.divisors, k * (List.lyndonWords (Fin 4) k).card =
        (∑ k ∈ d.divisors.erase d, k * card_lyndonWords_fin4_val k) +
          d * (List.lyndonWords (Fin 4) d).card := by
      have hd_mem : d ∈ d.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
      have hs : ∑ k ∈ d.divisors.erase d, k * (List.lyndonWords (Fin 4) k).card =
          ∑ k ∈ d.divisors.erase d, k * card_lyndonWords_fin4_val k := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        obtain ⟨hne, hkd⟩ := Finset.mem_erase.mp hk
        have hkdvd := (Nat.mem_divisors.mp hkd).1
        have hklt : k < d := lt_of_le_of_ne (Nat.le_of_dvd hd1 hkdvd) hne
        rw [ih k hklt (Nat.pos_of_dvd_of_pos hkdvd hd1) (hklt.le.trans hd7)]
      rw [← Finset.sum_erase_add d.divisors _ hd_mem, hs, add_comm]
    rw [hsplit, Fintype.card_fin] at hw
    rcases (by omega : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show (1 : ℕ).divisors.erase 1 = ∅ by decide, Finset.sum_empty, zero_add] at hw
      simp only [card_lyndonWords_fin4_val] at hw ⊢; omega
    · rw [show (2 : ℕ).divisors.erase 2 = {1} by decide, Finset.sum_singleton] at hw
      simp only [card_lyndonWords_fin4_val] at hw ⊢; omega
    · rw [show (3 : ℕ).divisors.erase 3 = {1} by decide, Finset.sum_singleton] at hw
      simp only [card_lyndonWords_fin4_val] at hw ⊢; omega
    · rw [show (4 : ℕ).divisors.erase 4 = {1, 2} by decide] at hw
      simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_singleton,
        Nat.reduceEqDiff, not_false_eq_true, card_lyndonWords_fin4_val] at hw ⊢; omega
    · rw [show (5 : ℕ).divisors.erase 5 = {1} by decide, Finset.sum_singleton] at hw
      simp only [card_lyndonWords_fin4_val] at hw ⊢; omega
    · rw [show (6 : ℕ).divisors.erase 6 = {1, 2, 3} by decide] at hw
      simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
        Finset.mem_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true,
        card_lyndonWords_fin4_val] at hw ⊢; omega
    · rw [show (7 : ℕ).divisors.erase 7 = {1} by decide, Finset.sum_singleton] at hw
      simp only [card_lyndonWords_fin4_val] at hw ⊢; omega

/-- Exact Lyndon word counts over `Fin 4` for lengths `1` through `7`:
`(4, 6, 20, 60, 204, 670, 2340)`. -/
theorem card_lyndonWords_fin4_le_seven :
    (List.lyndonWords (Fin 4) 1).card = 4 ∧
    (List.lyndonWords (Fin 4) 2).card = 6 ∧
    (List.lyndonWords (Fin 4) 3).card = 20 ∧
    (List.lyndonWords (Fin 4) 4).card = 60 ∧
    (List.lyndonWords (Fin 4) 5).card = 204 ∧
    (List.lyndonWords (Fin 4) 6).card = 670 ∧
    (List.lyndonWords (Fin 4) 7).card = 2340 :=
  ⟨card_lyndonWords_fin4_eq 1 (by omega) (by omega),
   card_lyndonWords_fin4_eq 2 (by omega) (by omega),
   card_lyndonWords_fin4_eq 3 (by omega) (by omega),
   card_lyndonWords_fin4_eq 4 (by omega) (by omega),
   card_lyndonWords_fin4_eq 5 (by omega) (by omega),
   card_lyndonWords_fin4_eq 6 (by omega) (by omega),
   card_lyndonWords_fin4_eq 7 (by omega) (by omega)⟩

end WittIdentity

/-! ### Bivariate Generating Function and Exact `S_7(x)` at `n = 4` -/

section ExactSevenFour

private def lyndonWordsUpTo' (n N : ℕ) : Finset (List (Fin n)) :=
  (Finset.Icc 1 N).biUnion (lyndonWords (Fin n))

private lemma mem_lyndonWordsUpTo' {n N : ℕ} {l : List (Fin n)} :
    l ∈ lyndonWordsUpTo' n N ↔ 1 ≤ l.length ∧ l.length ≤ N ∧ IsLyndon l := by
  simp only [lyndonWordsUpTo', Finset.mem_biUnion, Finset.mem_Icc, mem_lyndonWords_iff]
  exact ⟨fun ⟨_, ⟨h1, h2⟩, hlen, hly⟩ ↦ ⟨hlen ▸ h1, hlen ▸ h2, hly⟩,
    fun ⟨h1, h2, hly⟩ ↦ ⟨l.length, ⟨h1, h2⟩, rfl, hly⟩⟩

private lemma lyndonFactorization_sort_reverse_flatten' {α : Type*} [LinearOrder α]
    {T : Finset (List α)} (hT : ∀ l ∈ T, IsLyndon l) :
    lyndonFactorization (T.sort (· ≤ ·)).reverse.flatten = (T.sort (· ≤ ·)).reverse :=
  (lyndonFactorization_eq_iff.mpr (isLyndonFactorization_iff.mpr
    ⟨fun l hl ↦ hT l (by simpa [mem_reverse] using hl),
      isChain_iff_pairwise.mpr
        (pairwise_reverse.mpr ((Finset.pairwise_sort T (· ≤ ·)).imp fun h ↦ h)), rfl⟩)).symm

private lemma bivariate_genStirlingStrict_coeff (N n : ℕ) :
    (∏ d ∈ Finset.Icc 1 N,
      (1 + C (X : ℤ[X]) * (X : (ℤ[X])[X]) ^ d) ^
        (lyndonWords (Fin n) d).card).coeff N =
      ∑ k ∈ Finset.range (N + 1), C (genStirlingStrict N n k : ℤ) * (X : ℤ[X]) ^ k := by
  let L_le_N := lyndonWordsUpTo' n N
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 N : Set ℕ) (lyndonWords (Fin n)) := by
    intro d₁ _ d₂ _ hne; refine Finset.disjoint_left.mpr fun l hl₁ hl₂ ↦ hne ?_
    rw [← (mem_lyndonWords_iff.mp hl₁).1, (mem_lyndonWords_iff.mp hl₂).1]
  have hprod_biUnion :
      (∏ d ∈ Finset.Icc 1 N,
        (1 + C (X : ℤ[X]) * (X : (ℤ[X])[X]) ^ d) ^ (lyndonWords (Fin n) d).card) =
        ∏ l ∈ L_le_N, (1 + C (X : ℤ[X]) * (X : (ℤ[X])[X]) ^ l.length) := by
    dsimp only [L_le_N, lyndonWordsUpTo']; rw [Finset.prod_biUnion hdisj]
    refine Finset.prod_congr rfl fun d _ ↦ ?_; rw [← Finset.prod_const]
    exact (Finset.prod_congr rfl fun l hl ↦ by rw [(mem_lyndonWords_iff.mp hl).1]).symm
  rw [hprod_biUnion]
  have hexp :
      (∏ l ∈ L_le_N, (1 + C (X : ℤ[X]) * (X : (ℤ[X])[X]) ^ l.length)) =
        ∑ T ∈ L_le_N.powerset,
          C ((X : ℤ[X]) ^ T.card) * (X : (ℤ[X])[X]) ^ (∑ l ∈ T, l.length) := by
    rw [Finset.prod_one_add]; refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← map_pow, Finset.prod_pow_eq_pow_sum]
  rw [hexp, finsetSum_coeff]; simp only [coeff_C_mul_X_pow]; simp_rw [eq_comm (a := N)]
  have hsplit :
      (∑ T ∈ L_le_N.powerset, if ∑ l ∈ T, l.length = N then (X : ℤ[X]) ^ T.card else 0) =
        ∑ k ∈ Finset.range (N + 1),
          ∑ T ∈ (L_le_N.powersetCard k).filter (fun T ↦ ∑ l ∈ T, l.length = N),
            (X : ℤ[X]) ^ k := by
    rw [← Finset.sum_filter (p := fun T : Finset (List (Fin n)) ↦ ∑ l ∈ T, l.length = N),
      ← Finset.sum_fiberwise_of_maps_to (s := L_le_N.powerset.filter
        (fun T ↦ ∑ l ∈ T, l.length = N)) (t := Finset.range (N + 1)) (g := Finset.card)
        (f := fun T ↦ (X : ℤ[X]) ^ T.card) fun T hT ↦ by
          rw [Finset.mem_filter, Finset.mem_powerset] at hT
          have hle : T.card ≤ ∑ l ∈ T, l.length := by
            simpa using Finset.sum_le_sum fun l hl ↦ (mem_lyndonWordsUpTo'.mp (hT.1 hl)).1
          rw [Finset.mem_range]; omega]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (L_le_N.powerset.filter (fun T ↦ ∑ l ∈ T, l.length = N)).filter
        (fun T ↦ T.card = k) =
        (L_le_N.powersetCard k).filter (fun T ↦ ∑ l ∈ T, l.length = N) by
      ext T; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]; tauto]
    exact Finset.sum_congr rfl fun T hT ↦ by
      rw [(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).2]
  rw [hsplit]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hbij :
      (((L_le_N.powersetCard k).filter (fun T ↦ ∑ l ∈ T, l.length = N))).card =
        (strictLyndonWordsOfLength (Fin n) N k).card := by
    refine Finset.card_bij (fun T _ ↦ (T.sort (· ≤ ·)).reverse.flatten) ?_ ?_ ?_
    · intro T hT; rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
      rcases hT with ⟨⟨hTL, hcard⟩, hsum⟩
      have hlen_flat : (T.sort (· ≤ ·)).reverse.flatten.length = N := by
        rw [length_flatten, show ((T.sort (· ≤ ·)).reverse.map length).sum =
            ((T.sort (· ≤ ·)).map length).sum by simp [map_reverse, sum_reverse],
          ← sum_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset, hsum]
      rw [mem_strictLyndonWordsOfLength, lyndonFactorization_sort_reverse_flatten' fun l hl ↦
        (mem_lyndonWordsUpTo'.mp (hTL hl)).2.2]
      exact ⟨hlen_flat, by simp [hcard], by simp [nodup_reverse, Finset.sort_nodup]⟩
    · intro T₁ hT₁ T₂ hT₂ heq; rw [Finset.mem_filter, Finset.mem_powersetCard] at hT₁ hT₂
      have hcfl := congrArg lyndonFactorization heq
      rw [lyndonFactorization_sort_reverse_flatten' fun l hl ↦
          (mem_lyndonWordsUpTo'.mp (hT₁.1.1 hl)).2.2,
        lyndonFactorization_sort_reverse_flatten' fun l hl ↦
          (mem_lyndonWordsUpTo'.mp (hT₂.1.1 hl)).2.2] at hcfl
      simpa only [Finset.sort_toFinset] using congrArg List.toFinset (reverse_inj.mp hcfl)
    · intro w hw; rw [mem_strictLyndonWordsOfLength] at hw; rcases hw with ⟨hlen_w, hlen_L, hnd_L⟩
      let L := lyndonFactorization w; have hL := isLyndonFactorization_lyndonFactorization w
      have hTL : L.toFinset ⊆ L_le_N := fun l hl ↦ by
        have hlL := mem_toFinset.mp hl
        exact mem_lyndonWordsUpTo'.mpr ⟨length_pos_of_ne_nil (hL.ne_nil hlL), (by
          rw [← hL.flatten_eq, length_flatten]
          exact single_le_sum (fun _ _ ↦ Nat.zero_le _) l.length (mem_map_of_mem hlL) :
          l.length ≤ w.length).trans hlen_w.le, hL.isLyndon hlL⟩
      refine ⟨L.toFinset, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hTL,
        by rw [toFinset_card_of_nodup hnd_L, hlen_L]⟩,
        by rw [sum_toFinset _ hnd_L, ← length_flatten, hL.flatten_eq, hlen_w]⟩, ?_⟩
      have hsort_eq : L.toFinset.sort (· ≤ ·) = L.reverse :=
        ((Finset.sort_perm_toList L.toFinset (· ≤ ·)).trans
          ((toFinset_toList hnd_L).trans (reverse_perm L).symm)).eq_of_pairwise'
          (Finset.pairwise_sort L.toFinset (· ≤ ·))
          (pairwise_reverse.mpr ((isChain_iff_pairwise.mp hL.isChain).imp fun h ↦ h))
      rw [hsort_eq, reverse_reverse, hL.flatten_eq]
  rw [Finset.sum_const, nsmul_eq_mul, hbij, ← genStirlingStrict_def]; simp [map_natCast]

private lemma coeff_mul_eq_sum_range {R : Type*} [Semiring R] (P Q : R[X]) (r : ℕ) :
    (P * Q).coeff r = ∑ i ∈ Finset.range (r + 1), P.coeff i * Q.coeff (r - i) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ P.coeff i * Q.coeff j)]

private lemma coeff_one_add_C_X_mul_X_pow {d : ℕ} (hd : 1 ≤ d) (m r : ℕ) :
    ((1 + C (X : ℤ[X]) * (X : (ℤ[X])[X]) ^ d) ^ m).coeff r =
      if d ∣ r then (m.choose (r / d) : ℤ[X]) * (X : ℤ[X]) ^ (r / d) else 0 := by
  rw [add_comm 1 _, add_pow, finsetSum_coeff]
  have hterm (j : ℕ) :
      ((C (X : ℤ[X]) * (X : (ℤ[X])[X]) ^ d) ^ j * 1 ^ (m - j) * (m.choose j : (ℤ[X])[X])).coeff r =
        if d * j = r then (m.choose j : ℤ[X]) * (X : ℤ[X]) ^ j else 0 := by
    rw [one_pow, mul_one, mul_pow, ← pow_mul, ← map_pow, mul_comm _ (m.choose j : (ℤ[X])[X]),
      ← mul_assoc, show (m.choose j : (ℤ[X])[X]) = C (m.choose j : ℤ[X]) by simp,
      ← map_mul, coeff_C_mul_X_pow]; simp [eq_comm]
  simp_rw [hterm]; split_ifs with hdvd
  · by_cases hle : r / d ≤ m
    · rw [Finset.sum_eq_single (r / d)]
      · simp [Nat.mul_div_cancel' hdvd]
      · intro j _ hne; exact ite_eq_right_iff.mpr fun h ↦
          absurd (by rw [← h, Nat.mul_div_cancel_left j hd]) hne
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [Nat.choose_eq_zero_of_lt (by omega : m < r / d), Nat.cast_zero, zero_mul]
      refine Finset.sum_eq_zero fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ ?_
      rw [Finset.mem_range] at hj
      have : j = r / d := by rw [← h, Nat.mul_div_cancel_left j hd]
      omega
  · refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd ⟨j, h.symm⟩ hdvd

private lemma coeff_mul_one_add_high {d : ℕ} (hd : 4 ≤ d) (m : ℕ) (P : (ℤ[X])[X])
    (hP0 : P.coeff 0 = 1) (hP1 : P.coeff 1 = 0) (hP2 : P.coeff 2 = 0) (hP3 : P.coeff 3 = 0)
    {r : ℕ} (hr : r ≤ 7) :
    (P * (1 + C (X : ℤ[X]) * (X : (ℤ[X])[X]) ^ d) ^ m).coeff r =
      P.coeff r + if r = d then (m : ℤ[X]) * X else 0 := by
  rw [coeff_mul_eq_sum_range]
  have hlow (j : ℕ) (hj : j ≤ 7) :
      ((1 + C (X : ℤ[X]) * (X : (ℤ[X])[X]) ^ d) ^ m).coeff j =
        if j = 0 then 1 else if j = d then (m : ℤ[X]) * X else 0 := by
    rw [coeff_one_add_C_X_mul_X_pow (by omega : 1 ≤ d)]
    by_cases hj0 : j = 0
    · subst hj0; simp
    · by_cases hjd : j = d
      · subst hjd; simp [hj0, Nat.div_self (Nat.pos_of_ne_zero hj0)]
      · simp only [hj0, ↓reduceIte, hjd]
        refine ite_eq_right_iff.mpr fun ⟨k, hk⟩ ↦ False.elim ?_
        have hk0 : k ≠ 0 := fun h0 ↦ hj0 (by simp [hk, h0])
        have hk1 : k ≠ 1 := fun h1 ↦ hjd (by simp [hk, h1])
        have : 2 ≤ k := by omega
        nlinarith
  have hsum :
      ∑ i ∈ Finset.range (r + 1),
        P.coeff i * ((1 + C (X : ℤ[X]) * (X : (ℤ[X])[X]) ^ d) ^ m).coeff (r - i) =
      ∑ i ∈ Finset.range (r + 1),
        ((if i = r then P.coeff r else 0) +
          if r = d ∧ i = 0 then (m : ℤ[X]) * X else 0) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi; rw [hlow (r - i) (by omega)]
    by_cases hir : i = r
    · subst hir; simp [show ¬ (i = d ∧ i = 0) by omega]
    · simp only [show r - i ≠ 0 by omega, ↓reduceIte, hir, zero_add]
      by_cases hrd : r - i = d
      · have hrd_eq : r = d + i := by omega
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
        · simp [hrd_eq, hP0]
        · simp [hP1]
        · simp [hP2]
        · simp [hP3]
      · simp [hrd, show ¬ (r = d ∧ i = 0) by omega]
  rw [hsum, Finset.sum_add_distrib,
    Finset.sum_eq_single r (fun b _ hb ↦ by simp [hb])
      (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h),
    Finset.sum_eq_single 0 (fun b _ hb ↦ by simp [hb])
      (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)]
  simp

private lemma coeff_prod_seven_four :
    (∏ d ∈ Finset.Icc 1 7,
      (1 + C (X : ℤ[X]) * (X : (ℤ[X])[X]) ^ d) ^
        (lyndonWords (Fin 4) d).card).coeff 7 =
      2340 * X + 5104 * X ^ 2 + 3724 * X ^ 3 + 1040 * X ^ 4 + 80 * X ^ 5 := by
  have hM := card_lyndonWords_fin4_le_seven
  have hch : Nat.choose 4 2 = 6 ∧ Nat.choose 4 7 = 0 ∧ Nat.choose 6 2 = 15 ∧
      Nat.choose 6 3 = 20 ∧ Nat.choose 20 2 = 190 := by decide
  have hf1 : ∀ r : ℕ, ((1 + C (X : ℤ[X]) * (X : (ℤ[X])[X]) ^ 1) ^ 4).coeff r =
      ((4 : ℕ).choose r : ℤ[X]) * X ^ r := fun r ↦ by
    simpa using coeff_one_add_C_X_mul_X_pow (by omega : 1 ≤ 1) 4 r
  have hf2 := coeff_one_add_C_X_mul_X_pow (by omega : 1 ≤ 2) 6
  have hf3 := coeff_one_add_C_X_mul_X_pow (by omega : 1 ≤ 3) 20
  let P₂ := (1 + C (X : ℤ[X]) * (X : (ℤ[X])[X]) ^ 1) ^ 4 *
    (1 + C (X : ℤ[X]) * (X : (ℤ[X])[X]) ^ 2) ^ 6
  have hP2_0 : P₂.coeff 0 = 1 := by
    rw [coeff_mul_eq_sum_range, Finset.sum_range_one, hf1 0, hf2 0]; simp
  have hP2_1 : P₂.coeff 1 = 4 * X := by
    rw [coeff_mul_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_one,
      hf1 0, hf1 1, hf2 0, hf2 1]; simp
  have hP2_2 : P₂.coeff 2 = 6 * X ^ 2 + 6 * X := by
    rw [coeff_mul_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, hf1 0, hf1 1, hf1 2, hf2 0, hf2 1, hf2 2]; simp [hch.1]; ring
  have hP2_3 : P₂.coeff 3 = 4 * X ^ 3 + 24 * X ^ 2 := by
    rw [coeff_mul_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one,
      hf1 0, hf1 1, hf1 2, hf1 3, hf2 0, hf2 1, hf2 2, hf2 3]; simp; ring
  have hP2_4 : P₂.coeff 4 = X ^ 4 + 36 * X ^ 3 + 15 * X ^ 2 := by
    rw [coeff_mul_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      hf1 0, hf1 1, hf1 2, hf1 3, hf1 4, hf2 0, hf2 1, hf2 2, hf2 3, hf2 4]
    simp [hch.1, hch.2.2.1]; ring
  have hP2_7 : P₂.coeff 7 = 60 * X ^ 5 + 80 * X ^ 4 := by
    rw [coeff_mul_eq_sum_range]; simp only [Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, hf1, hf2, hch.2.1, hch.2.2.1, hch.2.2.2]; simp; ring
  let P₃ := P₂ * (1 + C (X : ℤ[X]) * (X : (ℤ[X])[X]) ^ 3) ^ 20
  have hP3_0 : P₃.coeff 0 = 1 := by
    rw [coeff_mul_eq_sum_range, Finset.sum_range_one, hP2_0, hf3 0]; simp
  have hP3_1 : P₃.coeff 1 = 4 * X := by
    rw [coeff_mul_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_one,
      hP2_0, hP2_1, hf3 0, hf3 1]; simp
  have hP3_2 : P₃.coeff 2 = 6 * X ^ 2 + 6 * X := by
    rw [coeff_mul_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, hP2_0, hP2_1, hP2_2, hf3 0, hf3 1, hf3 2]; simp
  have hP3_3 : P₃.coeff 3 = 4 * X ^ 3 + 24 * X ^ 2 + 20 * X := by
    rw [coeff_mul_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one,
      hP2_0, hP2_1, hP2_2, hP2_3, hf3 0, hf3 1, hf3 2, hf3 3]; simp; ring
  have hP3_7 : P₃.coeff 7 = 80 * X ^ 5 + 800 * X ^ 4 + 1060 * X ^ 3 := by
    rw [coeff_mul_eq_sum_range]; simp only [Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, hP2_1, hP2_4, hP2_7, hf3, hch.2.2.2.2]; simp; ring
  let g4 : (ℤ[X])[X] := (1 + C (X : ℤ[X]) * (X : (ℤ[X])[X]) ^ 4) ^ 60
  let g5 : (ℤ[X])[X] := (1 + C (X : ℤ[X]) * (X : (ℤ[X])[X]) ^ 5) ^ 204
  let g6 : (ℤ[X])[X] := (1 + C (X : ℤ[X]) * (X : (ℤ[X])[X]) ^ 6) ^ 670
  let g7 : (ℤ[X])[X] := (1 + C (X : ℤ[X]) * (X : (ℤ[X])[X]) ^ 7) ^ 2340
  have hQ4 (r : ℕ) (hr : r ≤ 7) :
      g4.coeff r = (if r = 0 then 1 else 0) + if r = 4 then 60 * X else 0 := by
    have h := coeff_mul_one_add_high (d := 4) (by omega) 60 (1 : (ℤ[X])[X])
      (by rw [coeff_one]; simp) (by rw [coeff_one]; simp) (by rw [coeff_one]; simp)
      (by rw [coeff_one]; simp) hr
    rw [one_mul, coeff_one] at h; norm_num at h; exact h
  have hQ5 (r : ℕ) (hr : r ≤ 7) :
      (g4 * g5).coeff r = g4.coeff r + if r = 5 then 204 * X else 0 := by
    have h := coeff_mul_one_add_high (d := 5) (by omega) 204 g4
      (by simp [hQ4 0 (by omega)]) (by simp [hQ4 1 (by omega)])
      (by simp [hQ4 2 (by omega)]) (by simp [hQ4 3 (by omega)]) hr
    norm_num at h; exact h
  have hQ6 (r : ℕ) (hr : r ≤ 7) :
      (g4 * g5 * g6).coeff r = (g4 * g5).coeff r + if r = 6 then 670 * X else 0 := by
    have h := coeff_mul_one_add_high (d := 6) (by omega) 670 (g4 * g5)
      (by simp [hQ5 0 (by omega), hQ4 0 (by omega)])
      (by simp [hQ5 1 (by omega), hQ4 1 (by omega)])
      (by simp [hQ5 2 (by omega), hQ4 2 (by omega)])
      (by simp [hQ5 3 (by omega), hQ4 3 (by omega)]) hr
    norm_num at h; exact h
  have hQ7 (r : ℕ) (hr : r ≤ 7) :
      (g4 * g5 * g6 * g7).coeff r =
        (if r = 0 then 1 else 0) + (if r = 4 then 60 * X else 0) +
        (if r = 5 then 204 * X else 0) + (if r = 6 then 670 * X else 0) +
        (if r = 7 then 2340 * X else 0) := by
    have h := coeff_mul_one_add_high (d := 7) (by omega) 2340 (g4 * g5 * g6)
      (by simp [hQ6 0 (by omega), hQ5 0 (by omega), hQ4 0 (by omega)])
      (by simp [hQ6 1 (by omega), hQ5 1 (by omega), hQ4 1 (by omega)])
      (by simp [hQ6 2 (by omega), hQ5 2 (by omega), hQ4 2 (by omega)])
      (by simp [hQ6 3 (by omega), hQ5 3 (by omega), hQ4 3 (by omega)]) hr
    norm_num at h; rw [h, hQ6 r hr, hQ5 r hr, hQ4 r hr]
  have hIcc : Finset.Icc 1 7 = {1, 2, 3, 4, 5, 6, 7} := Finset.ext fun d ↦ by
    rw [Finset.mem_Icc]
    rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ 8 ≤ d)
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hd <;> simp ; omega
  rw [hIcc]; simp only [Finset.prod_insert, Finset.prod_singleton, Finset.mem_insert,
    Finset.mem_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true]
  rw [hM.1, hM.2.1, hM.2.2.1, hM.2.2.2.1, hM.2.2.2.2.1, hM.2.2.2.2.2.1, hM.2.2.2.2.2.2]
  rw [show ∀ a b c d e f g : (ℤ[X])[X],
    a * (b * (c * (d * (e * (f * g))))) = (a * b * c) * (d * e * f * g) from
    fun _ _ _ _ _ _ _ ↦ by ring]
  rw [coeff_mul_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rw [hP3_0, hP3_1, hP3_2, hP3_3, hP3_7, hQ7 0 (by omega), hQ7 1 (by omega), hQ7 2 (by omega),
    hQ7 3 (by omega), hQ7 4 (by omega), hQ7 5 (by omega), hQ7 6 (by omega), hQ7 7 (by omega)]
  simp only [Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add]; ring

/-- Exact values of `genStirlingStrict 7 4 k` for `0 ≤ k ≤ 7`:
`(0, 2340, 5104, 3724, 1040, 80, 0, 0)`. -/
theorem genStirlingStrict_seven_four :
    genStirlingStrict 7 4 0 = 0 ∧
    genStirlingStrict 7 4 1 = 2340 ∧
    genStirlingStrict 7 4 2 = 5104 ∧
    genStirlingStrict 7 4 3 = 3724 ∧
    genStirlingStrict 7 4 4 = 1040 ∧
    genStirlingStrict 7 4 5 = 80 ∧
    genStirlingStrict 7 4 6 = 0 ∧
    genStirlingStrict 7 4 7 = 0 := by
  have hpoly_eq :
      ∑ k ∈ Finset.range 8, C (genStirlingStrict 7 4 k : ℤ) * (X : ℤ[X]) ^ k =
        2340 * X + 5104 * X ^ 2 + 3724 * X ^ 3 + 1040 * X ^ 4 + 80 * X ^ 5 :=
    (bivariate_genStirlingStrict_coeff 7 4).symm.trans coeff_prod_seven_four
  have hcoeff (k : ℕ) (hk : k ≤ 7) :
      genStirlingStrict 7 4 k =
        if k = 1 then 2340 else if k = 2 then 5104 else if k = 3 then 3724 else
        if k = 4 then 1040 else if k = 5 then 80 else 0 := by
    have hc := congrArg (fun p : ℤ[X] ↦ p.coeff k) hpoly_eq
    rw [finsetSum_coeff] at hc; simp only [coeff_C_mul_X_pow] at hc
    rw [Finset.sum_eq_single k (fun b _ hb ↦ by simp [hb.symm])
      (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)] at hc
    have hrhs :
        (2340 * X + 5104 * X ^ 2 + 3724 * X ^ 3 + 1040 * X ^ 4 + 80 * X ^ 5 : ℤ[X]).coeff k =
        ((if k = 1 then 2340 else if k = 2 then 5104 else if k = 3 then 3724 else
          if k = 4 then 1040 else if k = 5 then 80 else 0 : ℕ) : ℤ) := by
      simp only [coeff_add, coeff_ofNat_mul, coeff_X_pow, coeff_X]
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    simp only [↓reduceIte] at hc; exact Nat.cast_injective (hc.trans hrhs)
  exact ⟨hcoeff 0 (by omega), hcoeff 1 (by omega), hcoeff 2 (by omega), hcoeff 3 (by omega),
    hcoeff 4 (by omega), hcoeff 5 (by omega), hcoeff 6 (by omega), hcoeff 7 (by omega)⟩

/-- Exact factorization of `S_7(x)` at `n = 4`:
`S_7(x) = 4 x (x + 1) (20 x^3 + 240 x^2 + 691 x + 585)`. -/
theorem genStirlingPoly_seven_four :
    genStirlingPoly genStirlingStrict 7 4 =
      Polynomial.C 4 * Polynomial.X * (Polynomial.X + 1) *
        (Polynomial.C 20 * Polynomial.X ^ 3 + Polynomial.C 240 * Polynomial.X ^ 2 +
          Polynomial.C 691 * Polynomial.X + Polynomial.C 585) := by
  have h := genStirlingStrict_seven_four
  rw [genStirlingPoly_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2,
    Nat.cast_zero, Nat.cast_ofNat, map_zero, map_ofNat, zero_mul, zero_add, add_zero, pow_one]
  ring

end ExactSevenFour

/-! ### Cubic Discriminant Disproof of Real-Rootedness -/

section RealRootsDisproof

/-- The cubic factor `20 x^3 + 240 x^2 + 691 x + 585` has negative discriminant `-10530080` and
therefore does not split over `ℝ`. -/
theorem not_splits_cubic_seven_four :
    ¬ (Polynomial.C (20 : ℝ) * Polynomial.X ^ 3 + Polynomial.C 240 * Polynomial.X ^ 2 +
        Polynomial.C 691 * Polynomial.X + Polynomial.C 585).Splits := by
  intro hsp
  let P : ℝ[X] := C 20 * X ^ 3 + C 240 * X ^ 2 + C 691 * X + C 585
  have hP_deg : P.natDegree = 3 := by dsimp only [P]; compute_degree!
  have hP_lc : P.leadingCoeff = 20 := by rw [leadingCoeff, hP_deg]; simp [P]
  obtain ⟨r₁, r₂, r₃, hroots⟩ :=
    Multiset.card_eq_three.mp (by rw [hsp.natDegree_eq_card_roots.symm, hP_deg] : P.roots.card = 3)
  have hexp : P = C 20 * X ^ 3 + C (-20 * (r₁ + r₂ + r₃)) * X ^ 2 +
      C (20 * (r₁ * r₂ + r₂ * r₃ + r₃ * r₁)) * X + C (-20 * (r₁ * r₂ * r₃)) := by
    have hfac := hsp.eq_prod_roots; rw [hP_lc, hroots] at hfac
    have hP_eq : P = C 20 * (X - C r₁) * (X - C r₂) * (X - C r₃) := by
      simpa [mul_assoc] using hfac
    rw [hP_eq]; simp only [map_mul, map_add, map_neg]; ring
  have hc2 : (240 : ℝ) = -20 * (r₁ + r₂ + r₃) := by
    have h := congrArg (fun q : ℝ[X] ↦ q.coeff 2) hexp
    rw [show P.coeff 2 = 240 by simp [P]] at h
    simpa only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, Nat.reduceEqDiff,
      ↓reduceIte, zero_add, add_zero] using h
  have hc1 : (691 : ℝ) = 20 * (r₁ * r₂ + r₂ * r₃ + r₃ * r₁) := by
    have h := congrArg (fun q : ℝ[X] ↦ q.coeff 1) hexp
    rw [show P.coeff 1 = 691 by simp [P]] at h
    simpa only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, Nat.reduceEqDiff,
      ↓reduceIte, zero_add, add_zero] using h
  have hc0 : (585 : ℝ) = -20 * (r₁ * r₂ * r₃) := by
    have h := congrArg (fun q : ℝ[X] ↦ q.coeff 0) hexp
    rw [show P.coeff 0 = 585 by simp [P]] at h
    simpa only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, Nat.reduceEqDiff,
      ↓reduceIte, zero_add, add_zero] using h
  have he1 : r₁ + r₂ + r₃ = -12 := by linarith
  have he2 : r₁ * r₂ + r₂ * r₃ + r₃ * r₁ = 691 / 20 := by linarith
  have he3 : r₁ * r₂ * r₃ = -585 / 20 := by linarith
  have hdisc : ((r₁ - r₂) * (r₂ - r₃) * (r₃ - r₁)) ^ 2 =
      (r₁ + r₂ + r₃) ^ 2 * (r₁ * r₂ + r₂ * r₃ + r₃ * r₁) ^ 2 -
        4 * (r₁ * r₂ + r₂ * r₃ + r₃ * r₁) ^ 3 - 4 * (r₁ + r₂ + r₃) ^ 3 * (r₁ * r₂ * r₃) -
        27 * (r₁ * r₂ * r₃) ^ 2 +
        18 * (r₁ + r₂ + r₃) * (r₁ * r₂ + r₂ * r₃ + r₃ * r₁) * (r₁ * r₂ * r₃) := by ring
  rw [he1, he2, he3] at hdisc
  have hsq : 0 ≤ ((r₁ - r₂) * (r₂ - r₃) * (r₃ - r₁)) ^ 2 := sq_nonneg _
  norm_num at hdisc; linarith

/-- At `(N, n) = (7, 4)`, the generalized Stirling cycle polynomial `S_7(x)` does not split over
`ℝ`. -/
theorem not_splits_genStirlingPoly_seven_four :
    ¬ (genStirlingPoly genStirlingStrict 7 4).Splits := by
  rw [genStirlingPoly_seven_four]; intro hsp
  have hne : (C (4 : ℝ) * X * (X + 1) *
      (C 20 * X ^ 3 + C 240 * X ^ 2 + C 691 * X + C 585)) ≠ 0 := fun h0 ↦ by
    have hev := congrArg (fun p : ℝ[X] ↦ p.eval 1) h0; simp at hev; norm_num at hev
  exact not_splits_cubic_seven_four (hsp.of_dvd hne ⟨C 4 * X * (X + 1), by ring⟩)

/-- **Disproof of `GeneralizedStirlingRealRootsConjecture`**: the real-rootedness conjecture
(`main.tex:449-454`) fails at `(N, n) = (7, 4)`. -/
theorem not_generalizedStirlingRealRootsConjecture :
    ¬ GeneralizedStirlingRealRootsConjecture :=
  fun h ↦ not_splits_genStirlingPoly_seven_four
    (generalizedStirlingRealRootsConjecture_iff.mp h (by omega : 1 ≤ 4) (by omega : 4 ≤ 7))

end RealRootsDisproof

end Papers.arxiv_2205_13752
