module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuo Li, "A note on the Lie complexity and
   beyond", arXiv:2207.05859, https://arxiv.org/abs/2207.05859, DOI:
   https://doi.org/10.1016/j.tcs.2023.114343. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Computability.AutomaticSequence.ThueMorse
public import Papers.arxiv_2207_05859.LieComplexities

/-!
# Combinatorics and Conjugacy-Class Classification for the Thue–Morse Word

Factor synchronization, overlap-freeness, morphism invariance under `TauCeti.thueMorseMorphism`,
and the complete classification of primitive conjugacy classes, fractional-power classes, and
prefix conjugacy-class appearance thresholds in `TauCeti.thueMorse`, supporting the Thue–Morse
Walnut automaton equivalence proofs (`Few.tex:97-252`) in `ThueMorseExample.lean`.

## Main declarations

* `Papers.arxiv_2207_05859.thueMorse_no_three_consecutive`,
  `Papers.arxiv_2207_05859.thueMorse_factor_sync`,
  `Papers.arxiv_2207_05859.thueMorse_no_overlap_index`,
  `Papers.arxiv_2207_05859.thueMorse_overlap_free`
* `Papers.arxiv_2207_05859.tmMuPow`,
  `Papers.arxiv_2207_05859.IsTMPrimRoot`,
  `Papers.arxiv_2207_05859.tmPrimRoot_of_conjClass_subset`
* `Papers.arxiv_2207_05859.fracPowClass_singleton_thueMorse_iff`,
  `Papers.arxiv_2207_05859.fracPowClass_01_thueMorse_iff`,
  `Papers.arxiv_2207_05859.fracPowClass_muPow_01_thueMorse_iff`,
  `Papers.arxiv_2207_05859.fracPowClass_muPow_001_thueMorse_iff`,
  `Papers.arxiv_2207_05859.fracPowClass_muPow_011_thueMorse_iff`
* `Papers.arxiv_2207_05859.conjClass_muPow_subset_thueMorse_prefix_iff`

## Source correspondence

* `Few.tex:97-252`: Structural combinatorics of the Thue–Morse word
  `t = \mu^\omega(0)` underlying the extended Lie complexity `(eL_t(n))` and first-difference
  prefix Lie complexity `(\Delta pL_t(n))`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_05859

open InfiniteWord List TauCeti

/-! ### 1. Synchronization and Overlap-Freeness of `TauCeti.thueMorse` -/

section ThueMorseCombinatorics

private lemma wordBlock_thueMorseMorphism (b : Bool) :
    thueMorseMorphism.wordBlock b = [b, !b] := by
  rw [UniformMorphism.wordBlock_def]
  simp [List.finRange_succ, thueMorseMorphism_block]

private lemma expandWord_thueMorse_cons (b : Bool) (u : List Bool) :
    thueMorseMorphism.expandWord (b :: u) = b :: (!b) :: thueMorseMorphism.expandWord u := by
  rw [UniformMorphism.expandWord_cons, wordBlock_thueMorseMorphism]; rfl

private lemma expandWord_thueMorse_injective :
    Function.Injective thueMorseMorphism.expandWord := by
  intro u v h
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons b v =>
      rw [UniformMorphism.expandWord_nil, expandWord_thueMorse_cons] at h
      exact absurd h.symm (List.cons_ne_nil _ _)
  | cons a u ih =>
    cases v with
    | nil =>
      rw [UniformMorphism.expandWord_nil, expandWord_thueMorse_cons] at h
      exact absurd h (List.cons_ne_nil _ _)
    | cons b v =>
      rw [expandWord_thueMorse_cons, expandWord_thueMorse_cons, List.cons.injEq,
        List.cons.injEq] at h
      rw [h.1, ih h.2.2]

private lemma infSlice_thueMorse_two_mul (i m : ℕ) :
    infSlice thueMorse (2 * i) (2 * m) =
      thueMorseMorphism.expandWord (infSlice thueMorse i m) := by
  refine List.ext_getElem (by simp [UniformMorphism.length_expandWord]) fun j hj _ ↦ ?_
  have hj' : j < 2 * m := by simpa using hj
  rw [getElem_infSlice, UniformMorphism.getElem_expandWord, getElem_infSlice,
    thueMorseMorphism_block]
  rcases Nat.even_or_odd' j with ⟨r, rfl | rfl⟩
  · have hdiv : (2 * r) / 2 = r := by omega
    have hmod : (2 * r) % 2 = 0 := by omega
    simp only [hdiv, hmod, ↓reduceIte, show 2 * i + 2 * r = 2 * (i + r) by ring,
      thueMorse_two_mul]
  · have hdiv : (2 * r + 1) / 2 = r := by omega
    have hmod : (2 * r + 1) % 2 = 1 := by omega
    simp only [hdiv, hmod, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte,
      show 2 * i + (2 * r + 1) = 2 * (i + r) + 1 by ring, thueMorse_two_mul_add_one]

private lemma expandWord_mem_factors_of_mem {u : List Bool}
    (hu : u ∈ oneSidedWordFactors thueMorse) :
    thueMorseMorphism.expandWord u ∈ oneSidedWordFactors thueMorse := by
  obtain ⟨i, hi⟩ := mem_oneSidedWordFactors_iff.1 hu
  refine mem_oneSidedWordFactors_iff.2 ⟨2 * i, ?_⟩
  rw [UniformMorphism.length_expandWord, infSlice_thueMorse_two_mul, hi]

private lemma thueMorse_ne_succ_even (k : ℕ) :
    thueMorse (2 * k) ≠ thueMorse (2 * k + 1) := by
  rw [thueMorse_two_mul, thueMorse_two_mul_add_one]
  cases thueMorse k <;> decide

/-- The Thue–Morse word contains no three consecutive equal letters. -/
theorem thueMorse_no_three_consecutive (i : ℕ) :
    ¬ (thueMorse i = thueMorse (i + 1) ∧ thueMorse (i + 1) = thueMorse (i + 2)) := by
  rintro ⟨h1, h2⟩
  rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
  · exact thueMorse_ne_succ_even k h1
  · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega,
      show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by omega] at h2
    exact thueMorse_ne_succ_even (k + 1) h2

private lemma infSlice_getElem_of_eq {w : ℕ → Bool} {i n r : ℕ} {u : List Bool}
    (h : infSlice w i n = u) (hr : r < n) :
    w (i + r) = u[r]'(by rw [← h, length_infSlice]; exact hr) := by
  have h1 : (infSlice w i n)[r]'(by rw [length_infSlice]; exact hr) = w (i + r) :=
    getElem_infSlice w i n r _
  rw [← h1]
  cases h
  rfl

private lemma thueMorse_not_odd_block_pair (k : ℕ) (a b : Bool) :
    infSlice thueMorse (2 * k + 1) 4 ≠ [a, !a, b, !b] := by
  intro h
  have h0 : thueMorse (2 * k + 1) = a := infSlice_getElem_of_eq h (by decide : 0 < 4)
  have h1 : thueMorse (2 * k + 2) = !a := infSlice_getElem_of_eq h (by decide : 1 < 4)
  have h2 : thueMorse (2 * k + 3) = b := infSlice_getElem_of_eq h (by decide : 2 < 4)
  have h3 : thueMorse (2 * k + 4) = !b := infSlice_getElem_of_eq h (by decide : 3 < 4)
  have hk0 : thueMorse k = !a := by
    rw [thueMorse_two_mul_add_one] at h0; cases hx : thueMorse k <;> cases a <;> simp_all
  have hk1 : thueMorse (k + 1) = !a := by
    rwa [show 2 * k + 2 = 2 * (k + 1) by omega, thueMorse_two_mul] at h1
  have hba : b = a := by
    rw [show 2 * k + 3 = 2 * (k + 1) + 1 by omega, thueMorse_two_mul_add_one, hk1,
      Bool.not_not] at h2; exact h2.symm
  have hk2 : thueMorse (k + 2) = !a := by
    rwa [show 2 * k + 4 = 2 * (k + 2) by omega, thueMorse_two_mul, hba] at h3
  exact thueMorse_no_three_consecutive k ⟨hk0.trans hk1.symm, hk1.trans hk2.symm⟩

private lemma infSlice_thueMorse_even_four (a : ℕ) :
    infSlice thueMorse (2 * a) 4 =
      [thueMorse a, !thueMorse a, thueMorse (a + 1), !thueMorse (a + 1)] := by
  have h2 := infSlice_thueMorse_two_mul a 2
  have hslice : infSlice thueMorse a 2 = [thueMorse a, thueMorse (a + 1)] := by
    simp [infSlice_def, List.ofFn_succ]
  rwa [hslice, expandWord_thueMorse_cons, expandWord_thueMorse_cons,
    UniformMorphism.expandWord_nil] at h2

/-- **Factor synchronization for Thue–Morse**: every factor of `thueMorse` of length at least `4`
occurs exclusively at positions of a single parity. -/
theorem thueMorse_factor_sync {i j n : ℕ} (hn : 4 ≤ n)
    (h : infSlice thueMorse i n = infSlice thueMorse j n) : i % 2 = j % 2 := by
  have h4 : infSlice thueMorse i 4 = infSlice thueMorse j 4 := by
    simpa [infSlice_take, min_eq_left hn] using congrArg (List.take 4) h
  rcases Nat.even_or_odd' i with ⟨a, rfl | rfl⟩ <;> rcases Nat.even_or_odd' j with ⟨b, rfl | rfl⟩
  · omega
  · exact absurd (h4.symm.trans (infSlice_thueMorse_even_four a))
      (thueMorse_not_odd_block_pair b (thueMorse a) (thueMorse (a + 1)))
  · exact absurd (h4.trans (infSlice_thueMorse_even_four b))
      (thueMorse_not_odd_block_pair a (thueMorse b) (thueMorse (b + 1)))
  · omega

/-- Indexed form of Thue–Morse overlap-freeness: no period `p ≥ 1` satisfies
`thueMorse (i + r) = thueMorse (i + p + r)` for all `r ≤ p`. -/
theorem thueMorse_no_overlap_index (i p : ℕ) (hp : 1 ≤ p) :
    ¬ ∀ r ≤ p, thueMorse (i + r) = thueMorse (i + p + r) := by
  induction p using Nat.strong_induction_on generalizing i with
  | ind p ih =>
    intro hov
    rcases eq_or_ne p 1 with rfl | hp1
    · exact thueMorse_no_three_consecutive i ⟨hov 0 (by omega), hov 1 (by omega)⟩
    rcases eq_or_ne p 2 with rfl | hp2
    · have h0 := hov 0 (by omega); have h2 := hov 2 (by omega)
      rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
      · exact thueMorse_no_three_consecutive k
          ⟨by simpa [show 2 * k + 2 = 2 * (k + 1) by omega, thueMorse_two_mul] using h0,
           by simpa [show 2 * k + 2 = 2 * (k + 1) by omega,
                show 2 * (k + 1) + 2 = 2 * (k + 2) by omega, thueMorse_two_mul] using h2⟩
      · exact thueMorse_no_three_consecutive k
          ⟨by simpa [show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by omega,
                thueMorse_two_mul_add_one, Bool.not_inj_iff] using h0,
           by simpa [show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by omega,
                show 2 * (k + 1) + 1 + 2 = 2 * (k + 2) + 1 by omega,
                thueMorse_two_mul_add_one, Bool.not_inj_iff] using h2⟩
    rcases Nat.even_or_odd' p with ⟨q, rfl | rfl⟩
    · rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
      · refine ih q (by omega) k (by omega) fun r hr ↦ ?_
        simpa [show 2 * k + 2 * r = 2 * (k + r) by omega,
          show 2 * k + 2 * q + 2 * r = 2 * (k + q + r) by omega, thueMorse_two_mul] using
          hov (2 * r) (by omega)
      · refine ih q (by omega) k (by omega) fun r hr ↦ ?_
        simpa [show 2 * k + 1 + 2 * r = 2 * (k + r) + 1 by omega,
          show 2 * k + 1 + 2 * q + 2 * r = 2 * (k + q + r) + 1 by omega,
          thueMorse_two_mul_add_one, Bool.not_inj_iff] using hov (2 * r) (by omega)
    · have h4 : infSlice thueMorse i 4 = infSlice thueMorse (i + (2 * q + 1)) 4 := by
        refine List.ext_getElem (by simp) fun r hr _ ↦ ?_
        rw [getElem_infSlice, getElem_infSlice]; exact hov r (by simp at hr; omega)
      have := thueMorse_factor_sync le_rfl h4; omega

/-- **Thue–Morse overlap-freeness**: no overlap word `a u a u a` occurs as a factor of
`TauCeti.thueMorse`. -/
theorem thueMorse_overlap_free :
    ¬ ∃ (a : Bool) (u : List Bool),
        (a :: u ++ a :: u ++ [a]) ∈ oneSidedWordFactors thueMorse := by
  rintro ⟨a, u, hmem⟩
  obtain ⟨i, hi⟩ := mem_oneSidedWordFactors_iff.1 hmem
  set p := u.length + 1
  have hlen : (a :: u ++ a :: u ++ [a]).length = 2 * p + 1 := by simp [p]; omega
  refine thueMorse_no_overlap_index i p (by omega) fun r hr ↦ ?_
  rw [infSlice_getElem_of_eq hi (by omega : r < (a :: u ++ a :: u ++ [a]).length),
    Nat.add_assoc, infSlice_getElem_of_eq hi (by omega : p + r < (a :: u ++ a :: u ++ [a]).length)]
  rcases Nat.lt_or_eq_of_le hr with hlt | rfl
  · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
      List.getElem_append_left (by simp [p]; omega), List.getElem_append_right (by simp [p])]
    simp [p]
  · rw [List.getElem_append_left (by simp [p]), List.getElem_append_right (by simp [p]),
      List.getElem_append_right (by simp; omega)]
    simp [p]

/-- Every fractional power `fracPow p n` occurring in `thueMorse` (`p ≠ []`) has `n ≤ 2 * |p|`. -/
theorem le_two_mul_length_of_fracPow_mem_thueMorse {p : List Bool} (hp : p ≠ []) {n : ℕ}
    (hmem : fracPow p n ∈ oneSidedWordFactors thueMorse) : n ≤ 2 * p.length := by
  by_contra hgt
  have hfp := isInfix_mem_oneSidedWordFactors hmem (fracPow_isInfix_of_le p (by omega :
    2 * p.length + 1 ≤ n))
  cases p with
  | nil => exact hp rfl
  | cons a u =>
    rw [fracPow_succ_eq_append (List.cons_ne_nil _ _), fracPow_mul] at hfp
    exact thueMorse_overlap_free ⟨a, u, by simpa using hfp⟩

end ThueMorseCombinatorics

/-! ### 2. Morphism Invariance for Conjugates, Primitivity, Fractional Powers, and Prefixes -/

section MorphismInvariance

/-- `k`-fold iterate `\mu^k(u)` of `TauCeti.thueMorseMorphism.expandWord`. -/
def tmMuPow (k : ℕ) (u : List Bool) : List Bool :=
  thueMorseMorphism.expandWord^[k] u

theorem tmMuPow_def (k : ℕ) (u : List Bool) :
    tmMuPow k u = thueMorseMorphism.expandWord^[k] u := by rfl

@[simp] theorem tmMuPow_zero (u : List Bool) : tmMuPow 0 u = u := by rfl

theorem tmMuPow_succ (k : ℕ) (u : List Bool) :
    tmMuPow (k + 1) u = thueMorseMorphism.expandWord (tmMuPow k u) := by
  rw [tmMuPow_def, tmMuPow_def, Function.iterate_succ_apply']

theorem length_tmMuPow (k : ℕ) (u : List Bool) :
    (tmMuPow k u).length = 2 ^ k * u.length := by
  induction k with
  | zero => simp [tmMuPow_def]
  | succ k ih =>
    rw [tmMuPow_succ, UniformMorphism.length_expandWord, ih]; ring

private lemma ne_nil_of_isConjugate {u v : List Bool} (hu : u ≠ []) (h : IsConjugate u v) :
    v ≠ [] :=
  fun h0 ↦ hu (List.eq_nil_of_length_eq_zero (by rw [isConjugate_length_eq h, h0, List.length_nil]))

private lemma expandWord_ne_nil {v : List Bool} (hv : v ≠ []) :
    thueMorseMorphism.expandWord v ≠ [] :=
  fun h0 ↦ hv (expandWord_thueMorse_injective (h0.trans (UniformMorphism.expandWord_nil _).symm))

private lemma mod_two_mul_div_two (a L : ℕ) (hL : 0 < L) : a % (2 * L) / 2 = (a / 2) % L := by
  have hq := Nat.div_add_mod (a / 2) L
  have ha : a = (2 * ((a / 2) % L) + a % 2) + ((a / 2) / L) * (2 * L) := by
    have : a = 2 * (a / 2) + a % 2 := by omega
    linarith
  have h1 : a % (2 * L) = 2 * ((a / 2) % L) + a % 2 := by
    conv_lhs => rw [ha]
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt]
    have := Nat.mod_lt (a / 2) hL; omega
  rw [h1]; omega

private lemma expandWord_rotate (u : List Bool) (r : ℕ) :
    (thueMorseMorphism.expandWord u).rotate (2 * r) =
      thueMorseMorphism.expandWord (u.rotate r) := by
  rcases eq_or_ne u [] with rfl | hu
  · simp [UniformMorphism.expandWord_nil]
  refine List.ext_getElem (by simp [UniformMorphism.length_expandWord]) fun j hj _ ↦ ?_
  rw [List.getElem_rotate, UniformMorphism.getElem_expandWord, UniformMorphism.getElem_expandWord,
    List.getElem_rotate]
  have hlen : (thueMorseMorphism.expandWord u).length = 2 * u.length :=
    UniformMorphism.length_expandWord _ _
  have hdiv : (j + 2 * r) % (2 * u.length) / 2 = (j / 2 + r) % u.length := by
    rw [mod_two_mul_div_two _ _ (List.length_pos_of_ne_nil hu),
      show (j + 2 * r) / 2 = j / 2 + r by omega]
  have hmod2 : (j + 2 * r) % (2 * u.length) % 2 = j % 2 := by
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 2 u.length)]; omega
  congr 1
  · congr 1; simp only [hlen]; exact hdiv
  · exact Fin.ext (by simp only [hlen]; exact hmod2)

private lemma mem_conjClass_expandWord_iff {u v : List Bool} :
    v ∈ conjClass (thueMorseMorphism.expandWord u) ↔
      (∃ w ∈ conjClass u, v = thueMorseMorphism.expandWord w) ∨
      (∃ w ∈ conjClass u, v = (thueMorseMorphism.expandWord w).rotate 1) := by
  simp only [mem_conjClass_iff, isConjugate_iff_exists_rotate]
  constructor
  · rintro ⟨k, rfl⟩
    rcases Nat.even_or_odd' k with ⟨r, rfl | rfl⟩
    · exact Or.inl ⟨u.rotate r, ⟨r, rfl⟩, expandWord_rotate u r⟩
    · exact Or.inr ⟨u.rotate r, ⟨r, rfl⟩, by rw [← List.rotate_rotate, expandWord_rotate]⟩
  · rintro (⟨w, ⟨r, rfl⟩, rfl⟩ | ⟨w, ⟨r, rfl⟩, rfl⟩)
    · exact ⟨2 * r, expandWord_rotate u r⟩
    · exact ⟨2 * r + 1, by rw [← List.rotate_rotate, expandWord_rotate]⟩

private lemma expandWord_replicate_flatten (k : ℕ) (v : List Bool) :
    thueMorseMorphism.expandWord ((List.replicate k v).flatten) =
      (List.replicate k (thueMorseMorphism.expandWord v)).flatten := by
  induction k with
  | zero => simp [UniformMorphism.expandWord_nil]
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, UniformMorphism.expandWord_append, ih,
      List.replicate_succ, List.flatten_cons]

private lemma take_two_mul_expandWord (u : List Bool) (m : ℕ) :
    (thueMorseMorphism.expandWord u).take (2 * m) =
      thueMorseMorphism.expandWord (u.take m) := by
  refine List.ext_getElem (by simp [UniformMorphism.length_expandWord, Nat.mul_min_mul_left])
    fun j hj _ ↦ ?_
  rw [List.getElem_take, UniformMorphism.getElem_expandWord, UniformMorphism.getElem_expandWord,
    List.getElem_take]

private lemma isPrimitive_expandWord_iff {u : List Bool} :
    IsPrimitive (thueMorseMorphism.expandWord u) ↔ IsPrimitive u := by
  rw [isPrimitive_iff_not_pow, isPrimitive_iff_not_pow]
  constructor
  · rintro ⟨hne, hpow⟩
    refine ⟨fun hu ↦ hne (by rw [hu, UniformMorphism.expandWord_nil]), fun v k hk heq ↦
      hpow (thueMorseMorphism.expandWord v) k hk (by rw [heq, expandWord_replicate_flatten])⟩
  · rintro ⟨hu, hpow⟩
    refine ⟨expandWord_ne_nil hu, fun q k hk heq ↦ ?_⟩
    rcases eq_or_ne q [] with rfl | hq
    · have h0 : (List.replicate k ([] : List Bool)).flatten = [] := by
        induction k <;> simp [List.replicate_succ, *]
      rw [h0] at heq; exact expandWord_ne_nil hu heq
    rcases Nat.even_or_odd' q.length with ⟨m, hqlen | hqlen⟩
    · have htake : (thueMorseMorphism.expandWord u).take (2 * m) = q := by
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ k)
        rw [heq, Nat.add_comm 1 r, List.replicate_succ, List.flatten_cons, ← hqlen, List.take_left]
      rw [take_two_mul_expandWord] at htake
      rw [← htake, ← expandWord_replicate_flatten] at heq
      exact hpow (u.take m) k hk (expandWord_thueMorse_injective heq)
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
      have hsplit : thueMorseMorphism.expandWord u =
          (q ++ q) ++ (List.replicate r q).flatten := by
        rw [heq, Nat.add_comm 2 r, List.replicate_succ, List.flatten_cons,
          List.replicate_succ, List.flatten_cons, List.append_assoc]
      have hpair : ∀ j (hj : j < 2 * m + 1),
          (q ++ q)[2 * j + 1]'(by simp [hqlen]; omega) =
            !((q ++ q)[2 * j]'(by simp [hqlen]; omega)) := by
        intro j hj
        have hget : ∀ t (ht : t < (q ++ q).length), (q ++ q)[t]'ht =
            (thueMorseMorphism.expandWord u)[t]'(by rw [hsplit, List.length_append]; omega) := by
          intro t ht
          have h1 : (q ++ q ++ (List.replicate r q).flatten)[t]'(by
              rw [List.length_append]; omega) = (q ++ q)[t]'ht := List.getElem_append_left ht
          rw [← h1]; simp only [hsplit]
        rw [hget _ (by simp [hqlen]; omega), hget _ (by simp [hqlen]; omega),
          UniformMorphism.getElem_expandWord, UniformMorphism.getElem_expandWord,
          thueMorseMorphism_block, thueMorseMorphism_block]
        simp [show (2 * j + 1) / 2 = (2 * j) / 2 by omega, show (2 * j) % 2 = 0 by omega,
          show (2 * j + 1) % 2 = 1 by omega]
      have heven : ∀ j (hj : j ≤ m), q[2 * j]'(by omega) = q[0]'(by omega) := by
        intro j; induction j with
        | zero => intro _; rfl
        | succ j ih =>
          intro hj
          have h1 := hpair j (by omega); have h2 := hpair (m + 1 + j) (by omega)
          rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)] at h1
          rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)] at h2
          simp only [show 2 * (m + 1 + j) + 1 - q.length = 2 * (j + 1) by omega,
            show 2 * (m + 1 + j) - q.length = 2 * j + 1 by omega] at h2
          rw [h2, h1, Bool.not_not, ih (by omega)]
      have hbd := hpair m (by omega)
      rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)] at hbd
      simp only [show 2 * m + 1 - q.length = 0 by omega] at hbd
      rw [heven m le_rfl] at hbd
      cases hx : q[0]'(by omega) <;> simp [hx] at hbd

private lemma fracPow_expandWord_two_mul {v : List Bool} (hv : v ≠ []) (k : ℕ) :
    fracPow (thueMorseMorphism.expandWord v) (2 * k) =
      thueMorseMorphism.expandWord (fracPow v k) := by
  have hve := expandWord_ne_nil hv
  refine List.ext_getElem
    (by simp [length_fracPow hve, length_fracPow hv, UniformMorphism.length_expandWord])
    fun j hj _ ↦ ?_
  have hj' : j < 2 * k := by simpa [length_fracPow hve] using hj
  rw [getElem_fracPow hve hj', UniformMorphism.getElem_expandWord,
    UniformMorphism.getElem_expandWord, getElem_fracPow hv (by omega)]
  have hlen : (thueMorseMorphism.expandWord v).length = 2 * v.length :=
    UniformMorphism.length_expandWord _ _
  congr 1
  · congr 1; simp only [hlen]; exact mod_two_mul_div_two j v.length (List.length_pos_of_ne_nil hv)
  · exact Fin.ext (by simp only [hlen]; exact Nat.mod_mod_of_dvd j (dvd_mul_right 2 v.length))

private lemma fracPow_expandWord_two_mul_add_one {v : List Bool} (hv : v ≠ []) (k : ℕ) :
    fracPow (thueMorseMorphism.expandWord v) (2 * k + 1) =
      (thueMorseMorphism.expandWord (fracPow v (k + 1))).take (2 * k + 1) := by
  rw [← fracPow_expandWord_two_mul hv (k + 1), take_fracPow _ (by omega)]

private lemma fracPow_expandWord_rot1_two_mul_add_one {v : List Bool} (hv : v ≠ []) (k : ℕ) :
    fracPow ((thueMorseMorphism.expandWord v).rotate 1) (2 * k + 1) =
      (thueMorseMorphism.expandWord (fracPow v (k + 1))).drop 1 := by
  rw [← fracPow_expandWord_two_mul hv (k + 1), drop_one_fracPow (expandWord_ne_nil hv) (by omega)]
  simp [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]

private lemma fracPow_expandWord_rot1_two_mul {v : List Bool} (hv : v ≠ []) (k : ℕ) :
    fracPow ((thueMorseMorphism.expandWord v).rotate 1) (2 * k) =
      ((thueMorseMorphism.expandWord (fracPow v (k + 1))).drop 1).take (2 * k) := by
  rw [← fracPow_expandWord_rot1_two_mul_add_one hv k, take_fracPow _ (by omega)]

private lemma rot1_expandWord_eq {v : List Bool} (hv : v ≠ []) :
    (thueMorseMorphism.expandWord v).rotate 1 =
      ((thueMorseMorphism.expandWord (fracPow v (v.length + 1))).drop 1).take (2 * v.length) := by
  have hlen : ((thueMorseMorphism.expandWord v).rotate 1).length = 2 * v.length := by
    simp [UniformMorphism.length_expandWord]
  rw [← fracPow_length ((thueMorseMorphism.expandWord v).rotate 1), hlen,
    fracPow_expandWord_rot1_two_mul hv v.length]

private lemma infSlice_eq_expandWord_iff {u : List Bool} (hu : 2 ≤ u.length) (i : ℕ) :
    infSlice thueMorse i (2 * u.length) = thueMorseMorphism.expandWord u ↔
      ∃ j : ℕ, i = 2 * j ∧ infSlice thueMorse j u.length = u := by
  constructor
  · intro h
    rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
    · rw [infSlice_thueMorse_two_mul] at h; exact ⟨j, rfl, expandWord_thueMorse_injective h⟩
    · exfalso
      have h4 : infSlice thueMorse (2 * j + 1) 4 =
          [u[0]'(by omega), !(u[0]'(by omega)), u[1]'(by omega), !(u[1]'(by omega))] := by
        have ht := congrArg (List.take 4) h
        rw [infSlice_take, min_eq_left (by omega), show (4 : ℕ) = 2 * 2 from rfl,
          take_two_mul_expandWord] at ht
        have hu2 : u.take 2 = [u[0]'(by omega), u[1]'(by omega)] := by
          rcases u with _ | ⟨a, _ | ⟨b, r⟩⟩ <;> [simp at hu; simp at hu; rfl]
        rwa [hu2, expandWord_thueMorse_cons, expandWord_thueMorse_cons,
          UniformMorphism.expandWord_nil] at ht
      exact thueMorse_not_odd_block_pair j (u[0]'(by omega)) (u[1]'(by omega)) h4
  · rintro ⟨j, rfl, hj⟩; rw [infSlice_thueMorse_two_mul, hj]

private lemma infSlice_eq_expandWord_drop1_take_iff {w : List Bool} (hw : 4 ≤ w.length) (i : ℕ) :
    infSlice thueMorse i (2 * w.length - 2) =
        ((thueMorseMorphism.expandWord w).drop 1).take (2 * w.length - 2) ↔
      ∃ j : ℕ, i = 2 * j + 1 ∧ infSlice thueMorse j w.length = w := by
  constructor
  · intro h
    set mid := (w.drop 1).take (w.length - 2)
    have hmid_len : mid.length = w.length - 2 := by simp [mid]; omega
    have hmid : infSlice thueMorse (i + 1) (2 * mid.length) =
        thueMorseMorphism.expandWord mid := by
      have hd := congrArg (fun l ↦ (l.drop 1).take (2 * (w.length - 2))) h
      rw [infSlice_drop, infSlice_take, min_eq_left (by omega)] at hd
      rw [hmid_len]
      refine hd.trans (List.ext_getElem (by simp [UniformMorphism.length_expandWord, mid]; omega)
        fun r hr _ ↦ ?_)
      rw [List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop,
        UniformMorphism.getElem_expandWord, UniformMorphism.getElem_expandWord,
        List.getElem_take, List.getElem_drop]
      congr 1; · congr 1; omega
      · exact Fin.ext (by dsimp only; omega)
    obtain ⟨m, him, hm⟩ := (infSlice_eq_expandWord_iff (by omega) (i + 1)).1 hmid
    set j := m - 1; have hij : i = 2 * j + 1 := by omega
    subst hij
    refine ⟨j, rfl, List.ext_getElem (by simp) fun r hr _ ↦ ?_⟩
    have hr' : r < w.length := by simpa using hr
    rw [getElem_infSlice]
    by_cases hr0 : r = 0
    · subst hr0
      have h0 : thueMorse (2 * j + 1) =
          ((thueMorseMorphism.expandWord w).drop 1)[0]'(by
            simp [UniformMorphism.length_expandWord]; omega) := by
        have hs := congrArg (·[0]?) h
        rw [List.getElem?_eq_getElem (by simp; omega),
          List.getElem?_eq_getElem (by simp [UniformMorphism.length_expandWord]; omega),
          getElem_infSlice, List.getElem_take] at hs
        simpa using hs
      rw [thueMorse_two_mul_add_one, List.getElem_drop,
        UniformMorphism.getElem_expandWord, thueMorseMorphism_block] at h0
      simp only [show (1 + 0) / 2 = 0 by decide, show (1 + 0) % 2 = 1 by decide,
        show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at h0
      cases hx : thueMorse j <;> cases hy : w[0]'(by omega) <;> simp_all
    · by_cases hr_last : r = w.length - 1
      · subst hr_last
        have hl := infSlice_getElem_of_eq h (by omega : 2 * w.length - 3 < 2 * w.length - 2)
        rw [show 2 * j + 1 + (2 * w.length - 3) = 2 * (j + (w.length - 1)) by omega,
          thueMorse_two_mul, List.getElem_take, List.getElem_drop,
          UniformMorphism.getElem_expandWord, thueMorseMorphism_block] at hl
        simpa [show (1 + (2 * w.length - 3)) / 2 = w.length - 1 by omega,
          show (1 + (2 * w.length - 3)) % 2 = 0 by omega] using hl
      · have h1 := infSlice_getElem_of_eq hm (by omega : r - 1 < mid.length)
        rw [show m + (r - 1) = j + r by omega, List.getElem_take, List.getElem_drop] at h1
        exact h1.trans (by congr 1; omega)
  · rintro ⟨j, rfl, hj⟩
    have hd := congrArg (fun l ↦ (l.drop 1).take (2 * w.length - 2))
      (infSlice_thueMorse_two_mul j w.length)
    simpa [infSlice_drop, infSlice_take,
      min_eq_left (by omega : 2 * w.length - 2 ≤ 2 * w.length - 1), hj] using hd

private lemma infSlice_eq_expandWord_drop1_iff {w : List Bool} (hw : 4 ≤ w.length) (i : ℕ) :
    infSlice thueMorse i (2 * w.length - 1) = (thueMorseMorphism.expandWord w).drop 1 ↔
      ∃ j : ℕ, i = 2 * j + 1 ∧ infSlice thueMorse j w.length = w := by
  constructor
  · intro h
    have ht := congrArg (List.take (2 * w.length - 2)) h
    rw [infSlice_take, min_eq_left (by omega)] at ht
    exact (infSlice_eq_expandWord_drop1_take_iff hw i).1 ht
  · rintro ⟨j, rfl, hj⟩
    simpa [infSlice_drop, hj] using congrArg (List.drop 1) (infSlice_thueMorse_two_mul j w.length)

private lemma fracPowClass_expandWord_two_mul_subset_iff {p : List Bool} (hp : p ≠ [])
    {k : ℕ} (hk : 3 ≤ k) :
    fracPowClass (thueMorseMorphism.expandWord p) (2 * k) ⊆ oneSidedWordFactors thueMorse ↔
      fracPowClass p (k + 1) ⊆ oneSidedWordFactors thueMorse := by
  constructor
  · intro hsub t ht
    obtain ⟨v, hpv, rfl⟩ := mem_fracPowClass_iff.1 ht
    have hv := ne_nil_of_isConjugate hp hpv
    have hmem := hsub (mem_fracPowClass_iff.2
      ⟨_, mem_conjClass_expandWord_iff.2 (Or.inr ⟨v, hpv, rfl⟩), rfl⟩)
    rw [fracPow_expandWord_rot1_two_mul hv k] at hmem
    obtain ⟨i, hi⟩ := mem_oneSidedWordFactors_iff.1 hmem
    set w := fracPow v (k + 1)
    have hw_len : w.length = k + 1 := length_fracPow hv (k + 1)
    have hlen_eq : (((thueMorseMorphism.expandWord w).drop 1).take (2 * k)).length =
        2 * w.length - 2 := by simp [UniformMorphism.length_expandWord, hw_len]; omega
    rw [hlen_eq, show 2 * k = 2 * w.length - 2 by omega] at hi
    obtain ⟨j, _, hj⟩ := (infSlice_eq_expandWord_drop1_take_iff (by omega) i).1 hi
    exact mem_oneSidedWordFactors_iff.2 ⟨j, hj⟩
  · intro hsub t ht
    obtain ⟨u, hpu, rfl⟩ := mem_fracPowClass_iff.1 ht
    rcases mem_conjClass_expandWord_iff.1 hpu with ⟨v, hpv, rfl⟩ | ⟨v, hpv, rfl⟩
    · rw [fracPow_expandWord_two_mul (ne_nil_of_isConjugate hp hpv) k]
      exact expandWord_mem_factors_of_mem (isInfix_mem_oneSidedWordFactors
        (hsub (mem_fracPowClass_iff.2 ⟨v, hpv, rfl⟩)) (fracPow_isInfix_of_le v (by omega)))
    · rw [fracPow_expandWord_rot1_two_mul (ne_nil_of_isConjugate hp hpv) k]
      exact isInfix_mem_oneSidedWordFactors
        (expandWord_mem_factors_of_mem (hsub (mem_fracPowClass_iff.2 ⟨v, hpv, rfl⟩)))
        ((List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix)

private lemma fracPowClass_expandWord_two_mul_add_one_subset_iff {p : List Bool} (hp : p ≠ [])
    {k : ℕ} (hk : 3 ≤ k) :
    fracPowClass (thueMorseMorphism.expandWord p) (2 * k + 1) ⊆ oneSidedWordFactors thueMorse ↔
      fracPowClass p (k + 1) ⊆ oneSidedWordFactors thueMorse := by
  constructor
  · intro hsub
    exact (fracPowClass_expandWord_two_mul_subset_iff hp hk).1
      (fracPowClass_subset_of_le (by omega) hsub (fun _ hv _ htv ↦
        isInfix_mem_oneSidedWordFactors hv htv))
  · intro hsub t ht
    obtain ⟨u, hpu, rfl⟩ := mem_fracPowClass_iff.1 ht
    rcases mem_conjClass_expandWord_iff.1 hpu with ⟨v, hpv, rfl⟩ | ⟨v, hpv, rfl⟩
    · rw [fracPow_expandWord_two_mul_add_one (ne_nil_of_isConjugate hp hpv) k]
      exact isInfix_mem_oneSidedWordFactors
        (expandWord_mem_factors_of_mem (hsub (mem_fracPowClass_iff.2 ⟨v, hpv, rfl⟩)))
        (List.take_prefix _ _).isInfix
    · rw [fracPow_expandWord_rot1_two_mul_add_one (ne_nil_of_isConjugate hp hpv) k]
      exact isInfix_mem_oneSidedWordFactors
        (expandWord_mem_factors_of_mem (hsub (mem_fracPowClass_iff.2 ⟨v, hpv, rfl⟩)))
        (List.drop_suffix _ _).isInfix

private lemma mem_finiteFactors_wordPrefix_iff {w : ℕ → Bool} {u : List Bool} {m : ℕ} :
    u ∈ finiteFactors (wordPrefix w m) ↔ ∃ i : ℕ, i + u.length ≤ m ∧ infSlice w i u.length = u := by
  simp only [mem_finiteFactors_iff, wordPrefix_def]
  constructor
  · rintro ⟨s, t, hst⟩
    have hlen : s.length + (u.length + t.length) = m := by
      have := congrArg List.length hst; simpa [List.length_append] using this
    refine ⟨s.length, by omega, ?_⟩
    have htake : ((s ++ u ++ t).drop s.length).take u.length = u := by
      rw [List.append_assoc, List.drop_left, List.take_left]
    rwa [hst, infSlice_drop, infSlice_take, Nat.zero_add, min_eq_left (by omega)] at htake
  · rintro ⟨i, hle, hi⟩
    refine ⟨infSlice w 0 i, infSlice w (i + u.length) (m - (i + u.length)), ?_⟩
    rw [← hi, length_infSlice, show infSlice w 0 i ++ infSlice w i u.length =
        infSlice w 0 (i + u.length) by simpa using (infSlice_add w 0 i u.length).symm,
      show infSlice w 0 (i + u.length) ++ infSlice w (i + u.length) (m - (i + u.length)) =
        infSlice w 0 (i + u.length + (m - (i + u.length))) by
        simpa using (infSlice_add w 0 (i + u.length) (m - (i + u.length))).symm,
      Nat.add_sub_cancel' hle]

private lemma conjClass_expandWord_subset_prefix_iff {p : List Bool} (hp : 3 ≤ p.length) (m : ℕ) :
    conjClass (thueMorseMorphism.expandWord p) ⊆ finiteFactors (wordPrefix thueMorse m) ↔
      fracPowClass p (p.length + 1) ⊆ finiteFactors (wordPrefix thueMorse ((m + 1) / 2)) := by
  constructor
  · intro hsub t ht
    obtain ⟨v, hpv, rfl⟩ := mem_fracPowClass_iff.1 ht
    have hv_len : v.length = p.length := (isConjugate_length_eq hpv).symm
    have hv := List.ne_nil_of_length_pos (by omega : 0 < v.length)
    obtain ⟨i, hle, hi⟩ := mem_finiteFactors_wordPrefix_iff.1
      (hsub (mem_conjClass_expandWord_iff.2 (Or.inr ⟨v, hpv, rfl⟩)))
    set w := fracPow v (p.length + 1)
    have hw_len : w.length = p.length + 1 := length_fracPow hv _
    have hrot := rot1_expandWord_eq hv; rw [hv_len] at hrot
    have hlen2 : (((thueMorseMorphism.expandWord w).drop 1).take (2 * w.length - 2)).length =
        2 * w.length - 2 := by simp [UniformMorphism.length_expandWord, hw_len]; omega
    rw [hrot, show 2 * p.length = 2 * w.length - 2 by omega, hlen2] at hi hle
    obtain ⟨j, rfl, hj⟩ := (infSlice_eq_expandWord_drop1_take_iff (by omega) i).1 hi
    exact mem_finiteFactors_wordPrefix_iff.2 ⟨j, by omega, hj⟩
  · intro hsub u hu
    rcases mem_conjClass_expandWord_iff.1 hu with ⟨v, hpv, rfl⟩ | ⟨v, hpv, rfl⟩
    · have hv_len : v.length = p.length := (isConjugate_length_eq hpv).symm
      have hv := List.ne_nil_of_length_pos (by omega : 0 < v.length)
      obtain ⟨j, hle, hj⟩ := mem_finiteFactors_wordPrefix_iff.1
        (hsub (mem_fracPowClass_iff.2 ⟨v, hpv, rfl⟩))
      have hlen_w : (fracPow v (p.length + 1)).length = p.length + 1 := length_fracPow hv _
      have hv_slice : infSlice thueMorse j v.length = v := by
        have ht := congrArg (List.take v.length) hj
        rwa [infSlice_take, hlen_w, min_eq_left (by omega : v.length ≤ p.length + 1),
          take_fracPow v (by omega), fracPow_length] at ht
      refine mem_finiteFactors_wordPrefix_iff.2 ⟨2 * j, ?_, ?_⟩
      · rw [UniformMorphism.length_expandWord]; rw [hlen_w] at hle; omega
      · rw [UniformMorphism.length_expandWord, infSlice_thueMorse_two_mul, hv_slice]
    · have hv_len : v.length = p.length := (isConjugate_length_eq hpv).symm
      have hv := List.ne_nil_of_length_pos (by omega : 0 < v.length)
      obtain ⟨j, hle, hj⟩ := mem_finiteFactors_wordPrefix_iff.1
        (hsub (mem_fracPowClass_iff.2 ⟨v, hpv, rfl⟩))
      set w := fracPow v (p.length + 1)
      have hw_len : w.length = p.length + 1 := length_fracPow hv _
      have hrot := rot1_expandWord_eq hv; rw [hv_len] at hrot
      have hlen2 : (((thueMorseMorphism.expandWord w).drop 1).take (2 * w.length - 2)).length =
          2 * w.length - 2 := by simp [UniformMorphism.length_expandWord, hw_len]; omega
      rw [hrot, show 2 * p.length = 2 * w.length - 2 by omega]
      exact mem_finiteFactors_wordPrefix_iff.2 ⟨2 * j + 1, by rw [hlen2]; omega, by
        rw [hlen2]; exact (infSlice_eq_expandWord_drop1_take_iff (by omega) (2 * j + 1)).2
          ⟨j, rfl, hj⟩⟩

private lemma fracPowClass_expandWord_succ_subset_prefix_iff {p : List Bool} (hp : 3 ≤ p.length)
    (m : ℕ) :
    fracPowClass (thueMorseMorphism.expandWord p) (2 * p.length + 1) ⊆
        finiteFactors (wordPrefix thueMorse m) ↔
      fracPowClass p (p.length + 1) ⊆ finiteFactors (wordPrefix thueMorse (m / 2)) := by
  constructor
  · intro hsub t ht
    obtain ⟨v, hpv, rfl⟩ := mem_fracPowClass_iff.1 ht
    have hv := List.ne_nil_of_length_pos (by rw [← isConjugate_length_eq hpv]; omega)
    have hmem := hsub (mem_fracPowClass_iff.2
      ⟨_, mem_conjClass_expandWord_iff.2 (Or.inr ⟨v, hpv, rfl⟩), rfl⟩)
    rw [fracPow_expandWord_rot1_two_mul_add_one hv p.length] at hmem
    obtain ⟨i, hle, hi⟩ := mem_finiteFactors_wordPrefix_iff.1 hmem
    set w := fracPow v (p.length + 1)
    have hw_len : w.length = p.length + 1 := length_fracPow hv _
    have hlen_d : ((thueMorseMorphism.expandWord w).drop 1).length = 2 * w.length - 1 := by
      simp [UniformMorphism.length_expandWord]
    rw [hlen_d] at hi hle
    obtain ⟨j, rfl, hj⟩ := (infSlice_eq_expandWord_drop1_iff (by omega) i).1 hi
    exact mem_finiteFactors_wordPrefix_iff.2 ⟨j, by omega, hj⟩
  · intro hsub t ht
    obtain ⟨u, hpu, rfl⟩ := mem_fracPowClass_iff.1 ht
    rcases mem_conjClass_expandWord_iff.1 hpu with ⟨v, hpv, rfl⟩ | ⟨v, hpv, rfl⟩
    · have hv := List.ne_nil_of_length_pos (by rw [← isConjugate_length_eq hpv]; omega)
      obtain ⟨j, hle, hj⟩ := mem_finiteFactors_wordPrefix_iff.1
        (hsub (mem_fracPowClass_iff.2 ⟨v, hpv, rfl⟩))
      set w := fracPow v (p.length + 1)
      have hw_len : w.length = p.length + 1 := length_fracPow hv _
      have hlen_t : ((thueMorseMorphism.expandWord w).take (2 * w.length - 1)).length =
          2 * w.length - 1 := by simp [UniformMorphism.length_expandWord]
      rw [fracPow_expandWord_two_mul_add_one hv p.length,
        show 2 * p.length + 1 = 2 * w.length - 1 by omega]
      exact mem_finiteFactors_wordPrefix_iff.2 ⟨2 * j, by rw [hlen_t]; omega, by
        rw [hlen_t]
        simpa [infSlice_take, min_eq_left (by omega : 2 * w.length - 1 ≤ 2 * w.length), hj] using
          congrArg (List.take (2 * w.length - 1)) (infSlice_thueMorse_two_mul j w.length)⟩
    · have hv := List.ne_nil_of_length_pos (by rw [← isConjugate_length_eq hpv]; omega)
      obtain ⟨j, hle, hj⟩ := mem_finiteFactors_wordPrefix_iff.1
        (hsub (mem_fracPowClass_iff.2 ⟨v, hpv, rfl⟩))
      set w := fracPow v (p.length + 1)
      have hw_len : w.length = p.length + 1 := length_fracPow hv _
      have hlen_d : ((thueMorseMorphism.expandWord w).drop 1).length = 2 * w.length - 1 := by
        simp [UniformMorphism.length_expandWord]
      rw [fracPow_expandWord_rot1_two_mul_add_one hv p.length]
      exact mem_finiteFactors_wordPrefix_iff.2 ⟨2 * j + 1, by rw [hlen_d]; omega, by
        rw [hlen_d]; exact (infSlice_eq_expandWord_drop1_iff (by omega) (2 * j + 1)).2
          ⟨j, rfl, hj⟩⟩

private lemma fracPowClass_tmMuPow_succ_subset_prefix_iff {p : List Bool} (hp : 3 ≤ p.length)
    (k m : ℕ) :
    fracPowClass (tmMuPow k p) ((tmMuPow k p).length + 1) ⊆
        finiteFactors (wordPrefix thueMorse m) ↔
      fracPowClass p (p.length + 1) ⊆ finiteFactors (wordPrefix thueMorse (m / 2 ^ k)) := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    rw [tmMuPow_succ, UniformMorphism.length_expandWord]
    have hlen : 3 ≤ (tmMuPow k p).length := by
      rw [length_tmMuPow]; have := Nat.one_le_pow k 2 (by decide); nlinarith
    rw [fracPowClass_expandWord_succ_subset_prefix_iff hlen m, ih (m / 2),
      Nat.div_div_eq_div_mul, ← pow_succ']

/-- Exact prefix scaling law for iterated Thue–Morse images (`|p| ≥ 3`, `k ≥ 1`). -/
theorem conjClass_muPow_subset_thueMorse_prefix_iff {p : List Bool} (hp : 3 ≤ p.length)
    {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    conjClass (tmMuPow k p) ⊆ finiteFactors (wordPrefix thueMorse m) ↔
      fracPowClass p (p.length + 1) ⊆ finiteFactors (wordPrefix thueMorse ((m + 1) / 2 ^ k)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm 1 r, tmMuPow_succ]
  have hlen : 3 ≤ (tmMuPow r p).length := by
    rw [length_tmMuPow]; have := Nat.one_le_pow r 2 (by decide); nlinarith
  rw [conjClass_expandWord_subset_prefix_iff hlen m,
    fracPowClass_tmMuPow_succ_subset_prefix_iff hp r ((m + 1) / 2),
    Nat.div_div_eq_div_mul, ← pow_succ']

end MorphismInvariance

/-! ### 3. Complete Classification of Primitive Roots, Fractional Powers, and Prefix Thresholds -/

section Classification

private abbrev tm16 : List Bool :=
  [false, true, true, false, true, false, false, true,
   true, false, false, true, false, true, true, false]

private lemma wordPrefix_thueMorse_16 : wordPrefix thueMorse 16 = tm16 := by
  simp only [wordPrefix_def, infSlice_def, thueMorse_def, tm16]; decide

private lemma wordPrefix_thueMorse_le_16 {m : ℕ} (hm : m ≤ 16) :
    wordPrefix thueMorse m = tm16.take m := by
  rw [← wordPrefix_thueMorse_16, wordPrefix_def, wordPrefix_def, infSlice_take, min_eq_left hm]

private lemma finiteFactors_wordPrefix_mono {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    finiteFactors (wordPrefix thueMorse m₁) ⊆ finiteFactors (wordPrefix thueMorse m₂) := by
  have htake : wordPrefix thueMorse m₁ = (wordPrefix thueMorse m₂).take m₁ := by
    rw [wordPrefix_def, wordPrefix_def, infSlice_take, min_eq_left h]
  intro u hu
  rw [htake] at hu
  exact hu.trans (List.take_prefix m₁ _).isInfix

private lemma conjClass_forall_iff {p : List Bool} (hp : p ≠ []) (P : List Bool → Prop) :
    (∀ u ∈ conjClass p, P u) ↔ ∀ r ∈ List.range p.length, P (p.rotate r) := by
  rw [conjClass_eq_image_rotate hp]
  simp [Set.mem_image]

private lemma fracPowClass_forall_iff {p : List Bool} (hp : p ≠ []) (n : ℕ)
    (P : List Bool → Prop) :
    (∀ u ∈ fracPowClass p n, P u) ↔ ∀ r ∈ List.range p.length, P (fracPow (p.rotate r) n) := by
  rw [fracPowClass_def, conjClass_eq_image_rotate hp]
  simp [Set.mem_image]

private lemma subset_factors_of_tm16 {S : Set (List Bool)}
    (h : ∀ u ∈ S, u <:+: tm16) : S ⊆ oneSidedWordFactors thueMorse := fun u hu ↦ by
  have h16 := wordPrefix_mem_oneSidedWordFactors thueMorse 16
  rw [wordPrefix_thueMorse_16] at h16
  exact isInfix_mem_oneSidedWordFactors h16 (h u hu)

private lemma subset_prefix_iff_le {S : Set (List Bool)} {T : ℕ} (hT1 : 1 ≤ T) (hT16 : T ≤ 16)
    (hyes : ∀ u ∈ S, u <:+: tm16.take T) (hno : ¬ ∀ u ∈ S, u <:+: tm16.take (T - 1)) (m : ℕ) :
    S ⊆ finiteFactors (wordPrefix thueMorse m) ↔ T ≤ m := by
  constructor
  · intro hsub
    by_contra hlt
    apply hno
    intro u hu
    have hm : u ∈ finiteFactors (wordPrefix thueMorse (T - 1)) :=
      finiteFactors_wordPrefix_mono (by omega) (hsub hu)
    rwa [wordPrefix_thueMorse_le_16 (by omega), mem_finiteFactors_iff] at hm
  · intro hle u hu
    refine finiteFactors_wordPrefix_mono hle ?_
    rw [wordPrefix_thueMorse_le_16 hT16, mem_finiteFactors_iff]
    exact hyes u hu

private lemma not_mem_factors_three_eq (b : Bool) :
    [b, b, b] ∉ oneSidedWordFactors thueMorse := by
  intro h
  obtain ⟨i, hi⟩ := mem_oneSidedWordFactors_iff.1 h
  have h0 := infSlice_getElem_of_eq hi (by decide : 0 < 3)
  have h1 := infSlice_getElem_of_eq hi (by decide : 1 < 3)
  have h2 := infSlice_getElem_of_eq hi (by decide : 2 < 3)
  exact thueMorse_no_three_consecutive i ⟨by simpa using h0.trans h1.symm,
    by simpa using h1.trans h2.symm⟩

private lemma not_mem_factors_alt_five (b : Bool) :
    [b, !b, b, !b, b] ∉ oneSidedWordFactors thueMorse :=
  fun h ↦ thueMorse_overlap_free ⟨b, [!b], h⟩

private lemma not_mem_factors_aabaa (b : Bool) :
    [b, b, !b, b, b] ∉ oneSidedWordFactors thueMorse := by
  intro h
  obtain ⟨i, hi⟩ := mem_oneSidedWordFactors_iff.1 h
  have h0 := infSlice_getElem_of_eq hi (by decide : 0 < 5)
  have h1 := infSlice_getElem_of_eq hi (by decide : 1 < 5)
  have h3 := infSlice_getElem_of_eq hi (by decide : 3 < 5)
  have h4 := infSlice_getElem_of_eq hi (by decide : 4 < 5)
  rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
  · exact thueMorse_ne_succ_even k (by simpa using h0.trans h1.symm)
  · have heq : thueMorse (2 * (k + 2)) = thueMorse (2 * (k + 2) + 1) := by
      have : thueMorse (2 * k + 1 + 3) = thueMorse (2 * k + 1 + 4) := h3.trans h4.symm
      rwa [show 2 * k + 1 + 3 = 2 * (k + 2) by omega,
        show 2 * k + 1 + 4 = 2 * (k + 2) + 1 by omega] at this
    exact thueMorse_ne_succ_even (k + 2) heq

private def hasForbiddenTMInfix (u : List Bool) : Bool :=
  decide ([false, false, false] <:+: u ∨ [true, true, true] <:+: u ∨
    [false, true, false, true, false] <:+: u ∨ [true, false, true, false, true] <:+: u)

private lemma not_mem_factors_of_hasForbiddenTMInfix {u : List Bool}
    (hf : hasForbiddenTMInfix u = true) : u ∉ oneSidedWordFactors thueMorse := by
  intro hu
  simp only [hasForbiddenTMInfix, decide_eq_true_eq] at hf
  rcases hf with h | h | h | h
  · exact not_mem_factors_three_eq false (isInfix_mem_oneSidedWordFactors hu h)
  · exact not_mem_factors_three_eq true (isInfix_mem_oneSidedWordFactors hu h)
  · exact not_mem_factors_alt_five false (isInfix_mem_oneSidedWordFactors hu h)
  · exact not_mem_factors_alt_five true (isInfix_mem_oneSidedWordFactors hu h)

/-- Canonical classification predicate for primitive words whose conjugacy class is contained in
`oneSidedWordFactors thueMorse`. -/
def IsTMPrimRoot (p : List Bool) : Prop :=
  IsConjugate p [false] ∨ IsConjugate p [true] ∨
    (∃ k : ℕ, IsConjugate p (tmMuPow k [false, true])) ∨
    (∃ k : ℕ, IsConjugate p (tmMuPow k [false, false, true])) ∨
    (∃ k : ℕ, IsConjugate p (tmMuPow k [false, true, true]))

theorem isTMPrimRoot_iff {p : List Bool} :
    IsTMPrimRoot p ↔
      IsConjugate p [false] ∨ IsConjugate p [true] ∨
        (∃ k : ℕ, IsConjugate p (tmMuPow k [false, true])) ∨
        (∃ k : ℕ, IsConjugate p (tmMuPow k [false, false, true])) ∨
        (∃ k : ℕ, IsConjugate p (tmMuPow k [false, true, true])) := by rfl

private def goodShortWord (p : List Bool) : Bool :=
  decide ((∀ d ∈ List.range p.length, d = 0 ∨ p.rotate d ≠ p) ∧
    ∀ r ∈ List.range p.length, hasForbiddenTMInfix (p.rotate r) = false)

private def shortPrimCandidates : List (List Bool) :=
  [[false], [true],
   [false, true], [true, false],
   [false, false, true], [false, true, false], [true, false, false],
   [false, true, true], [true, true, false], [true, false, true],
   [false, true, true, false], [true, true, false, false],
   [true, false, false, true], [false, false, true, true]]

private lemma goodShortWord_mem_candidates {p : List Bool} (hp1 : 1 ≤ p.length)
    (hp5 : p.length ≤ 5) (hg : goodShortWord p = true) : p ∈ shortPrimCandidates := by
  rcases p with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | _⟩⟩⟩⟩⟩
  · simp at hp1
  · revert hg; cases b0 <;> decide
  · revert hg; cases b0 <;> cases b1 <;> decide
  · revert hg; cases b0 <;> cases b1 <;> cases b2 <;> decide
  · revert hg; cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
  · revert hg; cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide
  · simp at hp5; omega

private lemma isTMPrimRoot_of_mem_candidates {p : List Bool} (h : p ∈ shortPrimCandidates) :
    IsTMPrimRoot p := by
  have hmu1 : tmMuPow 1 [false, true] = [false, true, true, false] := by
    rw [tmMuPow_succ, tmMuPow_zero, expandWord_thueMorse_cons, expandWord_thueMorse_cons,
      UniformMorphism.expandWord_nil]; rfl
  simp only [shortPrimCandidates, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (isConjugate_refl _)
  · exact Or.inr (Or.inl (isConjugate_refl _))
  · exact Or.inr (Or.inr (Or.inl ⟨0, by rw [tmMuPow_zero]⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨0, by rw [tmMuPow_zero]; exact ⟨[true], [false], rfl, rfl⟩⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨0, by rw [tmMuPow_zero]⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨0, by rw [tmMuPow_zero]; exact isConjugate_iff_exists_rotate.2 ⟨2, rfl⟩⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨0, by rw [tmMuPow_zero]; exact isConjugate_iff_exists_rotate.2 ⟨1, rfl⟩⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨0, by rw [tmMuPow_zero]⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr
      ⟨0, by rw [tmMuPow_zero]; exact isConjugate_iff_exists_rotate.2 ⟨2, rfl⟩⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr
      ⟨0, by rw [tmMuPow_zero]; exact isConjugate_iff_exists_rotate.2 ⟨1, rfl⟩⟩)))
  · exact Or.inr (Or.inr (Or.inl ⟨1, hmu1.symm ▸ isConjugate_refl _⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨1, hmu1.symm ▸ isConjugate_iff_exists_rotate.2 ⟨3, rfl⟩⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨1, hmu1.symm ▸ isConjugate_iff_exists_rotate.2 ⟨2, rfl⟩⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨1, hmu1.symm ▸ isConjugate_iff_exists_rotate.2 ⟨1, rfl⟩⟩))

private lemma take_rotate_one_eq_drop_one (u : List Bool) :
    (u.rotate 1).take (u.length - 1) = u.drop 1 := by
  cases u with
  | nil => rfl
  | cons a xs => simp [List.rotate_cons_succ]

private lemma isConjugate_expandWord_of_isConjugate {u v : List Bool} (h : IsConjugate u v) :
    IsConjugate (thueMorseMorphism.expandWord u) (thueMorseMorphism.expandWord v) := by
  obtain ⟨r, rfl⟩ := isConjugate_iff_exists_rotate.1 h
  exact isConjugate_iff_exists_rotate.2 ⟨2 * r, expandWord_rotate u r⟩

/-- **Complete classification of primitive conjugacy classes in `Fac(thueMorse)`**: every primitive
word `p` with `conjClass p ⊆ oneSidedWordFactors thueMorse` satisfies `IsTMPrimRoot p`. -/
theorem tmPrimRoot_of_conjClass_subset {p : List Bool} (hp : IsPrimitive p)
    (hsub : conjClass p ⊆ oneSidedWordFactors thueMorse) : IsTMPrimRoot p := by
  suffices hall : ∀ n : ℕ, ∀ p : List Bool, p.length = n → IsPrimitive p →
      conjClass p ⊆ oneSidedWordFactors thueMorse → IsTMPrimRoot p from
    hall p.length p rfl hp hsub
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p hplen hp hsub
    have hp_pos : 1 ≤ p.length := List.length_pos_of_ne_nil (isPrimitive_iff.1 hp).1
    by_cases hle5 : p.length ≤ 5
    · refine isTMPrimRoot_of_mem_candidates (goodShortWord_mem_candidates hp_pos hle5 ?_)
      simp only [goodShortWord, decide_eq_true_eq, List.mem_range]
      refine ⟨fun d hd ↦ ?_, fun r _ ↦ ?_⟩
      · by_cases hd0 : d = 0
        · exact Or.inl hd0
        · exact Or.inr ((isPrimitive_iff.1 hp).2 d (Nat.pos_of_ne_zero hd0) hd)
      · by_contra htrue
        rw [Bool.not_eq_false] at htrue
        exact not_mem_factors_of_hasForbiddenTMInfix htrue
          (hsub (isConjugate_iff_exists_rotate.2 ⟨r, rfl⟩))
    · have hp6 : 6 ≤ p.length := by omega
      have hex_i : ∀ r : ℕ, ∃ i : ℕ, infSlice thueMorse i p.length = p.rotate r := fun r ↦ by
        obtain ⟨i, hi⟩ := mem_oneSidedWordFactors_iff.1
          (hsub (isConjugate_iff_exists_rotate.2 ⟨r, rfl⟩))
        rw [List.length_rotate] at hi
        exact ⟨i, hi⟩
      choose idx hidx using hex_i
      have hstep : ∀ r : ℕ, idx (r + 1) % 2 = (idx r + 1) % 2 := fun r ↦ by
        have hd := congrArg (List.drop 1) (hidx r)
        have ht := congrArg (List.take (p.length - 1)) (hidx (r + 1))
        have htr : ((p.rotate r).rotate 1).take (p.length - 1) = (p.rotate r).drop 1 := by
          have h1 := take_rotate_one_eq_drop_one (p.rotate r)
          rwa [List.length_rotate] at h1
        rw [infSlice_drop] at hd
        rw [infSlice_take, min_eq_left (by omega), ← List.rotate_rotate, htr] at ht
        exact thueMorse_factor_sync (by omega) (ht.trans hd.symm)
      have hpar : ∀ r : ℕ, idx r % 2 = (idx 0 + r) % 2 := by
        intro r; induction r with
        | zero => simp
        | succ r ihr => rw [hstep r, ← Nat.add_assoc]; omega
      have hper : idx p.length % 2 = idx 0 % 2 := by
        have heq : infSlice thueMorse (idx p.length) p.length =
            infSlice thueMorse (idx 0) p.length := by
          rw [hidx p.length, hidx 0, List.rotate_length, List.rotate_zero]
        exact thueMorse_factor_sync (by omega) heq
      have heven : p.length % 2 = 0 := by
        have h := (hpar p.length).symm.trans hper; omega
      set m := p.length / 2
      have hpm : p.length = 2 * m := by omega
      have hm3 : 3 ≤ m := by omega
      obtain ⟨r₀, hr₀_even⟩ : ∃ r₀ : ℕ, idx r₀ % 2 = 0 := by
        by_cases h0 : idx 0 % 2 = 0
        · exact ⟨0, h0⟩
        · exact ⟨1, by rw [hpar 1]; omega⟩
      set j := idx r₀ / 2
      have hj : idx r₀ = 2 * j := by omega
      set q := infSlice thueMorse j m
      have hq_len : q.length = m := length_infSlice thueMorse j m
      have hp'_eq : p.rotate r₀ = thueMorseMorphism.expandWord q := by
        rw [← hidx r₀, hj, hpm, infSlice_thueMorse_two_mul]
      have hp_conj : IsConjugate p (thueMorseMorphism.expandWord q) :=
        isConjugate_iff_exists_rotate.2 ⟨r₀, hp'_eq⟩
      have hq_prim : IsPrimitive q :=
        isPrimitive_expandWord_iff.1 (isPrimitive_of_isConjugate hp_conj hp)
      have hq_sub : conjClass q ⊆ oneSidedWordFactors thueMorse := by
        have hexp_ne := expandWord_ne_nil (isPrimitive_iff.1 hq_prim).1
        have hexp_sub : fracPowClass (thueMorseMorphism.expandWord q) (2 * m) ⊆
            oneSidedWordFactors thueMorse := by
          have hlen_exp : (thueMorseMorphism.expandWord q).length = 2 * m := by
            rw [UniformMorphism.length_expandWord, hq_len]
          rw [← hlen_exp, fracPowClass_self_length hexp_ne, ← conjClass_eq_iff.2 hp_conj]
          exact hsub
        have hqm1 := (fracPowClass_expandWord_two_mul_subset_iff
          (isPrimitive_iff.1 hq_prim).1 hm3).1 hexp_sub
        have hqm := fracPowClass_subset_of_le (by omega : m ≤ m + 1) hqm1 fun _ hv _ htv ↦
          isInfix_mem_oneSidedWordFactors hv htv
        rwa [← hq_len, fracPowClass_self_length (isPrimitive_iff.1 hq_prim).1] at hqm
      rcases ih m (by omega) q hq_len hq_prim hq_sub with
        hq0 | hq1 | ⟨k, hqk⟩ | ⟨k, hqk⟩ | ⟨k, hqk⟩
      · have := isConjugate_length_eq hq0; simp [hq_len] at this; omega
      · have := isConjugate_length_eq hq1; simp [hq_len] at this; omega
      · exact Or.inr (Or.inr (Or.inl ⟨k + 1, isConjugate_trans hp_conj
          (tmMuPow_succ k [false, true] ▸ isConjugate_expandWord_of_isConjugate hqk)⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k + 1, isConjugate_trans hp_conj
          (tmMuPow_succ k [false, false, true] ▸ isConjugate_expandWord_of_isConjugate hqk)⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k + 1, isConjugate_trans hp_conj
          (tmMuPow_succ k [false, true, true] ▸ isConjugate_expandWord_of_isConjugate hqk)⟩)))

theorem isPrimitive_tmMuPow {u : List Bool} (hu : IsPrimitive u) (k : ℕ) :
    IsPrimitive (tmMuPow k u) := by
  induction k with
  | zero => exact hu
  | succ k ih => rw [tmMuPow_succ]; exact isPrimitive_expandWord_iff.2 ih

private lemma isConjugate_expandWord_iff_of_prim {u v : List Bool} (hu : IsPrimitive u)
    (hu2 : 2 ≤ u.length) :
    IsConjugate (thueMorseMorphism.expandWord u) (thueMorseMorphism.expandWord v) ↔
      IsConjugate u v := by
  refine ⟨fun h ↦ ?_, isConjugate_expandWord_of_isConjugate⟩
  rcases mem_conjClass_expandWord_iff.1 h with ⟨w, huw, hw⟩ | ⟨w, huw, hw⟩
  · exact (expandWord_thueMorse_injective hw) ▸ huw
  · exfalso
    have hw_prim : IsPrimitive w := isPrimitive_of_isConjugate huw hu
    have hw_len : w.length = u.length := (isConjugate_length_eq huw).symm
    have hv_len : v.length = w.length := by
      have := congrArg List.length hw
      simpa [UniformMorphism.length_expandWord] using this
    refine (isPrimitive_iff.1 hw_prim).2 1 (by decide) (by omega) ?_
    refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
    have hjw : j < w.length := by simpa using hj
    have h0 := congrArg (fun l : List Bool ↦ l[2 * j]?) hw
    have h1 := congrArg (fun l : List Bool ↦ l[2 * j + 1]?) hw
    rw [List.getElem?_eq_getElem (by simp [UniformMorphism.length_expandWord, hv_len]; omega),
      List.getElem?_eq_getElem (by simp [UniformMorphism.length_expandWord]; omega),
      Option.some.injEq, UniformMorphism.getElem_expandWord, List.getElem_rotate,
      UniformMorphism.getElem_expandWord, thueMorseMorphism_block, thueMorseMorphism_block] at h0
    rw [List.getElem?_eq_getElem (by simp [UniformMorphism.length_expandWord, hv_len]; omega),
      List.getElem?_eq_getElem (by simp [UniformMorphism.length_expandWord]; omega),
      Option.some.injEq, UniformMorphism.getElem_expandWord, List.getElem_rotate,
      UniformMorphism.getElem_expandWord, thueMorseMorphism_block, thueMorseMorphism_block] at h1
    have hm0 : (2 * j + 1) % (2 * w.length) = 2 * j + 1 := Nat.mod_eq_of_lt (by omega)
    have hm1_div : (2 * j + 1 + 1) % (2 * w.length) / 2 = (j + 1) % w.length := by
      rw [show 2 * j + 1 + 1 = 2 * (j + 1) by omega,
        mod_two_mul_div_two (2 * (j + 1)) w.length (by omega)]
      simp [show 2 * (j + 1) / 2 = j + 1 by omega]
    have hm1_mod : (2 * j + 1 + 1) % (2 * w.length) % 2 = 0 := by
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 2 w.length)]; omega
    simp only [show (2 * j) / 2 = j by omega, show (2 * j) % 2 = 0 by omega,
      show (2 * j + 1) / 2 = j by omega, show (2 * j + 1) % 2 = 1 by omega,
      hm0, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte,
      UniformMorphism.length_expandWord] at h0
    simp only [show (2 * j + 1) / 2 = j by omega, show (2 * j + 1) % 2 = 1 by omega,
      show (1 : ℕ) ≠ 0 by decide, ↓reduceIte,
      UniformMorphism.length_expandWord, hm1_div, hm1_mod] at h1
    rw [List.getElem_rotate, ← h1, h0, Bool.not_not]

theorem not_isConjugate_tmMuPow_001_011 (k : ℕ) :
    ¬ IsConjugate (tmMuPow k [false, false, true]) (tmMuPow k [false, true, true]) := by
  induction k with
  | zero =>
    rw [tmMuPow_zero, tmMuPow_zero, isConjugate_iff_exists_rotate]
    rintro ⟨r, hr⟩
    rw [← List.rotate_mod] at hr
    have hlt : r % 3 < 3 := Nat.mod_lt r (by decide)
    have hr' : [false, false, true].rotate (r % 3) = [false, true, true] := hr
    interval_cases (r % 3) <;> revert hr' <;> decide
  | succ k ih =>
    have hp001 : IsPrimitive [false, false, true] := by
      rw [isPrimitive_iff]
      refine ⟨by decide, fun d hd1 hd3 ↦ ?_⟩
      simp only [List.length_cons, List.length_nil] at hd3
      interval_cases d <;> decide
    rw [tmMuPow_succ, tmMuPow_succ, isConjugate_expandWord_iff_of_prim
      (isPrimitive_tmMuPow hp001 k)
      (by rw [length_tmMuPow]; have := Nat.one_le_pow k 2 (by decide); simp; omega)]
    exact ih

theorem fracPowClass_singleton_thueMorse_iff (b : Bool) (n : ℕ) :
    fracPowClass [b] n ⊆ oneSidedWordFactors thueMorse ↔ n ≤ 2 := by
  constructor
  · intro hsub
    exact le_two_mul_length_of_fracPow_mem_thueMorse (List.cons_ne_nil _ _)
      (hsub (mem_fracPowClass_iff.2 ⟨[b], isConjugate_refl _, rfl⟩))
  · intro hn2
    have h2 : fracPowClass [b] 2 ⊆ oneSidedWordFactors thueMorse :=
      subset_factors_of_tm16 ((fracPowClass_forall_iff (List.cons_ne_nil _ _) 2 _).2
        (by cases b <;> (simp only [fracPow_def]; decide)))
    exact fracPowClass_subset_of_le hn2 h2 fun _ hv _ htv ↦ isInfix_mem_oneSidedWordFactors hv htv

theorem fracPowClass_01_thueMorse_iff (n : ℕ) :
    fracPowClass [false, true] n ⊆ oneSidedWordFactors thueMorse ↔ n ≤ 4 := by
  constructor
  · intro hsub
    exact le_two_mul_length_of_fracPow_mem_thueMorse (by decide)
      (hsub (mem_fracPowClass_iff.2 ⟨[false, true], isConjugate_refl _, rfl⟩))
  · intro hn4
    have h4 : fracPowClass [false, true] 4 ⊆ oneSidedWordFactors thueMorse :=
      subset_factors_of_tm16 ((fracPowClass_forall_iff (by decide) 4 _).2
        (by simp only [fracPow_def]; decide))
    exact fracPowClass_subset_of_le hn4 h4 fun _ hv _ htv ↦ isInfix_mem_oneSidedWordFactors hv htv

private lemma fracPowClass_001_thueMorse_iff (n : ℕ) :
    fracPowClass [false, false, true] n ⊆ oneSidedWordFactors thueMorse ↔ n ≤ 4 := by
  constructor
  · intro hsub
    by_contra hgt
    have h5 := fracPowClass_subset_of_le (by omega : 5 ≤ n) hsub fun _ hv _ htv ↦
      isInfix_mem_oneSidedWordFactors hv htv
    have hm := h5 (mem_fracPowClass_iff.2 ⟨[false, false, true], isConjugate_refl _, rfl⟩)
    have hval : fracPow [false, false, true] 5 = [false, false, true, false, false] := by
      simp only [fracPow_def]; decide
    rw [hval] at hm
    exact not_mem_factors_aabaa false hm
  · intro hn4
    have h4 : fracPowClass [false, false, true] 4 ⊆ oneSidedWordFactors thueMorse :=
      subset_factors_of_tm16 ((fracPowClass_forall_iff (by decide) 4 _).2
        (by simp only [fracPow_def]; decide))
    exact fracPowClass_subset_of_le hn4 h4 fun _ hv _ htv ↦ isInfix_mem_oneSidedWordFactors hv htv

private lemma fracPowClass_011_thueMorse_iff (n : ℕ) :
    fracPowClass [false, true, true] n ⊆ oneSidedWordFactors thueMorse ↔ n ≤ 4 := by
  constructor
  · intro hsub
    by_contra hgt
    have h5 := fracPowClass_subset_of_le (by omega : 5 ≤ n) hsub fun _ hv _ htv ↦
      isInfix_mem_oneSidedWordFactors hv htv
    have hm := h5 (mem_fracPowClass_iff.2
      ⟨[true, true, false], isConjugate_iff_exists_rotate.2 ⟨1, rfl⟩, rfl⟩)
    have hval : fracPow [true, true, false] 5 = [true, true, false, true, true] := by
      simp only [fracPow_def]; decide
    rw [hval] at hm
    exact not_mem_factors_aabaa true hm
  · intro hn4
    have h4 : fracPowClass [false, true, true] 4 ⊆ oneSidedWordFactors thueMorse :=
      subset_factors_of_tm16 ((fracPowClass_forall_iff (by decide) 4 _).2
        (by simp only [fracPow_def]; decide))
    exact fracPowClass_subset_of_le hn4 h4 fun _ hv _ htv ↦ isInfix_mem_oneSidedWordFactors hv htv

theorem fracPowClass_muPow_01_thueMorse_iff {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    fracPowClass (tmMuPow k [false, true]) n ⊆ oneSidedWordFactors thueMorse ↔
      n ≤ 3 * 2 ^ k + 1 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  rw [Nat.add_comm 1 r]
  induction r generalizing n with
  | zero =>
    rw [tmMuPow_succ, tmMuPow_zero, show 3 * 2 ^ 1 + 1 = 7 by norm_num]
    constructor
    · intro hsub
      by_contra hgt
      have h8 := fracPowClass_subset_of_le (by omega : 2 * 4 ≤ n) hsub fun _ hv _ htv ↦
        isInfix_mem_oneSidedWordFactors hv htv
      have h5 := (fracPowClass_expandWord_two_mul_subset_iff (by decide) (by decide : 3 ≤ 4)).1 h8
      have := (fracPowClass_01_thueMorse_iff 5).1 h5
      omega
    · intro hn7
      have h7 : fracPowClass (thueMorseMorphism.expandWord [false, true]) (2 * 3 + 1) ⊆
          oneSidedWordFactors thueMorse :=
        (fracPowClass_expandWord_two_mul_add_one_subset_iff (by decide) (by decide : 3 ≤ 3)).2
          ((fracPowClass_01_thueMorse_iff 4).2 le_rfl)
      exact fracPowClass_subset_of_le hn7 h7 fun _ hv _ htv ↦ isInfix_mem_oneSidedWordFactors hv htv
  | succ r ih =>
    rw [tmMuPow_succ]
    have hne : tmMuPow (r + 1) [false, true] ≠ [] :=
      List.ne_nil_of_length_pos (by rw [length_tmMuPow]; simp)
    have hpow := Nat.one_le_pow (r + 1) 2 (by decide)
    have htop_eq : 3 * 2 ^ (r + 2) + 1 = 2 * (3 * 2 ^ (r + 1)) + 1 := by
      rw [show r + 2 = (r + 1) + 1 by omega, pow_succ]; ring
    rw [htop_eq]
    constructor
    · intro hsub
      by_contra hgt
      have hev := fracPowClass_subset_of_le
        (by omega : 2 * (3 * 2 ^ (r + 1) + 1) ≤ n) hsub fun _ hv _ htv ↦
          isInfix_mem_oneSidedWordFactors hv htv
      have hup := (fracPowClass_expandWord_two_mul_subset_iff hne (by omega)).1 hev
      have := (ih (3 * 2 ^ (r + 1) + 2)).1 hup
      omega
    · intro hle
      have htop : fracPowClass (thueMorseMorphism.expandWord (tmMuPow (r + 1) [false, true]))
          (2 * (3 * 2 ^ (r + 1)) + 1) ⊆ oneSidedWordFactors thueMorse :=
        (fracPowClass_expandWord_two_mul_add_one_subset_iff hne (by omega)).2
          ((ih (3 * 2 ^ (r + 1) + 1)).2 le_rfl)
      exact fracPowClass_subset_of_le hle htop fun _ hv _ htv ↦
        isInfix_mem_oneSidedWordFactors hv htv

theorem fracPowClass_muPow_001_thueMorse_iff (k n : ℕ) :
    fracPowClass (tmMuPow k [false, false, true]) n ⊆ oneSidedWordFactors thueMorse ↔
      n ≤ 3 * 2 ^ k + 1 := by
  induction k generalizing n with
  | zero => simpa using fracPowClass_001_thueMorse_iff n
  | succ k ih =>
    rw [tmMuPow_succ]
    have hne : tmMuPow k [false, false, true] ≠ [] :=
      List.ne_nil_of_length_pos (by rw [length_tmMuPow]; simp)
    have hpow := Nat.one_le_pow k 2 (by decide)
    have htop_eq : 3 * 2 ^ (k + 1) + 1 = 2 * (3 * 2 ^ k) + 1 := by rw [pow_succ]; ring
    rw [htop_eq]
    constructor
    · intro hsub
      by_contra hgt
      have hev := fracPowClass_subset_of_le
        (by omega : 2 * (3 * 2 ^ k + 1) ≤ n) hsub fun _ hv _ htv ↦
          isInfix_mem_oneSidedWordFactors hv htv
      have hup := (fracPowClass_expandWord_two_mul_subset_iff hne (by omega)).1 hev
      have := (ih (3 * 2 ^ k + 2)).1 hup
      omega
    · intro hle
      have htop := (fracPowClass_expandWord_two_mul_add_one_subset_iff hne (by omega)).2
        ((ih (3 * 2 ^ k + 1)).2 le_rfl)
      exact fracPowClass_subset_of_le hle htop fun _ hv _ htv ↦
        isInfix_mem_oneSidedWordFactors hv htv

theorem fracPowClass_muPow_011_thueMorse_iff (k n : ℕ) :
    fracPowClass (tmMuPow k [false, true, true]) n ⊆ oneSidedWordFactors thueMorse ↔
      n ≤ 3 * 2 ^ k + 1 := by
  induction k generalizing n with
  | zero => simpa using fracPowClass_011_thueMorse_iff n
  | succ k ih =>
    rw [tmMuPow_succ]
    have hne : tmMuPow k [false, true, true] ≠ [] :=
      List.ne_nil_of_length_pos (by rw [length_tmMuPow]; simp)
    have hpow := Nat.one_le_pow k 2 (by decide)
    have htop_eq : 3 * 2 ^ (k + 1) + 1 = 2 * (3 * 2 ^ k) + 1 := by rw [pow_succ]; ring
    rw [htop_eq]
    constructor
    · intro hsub
      by_contra hgt
      have hev := fracPowClass_subset_of_le
        (by omega : 2 * (3 * 2 ^ k + 1) ≤ n) hsub fun _ hv _ htv ↦
          isInfix_mem_oneSidedWordFactors hv htv
      have hup := (fracPowClass_expandWord_two_mul_subset_iff hne (by omega)).1 hev
      have := (ih (3 * 2 ^ k + 2)).1 hup
      omega
    · intro hle
      have htop := (fracPowClass_expandWord_two_mul_add_one_subset_iff hne (by omega)).2
        ((ih (3 * 2 ^ k + 1)).2 le_rfl)
      exact fracPowClass_subset_of_le hle htop fun _ hv _ htv ↦
        isInfix_mem_oneSidedWordFactors hv htv

/-! #### Exact prefix-appearance thresholds on `wordPrefix thueMorse m` -/

theorem conjClass_0_prefix_iff (m : ℕ) :
    conjClass [false] ⊆ finiteFactors (wordPrefix thueMorse m) ↔ 1 ≤ m :=
  subset_prefix_iff_le le_rfl (by decide)
    ((conjClass_forall_iff (by decide) _).2 (by decide))
    (by rw [conjClass_forall_iff (by decide)]; decide) m

theorem conjClass_1_prefix_iff (m : ℕ) :
    conjClass [true] ⊆ finiteFactors (wordPrefix thueMorse m) ↔ 2 ≤ m :=
  subset_prefix_iff_le (by decide) (by decide)
    ((conjClass_forall_iff (by decide) _).2 (by decide))
    (by rw [conjClass_forall_iff (by decide)]; decide) m

theorem conjClass_11_prefix_iff (m : ℕ) :
    conjClass [true, true] ⊆ finiteFactors (wordPrefix thueMorse m) ↔ 3 ≤ m :=
  subset_prefix_iff_le (by decide) (by decide)
    ((conjClass_forall_iff (by decide) _).2 (by decide))
    (by rw [conjClass_forall_iff (by decide)]; decide) m

theorem conjClass_01_prefix_iff (m : ℕ) :
    conjClass [false, true] ⊆ finiteFactors (wordPrefix thueMorse m) ↔ 4 ≤ m :=
  subset_prefix_iff_le (by decide) (by decide)
    ((conjClass_forall_iff (by decide) _).2 (by decide))
    (by rw [conjClass_forall_iff (by decide)]; decide) m

theorem conjClass_011_prefix_iff (m : ℕ) :
    conjClass [false, true, true] ⊆ finiteFactors (wordPrefix thueMorse m) ↔ 5 ≤ m :=
  subset_prefix_iff_le (by decide) (by decide)
    ((conjClass_forall_iff (by decide) _).2 (by decide))
    (by rw [conjClass_forall_iff (by decide)]; decide) m

theorem conjClass_00_prefix_iff (m : ℕ) :
    conjClass [false, false] ⊆ finiteFactors (wordPrefix thueMorse m) ↔ 7 ≤ m :=
  subset_prefix_iff_le (by decide) (by decide)
    ((conjClass_forall_iff (by decide) _).2 (by decide))
    (by rw [conjClass_forall_iff (by decide)]; decide) m

theorem conjClass_001_prefix_iff (m : ℕ) :
    conjClass [false, false, true] ⊆ finiteFactors (wordPrefix thueMorse m) ↔ 8 ≤ m :=
  subset_prefix_iff_le (by decide) (by decide)
    ((conjClass_forall_iff (by decide) _).2 (by decide))
    (by rw [conjClass_forall_iff (by decide)]; decide) m

theorem conjClass_0110_prefix_iff (m : ℕ) :
    conjClass [false, true, true, false] ⊆ finiteFactors (wordPrefix thueMorse m) ↔ 11 ≤ m :=
  subset_prefix_iff_le (by decide) (by decide)
    ((conjClass_forall_iff (by decide) _).2 (by decide))
    (by rw [conjClass_forall_iff (by decide)]; decide) m

theorem conjClass_0101_prefix_iff (m : ℕ) :
    conjClass [false, true, false, true] ⊆ finiteFactors (wordPrefix thueMorse m) ↔ 14 ≤ m :=
  subset_prefix_iff_le (by decide) (by decide)
    ((conjClass_forall_iff (by decide) _).2 (by decide))
    (by rw [conjClass_forall_iff (by decide)]; decide) m

theorem fracPowClass_0110_5_prefix_iff (m : ℕ) :
    fracPowClass [false, true, true, false] 5 ⊆ finiteFactors (wordPrefix thueMorse m) ↔ 12 ≤ m :=
  subset_prefix_iff_le (by decide) (by decide)
    ((fracPowClass_forall_iff (by decide) 5 _).2 (by simp only [fracPow_def]; decide))
    (by rw [fracPowClass_forall_iff (by decide) 5]; simp only [fracPow_def]; decide) m

theorem fracPowClass_001_4_prefix_iff (m : ℕ) :
    fracPowClass [false, false, true] 4 ⊆ finiteFactors (wordPrefix thueMorse m) ↔ 13 ≤ m :=
  subset_prefix_iff_le (by decide) (by decide)
    ((fracPowClass_forall_iff (by decide) 4 _).2 (by simp only [fracPow_def]; decide))
    (by rw [fracPowClass_forall_iff (by decide) 4]; simp only [fracPow_def]; decide) m

theorem fracPowClass_011_4_prefix_iff (m : ℕ) :
    fracPowClass [false, true, true] 4 ⊆ finiteFactors (wordPrefix thueMorse m) ↔ 15 ≤ m :=
  subset_prefix_iff_le (by decide) (by decide)
    ((fracPowClass_forall_iff (by decide) 4 _).2 (by simp only [fracPow_def]; decide))
    (by rw [fracPowClass_forall_iff (by decide) 4]; simp only [fracPow_def]; decide) m

theorem tmMuPow_one_01 : tmMuPow 1 [false, true] = [false, true, true, false] := by
  rw [tmMuPow_succ, tmMuPow_zero, expandWord_thueMorse_cons, expandWord_thueMorse_cons,
    UniformMorphism.expandWord_nil]; rfl

end Classification

end Papers.arxiv_2207_05859
