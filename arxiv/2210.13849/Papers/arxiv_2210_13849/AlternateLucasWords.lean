module

/- Source paper attribution (adapted work):
   Adapted from: Ömer Eğecioğlu, Elif Saygı, Zülfükar Saygı, "Euler numbers and diametral
   paths in Fibonacci cubes, Lucas cubes and Alternate Lucas cubes", arXiv:2210.13849
   (staged preprint, 2022-10-25), https://arxiv.org/abs/2210.13849.
   Copyright (c) 2022 Ömer Eğecioğlu, Elif Saygı, Zülfükar Saygı, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2210_13849.HypercubeGeodesics

/-!
# Alternate Lucas Words, Diametral Endpoints, and Diameter (`arXiv:2210.13849`)

Formalizes the word-construction machinery, diametral endpoint vertices, and the diameter
theorem $\mathrm{diam}(\mathcal{L}_n) = n - 1$ ($n \ge 3$) for Alternate Lucas cubes
`altLucasCube` from Section 5 of Eğecioğlu, Saygı, and Saygı (*"Euler numbers and diametral
paths in Fibonacci cubes, Lucas cubes and Alternate Lucas cubes"*, `arXiv:2210.13849`).
-/

@[expose] public section

namespace Papers.arxiv_2210_13849

open Finset Function SimpleGraph

/-! ### 1. Word Builders and List Concatenation Bridge -/

section WordBuilders

/-- The binary word $b_{\mathrm{start}}^s (b_{\mathrm{alt}} \neg b_{\mathrm{alt}})^k w$ of length
`2 * k + 3 + s`, consisting of `s` leading copies of `bStart`, followed by `k` alternating pairs
`[bAlt, !bAlt]`, and a 3-bit suffix `w`. -/
def altLucasWord (k s : ℕ) (bStart bAlt : Bool) (w : Fin 3 → Bool)
    (i : Fin (2 * k + 3 + s)) : Bool :=
  if i.val < s then bStart
  else if i.val < s + 2 * k then (if Even (i.val - s) then bAlt else !bAlt)
  else w ⟨i.val - (s + 2 * k), by omega⟩

/-- Definitional expansion of `altLucasWord`. -/
theorem altLucasWord_def (k s : ℕ) (bStart bAlt : Bool) (w : Fin 3 → Bool)
    (i : Fin (2 * k + 3 + s)) :
    altLucasWord k s bStart bAlt w i =
      if i.val < s then bStart
      else if i.val < s + 2 * k then (if Even (i.val - s) then bAlt else !bAlt)
      else w ⟨i.val - (s + 2 * k), by omega⟩ := rfl
/-- Evaluation of `altLucasWord` on the constant prefix `i.val < s`. -/
theorem altLucasWord_of_lt_s {k s : ℕ} (bStart bAlt : Bool) (w : Fin 3 → Bool)
    {i : Fin (2 * k + 3 + s)} (hi : i.val < s) :
    altLucasWord k s bStart bAlt w i = bStart := by
  simp [altLucasWord_def, hi]
/-- Evaluation of `altLucasWord` on the alternating middle block `s ≤ i.val < s + 2 * k`. -/
theorem altLucasWord_of_le_lt {k s : ℕ} (bStart bAlt : Bool) (w : Fin 3 → Bool)
    {i : Fin (2 * k + 3 + s)} (hi1 : s ≤ i.val) (hi2 : i.val < s + 2 * k) :
    altLucasWord k s bStart bAlt w i = if Even (i.val - s) then bAlt else !bAlt := by
  have hnot : ¬ i.val < s := by omega
  simp [altLucasWord_def, hnot, hi2]
/-- Evaluation of `altLucasWord` on the 3-bit suffix `s + 2 * k ≤ i.val`. -/
theorem altLucasWord_of_le_prefix {k s : ℕ} (bStart bAlt : Bool) (w : Fin 3 → Bool)
    {i : Fin (2 * k + 3 + s)} (hi : s + 2 * k ≤ i.val) :
    altLucasWord k s bStart bAlt w i = w ⟨i.val - (s + 2 * k), by omega⟩ := by
  have h1 : ¬ i.val < s := by omega
  have h2 : ¬ i.val < s + 2 * k := by omega
  simp [altLucasWord_def, h1, h2]
/-- Evaluation of `altLucasWord` at suffix coordinate `0`. -/
theorem altLucasWord_suffix_zero (k s : ℕ) (bStart bAlt : Bool) (w : Fin 3 → Bool) :
    altLucasWord k s bStart bAlt w ⟨s + 2 * k, by omega⟩ = w 0 := by
  rw [altLucasWord_of_le_prefix _ _ _ (by dsimp only; omega)]
  exact congrArg w (Fin.ext (by dsimp only; omega))
/-- Evaluation of `altLucasWord` at suffix coordinate `1`. -/
theorem altLucasWord_suffix_one (k s : ℕ) (bStart bAlt : Bool) (w : Fin 3 → Bool) :
    altLucasWord k s bStart bAlt w ⟨s + 2 * k + 1, by omega⟩ = w 1 := by
  rw [altLucasWord_of_le_prefix _ _ _ (by dsimp only; omega)]
  exact congrArg w (Fin.ext (by dsimp only; omega))
/-- Evaluation of `altLucasWord` at suffix coordinate `2`. -/
theorem altLucasWord_suffix_two (k s : ℕ) (bStart bAlt : Bool) (w : Fin 3 → Bool) :
    altLucasWord k s bStart bAlt w ⟨s + 2 * k + 2, by omega⟩ = w 2 := by
  rw [altLucasWord_of_le_prefix _ _ _ (by dsimp only; omega)]
  exact congrArg w (Fin.ext (by dsimp only; omega))

private lemma length_flatten_replicate_pair (k : ℕ) (bAlt : Bool) :
    (List.replicate k [bAlt, !bAlt]).flatten.length = 2 * k := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih]; omega

private lemma getElem_flatten_replicate_pair (k : ℕ) (bAlt : Bool) (j : ℕ) (hj : j < 2 * k) :
    (List.replicate k [bAlt, !bAlt]).flatten[j]'(by
      rw [length_flatten_replicate_pair]; exact hj) = if Even j then bAlt else !bAlt := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append]
    rcases j with _ | _ | j'
    · simp
    · simp
    · simp only [List.getElem_cons_succ]; rw [ih j' (by omega)]; simp [Nat.even_add]

/-- Bridge identifying `altLucasWord` with indexing into the concatenated list
`List.replicate s bStart ++ (List.replicate k [bAlt, !bAlt]).flatten ++ [w 0, w 1, w 2]`. -/
theorem altLucasWord_eq_list_getElem (k s : ℕ) (bStart bAlt : Bool) (w : Fin 3 → Bool)
    (i : Fin (2 * k + 3 + s)) :
    altLucasWord k s bStart bAlt w i =
      (List.replicate s bStart ++ (List.replicate k [bAlt, !bAlt]).flatten ++
        [w 0, w 1, w 2])[i.val]'(by
          simp only [List.length_append, List.length_replicate,
            length_flatten_replicate_pair, List.length_cons, List.length_nil]
          omega) := by
  have hlen1 : (List.replicate s bStart).length = s := List.length_replicate
  have hlen2 : (List.replicate k [bAlt, !bAlt]).flatten.length = 2 * k :=
    length_flatten_replicate_pair k bAlt
  have hlen12 :
      (List.replicate s bStart ++ (List.replicate k [bAlt, !bAlt]).flatten).length =
        s + 2 * k := by simp [hlen1, hlen2]
  by_cases hi1 : i.val < s
  · rw [altLucasWord_of_lt_s _ _ _ hi1, List.getElem_append_left (by omega),
      List.getElem_append_left (by omega)]
    simp
  · by_cases hi2 : i.val < s + 2 * k
    · rw [altLucasWord_of_le_lt _ _ _ (by omega) hi2,
        List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      simp only [hlen1]
      exact (getElem_flatten_replicate_pair k bAlt (i.val - s) (by omega)).symm
    · rw [altLucasWord_of_le_prefix _ _ _ (by omega), List.getElem_append_right (by omega)]
      simp only [hlen12]
      rcases (show i.val - (s + 2 * k) = 0 ∨ i.val - (s + 2 * k) = 1 ∨
          i.val - (s + 2 * k) = 2 by omega) with h | h | h <;> simp [h]

/-- Exact list-concatenation identity `List.ofFn (altLucasWord k s bStart bAlt w)`. -/
theorem list_ofFn_altLucasWord (k s : ℕ) (bStart bAlt : Bool) (w : Fin 3 → Bool) :
    List.ofFn (altLucasWord k s bStart bAlt w) =
      List.replicate s bStart ++ (List.replicate k [bAlt, !bAlt]).flatten ++ [w 0, w 1, w 2] := by
  refine List.ext_getElem ?_ fun i hi1 _ ↦ ?_
  · simp only [List.length_ofFn, List.length_append, List.length_replicate,
      length_flatten_replicate_pair, List.length_cons, List.length_nil]
    omega
  · rw [List.getElem_ofFn]
    exact altLucasWord_eq_list_getElem k s bStart bAlt w
      ⟨i, by rw [List.length_ofFn] at hi1; exact hi1⟩

end WordBuilders

/-! ### 2. Alternate Lucas Membership and Diametral Endpoints -/

section Endpoints

/-- `altLucasWord k s false true w` satisfies `IsAlternateLucasString` whenever the 3-bit suffix
`w` contains no adjacent `true` entries and does not have both `w 0 = true` and `w 2 = true`. -/
theorem isAlternateLucasString_altLucasWord_zeroStart (k s : ℕ) (w : Fin 3 → Bool)
    (hw01 : ¬ (w 0 = true ∧ w 1 = true)) (hw12 : ¬ (w 1 = true ∧ w 2 = true))
    (hw02 : ¬ (w 0 = true ∧ w 2 = true)) :
    IsAlternateLucasString (altLucasWord k s false true w) := by
  refine isAlternateLucasString_iff.mpr ⟨isFibonacciString_iff_nat.mpr fun i hi hboth ↦ ?_,
    fun _ hboth ↦ ?_⟩
  · by_cases h1 : i + 1 ≤ s
    · rw [altLucasWord_of_lt_s _ _ _ (by dsimp only; omega)] at hboth
      exact Bool.noConfusion hboth.1
    · by_cases h2 : i + 1 < s + 2 * k
      · rw [altLucasWord_of_le_lt (k := k) (s := s) false true w (by dsimp only; omega)
            (by dsimp only; omega),
          altLucasWord_of_le_lt (k := k) (s := s) false true w (by dsimp only; omega)
            (by dsimp only; omega)] at hboth
        have heq : i + 1 - s = (i - s) + 1 := by omega
        by_cases hev : Even (i - s)
        · have hodd : ¬ Even (i + 1 - s) := by rw [heq, Nat.even_add_one]; exact not_not.mpr hev
          simp [hodd] at hboth
        · simp [hev] at hboth
      · by_cases h3 : i + 1 = s + 2 * k
        · have hxa := altLucasWord_of_le_lt (k := k) (s := s) false true w
            (i := ⟨i, by omega⟩) (by dsimp only; omega) (by dsimp only; omega)
          have hodd : ¬ Even (i - s) := fun ⟨m, hm⟩ ↦ by omega
          simp only [hodd, ↓reduceIte, Bool.not_true] at hxa
          rw [hxa] at hboth; exact Bool.noConfusion hboth.1
        · rw [altLucasWord_of_le_prefix (k := k) (s := s) false true w (by dsimp only; omega),
            altLucasWord_of_le_prefix (k := k) (s := s) false true w
              (by dsimp only; omega)] at hboth
          dsimp only at hboth
          rcases (show i - (s + 2 * k) = 0 ∨ i - (s + 2 * k) = 1 by omega) with h0 | h1'
          · rw [show (⟨i - (s + 2 * k), by omega⟩ : Fin 3) = 0 from Fin.ext (by dsimp; omega),
              show (⟨i + 1 - (s + 2 * k), by omega⟩ : Fin 3) = 1 from Fin.ext (by dsimp; omega)]
              at hboth
            exact hw01 hboth
          · rw [show (⟨i - (s + 2 * k), by omega⟩ : Fin 3) = 1 from Fin.ext (by dsimp; omega),
              show (⟨i + 1 - (s + 2 * k), by omega⟩ : Fin 3) = 2 from Fin.ext (by dsimp; omega)]
              at hboth
            exact hw12 hboth
  · rw [show (⟨2 * k + 3 + s - 3, by omega⟩ : Fin (2 * k + 3 + s)) = ⟨s + 2 * k, by omega⟩ from
        Fin.ext (by dsimp only; omega),
      show (⟨2 * k + 3 + s - 1, by omega⟩ : Fin (2 * k + 3 + s)) = ⟨s + 2 * k + 2, by omega⟩ from
        Fin.ext (by dsimp only; omega),
      altLucasWord_suffix_zero, altLucasWord_suffix_two] at hboth
    exact hw02 hboth

/-- `altLucasWord k s true false w` satisfies `IsAlternateLucasString` when `s = 0 ∨ s = 1`,
`w 0 = false`, and `¬ (w 1 = true ∧ w 2 = true)`. -/
theorem isAlternateLucasString_altLucasWord_oneStart (k s : ℕ) (hs : s = 0 ∨ s = 1)
    (w : Fin 3 → Bool) (hw0 : w 0 = false) (hw12 : ¬ (w 1 = true ∧ w 2 = true)) :
    IsAlternateLucasString (altLucasWord k s true false w) := by
  refine isAlternateLucasString_iff.mpr ⟨isFibonacciString_iff_nat.mpr fun i hi hboth ↦ ?_,
    fun _ hboth ↦ ?_⟩
  · by_cases h1 : i < s
    · rcases hs with rfl | rfl
      · omega
      · obtain rfl : i = 0 := by omega
        by_cases hk : 0 < k
        · have hxb := altLucasWord_of_le_lt (k := k) (s := 1) true false w
            (i := ⟨1, hi⟩) (by dsimp only; omega) (by dsimp only; omega)
          simp only [Nat.sub_self, Even.zero, ↓reduceIte] at hxb
          rw [hxb] at hboth; exact Bool.noConfusion hboth.2
        · obtain rfl : k = 0 := by omega
          rw [altLucasWord_suffix_zero 0 1 true false w, hw0] at hboth
          exact Bool.noConfusion hboth.2
    · by_cases h2 : i + 1 < s + 2 * k
      · rw [altLucasWord_of_le_lt (k := k) (s := s) true false w (by dsimp only; omega)
            (by dsimp only; omega),
          altLucasWord_of_le_lt (k := k) (s := s) true false w (by dsimp only; omega)
            (by dsimp only; omega)] at hboth
        have heq : i + 1 - s = (i - s) + 1 := by omega
        by_cases hev : Even (i - s)
        · simp [hev] at hboth
        · have hev' : Even (i + 1 - s) := by rw [heq, Nat.even_add_one]; exact hev
          simp [hev'] at hboth
      · by_cases h3 : i + 1 = s + 2 * k
        · have hxb := altLucasWord_of_le_prefix (k := k) (s := s) true false w
            (i := ⟨i + 1, hi⟩) (by dsimp only; omega)
          rw [show (⟨(⟨i + 1, hi⟩ : Fin (2 * k + 3 + s)).val - (s + 2 * k), by omega⟩ :
              Fin 3) = 0 from Fin.ext (by dsimp only; omega), hw0] at hxb
          rw [hxb] at hboth; exact Bool.noConfusion hboth.2
        · rw [altLucasWord_of_le_prefix (k := k) (s := s) true false w (by dsimp only; omega),
            altLucasWord_of_le_prefix (k := k) (s := s) true false w
              (by dsimp only; omega)] at hboth
          dsimp only at hboth
          rcases (show i - (s + 2 * k) = 0 ∨ i - (s + 2 * k) = 1 by omega) with h0 | h1'
          · rw [show (⟨i - (s + 2 * k), by omega⟩ : Fin 3) = 0 from Fin.ext (by dsimp; omega),
              hw0] at hboth
            exact Bool.noConfusion hboth.1
          · rw [show (⟨i - (s + 2 * k), by omega⟩ : Fin 3) = 1 from Fin.ext (by dsimp; omega),
              show (⟨i + 1 - (s + 2 * k), by omega⟩ : Fin 3) = 2 from Fin.ext (by dsimp; omega)]
              at hboth
            exact hw12 hboth
  · rw [show (⟨2 * k + 3 + s - 3, by omega⟩ : Fin (2 * k + 3 + s)) = ⟨s + 2 * k, by omega⟩ from
        Fin.ext (by dsimp only; omega), altLucasWord_suffix_zero, hw0] at hboth
    exact Bool.noConfusion hboth.1

/-- First left diametral endpoint $u_1 = 0^s(10)^k 001$ in
`{x : Fin (2 * k + 3 + s) → Bool // IsAlternateLucasString x}`. -/
def altLucasU1 (k s : ℕ) : {x : Fin (2 * k + 3 + s) → Bool // IsAlternateLucasString x} :=
  ⟨altLucasWord k s false true ![false, false, true],
    isAlternateLucasString_altLucasWord_zeroStart k s _ (by decide) (by decide) (by decide)⟩
/-- Definitional expansion of `altLucasU1`. -/
theorem altLucasU1_def (k s : ℕ) :
    altLucasU1 k s =
      ⟨altLucasWord k s false true ![false, false, true],
        isAlternateLucasString_altLucasWord_zeroStart k s _ (by decide) (by decide) (by decide)⟩ :=
  rfl
/-- Underlying bitstring of `altLucasU1`. -/
@[simp, grind =] theorem altLucasU1_val (k s : ℕ) :
    (altLucasU1 k s).1 = altLucasWord k s false true ![false, false, true] := rfl

/-- First right diametral endpoint $v_1 = 1^s(01)^k 010$ in
`{x : Fin (2 * k + 3 + s) → Bool // IsAlternateLucasString x}`. -/
def altLucasV1 (k s : ℕ) (hs : s = 0 ∨ s = 1) :
    {x : Fin (2 * k + 3 + s) → Bool // IsAlternateLucasString x} :=
  ⟨altLucasWord k s true false ![false, true, false],
    isAlternateLucasString_altLucasWord_oneStart k s hs _ rfl (by decide)⟩
/-- Definitional expansion of `altLucasV1`. -/
theorem altLucasV1_def (k s : ℕ) (hs : s = 0 ∨ s = 1) :
    altLucasV1 k s hs =
      ⟨altLucasWord k s true false ![false, true, false],
        isAlternateLucasString_altLucasWord_oneStart k s hs _ rfl (by decide)⟩ := rfl
/-- Underlying bitstring of `altLucasV1`. -/
@[simp, grind =] theorem altLucasV1_val (k s : ℕ) (hs : s = 0 ∨ s = 1) :
    (altLucasV1 k s hs).1 = altLucasWord k s true false ![false, true, false] := rfl

/-- Second left diametral endpoint $u_2 = 0^s(10)^k 010$ in
`{x : Fin (2 * k + 3 + s) → Bool // IsAlternateLucasString x}`. -/
def altLucasU2 (k s : ℕ) : {x : Fin (2 * k + 3 + s) → Bool // IsAlternateLucasString x} :=
  ⟨altLucasWord k s false true ![false, true, false],
    isAlternateLucasString_altLucasWord_zeroStart k s _ (by decide) (by decide) (by decide)⟩
/-- Definitional expansion of `altLucasU2`. -/
theorem altLucasU2_def (k s : ℕ) :
    altLucasU2 k s =
      ⟨altLucasWord k s false true ![false, true, false],
        isAlternateLucasString_altLucasWord_zeroStart k s _ (by decide) (by decide) (by decide)⟩ :=
  rfl
/-- Underlying bitstring of `altLucasU2`. -/
@[simp, grind =] theorem altLucasU2_val (k s : ℕ) :
    (altLucasU2 k s).1 = altLucasWord k s false true ![false, true, false] := rfl

/-- Second right diametral endpoint $v_2 = 1^s(01)^k 001$ in
`{x : Fin (2 * k + 3 + s) → Bool // IsAlternateLucasString x}`. -/
def altLucasV2 (k s : ℕ) (hs : s = 0 ∨ s = 1) :
    {x : Fin (2 * k + 3 + s) → Bool // IsAlternateLucasString x} :=
  ⟨altLucasWord k s true false ![false, false, true],
    isAlternateLucasString_altLucasWord_oneStart k s hs _ rfl (by decide)⟩
/-- Definitional expansion of `altLucasV2`. -/
theorem altLucasV2_def (k s : ℕ) (hs : s = 0 ∨ s = 1) :
    altLucasV2 k s hs =
      ⟨altLucasWord k s true false ![false, false, true],
        isAlternateLucasString_altLucasWord_oneStart k s hs _ rfl (by decide)⟩ := rfl
/-- Underlying bitstring of `altLucasV2`. -/
@[simp, grind =] theorem altLucasV2_val (k s : ℕ) (hs : s = 0 ∨ s = 1) :
    (altLucasV2 k s hs).1 = altLucasWord k s true false ![false, false, true] := rfl

/-- Third left diametral endpoint $u_3 = 0^s(10)^k 100$ in
`{x : Fin (2 * k + 3 + s) → Bool // IsAlternateLucasString x}`. -/
def altLucasU3 (k s : ℕ) : {x : Fin (2 * k + 3 + s) → Bool // IsAlternateLucasString x} :=
  ⟨altLucasWord k s false true ![true, false, false],
    isAlternateLucasString_altLucasWord_zeroStart k s _ (by decide) (by decide) (by decide)⟩
/-- Definitional expansion of `altLucasU3`. -/
theorem altLucasU3_def (k s : ℕ) :
    altLucasU3 k s =
      ⟨altLucasWord k s false true ![true, false, false],
        isAlternateLucasString_altLucasWord_zeroStart k s _ (by decide) (by decide) (by decide)⟩ :=
  rfl
/-- Underlying bitstring of `altLucasU3`. -/
@[simp, grind =] theorem altLucasU3_val (k s : ℕ) :
    (altLucasU3 k s).1 = altLucasWord k s false true ![true, false, false] := rfl

private lemma altLucasWord_flip_away_from (k s : ℕ) (w₁ w₂ : Fin 3 → Bool)
    {i : Fin (2 * k + 3 + s)} (hi : i.val < s + 2 * k) :
    altLucasWord k s true false w₂ i = !(altLucasWord k s false true w₁ i) := by
  by_cases hi0 : i.val < s
  · simp [altLucasWord_of_lt_s _ _ _ hi0]
  · rw [altLucasWord_of_le_lt _ _ _ (by omega) hi, altLucasWord_of_le_lt _ _ _ (by omega) hi]
    by_cases hev : Even (i.val - s) <;> simp [hev]

/-- Hamming distance between `altLucasWord k s false true w₁` and
`altLucasWord k s true false w₂` decomposes as `s + 2 * k + hammingDist w₁ w₂`. -/
theorem hammingDist_altLucasWord (k s : ℕ) (w₁ w₂ : Fin 3 → Bool) :
    hammingDist (altLucasWord k s false true w₁) (altLucasWord k s true false w₂) =
      s + 2 * k + hammingDist w₁ w₂ := by
  classical
  have h1 : hammingDist (altLucasWord k s false true w₁) (altLucasWord k s true false w₂) =
      Fintype.card {i : Fin (2 * k + 3 + s) //
        altLucasWord k s false true w₁ i ≠ altLucasWord k s true false w₂ i} := by
    rw [hammingDist, Fintype.card_subtype]
  have h2 : hammingDist w₁ w₂ = Fintype.card {j : Fin 3 // w₁ j ≠ w₂ j} := by
    rw [hammingDist, Fintype.card_subtype]
  rw [h1, h2, ← Fintype.card_fin (s + 2 * k), ← Fintype.card_sum]
  refine Fintype.card_congr
    { toFun := fun ⟨i, hi⟩ ↦ if h : i.val < s + 2 * k then Sum.inl ⟨i.val, h⟩
        else Sum.inr ⟨⟨i.val - (s + 2 * k), by omega⟩, fun heq ↦ hi <| by
          rw [altLucasWord_of_le_prefix _ _ _ (by omega),
            altLucasWord_of_le_prefix _ _ _ (by omega)]; exact heq⟩
      invFun := Sum.elim
        (fun j ↦ ⟨⟨j.val, by omega⟩, fun heq ↦
          Bool.not_ne_self _ (heq.trans (altLucasWord_flip_away_from k s w₁ w₂ j.isLt)).symm⟩)
        (fun ⟨j, hj⟩ ↦ ⟨⟨s + 2 * k + j.val, by omega⟩, fun heq ↦ hj <| by
          rw [altLucasWord_of_le_prefix _ _ _ (by dsimp only; omega),
            altLucasWord_of_le_prefix _ _ _ (by dsimp only; omega)] at heq
          simpa only [show (⟨(⟨s + 2 * k + j.val, by omega⟩ : Fin (2 * k + 3 + s)).val -
              (s + 2 * k), by omega⟩ : Fin 3) = j from Fin.ext (by dsimp only; omega)] using heq⟩)
      left_inv := fun ⟨i, _⟩ ↦ by
        dsimp only; split_ifs with h
        · exact Subtype.ext (Fin.ext (by simp))
        · exact Subtype.ext (Fin.ext (by simp; omega))
      right_inv := fun x ↦ by
        rcases x with j | ⟨j, _⟩
        · simp [j.isLt]
        · simp [show ¬ s + 2 * k + j.val < s + 2 * k by omega] }

/-- Hamming distance between `altLucasU1 k s` and `altLucasV1 k s hs` is `2 * k + 2 + s`. -/
theorem hammingDist_altLucasU1_V1 (k s : ℕ) (hs : s = 0 ∨ s = 1) :
    hammingDist (altLucasU1 k s).1 (altLucasV1 k s hs).1 = 2 * k + 2 + s := by
  rw [altLucasU1_val, altLucasV1_val, hammingDist_altLucasWord,
    show hammingDist (![false, false, true] : Fin 3 → Bool) ![false, true, false] = 2 by decide]
  omega
/-- Hamming distance between `altLucasU2 k s` and `altLucasV2 k s hs` is `2 * k + 2 + s`. -/
theorem hammingDist_altLucasU2_V2 (k s : ℕ) (hs : s = 0 ∨ s = 1) :
    hammingDist (altLucasU2 k s).1 (altLucasV2 k s hs).1 = 2 * k + 2 + s := by
  rw [altLucasU2_val, altLucasV2_val, hammingDist_altLucasWord,
    show hammingDist (![false, true, false] : Fin 3 → Bool) ![false, false, true] = 2 by decide]
  omega
/-- Hamming distance between `altLucasU3 k s` and `altLucasV2 k s hs` is `2 * k + 2 + s`. -/
theorem hammingDist_altLucasU3_V2 (k s : ℕ) (hs : s = 0 ∨ s = 1) :
    hammingDist (altLucasU3 k s).1 (altLucasV2 k s hs).1 = 2 * k + 2 + s := by
  rw [altLucasU3_val, altLucasV2_val, hammingDist_altLucasWord,
    show hammingDist (![true, false, false] : Fin 3 → Bool) ![false, false, true] = 2 by decide]
  omega
/-- Hamming distance between `altLucasU3 k s` and `altLucasV1 k s hs` is `2 * k + 2 + s`. -/
theorem hammingDist_altLucasU3_V1 (k s : ℕ) (hs : s = 0 ∨ s = 1) :
    hammingDist (altLucasU3 k s).1 (altLucasV1 k s hs).1 = 2 * k + 2 + s := by
  rw [altLucasU3_val, altLucasV1_val, hammingDist_altLucasWord,
    show hammingDist (![true, false, false] : Fin 3 → Bool) ![false, true, false] = 2 by decide]
  omega

end Endpoints

/-! ### 3. Diameter of Alternate Lucas Cubes -/

section Diameter

private lemma hammingDist_lt_of_isAlternateLucasString {n : ℕ} (hn : 3 ≤ n)
    {u v : Fin n → Bool} (hu : IsAlternateLucasString u) (hv : IsAlternateLucasString v) :
    hammingDist u v < n := by
  have huf := isFibonacciString_iff_nat.mp hu.1
  have hvf := isFibonacciString_iff_nat.mp hv.1
  have hle : hammingDist u v ≤ n :=
    (hammingDist_le_card_fintype (x := u) (y := v)).trans_eq (Fintype.card_fin n)
  by_contra hnot
  have hdist : (hypercubeGraph n).dist u v = n := by rw [dist_hypercubeGraph]; omega
  have hant : v = cubeAntipode u := (dist_hypercubeGraph_eq_self_iff_eq_cubeAntipode u v).mp hdist
  have halt : ∀ i : ℕ, (hi : i + 1 < n) → u ⟨i + 1, hi⟩ = !(u ⟨i, by omega⟩) := fun i hi ↦ by
    cases h0 : u ⟨i, by omega⟩ <;> cases h1 : u ⟨i + 1, hi⟩
    · exfalso; apply hvf i hi; simp [hant, cubeAntipode_apply, h0, h1]
    · rfl
    · rfl
    · exact False.elim (huf i hi ⟨h0, h1⟩)
  have h31 : u ⟨n - 1, by omega⟩ = u ⟨n - 3, by omega⟩ := by
    have ha := halt (n - 3) (by omega); have hb := halt (n - 2) (by omega)
    rw [show (⟨n - 2 + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ from
        Fin.ext (by dsimp only; omega)] at hb
    rw [show (⟨n - 3 + 1, by omega⟩ : Fin n) = ⟨n - 2, by omega⟩ from
        Fin.ext (by dsimp only; omega)] at ha
    rw [hb, ha, Bool.not_not]
  cases h3 : u ⟨n - 3, by omega⟩
  · apply hv.2 hn; simp [hant, cubeAntipode_apply, h31, h3]
  · exact hu.2 hn ⟨h3, h31.trans h3⟩

/-- For `3 ≤ n`, the diameter of the $n$-dimensional Alternate Lucas cube `altLucasCube n` equals
`n - 1`. -/
theorem diam_altLucasCube {n : ℕ} (hn : 3 ≤ n) : (altLucasCube n).diam = n - 1 := by
  refine le_antisymm ?_ ?_
  · have hed : (altLucasCube n).ediam ≤ ((n - 1 : ℕ) : ENat) := by
      rw [ediam_le_iff]; intro u v
      rw [← (connected_altLucasCube n u v).coe_dist_eq_edist, dist_altLucasCube]
      have hlt := hammingDist_lt_of_isAlternateLucasString hn u.2 v.2
      exact_mod_cast (by omega : hammingDist u.1 v.1 ≤ n - 1)
    have hne : (altLucasCube n).ediam ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top (n - 1)) hed
    rw [← ENat.natCast_toNat hne] at hed; exact_mod_cast hed
  · obtain ⟨k, s, hs, rfl⟩ : ∃ k s, (s = 0 ∨ s = 1) ∧ n = 2 * k + 3 + s :=
      ⟨(n - 3) / 2, (n - 3) % 2, by omega, by omega⟩
    have hle := (connected_altLucasCube (2 * k + 3 + s)).dist_le_diam_of_finite
      (altLucasU3 k s) (altLucasV2 k s hs)
    rw [dist_altLucasCube, hammingDist_altLucasU3_V2] at hle; omega

end Diameter

/-! ### 4. Shared Prefix Parity, Complement, and Distinctness Lemmas -/

section SharedHelpers

/-- Parity characterization of the prefix `j < s + 2 * k` of `altLucasWord k s false true w` for
`s = 0 ∨ s = 1`. -/
theorem altLucasWord_zeroStart_eq_decide (k s : ℕ) (hs : s = 0 ∨ s = 1) (w : Fin 3 → Bool)
    {j : ℕ} (hj : j < s + 2 * k) :
    altLucasWord k s false true w ⟨j, by omega⟩ =
      if s = 0 then decide (Even j) else !decide (Even j) := by
  rcases hs with rfl | rfl
  · rw [altLucasWord_of_le_lt _ _ _ (by dsimp only; omega) (by dsimp only; omega)]
    by_cases hev : Even j <;> simp [hev]
  · by_cases hj0 : j = 0
    · subst hj0; rw [altLucasWord_of_lt_s _ _ _ (by dsimp only; omega)]; simp
    · rw [altLucasWord_of_le_lt _ _ _ (by dsimp only; omega) (by dsimp only; omega)]
      have hev : Even (j - 1) ↔ ¬ Even j := by
        have := Nat.even_add_one (n := j - 1); rw [Nat.sub_add_cancel (by omega)] at this; tauto
      by_cases hevj : Even j <;> simp [hev, hevj]

/-- Parity characterization of the first `2 * k + 2 + s` coordinates of `(altLucasU3 k s).1` for
`s = 0 ∨ s = 1`. -/
theorem altLucasU3_eq_decide (k s : ℕ) (hs : s = 0 ∨ s = 1)
    {j : ℕ} (hj : j < 2 * k + 3 + s - 1) :
    (altLucasU3 k s).1 ⟨j, by omega⟩ =
      if s = 0 then decide (Even j) else !decide (Even j) := by
  rw [altLucasU3_val]
  by_cases hj1 : j < s + 2 * k
  · exact altLucasWord_zeroStart_eq_decide k s hs _ hj1
  · rcases (show j = s + 2 * k ∨ j = s + 2 * k + 1 by omega) with rfl | rfl
    · rw [altLucasWord_suffix_zero]; rcases hs with rfl | rfl
      · simp
      · have hodd : ¬ Even (1 + 2 * k) := fun ⟨m, hm⟩ ↦ by omega
        simp only [one_ne_zero, ↓reduceIte, Matrix.cons_val_zero]; rw [decide_eq_false hodd]; rfl
    · rw [altLucasWord_suffix_one]; rcases hs with rfl | rfl
      · have hodd : ¬ Even (0 + 2 * k + 1) := fun ⟨m, hm⟩ ↦ by omega
        simp only [↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero]; rw [decide_eq_false hodd]
      · simp [show Even (1 + 2 * k + 1) from ⟨k + 1, by omega⟩]

/-- Complementary agreement/disagreement of `altLucasWord k s false true w₁` and
`altLucasWord k s true false w₂` away from the unique matching suffix coordinate
`⟨s + 2 * k + j₀.val, _⟩`. -/
theorem altLucasWord_complement_away_from (k s : ℕ) (w₁ w₂ : Fin 3 → Bool)
    {j₀ : Fin 3} (hw_eq : w₁ j₀ = w₂ j₀) (hw_ne : ∀ j ≠ j₀, w₂ j = !(w₁ j)) :
    let a : Fin (2 * k + 3 + s) := ⟨s + 2 * k + j₀.val, by omega⟩
    altLucasWord k s true false w₂ a = altLucasWord k s false true w₁ a ∧
      ∀ i : Fin (2 * k + 3 + s), i ≠ a →
        altLucasWord k s false true w₁ i ≠ altLucasWord k s true false w₂ i := by
  intro a; refine ⟨?_, fun i hi heq ↦ ?_⟩
  · rw [altLucasWord_of_le_prefix _ _ _ (by dsimp only [a]; omega),
      altLucasWord_of_le_prefix _ _ _ (by dsimp only [a]; omega)]
    rw [show (⟨a.val - (s + 2 * k), by omega⟩ : Fin 3) = j₀ from
      Fin.ext (by dsimp only [a]; omega), hw_eq]
  · by_cases hip : i.val < s + 2 * k
    · exact Bool.not_ne_self _ (heq.trans (altLucasWord_flip_away_from k s w₁ w₂ hip)).symm
    · rw [altLucasWord_of_le_prefix _ _ _ (by omega),
        altLucasWord_of_le_prefix _ _ _ (by omega)] at heq
      have hne_j : (⟨i.val - (s + 2 * k), by omega⟩ : Fin 3) ≠ j₀ := fun h ↦ hi (Fin.ext (by
        have := congrArg Fin.val h; dsimp only [a] at this ⊢; omega))
      exact Bool.not_ne_self _ (heq.trans (hw_ne _ hne_j)).symm

private lemma altLucasWord_zero_ne (k s : ℕ) (hn : 4 ≤ 2 * k + 3 + s) (w₁ w₂ : Fin 3 → Bool) :
    altLucasWord k s false true w₁ ⟨0, by omega⟩ ≠
      altLucasWord k s true false w₂ ⟨0, by omega⟩ := by
  by_cases hs0 : s = 0
  · subst hs0
    rw [altLucasWord_of_le_lt _ _ _ (by dsimp only; omega) (by dsimp only; omega),
      altLucasWord_of_le_lt _ _ _ (by dsimp only; omega) (by dsimp only; omega)]; simp
  · rw [altLucasWord_of_lt_s _ _ _ (by dsimp only; omega),
      altLucasWord_of_lt_s _ _ _ (by dsimp only; omega)]; decide

/-- Pairwise distinctness of the five diametral endpoints `altLucasU1`, `altLucasU2`, `altLucasU3`,
`altLucasV1`, `altLucasV2` for `4 ≤ 2 * k + 3 + s`. -/
theorem altLucasEndpoints_distinct (k s : ℕ) (hs : s = 0 ∨ s = 1) (hn : 4 ≤ 2 * k + 3 + s) :
    altLucasU1 k s ≠ altLucasU2 k s ∧ altLucasU1 k s ≠ altLucasU3 k s ∧
    altLucasU2 k s ≠ altLucasU3 k s ∧ altLucasV1 k s hs ≠ altLucasV2 k s hs ∧
    altLucasU1 k s ≠ altLucasV1 k s hs ∧ altLucasU1 k s ≠ altLucasV2 k s hs ∧
    altLucasU2 k s ≠ altLucasV1 k s hs ∧ altLucasU2 k s ≠ altLucasV2 k s hs ∧
    altLucasU3 k s ≠ altLucasV1 k s hs ∧ altLucasU3 k s ≠ altLucasV2 k s hs := by
  have hu12 : altLucasU1 k s ≠ altLucasU2 k s := fun h ↦ by
    have hv := congrFun (congrArg Subtype.val h) ⟨s + 2 * k + 1, by omega⟩
    simp [altLucasWord_suffix_one] at hv
  have hu13 : altLucasU1 k s ≠ altLucasU3 k s := fun h ↦ by
    have hv := congrFun (congrArg Subtype.val h) ⟨s + 2 * k, by omega⟩
    simp [altLucasWord_suffix_zero] at hv
  have hu23 : altLucasU2 k s ≠ altLucasU3 k s := fun h ↦ by
    have hv := congrFun (congrArg Subtype.val h) ⟨s + 2 * k, by omega⟩
    simp [altLucasWord_suffix_zero] at hv
  have hv12 : altLucasV1 k s hs ≠ altLucasV2 k s hs := fun h ↦ by
    have hv := congrFun (congrArg Subtype.val h) ⟨s + 2 * k + 1, by omega⟩
    simp [altLucasWord_suffix_one] at hv
  have huv : ∀ {w₁ w₂ : Fin 3 → Bool} {h₁ h₂},
      (⟨altLucasWord k s false true w₁, h₁⟩ :
        {x : Fin (2 * k + 3 + s) → Bool // IsAlternateLucasString x}) ≠
      ⟨altLucasWord k s true false w₂, h₂⟩ := fun {w₁ w₂ _ _} h ↦
    altLucasWord_zero_ne k s hn w₁ w₂ (congrFun (congrArg Subtype.val h) ⟨0, by omega⟩)
  exact ⟨hu12, hu13, hu23, hv12, huv, huv, huv, huv, huv, huv⟩

end SharedHelpers

end Papers.arxiv_2210_13849
