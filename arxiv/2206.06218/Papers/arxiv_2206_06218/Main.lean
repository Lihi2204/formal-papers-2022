module

public import Papers.arxiv_2206_06218.Defs

import Papers.arxiv_2206_06218.CriticalShadow
import Papers.arxiv_2206_06218.LargeAndSmallShadow

/-!
# Main Theorem: Confirmation of Frankl–Kupavskii's Edge-Union Conjecture

This module proves Theorem 1.2 and confirms Conjecture 1.1 from Hongliang Lu and Xuechun Zhang,
*"A proof of Frankl-Kupavskii's conjecture on edge-union condition"* (`arXiv:2206.06218v2`),
anchored to `main.tex`:

1. **Theorem 1.2 (`theorem_frankl_kupavskii_union`)**: for any integers `2 ≤ s` and
   `2 * s + 2 ≤ n`, every `3`-uniform set family `ℱ` on `Fin n` satisfying
   `HasUnionProperty s (2 * s + 1)` has at most `extremalBound n s` edges.
2. **Confirmation of Conjecture 1.1 (`franklKupavskiiUnionConjectureAt_of_two_le`)**: extends
   Theorem 1.2 to all `n : ℕ` (covering `n ≤ 2 * s + 1` directly via `ℱ ⊆ extremalF3 n s`),
   establishing `FranklKupavskiiUnionConjectureAt n s` for every `n : ℕ` and `2 ≤ s`.
3. **Intended-domain non-vacuity and three-regime sharpness (`exists_sharp_extremal_regimes`)**:
   verifies that the hypotheses of Theorem 1.2 are jointly inhabited on concrete `3`-uniform
   families and that each of the three extremal families `extremalF3`, `extremalF2`, and
   `extremalF1` attains `extremalBound n s` in its respective regime (`(8, 3)`, `(11, 3)`, and
   `(20, 3)`).

## Main declarations

- `theorem_frankl_kupavskii_union`: Theorem 1.2, proving `#ℱ ≤ extremalBound n s`
  for `2 ≤ s`, `2 * s + 2 ≤ n`, and any `3`-uniform `U(s, 2s + 1)` family `ℱ` on `Fin n`.
- `franklKupavskiiUnionConjectureAt_of_two_le`: complete confirmation of Conjecture 1.1 for all
  `n : ℕ` and `2 ≤ s`.
- `exists_sharp_extremal_regimes`: joint intended-domain non-vacuity and sharpness witness across
  all three extremal regimes.

## Source correspondence

Anchored to `main.tex` (`arXiv:2206.06218v2`):

- Section 1 (, lines 144–146): `franklKupavskiiUnionConjectureAt_of_two_le`.
- Section 1 & Section 3 (, lines 148–151 and 231–243):
  `theorem_frankl_kupavskii_union`.
-/

public section

namespace Papers.arxiv_2206_06218

open Finset
open scoped FinsetFamily Nat

/-- **Theorem 1.2 (Lu–Zhang, `arXiv:2206.06218v2`)**: for any integers `2 ≤ s` and `2 * s + 2 ≤ n`,
if `ℱ` is a `3`-uniform family on `Fin n` satisfying `HasUnionProperty s (2 * s + 1)`, then
`#ℱ ≤ extremalBound n s`. -/
theorem theorem_frankl_kupavskii_union {n s : ℕ} (hs : 2 ≤ s) (hn : 2 * s + 2 ≤ n)
    {ℱ : Finset (Finset (Fin n))} (hsz : (ℱ : Set (Finset (Fin n))).Sized 3)
    (hu : HasUnionProperty s (2 * s + 1) ℱ) :
    #ℱ ≤ extremalBound n s := by
  rcases eq_or_lt_of_le hs with rfl | hs3
  · exact lemma_s_eq_two (by omega) hsz hu
  · obtain ⟨ℱ', hlc', hsz', hu', hcard'⟩ := exists_isLeftCompressed_hasUnionProperty_fin hsz hu
    rw [← hcard']
    by_cases hν1 : setMatchingNum ℱ' ≤ 1
    · exact card_le_extremalBound_of_setMatchingNum_le_one (by omega) hsz' hν1
    · have hν2 : 2 ≤ setMatchingNum ℱ' := by omega
      by_cases hshad_le : setMatchingNum (∂ ℱ') ≤ s
      · exact lemma_small_shadow hs3 hn hsz' hlc' hshad_le
      · by_cases hshad_eq : setMatchingNum (∂ ℱ') = s + 1
        · exact lemma_critical_shadow hs3 hn hsz' hlc' hu' hshad_eq
        · have hshad_ge : s + 2 ≤ setMatchingNum (∂ ℱ') := by omega
          have hn24 : 2 * s + 4 ≤ n := by
            have h2m := two_mul_setMatchingNum_le_of_sized_two hsz'.shadow
            omega
          exact lemma_large_shadow hs3 hn24 hsz' hlc' hu' hν2 hshad_ge

/-- **Confirmation of Conjecture 1.1 (Frankl–Kupavskii, 2021)**: for every `n : ℕ` and every
`2 ≤ s`, `FranklKupavskiiUnionConjectureAt n s` holds unconditionally. -/
theorem franklKupavskiiUnionConjectureAt_of_two_le {n s : ℕ} (hs : 2 ≤ s) :
    FranklKupavskiiUnionConjectureAt n s := by
  rw [franklKupavskiiUnionConjectureAt_iff]
  intro ℱ hsz hu
  by_cases hn : 2 * s + 2 ≤ n
  · exact theorem_frankl_kupavskii_union hs hn hsz hu
  · have hsub : ℱ ⊆ extremalF3 n s := fun A hA ↦
      mem_extremalF3.mpr ⟨hsz hA, fun x _ ↦ by omega⟩
    exact (card_le_card hsub).trans (card_extremalF3_le_extremalBound n s)

/-- Joint intended-domain non-vacuity and three-regime sharpness witness for Theorem 1.2:
for `s = 3`, all three extremal `3`-graphs `extremalF1`, `extremalF2`, and `extremalF3` are
`3`-uniform and satisfy `HasUnionProperty 3 7`, and each attains `extremalBound n 3` in its
respective vertex-count regime (`n = 8`, `n = 11`, and `n = 20`). -/
theorem exists_sharp_extremal_regimes :
    (let ℱ₃ := extremalF3 8 3
     (ℱ₃ : Set (Finset (Fin 8))).Sized 3 ∧ HasUnionProperty 3 7 ℱ₃ ∧
       #ℱ₃ = 35 ∧ #ℱ₃ = extremalBound 8 3) ∧
    (let ℱ₂ := extremalF2 11 3
     (ℱ₂ : Set (Finset (Fin 11))).Sized 3 ∧ HasUnionProperty 3 7 ℱ₂ ∧
       #ℱ₂ = 46 ∧ #ℱ₂ = extremalBound 11 3) ∧
    (let ℱ₁ := extremalF1 20
     (ℱ₁ : Set (Finset (Fin 20))).Sized 3 ∧ HasUnionProperty 3 7 ℱ₁ ∧
       #ℱ₁ = 171 ∧ #ℱ₁ = extremalBound 20 3) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨sized_extremalF3 8 3, hasUnionProperty_extremalF3 8 3, ?_, ?_⟩
    · rw [card_extremalF3 (by decide)]; decide
    · rw [card_extremalF3 (by decide), extremalBound_eq_choose (by decide)]; decide
  · refine ⟨sized_extremalF2 11 3, hasUnionProperty_extremalF2 11 3, ?_, ?_⟩
    · rw [card_extremalF2 (by decide)]; decide
    · rw [card_extremalF2 (by decide), extremalBound_eq_choose (by decide)]; decide
  · refine ⟨sized_extremalF1 20, hasUnionProperty_extremalF1 20 3, ?_, ?_⟩
    · rw [card_extremalF1]; decide
    · rw [card_extremalF1, extremalBound_eq_choose (by decide)]; decide

end Papers.arxiv_2206_06218
