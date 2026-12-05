module

/- Source paper attribution (adapted work):
   Adapted from: Darlison Nyirenda, "A note on Andrews-MacMahon theorem",
   arXiv:2212.13926, https://arxiv.org/abs/2212.13926.
   Copyright (c) 2022 Darlison Nyirenda, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original author is implied.
-/

public import Papers.arxiv_2212_13926.BijectionProof

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Main Equinumerosity Theorems and Bijective Specializations (`arXiv:2212.13926`)

This module derives the main partition-counting theorems and explicit specializations from
Sections 1 and 3 of Darlison Nyirenda's *A note on Andrews-MacMahon theorem* (`arXiv:2212.13926`):

- **Andrews–Ericksson–Petrov–Romik (AEPR) bijection (`lines 66–79`)**:
  `Papers.arxiv_2212_13926.aeprK`, `Papers.arxiv_2212_13926.aeprG`,
  `Papers.arxiv_2212_13926.aeprSplit_unique`, `Papers.arxiv_2212_13926.aeprForwardMult`, the six
  residue-class formulas modulo `6`, agreement with
  `Papers.arxiv_2212_13926.nyirendaForwardMult 1 2 1`
  (`Papers.arxiv_2212_13926.aeprForwardMult_eq_nyirendaForwardMult`), and the bundled equivalence
  `Papers.arxiv_2212_13926.aeprEquiv : macMahonMulSet n ≃ macMahonPartSet n` with evaluation
  APIs.
- **Remark 1 (`line 245`)**:
  specialization of `Papers.arxiv_2212_13926.nyirendaEquiv` at `(a, p, r) = (1, 2, 1)` equals
  `Papers.arxiv_2212_13926.aeprEquiv`, and specialization at `(a, p) = (1, 2)` for arbitrary `r`
  yields `Papers.arxiv_2212_13926.andrewsEquiv`.
- **Main cardinality theorems**:
  - `Papers.arxiv_2212_13926.card_macMahonMulSet_eq_card_macMahonPartSet`
    (Theorem 1.1).
  - `Papers.arxiv_2212_13926.card_andrewsMulSet_eq_card_andrewsPartSet`
    (Theorem 1.2).
  - `Papers.arxiv_2212_13926.card_nyirendaMulSet_eq_card_nyirendaPartSet`
    (Theorem 1.3).
- **Intended-domain witnesses**: concrete non-degenerate partitions in
  `Papers.arxiv_2212_13926.nyirendaMulSet 2 3 1 5`,
  `Papers.arxiv_2212_13926.nyirendaMulSet 2 3 1 8`,
  `Papers.arxiv_2212_13926.macMahonMulSet 6`, and
  `Papers.arxiv_2212_13926.andrewsMulSet 2 5` evaluated explicitly under the bijections.

## Main declarations

- `Papers.arxiv_2212_13926.aeprK`, `Papers.arxiv_2212_13926.aeprG`,
  `Papers.arxiv_2212_13926.aeprSplit_unique`, `Papers.arxiv_2212_13926.aeprForwardMult`,
  `Papers.arxiv_2212_13926.aeprForwardMult_eq_nyirendaForwardMult`,
  `Papers.arxiv_2212_13926.aeprEquiv`, `Papers.arxiv_2212_13926.aeprEquiv_apply_val`,
  `Papers.arxiv_2212_13926.aeprEquiv_symm_apply_val`,
  `Papers.arxiv_2212_13926.count_aeprEquiv`, `Papers.arxiv_2212_13926.count_aeprEquiv_symm`
- `Papers.arxiv_2212_13926.andrewsEquiv`, `Papers.arxiv_2212_13926.andrewsEquiv_apply_val`,
  `Papers.arxiv_2212_13926.andrewsEquiv_symm_apply_val`,
  `Papers.arxiv_2212_13926.count_andrewsEquiv`,
  `Papers.arxiv_2212_13926.count_andrewsEquiv_symm`,
  `Papers.arxiv_2212_13926.nyirendaEquiv_one_two_one_eq_aeprEquiv`
- `Papers.arxiv_2212_13926.card_macMahonMulSet_eq_card_macMahonPartSet`
- `Papers.arxiv_2212_13926.card_andrewsMulSet_eq_card_andrewsPartSet`
- `Papers.arxiv_2212_13926.card_nyirendaMulSet_eq_card_nyirendaPartSet`
- `Papers.arxiv_2212_13926.nyirenda_intended_domain_witness_five`,
  `Papers.arxiv_2212_13926.nyirenda_intended_domain_witness_eight`,
  `Papers.arxiv_2212_13926.aepr_witness_six`,
  `Papers.arxiv_2212_13926.andrews_witness_five`

## Source correspondence

Source file: `main.tex`:

- Lines 62–64:
  `Papers.arxiv_2212_13926.card_macMahonMulSet_eq_card_macMahonPartSet`.
- Lines 66–79 (AEPR bijection): `Papers.arxiv_2212_13926.aeprK`,
  `Papers.arxiv_2212_13926.aeprG`, `Papers.arxiv_2212_13926.aeprSplit_unique`,
  `Papers.arxiv_2212_13926.aeprForwardMult`,
  `Papers.arxiv_2212_13926.aeprForwardMult_six_mul_add_one`,
  `Papers.arxiv_2212_13926.aeprForwardMult_six_mul_add_five`,
  `Papers.arxiv_2212_13926.aeprForwardMult_six_mul_add_two`,
  `Papers.arxiv_2212_13926.aeprForwardMult_six_mul_add_four`,
  `Papers.arxiv_2212_13926.aeprForwardMult_six_mul_add_three`,
  `Papers.arxiv_2212_13926.aeprForwardMult_six_mul_add_six`,
  `Papers.arxiv_2212_13926.aeprEquiv`, and `Papers.arxiv_2212_13926.count_aeprEquiv`.
- Lines 83–85:
  `Papers.arxiv_2212_13926.card_andrewsMulSet_eq_card_andrewsPartSet`.
- Lines 89–91:
  `Papers.arxiv_2212_13926.card_nyirendaMulSet_eq_card_nyirendaPartSet`.
- Lines 244–246 (Remark): `Papers.arxiv_2212_13926.nyirendaEquiv_one_two_one_eq_aeprEquiv` and
  `Papers.arxiv_2212_13926.andrewsEquiv`.

## Formalization Notes

None in Section 1 or Remark 1 (see `BijectionProof.lean` and `README.md#formalization-notes` for
Section 3, line 214).
-/

public section

namespace Papers.arxiv_2212_13926

open scoped Finset

/-! ### Andrews–Ericksson–Petrov–Romik Bijection (`lines 66–79`) -/

/-- The `{0, 3}` component `k_i` in the Andrews–Ericksson–Petrov–Romik multiplicity
decomposition `h_i = k_i + g_i`. -/
def aeprK (h : ℕ) : ℕ :=
  if Odd h then 3 else 0

/-- Definitional unfolding of `aeprK`. -/
theorem aeprK_def (h : ℕ) : aeprK h = if Odd h then 3 else 0 :=
  by rfl

/-- At `h = 0`, `aeprK 0 = 0`. -/
@[simp]
theorem aeprK_zero : aeprK 0 = 0 := by
  simp [aeprK]

/-- The even remainder `g_i = h_i - k_i` in the Andrews–Ericksson–Petrov–Romik multiplicity
decomposition. -/
def aeprG (h : ℕ) : ℕ :=
  h - aeprK h

/-- Definitional unfolding of `aeprG`. -/
theorem aeprG_def (h : ℕ) : aeprG h = h - aeprK h :=
  by rfl

/-- At `h = 0`, `aeprG 0 = 0`. -/
@[simp]
theorem aeprG_zero : aeprG 0 = 0 := by
  simp [aeprG]

/-- `aeprK` coincides with `nyirendaK 1 2 1`. -/
theorem aeprK_eq_nyirendaK (h : ℕ) : aeprK h = nyirendaK 1 2 1 h := by
  have hv : h % 2 = nyirendaSplitV 1 2 h :=
    nyirendaSplitV_unique (by decide) (by decide) (Nat.mod_lt h (by decide))
      (by simp [Nat.ModEq])
  rw [nyirendaK_def, ← hv, aeprK_def]
  by_cases hodd : Odd h
  · have hmod : h % 2 = 1 := Nat.odd_iff.mp hodd
    simp [hodd, hmod]
  · have hev : h % 2 = 0 := Nat.even_iff.mp (Nat.not_odd_iff_even.mp hodd)
    simp [hodd, hev]

/-- `aeprG` coincides with `nyirendaG 1 2 1`. -/
theorem aeprG_eq_nyirendaG (h : ℕ) : aeprG h = nyirendaG 1 2 1 h := by
  rw [aeprG_def, nyirendaG_def, aeprK_eq_nyirendaK]

/-- Uniqueness of the AEPR decomposition `h = k + g` with `k ∈ {0, 3}` and `Even g`. -/
theorem aeprSplit_unique {h k g : ℕ} (hk : k = 0 ∨ k = 3) (hg : Even g) (heq : k + g = h) :
    k = aeprK h ∧ g = aeprG h := by
  obtain ⟨m, rfl⟩ := hg
  rcases hk with rfl | rfl
  · have hev : ¬ Odd h := Nat.not_odd_iff_even.mpr ⟨m, by omega⟩
    simp [aeprG_def, aeprK_def, hev]
    omega
  · have hodd : Odd h := ⟨m + 1, by omega⟩
    simp [aeprG_def, aeprK_def, hodd]
    omega

/-- The explicit multiplicity sequence `d_f` of the Andrews–Ericksson–Petrov–Romik bijection. -/
def aeprForwardMult (h : ℕ → ℕ) (f : ℕ) : ℕ :=
  if f = 0 then 0
  else if f % 6 = 1 ∨ f % 6 = 5 then 0
  else if f % 6 = 2 then aeprG (h (3 * (f / 6) + 1)) / 2
  else if f % 6 = 4 then aeprG (h (3 * (f / 6) + 2)) / 2
  else if f % 6 = 3 then aeprK (h (2 * (f / 6) + 1)) / 3 + aeprG (h f)
  else aeprK (h (2 * (f / 6))) / 3 + aeprG (h f)

/-- Definitional unfolding of `aeprForwardMult`. -/
theorem aeprForwardMult_def (h : ℕ → ℕ) (f : ℕ) :
    aeprForwardMult h f =
      if f = 0 then 0
      else if f % 6 = 1 ∨ f % 6 = 5 then 0
      else if f % 6 = 2 then aeprG (h (3 * (f / 6) + 1)) / 2
      else if f % 6 = 4 then aeprG (h (3 * (f / 6) + 2)) / 2
      else if f % 6 = 3 then aeprK (h (2 * (f / 6) + 1)) / 3 + aeprG (h f)
      else aeprK (h (2 * (f / 6))) / 3 + aeprG (h f) :=
  by rfl

/-- At `f = 0`, `aeprForwardMult h 0 = 0`. -/
@[simp]
theorem aeprForwardMult_zero (h : ℕ → ℕ) : aeprForwardMult h 0 = 0 := by
  simp [aeprForwardMult]

/-- AEPR multiplicity at `6 * t + 1`. -/
theorem aeprForwardMult_six_mul_add_one (h : ℕ → ℕ) (t : ℕ) :
    aeprForwardMult h (6 * t + 1) = 0 := by
  rw [aeprForwardMult_def]
  have hmod : (6 * t + 1) % 6 = 1 := by omega
  simp [hmod]

/-- AEPR multiplicity at `6 * t + 5`. -/
theorem aeprForwardMult_six_mul_add_five (h : ℕ → ℕ) (t : ℕ) :
    aeprForwardMult h (6 * t + 5) = 0 := by
  rw [aeprForwardMult_def]
  have hmod : (6 * t + 5) % 6 = 5 := by omega
  simp [hmod]

/-- AEPR multiplicity at `6 * t + 2`. -/
theorem aeprForwardMult_six_mul_add_two (h : ℕ → ℕ) (t : ℕ) :
    aeprForwardMult h (6 * t + 2) = aeprG (h (3 * t + 1)) / 2 := by
  rw [aeprForwardMult_def]
  have hmod : (6 * t + 2) % 6 = 2 := by omega
  have hdiv : (6 * t + 2) / 6 = t := by omega
  simp [hmod, hdiv]

/-- AEPR multiplicity at `6 * t + 4`. -/
theorem aeprForwardMult_six_mul_add_four (h : ℕ → ℕ) (t : ℕ) :
    aeprForwardMult h (6 * t + 4) = aeprG (h (3 * t + 2)) / 2 := by
  rw [aeprForwardMult_def]
  have hmod : (6 * t + 4) % 6 = 4 := by omega
  have hdiv : (6 * t + 4) / 6 = t := by omega
  simp [hmod, hdiv]

/-- AEPR multiplicity at `6 * t + 3`. -/
theorem aeprForwardMult_six_mul_add_three (h : ℕ → ℕ) (t : ℕ) :
    aeprForwardMult h (6 * t + 3) = aeprK (h (2 * t + 1)) / 3 + aeprG (h (6 * t + 3)) := by
  rw [aeprForwardMult_def]
  have hmod : (6 * t + 3) % 6 = 3 := by omega
  have hdiv : (6 * t + 3) / 6 = t := by omega
  simp [hmod, hdiv]

/-- AEPR multiplicity at `6 * t + 6`. -/
theorem aeprForwardMult_six_mul_add_six (h : ℕ → ℕ) (t : ℕ) :
    aeprForwardMult h (6 * t + 6) = aeprK (h (2 * t + 2)) / 3 + aeprG (h (6 * t + 6)) := by
  rw [aeprForwardMult_def]
  have hmod : (6 * t + 6) % 6 = 0 := by omega
  have hdiv : (6 * t + 6) / 6 = t + 1 := by omega
  simp [hmod, hdiv]
  ring_nf

/-- `aeprForwardMult h` agrees everywhere with `nyirendaForwardMult 1 2 1 h`. -/
theorem aeprForwardMult_eq_nyirendaForwardMult (h : ℕ → ℕ) (f : ℕ) :
    aeprForwardMult h f = nyirendaForwardMult 1 2 1 h f := by
  by_cases hf0 : f = 0
  · subst hf0
    simp
  have hf_pos : 0 < f := Nat.pos_of_ne_zero hf0
  set t := f / 6
  set r₀ := f % 6
  have hr₀_lt : r₀ < 6 := Nat.mod_lt f (by decide)
  have hf_eq : f = 6 * t + r₀ := by omega
  have hr₀_cases : r₀ = 0 ∨ r₀ = 1 ∨ r₀ = 2 ∨ r₀ = 3 ∨ r₀ = 4 ∨ r₀ = 5 := by omega
  rcases hr₀_cases with h0 | h1 | h2 | h3 | h4 | h5
  · have ht_pos : 0 < t := by omega
    obtain ⟨t', ht'⟩ := Nat.exists_eq_succ_of_ne_zero ht_pos.ne'
    have hf6 : f = 6 * t' + 6 := by omega
    rw [hf6, aeprForwardMult_six_mul_add_six, nyirendaForwardMult_of_Q_dvd 1 2 1 h
      (by omega) ⟨2 * t' + 2, by ring⟩]
    have hdiv : (6 * t' + 6) / (2 * 1 + 1) = 2 * t' + 2 := by omega
    rw [hdiv, aeprK_eq_nyirendaK, aeprG_eq_nyirendaG]
  · rw [hf_eq, h1, aeprForwardMult_six_mul_add_one,
      nyirendaForwardMult_of_not_dvd 1 2 1 h (by omega) (by omega)]
  · rw [hf_eq, h2, aeprForwardMult_six_mul_add_two,
      nyirendaForwardMult_of_p_dvd 1 2 1 h (by omega) (by omega) ⟨3 * t + 1, by ring⟩]
    have hdiv : (6 * t + 2) / 2 = 3 * t + 1 := by omega
    rw [hdiv, aeprG_eq_nyirendaG]
  · rw [hf_eq, h3, aeprForwardMult_six_mul_add_three,
      nyirendaForwardMult_of_Q_dvd 1 2 1 h (by omega) ⟨2 * t + 1, by ring⟩]
    have hdiv : (6 * t + 3) / (2 * 1 + 1) = 2 * t + 1 := by omega
    rw [hdiv, aeprK_eq_nyirendaK, aeprG_eq_nyirendaG]
  · rw [hf_eq, h4, aeprForwardMult_six_mul_add_four,
      nyirendaForwardMult_of_p_dvd 1 2 1 h (by omega) (by omega) ⟨3 * t + 2, by ring⟩]
    have hdiv : (6 * t + 4) / 2 = 3 * t + 2 := by omega
    rw [hdiv, aeprG_eq_nyirendaG]
  · rw [hf_eq, h5, aeprForwardMult_six_mul_add_five,
      nyirendaForwardMult_of_not_dvd 1 2 1 h (by omega) (by omega)]

/-- The explicit Andrews–Ericksson–Petrov–Romik bijection `macMahonMulSet n ≃ macMahonPartSet n`,
obtained as the `(a, p, r) = (1, 2, 1)` specialization of `nyirendaEquiv`. -/
def aeprEquiv (n : ℕ) : macMahonMulSet n ≃ macMahonPartSet n where
  toFun l :=
    ⟨(nyirendaEquiv (a := 1) (p := 2) (r := 1) (n := n) (by decide) (by decide) (by decide)
        ⟨l.1, by simpa only [← andrewsMulSet_eq_nyirendaMulSet, ← macMahonMulSet_eq_andrewsMulSet]
          using l.2⟩).1,
      by
        simpa only [macMahonPartSet_eq_andrewsPartSet, andrewsPartSet_eq_nyirendaPartSet] using
          (nyirendaEquiv (a := 1) (p := 2) (r := 1) (n := n) (by decide) (by decide) (by decide)
            ⟨l.1, by simpa only [← andrewsMulSet_eq_nyirendaMulSet,
              ← macMahonMulSet_eq_andrewsMulSet] using l.2⟩).2⟩
  invFun μ :=
    ⟨((nyirendaEquiv (a := 1) (p := 2) (r := 1) (n := n)
        (by decide) (by decide) (by decide)).symm
        ⟨μ.1, by simpa only [← andrewsPartSet_eq_nyirendaPartSet,
          ← macMahonPartSet_eq_andrewsPartSet] using μ.2⟩).1,
      by
        simpa only [macMahonMulSet_eq_andrewsMulSet, andrewsMulSet_eq_nyirendaMulSet] using
          ((nyirendaEquiv (a := 1) (p := 2) (r := 1) (n := n)
            (by decide) (by decide) (by decide)).symm
            ⟨μ.1, by simpa only [← andrewsPartSet_eq_nyirendaPartSet,
              ← macMahonPartSet_eq_andrewsPartSet] using μ.2⟩).2⟩
  left_inv l := by
    apply Subtype.ext
    dsimp only
    exact congrArg Subtype.val ((nyirendaEquiv (a := 1) (p := 2) (r := 1) (n := n)
      (by decide) (by decide) (by decide)).left_inv _)
  right_inv μ := by
    apply Subtype.ext
    dsimp only
    exact congrArg Subtype.val ((nyirendaEquiv (a := 1) (p := 2) (r := 1) (n := n)
      (by decide) (by decide) (by decide)).right_inv _)

/-- Underlying partition identity for forward evaluation of `aeprEquiv`. -/
theorem aeprEquiv_apply_val (n : ℕ) (l : macMahonMulSet n) (hl : l.1 ∈ nyirendaMulSet 1 2 1 n) :
    (aeprEquiv n l).1 =
      (nyirendaForward (a := 1) (p := 2) (r := 1) (n := n)
        (by decide) (by decide) (by decide) ⟨l.1, hl⟩).1 := by
  dsimp [aeprEquiv]
  rw [nyirendaEquiv_apply]

/-- Underlying partition identity for inverse evaluation of `aeprEquiv`. -/
theorem aeprEquiv_symm_apply_val (n : ℕ) (μ : macMahonPartSet n)
    (hμ : μ.1 ∈ nyirendaPartSet 1 2 1 n) :
    ((aeprEquiv n).symm μ).1 =
      (nyirendaInverse (a := 1) (p := 2) (r := 1) (n := n)
        (by decide) (by decide) (by decide) ⟨μ.1, hμ⟩).1 := by
  dsimp [aeprEquiv]
  rw [nyirendaEquiv_symm_apply]

/-- The output multiplicities of `aeprEquiv n l` match `aeprForwardMult` on positive parts. -/
@[simp]
theorem count_aeprEquiv (n : ℕ) (l : macMahonMulSet n) {f : ℕ} (hf : 1 ≤ f) :
    (aeprEquiv n l).1.parts.count f = aeprForwardMult (fun i ↦ l.1.parts.count i) f := by
  have hl : l.1 ∈ nyirendaMulSet 1 2 1 n := by
    simpa only [← andrewsMulSet_eq_nyirendaMulSet, ← macMahonMulSet_eq_andrewsMulSet] using l.2
  rw [aeprEquiv_apply_val n l hl, count_nyirendaForward (by decide) (by decide) (by decide) _ hf,
    aeprForwardMult_eq_nyirendaForwardMult]

/-- The inverse multiplicities of `(aeprEquiv n).symm μ` match `nyirendaInverseMult 1 2 1` on
positive parts. -/
@[simp]
theorem count_aeprEquiv_symm (n : ℕ) (μ : macMahonPartSet n) {i : ℕ} (hi : 1 ≤ i) :
    ((aeprEquiv n).symm μ).1.parts.count i =
      nyirendaInverseMult 1 2 1 (fun f ↦ μ.1.parts.count f) i := by
  have hμ : μ.1 ∈ nyirendaPartSet 1 2 1 n := by
    simpa only [← andrewsPartSet_eq_nyirendaPartSet, ← macMahonPartSet_eq_andrewsPartSet] using μ.2
  rw [aeprEquiv_symm_apply_val n μ hμ,
    count_nyirendaInverse (by decide) (by decide) (by decide) _ hi]

/-- Setting `(a, p, r) = (1, 2, 1)` in `nyirendaEquiv` yields the same underlying partition as
`aeprEquiv`. -/
theorem nyirendaEquiv_one_two_one_eq_aeprEquiv (n : ℕ) (l : macMahonMulSet n)
    (hl : l.1 ∈ nyirendaMulSet 1 2 1 n) :
    (nyirendaEquiv (a := 1) (p := 2) (r := 1) (n := n)
      (by decide) (by decide) (by decide) ⟨l.1, hl⟩).1 = (aeprEquiv n l).1 := by
  rw [aeprEquiv_apply_val n l hl, nyirendaEquiv_apply]

/-! ### Andrews Specialization and Main Equinumerosity Theorems -/

/-- Setting `(a, p) = (1, 2)` for arbitrary `r : ℕ` in `nyirendaEquiv` gives an explicit
bijection `andrewsMulSet r n ≃ andrewsPartSet r n`. -/
def andrewsEquiv (r n : ℕ) : andrewsMulSet r n ≃ andrewsPartSet r n where
  toFun l :=
    ⟨(nyirendaEquiv (a := 1) (p := 2) (r := r) (n := n) (by decide) (by decide) (by decide)
        ⟨l.1, by simpa only [← andrewsMulSet_eq_nyirendaMulSet] using l.2⟩).1,
      by
        simpa only [andrewsPartSet_eq_nyirendaPartSet] using
          (nyirendaEquiv (a := 1) (p := 2) (r := r) (n := n) (by decide) (by decide) (by decide)
            ⟨l.1, by simpa only [← andrewsMulSet_eq_nyirendaMulSet] using l.2⟩).2⟩
  invFun μ :=
    ⟨((nyirendaEquiv (a := 1) (p := 2) (r := r) (n := n)
        (by decide) (by decide) (by decide)).symm
        ⟨μ.1, by simpa only [← andrewsPartSet_eq_nyirendaPartSet] using μ.2⟩).1,
      by
        simpa only [andrewsMulSet_eq_nyirendaMulSet] using
          ((nyirendaEquiv (a := 1) (p := 2) (r := r) (n := n)
            (by decide) (by decide) (by decide)).symm
            ⟨μ.1, by simpa only [← andrewsPartSet_eq_nyirendaPartSet] using μ.2⟩).2⟩
  left_inv l := by
    apply Subtype.ext
    dsimp only
    exact congrArg Subtype.val ((nyirendaEquiv (a := 1) (p := 2) (r := r) (n := n)
      (by decide) (by decide) (by decide)).left_inv _)
  right_inv μ := by
    apply Subtype.ext
    dsimp only
    exact congrArg Subtype.val ((nyirendaEquiv (a := 1) (p := 2) (r := r) (n := n)
      (by decide) (by decide) (by decide)).right_inv _)

/-- Underlying partition identity for forward evaluation of `andrewsEquiv`. -/
theorem andrewsEquiv_apply_val (r n : ℕ) (l : andrewsMulSet r n)
    (hl : l.1 ∈ nyirendaMulSet 1 2 r n) :
    (andrewsEquiv r n l).1 =
      (nyirendaForward (a := 1) (p := 2) (r := r) (n := n)
        (by decide) (by decide) (by decide) ⟨l.1, hl⟩).1 := by
  dsimp [andrewsEquiv]
  rw [nyirendaEquiv_apply]

/-- Underlying partition identity for inverse evaluation of `andrewsEquiv`. -/
theorem andrewsEquiv_symm_apply_val (r n : ℕ) (μ : andrewsPartSet r n)
    (hμ : μ.1 ∈ nyirendaPartSet 1 2 r n) :
    ((andrewsEquiv r n).symm μ).1 =
      (nyirendaInverse (a := 1) (p := 2) (r := r) (n := n)
        (by decide) (by decide) (by decide) ⟨μ.1, hμ⟩).1 := by
  dsimp [andrewsEquiv]
  rw [nyirendaEquiv_symm_apply]

/-- Multiplicity formula for forward evaluation of `andrewsEquiv` on positive parts. -/
@[simp]
theorem count_andrewsEquiv (r n : ℕ) (l : andrewsMulSet r n) {f : ℕ} (hf : 1 ≤ f) :
    (andrewsEquiv r n l).1.parts.count f =
      nyirendaForwardMult 1 2 r (fun i ↦ l.1.parts.count i) f := by
  have hl : l.1 ∈ nyirendaMulSet 1 2 r n := by
    simpa only [← andrewsMulSet_eq_nyirendaMulSet] using l.2
  rw [andrewsEquiv_apply_val r n l hl,
    count_nyirendaForward (by decide) (by decide) (by decide) _ hf]

/-- Multiplicity formula for inverse evaluation of `andrewsEquiv` on positive parts. -/
@[simp]
theorem count_andrewsEquiv_symm (r n : ℕ) (μ : andrewsPartSet r n) {i : ℕ} (hi : 1 ≤ i) :
    ((andrewsEquiv r n).symm μ).1.parts.count i =
      nyirendaInverseMult 1 2 r (fun f ↦ μ.1.parts.count f) i := by
  have hμ : μ.1 ∈ nyirendaPartSet 1 2 r n := by
    simpa only [← andrewsPartSet_eq_nyirendaPartSet] using μ.2
  rw [andrewsEquiv_symm_apply_val r n μ hμ,
    count_nyirendaInverse (by decide) (by decide) (by decide) _ hi]

/-- For `a, p, r : ℕ` with `Nat.Coprime a p` and `a < p`, the number of partitions of `n` in
`nyirendaMulSet a p r n` equals the number of partitions of `n` in `nyirendaPartSet a p r n`. -/
theorem card_nyirendaMulSet_eq_card_nyirendaPartSet {a p r n : ℕ} (hcop : Nat.Coprime a p)
    (hlt : a < p) :
    #(nyirendaMulSet a p r n) = #(nyirendaPartSet a p r n) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [nyirendaMulSet_of_zero_eq_univ hcop, nyirendaPartSet_of_zero_eq_univ hcop]
  · simpa only [Fintype.card_coe] using Fintype.card_congr (nyirendaEquiv ha hcop hlt (n := n))

/-- For every `r n : ℕ`, `#(andrewsMulSet r n) = #(andrewsPartSet r n)` (Andrews's partition
theorem). -/
theorem card_andrewsMulSet_eq_card_andrewsPartSet (r n : ℕ) :
    #(andrewsMulSet r n) = #(andrewsPartSet r n) := by
  simpa only [Fintype.card_coe] using Fintype.card_congr (andrewsEquiv r n)

/-- For every `n : ℕ`, `#(macMahonMulSet n) = #(macMahonPartSet n)` (MacMahon's partition
theorem). -/
theorem card_macMahonMulSet_eq_card_macMahonPartSet (n : ℕ) :
    #(macMahonMulSet n) = #(macMahonPartSet n) := by
  simpa only [Fintype.card_coe] using Fintype.card_congr (aeprEquiv n)

/-! ### Intended-Domain Non-Vacuity and Evaluation Witnesses -/

/-- Intended-domain witness for `(a, p, r, n) = (2, 3, 1, 5)`: `(1⁵) ∈ nyirendaMulSet 2 3 1 5`
maps under `nyirendaEquiv` to `(5¹) ∈ nyirendaPartSet 2 3 1 5`. -/
theorem nyirenda_intended_domain_witness_five :
    ∃ (l : nyirendaMulSet 2 3 1 5),
      l.1.parts.count 1 = 5 ∧
      (nyirendaEquiv (a := 2) (p := 3) (r := 1) (n := 5)
        (by decide) (by decide) (by decide) l).1.parts.count 5 = 1 := by
  have hsum : ∑ i ∈ Finset.Icc 1 5, i * (if i = 1 then 5 else 0) = 5 := by decide
  let l0 : (5 : ℕ).Partition := ofCount 5 5 (fun i ↦ if i = 1 then 5 else 0) hsum
  have hl0 : l0 ∈ nyirendaMulSet 2 3 1 5 := by
    rw [mem_nyirendaMulSet]
    intro i hi j hj hmod
    have hi1 : i = 1 := by
      have hmem := (mem_ofCount_parts hsum).mp hi
      by_contra hne
      have hge : 2 ≤ i := by omega
      simp [hne] at hmem
    subst hi1
    have hjlt : j < 3 := Finset.mem_range.mp hj
    have hc1 : l0.parts.count 1 = 5 := by simp [l0]
    rw [hc1] at hmod ⊢
    have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj_cases with rfl | rfl | rfl
    · simp
    · norm_num
    · exfalso
      norm_num [Nat.ModEq] at hmod
  refine ⟨⟨l0, hl0⟩, by simp [l0], ?_⟩
  rw [nyirendaEquiv_apply, count_nyirendaForward (by decide) (by decide) (by decide) _ (by decide)]
  have hmul := nyirendaForwardMult_mul_sub (a := 2) (p := 3) (r := 1) (by decide) (by decide)
    (fun i ↦ l0.parts.count i) (t := 0) (j := 2) (by decide) (by decide)
  have heq5 : (3 ^ 2 * 1 + 3 * 2) * 0 + (3 - 2) * (3 * 1 + 2) = 5 := by decide
  have heq1 : 3 * 0 + (3 - 2) = 1 := by decide
  rw [heq5, heq1] at hmul
  rw [hmul]
  have h5 : l0.parts.count 5 = 0 := by simp [l0]
  have hc1 : l0.parts.count 1 = 5 := by simp [l0]
  have hK5 : nyirendaK 2 3 1 5 = 5 :=
    (nyirendaSplit_unique (a := 2) (p := 3) (r := 1) (h := 5) (v := 1) (g := 0)
      (by decide) (by decide) (by decide) (dvd_zero 3) (by decide)).2.1.symm
  rw [h5, hc1, hK5, nyirendaG_zero]

/-- Intended-domain witness for `(a, p, r, n) = (2, 3, 1, 8)`: `(1⁸) ∈ nyirendaMulSet 2 3 1 8`
(with both `k_1 = 5 > 0` and `g_1 = 3 > 0`) maps under `nyirendaEquiv` to `(5¹, 3¹)`. -/
theorem nyirenda_intended_domain_witness_eight :
    ∃ (l : nyirendaMulSet 2 3 1 8),
      l.1.parts.count 1 = 8 ∧
      (nyirendaEquiv (a := 2) (p := 3) (r := 1) (n := 8)
        (by decide) (by decide) (by decide) l).1.parts.count 5 = 1 ∧
      (nyirendaEquiv (a := 2) (p := 3) (r := 1) (n := 8)
        (by decide) (by decide) (by decide) l).1.parts.count 3 = 1 := by
  have hsum : ∑ i ∈ Finset.Icc 1 8, i * (if i = 1 then 8 else 0) = 8 := by decide
  let l0 : (8 : ℕ).Partition := ofCount 8 8 (fun i ↦ if i = 1 then 8 else 0) hsum
  have hl0 : l0 ∈ nyirendaMulSet 2 3 1 8 := by
    rw [mem_nyirendaMulSet]
    intro i hi j hj hmod
    have hi1 : i = 1 := by
      have hmem := (mem_ofCount_parts hsum).mp hi
      by_contra hne
      simp [hne] at hmem
    subst hi1
    have hjlt : j < 3 := Finset.mem_range.mp hj
    have hc1 : l0.parts.count 1 = 8 := by simp [l0]
    rw [hc1] at hmod ⊢
    have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj_cases with rfl | rfl | rfl
    · simp
    · norm_num
    · exfalso
      norm_num [Nat.ModEq] at hmod
  have hc1 : l0.parts.count 1 = 8 := by simp [l0]
  have hsplit8 : nyirendaK 2 3 1 8 = 5 ∧ nyirendaG 2 3 1 8 = 3 := by
    have huniq := nyirendaSplit_unique (a := 2) (p := 3) (r := 1) (h := 8) (v := 1) (g := 3)
      (by decide) (by decide) (by decide) (dvd_refl 3) (by decide)
    exact ⟨huniq.2.1.symm, huniq.2.2.symm⟩
  refine ⟨⟨l0, hl0⟩, hc1, ?_, ?_⟩
  · rw [nyirendaEquiv_apply,
      count_nyirendaForward (by decide) (by decide) (by decide) _ (by decide)]
    have hmul := nyirendaForwardMult_mul_sub (a := 2) (p := 3) (r := 1) (by decide) (by decide)
      (fun i ↦ l0.parts.count i) (t := 0) (j := 2) (by decide) (by decide)
    have heq5 : (3 ^ 2 * 1 + 3 * 2) * 0 + (3 - 2) * (3 * 1 + 2) = 5 := by decide
    have heq1 : 3 * 0 + (3 - 2) = 1 := by decide
    rw [heq5, heq1] at hmul
    rw [hmul, show l0.parts.count 5 = 0 by simp [l0], hc1, hsplit8.1, nyirendaG_zero]
  · rw [nyirendaEquiv_apply,
      count_nyirendaForward (by decide) (by decide) (by decide) _ (by decide)]
    have hmul := nyirendaForwardMult_mul_p_add (a := 2) (p := 3) (r := 1)
      (by decide) (by decide) (by decide) (fun i ↦ l0.parts.count i) (t := 0) (j := 1) (by decide)
    have heq3 : (3 ^ 2 * 1 + 3 * 2) * 0 + 3 * 1 = 3 := by decide
    have heq1 : (3 * 1 + 2) * 0 + 1 = 1 := by decide
    rw [heq3, heq1] at hmul
    rw [hmul, hc1, hsplit8.2]

/-- Intended-domain witness for `aeprEquiv 6`: `(1⁶) ∈ macMahonMulSet 6` maps to
`(2³) ∈ macMahonPartSet 6`. -/
theorem aepr_witness_six :
    ∃ (l : macMahonMulSet 6),
      l.1.parts.count 1 = 6 ∧ (aeprEquiv 6 l).1.parts.count 2 = 3 := by
  have hsum : ∑ i ∈ Finset.Icc 1 6, i * (if i = 1 then 6 else 0) = 6 := by decide
  let l0 : (6 : ℕ).Partition := ofCount 6 6 (fun i ↦ if i = 1 then 6 else 0) hsum
  have hl0 : l0 ∈ macMahonMulSet 6 := by
    rw [mem_macMahonMulSet]
    intro i hodd
    by_cases hi1 : i = 1
    · subst hi1
      have hc1 : l0.parts.count 1 = 6 := by simp [l0]
      rw [hc1] at hodd
      exact absurd hodd (by decide)
    · have hc0 : l0.parts.count i = 0 := by
        simp [l0, hi1]
      rw [hc0] at hodd
      exact absurd hodd (by decide)
  refine ⟨⟨l0, hl0⟩, by simp [l0], ?_⟩
  rw [count_aeprEquiv 6 ⟨l0, hl0⟩ (by decide)]
  have h6 : (2 : ℕ) = 6 * 0 + 2 := by decide
  rw [h6, aeprForwardMult_six_mul_add_two]
  have hc1 : l0.parts.count 1 = 6 := by simp [l0]
  have hev : aeprG 6 = 6 := by
    rw [aeprG_def, aeprK_def]
    decide
  simp [hc1, hev]

/-- Intended-domain witness for `andrewsEquiv 2 5`: `(1⁵) ∈ andrewsMulSet 2 5` maps to
`(5¹) ∈ andrewsPartSet 2 5`. -/
theorem andrews_witness_five :
    ∃ (l : andrewsMulSet 2 5),
      l.1.parts.count 1 = 5 ∧ (andrewsEquiv 2 5 l).1.parts.count 5 = 1 := by
  have hsum : ∑ i ∈ Finset.Icc 1 5, i * (if i = 1 then 5 else 0) = 5 := by decide
  let l0 : (5 : ℕ).Partition := ofCount 5 5 (fun i ↦ if i = 1 then 5 else 0) hsum
  have hl0 : l0 ∈ andrewsMulSet 2 5 := by
    rw [mem_andrewsMulSet]
    intro i hodd
    by_cases hi1 : i = 1
    · subst hi1
      have hc1 : l0.parts.count 1 = 5 := by simp [l0]
      omega
    · have hc0 : l0.parts.count i = 0 := by simp [l0, hi1]
      rw [hc0] at hodd
      exact absurd hodd (by decide)
  have hc1 : l0.parts.count 1 = 5 := by simp [l0]
  refine ⟨⟨l0, hl0⟩, hc1, ?_⟩
  rw [count_andrewsEquiv 2 5 ⟨l0, hl0⟩ (by decide),
    nyirendaForwardMult_of_Q_dvd 1 2 2 _ (by decide) (by decide)]
  have hdiv : 5 / (2 * 2 + 1) = 1 := by decide
  have hc5 : l0.parts.count 5 = 0 := by simp [l0]
  have hK5 : nyirendaK 1 2 2 5 = 5 :=
    (nyirendaSplit_unique (a := 1) (p := 2) (r := 2) (h := 5) (v := 1) (g := 0)
      (by decide) (by decide) (by decide) (dvd_zero 2) (by decide)).2.1.symm
  rw [hdiv, hc1, hc5, hK5, nyirendaG_zero]

end Papers.arxiv_2212_13926
