module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ningning Wang, Guodong Li, Sihuang Hu, Min
   Ye, "Constructing MSR codes with subpacketization $2^{n/3}$ for $k+1$ helper nodes",
   arXiv:2208.04159 (v2), https://arxiv.org/abs/2208.04159, DOI:
   https://doi.org/10.1109/TIT.2023.3238759. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ArrayCode
public import Papers.arxiv_2208_04159.Parameters

/-!
# Block Vectors, Prefix Splitting, and Hybrid Parity-Check Codes for MSR Array Codes

This module defines the explicit $(n, k)$-MSR linear array code construction with subpacketization
$\ell = 2^{n/3}$ (`arXiv:2208.04159v2`), together with its block-vector entries, prefix-splitting
decomposition, and unified hybrid parity-check system used in node repair.

## Main declarations

* **Block vectors and parity-check codes (`\eqref{pcmt}`, `\eqref{eq:pc}`)**:
  `Papers.arxiv_2208_04159.msrBlockVec`,
  `Papers.arxiv_2208_04159.msrBlockVec_three_mul`,
  `Papers.arxiv_2208_04159.msrBlockVec_three_mul_add_one`,
  `Papers.arxiv_2208_04159.msrBlockVec_three_mul_add_two`,
  `Papers.arxiv_2208_04159.msrBitAt_partner_iff_exists_msrInsertBitAt`,
  `Papers.arxiv_2208_04159.msrBitAt_partner_iff_msrBitsEquiv_update`,
  `Papers.arxiv_2208_04159.msrBitAt_partner_false_true_iff_val_eq`,
  `Papers.arxiv_2208_04159.msrBitAt_partner_true_false_iff_val_eq`,
  `Papers.arxiv_2208_04159.msrParityMatrix`,
  `Papers.arxiv_2208_04159.msrCode`,
  `Papers.arxiv_2208_04159.msrCodeN`.
* **Prefix splitting (`\eqref{eq:a2u}`)**:
  `Papers.arxiv_2208_04159.msrLowHighEquiv`,
  `Papers.arxiv_2208_04159.msrBitAt_msrLowHighEquiv_symm_of_lt`,
  `Papers.arxiv_2208_04159.msrBitAt_msrLowHighEquiv_symm_of_ge`,
  `Papers.arxiv_2208_04159.msrBlockVec_msrLowHighEquiv_symm`,
  `Papers.arxiv_2208_04159.msrLowHighEquiv_succ_symm_eq_msrMsbSplitEquiv`,
  `Papers.arxiv_2208_04159.msrBlockVec_succ_msrMsbSplitEquiv`.
* **Hybrid repair parity-check matrix and code (`Section \ref{repair}`)**:
  `Papers.arxiv_2208_04159.hybridParityMatrix`,
  `Papers.arxiv_2208_04159.hybridCode`,
  `Papers.arxiv_2208_04159.msrCode_eq_arrayReindex_hybridCode`.

## Source correspondence

* `main.tex`:
  - `\eqref{eq:pc}`, `\eqref{pcmt}`: `Papers.arxiv_2208_04159.msrBlockVec`,
    `Papers.arxiv_2208_04159.msrParityMatrix`, `Papers.arxiv_2208_04159.msrCode`,
    `Papers.arxiv_2208_04159.msrCodeN`.
  - `\eqref{eq:a2u}`: `Papers.arxiv_2208_04159.msrLowHighEquiv`,
    `Papers.arxiv_2208_04159.msrBlockVec_msrLowHighEquiv_symm`.
  - `Section \ref{repair}` unified system: `Papers.arxiv_2208_04159.hybridParityMatrix`,
    `Papers.arxiv_2208_04159.hybridCode`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_04159

open scoped Matrix
open TauCeti

/-! ### Block vectors, parity-check matrices, and MSR array codes -/

section BlockVectorsAndCodes

/-- Length-`r` parity-check block vector `A_p(a, b)` for node `p : Fin (3 * w)` and subpacket
indices `a b : Fin (2 ^ w)` determined by commutative ring parameters `lam : Fin (6 * w) → F`. -/
def msrBlockVec {F : Type*} [CommRing F] (w r : ℕ) (lam : Fin (6 * w) → F)
    (p : Fin (3 * w)) (a b : Fin (2 ^ w)) : Fin r → F :=
  let i : Fin w := ⟨p.1 / 3, Nat.div_lt_of_lt_mul p.2⟩
  if p.1 % 3 = 0 then
    if a = b then vandermondeCol r (lam ⟨6 * i.1 + (msrBitAt w a i).toNat,
      by have := (msrBitAt w a i).toNat_lt; omega⟩)
    else if msrBitAt w a i = false ∧ msrBitAt w b i = true ∧
        ∀ j ≠ i, msrBitAt w a j = msrBitAt w b j then
      vandermondeCol r (lam ⟨6 * i.1, by omega⟩) - vandermondeCol r (lam ⟨6 * i.1 + 1, by omega⟩)
    else 0
  else if p.1 % 3 = 1 then
    if a = b then vandermondeCol r (lam ⟨6 * i.1 + 2 + (msrBitAt w a i).toNat,
      by have := (msrBitAt w a i).toNat_lt; omega⟩)
    else if msrBitAt w a i = true ∧ msrBitAt w b i = false ∧
        ∀ j ≠ i, msrBitAt w a j = msrBitAt w b j then
      vandermondeCol r (lam ⟨6 * i.1 + 3, by omega⟩) -
        vandermondeCol r (lam ⟨6 * i.1 + 2, by omega⟩)
    else 0
  else
    if a = b then vandermondeCol r (lam ⟨6 * i.1 + 4 + (msrBitAt w a i).toNat,
      by have := (msrBitAt w a i).toNat_lt; omega⟩) else 0

/-- Unfolding identity for `msrBlockVec`. -/
theorem msrBlockVec_def {F : Type*} [CommRing F] (w r : ℕ) (lam : Fin (6 * w) → F)
    (p : Fin (3 * w)) (a b : Fin (2 ^ w)) :
    msrBlockVec w r lam p a b =
      let i : Fin w := ⟨p.1 / 3, Nat.div_lt_of_lt_mul p.2⟩
      if p.1 % 3 = 0 then
        if a = b then vandermondeCol r (lam ⟨6 * i.1 + (msrBitAt w a i).toNat,
          by have := (msrBitAt w a i).toNat_lt; omega⟩)
        else if msrBitAt w a i = false ∧ msrBitAt w b i = true ∧
            ∀ j ≠ i, msrBitAt w a j = msrBitAt w b j then
          vandermondeCol r (lam ⟨6 * i.1, by omega⟩) -
            vandermondeCol r (lam ⟨6 * i.1 + 1, by omega⟩)
        else 0
      else if p.1 % 3 = 1 then
        if a = b then vandermondeCol r (lam ⟨6 * i.1 + 2 + (msrBitAt w a i).toNat,
          by have := (msrBitAt w a i).toNat_lt; omega⟩)
        else if msrBitAt w a i = true ∧ msrBitAt w b i = false ∧
            ∀ j ≠ i, msrBitAt w a j = msrBitAt w b j then
          vandermondeCol r (lam ⟨6 * i.1 + 3, by omega⟩) -
            vandermondeCol r (lam ⟨6 * i.1 + 2, by omega⟩)
        else 0
      else
        if a = b then vandermondeCol r (lam ⟨6 * i.1 + 4 + (msrBitAt w a i).toNat,
          by have := (msrBitAt w a i).toNat_lt; omega⟩) else 0 := rfl

@[simp, grind =]
theorem msrBlockVec_apply {F : Type*} [CommRing F] (w r : ℕ) (lam : Fin (6 * w) → F)
    (p : Fin (3 * w)) (a b : Fin (2 ^ w)) (k : Fin r) :
    msrBlockVec w r lam p a b k =
      let i : Fin w := ⟨p.1 / 3, Nat.div_lt_of_lt_mul p.2⟩
      if p.1 % 3 = 0 then
        if a = b then vandermondeCol r (lam ⟨6 * i.1 + (msrBitAt w a i).toNat,
          by have := (msrBitAt w a i).toNat_lt; omega⟩) k
        else if msrBitAt w a i = false ∧ msrBitAt w b i = true ∧
            ∀ j ≠ i, msrBitAt w a j = msrBitAt w b j then
          vandermondeCol r (lam ⟨6 * i.1, by omega⟩) k -
            vandermondeCol r (lam ⟨6 * i.1 + 1, by omega⟩) k
        else 0
      else if p.1 % 3 = 1 then
        if a = b then vandermondeCol r (lam ⟨6 * i.1 + 2 + (msrBitAt w a i).toNat,
          by have := (msrBitAt w a i).toNat_lt; omega⟩) k
        else if msrBitAt w a i = true ∧ msrBitAt w b i = false ∧
            ∀ j ≠ i, msrBitAt w a j = msrBitAt w b j then
          vandermondeCol r (lam ⟨6 * i.1 + 3, by omega⟩) k -
            vandermondeCol r (lam ⟨6 * i.1 + 2, by omega⟩) k
        else 0
      else
        if a = b then vandermondeCol r (lam ⟨6 * i.1 + 4 + (msrBitAt w a i).toNat,
          by have := (msrBitAt w a i).toNat_lt; omega⟩) k else 0 := by
  rw [msrBlockVec_def]; dsimp only; split_ifs <;> simp

/-- Explicit evaluation of `msrBlockVec` at the first node `3 * i` of group `i`. -/
theorem msrBlockVec_three_mul {F : Type*} [CommRing F] (w r : ℕ) (lam : Fin (6 * w) → F)
    (i : Fin w) (a b : Fin (2 ^ w)) :
    msrBlockVec w r lam ⟨3 * i.1, by omega⟩ a b =
      if a = b then vandermondeCol r (lam ⟨6 * i.1 + (msrBitAt w a i).toNat,
        by have := (msrBitAt w a i).toNat_lt; omega⟩)
      else if msrBitAt w a i = false ∧ msrBitAt w b i = true ∧
          ∀ j ≠ i, msrBitAt w a j = msrBitAt w b j then
        vandermondeCol r (lam ⟨6 * i.1, by omega⟩) - vandermondeCol r (lam ⟨6 * i.1 + 1, by omega⟩)
      else 0 := by
  have hdiv : (3 * i.1) / 3 = i.1 := by omega
  have hmod : (3 * i.1) % 3 = 0 := by omega
  rw [msrBlockVec_def]; simp only [hmod, ↓reduceIte, Fin.ext_iff, hdiv]

/-- Explicit evaluation of `msrBlockVec` at the second node `3 * i + 1` of group `i`. -/
theorem msrBlockVec_three_mul_add_one {F : Type*} [CommRing F] (w r : ℕ)
    (lam : Fin (6 * w) → F) (i : Fin w) (a b : Fin (2 ^ w)) :
    msrBlockVec w r lam ⟨3 * i.1 + 1, by omega⟩ a b =
      if a = b then vandermondeCol r (lam ⟨6 * i.1 + 2 + (msrBitAt w a i).toNat,
        by have := (msrBitAt w a i).toNat_lt; omega⟩)
      else if msrBitAt w a i = true ∧ msrBitAt w b i = false ∧
          ∀ j ≠ i, msrBitAt w a j = msrBitAt w b j then
        vandermondeCol r (lam ⟨6 * i.1 + 3, by omega⟩) -
          vandermondeCol r (lam ⟨6 * i.1 + 2, by omega⟩)
      else 0 := by
  have hdiv : (3 * i.1 + 1) / 3 = i.1 := by omega
  have hmod : (3 * i.1 + 1) % 3 = 1 := by omega
  rw [msrBlockVec_def]; simp only [hmod, Nat.one_ne_zero, ↓reduceIte, Fin.ext_iff, hdiv]

/-- Explicit evaluation of `msrBlockVec` at the third node `3 * i + 2` of group `i`. -/
theorem msrBlockVec_three_mul_add_two {F : Type*} [CommRing F] (w r : ℕ)
    (lam : Fin (6 * w) → F) (i : Fin w) (a b : Fin (2 ^ w)) :
    msrBlockVec w r lam ⟨3 * i.1 + 2, by omega⟩ a b =
      if a = b then vandermondeCol r (lam ⟨6 * i.1 + 4 + (msrBitAt w a i).toNat,
        by have := (msrBitAt w a i).toNat_lt; omega⟩) else 0 := by
  have hdiv : (3 * i.1 + 2) / 3 = i.1 := by omega
  have hmod : (3 * i.1 + 2) % 3 = 2 := by omega
  rw [msrBlockVec_def]
  simp only [hmod, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff, Fin.ext_iff, hdiv]

/-- Diagonal value of `msrBlockVec` at node `3 * i`. -/
theorem msrBlockVec_three_mul_self {F : Type*} [CommRing F] (w r : ℕ) (lam : Fin (6 * w) → F)
    (i : Fin w) (a : Fin (2 ^ w)) :
    msrBlockVec w r lam ⟨3 * i.1, by omega⟩ a a =
      vandermondeCol r (lam ⟨6 * i.1 + (msrBitAt w a i).toNat,
        by have := (msrBitAt w a i).toNat_lt; omega⟩) := by
  rw [msrBlockVec_three_mul, ite_eq_left rfl]

/-- Off-diagonal nonzero value of `msrBlockVec` at node `3 * i`. -/
theorem msrBlockVec_three_mul_of_partner {F : Type*} [CommRing F] {w : ℕ} (r : ℕ)
    (lam : Fin (6 * w) → F) {i : Fin w} {a b : Fin (2 ^ w)}
    (ha : msrBitAt w a i = false) (hb : msrBitAt w b i = true)
    (hother : ∀ j ≠ i, msrBitAt w a j = msrBitAt w b j) :
    msrBlockVec w r lam ⟨3 * i.1, by omega⟩ a b =
      vandermondeCol r (lam ⟨6 * i.1, by omega⟩) - vandermondeCol r (lam ⟨6 * i.1 + 1, by omega⟩) :=
  have hne : a ≠ b := fun h ↦ by subst h; simp [ha] at hb
  by rw [msrBlockVec_three_mul, ite_eq_right hne, ite_eq_left ⟨ha, hb, hother⟩]

/-- Diagonal value of `msrBlockVec` at node `3 * i + 1`. -/
theorem msrBlockVec_three_mul_add_one_self {F : Type*} [CommRing F] (w r : ℕ)
    (lam : Fin (6 * w) → F) (i : Fin w) (a : Fin (2 ^ w)) :
    msrBlockVec w r lam ⟨3 * i.1 + 1, by omega⟩ a a =
      vandermondeCol r (lam ⟨6 * i.1 + 2 + (msrBitAt w a i).toNat,
        by have := (msrBitAt w a i).toNat_lt; omega⟩) := by
  rw [msrBlockVec_three_mul_add_one, ite_eq_left rfl]

/-- Off-diagonal nonzero value of `msrBlockVec` at node `3 * i + 1`. -/
theorem msrBlockVec_three_mul_add_one_of_partner {F : Type*} [CommRing F] {w : ℕ} (r : ℕ)
    (lam : Fin (6 * w) → F) {i : Fin w} {a b : Fin (2 ^ w)}
    (ha : msrBitAt w a i = true) (hb : msrBitAt w b i = false)
    (hother : ∀ j ≠ i, msrBitAt w a j = msrBitAt w b j) :
    msrBlockVec w r lam ⟨3 * i.1 + 1, by omega⟩ a b =
      vandermondeCol r (lam ⟨6 * i.1 + 3, by omega⟩) -
        vandermondeCol r (lam ⟨6 * i.1 + 2, by omega⟩) :=
  have hne : a ≠ b := fun h ↦ by subst h; simp [ha] at hb
  by rw [msrBlockVec_three_mul_add_one, ite_eq_right hne, ite_eq_left ⟨ha, hb, hother⟩]

/-- Diagonal value of `msrBlockVec` at node `3 * i + 2`. -/
theorem msrBlockVec_three_mul_add_two_self {F : Type*} [CommRing F] (w r : ℕ)
    (lam : Fin (6 * w) → F) (i : Fin w) (a : Fin (2 ^ w)) :
    msrBlockVec w r lam ⟨3 * i.1 + 2, by omega⟩ a a =
      vandermondeCol r (lam ⟨6 * i.1 + 4 + (msrBitAt w a i).toNat,
        by have := (msrBitAt w a i).toNat_lt; omega⟩) := by
  rw [msrBlockVec_three_mul_add_two, ite_eq_left rfl]

/-- Off-diagonal entries of `msrBlockVec` at node `3 * i + 2` are zero. -/
theorem msrBlockVec_three_mul_add_two_of_ne {F : Type*} [CommRing F] (w r : ℕ)
    (lam : Fin (6 * w) → F) (i : Fin w) {a b : Fin (2 ^ w)} (hab : a ≠ b) :
    msrBlockVec w r lam ⟨3 * i.1 + 2, by omega⟩ a b = 0 := by
  rw [msrBlockVec_three_mul_add_two, ite_eq_right hab]

/-- Characterization of the single-bit partner condition via `msrInsertBitAt`. -/
theorem msrBitAt_partner_iff_exists_msrInsertBitAt {w : ℕ} (i : Fin (w + 1))
    (v₀ v₁ : Bool) (a b : Fin (2 ^ (w + 1))) :
    (msrBitAt (w + 1) a i = v₀ ∧ msrBitAt (w + 1) b i = v₁ ∧
        ∀ j ≠ i, msrBitAt (w + 1) a j = msrBitAt (w + 1) b j) ↔
      ∃ c : Fin (2 ^ w), a = msrInsertBitAt w i v₀ c ∧ b = msrInsertBitAt w i v₁ c := by
  constructor
  · rintro ⟨ha, hb, hother⟩
    refine ⟨msrDropBitAt w i a, (msrInsertBitAt_msrDropBitAt_of_eq ha).symm, ?_⟩
    have hdrop : msrDropBitAt w i a = msrDropBitAt w i b := by
      apply msrBitAt_ext; intro k; rw [msrBitAt_msrDropBitAt, msrBitAt_msrDropBitAt]
      exact hother (i.succAbove k) (Fin.succAbove_ne i k)
    rw [hdrop]; exact (msrInsertBitAt_msrDropBitAt_of_eq hb).symm
  · rintro ⟨c, rfl, rfl⟩
    refine ⟨msrBitAt_msrInsertBitAt_self w i v₀ c, msrBitAt_msrInsertBitAt_self w i v₁ c, ?_⟩
    intro j hj; obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    rw [msrBitAt_msrInsertBitAt_succAbove, msrBitAt_msrInsertBitAt_succAbove]

/-- Characterization of the single-bit partner condition via `Function.update` on `msrBitsEquiv`. -/
theorem msrBitAt_partner_iff_msrBitsEquiv_update {w : ℕ} (i : Fin w)
    (v₀ v₁ : Bool) (a b : Fin (2 ^ w)) :
    (msrBitAt w a i = v₀ ∧ msrBitAt w b i = v₁ ∧
        ∀ j ≠ i, msrBitAt w a j = msrBitAt w b j) ↔
      msrBitAt w a i = v₀ ∧
        b = (msrBitsEquiv w).symm (Function.update (msrBitsEquiv w a) i v₁) := by
  constructor
  · rintro ⟨ha, hb, hother⟩
    refine ⟨ha, msrBitAt_ext fun j ↦ ?_⟩; rw [msrBitAt_msrBitsEquiv_symm]
    by_cases hji : j = i
    · subst hji; simpa using hb
    · simpa [Function.update_of_ne hji, msrBitsEquiv_apply] using (hother j hji).symm
  · rintro ⟨ha, rfl⟩; refine ⟨ha, by simp, fun j hj ↦ by simp [Function.update_of_ne hj]⟩

private lemma msrBitAt_partner_false_true_iff_val_eq_succ {w : ℕ} (i : Fin (w + 1))
    (a b : Fin (2 ^ (w + 1))) :
    (msrBitAt (w + 1) a i = false ∧ msrBitAt (w + 1) b i = true ∧
        ∀ j ≠ i, msrBitAt (w + 1) a j = msrBitAt (w + 1) b j) ↔
      msrBitAt (w + 1) a i = false ∧ b.1 = a.1 + 2 ^ i.1 := by
  rw [msrBitAt_partner_iff_exists_msrInsertBitAt]
  constructor
  · rintro ⟨c, rfl, rfl⟩
    refine ⟨msrBitAt_msrInsertBitAt_self w i false c, ?_⟩
    simpa using val_msrInsertBitAt_eq_false_add w i true c
  · rintro ⟨ha, hval⟩
    refine ⟨msrDropBitAt w i a, (msrInsertBitAt_msrDropBitAt_of_eq ha).symm, ?_⟩
    apply Fin.ext
    have ha_eq : a = msrInsertBitAt w i false (msrDropBitAt w i a) :=
      (msrInsertBitAt_msrDropBitAt_of_eq ha).symm
    have h1 := val_msrInsertBitAt_eq_false_add w i true (msrDropBitAt w i a)
    rw [← ha_eq] at h1; simpa [hval] using h1.symm

/-- Numeric characterization of the `(false, true)` partner condition: `b = a + 2 ^ i`. -/
theorem msrBitAt_partner_false_true_iff_val_eq {w : ℕ} (i : Fin w) (a b : Fin (2 ^ w)) :
    (msrBitAt w a i = false ∧ msrBitAt w b i = true ∧
        ∀ j ≠ i, msrBitAt w a j = msrBitAt w b j) ↔
      msrBitAt w a i = false ∧ b.1 = a.1 + 2 ^ i.1 := by
  obtain ⟨w', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos i).ne'
  exact msrBitAt_partner_false_true_iff_val_eq_succ i a b

/-- Numeric characterization of the `(true, false)` partner condition: `b + 2 ^ i = a`. -/
theorem msrBitAt_partner_true_false_iff_val_eq {w : ℕ} (i : Fin w) (a b : Fin (2 ^ w)) :
    (msrBitAt w a i = true ∧ msrBitAt w b i = false ∧
        ∀ j ≠ i, msrBitAt w a j = msrBitAt w b j) ↔
      msrBitAt w a i = true ∧ b.1 + 2 ^ i.1 = a.1 := by
  have hsym : (msrBitAt w a i = true ∧ msrBitAt w b i = false ∧
        ∀ j ≠ i, msrBitAt w a j = msrBitAt w b j) ↔
      (msrBitAt w b i = false ∧ msrBitAt w a i = true ∧
        ∀ j ≠ i, msrBitAt w b j = msrBitAt w a j) :=
    ⟨fun ⟨ha, hb, ho⟩ ↦ ⟨hb, ha, fun j hj ↦ (ho j hj).symm⟩,
     fun ⟨hb, ha, ho⟩ ↦ ⟨ha, hb, fun j hj ↦ (ho j hj).symm⟩⟩
  rw [hsym, msrBitAt_partner_false_true_iff_val_eq]
  constructor
  · rintro ⟨hb, hval⟩
    obtain ⟨w', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos i).ne'
    exact ⟨((msrBitAt_partner_false_true_iff_val_eq_succ i b a).mpr ⟨hb, hval⟩).2.1, hval.symm⟩
  · rintro ⟨ha, hval⟩
    obtain ⟨w', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos i).ne'
    let c := msrDropBitAt w' i a
    have ha_eq : a = msrInsertBitAt w' i true c := (msrInsertBitAt_msrDropBitAt_of_eq ha).symm
    have hval' := val_msrInsertBitAt_eq_false_add w' i true c
    rw [← ha_eq] at hval'; simp only [Bool.toNat_true, one_mul] at hval'
    have hb_eq : b = msrInsertBitAt w' i false c := Fin.ext (by omega)
    exact ⟨by rw [hb_eq, msrBitAt_msrInsertBitAt_self], hval.symm⟩

/-- Full parity-check matrix `H` assembling all block vectors `msrBlockVec w r lam p a b k`. -/
def msrParityMatrix {F : Type*} [CommRing F] (w r : ℕ) (lam : Fin (6 * w) → F) :
    Matrix (Fin (2 ^ w) × Fin r) (Fin (3 * w) × Fin (2 ^ w)) F :=
  Matrix.of fun (a, k) (p, b) ↦ msrBlockVec w r lam p a b k

/-- Unfolding identity for `msrParityMatrix`. -/
theorem msrParityMatrix_def {F : Type*} [CommRing F] (w r : ℕ) (lam : Fin (6 * w) → F) :
    msrParityMatrix w r lam = Matrix.of fun (a, k) (p, b) ↦ msrBlockVec w r lam p a b k := rfl

@[simp, grind =]
theorem msrParityMatrix_apply {F : Type*} [CommRing F] (w r : ℕ) (lam : Fin (6 * w) → F)
    (row : Fin (2 ^ w) × Fin r) (col : Fin (3 * w) × Fin (2 ^ w)) :
    msrParityMatrix w r lam row col = msrBlockVec w r lam col.1 row.1 col.2 row.2 := rfl

/-- The `(3 * w, 3 * w - r)` MSR linear array code over `F` with subpacketization `2 ^ w`
checked by `msrParityMatrix w r lam`. -/
def msrCode {F : Type*} [Field F] (w r : ℕ) (lam : Fin (6 * w) → F) :
    LinearArrayCode F (Fin (3 * w)) (Fin (2 ^ w)) := arrayCheckedBy (msrParityMatrix w r lam)

/-- Unfolding identity for `msrCode`. -/
theorem msrCode_def {F : Type*} [Field F] (w r : ℕ) (lam : Fin (6 * w) → F) :
    msrCode w r lam = arrayCheckedBy (msrParityMatrix w r lam) := rfl

@[simp, grind =]
theorem mem_msrCode_iff {F : Type*} [Field F] {w r : ℕ} {lam : Fin (6 * w) → F}
    {c : Fin (3 * w) → (Fin (2 ^ w) → F)} :
    c ∈ msrCode w r lam ↔
      ∀ a : Fin (2 ^ w),
        ∑ p : Fin (3 * w), ∑ b : Fin (2 ^ w), c p b • msrBlockVec w r lam p a b = 0 := by
  rw [msrCode_def, mem_arrayCheckedBy_iff]
  constructor
  · intro h a; ext k
    have hk := congrFun h (a, k)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, msrParityMatrix_apply,
      arrayFlattenLinearEquiv_apply, Pi.zero_apply] at hk
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hk
  · intro h; ext ⟨a, k⟩
    have hk := congrFun (h a) k
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, msrParityMatrix_apply,
      arrayFlattenLinearEquiv_apply, Pi.zero_apply]
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hk

/-- Length-`n` MSR array code when `hn : 3 ∣ n`, reindexing `msrCode (n / 3) r` to `Fin n`. -/
noncomputable def msrCodeN {F : Type*} [Field F] {n : ℕ} (hn : 3 ∣ n) (r : ℕ)
    (lam : Fin (2 * n) → F) : LinearArrayCode F (Fin n) (Fin (2 ^ (n / 3))) :=
  arrayReindex (msrCode (n / 3) r (lam ∘ finCongr (by have := Nat.mul_div_cancel' hn; omega)))
    (finCongr (Nat.mul_div_cancel' hn).symm)

/-- Unfolding identity for `msrCodeN`. -/
theorem msrCodeN_def {F : Type*} [Field F] {n : ℕ} (hn : 3 ∣ n) (r : ℕ)
    (lam : Fin (2 * n) → F) :
    msrCodeN hn r lam =
      arrayReindex (msrCode (n / 3) r (lam ∘ finCongr (by have := Nat.mul_div_cancel' hn; omega)))
        (finCongr (Nat.mul_div_cancel' hn).symm) := rfl

@[simp, grind =]
theorem mem_msrCodeN_iff {F : Type*} [Field F] {n : ℕ} (hn : 3 ∣ n) (r : ℕ)
    (lam : Fin (2 * n) → F) {c : Fin n → (Fin (2 ^ (n / 3)) → F)} :
    c ∈ msrCodeN hn r lam ↔
      ∀ a : Fin (2 ^ (n / 3)),
        ∑ p : Fin n, ∑ b : Fin (2 ^ (n / 3)),
          c p b • msrBlockVec (n / 3) r
            (lam ∘ finCongr (by have := Nat.mul_div_cancel' hn; omega))
            (finCongr (Nat.mul_div_cancel' hn).symm p) a b = 0 := by
  let e : Fin n ≃ Fin (3 * (n / 3)) := finCongr (Nat.mul_div_cancel' hn).symm
  rw [msrCodeN_def, mem_arrayReindex]
  constructor
  · rintro ⟨c₀, hc₀, hce⟩ a; rw [← (mem_msrCode_iff.mp hc₀) a]
    exact Fintype.sum_equiv e
      (fun p ↦ ∑ b : Fin (2 ^ (n / 3)), c p b • msrBlockVec (n / 3) r _ (e p) a b)
      (fun p' ↦ ∑ b : Fin (2 ^ (n / 3)), c₀ p' b • msrBlockVec (n / 3) r _ p' a b)
      fun p ↦ by rw [hce p]
  · intro hc
    refine ⟨fun p' ↦ c (e.symm p'), mem_msrCode_iff.mpr fun a ↦ ?_,
      fun j ↦ congrArg c (e.symm_apply_apply j)⟩
    rw [← hc a]
    exact Fintype.sum_equiv e.symm
      (fun p' ↦ ∑ b : Fin (2 ^ (n / 3)), c (e.symm p') b • msrBlockVec (n / 3) r _ p' a b)
      (fun p ↦ ∑ b : Fin (2 ^ (n / 3)), c p b • msrBlockVec (n / 3) r _ (e p) a b)
      fun p' ↦ by rw [e.apply_symm_apply]

end BlockVectorsAndCodes

/-! ### Prefix splitting and block decomposition (`\eqref{eq:a2u}`) -/

section PrefixSplitting

private lemma two_pow_sub_mul_two_pow {v w : ℕ} (hvw : v ≤ w) :
    2 ^ (w - v) * 2 ^ v = 2 ^ w := by rw [← pow_add, Nat.sub_add_cancel hvw]

/-- Splitting `Fin (2 ^ w)` for `v ≤ w` into high `w - v` bits `a / 2 ^ v` and low `v` bits
`a % 2 ^ v`. -/
def msrLowHighEquiv (v w : ℕ) (hvw : v ≤ w) :
    Fin (2 ^ w) ≃ Fin (2 ^ (w - v)) × Fin (2 ^ v) where
  toFun a :=
    (⟨a.1 / 2 ^ v, Nat.div_lt_of_lt_mul (by rw [mul_comm, two_pow_sub_mul_two_pow hvw]; exact a.2)⟩,
     ⟨a.1 % 2 ^ v, Nat.mod_lt a.1 (Nat.two_pow_pos v)⟩)
  invFun p := ⟨p.1.1 * 2 ^ v + p.2.1, by
    have hmul : (p.1.1 + 1) * 2 ^ v ≤ 2 ^ w := by
      simpa [two_pow_sub_mul_two_pow hvw] using Nat.mul_le_mul_right (2 ^ v) p.1.2
    nlinarith [p.2.2]⟩
  left_inv a := Fin.ext (by simpa [mul_comm] using Nat.div_add_mod' a.1 (2 ^ v))
  right_inv p := by
    ext
    · dsimp; rw [mul_comm, Nat.mul_add_div (Nat.two_pow_pos v), Nat.div_eq_of_lt p.2.2, add_zero]
    · dsimp; rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.2]

/-- Unfolding identity for `msrLowHighEquiv`. -/
theorem msrLowHighEquiv_def (v w : ℕ) (hvw : v ≤ w) :
    msrLowHighEquiv v w hvw =
      { toFun := fun a ↦
          (⟨a.1 / 2 ^ v, Nat.div_lt_of_lt_mul
            (by rw [mul_comm, two_pow_sub_mul_two_pow hvw]; exact a.2)⟩,
           ⟨a.1 % 2 ^ v, Nat.mod_lt a.1 (Nat.two_pow_pos v)⟩)
        invFun := (msrLowHighEquiv v w hvw).invFun, left_inv := (msrLowHighEquiv v w hvw).left_inv
        right_inv := (msrLowHighEquiv v w hvw).right_inv } := rfl

@[simp, grind =]
theorem msrLowHighEquiv_apply (v w : ℕ) (hvw : v ≤ w) (a : Fin (2 ^ w)) :
    msrLowHighEquiv v w hvw a =
      (⟨a.1 / 2 ^ v, Nat.div_lt_of_lt_mul (by
        rw [mul_comm, two_pow_sub_mul_two_pow hvw]; exact a.2)⟩,
       ⟨a.1 % 2 ^ v, Nat.mod_lt a.1 (Nat.two_pow_pos v)⟩) := rfl

@[simp, grind =]
theorem msrLowHighEquiv_symm_apply (v w : ℕ) (hvw : v ≤ w)
    (p : Fin (2 ^ (w - v)) × Fin (2 ^ v)) :
    ((msrLowHighEquiv v w hvw).symm p).1 = p.1.1 * 2 ^ v + p.2.1 := rfl

/-- Bits at positions `i < v` of `(msrLowHighEquiv v w hvw).symm (q, a')` come from `a'`. -/
theorem msrBitAt_msrLowHighEquiv_symm_of_lt {v w : ℕ} (hvw : v ≤ w)
    (q : Fin (2 ^ (w - v))) (a' : Fin (2 ^ v)) {i : Fin w} (hi : i.1 < v) :
    msrBitAt w ((msrLowHighEquiv v w hvw).symm (q, a')) i = msrBitAt v a' ⟨i.1, hi⟩ := by
  have hmod : a'.1 = ((msrLowHighEquiv v w hvw).symm (q, a')).1 % 2 ^ v :=
    (congrArg (fun p ↦ p.2.1) ((msrLowHighEquiv v w hvw).apply_symm_apply (q, a'))).symm
  rw [msrBitAt_def, msrBitAt_def, hmod, Nat.testBit_mod_two_pow]; simp [hi]

/-- Bits at positions `v ≤ i` of `(msrLowHighEquiv v w hvw).symm (q, a')` come from `q`. -/
theorem msrBitAt_msrLowHighEquiv_symm_of_ge {v w : ℕ} (hvw : v ≤ w)
    (q : Fin (2 ^ (w - v))) (a' : Fin (2 ^ v)) {i : Fin w} (hi : v ≤ i.1) :
    msrBitAt w ((msrLowHighEquiv v w hvw).symm (q, a')) i =
      msrBitAt (w - v) q ⟨i.1 - v, by omega⟩ := by
  have hdiv : q.1 = ((msrLowHighEquiv v w hvw).symm (q, a')).1 / 2 ^ v :=
    (congrArg (fun p ↦ p.1.1) ((msrLowHighEquiv v w hvw).apply_symm_apply (q, a'))).symm
  rw [msrBitAt_def, msrBitAt_def, hdiv, Nat.testBit_div_two_pow, Nat.sub_add_cancel hi]

/-- High-part bits of `msrLowHighEquiv v w hvw a` shift indices by `v`. -/
theorem msrBitAt_msrLowHighEquiv_fst {v w : ℕ} (hvw : v ≤ w) (a : Fin (2 ^ w))
    (j : Fin (w - v)) :
    msrBitAt (w - v) (msrLowHighEquiv v w hvw a).1 j =
      msrBitAt w a ⟨j.1 + v, by have := j.2; omega⟩ := by
  have h := msrBitAt_msrLowHighEquiv_symm_of_ge hvw (msrLowHighEquiv v w hvw a).1
    (msrLowHighEquiv v w hvw a).2 (i := ⟨j.1 + v, by have := j.2; omega⟩) (by dsimp; omega)
  rw [(msrLowHighEquiv v w hvw).symm_apply_apply a] at h
  have hsub : (⟨(j.1 + v) - v, by have := j.2; omega⟩ : Fin (w - v)) = j :=
    Fin.ext (Nat.add_sub_cancel j.1 v)
  rw [hsub] at h; exact h.symm

/-- Low-part bits of `msrLowHighEquiv v w hvw a` agree with the first `v` bits of `a`. -/
theorem msrBitAt_msrLowHighEquiv_snd {v w : ℕ} (hvw : v ≤ w) (a : Fin (2 ^ w))
    (j : Fin v) :
    msrBitAt v (msrLowHighEquiv v w hvw a).2 j = msrBitAt w a ⟨j.1, by omega⟩ := by
  have h := msrBitAt_msrLowHighEquiv_symm_of_lt hvw (msrLowHighEquiv v w hvw a).1
    (msrLowHighEquiv v w hvw a).2 (i := ⟨j.1, by omega⟩) j.2
  rw [(msrLowHighEquiv v w hvw).symm_apply_apply a] at h; exact h.symm

/-- Prefix block decomposition (`A_p^{(2^v)}`): for any node `p : Fin (3 * v)` with `v ≤ w`,
`msrBlockVec w r lam` in the `msrLowHighEquiv v w hvw` basis is block-diagonal in `q₁, q₂` with
diagonal blocks `msrBlockVec v r`. -/
theorem msrBlockVec_msrLowHighEquiv_symm {F : Type*} [CommRing F] {v w : ℕ} (hvw : v ≤ w)
    (r : ℕ) (lam : Fin (6 * w) → F) (p : Fin (3 * v)) (q₁ q₂ : Fin (2 ^ (w - v)))
    (a' b' : Fin (2 ^ v)) :
    msrBlockVec w r lam ⟨p.1, by omega⟩ ((msrLowHighEquiv v w hvw).symm (q₁, a'))
        ((msrLowHighEquiv v w hvw).symm (q₂, b')) =
      if q₁ = q₂ then msrBlockVec v r (fun j ↦ lam ⟨j.1, by omega⟩) p a' b' else 0 := by
  by_cases hq : q₁ = q₂
  · subst hq
    rw [ite_eq_left rfl, msrBlockVec_def, msrBlockVec_def]; dsimp only
    have hxy : ((msrLowHighEquiv v w hvw).symm (q₁, a') =
        (msrLowHighEquiv v w hvw).symm (q₁, b')) ↔ (a' = b') := by simp
    have hxw : msrBitAt w ((msrLowHighEquiv v w hvw).symm (q₁, a'))
        ⟨p.1 / 3, lt_of_lt_of_le (Nat.div_lt_of_lt_mul p.2) hvw⟩ =
        msrBitAt v a' ⟨p.1 / 3, Nat.div_lt_of_lt_mul p.2⟩ :=
      msrBitAt_msrLowHighEquiv_symm_of_lt hvw q₁ a' (Nat.div_lt_of_lt_mul p.2)
    have hyw : msrBitAt w ((msrLowHighEquiv v w hvw).symm (q₁, b'))
        ⟨p.1 / 3, lt_of_lt_of_le (Nat.div_lt_of_lt_mul p.2) hvw⟩ =
        msrBitAt v b' ⟨p.1 / 3, Nat.div_lt_of_lt_mul p.2⟩ :=
      msrBitAt_msrLowHighEquiv_symm_of_lt hvw q₁ b' (Nat.div_lt_of_lt_mul p.2)
    have hother :
        (∀ j ≠ (⟨p.1 / 3, lt_of_lt_of_le (Nat.div_lt_of_lt_mul p.2) hvw⟩ : Fin w),
          msrBitAt w ((msrLowHighEquiv v w hvw).symm (q₁, a')) j =
            msrBitAt w ((msrLowHighEquiv v w hvw).symm (q₁, b')) j) ↔
        (∀ j ≠ (⟨p.1 / 3, Nat.div_lt_of_lt_mul p.2⟩ : Fin v),
          msrBitAt v a' j = msrBitAt v b' j) := by
      constructor
      · intro h j hj
        have hj' := h ⟨j.1, lt_of_lt_of_le j.2 hvw⟩ fun heq ↦
          hj (Fin.ext (congrArg (Fin.val (n := w)) heq))
        rwa [msrBitAt_msrLowHighEquiv_symm_of_lt hvw q₁ a' j.2,
          msrBitAt_msrLowHighEquiv_symm_of_lt hvw q₁ b' j.2] at hj'
      · intro h j hj
        by_cases hjv : j.1 < v
        · rw [msrBitAt_msrLowHighEquiv_symm_of_lt hvw q₁ a' hjv,
            msrBitAt_msrLowHighEquiv_symm_of_lt hvw q₁ b' hjv]
          exact h ⟨j.1, hjv⟩ fun heq ↦ hj (Fin.ext (congrArg (Fin.val (n := v)) heq))
        · have hge : v ≤ j.1 := not_lt.mp hjv
          rw [msrBitAt_msrLowHighEquiv_symm_of_ge hvw q₁ a' hge,
            msrBitAt_msrLowHighEquiv_symm_of_ge hvw q₁ b' hge]
    simp_rw [hxy, hxw, hyw, hother]
  · rw [ite_eq_right hq, msrBlockVec_def]; dsimp only
    have hxy_ne : (msrLowHighEquiv v w hvw).symm (q₁, a') ≠
        (msrLowHighEquiv v w hvw).symm (q₂, b') := fun h ↦
      hq (congrArg Prod.fst ((msrLowHighEquiv v w hvw).symm.injective h))
    have hnot_other : ¬ (∀ j ≠ (⟨p.1 / 3, lt_of_lt_of_le (Nat.div_lt_of_lt_mul p.2) hvw⟩ : Fin w),
        msrBitAt w ((msrLowHighEquiv v w hvw).symm (q₁, a')) j =
          msrBitAt w ((msrLowHighEquiv v w hvw).symm (q₂, b')) j) := by
      intro h; apply hq; apply msrBitAt_ext; intro k
      have hk := k.2
      have hj_ne : (⟨k.1 + v, by omega⟩ : Fin w) ≠
          ⟨p.1 / 3, lt_of_lt_of_le (Nat.div_lt_of_lt_mul p.2) hvw⟩ := fun heq ↦ by
        have hval := congrArg (Fin.val (n := w)) heq
        have hiw := Nat.div_lt_of_lt_mul p.2
        dsimp at hval; omega
      have hj_eq := h ⟨k.1 + v, by omega⟩ hj_ne
      rw [msrBitAt_msrLowHighEquiv_symm_of_ge hvw q₁ a' (i := ⟨k.1 + v, by omega⟩)
          (by dsimp; omega),
        msrBitAt_msrLowHighEquiv_symm_of_ge hvw q₂ b' (i := ⟨k.1 + v, by omega⟩)
          (by dsimp; omega)] at hj_eq
      simpa using hj_eq
    simp_rw [hxy_ne, hnot_other]; simp

/-- Equivalence between `msrLowHighEquiv v (v + 1)` and `msrMsbSplitEquiv v` on inverse images. -/
theorem msrLowHighEquiv_succ_symm_eq_msrMsbSplitEquiv (v : ℕ) (b : Bool) (a' : Fin (2 ^ v)) :
    (msrLowHighEquiv v (v + 1) (Nat.le_succ v)).symm
        (⟨b.toNat, Nat.lt_of_lt_of_eq b.toNat_lt
          (by rw [show v + 1 - v = 1 by omega, pow_one])⟩, a') =
      (msrMsbSplitEquiv v).symm (a', b) := by
  apply Fin.ext; rw [msrLowHighEquiv_symm_apply, msrMsbSplitEquiv_symm_apply]; exact add_comm _ _

/-- Forward coordinate relation between `msrLowHighEquiv v (v + 1)` and `msrMsbSplitEquiv v`. -/
theorem msrLowHighEquiv_succ_apply (v : ℕ) (x : Fin (2 ^ (v + 1))) :
    (msrLowHighEquiv v (v + 1) (Nat.le_succ v) x).2 = (msrMsbSplitEquiv v x).1 ∧
      (msrLowHighEquiv v (v + 1) (Nat.le_succ v) x).1.1 = (msrMsbSplitEquiv v x).2.toNat := by
  have hx : x = (msrMsbSplitEquiv v).symm (msrMsbSplitEquiv v x) :=
    ((msrMsbSplitEquiv v).symm_apply_apply x).symm
  have hsym := msrLowHighEquiv_succ_symm_eq_msrMsbSplitEquiv v
    (msrMsbSplitEquiv v x).2 (msrMsbSplitEquiv v x).1
  rw [Prod.mk.eta, ← hx] at hsym
  have happ := congrArg (msrLowHighEquiv v (v + 1) (Nat.le_succ v)) hsym.symm
  rw [(msrLowHighEquiv v (v + 1) (Nat.le_succ v)).apply_symm_apply] at happ
  rw [happ]; exact ⟨rfl, rfl⟩

/-- Prefix decomposition for `v = (v + 1) - 1` expressed directly via `msrMsbSplitEquiv`. -/
theorem msrBlockVec_succ_msrMsbSplitEquiv {F : Type*} [CommRing F] (v r : ℕ)
    (lam : Fin (6 * (v + 1)) → F) (p : Fin (3 * v)) (b₁ b₂ : Bool) (a' b' : Fin (2 ^ v)) :
    msrBlockVec (v + 1) r lam ⟨p.1, by omega⟩ ((msrMsbSplitEquiv v).symm (a', b₁))
        ((msrMsbSplitEquiv v).symm (b', b₂)) =
      if b₁ = b₂ then msrBlockVec v r (fun j ↦ lam ⟨j.1, by omega⟩) p a' b' else 0 := by
  have h1 : b₁.toNat < 2 ^ (v + 1 - v) :=
    Nat.lt_of_lt_of_eq b₁.toNat_lt (by rw [show v + 1 - v = 1 by omega, pow_one])
  have h2 : b₂.toNat < 2 ^ (v + 1 - v) :=
    Nat.lt_of_lt_of_eq b₂.toNat_lt (by rw [show v + 1 - v = 1 by omega, pow_one])
  rw [← msrLowHighEquiv_succ_symm_eq_msrMsbSplitEquiv v b₁ a',
    ← msrLowHighEquiv_succ_symm_eq_msrMsbSplitEquiv v b₂ b',
    msrBlockVec_msrLowHighEquiv_symm (Nat.le_succ v)]
  have hb : (⟨b₁.toNat, h1⟩ : Fin (2 ^ (v + 1 - v))) = ⟨b₂.toNat, h2⟩ ↔ b₁ = b₂ := by
    cases b₁ <;> cases b₂ <;> simp
  simp [hb]

/-- Relation between `msrLowHighEquiv (w - 1) w` and `msrMsbSplitEquiv (w - 1)` when `1 ≤ w`. -/
theorem msrLowHighEquiv_sub_one_symm_eq_msrMsbSplitEquiv {w : ℕ} (hw : 1 ≤ w)
    (q : Fin (2 ^ (w - (w - 1)))) (a' : Fin (2 ^ (w - 1))) :
    (msrLowHighEquiv (w - 1) w (Nat.sub_le w 1)).symm (q, a') =
      finCongr (show 2 ^ ((w - 1) + 1) = 2 ^ w by congr 1; omega)
        ((msrMsbSplitEquiv (w - 1)).symm (a', decide (q.1 = 1))) := by
  apply Fin.ext
  rw [msrLowHighEquiv_symm_apply, finCongr_apply, Fin.val_cast, msrMsbSplitEquiv_symm_apply]
  have hpow : 2 ^ (w - (w - 1)) = 2 := by rw [show w - (w - 1) = 1 by omega, pow_one]
  have hq : q.1 < 2 := Nat.lt_of_lt_of_eq q.2 hpow
  have h01 : q.1 = 0 ∨ q.1 = 1 := by omega
  rcases h01 with h0 | h1
  · simp [h0, add_comm]
  · simp [h1, add_comm]

end PrefixSplitting

/-! ### Hybrid parity-check matrix and code (`Section \ref{repair}` unified system) -/

section HybridCode

/-- Unified parity-check matrix combining `3 * w` MSR nodes (`lam`) with `s` scalar-diagonal
nodes having Vandermonde points `μ t` and scalar multipliers `coeff t`. -/
def hybridParityMatrix {F : Type*} [CommRing F] (w h s : ℕ) (lam : Fin (6 * w) → F)
    (μ coeff : Fin s → F) :
    Matrix (Fin (2 ^ w) × Fin h) ((Fin (3 * w) ⊕ Fin s) × Fin (2 ^ w)) F :=
  Matrix.of fun (a, k) (q, b) ↦ match q with
    | Sum.inl p => msrBlockVec w h lam p a b k
    | Sum.inr t => if a = b then coeff t * vandermondeCol h (μ t) k else 0

/-- Unfolding identity for `hybridParityMatrix`. -/
theorem hybridParityMatrix_def {F : Type*} [CommRing F] (w h s : ℕ) (lam : Fin (6 * w) → F)
    (μ coeff : Fin s → F) :
    hybridParityMatrix w h s lam μ coeff = Matrix.of fun (a, k) (q, b) ↦ match q with
      | Sum.inl p => msrBlockVec w h lam p a b k
      | Sum.inr t => if a = b then coeff t * vandermondeCol h (μ t) k else 0 := rfl

@[simp, grind =]
theorem hybridParityMatrix_apply_inl {F : Type*} [CommRing F] (w h s : ℕ)
    (lam : Fin (6 * w) → F) (μ coeff : Fin s → F) (row : Fin (2 ^ w) × Fin h)
    (p : Fin (3 * w)) (b : Fin (2 ^ w)) :
    hybridParityMatrix w h s lam μ coeff row (Sum.inl p, b) =
      msrBlockVec w h lam p row.1 b row.2 := rfl

@[simp, grind =]
theorem hybridParityMatrix_apply_inr {F : Type*} [CommRing F] (w h s : ℕ)
    (lam : Fin (6 * w) → F) (μ coeff : Fin s → F) (row : Fin (2 ^ w) × Fin h)
    (t : Fin s) (b : Fin (2 ^ w)) :
    hybridParityMatrix w h s lam μ coeff row (Sum.inr t, b) =
      if row.1 = b then coeff t * vandermondeCol h (μ t) row.2 else 0 := rfl

/-- Linear array code checked by `hybridParityMatrix w h s lam μ coeff`. -/
def hybridCode {F : Type*} [Field F] (w h s : ℕ) (lam : Fin (6 * w) → F)
    (μ coeff : Fin s → F) : LinearArrayCode F (Fin (3 * w) ⊕ Fin s) (Fin (2 ^ w)) :=
  arrayCheckedBy (hybridParityMatrix w h s lam μ coeff)

/-- Unfolding identity for `hybridCode`. -/
theorem hybridCode_def {F : Type*} [Field F] (w h s : ℕ) (lam : Fin (6 * w) → F)
    (μ coeff : Fin s → F) :
    hybridCode w h s lam μ coeff = arrayCheckedBy (hybridParityMatrix w h s lam μ coeff) := rfl

@[simp, grind =]
theorem mem_hybridCode_iff {F : Type*} [Field F] {w h s : ℕ} {lam : Fin (6 * w) → F}
    {μ coeff : Fin s → F} {c : Fin (3 * w) ⊕ Fin s → (Fin (2 ^ w) → F)} :
    c ∈ hybridCode w h s lam μ coeff ↔
      ∀ a : Fin (2 ^ w),
        (∑ p : Fin (3 * w), ∑ b : Fin (2 ^ w),
            c (Sum.inl p) b • msrBlockVec w h lam p a b) +
          ∑ t : Fin s, (coeff t * c (Sum.inr t) a) • vandermondeCol h (μ t) = 0 := by
  rw [hybridCode_def, mem_arrayCheckedBy_iff]
  have hsum : ∀ (a : Fin (2 ^ w)) (k : Fin h),
      (hybridParityMatrix w h s lam μ coeff *ᵥ
          arrayFlattenLinearEquiv F (Fin (3 * w) ⊕ Fin s) (Fin (2 ^ w)) c) (a, k) =
        ((∑ p : Fin (3 * w), ∑ b : Fin (2 ^ w),
            c (Sum.inl p) b • msrBlockVec w h lam p a b) +
          ∑ t : Fin s, (coeff t * c (Sum.inr t) a) • vandermondeCol h (μ t)) k := by
    intro a k
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type,
      hybridParityMatrix_apply_inl, hybridParityMatrix_apply_inr,
      arrayFlattenLinearEquiv_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    congr 1
    · refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
    · refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Finset.sum_eq_single a]
      · simp only [↓reduceIte]; ring
      · intro b _ hba; simp [hba.symm]
      · intro ha; exact absurd (Finset.mem_univ a) ha
  constructor
  · intro hc a; ext k; have hk := congrFun hc (a, k); rwa [hsum a k] at hk
  · intro hc; ext ⟨a, k⟩; rw [hsum a k]; exact congrFun (hc a) k

/-- The pure MSR code `msrCode w r lam` coincides with the `s = 0` specialization of `hybridCode`
reindexed along `(Equiv.sumEmpty (Fin (3 * w)) (Fin 0)).symm`. -/
theorem msrCode_eq_arrayReindex_hybridCode {F : Type*} [Field F] (w r : ℕ)
    (lam : Fin (6 * w) → F) :
    msrCode w r lam =
      arrayReindex (hybridCode w r 0 lam Fin.elim0 Fin.elim0)
        (Equiv.sumEmpty (Fin (3 * w)) (Fin 0)).symm := by
  ext c; rw [mem_msrCode_iff, mem_arrayReindex]
  constructor
  · intro hc
    refine ⟨fun q ↦ match q with | Sum.inl p => c p | Sum.inr t => t.elim0, ?_, fun _ ↦ rfl⟩
    rw [mem_hybridCode_iff]; intro a; simpa using hc a
  · rintro ⟨c', hc', hce⟩ a
    have h0 := (mem_hybridCode_iff.mp hc') a
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h0
    have hce' : ∀ p, c' (Sum.inl p) = c p := fun p ↦ hce p
    simp_rw [← hce']; exact h0

end HybridCode

end Papers.arxiv_2208_04159
