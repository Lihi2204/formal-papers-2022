module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvin Y. Sukmadji, Umberto Martínez-Peñas,
   Frank R. Kschischang, "Zipper Codes", arXiv:2203.10120 (v2),
   https://arxiv.org/abs/2203.10120, DOI: https://doi.org/10.1109/JLT.2022.3193635. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.BinaryHamming
public import Papers.arxiv_2203_10120.Basic
public import TauCeti.InformationTheory.Coding.Reindex

import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# Staircase and Tightly Braided Block Zipper Codes

This module formalizes Subsections 3.1–3.2 of Sukmadji, Martínez-Peñas, and Kschischang
(`arXiv:2203.10120v2`) on canonical `ZipperCode`, `TauCeti.LinearCode`, and `Matrix` carriers:

1. **Staircase codes (`staircaseCode`)**: period-$m$ zipper codes of block length $2m$ with
   virtual positions $\{0, \ldots, m-1\}$ and transposition interleaver
   $\phi(mi + r, j) = (m(i - 1) + j, m + r)$. We prove $m$-periodicity, strict causality,
   bijectivity, scattering, asymptotic rate $k/m - 1$, and the equivalence between valid zipper
   codewords and sequences of $m \times m$ binary matrices $(S_i)_{i \in \mathbb{N}}$ with
   $S_0 = 0$ whose adjacent blocks $[S_i^T \mid S_{i+1}]$ have all rows in the constituent code
   $\mathcal{C}$.
2. **Tightly braided block codes (`tightlyBraidedBlockCode`)**: period-$2$ zipper codes over a
   systematic $(7, 4, 3)_2$ binary Hamming constituent code (`hamming743Code`), alternating
   between $3$ and $4$ virtual positions per row. We prove $2$-periodicity, strict causality,
   bijectivity, scattering, and asymptotic code rate $1/7$.

## Main declarations

- `Papers.arxiv_2203_10120.staircaseCode`, `Papers.arxiv_2203_10120.IsStaircaseMatrixSeq`,
  `Papers.arxiv_2203_10120.staircaseCodewordEquiv`,
  `Papers.arxiv_2203_10120.isZipperCodeword_staircaseCode_iff`,
  `Papers.arxiv_2203_10120.isPeriodicInterleaver_staircaseCode`,
  `Papers.arxiv_2203_10120.isStrictlyCausal_staircaseCode`,
  `Papers.arxiv_2203_10120.isBijectiveInterleaver_staircaseCode`,
  `Papers.arxiv_2203_10120.isScattering_staircaseCode`,
  `Papers.arxiv_2203_10120.tendsto_windowRate_staircaseCode`.
- `Papers.arxiv_2203_10120.hamming743Equiv`, `Papers.arxiv_2203_10120.hamming743Code`,
  `Papers.arxiv_2203_10120.finrank_hamming743Code`,
  `Papers.arxiv_2203_10120.hammingMinDist_hamming743Code`,
  `Papers.arxiv_2203_10120.isInformationSet_hamming743Code`,
  `Papers.arxiv_2203_10120.tightlyBraidedBlockCode`,
  `Papers.arxiv_2203_10120.isPeriodicInterleaver_tightlyBraidedBlockCode`,
  `Papers.arxiv_2203_10120.isStrictlyCausal_tightlyBraidedBlockCode`,
  `Papers.arxiv_2203_10120.isBijectiveInterleaver_tightlyBraidedBlockCode`,
  `Papers.arxiv_2203_10120.isScattering_tightlyBraidedBlockCode`,
  `Papers.arxiv_2203_10120.tendsto_windowRate_tightlyBraidedBlockCode`.

## Source correspondence

- `main.tex` (, lines 429–508):
  - Section 3.1 & Fig. 2: `staircaseCode`, `IsStaircaseMatrixSeq`,
    `staircaseCodewordEquiv`, `isZipperCodeword_staircaseCode_iff`, and interleaver properties.
  - Section 3.2 & Fig. 3: `hamming743Equiv`, `hamming743Code`,
    `tightlyBraidedBlockCode`, interleaver properties, and
    `tendsto_windowRate_tightlyBraidedBlockCode`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2203_10120

open Finset Function Matrix

private lemma ncard_fin_lt (m n : ℕ) (hmn : m ≤ n) :
    ({j : Fin n | j.1 < m} : Set (Fin n)).ncard = m := by
  let e : Fin m ≃ {j : Fin n | j.1 < m} :=
    { toFun := fun k ↦ ⟨⟨k.1, lt_of_lt_of_le k.2 hmn⟩, k.2⟩
      invFun := fun j ↦ ⟨j.1.1, j.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Nat.card_coe_set_eq, Nat.card_congr e.symm, Nat.card_fin]

private lemma mul_add_div_eq {w q i : ℕ} (hw : 0 < w) (hi : i < w) :
    (w * q + i) / w = q := by
  rw [Nat.mul_add_div hw, Nat.div_eq_of_lt hi, add_zero]

private lemma mul_add_mod_eq {w q i : ℕ} (hi : i < w) :
    (w * q + i) % w = i := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi]

private lemma add_mul_div_eq {w q i : ℕ} (hw : 0 < w) (hi : i < w) :
    (q * w + i) / w = q := by
  rw [Nat.mul_comm q w, mul_add_div_eq hw hi]

private lemma add_mul_mod_eq {w q i : ℕ} (hi : i < w) :
    (q * w + i) % w = i := by
  rw [Nat.mul_comm q w, mul_add_mod_eq hi]

/-! ### 1. Staircase Codes -/

section Staircase

/-- Staircase zipper code of block size $m \times m$ (`0 < m`) with fixed constituent code `C` of
length $2m$, information set `I` containing $\{0, \ldots, m-1\}$, virtual positions
$\{0, \ldots, m-1\}$ in every row, and transposition interleaver
$\phi(mi + r, j) = (m(i - 1) + j, m + r)$. -/
def staircaseCode (m : ℕ) (hm : 0 < m)
    (C : TauCeti.LinearCode (ZMod 2) (Fin (2 * m)))
    (I : Set (Fin (2 * m))) (hI : TauCeti.IsInformationSet C I)
    (hAI : {j : Fin (2 * m) | j.1 < m} ⊆ I) : ZipperCode where
  rowLen _ := 2 * m
  code _ := C
  infoSet _ := I
  isInfoSet _ := hI
  virtualPos _ := {j : Fin (2 * m) | j.1 < m}
  virtual_subset_info _ := hAI
  interleaver row col := ((((row / m : ℕ) : ℤ) - 1) * m + col, m + (row % m))
  interleaver_maps_to_real row col hcol := by
    have hcol_lt : col.1 < m := hcol
    have hrem_lt : row % m < m := Nat.mod_lt row hm
    by_cases hq : row / m = 0
    · left; dsimp only; rw [hq]; omega
    · right
      have hpos : 1 ≤ row / m := Nat.pos_of_ne_zero hq
      refine ⟨(row / m - 1) * m + col.1, ⟨m + row % m, by omega⟩, ?_, ?_⟩
      · ext <;> dsimp only
        symm
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hpos, Nat.cast_one]
      · change ¬ (m + row % m < m); omega

@[simp]
theorem staircaseCode_rowLen (m : ℕ) (hm : 0 < m)
    (C : TauCeti.LinearCode (ZMod 2) (Fin (2 * m))) (I : Set (Fin (2 * m)))
    (hI : TauCeti.IsInformationSet C I) (hAI : {j : Fin (2 * m) | j.1 < m} ⊆ I) (i : ℕ) :
    (staircaseCode m hm C I hI hAI).rowLen i = 2 * m := rfl

@[simp]
theorem staircaseCode_code (m : ℕ) (hm : 0 < m)
    (C : TauCeti.LinearCode (ZMod 2) (Fin (2 * m))) (I : Set (Fin (2 * m)))
    (hI : TauCeti.IsInformationSet C I) (hAI : {j : Fin (2 * m) | j.1 < m} ⊆ I) (i : ℕ) :
    (staircaseCode m hm C I hI hAI).code i = C := rfl

@[simp]
theorem staircaseCode_infoSet (m : ℕ) (hm : 0 < m)
    (C : TauCeti.LinearCode (ZMod 2) (Fin (2 * m))) (I : Set (Fin (2 * m)))
    (hI : TauCeti.IsInformationSet C I) (hAI : {j : Fin (2 * m) | j.1 < m} ⊆ I) (i : ℕ) :
    (staircaseCode m hm C I hI hAI).infoSet i = I := rfl

@[simp]
theorem staircaseCode_virtualPos (m : ℕ) (hm : 0 < m)
    (C : TauCeti.LinearCode (ZMod 2) (Fin (2 * m))) (I : Set (Fin (2 * m)))
    (hI : TauCeti.IsInformationSet C I) (hAI : {j : Fin (2 * m) | j.1 < m} ⊆ I) (i : ℕ) :
    (staircaseCode m hm C I hI hAI).virtualPos i = {j : Fin (2 * m) | j.1 < m} := rfl

@[simp]
theorem staircaseCode_interleaver (m : ℕ) (hm : 0 < m)
    (C : TauCeti.LinearCode (ZMod 2) (Fin (2 * m))) (I : Set (Fin (2 * m)))
    (hI : TauCeti.IsInformationSet C I) (hAI : {j : Fin (2 * m) | j.1 < m} ⊆ I) (row col : ℕ) :
    (staircaseCode m hm C I hI hAI).interleaver row col =
      ((((row / m : ℕ) : ℤ) - 1) * m + col, m + (row % m)) := rfl

/-- The staircase code interleaver is $m$-periodic. -/
theorem isPeriodicInterleaver_staircaseCode (m : ℕ) (hm : 0 < m)
    (C : TauCeti.LinearCode (ZMod 2) (Fin (2 * m))) (I : Set (Fin (2 * m)))
    (hI : TauCeti.IsInformationSet C I) (hAI : {j : Fin (2 * m) | j.1 < m} ⊆ I) :
    (staircaseCode m hm C I hI hAI).IsPeriodicInterleaver m := by
  refine ⟨⟨hm, fun _ ↦ ⟨rfl, rfl⟩⟩, fun row col _ ↦ ?_⟩
  simp only [staircaseCode_interleaver, Nat.add_div_left row hm, Nat.add_mod_left m row]
  ext <;> dsimp only
  push_cast; ring

/-- The staircase code interleaver is strictly causal. -/
theorem isStrictlyCausal_staircaseCode (m : ℕ) (hm : 0 < m)
    (C : TauCeti.LinearCode (ZMod 2) (Fin (2 * m))) (I : Set (Fin (2 * m)))
    (hI : TauCeti.IsInformationSet C I) (hAI : {j : Fin (2 * m) | j.1 < m} ⊆ I) :
    (staircaseCode m hm C I hI hAI).IsStrictlyCausal := by
  intro row col hcol
  have hcol_lt : (col.1 : ℤ) < m := by exact_mod_cast (hcol : col.1 < m)
  have hdiv : ((row / m : ℕ) : ℤ) * m + (row % m : ℕ) = row := by
    exact_mod_cast Nat.div_add_mod' row m
  simp only [staircaseCode_interleaver]
  have hexp : (((row / m : ℕ) : ℤ) - 1) * m = ((row / m : ℕ) : ℤ) * m - m := by ring
  linarith

/-- The staircase code interleaver is bijective onto real buffer positions. -/
theorem isBijectiveInterleaver_staircaseCode (m : ℕ) (hm : 0 < m)
    (C : TauCeti.LinearCode (ZMod 2) (Fin (2 * m))) (I : Set (Fin (2 * m)))
    (hI : TauCeti.IsInformationSet C I) (hAI : {j : Fin (2 * m) | j.1 < m} ⊆ I) :
    (staircaseCode m hm C I hI hAI).IsBijectiveInterleaver := by
  intro r c hc
  have hc_lt : c.1 < 2 * m := c.2
  have hc_ge : m ≤ c.1 := not_lt.mp hc
  have hrem_lt : c.1 - m < m := by omega
  have hr_lt : r % m < m := Nat.mod_lt r hm
  let row₀ : ℕ := (r / m + 1) * m + (c.1 - m)
  let col₀ : Fin (2 * m) := ⟨r % m, by omega⟩
  have hrow₀_div : row₀ / m = r / m + 1 := add_mul_div_eq hm hrem_lt
  have hrow₀_mod : row₀ % m = c.1 - m := add_mul_mod_eq hrem_lt
  refine ⟨⟨row₀, col₀⟩, ⟨hr_lt, ?_⟩, ?_⟩
  · simp only [staircaseCode_interleaver, hrow₀_div, hrow₀_mod]
    ext <;> dsimp only
    · have hdiv_r : ((r / m : ℕ) : ℤ) * m + (r % m : ℕ) = r := by
        exact_mod_cast Nat.div_add_mod' r m
      have hexp : (((r / m + 1 : ℕ) : ℤ) - 1) * m = ((r / m : ℕ) : ℤ) * m := by
        push_cast; ring
      linarith
    · omega
  · rintro ⟨row', col'⟩ ⟨hcol', heq⟩
    have hcol'_lt : col'.1 < m := hcol'
    simp only [staircaseCode_interleaver, Prod.mk.injEq] at heq
    obtain ⟨heq1, heq2⟩ := heq
    have hmod' : row' % m = c.1 - m := by omega
    have hdiv'_pos : 1 ≤ row' / m := by
      by_cases h0 : row' / m = 0
      · rw [h0] at heq1
        have heq1' : -(m : ℤ) + col'.1 = r := by simpa using heq1
        have hcol_int : (col'.1 : ℤ) < m := by exact_mod_cast hcol'_lt
        linarith
      · exact Nat.pos_of_ne_zero h0
    have hdiv'_eq : (row' / m - 1) * m + col'.1 = r := by
      apply Nat.cast_injective (R := ℤ)
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hdiv'_pos, Nat.cast_one]
      exact heq1
    have hq_eq : row' / m - 1 = r / m := by rw [← hdiv'_eq, add_mul_div_eq hm hcol'_lt]
    have hj_eq : col'.1 = r % m := by rw [← hdiv'_eq, add_mul_mod_eq hcol'_lt]
    have hrow'_eq : row' = row₀ := by
      calc row' = (row' / m) * m + row' % m := (Nat.div_add_mod' row' m).symm
        _ = (r / m + 1) * m + (c.1 - m) := by rw [show row' / m = r / m + 1 by omega, hmod']
        _ = row₀ := rfl
    subst hrow'_eq
    exact Sigma.ext rfl (heq_of_eq (Fin.ext hj_eq))

/-- The staircase code interleaver satisfies the scattering property. -/
theorem isScattering_staircaseCode (m : ℕ) (hm : 0 < m)
    (C : TauCeti.LinearCode (ZMod 2) (Fin (2 * m))) (I : Set (Fin (2 * m)))
    (hI : TauCeti.IsInformationSet C I) (hAI : {j : Fin (2 * m) | j.1 < m} ⊆ I) :
    (staircaseCode m hm C I hI hAI).IsScattering := by
  rw [ZipperCode.isScattering_iff_sameRow_inj]
  refine ⟨isStrictlyCausal_staircaseCode m hm C I hI hAI, fun i j₁ j₂ _ _ _ heq ↦ Fin.ext ?_⟩
  simp only [staircaseCode_interleaver] at heq
  omega

/-- The asymptotic code rate of a staircase code with constituent code dimension `k` is
`k / m - 1`. -/
theorem tendsto_windowRate_staircaseCode (m : ℕ) (hm : 0 < m)
    (C : TauCeti.LinearCode (ZMod 2) (Fin (2 * m))) (I : Set (Fin (2 * m)))
    (hI : TauCeti.IsInformationSet C I) (hAI : {j : Fin (2 * m) | j.1 < m} ⊆ I)
    {k : ℕ} (hk : Module.finrank (ZMod 2) C = k) :
    Filter.Tendsto (staircaseCode m hm C I hI hAI).windowRate Filter.atTop
      (nhds ((k : ℝ) / m - 1)) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hlim := (staircaseCode m hm C I hI hAI).tendsto_windowRate_of_const
    (n := 2 * m) (k := k) (m := m) (fun _ ↦ rfl) (fun _ ↦ hk)
    (fun _ ↦ ncard_fin_lt m (2 * m) (by omega)) (by omega)
  have hval : ((k : ℝ) - m) / (((2 * m : ℕ) : ℝ) - m) = (k : ℝ) / m - 1 := by
    push_cast
    field_simp [hm_ne]
    ring
  rwa [hval] at hlim

/-- Horizontal block concatenation `[A | B]` of two $m \times m$ binary matrices into an
$m \times 2m$ matrix. -/
def staircaseBlockMatrix {m : ℕ} (A B : Matrix (Fin m) (Fin m) (ZMod 2)) :
    Matrix (Fin m) (Fin (2 * m)) (ZMod 2) :=
  (Matrix.fromCols A B).submatrix id ((finCongr (Nat.two_mul m)).trans finSumFinEquiv.symm)

@[simp]
theorem staircaseBlockMatrix_apply_lt {m : ℕ} (A B : Matrix (Fin m) (Fin m) (ZMod 2))
    (r : Fin m) (j : Fin (2 * m)) (hj : j.1 < m) :
    staircaseBlockMatrix A B r j = A r ⟨j.1, hj⟩ := by
  have hcast : finCongr (Nat.two_mul m) j = Fin.castAdd m ⟨j.1, hj⟩ := Fin.ext rfl
  simp only [staircaseBlockMatrix, Matrix.submatrix_apply, Equiv.trans_apply, id_eq, hcast,
    finSumFinEquiv_symm_apply_castAdd, Matrix.fromCols_apply_inl]

@[simp]
theorem staircaseBlockMatrix_apply_ge {m : ℕ} (A B : Matrix (Fin m) (Fin m) (ZMod 2))
    (r : Fin m) (j : Fin (2 * m)) (hj : m ≤ j.1) :
    staircaseBlockMatrix A B r j = B r ⟨j.1 - m, by omega⟩ := by
  let k : Fin m := ⟨j.1 - m, by omega⟩
  have hcast : finCongr (Nat.two_mul m) j = Fin.natAdd m k := Fin.ext (by simp [k]; omega)
  simp only [staircaseBlockMatrix, Matrix.submatrix_apply, Equiv.trans_apply, id_eq, hcast,
    finSumFinEquiv_symm_apply_natAdd, Matrix.fromCols_apply_inr]
  rfl

/-- A sequence of $m \times m$ binary matrices $S_0, S_1, \ldots$ is a valid staircase matrix
sequence for constituent code `C` if $S_0 = 0$ and every row of $[S_i^T \mid S_{i+1}]$ belongs
to `C`. -/
def IsStaircaseMatrixSeq {m : ℕ} (C : TauCeti.LinearCode (ZMod 2) (Fin (2 * m)))
    (S : ℕ → Matrix (Fin m) (Fin m) (ZMod 2)) : Prop :=
  S 0 = 0 ∧ ∀ (i : ℕ) (r : Fin m), (staircaseBlockMatrix (S i)ᵀ (S (i + 1))).row r ∈ C

theorem isStaircaseMatrixSeq_def {m : ℕ} (C : TauCeti.LinearCode (ZMod 2) (Fin (2 * m)))
    (S : ℕ → Matrix (Fin m) (Fin m) (ZMod 2)) :
    IsStaircaseMatrixSeq C S =
      (S 0 = 0 ∧ ∀ (i : ℕ) (r : Fin m), (staircaseBlockMatrix (S i)ᵀ (S (i + 1))).row r ∈ C) := rfl

/-- Extracts the sequence of $m \times m$ real matrix blocks $S_0, S_1, \ldots$ from a staircase
buffer `c`, with $S_0 = 0$ and $S_{i+1}$ formed by the real columns $\{m, \ldots, 2m-1\}$ of
rows $mi, \ldots, m(i+1)-1$. -/
def staircaseBlocks {m : ℕ} {hm : 0 < m} {C : TauCeti.LinearCode (ZMod 2) (Fin (2 * m))}
    {I : Set (Fin (2 * m))} {hI : TauCeti.IsInformationSet C I}
    {hAI : {j : Fin (2 * m) | j.1 < m} ⊆ I}
    (c : (staircaseCode m hm C I hI hAI).Buffer) : ℕ → Matrix (Fin m) (Fin m) (ZMod 2)
  | 0 => 0
  | i + 1 => Matrix.of fun r k ↦ c (m * i + r.1) ⟨m + k.1, show m + k.1 < 2 * m by omega⟩

@[simp]
theorem staircaseBlocks_zero {m : ℕ} {hm : 0 < m} {C : TauCeti.LinearCode (ZMod 2) (Fin (2 * m))}
    {I : Set (Fin (2 * m))} {hI : TauCeti.IsInformationSet C I}
    {hAI : {j : Fin (2 * m) | j.1 < m} ⊆ I}
    (c : (staircaseCode m hm C I hI hAI).Buffer) : staircaseBlocks c 0 = 0 := rfl

@[simp]
theorem staircaseBlocks_succ {m : ℕ} {hm : 0 < m} {C : TauCeti.LinearCode (ZMod 2) (Fin (2 * m))}
    {I : Set (Fin (2 * m))} {hI : TauCeti.IsInformationSet C I}
    {hAI : {j : Fin (2 * m) | j.1 < m} ⊆ I}
    (c : (staircaseCode m hm C I hI hAI).Buffer) (i : ℕ) (r k : Fin m) :
    staircaseBlocks c (i + 1) r k =
      c (m * i + r.1) ⟨m + k.1, show m + k.1 < 2 * m by omega⟩ := rfl

/-- Constructs a staircase buffer from a sequence of $m \times m$ matrices $S_0, S_1, \ldots$ by
assigning the $r$-th row of $[S_i^T \mid S_{i+1}]$ to buffer row $mi + r$. -/
def staircaseBufferOfMatrixSeq (m : ℕ) (hm : 0 < m)
    (C : TauCeti.LinearCode (ZMod 2) (Fin (2 * m))) (I : Set (Fin (2 * m)))
    (hI : TauCeti.IsInformationSet C I) (hAI : {j : Fin (2 * m) | j.1 < m} ⊆ I)
    (S : ℕ → Matrix (Fin m) (Fin m) (ZMod 2)) : (staircaseCode m hm C I hI hAI).Buffer :=
  fun row col ↦
    (staircaseBlockMatrix (S (row / m))ᵀ (S (row / m + 1))).row
      ⟨row % m, Nat.mod_lt row hm⟩ ⟨col.1, col.2⟩

private lemma staircase_row_eq_of_isZipperCodeword {m : ℕ} {hm : 0 < m}
    {C : TauCeti.LinearCode (ZMod 2) (Fin (2 * m))} {I : Set (Fin (2 * m))}
    {hI : TauCeti.IsInformationSet C I} {hAI : {j : Fin (2 * m) | j.1 < m} ⊆ I}
    {c : (staircaseCode m hm C I hI hAI).Buffer}
    (hc : (staircaseCode m hm C I hI hAI).IsZipperCodeword c) (i : ℕ) (r : Fin m) :
    (staircaseBlockMatrix (staircaseBlocks c i)ᵀ (staircaseBlocks c (i + 1))).row r =
      c (m * i + r.1) := by
  ext col
  rw [Matrix.row_apply]
  by_cases hcol : col.1 < m
  · rw [staircaseBlockMatrix_apply_lt _ _ r col hcol, Matrix.transpose_apply]
    have hjv : col ∈ (staircaseCode m hm C I hI hAI).virtualPos (m * i + r.1) := hcol
    rw [hc.virtual_eq hjv, staircaseCode_interleaver, mul_add_div_eq hm r.2, mul_add_mod_eq r.2]
    cases i with
    | zero =>
      rw [staircaseBlocks_zero, Matrix.zero_apply, ZipperCode.evalExtended_neg]
      dsimp only
      omega
    | succ i' =>
      let col' : Fin (2 * m) := ⟨m + r.1, show m + r.1 < 2 * m by omega⟩
      have hcoord : (((((i' + 1 : ℕ) : ℤ) - 1) * m + col.1, m + r.1) : ℤ × ℕ) =
          (((m * i' + col.1 : ℕ) : ℤ), col'.1) := by
        ext <;> dsimp only
        push_cast
        ring
      rw [hcoord, (staircaseCode m hm C I hI hAI).evalExtended_nat c (m * i' + col.1) col',
        staircaseBlocks_succ]
      rfl
  · have hge : m ≤ col.1 := not_lt.mp hcol
    rw [staircaseBlockMatrix_apply_ge _ _ r col hge, staircaseBlocks_succ]
    congr 1
    exact Fin.ext (by dsimp only; omega)

/-- A buffer constructed from a valid staircase matrix sequence via `staircaseBufferOfMatrixSeq`
is a valid zipper codeword of `staircaseCode`. -/
theorem isZipperCodeword_staircaseBufferOfMatrixSeq (m : ℕ) (hm : 0 < m)
    (C : TauCeti.LinearCode (ZMod 2) (Fin (2 * m))) (I : Set (Fin (2 * m)))
    (hI : TauCeti.IsInformationSet C I) (hAI : {j : Fin (2 * m) | j.1 < m} ⊆ I)
    {S : ℕ → Matrix (Fin m) (Fin m) (ZMod 2)} (hS : IsStaircaseMatrixSeq C S) :
    (staircaseCode m hm C I hI hAI).IsZipperCodeword
      (staircaseBufferOfMatrixSeq m hm C I hI hAI S) := by
  refine ⟨fun row col hcol ↦ ?_, fun row ↦ hS.2 (row / m) ⟨row % m, Nat.mod_lt row hm⟩⟩
  have hcol_lt : col.1 < m := hcol
  have hrem_lt : row % m < m := Nat.mod_lt row hm
  dsimp only [staircaseBufferOfMatrixSeq, Matrix.row_apply]
  rw [staircaseBlockMatrix_apply_lt _ _ _ ⟨col.1, col.2⟩ hcol_lt, Matrix.transpose_apply,
    staircaseCode_interleaver]
  cases hq : row / m with
  | zero =>
    rw [hS.1, Matrix.zero_apply, ZipperCode.evalExtended_neg]
    dsimp only
    omega
  | succ i' =>
    let col' : Fin (2 * m) := ⟨m + row % m, show m + row % m < 2 * m by omega⟩
    have hcoord : (((((i' + 1 : ℕ) : ℤ) - 1) * m + col.1, m + row % m) : ℤ × ℕ) =
        (((m * i' + col.1 : ℕ) : ℤ), col'.1) := by
      ext <;> dsimp only
      push_cast
      ring
    rw [hcoord, (staircaseCode m hm C I hI hAI).evalExtended_nat _ (m * i' + col.1) col']
    dsimp only [staircaseBufferOfMatrixSeq, Matrix.row_apply]
    have hge : m ≤ m + row % m := by omega
    rw [staircaseBlockMatrix_apply_ge _ _ _ ⟨col'.1, col'.2⟩ hge, mul_add_div_eq hm hcol_lt]
    congr 1
    · exact Fin.ext (by dsimp only; rw [mul_add_mod_eq hcol_lt])
    · exact Fin.ext (by dsimp only [col']; omega)

/-- Characterization of valid staircase zipper codewords: a buffer `c` is a valid zipper
codeword of `staircaseCode` if and only if its real $m \times m$ blocks form a valid staircase
matrix sequence with $S_0 = 0$ and its virtual $m \times m$ blocks equal $S_i^T$. -/
theorem isZipperCodeword_staircaseCode_iff (m : ℕ) (hm : 0 < m)
    (C : TauCeti.LinearCode (ZMod 2) (Fin (2 * m))) (I : Set (Fin (2 * m)))
    (hI : TauCeti.IsInformationSet C I) (hAI : {j : Fin (2 * m) | j.1 < m} ⊆ I)
    (c : (staircaseCode m hm C I hI hAI).Buffer) :
    (staircaseCode m hm C I hI hAI).IsZipperCodeword c ↔
      IsStaircaseMatrixSeq C (staircaseBlocks c) ∧
        ∀ (i : ℕ) (r j : Fin m),
          c (m * i + r.1) ⟨j.1, show j.1 < 2 * m by omega⟩ = (staircaseBlocks c i)ᵀ r j := by
  constructor
  · intro hc
    refine ⟨⟨rfl, fun i r ↦ ?_⟩, fun i r j ↦ ?_⟩
    · rw [staircase_row_eq_of_isZipperCodeword hc i r]
      exact hc.row_mem (m * i + r.1)
    · let j' : Fin (2 * m) := ⟨j.1, show j.1 < 2 * m by omega⟩
      have hrow := congrFun (staircase_row_eq_of_isZipperCodeword hc i r) j'
      rw [Matrix.row_apply, staircaseBlockMatrix_apply_lt _ _ r j' j.2] at hrow
      exact hrow.symm
  · rintro ⟨hseq, hvirt⟩
    have hc_eq : c = staircaseBufferOfMatrixSeq m hm C I hI hAI (staircaseBlocks c) := by
      ext row col
      let i : ℕ := row / m
      let r : Fin m := ⟨row % m, Nat.mod_lt row hm⟩
      have hrow_eq : m * i + r.1 = row := Nat.div_add_mod row m
      dsimp only [staircaseBufferOfMatrixSeq, Matrix.row_apply]
      change c row col = (staircaseBlockMatrix (staircaseBlocks c i)ᵀ
        (staircaseBlocks c (i + 1))) r ⟨col.1, col.2⟩
      by_cases hcol : col.1 < m
      · rw [staircaseBlockMatrix_apply_lt _ _ r ⟨col.1, col.2⟩ hcol, ← hvirt i r ⟨col.1, hcol⟩]
        congr 1
        exact hrow_eq.symm
      · have hge : m ≤ col.1 := not_lt.mp hcol
        rw [staircaseBlockMatrix_apply_ge _ _ r ⟨col.1, col.2⟩ hge, staircaseBlocks_succ]
        congr 1
        · exact hrow_eq.symm
        · exact Fin.ext (by dsimp only; omega)
    rw [hc_eq]
    exact isZipperCodeword_staircaseBufferOfMatrixSeq m hm C I hI hAI hseq

/-- Explicit equivalence between valid zipper codewords of `staircaseCode` and valid staircase
matrix sequences `{S // IsStaircaseMatrixSeq C S}`. -/
def staircaseCodewordEquiv (m : ℕ) (hm : 0 < m)
    (C : TauCeti.LinearCode (ZMod 2) (Fin (2 * m))) (I : Set (Fin (2 * m)))
    (hI : TauCeti.IsInformationSet C I) (hAI : {j : Fin (2 * m) | j.1 < m} ⊆ I) :
    {c // (staircaseCode m hm C I hI hAI).IsZipperCodeword c} ≃
      {S // IsStaircaseMatrixSeq C S} where
  toFun c :=
    ⟨staircaseBlocks c.1, (isZipperCodeword_staircaseCode_iff m hm C I hI hAI c.1).mp c.2 |>.1⟩
  invFun S := ⟨staircaseBufferOfMatrixSeq m hm C I hI hAI S.1,
    isZipperCodeword_staircaseBufferOfMatrixSeq m hm C I hI hAI S.2⟩
  left_inv c := by
    apply Subtype.ext
    funext row
    have hrow_eq : m * (row / m) + row % m = row := Nat.div_add_mod row m
    ext col
    dsimp only [staircaseBufferOfMatrixSeq]
    have hrow := congrFun (staircase_row_eq_of_isZipperCodeword c.2 (row / m)
      ⟨row % m, Nat.mod_lt row hm⟩) ⟨col.1, col.2⟩
    revert col
    rw [hrow_eq]
    intro col hrow
    exact hrow
  right_inv S := by
    apply Subtype.ext
    ext i r k
    cases i with
    | zero =>
      change (0 : Matrix (Fin m) (Fin m) (ZMod 2)) r k = S.1 0 r k
      rw [S.2.1, Matrix.zero_apply]
    | succ i' =>
      change staircaseBlockMatrix (S.1 ((m * i' + r.1) / m))ᵀ
        (S.1 ((m * i' + r.1) / m + 1)) ⟨(m * i' + r.1) % m, Nat.mod_lt (m * i' + r.1) hm⟩
        ⟨m + k.1, show m + k.1 < 2 * m by omega⟩ = S.1 (i' + 1) r k
      have hge : m ≤ m + k.1 := by omega
      rw [staircaseBlockMatrix_apply_ge _ _ _
        ⟨m + k.1, show m + k.1 < 2 * m by omega⟩ hge, mul_add_div_eq hm r.2]
      exact congrArg₂ (S.1 (i' + 1)) (Fin.ext (mul_add_mod_eq r.2))
        (Fin.ext (by dsimp only; omega))

end Staircase

/-! ### 2. Tightly Braided Block Code -/

section TightlyBraided

/-- Column vectors of the systematic $(7, 4, 3)_2$ binary Hamming parity-check matrix. -/
def hamming743Vec : Fin 7 → Fin 3 → ZMod 2
  | 0 => ![1, 1, 0]
  | 1 => ![1, 0, 1]
  | 2 => ![0, 1, 1]
  | 3 => ![1, 1, 1]
  | 4 => ![1, 0, 0]
  | 5 => ![0, 1, 0]
  | 6 => ![0, 0, 1]

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

/-- Explicit coordinate equivalence `Fin 7 ≃ TauCeti.NonzeroBitVec 3` placing the systematic
information columns in coordinates `0, 1, 2, 3` and the identity parity-check columns in
coordinates `4, 5, 6`. -/
def hamming743Equiv : Fin 7 ≃ TauCeti.NonzeroBitVec 3 where
  toFun j := ⟨hamming743Vec j, by fin_cases j <;> decide⟩
  invFun v :=
    if v.1 = ![1, 1, 0] then 0
    else if v.1 = ![1, 0, 1] then 1
    else if v.1 = ![0, 1, 1] then 2
    else if v.1 = ![1, 1, 1] then 3
    else if v.1 = ![1, 0, 0] then 4
    else if v.1 = ![0, 1, 0] then 5
    else 6
  left_inv j := by fin_cases j <;> decide
  right_inv v := by
    rcases v with ⟨v, hv⟩
    suffices h :
        hamming743Vec
          (if v = ![1, 1, 0] then 0
           else if v = ![1, 0, 1] then 1
           else if v = ![0, 1, 1] then 2
           else if v = ![1, 1, 1] then 3
           else if v = ![1, 0, 0] then 4
           else if v = ![0, 1, 0] then 5
           else 6) = v from TauCeti.NonzeroBitVec.ext h
    have hv_eq : v = ![v 0, v 1, v 2] := by ext k; fin_cases k <;> rfl
    rcases zmod2_eq_zero_or_one (v 0) with h0 | h0 <;>
      rcases zmod2_eq_zero_or_one (v 1) with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one (v 2) with h2 | h2 <;>
      (have hvec : v = ![v 0, v 1, v 2] := hv_eq; rw [h0, h1, h2] at hvec; subst hvec)
    · exact absurd (by decide) hv
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide

/-- The systematic $(7, 4, 3)_2$ binary Hamming constituent code on `Fin 7`. -/
noncomputable def hamming743Code : TauCeti.LinearCode (ZMod 2) (Fin 7) :=
  TauCeti.reindex (TauCeti.binaryHammingCode 3) hamming743Equiv

/-- The constituent code `hamming743Code` has dimension `4` over $\mathbb{F}_2$. -/
@[simp]
theorem finrank_hamming743Code : Module.finrank (ZMod 2) hamming743Code = 4 := by
  rw [hamming743Code, TauCeti.finrank_reindex, TauCeti.finrank_binaryHammingCode]
  decide

/-- The constituent code `hamming743Code` has minimum Hamming distance `3`. -/
@[simp]
theorem hammingMinDist_hamming743Code :
    (hamming743Code : Set (Fin 7 → ZMod 2)).hammingMinDist = 3 := by
  rw [hamming743Code, TauCeti.hammingMinDist_reindex,
    TauCeti.hammingMinDist_binaryHammingCode (by decide)]

private lemma zmod2_add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ b = a := by
  revert a b
  decide

/-- Explicit parity-check equations for `hamming743Code` in terms of coordinates `0..6`. -/
theorem mem_hamming743Code_iff (x : Fin 7 → ZMod 2) :
    x ∈ hamming743Code ↔
      x 4 = x 0 + x 1 + x 3 ∧ x 5 = x 0 + x 2 + x 3 ∧ x 6 = x 1 + x 2 + x 3 := by
  rw [hamming743Code, TauCeti.mem_reindex]
  have hcomp : (∃ z ∈ TauCeti.binaryHammingCode 3, ∀ j, z (hamming743Equiv j) = x j) ↔
      (x ∘ hamming743Equiv.symm) ∈ TauCeti.binaryHammingCode 3 := by
    constructor
    · rintro ⟨z, hz, hzx⟩
      have hzeq : z = x ∘ hamming743Equiv.symm := by
        ext v
        simpa using hzx (hamming743Equiv.symm v)
      rwa [← hzeq]
    · intro hx
      exact ⟨x ∘ hamming743Equiv.symm, hx, fun j ↦ congrArg x (hamming743Equiv.symm_apply_apply j)⟩
  have hsum : (∑ v : TauCeti.NonzeroBitVec 3, (x ∘ hamming743Equiv.symm) v • v.1) =
      ∑ j : Fin 7, x j • hamming743Vec j := by
    refine Fintype.sum_equiv hamming743Equiv.symm _ _ fun v ↦ ?_
    simp only [Function.comp_apply]
    congr 1
    exact (congrArg Subtype.val (hamming743Equiv.apply_symm_apply v)).symm
  have hsum7 : (∑ j : Fin 7, x j • hamming743Vec j) =
      x 0 • ![1, 1, 0] + x 1 • ![1, 0, 1] + x 2 • ![0, 1, 1] + x 3 • ![1, 1, 1] +
        x 4 • ![1, 0, 0] + x 5 • ![0, 1, 0] + x 6 • ![0, 0, 1] := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ← add_assoc]
    rfl
  rw [hcomp, TauCeti.mem_binaryHammingCode_iff, hsum, hsum7, funext_iff,
    Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_zero]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_succ,
    mul_one, mul_zero, add_zero, zero_add, zmod2_add_eq_zero_iff]
  tauto

/-- The first four coordinates `{j : Fin 7 | j.1 < 4}` form an information set of
`hamming743Code`. -/
theorem isInformationSet_hamming743Code :
    TauCeti.IsInformationSet hamming743Code {j : Fin 7 | j.1 < 4} := by
  rw [TauCeti.isInformationSet_iff_existsUnique]
  intro y
  let y₀ : ZMod 2 := y ⟨0, by decide⟩
  let y₁ : ZMod 2 := y ⟨1, by decide⟩
  let y₂ : ZMod 2 := y ⟨2, by decide⟩
  let y₃ : ZMod 2 := y ⟨3, by decide⟩
  let x : Fin 7 → ZMod 2 := ![y₀, y₁, y₂, y₃, y₀ + y₁ + y₃, y₀ + y₂ + y₃, y₁ + y₂ + y₃]
  have hx : x ∈ hamming743Code := by rw [mem_hamming743Code_iff]; exact ⟨rfl, rfl, rfl⟩
  refine ⟨⟨x, hx⟩, fun i ↦ ?_, fun x' hx' ↦ ?_⟩
  · rcases i with ⟨i, hi⟩
    fin_cases i <;> first | rfl | exact absurd hi (by decide)
  · apply Subtype.ext
    have hx'mem : (x' : Fin 7 → ZMod 2) ∈ hamming743Code := x'.2
    rw [mem_hamming743Code_iff] at hx'mem
    have h0 : (x' : Fin 7 → ZMod 2) 0 = y₀ := hx' ⟨0, by decide⟩
    have h1 : (x' : Fin 7 → ZMod 2) 1 = y₁ := hx' ⟨1, by decide⟩
    have h2 : (x' : Fin 7 → ZMod 2) 2 = y₂ := hx' ⟨2, by decide⟩
    have h3 : (x' : Fin 7 → ZMod 2) 3 = y₃ := hx' ⟨3, by decide⟩
    ext j
    fin_cases j
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact hx'mem.1.trans (by rw [h0, h1, h3]; rfl)
    · exact hx'mem.2.1.trans (by rw [h0, h2, h3]; rfl)
    · exact hx'mem.2.2.trans (by rw [h1, h2, h3]; rfl)

/-- Rate-$1/7$ tightly braided block code with $(7, 4, 3)_2$ binary Hamming constituent code,
alternating between $3$ virtual positions in even rows and $4$ virtual positions in odd rows. -/
noncomputable def tightlyBraidedBlockCode : ZipperCode where
  rowLen _ := 7
  code _ := hamming743Code
  infoSet _ := {j : Fin 7 | j.1 < 4}
  isInfoSet _ := isInformationSet_hamming743Code
  virtualPos i := if Even i then {j : Fin 7 | j.1 < 3} else {j : Fin 7 | j.1 < 4}
  virtual_subset_info i j hj := by
    by_cases hi : Even i
    · rw [ite_eq_left hi] at hj
      have hj_lt : j.1 < 3 := hj
      change j.1 < 4; omega
    · rw [ite_eq_right hi] at hj; exact hj
  interleaver i j :=
    if Even i then ((i : ℤ) + 2 * (j : ℤ) - 5, 6 - j)
    else if j = 3 then ((i : ℤ) - 1, 3)
    else ((i : ℤ) - 2 * (j : ℤ) - 3, 4 + j)
  interleaver_maps_to_real i j hj := by
    by_cases hi : Even i
    · rw [ite_eq_left hi] at hj ⊢
      have hj_lt : j.1 < 3 := hj
      obtain ⟨k, rfl⟩ := even_iff_two_dvd.mp hi
      by_cases hneg : ((2 * k : ℕ) : ℤ) + 2 * (j.1 : ℤ) - 5 < 0
      · exact Or.inl hneg
      · right
        let r : ℕ := 2 * (k + j.1 - 3) + 1
        let c : Fin 7 := ⟨6 - j.1, by omega⟩
        have hr_odd : ¬ Even r := by rintro ⟨m, hm⟩; omega
        refine ⟨r, c, ?_, ?_⟩
        · ext <;> dsimp only [r]; omega
        · rw [ite_eq_right hr_odd]; change ¬ (c.1 < 4); dsimp only [c]; omega
    · rw [ite_eq_right hi] at hj ⊢
      have hj_lt : j.1 < 4 := hj
      obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hi
      by_cases hj3 : j.1 = 3
      · rw [ite_eq_left hj3]
        right
        let r : ℕ := 2 * k
        let c : Fin 7 := ⟨3, by decide⟩
        have hr_even : Even r := even_iff_two_dvd.mpr ⟨k, rfl⟩
        refine ⟨r, c, ?_, ?_⟩
        · ext <;> dsimp only [r]; omega
        · rw [ite_eq_left hr_even]; decide
      · rw [ite_eq_right hj3]
        by_cases hneg : ((2 * k + 1 : ℕ) : ℤ) - 2 * (j.1 : ℤ) - 3 < 0
        · exact Or.inl hneg
        · right
          let r : ℕ := 2 * (k - j.1 - 1)
          let c : Fin 7 := ⟨4 + j.1, by omega⟩
          have hr_even : Even r := even_iff_two_dvd.mpr ⟨k - j.1 - 1, rfl⟩
          refine ⟨r, c, ?_, ?_⟩
          · ext <;> dsimp only [r]; omega
          · rw [ite_eq_left hr_even]; change ¬ (c.1 < 3); dsimp only [c]; omega

@[simp]
theorem tightlyBraidedBlockCode_rowLen (i : ℕ) :
    tightlyBraidedBlockCode.rowLen i = 7 := rfl

@[simp]
theorem tightlyBraidedBlockCode_code (i : ℕ) :
    tightlyBraidedBlockCode.code i = hamming743Code := rfl

@[simp]
theorem tightlyBraidedBlockCode_virtualPos (i : ℕ) :
    tightlyBraidedBlockCode.virtualPos i =
      if Even i then {j : Fin 7 | j.1 < 3} else {j : Fin 7 | j.1 < 4} := rfl

@[simp]
theorem tightlyBraidedBlockCode_interleaver (i j : ℕ) :
    tightlyBraidedBlockCode.interleaver i j =
      if Even i then ((i : ℤ) + 2 * (j : ℤ) - 5, 6 - j)
      else if j = 3 then ((i : ℤ) - 1, 3)
      else ((i : ℤ) - 2 * (j : ℤ) - 3, 4 + j) := rfl

/-- The tightly braided block code interleaver is $2$-periodic. -/
theorem isPeriodicInterleaver_tightlyBraidedBlockCode :
    tightlyBraidedBlockCode.IsPeriodicInterleaver 2 := by
  have heven2 : ∀ i : ℕ, Even (2 + i) ↔ Even i := fun i ↦ by
    simp only [even_iff_two_dvd]
    omega
  refine ⟨⟨by decide, fun i ↦ ⟨rfl, ?_⟩⟩, fun i j _ ↦ ?_⟩
  · by_cases hi : Even i
    · simp [ite_eq_left hi, ite_eq_left ((heven2 i).mpr hi)]
    · simp [ite_eq_right hi, ite_eq_right (mt (heven2 i).mp hi)]
  · simp only [tightlyBraidedBlockCode_interleaver]
    by_cases hi : Even i
    · rw [ite_eq_left hi, ite_eq_left ((heven2 i).mpr hi)]
      ext <;> dsimp only
      push_cast; ring
    · rw [ite_eq_right hi, ite_eq_right (mt (heven2 i).mp hi)]
      by_cases hj3 : j.1 = 3
      · rw [ite_eq_left hj3, ite_eq_left hj3]
        ext <;> dsimp only
        push_cast; ring
      · rw [ite_eq_right hj3, ite_eq_right hj3]
        ext <;> dsimp only
        push_cast; ring

/-- The tightly braided block code interleaver is strictly causal. -/
theorem isStrictlyCausal_tightlyBraidedBlockCode :
    tightlyBraidedBlockCode.IsStrictlyCausal := by
  intro i j hj
  simp only [tightlyBraidedBlockCode_virtualPos] at hj
  simp only [tightlyBraidedBlockCode_interleaver]
  by_cases hi : Even i
  · rw [ite_eq_left hi] at hj ⊢
    have hj_lt : j.1 < 3 := hj
    dsimp only
    omega
  · rw [ite_eq_right hi] at hj ⊢
    have hj_lt : j.1 < 4 := hj
    by_cases hj3 : j.1 = 3
    · rw [ite_eq_left hj3]
      dsimp only
      omega
    · rw [ite_eq_right hj3]
      dsimp only
      omega

/-- The tightly braided block code interleaver is bijective onto real positions. -/
theorem isBijectiveInterleaver_tightlyBraidedBlockCode :
    tightlyBraidedBlockCode.IsBijectiveInterleaver := by
  intro r c hc
  have hc_lt : c.1 < 7 := c.2
  simp only [tightlyBraidedBlockCode_virtualPos] at hc
  by_cases hr : Even r
  · rw [ite_eq_left hr] at hc
    have hc_ge : 3 ≤ c.1 := not_lt.mp hc
    obtain ⟨k, rfl⟩ := even_iff_two_dvd.mp hr
    by_cases hc3 : c.1 = 3
    · have hodd : ¬ Even (2 * k + 1) := by
        intro he
        obtain ⟨m, hm⟩ := even_iff_two_dvd.mp he
        omega
      refine ⟨⟨2 * k + 1, ⟨3, show 3 < 7 by decide⟩⟩, ⟨?_, ?_⟩, ?_⟩
      · rw [tightlyBraidedBlockCode_virtualPos, ite_eq_right hodd]
        change (3 : ℕ) < 4
        decide
      · rw [tightlyBraidedBlockCode_interleaver, ite_eq_right hodd, ite_eq_left rfl]
        ext <;> dsimp only <;> omega
      · rintro ⟨i, j⟩ ⟨hj, heq⟩
        simp only [tightlyBraidedBlockCode_virtualPos] at hj
        simp only [tightlyBraidedBlockCode_interleaver] at heq
        by_cases hi : Even i
        · rw [ite_eq_left hi] at hj heq
          have hj_lt : j.1 < 3 := hj
          have h2 : 6 - j.1 = c.1 := (Prod.ext_iff.mp heq).2
          omega
        · rw [ite_eq_right hi] at heq
          by_cases hj3 : j.1 = 3
          · rw [ite_eq_left hj3] at heq
            have h1 : (i : ℤ) - 1 = ((2 * k : ℕ) : ℤ) := (Prod.ext_iff.mp heq).1
            have hi_eq : i = 2 * k + 1 := by omega
            subst hi_eq
            exact Sigma.ext rfl (heq_of_eq (Fin.ext hj3))
          · rw [ite_eq_right hj3] at heq
            have h2 : 4 + j.1 = c.1 := (Prod.ext_iff.mp heq).2
            omega
    · have hc_ge4 : 4 ≤ c.1 := by omega
      let row₀ : ℕ := 2 * (k + c.1 - 3) + 1
      let col₀ : Fin 7 := ⟨c.1 - 4, by omega⟩
      have hodd : ¬ Even row₀ := by rintro ⟨m, hm⟩; omega
      have hcol₀_ne3 : col₀.1 ≠ 3 := by dsimp only [col₀]; omega
      refine ⟨⟨row₀, col₀⟩, ⟨?_, ?_⟩, ?_⟩
      · rw [tightlyBraidedBlockCode_virtualPos, ite_eq_right hodd]
        change col₀.1 < 4; dsimp only [col₀]; omega
      · rw [tightlyBraidedBlockCode_interleaver, ite_eq_right hodd, ite_eq_right hcol₀_ne3]
        ext <;> dsimp only [row₀, col₀] <;> omega
      · rintro ⟨i, j⟩ ⟨_, heq⟩
        simp only [tightlyBraidedBlockCode_interleaver] at heq
        by_cases hi : Even i
        · rw [ite_eq_left hi] at heq
          obtain ⟨m, hm⟩ := even_iff_two_dvd.mp hi
          have h1 : (i : ℤ) + 2 * (j.1 : ℤ) - 5 = ((2 * k : ℕ) : ℤ) := (Prod.ext_iff.mp heq).1
          omega
        · rw [ite_eq_right hi] at heq
          by_cases hj3 : j.1 = 3
          · rw [ite_eq_left hj3] at heq
            have h2 : 3 = c.1 := (Prod.ext_iff.mp heq).2
            exact absurd h2.symm hc3
          · rw [ite_eq_right hj3] at heq
            have h1 : (i : ℤ) - 2 * (j.1 : ℤ) - 3 = ((2 * k : ℕ) : ℤ) :=
              (Prod.ext_iff.mp heq).1
            have h2 : 4 + j.1 = c.1 := (Prod.ext_iff.mp heq).2
            have hi_eq : i = row₀ := by dsimp only [row₀]; omega
            have hj_eq : j.1 = col₀.1 := by dsimp only [col₀]; omega
            subst hi_eq
            exact Sigma.ext rfl (heq_of_eq (Fin.ext hj_eq))
  · rw [ite_eq_right hr] at hc
    have hc_ge4 : 4 ≤ c.1 := not_lt.mp hc
    obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hr
    let row₀ : ℕ := 2 * (k + c.1 - 3)
    let col₀ : Fin 7 := ⟨6 - c.1, by omega⟩
    have heven : Even row₀ := even_iff_two_dvd.mpr ⟨k + c.1 - 3, rfl⟩
    refine ⟨⟨row₀, col₀⟩, ⟨?_, ?_⟩, ?_⟩
    · rw [tightlyBraidedBlockCode_virtualPos, ite_eq_left heven]
      change col₀.1 < 3; dsimp only [col₀]; omega
    · rw [tightlyBraidedBlockCode_interleaver, ite_eq_left heven]
      ext <;> dsimp only [row₀, col₀] <;> omega
    · rintro ⟨i, j⟩ ⟨_, heq⟩
      simp only [tightlyBraidedBlockCode_interleaver] at heq
      by_cases hi : Even i
      · rw [ite_eq_left hi] at heq
        have h1 : (i : ℤ) + 2 * (j.1 : ℤ) - 5 = ((2 * k + 1 : ℕ) : ℤ) :=
          (Prod.ext_iff.mp heq).1
        have h2 : 6 - j.1 = c.1 := (Prod.ext_iff.mp heq).2
        have hi_eq : i = row₀ := by dsimp only [row₀]; omega
        have hj_eq : j.1 = col₀.1 := by dsimp only [col₀]; omega
        subst hi_eq
        exact Sigma.ext rfl (heq_of_eq (Fin.ext hj_eq))
      · rw [ite_eq_right hi] at heq
        by_cases hj3 : j.1 = 3
        · rw [ite_eq_left hj3] at heq
          have h2 : 3 = c.1 := (Prod.ext_iff.mp heq).2
          omega
        · rw [ite_eq_right hj3] at heq
          obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hi
          have h1 : (i : ℤ) - 2 * (j.1 : ℤ) - 3 = ((2 * k + 1 : ℕ) : ℤ) :=
            (Prod.ext_iff.mp heq).1
          omega

/-- The tightly braided block code interleaver satisfies the scattering property. -/
theorem isScattering_tightlyBraidedBlockCode :
    tightlyBraidedBlockCode.IsScattering := by
  rw [ZipperCode.isScattering_iff_sameRow_inj]
  refine ⟨isStrictlyCausal_tightlyBraidedBlockCode, fun i j₁ j₂ _ _ _ heq ↦ Fin.ext ?_⟩
  simp only [tightlyBraidedBlockCode_interleaver] at heq
  split_ifs at heq <;> omega

/-- The asymptotic code rate of `tightlyBraidedBlockCode` is `1 / 7`. -/
theorem tendsto_windowRate_tightlyBraidedBlockCode :
    Filter.Tendsto tightlyBraidedBlockCode.windowRate Filter.atTop (nhds (1 / 7 : ℝ)) := by
  have hper := isPeriodicInterleaver_tightlyBraidedBlockCode.1
  have hdim : ∀ i, tightlyBraidedBlockCode.rowDim (2 + i) = tightlyBraidedBlockCode.rowDim i :=
    fun _ ↦ rfl
  have hv0 : tightlyBraidedBlockCode.virtualCount 0 = 3 := by
    change (tightlyBraidedBlockCode.virtualPos 0).ncard = 3
    rw [tightlyBraidedBlockCode_virtualPos, ite_eq_left Even.zero]
    exact ncard_fin_lt 3 7 (by decide)
  have hv1 : tightlyBraidedBlockCode.virtualCount 1 = 4 := by
    have h1 : ¬ Even 1 := by decide
    change (tightlyBraidedBlockCode.virtualPos 1).ncard = 4
    rw [tightlyBraidedBlockCode_virtualPos, ite_eq_right h1]
    exact ncard_fin_lt 4 7 (by decide)
  have hr0 : tightlyBraidedBlockCode.rowDim 0 = 4 := finrank_hamming743Code
  have hr1 : tightlyBraidedBlockCode.rowDim 1 = 4 := finrank_hamming743Code
  have hdenom :
      (∑ i ∈ Finset.range 2,
        ((tightlyBraidedBlockCode.rowLen i : ℝ) - tightlyBraidedBlockCode.virtualCount i)) ≠ 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [tightlyBraidedBlockCode_rowLen, hv0, hv1]
    norm_num
  have hlim := tightlyBraidedBlockCode.tendsto_windowRate_of_periodic hper hdim hdenom
  have hval :
      (∑ i ∈ Finset.range 2,
        ((tightlyBraidedBlockCode.rowDim i : ℝ) - tightlyBraidedBlockCode.virtualCount i)) /
      (∑ i ∈ Finset.range 2,
        ((tightlyBraidedBlockCode.rowLen i : ℝ) - tightlyBraidedBlockCode.virtualCount i)) =
      (1 / 7 : ℝ) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [tightlyBraidedBlockCode_rowLen, hr0, hr1, hv0, hv1]
    norm_num
  rwa [hval] at hlim

end TightlyBraided

end Papers.arxiv_2203_10120
