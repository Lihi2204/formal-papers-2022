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

public import Papers.arxiv_2203_10120.Constructions

import Mathlib.Tactic.LinearCombination

/-!
# Diagonal Zipper Codes: Tiled Diagonal and Delayed Diagonal Constructions

This module formalizes Subsection 3.3 of Sukmadji, Martínez-Peñas, and Kschischang
(`arXiv:2203.10120v2`) on canonical `ZipperCode`, `TauCeti.LinearCode`, and `Matrix` carriers:

1. **Tiled diagonal zipper codes (`tiledDiagonalCode`)**: period-$w$ zipper codes of block length
   $2Lw$ partitioned into $w \times w$ tiles (`tileMatrix`), where each virtual tile $T_{q, s}$
   ($s < L$) equals $T_{q - s - 1, L + s}^T$ (and vanishes for $q < s + 1$). We prove
   $w$-periodicity, strict causality, bijectivity, scattering for all $w, L \ge 1$, asymptotic rate
   $k/(Lw) - 1$, and the $L = 1$ specialization to staircase codes.
2. **Delayed diagonal zipper codes (`delayedDiagonalCode`)**: period-$1$ zipper codes of block
   length $2m$ with delay parameter $\delta \ge 1$ and interleaver
   $\phi(i, j) = (i - j - \delta, j + m)$. We prove $1$-periodicity, strict causality,
   bijectivity, scattering, asymptotic rate $k/m - 1$, and the $\delta = 1$ specialization to
   tiled diagonal zipper codes with $w = 1$.

## Main declarations

- `Papers.arxiv_2203_10120.tiledDiagonalCode`, `Papers.arxiv_2203_10120.tileMatrix`,
  `Papers.arxiv_2203_10120.tileMatrix_virtual_eq_transpose`,
  `Papers.arxiv_2203_10120.isPeriodicInterleaver_tiledDiagonalCode`,
  `Papers.arxiv_2203_10120.isStrictlyCausal_tiledDiagonalCode`,
  `Papers.arxiv_2203_10120.isBijectiveInterleaver_tiledDiagonalCode`,
  `Papers.arxiv_2203_10120.isScattering_tiledDiagonalCode`,
  `Papers.arxiv_2203_10120.tendsto_windowRate_tiledDiagonalCode`,
  `Papers.arxiv_2203_10120.tiledDiagonalCode_one_interleaver_eq`.
- `Papers.arxiv_2203_10120.delayedDiagonalCode`,
  `Papers.arxiv_2203_10120.isPeriodicInterleaver_delayedDiagonalCode`,
  `Papers.arxiv_2203_10120.isStrictlyCausal_delayedDiagonalCode`,
  `Papers.arxiv_2203_10120.isBijectiveInterleaver_delayedDiagonalCode`,
  `Papers.arxiv_2203_10120.isScattering_delayedDiagonalCode`,
  `Papers.arxiv_2203_10120.tendsto_windowRate_delayedDiagonalCode`,
  `Papers.arxiv_2203_10120.delayedDiagonalCode_one_interleaver_eq`.

## Source correspondence

- `main.tex` (, lines 509–595):
  - Section 3.3.1, Eq. (2), & Fig. 4:
    `tiledDiagonalCode`, `tileMatrix`, `tileMatrix_virtual_eq_transpose`, interleaver properties,
    and `tiledDiagonalCode_one_interleaver_eq`.
  - Section 3.3.2 & Fig. 5: `delayedDiagonalCode`, interleaver
    properties, `tendsto_windowRate_delayedDiagonalCode`, and
    `delayedDiagonalCode_one_interleaver_eq`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2203_10120

open Finset Function Matrix

private lemma ncard_fin_lt_diag (m n : ℕ) (hmn : m ≤ n) :
    ({j : Fin n | j.1 < m} : Set (Fin n)).ncard = m := by
  let e : Fin m ≃ {j : Fin n | j.1 < m} :=
    { toFun := fun k ↦ ⟨⟨k.1, lt_of_lt_of_le k.2 hmn⟩, k.2⟩
      invFun := fun j ↦ ⟨j.1.1, j.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Nat.card_coe_set_eq, Nat.card_congr e.symm, Nat.card_fin]

private lemma mul_add_div_diag {w q i : ℕ} (hw : 0 < w) (hi : i < w) :
    (w * q + i) / w = q := by
  rw [Nat.mul_add_div hw, Nat.div_eq_of_lt hi, add_zero]

private lemma mul_add_mod_diag {w q i : ℕ} (hi : i < w) :
    (w * q + i) % w = i := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi]

private lemma add_mul_div_diag {w q i : ℕ} (hw : 0 < w) (hi : i < w) :
    (q * w + i) / w = q := by
  rw [Nat.mul_comm q w, mul_add_div_diag hw hi]

private lemma add_mul_mod_diag {w q i : ℕ} (hi : i < w) :
    (q * w + i) % w = i := by
  rw [Nat.mul_comm q w, mul_add_mod_diag hi]

/-! ### 1. Tiled Diagonal Zipper Codes -/

section TiledDiagonal

/-- Tiled diagonal zipper code with tile width `w` (`0 < w`), `L` virtual tiles per tile row
(`0 < L`), constituent code `C` of length `2 * L * w`, information set `I` containing
`{0, ..., L * w - 1}`, virtual positions `{0, ..., L * w - 1}`, and interleaver
$\phi(wq + i, ws + j) = (w(q - s - 1) + j, w(L + s) + i)$. -/
def tiledDiagonalCode (w L : ℕ) (hw : 0 < w) (hL : 0 < L)
    (C : TauCeti.LinearCode (ZMod 2) (Fin (2 * L * w)))
    (I : Set (Fin (2 * L * w))) (hI : TauCeti.IsInformationSet C I)
    (hAI : {j : Fin (2 * L * w) | j.1 < L * w} ⊆ I) : ZipperCode where
  rowLen _ := 2 * L * w
  code _ := C
  infoSet _ := I
  isInfoSet _ := hI
  virtualPos _ := {j : Fin (2 * L * w) | j.1 < L * w}
  virtual_subset_info _ := hAI
  interleaver row col :=
    ((((row / w : ℕ) : ℤ) - (col / w : ℕ) - 1) * w + ((col % w : ℕ) : ℤ),
      (L + col / w) * w + (row % w))
  interleaver_maps_to_real row col hcol := by
    have hcol_lt : col.1 < L * w := hcol
    have hi : row % w < w := Nat.mod_lt row hw
    have hj : col.1 % w < w := Nat.mod_lt col.1 hw
    have hcol_lt' : col.1 < w * L := by rw [mul_comm w L]; exact hcol_lt
    have hs : col.1 / w < L := Nat.div_lt_of_lt_mul hcol_lt'
    have hL1 : L - 1 + 1 = L := Nat.sub_add_cancel hL
    by_cases hq : row / w < col.1 / w + 1
    · left
      dsimp only
      have h1 : (((row / w : ℕ) : ℤ) - (col.1 / w : ℕ) - 1) * w ≤ -1 * w :=
        mul_le_mul_of_nonneg_right (by omega) (by exact_mod_cast hw.le)
      have h2 : ((col.1 % w : ℕ) : ℤ) < w := Int.ofNat_lt.mpr hj
      linarith
    · right
      have hge : col.1 / w + 1 ≤ row / w := not_lt.mp hq
      have hcol'_lt : (L + col.1 / w) * w + row % w < 2 * L * w := by
        have h1 : (L + col.1 / w) * w + row % w < (L + col.1 / w) * w + w := by omega
        have h2 : (L + col.1 / w) * w + w = (L + col.1 / w + 1) * w := by ring
        have h3 : (L + col.1 / w + 1) * w ≤ (2 * L) * w := Nat.mul_le_mul_right w (by omega)
        have h4 : (2 * L) * w = 2 * L * w := rfl
        omega
      refine ⟨(row / w - (col.1 / w + 1)) * w + col.1 % w,
        ⟨(L + col.1 / w) * w + row % w, hcol'_lt⟩, ?_, ?_⟩
      · ext
        · dsimp only
          symm
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hge, Nat.cast_add, Nat.cast_one]
          ring
        · rfl
      · change ¬ ((L + col.1 / w) * w + row % w < L * w)
        have h1 : L * w ≤ (L + col.1 / w) * w :=
          Nat.mul_le_mul_right w (Nat.le_add_right L (col.1 / w))
        have h2 : 0 ≤ row % w := Nat.zero_le _
        linarith

@[simp]
theorem tiledDiagonalCode_rowLen (w L : ℕ) (hw : 0 < w) (hL : 0 < L)
    (C : TauCeti.LinearCode (ZMod 2) (Fin (2 * L * w))) (I : Set (Fin (2 * L * w)))
    (hI : TauCeti.IsInformationSet C I) (hAI : {j : Fin (2 * L * w) | j.1 < L * w} ⊆ I) (i : ℕ) :
    (tiledDiagonalCode w L hw hL C I hI hAI).rowLen i = 2 * L * w := rfl

@[simp]
theorem tiledDiagonalCode_code (w L : ℕ) (hw : 0 < w) (hL : 0 < L)
    (C : TauCeti.LinearCode (ZMod 2) (Fin (2 * L * w))) (I : Set (Fin (2 * L * w)))
    (hI : TauCeti.IsInformationSet C I) (hAI : {j : Fin (2 * L * w) | j.1 < L * w} ⊆ I) (i : ℕ) :
    (tiledDiagonalCode w L hw hL C I hI hAI).code i = C := rfl

@[simp]
theorem tiledDiagonalCode_virtualPos (w L : ℕ) (hw : 0 < w) (hL : 0 < L)
    (C : TauCeti.LinearCode (ZMod 2) (Fin (2 * L * w))) (I : Set (Fin (2 * L * w)))
    (hI : TauCeti.IsInformationSet C I) (hAI : {j : Fin (2 * L * w) | j.1 < L * w} ⊆ I) (i : ℕ) :
    (tiledDiagonalCode w L hw hL C I hI hAI).virtualPos i =
      {j : Fin (2 * L * w) | j.1 < L * w} := rfl

@[simp]
theorem tiledDiagonalCode_interleaver (w L : ℕ) (hw : 0 < w) (hL : 0 < L)
    (C : TauCeti.LinearCode (ZMod 2) (Fin (2 * L * w))) (I : Set (Fin (2 * L * w)))
    (hI : TauCeti.IsInformationSet C I)
    (hAI : {j : Fin (2 * L * w) | j.1 < L * w} ⊆ I) (row col : ℕ) :
    (tiledDiagonalCode w L hw hL C I hI hAI).interleaver row col =
      ((((row / w : ℕ) : ℤ) - (col / w : ℕ) - 1) * w + ((col % w : ℕ) : ℤ),
        (L + col / w) * w + (row % w)) := rfl

/-- The `(q, s)`-th $w \times w$ tile $T_{q,s}$ extracted from an extended buffer evaluation
function `c : ℤ × ℕ → ZMod 2`, with entry `(i, j)` given by `c (w * q + i, w * s + j)`. -/
def tileMatrix (w : ℕ) (c : ℤ × ℕ → ZMod 2) (q s : ℕ) : Matrix (Fin w) (Fin w) (ZMod 2) :=
  Matrix.of fun i j ↦ c (((w * q + i.1 : ℕ) : ℤ), w * s + j.1)

@[simp]
theorem tileMatrix_apply (w : ℕ) (c : ℤ × ℕ → ZMod 2) (q s : ℕ) (i j : Fin w) :
    tileMatrix w c q s i j = c (((w * q + i.1 : ℕ) : ℤ), w * s + j.1) := rfl

/-- Tile-transpose identity for valid codewords of `tiledDiagonalCode`: for every virtual tile
index `s < L`, $T_{q, s} = T_{q - s - 1, L + s}^T$ whenever $s + 1 \le q$, and $T_{q, s} = 0$
whenever $q < s + 1$. -/
theorem tileMatrix_virtual_eq_transpose (w L : ℕ) (hw : 0 < w) (hL : 0 < L)
    (C : TauCeti.LinearCode (ZMod 2) (Fin (2 * L * w))) (I : Set (Fin (2 * L * w)))
    (hI : TauCeti.IsInformationSet C I) (hAI : {j : Fin (2 * L * w) | j.1 < L * w} ⊆ I)
    {c : (tiledDiagonalCode w L hw hL C I hI hAI).Buffer}
    (hc : (tiledDiagonalCode w L hw hL C I hI hAI).IsZipperCodeword c) :
    (∀ {q s : ℕ}, s < L → s + 1 ≤ q →
      tileMatrix w ((tiledDiagonalCode w L hw hL C I hI hAI).evalExtended c) q s =
        (tileMatrix w ((tiledDiagonalCode w L hw hL C I hI hAI).evalExtended c)
          (q - s - 1) (L + s))ᵀ) ∧
    (∀ {q s : ℕ}, s < L → q < s + 1 →
      tileMatrix w ((tiledDiagonalCode w L hw hL C I hI hAI).evalExtended c) q s = 0) := by
  let Z := tiledDiagonalCode w L hw hL C I hI hAI
  have hstep : ∀ (q s : ℕ) (hs : s < L) (i j : Fin w),
      tileMatrix w (Z.evalExtended c) q s i j =
        Z.evalExtended c ((((q : ℤ) - s - 1) * w + j.1, (L + s) * w + i.1)) := by
    intro q s hs i j
    have hlt_Lw : w * s + j.1 < L * w := by
      calc w * s + j.1 < w * s + w := by omega
        _ = w * (s + 1) := by ring
        _ ≤ w * L := Nat.mul_le_mul_left w hs
        _ = L * w := mul_comm w L
    have h2Lw : 2 * L * w = L * w + L * w := by ring
    have hlt_2Lw : w * s + j.1 < 2 * L * w := by omega
    let col : Fin (2 * L * w) := ⟨w * s + j.1, hlt_2Lw⟩
    have hcol_virt : col ∈ Z.virtualPos (w * q + i.1) := hlt_Lw
    rw [tileMatrix_apply, Z.evalExtended_nat c (w * q + i.1) col, hc.virtual_eq hcol_virt,
      tiledDiagonalCode_interleaver, mul_add_div_diag hw i.2, mul_add_mod_diag i.2]
    dsimp only [col]
    rw [mul_add_div_diag hw j.2, mul_add_mod_diag j.2]
  constructor
  · intro q s hs hq
    ext i j
    rw [hstep q s hs i j, Matrix.transpose_apply, tileMatrix_apply]
    have hfst : (((q : ℤ) - s - 1) * w + j.1) = ((w * (q - s - 1) + j.1 : ℕ) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (show 1 ≤ q - s by omega),
        Nat.cast_sub (show s ≤ q by omega), Nat.cast_one]
      ring
    have hsnd : (L + s) * w + i.1 = w * (L + s) + i.1 := by rw [Nat.mul_comm]
    rw [hfst, hsnd]
  · intro q s hs hq
    ext i j
    rw [hstep q s hs i j, Matrix.zero_apply, Z.evalExtended_neg]
    dsimp only
    have h1 : ((q : ℤ) - s - 1) * w ≤ -1 * w :=
      mul_le_mul_of_nonneg_right (by omega) (by exact_mod_cast hw.le)
    have h2 : (j.1 : ℤ) < w := by exact_mod_cast j.2
    linarith

/-- The tiled diagonal zipper code interleaver is $w$-periodic. -/
theorem isPeriodicInterleaver_tiledDiagonalCode (w L : ℕ) (hw : 0 < w) (hL : 0 < L)
    (C : TauCeti.LinearCode (ZMod 2) (Fin (2 * L * w))) (I : Set (Fin (2 * L * w)))
    (hI : TauCeti.IsInformationSet C I) (hAI : {j : Fin (2 * L * w) | j.1 < L * w} ⊆ I) :
    (tiledDiagonalCode w L hw hL C I hI hAI).IsPeriodicInterleaver w := by
  refine ⟨⟨hw, fun _ ↦ ⟨rfl, rfl⟩⟩, fun row col _ ↦ ?_⟩
  simp only [tiledDiagonalCode_interleaver, Nat.add_div_left row hw, Nat.add_mod_left w row]
  ext <;> dsimp only
  push_cast
  ring

/-- The tiled diagonal zipper code interleaver is strictly causal. -/
theorem isStrictlyCausal_tiledDiagonalCode (w L : ℕ) (hw : 0 < w) (hL : 0 < L)
    (C : TauCeti.LinearCode (ZMod 2) (Fin (2 * L * w))) (I : Set (Fin (2 * L * w)))
    (hI : TauCeti.IsInformationSet C I) (hAI : {j : Fin (2 * L * w) | j.1 < L * w} ⊆ I) :
    (tiledDiagonalCode w L hw hL C I hI hAI).IsStrictlyCausal := by
  intro row col _
  simp only [tiledDiagonalCode_interleaver]
  have hexp : (((row / w : ℕ) : ℤ) - (col.1 / w : ℕ) - 1) * w =
      ((row / w : ℕ) : ℤ) * w - ((col.1 / w : ℕ) : ℤ) * w - w := by ring
  have hdiv_row : ((row / w : ℕ) : ℤ) * w + (row % w : ℕ) = row := by
    exact_mod_cast Nat.div_add_mod' row w
  have hj_lt : ((col.1 % w : ℕ) : ℤ) < w := Int.ofNat_lt.mpr (Nat.mod_lt col.1 hw)
  have hcs : (0 : ℤ) ≤ ((col.1 / w : ℕ) : ℤ) * w := by positivity
  linarith

/-- The tiled diagonal zipper code interleaver is bijective onto real positions. -/
theorem isBijectiveInterleaver_tiledDiagonalCode (w L : ℕ) (hw : 0 < w) (hL : 0 < L)
    (C : TauCeti.LinearCode (ZMod 2) (Fin (2 * L * w))) (I : Set (Fin (2 * L * w)))
    (hI : TauCeti.IsInformationSet C I) (hAI : {j : Fin (2 * L * w) | j.1 < L * w} ⊆ I) :
    (tiledDiagonalCode w L hw hL C I hI hAI).IsBijectiveInterleaver := by
  intro r c hc
  have hc_lt : c.1 < 2 * L * w := c.2
  have hc_ge : L * w ≤ c.1 := not_lt.mp hc
  let q' : ℕ := r / w
  let j : ℕ := r % w
  have hj_lt : j < w := Nat.mod_lt r hw
  let t : ℕ := c.1 / w
  let i : ℕ := c.1 % w
  have hi_lt : i < w := Nat.mod_lt c.1 hw
  have ht_ge : L ≤ t := (Nat.le_div_iff_mul_le hw).mpr hc_ge
  have ht_lt : t < 2 * L := (Nat.div_lt_iff_lt_mul hw).mpr hc_lt
  let s : ℕ := t - L
  have hs_lt : s < L := by omega
  let row₀ : ℕ := (q' + s + 1) * w + i
  have hsLw : (s + 1) * w ≤ L * w := Nat.mul_le_mul_right w (by omega)
  have hcol₀_lt_Lw : s * w + j < L * w := by
    have h1 : s * w + j < s * w + w := by omega
    have h2 : s * w + w = (s + 1) * w := by ring
    omega
  have hcol₀_lt : s * w + j < 2 * L * w := by
    have hLw2 : L * w ≤ 2 * L * w := by
      rw [mul_assoc]
      exact Nat.le_mul_of_pos_left (L * w) (by decide : 0 < 2)
    omega
  let col₀ : Fin (2 * L * w) := ⟨s * w + j, hcol₀_lt⟩
  have hrow₀_div : row₀ / w = q' + s + 1 := add_mul_div_diag hw hi_lt
  have hrow₀_mod : row₀ % w = i := add_mul_mod_diag hi_lt
  have hcol₀_div : col₀.1 / w = s := add_mul_div_diag hw hj_lt
  refine ⟨⟨row₀, col₀⟩, ⟨hcol₀_lt_Lw, ?_⟩, ?_⟩
  · simp only [tiledDiagonalCode_interleaver, hrow₀_div, hrow₀_mod, hcol₀_div]
    ext
    · dsimp only [col₀]
      rw [add_mul_mod_diag hj_lt]
      have hdiv_r : ((q' : ℤ) * w + (j : ℕ)) = r := by exact_mod_cast Nat.div_add_mod' r w
      have hexp : (((q' + s + 1 : ℕ) : ℤ) - s - 1) * w = (q' : ℤ) * w := by push_cast; ring
      linarith
    · dsimp only
      have hdiv_c : t * w + i = c.1 := Nat.div_add_mod' c.1 w
      rw [show L + s = t by omega, hdiv_c]
  · rintro ⟨row₁, col₁⟩ ⟨_, heq⟩
    simp only [tiledDiagonalCode_interleaver, Prod.mk.injEq] at heq
    obtain ⟨heq1, heq2⟩ := heq
    have hi₁_lt : row₁ % w < w := Nat.mod_lt row₁ hw
    have hj₁_lt : col₁.1 % w < w := Nat.mod_lt col₁.1 hw
    have ht₁_eq : L + col₁.1 / w = t := by dsimp only [t]; rw [← heq2, add_mul_div_diag hw hi₁_lt]
    have hi₁_eq : row₁ % w = i := by dsimp only [i]; rw [← heq2, add_mul_mod_diag hi₁_lt]
    have hs₁_eq : col₁.1 / w = s := by omega
    have hdiv₁_ge : col₁.1 / w + 1 ≤ row₁ / w := by
      by_contra hlt
      have h1 : (((row₁ / w : ℕ) : ℤ) - (col₁.1 / w : ℕ) - 1) * w ≤ -1 * w :=
        mul_le_mul_of_nonneg_right (by omega) (by exact_mod_cast hw.le)
      have h2 : ((col₁.1 % w : ℕ) : ℤ) < w := Int.ofNat_lt.mpr hj₁_lt
      linarith
    have hdiv₁_eq : (row₁ / w - (col₁.1 / w + 1)) * w + col₁.1 % w = r := by
      apply Nat.cast_injective (R := ℤ)
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hdiv₁_ge, Nat.cast_add, Nat.cast_one]
      linear_combination heq1
    have hq₁_sub : row₁ / w - (col₁.1 / w + 1) = q' := by
      dsimp only [q']; rw [← hdiv₁_eq, add_mul_div_diag hw hj₁_lt]
    have hj₁_eq : col₁.1 % w = j := by
      dsimp only [j]; rw [← hdiv₁_eq, add_mul_mod_diag hj₁_lt]
    have hrow₁_eq : row₁ = row₀ := by
      calc row₁ = (row₁ / w) * w + row₁ % w := (Nat.div_add_mod' row₁ w).symm
        _ = (q' + s + 1) * w + i := by rw [show row₁ / w = q' + s + 1 by omega, hi₁_eq]
        _ = row₀ := rfl
    have hcol₁_eq : col₁.1 = col₀.1 := by
      calc col₁.1 = (col₁.1 / w) * w + col₁.1 % w := (Nat.div_add_mod' col₁.1 w).symm
        _ = s * w + j := by rw [hs₁_eq, hj₁_eq]
        _ = col₀.1 := rfl
    subst hrow₁_eq
    exact Sigma.ext rfl (heq_of_eq (Fin.ext hcol₁_eq))

/-- The tiled diagonal zipper code interleaver satisfies the scattering property for all
`w, L ≥ 1`. -/
theorem isScattering_tiledDiagonalCode (w L : ℕ) (hw : 0 < w) (hL : 0 < L)
    (C : TauCeti.LinearCode (ZMod 2) (Fin (2 * L * w))) (I : Set (Fin (2 * L * w)))
    (hI : TauCeti.IsInformationSet C I) (hAI : {j : Fin (2 * L * w) | j.1 < L * w} ⊆ I) :
    (tiledDiagonalCode w L hw hL C I hI hAI).IsScattering := by
  rw [ZipperCode.isScattering_iff_sameRow_inj]
  refine ⟨isStrictlyCausal_tiledDiagonalCode w L hw hL C I hI hAI,
    fun row col₁ col₂ _ _ _ heq ↦ Fin.ext ?_⟩
  simp only [tiledDiagonalCode_interleaver] at heq
  have hj₁_lt : ((col₁.1 % w : ℕ) : ℤ) < w := Int.ofNat_lt.mpr (Nat.mod_lt col₁.1 hw)
  have hj₂_lt : ((col₂.1 % w : ℕ) : ℤ) < w := Int.ofNat_lt.mpr (Nat.mod_lt col₂.1 hw)
  have hj₁_ge : (0 : ℤ) ≤ ((col₁.1 % w : ℕ) : ℤ) := Int.natCast_nonneg _
  have hj₂_ge : (0 : ℤ) ≤ ((col₂.1 % w : ℕ) : ℤ) := Int.natCast_nonneg _
  have hw_pos : (0 : ℤ) < w := by exact_mod_cast hw
  have hmul_eq : (((col₂.1 / w : ℕ) : ℤ) - ((col₁.1 / w : ℕ) : ℤ)) * w =
      ((col₂.1 % w : ℕ) : ℤ) - ((col₁.1 % w : ℕ) : ℤ) := by
    linear_combination heq
  have hs_eq : (col₁.1 / w : ℕ) = col₂.1 / w := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (1 : ℤ) ≤ ((col₂.1 / w : ℕ) : ℤ) - ((col₁.1 / w : ℕ) : ℤ) := by omega
      have h2 : 1 * (w : ℤ) ≤ (((col₂.1 / w : ℕ) : ℤ) - ((col₁.1 / w : ℕ) : ℤ)) * w :=
        mul_le_mul_of_nonneg_right h1 hw_pos.le
      linarith
    · have h1 : ((col₂.1 / w : ℕ) : ℤ) - ((col₁.1 / w : ℕ) : ℤ) ≤ -1 := by omega
      have h2 : (((col₂.1 / w : ℕ) : ℤ) - ((col₁.1 / w : ℕ) : ℤ)) * w ≤ -1 * (w : ℤ) :=
        mul_le_mul_of_nonneg_right h1 hw_pos.le
      linarith
  have hj_eq : col₁.1 % w = col₂.1 % w := by
    rw [hs_eq] at heq
    omega
  calc col₁.1 = (col₁.1 / w) * w + col₁.1 % w := (Nat.div_add_mod' col₁.1 w).symm
    _ = (col₂.1 / w) * w + col₂.1 % w := by rw [hs_eq, hj_eq]
    _ = col₂.1 := Nat.div_add_mod' col₂.1 w

/-- The asymptotic code rate of a tiled diagonal zipper code with constituent code dimension `k`
is `k / (L * w) - 1`. -/
theorem tendsto_windowRate_tiledDiagonalCode (w L : ℕ) (hw : 0 < w) (hL : 0 < L)
    (C : TauCeti.LinearCode (ZMod 2) (Fin (2 * L * w))) (I : Set (Fin (2 * L * w)))
    (hI : TauCeti.IsInformationSet C I) (hAI : {j : Fin (2 * L * w) | j.1 < L * w} ⊆ I)
    {k : ℕ} (hk : Module.finrank (ZMod 2) C = k) :
    Filter.Tendsto (tiledDiagonalCode w L hw hL C I hI hAI).windowRate Filter.atTop
      (nhds ((k : ℝ) / ((L : ℝ) * w) - 1)) := by
  have hLw_pos : 0 < L * w := Nat.mul_pos hL hw
  have hLw_ne : ((L : ℝ) * w) ≠ 0 := by positivity
  have hlt : L * w < 2 * L * w := by nlinarith
  have hlim := (tiledDiagonalCode w L hw hL C I hI hAI).tendsto_windowRate_of_const
    (n := 2 * L * w) (k := k) (m := L * w) (fun _ ↦ rfl) (fun _ ↦ hk)
    (fun _ ↦ ncard_fin_lt_diag (L * w) (2 * L * w) hlt.le) hlt
  have hval : ((k : ℝ) - ((L * w : ℕ) : ℝ)) / (((2 * L * w : ℕ) : ℝ) - ((L * w : ℕ) : ℝ)) =
      (k : ℝ) / ((L : ℝ) * w) - 1 := by
    push_cast
    field_simp [hLw_ne]
    ring
  rwa [hval] at hlim

/-- Specialization `L = 1`: on all virtual column coordinates `col < w`, the interleaver of
`tiledDiagonalCode w 1` agrees with `staircaseCode w`. -/
theorem tiledDiagonalCode_one_interleaver_eq (w : ℕ) (hw : 0 < w)
    (C₁ : TauCeti.LinearCode (ZMod 2) (Fin (2 * 1 * w))) (I₁ : Set (Fin (2 * 1 * w)))
    (hI₁ : TauCeti.IsInformationSet C₁ I₁) (hAI₁ : {j : Fin (2 * 1 * w) | j.1 < 1 * w} ⊆ I₁)
    (C₂ : TauCeti.LinearCode (ZMod 2) (Fin (2 * w))) (I₂ : Set (Fin (2 * w)))
    (hI₂ : TauCeti.IsInformationSet C₂ I₂) (hAI₂ : {j : Fin (2 * w) | j.1 < w} ⊆ I₂)
    (row col : ℕ) (hcol : col < w) :
    (tiledDiagonalCode w 1 hw Nat.one_pos C₁ I₁ hI₁ hAI₁).interleaver row col =
      (staircaseCode w hw C₂ I₂ hI₂ hAI₂).interleaver row col := by
  rw [tiledDiagonalCode_interleaver, staircaseCode_interleaver,
    Nat.div_eq_of_lt hcol, Nat.mod_eq_of_lt hcol]
  ext <;> dsimp only
  · ring
  · rw [Nat.add_zero, Nat.one_mul]

end TiledDiagonal

/-! ### 2. Delayed Diagonal Zipper Codes -/

section DelayedDiagonal

/-- Delayed diagonal zipper code of block size `m` (`0 < m`) and delay parameter `δ` (`0 < δ`),
with constituent code `C` of length `2 * m`, information set `I` containing `{0, ..., m - 1}`,
virtual positions `{0, ..., m - 1}`, and interleaver $\phi(i, j) = (i - j - \delta, j + m)$. -/
def delayedDiagonalCode (m δ : ℕ) (hm : 0 < m) (hδ : 0 < δ)
    (C : TauCeti.LinearCode (ZMod 2) (Fin (2 * m)))
    (I : Set (Fin (2 * m))) (hI : TauCeti.IsInformationSet C I)
    (hAI : {j : Fin (2 * m) | j.1 < m} ⊆ I) : ZipperCode where
  rowLen _ := 2 * m
  code _ := C
  infoSet _ := I
  isInfoSet _ := hI
  virtualPos _ := {j : Fin (2 * m) | j.1 < m}
  virtual_subset_info _ := hAI
  interleaver i j := (((i : ℤ) - j - δ), j + m)
  interleaver_maps_to_real i j hj := by
    have hj_lt : j.1 < m := hj
    have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm
    have hδ1 : δ - 1 + 1 = δ := Nat.sub_add_cancel hδ
    by_cases hneg : (i : ℤ) - (j.1 : ℤ) - (δ : ℤ) < 0
    · exact Or.inl hneg
    · right
      refine ⟨i - (j.1 + δ), ⟨j.1 + m, by omega⟩, ?_, ?_⟩
      · ext <;> dsimp only; omega
      · change ¬ (j.1 + m < m); omega

@[simp]
theorem delayedDiagonalCode_rowLen (m δ : ℕ) (hm : 0 < m) (hδ : 0 < δ)
    (C : TauCeti.LinearCode (ZMod 2) (Fin (2 * m))) (I : Set (Fin (2 * m)))
    (hI : TauCeti.IsInformationSet C I) (hAI : {j : Fin (2 * m) | j.1 < m} ⊆ I) (i : ℕ) :
    (delayedDiagonalCode m δ hm hδ C I hI hAI).rowLen i = 2 * m := rfl

@[simp]
theorem delayedDiagonalCode_code (m δ : ℕ) (hm : 0 < m) (hδ : 0 < δ)
    (C : TauCeti.LinearCode (ZMod 2) (Fin (2 * m))) (I : Set (Fin (2 * m)))
    (hI : TauCeti.IsInformationSet C I) (hAI : {j : Fin (2 * m) | j.1 < m} ⊆ I) (i : ℕ) :
    (delayedDiagonalCode m δ hm hδ C I hI hAI).code i = C := rfl

@[simp]
theorem delayedDiagonalCode_virtualPos (m δ : ℕ) (hm : 0 < m) (hδ : 0 < δ)
    (C : TauCeti.LinearCode (ZMod 2) (Fin (2 * m))) (I : Set (Fin (2 * m)))
    (hI : TauCeti.IsInformationSet C I) (hAI : {j : Fin (2 * m) | j.1 < m} ⊆ I) (i : ℕ) :
    (delayedDiagonalCode m δ hm hδ C I hI hAI).virtualPos i =
      {j : Fin (2 * m) | j.1 < m} := rfl

@[simp]
theorem delayedDiagonalCode_interleaver (m δ : ℕ) (hm : 0 < m) (hδ : 0 < δ)
    (C : TauCeti.LinearCode (ZMod 2) (Fin (2 * m))) (I : Set (Fin (2 * m)))
    (hI : TauCeti.IsInformationSet C I) (hAI : {j : Fin (2 * m) | j.1 < m} ⊆ I) (i j : ℕ) :
    (delayedDiagonalCode m δ hm hδ C I hI hAI).interleaver i j =
      ((i : ℤ) - j - δ, j + m) := rfl

/-- The delayed diagonal zipper code interleaver is $1$-periodic. -/
theorem isPeriodicInterleaver_delayedDiagonalCode (m δ : ℕ) (hm : 0 < m) (hδ : 0 < δ)
    (C : TauCeti.LinearCode (ZMod 2) (Fin (2 * m))) (I : Set (Fin (2 * m)))
    (hI : TauCeti.IsInformationSet C I) (hAI : {j : Fin (2 * m) | j.1 < m} ⊆ I) :
    (delayedDiagonalCode m δ hm hδ C I hI hAI).IsPeriodicInterleaver 1 := by
  refine ⟨⟨Nat.one_pos, fun _ ↦ ⟨rfl, rfl⟩⟩, fun i j _ ↦ ?_⟩
  simp only [delayedDiagonalCode_interleaver]
  ext <;> dsimp only
  push_cast
  ring

/-- The delayed diagonal zipper code interleaver is strictly causal. -/
theorem isStrictlyCausal_delayedDiagonalCode (m δ : ℕ) (hm : 0 < m) (hδ : 0 < δ)
    (C : TauCeti.LinearCode (ZMod 2) (Fin (2 * m))) (I : Set (Fin (2 * m)))
    (hI : TauCeti.IsInformationSet C I) (hAI : {j : Fin (2 * m) | j.1 < m} ⊆ I) :
    (delayedDiagonalCode m δ hm hδ C I hI hAI).IsStrictlyCausal := by
  intro i j _
  simp only [delayedDiagonalCode_interleaver]
  omega

/-- The delayed diagonal zipper code interleaver is bijective onto real positions. -/
theorem isBijectiveInterleaver_delayedDiagonalCode (m δ : ℕ) (hm : 0 < m) (hδ : 0 < δ)
    (C : TauCeti.LinearCode (ZMod 2) (Fin (2 * m))) (I : Set (Fin (2 * m)))
    (hI : TauCeti.IsInformationSet C I) (hAI : {j : Fin (2 * m) | j.1 < m} ⊆ I) :
    (delayedDiagonalCode m δ hm hδ C I hI hAI).IsBijectiveInterleaver := by
  intro r c hc
  have hc_lt : c.1 < 2 * m := c.2
  have hc_ge : m ≤ c.1 := not_lt.mp hc
  let row₀ : ℕ := r + (c.1 - m) + δ
  let col₀ : Fin (2 * m) := ⟨c.1 - m, show c.1 - m < 2 * m by omega⟩
  refine ⟨⟨row₀, col₀⟩, ⟨by change col₀.1 < m; dsimp only [col₀]; omega, ?_⟩, ?_⟩
  · simp only [delayedDiagonalCode_interleaver]
    ext <;> dsimp only [row₀, col₀] <;> omega
  · rintro ⟨row', col'⟩ ⟨_, heq⟩
    simp only [delayedDiagonalCode_interleaver, Prod.mk.injEq] at heq
    obtain ⟨heq1, heq2⟩ := heq
    have hrow'_eq : row' = row₀ := by dsimp only [row₀]; omega
    have hcol'_eq : col'.1 = col₀.1 := by dsimp only [col₀]; omega
    subst hrow'_eq
    exact Sigma.ext rfl (heq_of_eq (Fin.ext hcol'_eq))

/-- The delayed diagonal zipper code interleaver satisfies the scattering property. -/
theorem isScattering_delayedDiagonalCode (m δ : ℕ) (hm : 0 < m) (hδ : 0 < δ)
    (C : TauCeti.LinearCode (ZMod 2) (Fin (2 * m))) (I : Set (Fin (2 * m)))
    (hI : TauCeti.IsInformationSet C I) (hAI : {j : Fin (2 * m) | j.1 < m} ⊆ I) :
    (delayedDiagonalCode m δ hm hδ C I hI hAI).IsScattering := by
  rw [ZipperCode.isScattering_iff_sameRow_inj]
  refine ⟨isStrictlyCausal_delayedDiagonalCode m δ hm hδ C I hI hAI,
    fun i j₁ j₂ _ _ _ heq ↦ Fin.ext ?_⟩
  simp only [delayedDiagonalCode_interleaver] at heq
  omega

/-- The asymptotic code rate of a delayed diagonal zipper code with constituent code dimension `k`
is `k / m - 1`. -/
theorem tendsto_windowRate_delayedDiagonalCode (m δ : ℕ) (hm : 0 < m) (hδ : 0 < δ)
    (C : TauCeti.LinearCode (ZMod 2) (Fin (2 * m))) (I : Set (Fin (2 * m)))
    (hI : TauCeti.IsInformationSet C I) (hAI : {j : Fin (2 * m) | j.1 < m} ⊆ I)
    {k : ℕ} (hk : Module.finrank (ZMod 2) C = k) :
    Filter.Tendsto (delayedDiagonalCode m δ hm hδ C I hI hAI).windowRate Filter.atTop
      (nhds ((k : ℝ) / m - 1)) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hlim := (delayedDiagonalCode m δ hm hδ C I hI hAI).tendsto_windowRate_of_const
    (n := 2 * m) (k := k) (m := m) (fun _ ↦ rfl) (fun _ ↦ hk)
    (fun _ ↦ ncard_fin_lt_diag m (2 * m) (by omega)) (by omega)
  have hval : ((k : ℝ) - m) / (((2 * m : ℕ) : ℝ) - m) = (k : ℝ) / m - 1 := by
    push_cast
    field_simp [hm_ne]
    ring
  rwa [hval] at hlim

/-- Specialization `δ = 1`: the interleaver of `delayedDiagonalCode m 1` agrees everywhere with
`tiledDiagonalCode 1 m`. -/
theorem delayedDiagonalCode_one_interleaver_eq (m : ℕ) (hm : 0 < m)
    (C₁ : TauCeti.LinearCode (ZMod 2) (Fin (2 * m))) (I₁ : Set (Fin (2 * m)))
    (hI₁ : TauCeti.IsInformationSet C₁ I₁) (hAI₁ : {j : Fin (2 * m) | j.1 < m} ⊆ I₁)
    (C₂ : TauCeti.LinearCode (ZMod 2) (Fin (2 * m * 1))) (I₂ : Set (Fin (2 * m * 1)))
    (hI₂ : TauCeti.IsInformationSet C₂ I₂) (hAI₂ : {j : Fin (2 * m * 1) | j.1 < m * 1} ⊆ I₂)
    (i j : ℕ) :
    (delayedDiagonalCode m 1 hm Nat.one_pos C₁ I₁ hI₁ hAI₁).interleaver i j =
      (tiledDiagonalCode 1 m Nat.one_pos hm C₂ I₂ hI₂ hAI₂).interleaver i j := by
  simp only [delayedDiagonalCode_interleaver, tiledDiagonalCode_interleaver,
    Nat.div_one, Nat.mod_one]
  ext <;> dsimp only
  · ring
  · rw [Nat.add_zero, Nat.mul_one, Nat.add_comm]

end DelayedDiagonal

end Papers.arxiv_2203_10120
