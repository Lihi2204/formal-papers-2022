module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Borko Bošković, Jana Herzog, Janez Brest,
   "Parallel Self-Avoiding Walks for a Low-Autocorrelation Binary Sequences Problem",
   arXiv:2210.15962, https://arxiv.org/abs/2210.15962, DOI:
   https://doi.org/10.1016/j.jocs.2024.102260. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.InformationTheory.Hamming
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.InformationTheory.Coding.AperiodicAutocorrelation

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Core Definitions for LABS and the Skew-Symmetric Search Space (`arXiv:2210.15962`)

This module formalizes the foundational objects from Sections 1, 3, and 4 of
Bošković, Herzog, and Brest (*Parallel Self-Avoiding Walks for a Low-Autocorrelation Binary
Sequences Problem*, `arXiv:2210.15962`), reusing the canonical carriers
`CodingTheory.aperiodicAutocorr`, `CodingTheory.sidelobeEnergy`, `CodingTheory.IsBinarySeq`,
`CodingTheory.golayMeritFactor`, `CodingTheory.IsSkewSymmetricSeq`, and
`SimpleGraph.hypercubeGraph` from `PaperLib`:

* **LABS objective (Eq. 1, )**: maximizing `CodingTheory.golayMeritFactor` over
  binary sequences of length $L \ge 2$ is equivalent to minimizing `CodingTheory.sidelobeEnergy`,
  and an optimal binary (and skew-symmetric binary) sequence exists for every valid length.
* **Skew-symmetric parameterization and dimension reduction (Eq. 2, )**:
  explicit equivalence `skewBinaryEquiv` between skew-symmetric binary sequences of odd length
  $L = 2D - 1$ and Boolean bitstrings `Fin D → Bool`, proving search-space cardinality $2^D$
  versus $2^{2D - 1}$ and the even-lag sidelobe energy reduction.
* **Sidelobe array (Section 3, lines 337–339)**: reversed autocorrelation array
  $\hat{C}_{L - k - 1}(S) = C_k(S)$ and exact agreement of its squared sum with
  `CodingTheory.sidelobeEnergy`.
* **Hypercube neighborhood and hexadecimal decoding (Section 3 & Section 4.2, lines 489–493)**:
  single-coordinate flip `flipBit` with adjacency in `SimpleGraph.hypercubeGraph D`, and MSB-first
  hexadecimal half-sequence decoding `decodeHexHalf` / `decodeHexSeq` with polarity invariance.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2210_15962

open CodingTheory

/-! ### 1. Boolean-to-Sign Encoding and LABS Objective Equivalence (Eq. 1) -/

/-- Convert a Boolean bit to a binary spin value: `false ↦ 1`, `true ↦ -1`.
This matches the paper's decoding convention (`0 ↦ +1`, `1 ↦ -1`, `main.tex:492-493`). -/
def boolToSign (b : Bool) : ℤ :=
  if b then -1 else 1

@[simp]
theorem boolToSign_false : boolToSign false = 1 := by rfl

@[simp]
theorem boolToSign_true : boolToSign true = -1 := by rfl

/-- Negating a Boolean bit negates its spin sign. -/
@[simp]
theorem boolToSign_not (b : Bool) : boolToSign (!b) = -boolToSign b := by
  cases b <;> rfl

/-- Every spin sign lies in `{1, -1}`. -/
theorem boolToSign_eq_one_or_neg_one (b : Bool) : boolToSign b = 1 ∨ boolToSign b = -1 := by
  cases b <;> simp

/-- Every spin sign squares to `1`. -/
@[simp]
theorem boolToSign_mul_self (b : Bool) : boolToSign b * boolToSign b = 1 := by
  cases b <;> rfl

/-- Every spin sign has square `1`. -/
@[simp]
theorem boolToSign_sq (b : Bool) : boolToSign b ^ 2 = 1 := by
  cases b <;> rfl

/-- `boolToSign` is injective. -/
theorem boolToSign_injective : Function.Injective boolToSign := by
  intro a b h
  cases a <;> cases b <;> simp_all

/-- Convert a Boolean bitstring `Fin n → Bool` into a binary `{+1, -1}` integer sequence. -/
def boolSeqToSign {n : ℕ} (h : Fin n → Bool) : Fin n → ℤ :=
  fun i ↦ boolToSign (h i)

@[simp]
theorem boolSeqToSign_apply {n : ℕ} (h : Fin n → Bool) (i : Fin n) :
    boolSeqToSign h i = boolToSign (h i) := by rfl

/-- Every sign sequence induced by a Boolean vector is a binary sequence. -/
theorem isBinarySeq_boolSeqToSign {n : ℕ} (h : Fin n → Bool) :
    IsBinarySeq (boolSeqToSign h) := by
  rw [isBinarySeq_iff]
  intro i
  exact boolToSign_eq_one_or_neg_one (h i)

/-- Complementing every bit negates the induced binary spin sequence. -/
theorem boolSeqToSign_not {n : ℕ} (h : Fin n → Bool) :
    boolSeqToSign (fun i ↦ !h i) = seqNeg (boolSeqToSign h) := by
  ext i
  simp [seqNeg_apply]

/-- Equivalence between `{ x : Fin n → ℤ // IsBinarySeq x }` and `Fin n → Bool`. -/
def binarySeqEquivBool (n : ℕ) : { x : Fin n → ℤ // IsBinarySeq x } ≃ (Fin n → Bool) where
  toFun x i := decide (x.1 i = -1)
  invFun h := ⟨boolSeqToSign h, isBinarySeq_boolSeqToSign h⟩
  left_inv x := by
    apply Subtype.ext
    ext i
    rcases (isBinarySeq_iff.mp x.2) i with h1 | hm1
    · simp [h1]
    · simp [hm1]
  right_inv h := by
    ext i
    dsimp only
    cases hhi : h i <;> simp [hhi]

/-- The full binary sequence search space of length `L` has exact cardinality `2 ^ L`. -/
theorem card_binarySeq (L : ℕ) :
    Nat.card { x : Fin L → ℤ // IsBinarySeq x } = 2 ^ L := by
  rw [Nat.card_congr (binarySeqEquivBool L), Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]

/-- For binary sequences of length `L ≥ 2`, maximizing the Golay merit factor `F(S_L)` (Eq. 1)
is equivalent to minimizing the sidelobe energy `E(S_L)`. -/
theorem golayMeritFactor_le_iff_sidelobeEnergy_ge {L : ℕ} (hL : 2 ≤ L) {x y : Fin L → ℤ}
    (hx : IsBinarySeq x) (hy : IsBinarySeq y) :
    golayMeritFactor x ≤ golayMeritFactor y ↔ sidelobeEnergy y ≤ sidelobeEnergy x := by
  rw [golayMeritFactor_def, golayMeritFactor_def]
  have hEx : (0 : ℝ) < (Int.cast (sidelobeEnergy x) : ℝ) :=
    Int.cast_pos.mpr (sidelobeEnergy_pos_of_isBinarySeq hL hx)
  have hEy : (0 : ℝ) < (Int.cast (sidelobeEnergy y) : ℝ) :=
    Int.cast_pos.mpr (sidelobeEnergy_pos_of_isBinarySeq hL hy)
  have hLpos : (0 : ℝ) < (L : ℝ) ^ 2 := by
    have : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  constructor
  · intro h
    have hmul : (Int.cast (sidelobeEnergy y) : ℝ) ≤ (Int.cast (sidelobeEnergy x) : ℝ) := by
      have h1 : (L : ℝ) ^ 2 * (2 * (Int.cast (sidelobeEnergy y) : ℝ)) ≤
          (L : ℝ) ^ 2 * (2 * (Int.cast (sidelobeEnergy x) : ℝ)) := by linarith
      have h2 := le_of_mul_le_mul_left h1 hLpos
      linarith
    exact Int.cast_le.mp hmul
  · intro h
    have hcast : (Int.cast (sidelobeEnergy y) : ℝ) ≤ (Int.cast (sidelobeEnergy x) : ℝ) :=
      Int.cast_le.mpr h
    nlinarith

/-- Strict version of the LABS objective equivalence (Eq. 1): `F(x) < F(y) ↔ E(y) < E(x)`. -/
theorem golayMeritFactor_lt_iff_sidelobeEnergy_gt {L : ℕ} (hL : 2 ≤ L) {x y : Fin L → ℤ}
    (hx : IsBinarySeq x) (hy : IsBinarySeq y) :
    golayMeritFactor x < golayMeritFactor y ↔ sidelobeEnergy y < sidelobeEnergy x := by
  constructor
  · intro h
    by_contra hge
    push Not at hge
    exact (not_le_of_gt h) ((golayMeritFactor_le_iff_sidelobeEnergy_ge hL hy hx).mpr hge)
  · intro h
    by_contra hge
    push Not at hge
    exact (not_le_of_gt h) ((golayMeritFactor_le_iff_sidelobeEnergy_ge hL hy hx).mp hge)

/-- Existence of a globally optimal binary sequence `S_L^*` for Eq. (1) at every length `L ≥ 2`,
simultaneously minimizing `sidelobeEnergy` and maximizing `golayMeritFactor`. -/
theorem exists_optimal_binarySeq {L : ℕ} (hL : 2 ≤ L) :
    ∃ x : Fin L → ℤ, IsBinarySeq x ∧
      (∀ y : Fin L → ℤ, IsBinarySeq y → sidelobeEnergy x ≤ sidelobeEnergy y) ∧
      (∀ y : Fin L → ℤ, IsBinarySeq y → golayMeritFactor y ≤ golayMeritFactor x) := by
  let f : (Fin L → Bool) → ℤ := fun h ↦ sidelobeEnergy (boolSeqToSign h)
  have hne : (Finset.univ : Finset (Fin L → Bool)).Nonempty :=
    ⟨fun _ ↦ false, Finset.mem_univ _⟩
  obtain ⟨h0, _, hmin⟩ := Finset.exists_min_image Finset.univ f hne
  refine ⟨boolSeqToSign h0, isBinarySeq_boolSeqToSign h0, ?_, ?_⟩
  · intro y hy
    let hb : Fin L → Bool := binarySeqEquivBool L ⟨y, hy⟩
    have hy_eq : boolSeqToSign hb = y :=
      congrArg Subtype.val ((binarySeqEquivBool L).symm_apply_apply ⟨y, hy⟩)
    simpa [f, hy_eq] using hmin hb (Finset.mem_univ hb)
  · intro y hy
    rw [golayMeritFactor_le_iff_sidelobeEnergy_ge hL hy (isBinarySeq_boolSeqToSign h0)]
    let hb : Fin L → Bool := binarySeqEquivBool L ⟨y, hy⟩
    have hy_eq : boolSeqToSign hb = y :=
      congrArg Subtype.val ((binarySeqEquivBool L).symm_apply_apply ⟨y, hy⟩)
    simpa [f, hy_eq] using hmin hb (Finset.mem_univ hb)

/-! ### 2. Skew-Symmetric Search Space and Dimension Reduction (Eq. 2) -/

/-- Expand a length-`D` half-sequence `h` to a skew-symmetric sequence of odd length `2 * D - 1`
satisfying Eq. (2) (`main.tex:166-168`): `s_{D + i} = (-1)^i * s_{D - i}` in 1-based indexing
(equivalently, `s_{D - 1 + i} = (-1)^i * s_{D - 1 - i}` in 0-based `Fin (2 * D - 1)`). -/
def skewExpand {D : ℕ} {R : Type*} [Ring R] (h : Fin D → R) : Fin (2 * D - 1) → R :=
  fun k ↦
    if hk : k.1 < D then h ⟨k.1, hk⟩
    else (-1 : R) ^ (k.1 + 1 - D) * h ⟨2 * D - 2 - k.1, by omega⟩

/-- Extract the first `D` coordinates (the independent half-sequence) of a sequence of length
`2 * D - 1`. -/
def skewPrefix {D : ℕ} {R : Type*} (x : Fin (2 * D - 1) → R) : Fin D → R :=
  fun i ↦ x ⟨i.1, by omega⟩

/-- Left-half evaluation of `skewExpand`: for `k < D`, `(skewExpand h) k = h k`. -/
theorem skewExpand_lt {D : ℕ} {R : Type*} [Ring R] (h : Fin D → R) {k : Fin (2 * D - 1)}
    (hk : k.1 < D) : skewExpand h k = h ⟨k.1, hk⟩ := by
  simp [skewExpand, hk]

/-- Right-half evaluation of `skewExpand`: for `D ≤ k`,
`(skewExpand h) k = (-1)^(k + 1 - D) * h (2 * D - 2 - k)`. -/
theorem skewExpand_ge {D : ℕ} {R : Type*} [Ring R] (h : Fin D → R) {k : Fin (2 * D - 1)}
    (hk : D ≤ k.1) :
    skewExpand h k = (-1 : R) ^ (k.1 + 1 - D) * h ⟨2 * D - 2 - k.1, by omega⟩ := by
  have hnot : ¬ k.1 < D := by omega
  simp [skewExpand, hnot]

@[simp]
theorem skewPrefix_apply {D : ℕ} {R : Type*} (x : Fin (2 * D - 1) → R) (i : Fin D) :
    skewPrefix x i = x ⟨i.1, by omega⟩ := by rfl

/-- Extracting the prefix of a skew-expanded half-sequence recovers the half-sequence. -/
@[simp]
theorem skewPrefix_skewExpand {D : ℕ} {R : Type*} [Ring R] (h : Fin D → R) :
    skewPrefix (skewExpand h) = h := by
  ext i
  exact skewExpand_lt h i.2

/-- Every skew-expanded sequence of positive half-length `D ≥ 1` satisfies
`CodingTheory.IsSkewSymmetricSeq` (Eq. 2). -/
theorem isSkewSymmetricSeq_skewExpand {D : ℕ} {R : Type*} [Ring R] (hD : 1 ≤ D) (h : Fin D → R) :
    IsSkewSymmetricSeq (skewExpand h) := by
  rw [isSkewSymmetricSeq_iff]
  refine ⟨⟨D - 1, by omega⟩, fun i hi ↦ ?_⟩
  have hdiv : (2 * D - 1) / 2 = D - 1 := by omega
  by_cases hi0 : i = 0
  · subst hi0
    simp
  · have hge : D ≤ (2 * D - 1) / 2 + i := by omega
    have hlt : (2 * D - 1) / 2 - i < D := by omega
    rw [skewExpand_ge h hge, skewExpand_lt h hlt]
    have hidx : (⟨2 * D - 2 - ((2 * D - 1) / 2 + i), by omega⟩ : Fin D) =
        ⟨(2 * D - 1) / 2 - i, hlt⟩ := by
      apply Fin.ext; dsimp; omega
    have hexp : (2 * D - 1) / 2 + i + 1 - D = i := by omega
    rw [hidx, hexp]

/-- Every skew-symmetric sequence of length `2 * D - 1` is uniquely determined by its length-`D`
prefix. -/
theorem skewExpand_skewPrefix {D : ℕ} {R : Type*} [Ring R] {x : Fin (2 * D - 1) → R}
    (hx : IsSkewSymmetricSeq x) : skewExpand (skewPrefix x) = x := by
  ext k
  by_cases hk : k.1 < D
  · rw [skewExpand_lt _ hk, skewPrefix_apply]
  · have hge : D ≤ k.1 := by omega
    rw [skewExpand_ge _ hge, skewPrefix_apply]
    have hD : 1 ≤ D := by omega
    have hrel := (isSkewSymmetricSeq_iff.mp hx).2 (k.1 + 1 - D) (by omega)
    have h1 : (⟨(2 * D - 1) / 2 + (k.1 + 1 - D), by omega⟩ : Fin (2 * D - 1)) = k := by
      apply Fin.ext; dsimp; omega
    have h2 : (⟨(2 * D - 1) / 2 - (k.1 + 1 - D), by omega⟩ : Fin (2 * D - 1)) =
        ⟨2 * D - 2 - k.1, by omega⟩ := by
      apply Fin.ext; dsimp; omega
    rw [h1, h2] at hrel
    exact hrel.symm

/-- `skewExpand h` is a binary sequence if and only if its prefix `h` is binary. -/
theorem isBinarySeq_skewExpand_iff {D : ℕ} {R : Type*} [Ring R] (h : Fin D → R) :
    IsBinarySeq (skewExpand h) ↔ IsBinarySeq h := by
  rw [isBinarySeq_iff, isBinarySeq_iff]
  constructor
  · intro hx i
    have hi : skewExpand h ⟨i.1, by omega⟩ = 1 ∨ skewExpand h ⟨i.1, by omega⟩ = -1 :=
      hx ⟨i.1, by omega⟩
    rwa [skewExpand_lt h i.2] at hi
  · intro hh k
    by_cases hk : k.1 < D
    · rw [skewExpand_lt h hk]
      exact hh ⟨k.1, hk⟩
    · rw [skewExpand_ge h (by omega)]
      rcases hh ⟨2 * D - 2 - k.1, by omega⟩ with h1 | hm1
      · rw [h1, mul_one]
        rcases Nat.even_or_odd (k.1 + 1 - D) with ⟨m, hm⟩ | ⟨m, hm⟩
        · left; rw [hm, ← two_mul, pow_mul]; norm_num
        · right; rw [hm, pow_add, pow_mul]; norm_num
      · rw [hm1]
        rcases Nat.even_or_odd (k.1 + 1 - D) with ⟨m, hm⟩ | ⟨m, hm⟩
        · right; rw [hm, ← two_mul, pow_mul]; norm_num
        · left; rw [hm, pow_add, pow_mul]; norm_num

/-- Bijection between skew-symmetric sequences of odd length `2 * D - 1` and half-sequences
of length `D` (for `D ≥ 1`). -/
def skewEquiv {D : ℕ} {R : Type*} [Ring R] (hD : 1 ≤ D) :
    { x : Fin (2 * D - 1) → R // IsSkewSymmetricSeq x } ≃ (Fin D → R) where
  toFun x := skewPrefix x.1
  invFun h := ⟨skewExpand h, isSkewSymmetricSeq_skewExpand hD h⟩
  left_inv x := Subtype.ext (skewExpand_skewPrefix x.2)
  right_inv h := skewPrefix_skewExpand h

/-- Skew-symmetric binary sequence of odd length `2 * D - 1` determined by a length-`D`
Boolean half-sequence `h : Fin D → Bool`. -/
def skewOfBool {D : ℕ} (h : Fin D → Bool) : Fin (2 * D - 1) → ℤ :=
  skewExpand (boolSeqToSign h)

theorem skewOfBool_lt {D : ℕ} (h : Fin D → Bool) {k : Fin (2 * D - 1)} (hk : k.1 < D) :
    skewOfBool h k = boolToSign (h ⟨k.1, hk⟩) := by
  simpa [skewOfBool] using skewExpand_lt (boolSeqToSign h) hk

theorem skewOfBool_ge {D : ℕ} (h : Fin D → Bool) {k : Fin (2 * D - 1)} (hk : D ≤ k.1) :
    skewOfBool h k = (-1 : ℤ) ^ (k.1 + 1 - D) * boolToSign (h ⟨2 * D - 2 - k.1, by omega⟩) := by
  simpa [skewOfBool] using skewExpand_ge (boolSeqToSign h) hk

/-- Every `skewOfBool h` is a binary sequence. -/
theorem isBinarySeq_skewOfBool {D : ℕ} (h : Fin D → Bool) : IsBinarySeq (skewOfBool h) :=
  (isBinarySeq_skewExpand_iff (boolSeqToSign h)).mpr (isBinarySeq_boolSeqToSign h)

/-- Every `skewOfBool h` (for `D ≥ 1`) is skew-symmetric. -/
theorem isSkewSymmetricSeq_skewOfBool {D : ℕ} (hD : 1 ≤ D) (h : Fin D → Bool) :
    IsSkewSymmetricSeq (skewOfBool h) :=
  isSkewSymmetricSeq_skewExpand hD (boolSeqToSign h)

/-- Complementing all bits of `h` negates `skewOfBool h`. -/
theorem skewOfBool_not {D : ℕ} (h : Fin D → Bool) :
    skewOfBool (fun i ↦ !h i) = seqNeg (skewOfBool h) := by
  ext k
  rw [seqNeg_apply]
  by_cases hk : k.1 < D
  · rw [skewOfBool_lt _ hk, skewOfBool_lt _ hk, boolToSign_not]
  · rw [skewOfBool_ge _ (by omega), skewOfBool_ge _ (by omega), boolToSign_not, mul_neg]

/-- `skewOfBool` is injective. -/
theorem skewOfBool_injective {D : ℕ} : Function.Injective (skewOfBool (D := D)) := by
  intro h₁ h₂ heq
  ext i
  have hki := congrFun heq ⟨i.1, by omega⟩
  rw [skewOfBool_lt h₁ i.2, skewOfBool_lt h₂ i.2] at hki
  exact boolToSign_injective hki

/-- Explicit bijection between skew-symmetric binary sequences of odd length `2 * D - 1` and
Boolean bitstrings `Fin D → Bool` (`D = (L + 1) / 2`, Eq. 2). -/
def skewBinaryEquiv {D : ℕ} (hD : 1 ≤ D) :
    { x : Fin (2 * D - 1) → ℤ // IsBinarySeq x ∧ IsSkewSymmetricSeq x } ≃ (Fin D → Bool) where
  toFun x i := decide (x.1 ⟨i.1, by omega⟩ = -1)
  invFun h := ⟨skewOfBool h, isBinarySeq_skewOfBool h, isSkewSymmetricSeq_skewOfBool hD h⟩
  left_inv x := by
    apply Subtype.ext
    have hpref : boolSeqToSign (fun i : Fin D ↦ decide (x.1 ⟨i.1, by omega⟩ = -1)) =
        skewPrefix x.1 := by
      ext i
      rcases (isBinarySeq_iff.mp x.2.1) ⟨i.1, by omega⟩ with h1 | hm1
      · simp [h1]
      · simp [hm1]
    change skewExpand (boolSeqToSign _) = x.1
    rw [hpref, skewExpand_skewPrefix x.2.2]
  right_inv h := by
    ext i
    dsimp only
    simp only [skewOfBool_lt h (k := ⟨i.1, by omega⟩) i.2]
    cases hhi : h i <;> simp

/-- Underlying sequence of `(skewBinaryEquiv hD).symm h` is `skewOfBool h`. -/
@[simp]
theorem skewBinaryEquiv_symm_val {D : ℕ} (hD : 1 ≤ D) (h : Fin D → Bool) :
    ((skewBinaryEquiv hD).symm h).1 = skewOfBool h := by rfl

/-- Dimension reduction (Section 1, `main.tex:161`; Section 5, `main.tex:599`):
the skew-symmetric binary search space of odd length `L = 2 * D - 1` has exact cardinality `2 ^ D`,
reducing the full search space size `2 ^ (2 * D - 1)` by a factor of `2 ^ (D - 1)`. -/
theorem card_skewBinarySeq {D : ℕ} (hD : 1 ≤ D) :
    Nat.card { x : Fin (2 * D - 1) → ℤ // IsBinarySeq x ∧ IsSkewSymmetricSeq x } = 2 ^ D := by
  rw [Nat.card_congr (skewBinaryEquiv hD), Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]

/-- Exact factor of search-space reduction from the full binary space `2^(2D - 1)` to the
skew-symmetric subspace `2^D`. -/
theorem card_binarySeq_eq_mul_card_skewBinarySeq {D : ℕ} (hD : 1 ≤ D) :
    Nat.card { x : Fin (2 * D - 1) → ℤ // IsBinarySeq x } =
      2 ^ (D - 1) *
        Nat.card { x : Fin (2 * D - 1) → ℤ // IsBinarySeq x ∧ IsSkewSymmetricSeq x } := by
  rw [card_binarySeq, card_skewBinarySeq hD, ← pow_add]
  congr 1
  omega

/-- Existence of an optimal skew-symmetric binary sequence for every odd length `2 * D - 1 ≥ 3`
(`D ≥ 2`). -/
theorem exists_optimal_skewBinarySeq {D : ℕ} (hD : 2 ≤ D) :
    ∃ h : Fin D → Bool,
      (∀ y : Fin (2 * D - 1) → ℤ, IsBinarySeq y → IsSkewSymmetricSeq y →
        sidelobeEnergy (skewOfBool h) ≤ sidelobeEnergy y) ∧
      (∀ y : Fin (2 * D - 1) → ℤ, IsBinarySeq y → IsSkewSymmetricSeq y →
        golayMeritFactor y ≤ golayMeritFactor (skewOfBool h)) := by
  let f : (Fin D → Bool) → ℤ := fun h ↦ sidelobeEnergy (skewOfBool h)
  have hne : (Finset.univ : Finset (Fin D → Bool)).Nonempty :=
    ⟨fun _ ↦ false, Finset.mem_univ _⟩
  obtain ⟨h0, _, hmin⟩ := Finset.exists_min_image Finset.univ f hne
  have hD1 : 1 ≤ D := by omega
  have hL2 : 2 ≤ 2 * D - 1 := by omega
  have hopt : ∀ y : Fin (2 * D - 1) → ℤ, IsBinarySeq y → IsSkewSymmetricSeq y →
      sidelobeEnergy (skewOfBool h0) ≤ sidelobeEnergy y := by
    intro y hy hsk
    let hb := skewBinaryEquiv hD1 ⟨y, hy, hsk⟩
    have hy_eq : skewOfBool hb = y :=
      congrArg Subtype.val ((skewBinaryEquiv hD1).symm_apply_apply ⟨y, hy, hsk⟩)
    simpa [f, hy_eq] using hmin hb (Finset.mem_univ hb)
  refine ⟨h0, hopt, fun y hy hsk ↦ ?_⟩
  rw [golayMeritFactor_le_iff_sidelobeEnergy_ge hL2 hy (isBinarySeq_skewOfBool h0)]
  exact hopt y hy hsk

/-- For any skew-symmetric sequence of odd length `2 * D - 1`, all odd-lag autocorrelations vanish
(by Golay's theorem `IsSkewSymmetricSeq.aperiodicAutocorr_eq_zero_of_odd`), so the sidelobe energy
equals the sum over the `D - 1` even lags `2, 4, ..., 2 * (D - 1)`. -/
theorem sidelobeEnergy_eq_sum_even_lags {D : ℕ} {x : Fin (2 * D - 1) → ℤ}
    (hx : IsSkewSymmetricSeq x) :
    sidelobeEnergy x = ∑ m ∈ Finset.Ico 1 D, aperiodicAutocorr x (2 * m) ^ 2 := by
  rw [sidelobeEnergy_def]
  have hfilter :
      ∑ u ∈ Finset.Ico 1 (2 * D - 1), aperiodicAutocorr x u ^ 2 =
        ∑ u ∈ (Finset.Ico 1 (2 * D - 1)).filter Even, aperiodicAutocorr x u ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hev : Even u
    · simp [hev]
    · have hodd : Odd u := Nat.not_even_iff_odd.mp hev
      simp [hev, hx.aperiodicAutocorr_eq_zero_of_odd hodd]
  rw [hfilter]
  refine (Finset.sum_nbij (fun m ↦ 2 * m) ?_ ?_ ?_ ?_).symm
  · intro m hm
    rw [Finset.mem_Ico] at hm
    rw [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨by omega, by omega⟩, ⟨m, by omega⟩⟩
  · intro a _ b _ hab
    dsimp only at hab
    omega
  · intro u hu
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hu
    rcases hu.2 with ⟨m, rfl⟩
    refine ⟨m, ?_, by dsimp only; omega⟩
    rw [Finset.mem_coe, Finset.mem_Ico]
    omega
  · intro _ _
    rfl

/-! ### 3. Sidelobe Array and Hypercube Neighborhood (Section 3) -/

/-- The sidelobe array `C = (Ĉ_0(S_L), ..., Ĉ_{L-1}(S_L))` (Section 3, `main.tex:337-339`),
defined by `Ĉ_{L - k - 1}(S_L) = C_k(S_L)` for `k ∈ {0, ..., L - 1}`, i.e.
`Ĉ_j(S_L) = C_{L - 1 - j}(S_L)`. -/
def sidelobeArray {L : ℕ} {R : Type*} [Semiring R] (x : Fin L → R) : Fin L → R :=
  fun j ↦ aperiodicAutocorr x (L - 1 - j.1)

@[simp]
theorem sidelobeArray_apply {L : ℕ} {R : Type*} [Semiring R] (x : Fin L → R) (j : Fin L) :
    sidelobeArray x j = aperiodicAutocorr x (L - 1 - j.1) := by rfl

/-- Exact correspondence with the paper's indexing `Ĉ_{L - k - 1}(S_L) = C_k(S_L)`
(`main.tex:339`). -/
theorem sidelobeArray_sub_sub_one {L : ℕ} {R : Type*} [Semiring R] (x : Fin L → R) {k : ℕ}
    (hk : k < L) :
    sidelobeArray x ⟨L - 1 - k, by omega⟩ = aperiodicAutocorr x k := by
  have heq : L - 1 - (L - 1 - k) = k := by omega
  simp [heq]

/-- Energy computed directly from a sidelobe array by summing squares of all entries except the
mainlobe entry at index `L - 1` (Section 3, `CalculateEnergy`, `main.tex:353-354`). -/
def sidelobeEnergyFromArray {L : ℕ} {R : Type*} [CommRing R] (C : Fin L → R) : R :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ j.1 + 1 < L), C j ^ 2

/-- Equation lemma characterizing `sidelobeEnergyFromArray` as the sum of squared sidelobe entries
excluding the mainlobe index `L - 1`. -/
theorem sidelobeEnergyFromArray_eq {L : ℕ} {R : Type*} [CommRing R] (C : Fin L → R) :
    sidelobeEnergyFromArray C =
      ∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ j.1 + 1 < L), C j ^ 2 := by rfl

/-- `CalculateEnergy` on `sidelobeArray x` equals `CodingTheory.sidelobeEnergy x` identically. -/
theorem sidelobeEnergyFromArray_sidelobeArray {L : ℕ} {R : Type*} [CommRing R] (x : Fin L → R) :
    sidelobeEnergyFromArray (sidelobeArray x) = sidelobeEnergy x := by
  rw [sidelobeEnergyFromArray, sidelobeEnergy_def]
  refine Finset.sum_nbij (fun j : Fin L ↦ L - 1 - j.1) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_filter] at hj
    rw [Finset.mem_Ico]
    omega
  · intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_filter] at ha hb
    dsimp only at hab
    apply Fin.ext
    omega
  · intro k hk
    rw [Finset.mem_coe, Finset.mem_Ico] at hk
    refine ⟨⟨L - 1 - k, by omega⟩, ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by dsimp only; omega⟩
    · dsimp only
      omega
  · intro j _
    rfl

/-- Flip a single coordinate `p : Fin D` of a Boolean half-sequence `h : Fin D → Bool`,
producing a Hamming-distance-1 neighbor on the `D`-dimensional hypercube (Section 3, Eq. 3). -/
def flipBit {D : ℕ} (h : Fin D → Bool) (p : Fin D) : Fin D → Bool :=
  Function.update h p (!h p)

@[simp]
theorem flipBit_self {D : ℕ} (h : Fin D → Bool) (p : Fin D) :
    flipBit h p p = !h p := by
  simp [flipBit]

@[simp]
theorem flipBit_ne {D : ℕ} (h : Fin D → Bool) {p q : Fin D} (hpq : q ≠ p) :
    flipBit h p q = h q := by
  simp [flipBit, hpq]

@[simp]
theorem flipBit_flipBit {D : ℕ} (h : Fin D → Bool) (p : Fin D) :
    flipBit (flipBit h p) p = h := by
  ext q
  by_cases hqp : q = p
  · subst hqp; simp
  · simp [hqp]

/-- Flipping coordinate `p` always produces a distinct bitstring. -/
theorem flipBit_ne_self {D : ℕ} (h : Fin D → Bool) (p : Fin D) :
    flipBit h p ≠ h := by
  intro heq
  have h1 := congrFun heq p
  simp at h1

/-- Flipping coordinate `p` moves to an adjacent vertex in `SimpleGraph.hypercubeGraph D`. -/
theorem adj_hypercubeGraph_flipBit {D : ℕ} (h : Fin D → Bool) (p : Fin D) :
    (SimpleGraph.hypercubeGraph D).Adj h (flipBit h p) :=
  SimpleGraph.adj_hypercubeGraph_update h p (Bool.not_ne_self (h p))

/-- Flipping coordinate `p` has unit Hamming distance `d(h, flipBit h p) = 1` (Eq. 3). -/
theorem hammingDist_flipBit {D : ℕ} (h : Fin D → Bool) (p : Fin D) :
    hammingDist h (flipBit h p) = 1 :=
  SimpleGraph.hypercubeGraph_adj_iff_hammingDist_eq_one.mp (adj_hypercubeGraph_flipBit h p)

/-- Characterization of hypercube adjacency via `flipBit`: `h'` is adjacent to `h` in
`SimpleGraph.hypercubeGraph D` (equivalently `hammingDist h h' = 1`) iff `h' = flipBit h p`
for some `p : Fin D`. -/
theorem hypercubeGraph_adj_iff_exists_flipBit {D : ℕ} {h h' : Fin D → Bool} :
    (SimpleGraph.hypercubeGraph D).Adj h h' ↔ ∃ p : Fin D, h' = flipBit h p :=
  SimpleGraph.hypercubeGraph_adj_iff_exists_update_not

/-- Flipping distinct coordinates of `h` produces distinct neighbors. -/
theorem flipBit_injective_coord {D : ℕ} (h : Fin D → Bool) :
    Function.Injective (flipBit h) := by
  intro p q hpq
  by_contra hne
  have h1 := congrFun hpq p
  simp [hne] at h1

/-! ### 4. Hexadecimal Decoding of Skew-Symmetric Half-Sequences (Section 4.2, Table 1) -/

/-- Decode an unsigned integer `hexVal` (from a hexadecimal string in Table 1, `main.tex:489-493`)
into a length-`D` Boolean half-sequence, MSB-first: coordinate `i : Fin D` reads bit `D - 1 - i`
of `hexVal` (removing leading zeros beyond length `D`). -/
def decodeHexHalf (D hexVal : ℕ) : Fin D → Bool :=
  fun i ↦ Nat.testBit hexVal (D - 1 - i.1)

@[simp]
theorem decodeHexHalf_apply (D hexVal : ℕ) (i : Fin D) :
    decodeHexHalf D hexVal i = Nat.testBit hexVal (D - 1 - i.1) := by rfl

/-- Decode a hexadecimal half-sequence `hexVal` into the full skew-symmetric binary sequence of
odd length `2 * D - 1` (`0 ↦ +1`, `1 ↦ -1`, extended via Eq. 2). -/
def decodeHexSeq (D hexVal : ℕ) : Fin (2 * D - 1) → ℤ :=
  skewOfBool (decodeHexHalf D hexVal)

/-- Equation lemma: `decodeHexSeq D hexVal = skewOfBool (decodeHexHalf D hexVal)`. -/
theorem decodeHexSeq_eq (D hexVal : ℕ) :
    decodeHexSeq D hexVal = skewOfBool (decodeHexHalf D hexVal) := by rfl

/-- Every hexadecimal-decoded sequence is binary. -/
theorem isBinarySeq_decodeHexSeq (D hexVal : ℕ) :
    IsBinarySeq (decodeHexSeq D hexVal) :=
  isBinarySeq_skewOfBool (decodeHexHalf D hexVal)

/-- Every hexadecimal-decoded sequence of half-length `D ≥ 1` is skew-symmetric. -/
theorem isSkewSymmetricSeq_decodeHexSeq {D : ℕ} (hD : 1 ≤ D) (hexVal : ℕ) :
    IsSkewSymmetricSeq (decodeHexSeq D hexVal) :=
  isSkewSymmetricSeq_skewOfBool hD (decodeHexHalf D hexVal)

/-- Polarity invariance (`main.tex:492-493`: "each 0 of the binary string should be converted to +1
and each 1 to -1 or vice versa"): inverting the bit-to-sign convention negates the decoded
sequence and preserves both `sidelobeEnergy` and `golayMeritFactor`. -/
theorem decodeHexSeq_polarity_invariance (D hexVal : ℕ) :
    sidelobeEnergy (skewOfBool (fun i ↦ !decodeHexHalf D hexVal i)) =
      sidelobeEnergy (decodeHexSeq D hexVal) ∧
    golayMeritFactor (skewOfBool (fun i ↦ !decodeHexHalf D hexVal i)) =
      golayMeritFactor (decodeHexSeq D hexVal) := by
  rw [skewOfBool_not]
  exact ⟨sidelobeEnergy_seqNeg _, golayMeritFactor_seqNeg _⟩

end Papers.arxiv_2210_15962
