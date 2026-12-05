module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilias S. Kotsireas and Arne Winterhof,
   "Quaternary Legendre Pairs", arXiv:2212.10953 (dated 2022-12-21),
   https://arxiv.org/abs/2212.10953. Original paper copyright (c) 2022 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.LegendrePair
public import PaperLib.Combinatorics.HadamardMatrix.PlugIn
public import PaperLib.Combinatorics.LegendrePair.Autocorrelation
public import PaperLib.Combinatorics.LegendrePair.Defs
public import PaperLib.Combinatorics.LegendrePair.Hadamard
public import PaperLib.Combinatorics.LegendrePair.Quaternary
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Quaternary Legendre Pairs: Core Definitions and Canonical Carrier Bridges

Foundational definitions for Ilias S. Kotsireas and Arne Winterhof, *Quaternary Legendre Pairs*
(`arXiv:2212.10953`, Sections 1–2): periodic autocorrelation `paf`, positive-exponent discrete
Fourier transform `dftPos`, power spectral density `psd`, binary and quaternary sequences,
Legendre pairs (`IsLegendrePair`, `IsBinaryLegendrePair`, `IsQuaternaryLegendrePair`), sequence
lifts from `Fin ℓ` and `List (ℤ × ℤ)`, the open conjecture `QuaternaryLegendrePairConjecture`,
local abbreviations `IsBinaryHadamard`, `IsQuaternaryHadamard`, and `QuaternaryHadamardConjecture`,
and exact equivalence bridges to canonical `PaperLib` carriers
(`Combinatorics.IsLegendrePair`, `Combinatorics.KotsireasWinterhofConjecture`,
`LegendrePair.IsQuaternaryLegendrePair`, `LegendrePair.EvenQuaternaryLegendrePairConjecture`,
`ZMod.posDFT`, `ZMod.powerSpectralDensity`, `ZMod.IsQuaternaryLegendrePair`,
`Combinatorics.IsBinaryHadamard`, `Matrix.IsQuaternaryHadamard`, and
`Matrix.QuaternaryHadamardConjecture`).
-/

public section

namespace Papers.arxiv_2212_10953

open ZMod
open scoped BigOperators ComplexConjugate

/-! ### Periodic Autocorrelation Function (PAF) -/

section Paf

variable {ℓ : ℕ} [NeZero ℓ]

/-- The periodic autocorrelation function `PAF(A, s) = ∑ j, A j * star (A (j + s))` of a
periodic complex sequence `A : ZMod ℓ → ℂ` at lag `s : ZMod ℓ`, defined as
`Combinatorics.periodicAutocorr`. -/
public abbrev paf (A : ZMod ℓ → ℂ) (s : ZMod ℓ) : ℂ :=
  Combinatorics.periodicAutocorr A s

/-- Definitional unfolding of `paf`. -/
theorem paf_def (A : ZMod ℓ → ℂ) (s : ZMod ℓ) :
    paf A s = ∑ j : ZMod ℓ, A j * star (A (j + s)) := rfl

/-- Negating the lag conjugates the periodic autocorrelation function. -/
theorem paf_neg (A : ZMod ℓ → ℂ) (s : ZMod ℓ) : paf A (-s) = star (paf A s) :=
  Combinatorics.periodicAutocorr_neg A s

/-- Symmetry of `paf` at complementary cast lags `ℓ - s` and `s` for `s ≤ ℓ`. -/
theorem paf_sub_cast (A : ZMod ℓ → ℂ) {s : ℕ} (hs : s ≤ ℓ) :
    paf A ((ℓ - s : ℕ) : ZMod ℓ) = star (paf A (s : ZMod ℓ)) := by
  rw [Nat.cast_sub hs, natCast_self, zero_sub, paf_neg]

/-- Zero-lag periodic autocorrelation expressed directly as a sum of products with conjugates. -/
theorem paf_zero_eq_sum_mul_star (A : ZMod ℓ → ℂ) :
    paf A 0 = ∑ j : ZMod ℓ, A j * star (A j) := by
  simp [paf_def]

/-- Zero-lag periodic autocorrelation equals the squared Euclidean norm of `A`. -/
theorem paf_zero (A : ZMod ℓ → ℂ) :
    paf A 0 = ((∑ j : ZMod ℓ, ‖A j‖ ^ 2 : ℝ) : ℂ) := by
  rw [paf_zero_eq_sum_mul_star, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simpa [Complex.normSq_eq_norm_sq] using Complex.mul_conj (A j)

/-- Zero-lag periodic autocorrelation of a unit-modulus sequence equals its length `ℓ`. -/
theorem paf_zero_of_norm_eq_one {A : ZMod ℓ → ℂ} (hA : ∀ j : ZMod ℓ, ‖A j‖ = 1) :
    paf A 0 = (ℓ : ℂ) := by
  rw [paf_zero]
  simp [hA, ZMod.card]

/-- Scaling a sequence by `c : ℂ` scales its periodic autocorrelation by `c * star c`. -/
theorem paf_const_mul_eq (c : ℂ) (A : ZMod ℓ → ℂ) (s : ZMod ℓ) :
    paf (fun j ↦ c * A j) s = (c * star c) * paf A s :=
  Combinatorics.periodicAutocorr_const_mul c A s

/-- Scaling a sequence by a unit-modulus constant preserves its periodic autocorrelation. -/
theorem paf_const_mul {c : ℂ} (hc : ‖c‖ = 1) (A : ZMod ℓ → ℂ) (s : ZMod ℓ) :
    paf (fun j ↦ c * A j) s = paf A s := by
  have hmul : c * star c = 1 := by
    have h := Complex.mul_conj c
    rw [Complex.normSq_eq_norm_sq, hc, one_pow, Complex.ofReal_one] at h
    exact h
  rw [paf_const_mul_eq, hmul, one_mul]

/-- Entrywise complex conjugation conjugates the periodic autocorrelation function. -/
theorem paf_star (A : ZMod ℓ → ℂ) (s : ZMod ℓ) :
    paf (fun j ↦ star (A j)) s = star (paf A s) := by
  simp only [paf_def, star_sum, star_mul', star_star]

/-- The sum of `paf A s` over all lags `s : ZMod ℓ` equals `‖∑ j, A j‖ ^ 2`. -/
theorem sum_paf_eq_norm_sq_sum (A : ZMod ℓ → ℂ) :
    ∑ s : ZMod ℓ, paf A s = (‖∑ j : ZMod ℓ, A j‖ ^ 2 : ℂ) := by
  simp only [paf_def]
  rw [Finset.sum_comm]
  have hinner (j : ZMod ℓ) :
      ∑ s : ZMod ℓ, A j * star (A (j + s)) = A j * star (∑ t : ZMod ℓ, A t) := by
    rw [← Finset.mul_sum, star_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.addLeft j) _ _ fun s ↦ ?_
    rfl
  simp_rw [hinner, ← Finset.sum_mul]
  simpa [Complex.normSq_eq_norm_sq] using Complex.mul_conj (∑ j : ZMod ℓ, A j)

end Paf

/-! ### Positive-Exponent Discrete Fourier Transform (`dftPos`) and PSD (`psd`) -/

section FourierAndPsd

variable {ℓ : ℕ} [NeZero ℓ]

/-- Star of `ZMod.stdAddChar x` is `ZMod.stdAddChar (-x)`. -/
theorem star_stdAddChar (x : ZMod ℓ) : star (stdAddChar x) = stdAddChar (-x) := by
  have hnorm : ‖stdAddChar x‖ = 1 := (stdAddChar (N := ℓ)).norm_apply x
  have hmul : stdAddChar x * star (stdAddChar x) = 1 := by
    simpa [Complex.normSq_eq_norm_sq, hnorm] using Complex.mul_conj (stdAddChar x)
  have hmul' : stdAddChar x * stdAddChar (-x) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  exact mul_left_cancel₀ (by intro h0; simp [h0] at hmul) (hmul.trans hmul'.symm)

/-- Convert a sum over `ZMod ℓ` (`ℓ ≠ 0`) to a `Finset.range ℓ` sum. -/
theorem sum_zmod_eq_sum_range {M : Type*} [AddCommMonoid M] (f : ZMod ℓ → M) :
    ∑ j : ZMod ℓ, f j = ∑ j ∈ Finset.range ℓ, f (j : ZMod ℓ) := by
  have hsum : ∑ j : ZMod ℓ, f j = ∑ j : Fin ℓ, f (j.1 : ZMod ℓ) := by
    refine (Fintype.sum_equiv (finEquiv ℓ).toEquiv _ _ fun j ↦ ?_).symm
    cases ℓ with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ m =>
      change f (j.1 : ZMod (m + 1)) = f j
      congr 1
      exact Fin.cast_val_eq_self j
  rw [hsum, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ f (k : ZMod ℓ)) ℓ]

/-- The positive-exponent discrete Fourier transform
`DFT(A, s) = ∑ j, A j * ZMod.stdAddChar (j * s)`, defined via `ZMod.posDFT`. -/
public noncomputable abbrev dftPos (A : ZMod ℓ → ℂ) (s : ZMod ℓ) : ℂ :=
  ZMod.posDFT A s

/-- Definitional unfolding of `dftPos`. -/
theorem dftPos_def (A : ZMod ℓ → ℂ) (s : ZMod ℓ) :
    dftPos A s = ∑ j : ZMod ℓ, A j * stdAddChar (j * s) := by
  rw [dftPos, ZMod.posDFT_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm]

/-- Relationship between `dftPos` and Mathlib's negative-exponent `ZMod.dft`. -/
theorem dftPos_eq_dft_neg (A : ZMod ℓ → ℂ) (s : ZMod ℓ) : dftPos A s = dft A (-s) := by
  rw [dftPos_def, dft_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_eq_mul, mul_neg, neg_neg, mul_comm]

/-- Evaluating `dftPos` at frequency `0` gives the sum of all entries of `A`. -/
@[grind =]
theorem dftPos_zero (A : ZMod ℓ → ℂ) : dftPos A 0 = ∑ j : ZMod ℓ, A j := by
  simp

/-- Exponential expansion of `dftPos` using `Complex.exp (2 * π * I * j * s / ℓ)`. -/
theorem dftPos_eq_sum_exp (A : ZMod ℓ → ℂ) (s : ZMod ℓ) :
    dftPos A s =
      ∑ j : ZMod ℓ,
        A j * Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) * (s.val : ℂ) / ℓ) := by
  rw [dftPos_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcast : ((j.val * s.val : ℤ) : ZMod ℓ) = j * s := by
    push_cast
    rw [natCast_zmod_val, natCast_zmod_val]
  rw [← hcast, stdAddChar_coe]
  push_cast
  ring_nf

/-- Exponential expansion of `dftPos` at a natural-number frequency as a `Finset.range ℓ` sum. -/
theorem dftPos_natCast_eq_sum_range (A : ZMod ℓ → ℂ) (s : ℕ) :
    dftPos A (s : ZMod ℓ) =
      ∑ j ∈ Finset.range ℓ,
        A (j : ZMod ℓ) * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (s : ℂ) / ℓ) := by
  rw [dftPos_def, sum_zmod_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcast : (((j * s : ℕ) : ℤ) : ZMod ℓ) = (j : ZMod ℓ) * (s : ZMod ℓ) := by push_cast; rfl
  rw [← hcast, stdAddChar_coe]
  push_cast
  ring_nf

/-- Conjugate-negation duality of `dftPos`. -/
theorem dftPos_conj_neg (A : ZMod ℓ → ℂ) (s : ZMod ℓ) :
    dftPos A s = star (dftPos (fun j ↦ star (A j)) (-s)) := by
  rw [dftPos_def, dftPos_def, star_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [star_mul', star_star, star_stdAddChar, mul_neg, neg_neg]

/-- The power spectral density `PSD(A, s) = ‖DFT(A, s)‖ ^ 2`, defined via
`ZMod.powerSpectralDensity`. -/
public noncomputable abbrev psd (A : ZMod ℓ → ℂ) (s : ZMod ℓ) : ℝ :=
  ZMod.powerSpectralDensity A s

/-- Definitional unfolding of `psd`. -/
theorem psd_def (A : ZMod ℓ → ℂ) (s : ZMod ℓ) : psd A s = ‖dftPos A s‖ ^ 2 := by
  rw [psd, ZMod.powerSpectralDensity_apply, Complex.normSq_eq_norm_sq]

/-- Power spectral density values are nonnegative. -/
theorem psd_nonneg (A : ZMod ℓ → ℂ) (s : ZMod ℓ) : 0 ≤ psd A s :=
  ZMod.powerSpectralDensity_nonneg A s

/-- Zero-frequency power spectral density equals `‖∑ j, A j‖ ^ 2`. -/
@[grind =]
theorem psd_zero (A : ZMod ℓ → ℂ) : psd A 0 = ‖∑ j : ZMod ℓ, A j‖ ^ 2 := by
  rw [psd_def, dftPos_zero]

/-- Conjugate-negation invariance of `psd`. -/
theorem psd_conj_neg (A : ZMod ℓ → ℂ) (s : ZMod ℓ) :
    psd (fun j ↦ star (A j)) (-s) = psd A s := by
  rw [psd_def, psd_def, dftPos_conj_neg A s, norm_star]

end FourierAndPsd

/-! ### Binary and Quaternary Sequences (Canonical `Combinatorics` Carriers) -/

section Sequences

/-- A periodic sequence `A : ZMod ℓ → ℂ` is binary if every entry lies in `{1, -1}`, defined via
`Combinatorics.IsBinarySeq`. -/
public abbrev IsBinarySeq {ℓ : ℕ} (A : ZMod ℓ → ℂ) : Prop :=
  Combinatorics.IsBinarySeq A

/-- Definitional equality for `IsBinarySeq`. -/
theorem isBinarySeq_def {ℓ : ℕ} (A : ZMod ℓ → ℂ) :
    IsBinarySeq A = (∀ j : ZMod ℓ, A j = 1 ∨ A j = -1) := rfl

/-- Characterization of `IsBinarySeq`. -/
theorem isBinarySeq_iff {ℓ : ℕ} (A : ZMod ℓ → ℂ) :
    IsBinarySeq A ↔ ∀ j : ZMod ℓ, A j = 1 ∨ A j = -1 := Iff.rfl

/-- A periodic sequence `A : ZMod ℓ → ℂ` is quaternary if every entry lies in `{1, i, -1, -i}`,
defined via `Combinatorics.IsQuaternarySeq`. -/
public abbrev IsQuaternarySeq {ℓ : ℕ} (A : ZMod ℓ → ℂ) : Prop :=
  Combinatorics.IsQuaternarySeq A

/-- Definitional equality for `IsQuaternarySeq`. -/
theorem isQuaternarySeq_def {ℓ : ℕ} (A : ZMod ℓ → ℂ) :
    IsQuaternarySeq A =
      (∀ j : ZMod ℓ, A j = 1 ∨ A j = Complex.I ∨ A j = -1 ∨ A j = -Complex.I) := rfl

/-- Characterization of `IsQuaternarySeq` matching `{-1, 1, -i, i}`. -/
theorem isQuaternarySeq_iff {ℓ : ℕ} (A : ZMod ℓ → ℂ) :
    IsQuaternarySeq A ↔
      ∀ j : ZMod ℓ, A j = -1 ∨ A j = 1 ∨ A j = -Complex.I ∨ A j = Complex.I := by
  refine forall_congr' fun j ↦ ?_
  tauto

/-- Set-membership characterization of `IsQuaternarySeq`. -/
theorem isQuaternarySeq_iff_mem {ℓ : ℕ} (A : ZMod ℓ → ℂ) :
    IsQuaternarySeq A ↔ ∀ j : ZMod ℓ, A j ∈ ({-1, 1, -Complex.I, Complex.I} : Set ℂ) := by
  rw [isQuaternarySeq_iff]
  simp [Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Equivalence between `IsQuaternarySeq` and `Matrix.IsQuaternaryEntry`. -/
theorem isQuaternarySeq_iff_isQuaternaryEntry {ℓ : ℕ} (A : ZMod ℓ → ℂ) :
    IsQuaternarySeq A ↔ ∀ j : ZMod ℓ, Matrix.IsQuaternaryEntry (A j) := by
  refine forall_congr' fun j ↦ ?_
  rw [Matrix.isQuaternaryEntry_iff]
  tauto

/-- Every binary sequence is a quaternary sequence. -/
theorem isQuaternarySeq_of_isBinarySeq {ℓ : ℕ} {A : ZMod ℓ → ℂ} (hA : IsBinarySeq A) :
    IsQuaternarySeq A :=
  Combinatorics.IsBinarySeq.isQuaternarySeq hA

/-- Every entry of a quaternary sequence has modulus `1`. -/
theorem IsQuaternarySeq.norm_eq_one {ℓ : ℕ} {A : ZMod ℓ → ℂ} (hA : IsQuaternarySeq A)
    (j : ZMod ℓ) : ‖A j‖ = 1 := by
  rcases hA j with h | h | h | h <;> simp [h]

/-- Every entry of a quaternary sequence satisfies `A j * star (A j) = 1`. -/
theorem IsQuaternarySeq.mul_star_self {ℓ : ℕ} {A : ZMod ℓ → ℂ} (hA : IsQuaternarySeq A)
    (j : ZMod ℓ) : A j * star (A j) = 1 :=
  Combinatorics.IsQuaternarySeq.mul_star_self hA j

/-- The zero-lag periodic autocorrelation of a quaternary sequence of length `ℓ ≠ 0` equals `ℓ`. -/
theorem IsQuaternarySeq.paf_zero {ℓ : ℕ} [NeZero ℓ] {A : ZMod ℓ → ℂ}
    (hA : IsQuaternarySeq A) : paf A 0 = ℓ := by
  simpa [paf, ZMod.card] using Combinatorics.periodicAutocorr_zero_of_isQuaternarySeq hA

/-- Multiplying a quaternary sequence by an element of `{-1, 1, -i, i}` preserves
`IsQuaternarySeq`. -/
theorem IsQuaternarySeq.const_mul {ℓ : ℕ} {A : ZMod ℓ → ℂ} (hA : IsQuaternarySeq A)
    {c : ℂ} (hc : c = -1 ∨ c = 1 ∨ c = -Complex.I ∨ c = Complex.I) :
    IsQuaternarySeq (fun j ↦ c * A j) :=
  Combinatorics.IsQuaternarySeq.const_mul hA (by simp [Set.mem_insert_iff]; tauto)

/-- Entrywise complex conjugation preserves `IsQuaternarySeq`. -/
theorem IsQuaternarySeq.star {ℓ : ℕ} {A : ZMod ℓ → ℂ} (hA : IsQuaternarySeq A) :
    IsQuaternarySeq (fun j ↦ star (A j)) := fun j ↦ by
  rcases hA j with h | h | h | h <;> simp [h]

/-- Every quaternary sequence lifts entrywise to units of the Gaussian integers `ℤ[i]`. -/
theorem IsQuaternarySeq.exists_gaussianInt {ℓ : ℕ} {A : ZMod ℓ → ℂ}
    (hA : IsQuaternarySeq A) :
    ∃ g : ZMod ℓ → GaussianInt, (∀ j, A j = (g j : ℂ)) ∧ (∀ j, IsUnit (g j)) := by
  have hpoint : ∀ j : ZMod ℓ, ∃ g : GaussianInt, A j = (g : ℂ) ∧ IsUnit g := by
    intro j
    rcases hA j with h | h | h | h
    · exact ⟨1, by simp [h], isUnit_one⟩
    · exact ⟨⟨0, 1⟩, by simp [h, GaussianInt.toComplex_def'],
        isUnit_iff_exists_inv.mpr ⟨⟨0, -1⟩, by ext <;> simp⟩⟩
    · exact ⟨-1, by simp [h], isUnit_iff_exists_inv.mpr ⟨-1, by simp⟩⟩
    · exact ⟨⟨0, -1⟩, by simp [h, GaussianInt.toComplex_def'],
        isUnit_iff_exists_inv.mpr ⟨⟨0, 1⟩, by ext <;> simp⟩⟩
  exact ⟨fun j ↦ (hpoint j).choose, fun j ↦ (hpoint j).choose_spec.1,
    fun j ↦ (hpoint j).choose_spec.2⟩

end Sequences

/-! ### Legendre Pairs and Open Conjectures -/

section LegendrePairs

variable {ℓ : ℕ} [NeZero ℓ]

omit [NeZero ℓ] in
private lemma val_pos_of_ne_zero {s : ZMod ℓ} (hs : s ≠ 0) : 0 < s.val := by
  rw [Nat.pos_iff_ne_zero]
  exact fun h0 ↦ hs ((val_eq_zero s).mp h0)

omit [NeZero ℓ] in
private lemma natCast_ne_zero_of_pos_lt {s : ℕ} (hs1 : 1 ≤ s) (hs2 : s < ℓ) :
    (s : ZMod ℓ) ≠ 0 := by
  intro h0
  have hv := congrArg ZMod.val h0
  rw [val_natCast_of_lt hs2, val_zero] at hv
  omega

/-- A pair `(A, B)` of periodic complex sequences of length `ℓ ≠ 0` is a Legendre pair if
`PAF(A, s) + PAF(B, s) = -2` for all lags `s = 1, ..., ⌊ℓ / 2⌋`. -/
@[expose] def IsLegendrePair (A B : ZMod ℓ → ℂ) : Prop :=
  ∀ s ∈ Finset.Icc 1 (ℓ / 2), paf A (s : ZMod ℓ) + paf B (s : ZMod ℓ) = -2

/-- Definitional equality for `IsLegendrePair`. -/
theorem isLegendrePair_def (A B : ZMod ℓ → ℂ) :
    IsLegendrePair A B =
      (∀ s ∈ Finset.Icc 1 (ℓ / 2), paf A (s : ZMod ℓ) + paf B (s : ZMod ℓ) = -2) := rfl

/-- Characterization of `IsLegendrePair`. -/
theorem isLegendrePair_iff (A B : ZMod ℓ → ℂ) :
    IsLegendrePair A B ↔
      ∀ s ∈ Finset.Icc 1 (ℓ / 2), paf A (s : ZMod ℓ) + paf B (s : ZMod ℓ) = -2 := Iff.rfl

/-- Extension of `IsLegendrePair` to all nonzero lags in `ZMod ℓ`. -/
theorem isLegendrePair_iff_forall_ne_zero (A B : ZMod ℓ → ℂ) :
    IsLegendrePair A B ↔ ∀ s : ZMod ℓ, s ≠ 0 → paf A s + paf B s = -2 := by
  constructor
  · intro h s hs
    have hk_pos := val_pos_of_ne_zero hs
    have hk_lt := s.val_lt
    by_cases hle : s.val ≤ ℓ / 2
    · simpa [natCast_zmod_val] using h s.val (Finset.mem_Icc.mpr ⟨hk_pos, hle⟩)
    · have hc := h (ℓ - s.val) (Finset.mem_Icc.mpr (by omega))
      rw [paf_sub_cast A hk_lt.le, paf_sub_cast B hk_lt.le, natCast_zmod_val] at hc
      simpa [star_add, star_star] using congrArg star hc
  · intro h s hs
    rw [Finset.mem_Icc] at hs
    have hpos : 0 < ℓ := NeZero.pos ℓ
    exact h (s : ZMod ℓ) (natCast_ne_zero_of_pos_lt hs.1 (by omega))

/-- Characterization of `IsLegendrePair` over all lags `1 ≤ s ≤ ℓ - 1`. -/
theorem isLegendrePair_iff_Icc_pred (A B : ZMod ℓ → ℂ) :
    IsLegendrePair A B ↔
      ∀ s ∈ Finset.Icc 1 (ℓ - 1), paf A (s : ZMod ℓ) + paf B (s : ZMod ℓ) = -2 := by
  rw [isLegendrePair_iff_forall_ne_zero]
  constructor
  · intro h s hs
    rw [Finset.mem_Icc] at hs
    have hpos : 0 < ℓ := NeZero.pos ℓ
    exact h (s : ZMod ℓ) (natCast_ne_zero_of_pos_lt hs.1 (by omega))
  · intro h s hs
    have hk_pos := val_pos_of_ne_zero hs
    have hk_le := Nat.le_sub_one_of_lt s.val_lt
    simpa [natCast_zmod_val] using h s.val (Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩)

/-- Symmetry of `IsLegendrePair`. -/
theorem IsLegendrePair.symm {A B : ZMod ℓ → ℂ} (h : IsLegendrePair A B) :
    IsLegendrePair B A := fun s hs ↦ by
  rw [add_comm]
  exact h s hs

/-- Scaling the left sequence of a Legendre pair by a unit-modulus constant preserves
`IsLegendrePair`. -/
theorem IsLegendrePair.const_mul_left {A B : ZMod ℓ → ℂ} (h : IsLegendrePair A B)
    {c : ℂ} (hc : ‖c‖ = 1) : IsLegendrePair (fun j ↦ c * A j) B := fun s hs ↦ by
  rw [paf_const_mul hc]
  exact h s hs

/-- Scaling the right sequence of a Legendre pair by a unit-modulus constant preserves
`IsLegendrePair`. -/
theorem IsLegendrePair.const_mul_right {A B : ZMod ℓ → ℂ} (h : IsLegendrePair A B)
    {c : ℂ} (hc : ‖c‖ = 1) : IsLegendrePair A (fun j ↦ c * B j) := fun s hs ↦ by
  rw [paf_const_mul hc]
  exact h s hs

/-- Entrywise complex conjugation preserves `IsLegendrePair`. -/
theorem IsLegendrePair.star {A B : ZMod ℓ → ℂ} (h : IsLegendrePair A B) :
    IsLegendrePair (fun j ↦ star (A j)) (fun j ↦ star (B j)) := fun s hs ↦ by
  rw [paf_star, paf_star, ← star_add, h s hs]
  norm_num

/-- A pair `(A, B)` of periodic complex sequences of length `ℓ ≠ 0` is a binary Legendre pair if
both `A` and `B` are binary sequences and `(A, B)` is a Legendre pair. -/
@[expose] def IsBinaryLegendrePair (A B : ZMod ℓ → ℂ) : Prop :=
  IsBinarySeq A ∧ IsBinarySeq B ∧ IsLegendrePair A B

/-- Definitional equality for `IsBinaryLegendrePair`. -/
theorem isBinaryLegendrePair_def (A B : ZMod ℓ → ℂ) :
    IsBinaryLegendrePair A B = (IsBinarySeq A ∧ IsBinarySeq B ∧ IsLegendrePair A B) := rfl

/-- Characterization of `IsBinaryLegendrePair`. -/
theorem isBinaryLegendrePair_iff (A B : ZMod ℓ → ℂ) :
    IsBinaryLegendrePair A B ↔ IsBinarySeq A ∧ IsBinarySeq B ∧ IsLegendrePair A B := Iff.rfl

/-- A pair `(A, B)` of periodic complex sequences of length `ℓ ≠ 0` is a quaternary Legendre pair
if both `A` and `B` are quaternary sequences and `(A, B)` is a Legendre pair. -/
@[expose] def IsQuaternaryLegendrePair (A B : ZMod ℓ → ℂ) : Prop :=
  IsQuaternarySeq A ∧ IsQuaternarySeq B ∧ IsLegendrePair A B

/-- Definitional equality for `IsQuaternaryLegendrePair`. -/
theorem isQuaternaryLegendrePair_def (A B : ZMod ℓ → ℂ) :
    IsQuaternaryLegendrePair A B =
      (IsQuaternarySeq A ∧ IsQuaternarySeq B ∧ IsLegendrePair A B) := rfl

/-- Characterization of `IsQuaternaryLegendrePair`. -/
theorem isQuaternaryLegendrePair_iff (A B : ZMod ℓ → ℂ) :
    IsQuaternaryLegendrePair A B ↔
      IsQuaternarySeq A ∧ IsQuaternarySeq B ∧ IsLegendrePair A B := Iff.rfl

end LegendrePairs

/-! ### Sequence Lifts (`Fin ℓ`, `List (ℤ × ℤ)`) and Canonical Carrier Bridges -/

section LiftsAndBridges

/-- Lift a finite sequence `v : Fin ℓ → ℂ` (`ℓ ≠ 0`) to a periodic sequence `ZMod ℓ → ℂ`. -/
@[expose] def ofFinSeq {ℓ : ℕ} [NeZero ℓ] (v : Fin ℓ → ℂ) : ZMod ℓ → ℂ :=
  fun j ↦ v ⟨j.val, j.val_lt⟩

/-- Definitional unfolding of `ofFinSeq`. -/
theorem ofFinSeq_def {ℓ : ℕ} [NeZero ℓ] (v : Fin ℓ → ℂ) :
    ofFinSeq v = fun j ↦ v ⟨j.val, j.val_lt⟩ := rfl

/-- Pointwise evaluation formula for `ofFinSeq`. -/
@[simp, grind =]
theorem ofFinSeq_apply {ℓ : ℕ} [NeZero ℓ] (v : Fin ℓ → ℂ) (j : ZMod ℓ) :
    ofFinSeq v j = v ⟨j.val, j.val_lt⟩ := rfl

/-- Evaluation of `ofFinSeq` at a natural-number cast in `ZMod ℓ`. -/
theorem ofFinSeq_natCast {ℓ : ℕ} [NeZero ℓ] (v : Fin ℓ → ℂ) (k : ℕ) :
    ofFinSeq v (k : ZMod ℓ) = v ⟨k % ℓ, Nat.mod_lt k (NeZero.pos ℓ)⟩ := by
  simp [ofFinSeq_apply, val_natCast]

/-- Evaluation of `ofFinSeq` at a natural number `k < ℓ`. -/
theorem ofFinSeq_natCast_of_lt {ℓ : ℕ} [NeZero ℓ] (v : Fin ℓ → ℂ) {k : ℕ} (hk : k < ℓ) :
    ofFinSeq v (k : ZMod ℓ) = v ⟨k, hk⟩ := by
  simp [Nat.mod_eq_of_lt hk]

/-- Restrict a periodic sequence `A : ZMod ℓ → ℂ` to a finite sequence `Fin ℓ → ℂ`. -/
@[expose] def seqToFin {ℓ : ℕ} (A : ZMod ℓ → ℂ) : Fin ℓ → ℂ :=
  fun j ↦ A (j.1 : ZMod ℓ)

/-- Definitional unfolding of `seqToFin`. -/
theorem seqToFin_def {ℓ : ℕ} (A : ZMod ℓ → ℂ) :
    seqToFin A = fun j ↦ A (j.1 : ZMod ℓ) := rfl

/-- Pointwise evaluation of `seqToFin`. -/
@[simp, grind =]
theorem seqToFin_apply {ℓ : ℕ} (A : ZMod ℓ → ℂ) (j : Fin ℓ) :
    seqToFin A j = A (j.1 : ZMod ℓ) := rfl

/-- `seqToFin` is a left inverse to `ofFinSeq`. -/
@[simp]
theorem seqToFin_ofFinSeq {ℓ : ℕ} [NeZero ℓ] (v : Fin ℓ → ℂ) :
    seqToFin (ofFinSeq v) = v := by
  ext j
  simp [val_natCast_of_lt j.isLt]

/-- `ofFinSeq` is a left inverse to `seqToFin`. -/
@[simp]
theorem ofFinSeq_seqToFin {ℓ : ℕ} [NeZero ℓ] (A : ZMod ℓ → ℂ) :
    ofFinSeq (seqToFin A) = A := by
  funext j
  simp

/-- Lift a list `xs : List (ℤ × ℤ)` of integer pairs `(a, b)` representing `a + b i` to a
periodic sequence `ZMod ℓ → ℂ`, padding out-of-bounds indices with `0`. -/
@[expose] def ofListSeq (ℓ : ℕ) (xs : List (ℤ × ℤ)) : ZMod ℓ → ℂ :=
  fun j ↦
    let p : ℤ × ℤ := xs[j.val]?.getD (0, 0)
    (p.1 : ℂ) + (p.2 : ℂ) * Complex.I

/-- Definitional unfolding of `ofListSeq`. -/
theorem ofListSeq_def (ℓ : ℕ) (xs : List (ℤ × ℤ)) :
    ofListSeq ℓ xs = fun j ↦
      let p : ℤ × ℤ := xs[j.val]?.getD (0, 0)
      (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := rfl

/-- Pointwise evaluation formula for `ofListSeq`. -/
@[grind =]
theorem ofListSeq_apply (ℓ : ℕ) (xs : List (ℤ × ℤ)) (j : ZMod ℓ) :
    ofListSeq ℓ xs j =
      let p : ℤ × ℤ := xs[j.val]?.getD (0, 0)
      (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := rfl

/-- Evaluation of `ofListSeq` at a natural-number cast in `ZMod ℓ`. -/
@[simp]
theorem ofListSeq_natCast (ℓ : ℕ) (xs : List (ℤ × ℤ)) (k : ℕ) :
    ofListSeq ℓ xs (k : ZMod ℓ) =
      let p : ℤ × ℤ := xs[k % ℓ]?.getD (0, 0)
      (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
  simp [ofListSeq_apply, val_natCast]

/-- Evaluation of `ofListSeq` at `0 : ZMod ℓ`. -/
@[simp]
theorem ofListSeq_zero (ℓ : ℕ) (xs : List (ℤ × ℤ)) :
    ofListSeq ℓ xs 0 =
      let p : ℤ × ℤ := xs[0]?.getD (0, 0)
      (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
  simp [ofListSeq_apply]

/-- Evaluation of `ofListSeq` at a natural number `k < ℓ`. -/
theorem ofListSeq_natCast_of_lt (ℓ : ℕ) (xs : List (ℤ × ℤ)) {k : ℕ} (hk : k < ℓ) :
    ofListSeq ℓ xs (k : ZMod ℓ) =
      let p : ℤ × ℤ := xs[k]?.getD (0, 0)
      (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
  simp [Nat.mod_eq_of_lt hk]

/-- First sequence `A = [1, -1]` of the length-`2` quaternary Legendre pair example. -/
@[expose] def exTwoA : ZMod 2 → ℂ :=
  ofListSeq 2 [(1, 0), (-1, 0)]

/-- Definitional unfolding of `exTwoA`. -/
theorem exTwoA_def : exTwoA = ofListSeq 2 [(1, 0), (-1, 0)] := rfl

/-- Second sequence `B = [1, i]` of the length-`2` quaternary Legendre pair example. -/
@[expose] def exTwoB : ZMod 2 → ℂ :=
  ofListSeq 2 [(1, 0), (0, 1)]

/-- Definitional unfolding of `exTwoB`. -/
theorem exTwoB_def : exTwoB = ofListSeq 2 [(1, 0), (0, 1)] := rfl

/-- Non-binary odd-length quaternary witness `A = [1, 1, -1]` of length `3`. -/
@[expose] def oddExThreeA : ZMod 3 → ℂ :=
  ofListSeq 3 [(1, 0), (1, 0), (-1, 0)]

/-- Definitional unfolding of `oddExThreeA`. -/
theorem oddExThreeA_def : oddExThreeA = ofListSeq 3 [(1, 0), (1, 0), (-1, 0)] := rfl

/-- Non-binary odd-length quaternary witness `B = [i, -i, i]` of length `3`. -/
@[expose] def oddExThreeB : ZMod 3 → ℂ :=
  ofListSeq 3 [(0, 1), (0, -1), (0, 1)]

/-- Definitional unfolding of `oddExThreeB`. -/
theorem oddExThreeB_def : oddExThreeB = ofListSeq 3 [(0, 1), (0, -1), (0, 1)] := rfl

/-- **Quaternary Legendre Pair Conjecture**: every positive even length `ℓ` admits a quaternary
Legendre pair `(A, B)` of length `ℓ`. Open conjecture stated in Ilias S. Kotsireas and
Arne Winterhof, *Quaternary Legendre Pairs*, arXiv:2212.10953 (2022). -/
@[expose] def QuaternaryLegendrePairConjecture : Prop :=
  ∀ (ℓ : ℕ) [NeZero ℓ], Even ℓ →
    ∃ A B : ZMod ℓ → ℂ, IsQuaternarySeq A ∧ IsQuaternarySeq B ∧ IsLegendrePair A B

/-- Definitional equality for `QuaternaryLegendrePairConjecture`. -/
theorem quaternaryLegendrePairConjecture_def :
    QuaternaryLegendrePairConjecture =
      (∀ (ℓ : ℕ) [NeZero ℓ], Even ℓ →
        ∃ A B : ZMod ℓ → ℂ, IsQuaternarySeq A ∧ IsQuaternarySeq B ∧ IsLegendrePair A B) := rfl

/-- Characterization of `QuaternaryLegendrePairConjecture`. -/
theorem quaternaryLegendrePairConjecture_iff :
    QuaternaryLegendrePairConjecture ↔
      ∀ (ℓ : ℕ) [NeZero ℓ], Even ℓ →
        ∃ A B : ZMod ℓ → ℂ, IsQuaternarySeq A ∧ IsQuaternarySeq B ∧ IsLegendrePair A B := Iff.rfl

private lemma fin_add_cast_zmod {ℓ : ℕ} (k u : Fin ℓ) :
    (((k + u : Fin ℓ).1 : ℕ) : ZMod ℓ) = (k.1 : ZMod ℓ) + (u.1 : ZMod ℓ) := by
  rw [Fin.val_add, ZMod.natCast_mod, Nat.cast_add]

private lemma periodicAutocorr_fin_eq_paf {ℓ : ℕ} [NeZero ℓ] (a : Fin ℓ → ℂ) (u : Fin ℓ) :
    Combinatorics.periodicAutocorr a u = paf (ofFinSeq a) (u.1 : ZMod ℓ) := by
  rw [Combinatorics.periodicAutocorr_eq_sum, paf_def]
  refine Fintype.sum_equiv (finEquiv ℓ).toEquiv
    (fun k : Fin ℓ ↦ a k * star (a (k + u)))
    (fun j : ZMod ℓ ↦ ofFinSeq a j * star (ofFinSeq a (j + (u.1 : ZMod ℓ))))
    fun k ↦ ?_
  have hk : (finEquiv ℓ).toEquiv k = (k.1 : ZMod ℓ) := by
    cases ℓ with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ m => exact (Fin.cast_val_eq_self k).symm
  rw [hk, ofFinSeq_natCast_of_lt a k.isLt, ← fin_add_cast_zmod k u,
    ofFinSeq_natCast_of_lt a (k + u).isLt]

private lemma legendrePair_paf_fin_eq_paf {ℓ : ℕ} [NeZero ℓ] (a : Fin ℓ → ℂ) (s : ℕ) :
    LegendrePair.paf a s = paf (ofFinSeq a) (s : ZMod ℓ) := by
  rw [LegendrePair.paf_def, paf_def]
  refine Fintype.sum_equiv (finEquiv ℓ).toEquiv
    (fun k : Fin ℓ ↦ a k * star (a ⟨(k.1 + s) % ℓ, Nat.mod_lt _ k.pos⟩))
    (fun j : ZMod ℓ ↦ ofFinSeq a j * star (ofFinSeq a (j + (s : ZMod ℓ))))
    fun k ↦ ?_
  have hk : (finEquiv ℓ).toEquiv k = (k.1 : ZMod ℓ) := by
    cases ℓ with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ m => exact (Fin.cast_val_eq_self k).symm
  rw [hk, ofFinSeq_natCast_of_lt a k.isLt]
  have hcast : (k.1 : ZMod ℓ) + (s : ZMod ℓ) = ((k.1 + s : ℕ) : ZMod ℓ) := by push_cast; rfl
  rw [hcast, ofFinSeq_natCast]

/-- Exact equivalence between `Combinatorics.IsLegendrePair` (`Fin ℓ → ℂ`) and quaternary
`IsLegendrePair` (`ZMod ℓ → ℂ`). -/
theorem combinatorics_isLegendrePair_iff {ℓ : ℕ} [NeZero ℓ] (a b : Fin ℓ → ℂ) :
    Combinatorics.IsLegendrePair a b ↔
      IsQuaternarySeq (ofFinSeq a) ∧ IsQuaternarySeq (ofFinSeq b) ∧
        IsLegendrePair (ofFinSeq a) (ofFinSeq b) := by
  rw [Combinatorics.isLegendrePair_iff, isLegendrePair_iff_forall_ne_zero]
  have hqa : Combinatorics.IsQuaternarySeq a ↔ IsQuaternarySeq (ofFinSeq a) := by
    constructor
    · intro h j; exact h ⟨j.val, j.val_lt⟩
    · intro h k; simpa [val_natCast_of_lt k.isLt] using h (k.1 : ZMod ℓ)
  have hqb : Combinatorics.IsQuaternarySeq b ↔ IsQuaternarySeq (ofFinSeq b) := by
    constructor
    · intro h j; exact h ⟨j.val, j.val_lt⟩
    · intro h k; simpa [val_natCast_of_lt k.isLt] using h (k.1 : ZMod ℓ)
  rw [hqa, hqb]
  refine and_congr_right' (and_congr_right' ?_)
  constructor
  · intro h s hs
    have hs_pos : 0 < s.val := val_pos_of_ne_zero hs
    have hfin := h ⟨s.val, s.val_lt⟩ hs_pos.ne'
    simpa [periodicAutocorr_fin_eq_paf, natCast_zmod_val] using hfin
  · intro h u hu
    rw [periodicAutocorr_fin_eq_paf, periodicAutocorr_fin_eq_paf]
    exact h (u.1 : ZMod ℓ) (natCast_ne_zero_of_pos_lt (Nat.pos_of_ne_zero hu) u.isLt)

/-- Exact equivalence between `QuaternaryLegendrePairConjecture` and
`Combinatorics.KotsireasWinterhofConjecture`. -/
theorem quaternaryLegendrePairConjecture_iff_kotsireasWinterhofConjecture :
    QuaternaryLegendrePairConjecture ↔ Combinatorics.KotsireasWinterhofConjecture := by
  rw [quaternaryLegendrePairConjecture_iff, Combinatorics.kotsireasWinterhofConjecture_iff]
  constructor
  · intro h N hN
    have : NeZero (2 * N) := ⟨by omega⟩
    obtain ⟨A, B, hA, hB, hAB⟩ := h (2 * N) ⟨N, by ring⟩
    refine ⟨seqToFin A, seqToFin B, (combinatorics_isLegendrePair_iff _ _).mpr ?_⟩
    simpa [ofFinSeq_seqToFin] using ⟨hA, hB, hAB⟩
  · intro h ℓ hℓ_nz hℓ_even
    obtain ⟨N, rfl⟩ := even_iff_exists_two_mul.mp hℓ_even
    have hN : 1 ≤ N := by have := NeZero.pos (2 * N); omega
    obtain ⟨a, b, hab⟩ := h N hN
    obtain ⟨hA, hB, hAB⟩ := (combinatorics_isLegendrePair_iff a b).mp hab
    exact ⟨ofFinSeq a, ofFinSeq b, hA, hB, hAB⟩

/-- Exact equivalence between `QuaternaryLegendrePairConjecture` and
`LegendrePair.EvenQuaternaryLegendrePairConjecture`. -/
theorem quaternaryLegendrePairConjecture_iff_evenQuaternaryLegendrePairConjecture :
    QuaternaryLegendrePairConjecture ↔ LegendrePair.EvenQuaternaryLegendrePairConjecture := by
  rw [quaternaryLegendrePairConjecture_iff, LegendrePair.evenQuaternaryLegendrePairConjecture_iff]
  have hmem_iff : ∀ z : ℂ, z ∈ LegendrePair.quaternaryAlphabet ↔
      z = 1 ∨ z = Complex.I ∨ z = -1 ∨ z = -Complex.I := fun z ↦ by
    rw [LegendrePair.mem_quaternaryAlphabet_iff]
    tauto
  constructor
  · intro h ℓ hℓ_pos hℓ_even
    have : NeZero ℓ := ⟨hℓ_pos.ne'⟩
    obtain ⟨A, B, hA, hB, hAB⟩ := h ℓ hℓ_even
    refine ⟨seqToFin A, seqToFin B, ?_⟩
    rw [LegendrePair.isQuaternaryLegendrePair_iff, LegendrePair.isLegendrePair_iff]
    refine ⟨fun j ↦ (hmem_iff _).mpr (hA _), fun j ↦ (hmem_iff _).mpr (hB _), fun s hs1 hs2 ↦ ?_⟩
    rw [legendrePair_paf_fin_eq_paf, legendrePair_paf_fin_eq_paf, ofFinSeq_seqToFin,
      ofFinSeq_seqToFin]
    exact hAB s (Finset.mem_Icc.mpr ⟨hs1, hs2⟩)
  · intro h ℓ hℓ_nz hℓ_even
    obtain ⟨a, b, hab⟩ := h ℓ (NeZero.pos ℓ) hℓ_even
    rw [LegendrePair.isQuaternaryLegendrePair_iff, LegendrePair.isLegendrePair_iff] at hab
    refine ⟨ofFinSeq a, ofFinSeq b, fun j ↦ (hmem_iff _).mp (hab.1 _),
      fun j ↦ (hmem_iff _).mp (hab.2.1 _), fun s hs ↦ ?_⟩
    rw [Finset.mem_Icc] at hs
    simpa [legendrePair_paf_fin_eq_paf] using hab.2.2 s hs.1 hs.2

/-- Exact equivalence between `LegendrePair.IsQuaternaryLegendrePair` (`Fin ℓ → ℂ`) and
`IsQuaternaryLegendrePair` (`ZMod ℓ → ℂ`). -/
theorem legendrePair_isQuaternaryLegendrePair_iff {ℓ : ℕ} [NeZero ℓ] (a b : Fin ℓ → ℂ) :
    LegendrePair.IsQuaternaryLegendrePair a b ↔
      IsQuaternaryLegendrePair (ofFinSeq a) (ofFinSeq b) := by
  rw [LegendrePair.isQuaternaryLegendrePair_iff, LegendrePair.isLegendrePair_iff,
    isQuaternaryLegendrePair_iff]
  have hmem_iff : ∀ z : ℂ, z ∈ LegendrePair.quaternaryAlphabet ↔
      z = 1 ∨ z = Complex.I ∨ z = -1 ∨ z = -Complex.I := fun z ↦ by
    rw [LegendrePair.mem_quaternaryAlphabet_iff]
    tauto
  have hqa : (∀ j : Fin ℓ, a j ∈ LegendrePair.quaternaryAlphabet) ↔
      IsQuaternarySeq (ofFinSeq a) := by
    constructor
    · intro h j; exact (hmem_iff _).mp (h ⟨j.val, j.val_lt⟩)
    · intro h k; simpa [val_natCast_of_lt k.isLt] using (hmem_iff _).mpr (h (k.1 : ZMod ℓ))
  have hqb : (∀ j : Fin ℓ, b j ∈ LegendrePair.quaternaryAlphabet) ↔
      IsQuaternarySeq (ofFinSeq b) := by
    constructor
    · intro h j; exact (hmem_iff _).mp (h ⟨j.val, j.val_lt⟩)
    · intro h k; simpa [val_natCast_of_lt k.isLt] using (hmem_iff _).mpr (h (k.1 : ZMod ℓ))
  rw [hqa, hqb]
  refine and_congr_right' (and_congr_right' ?_)
  constructor
  · intro h s hs
    rw [Finset.mem_Icc] at hs
    simpa [legendrePair_paf_fin_eq_paf] using h s hs.1 hs.2
  · intro h s hs1 hs2
    rw [legendrePair_paf_fin_eq_paf, legendrePair_paf_fin_eq_paf]
    exact h s (Finset.mem_Icc.mpr ⟨hs1, hs2⟩)

/-- Abbreviation for `Combinatorics.IsBinaryHadamard` over `ℝ` in the paper namespace. -/
public abbrev IsBinaryHadamard {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℝ) :
    Prop :=
  Combinatorics.IsBinaryHadamard H

/-- Abbreviation for `Matrix.IsQuaternaryHadamard` in the paper namespace. -/
public abbrev IsQuaternaryHadamard {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ) :
    Prop :=
  Matrix.IsQuaternaryHadamard H

/-- Abbreviation for `Matrix.QuaternaryHadamardConjecture` in the paper namespace. -/
public abbrev QuaternaryHadamardConjecture : Prop :=
  Matrix.QuaternaryHadamardConjecture

/-- Equivalence between `Matrix.QuaternaryHadamardConjecture` (for all even `n`) and the positive
even formulation (`0 < n → Even n`). -/
theorem quaternaryHadamardConjecture_iff_pos :
    Matrix.QuaternaryHadamardConjecture ↔
      ∀ n : ℕ, 0 < n → Even n → ∃ H : Matrix (Fin n) (Fin n) ℂ, H.IsQuaternaryHadamard := by
  rw [Matrix.quaternaryHadamardConjecture_iff]
  constructor
  · intro h n _ hn_even
    exact h n hn_even
  · intro h n hn_even
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · refine ⟨Matrix.of (Fin.elim0 : Fin 0 → Fin 0 → ℂ), ?_⟩
      rw [Matrix.isQuaternaryHadamard_iff]
      refine ⟨fun i ↦ Fin.elim0 i, ?_⟩
      ext i
      exact Fin.elim0 i
    · exact h n hn_pos hn_even

/-- Canonical bridge identifying `dftPos` with `ZMod.posDFT`. -/
theorem dftPos_eq_posDFT {ℓ : ℕ} [NeZero ℓ] (A : ZMod ℓ → ℂ) (s : ZMod ℓ) :
    dftPos A s = ZMod.posDFT A s := rfl

/-- Canonical bridge identifying `psd` with `ZMod.powerSpectralDensity`. -/
theorem psd_eq_powerSpectralDensity {ℓ : ℕ} [NeZero ℓ] (A : ZMod ℓ → ℂ) (s : ZMod ℓ) :
    psd A s = ZMod.powerSpectralDensity A s := rfl

private lemma isQuaternarySeq_iff_pow_four_eq_one {ℓ : ℕ} (A : ZMod ℓ → ℂ) :
    IsQuaternarySeq A ↔ ∀ j : ZMod ℓ, A j ^ 4 = 1 := by
  refine forall_congr' fun j ↦ ?_
  constructor
  · rintro (h | h | h | h)
    · rw [h]; norm_num
    · rw [h]
      calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
        _ = 1 := by rw [Complex.I_sq]; norm_num
    · rw [h]; norm_num
    · rw [h]
      calc (-Complex.I) ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
        _ = 1 := by rw [Complex.I_sq]; norm_num
  · intro h4
    obtain ⟨g, hg, hgj⟩ := Complex.pow_four_eq_one_iff_exists_gaussianInt.mp h4
    rw [← hgj]
    rcases GaussianInt.mem_unitary_iff.mp hg with rfl | rfl | rfl | rfl <;>
      simp [GaussianInt.toComplex_def]

/-- Exact equivalence between `ZMod.IsQuaternaryLegendrePair` over `GaussianInt` and
`IsQuaternaryLegendrePair` over `ℂ`. -/
theorem isQuaternaryLegendrePair_toComplex_iff {ℓ : ℕ} [NeZero ℓ]
    (A B : ZMod ℓ → GaussianInt) :
    ZMod.IsQuaternaryLegendrePair A B ↔
      IsQuaternaryLegendrePair (fun j ↦ (A j : ℂ)) (fun j ↦ (B j : ℂ)) := by
  rw [ZMod.isQuaternaryLegendrePair_iff_toComplex, isQuaternaryLegendrePair_iff,
    isQuaternarySeq_iff_pow_four_eq_one, isQuaternarySeq_iff_pow_four_eq_one,
    isLegendrePair_iff_forall_ne_zero]
  rfl

/-- Characterization of complex `IsQuaternaryLegendrePair` via lifting to
`ZMod.IsQuaternaryLegendrePair` over `GaussianInt`. -/
theorem exists_zmod_quaternaryLegendrePair_iff {ℓ : ℕ} [NeZero ℓ] (A B : ZMod ℓ → ℂ) :
    IsQuaternaryLegendrePair A B ↔
      ∃ A' B' : ZMod ℓ → GaussianInt,
        ZMod.IsQuaternaryLegendrePair A' B' ∧
          (∀ j, (A' j : ℂ) = A j) ∧ (∀ j, (B' j : ℂ) = B j) := by
  rw [isQuaternaryLegendrePair_iff, isQuaternarySeq_iff_pow_four_eq_one,
    isQuaternarySeq_iff_pow_four_eq_one, isLegendrePair_iff_forall_ne_zero]
  change ((∀ j, A j ^ 4 = 1) ∧ (∀ j, B j ^ 4 = 1) ∧
      ∀ k : ZMod ℓ, k ≠ 0 →
        Function.periodicAutocorr A k + Function.periodicAutocorr B k = -2) ↔ _
  rw [ZMod.exists_isQuaternaryLegendrePair_iff_complex]
  constructor
  · rintro ⟨A', B', hAB', rfl, rfl⟩
    exact ⟨A', B', hAB', fun _ ↦ rfl, fun _ ↦ rfl⟩
  · rintro ⟨A', B', hAB', hA', hB'⟩
    exact ⟨A', B', hAB', funext hA', funext hB'⟩

end LiftsAndBridges

end Papers.arxiv_2212_10953
