module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Fahad Khan, Khalid Saleem,
   Mohammed Alotaibi, Mohammad Mazyad Hazzazi, Eid Rehman, Aaqif Afzaal Abbasi, Muhammad Asif
   Gondal, "Construction and Optimization of TRNG Based Substitution Boxes for Block Encryption
   Algorithms", arXiv:2206.09424, https://arxiv.org/abs/2206.09424, DOI:
   https://doi.org/10.32604/cmc.2022.027655. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09424.Defs
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.InformationTheory.Hamming
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Walsh–Hadamard Spectrum and Boolean Nonlinearity (`arXiv:2206.09424`, Section 4.1)

This module formalizes the Walsh–Hadamard transform and nonlinearity criterion from Section 4.1
(Eq. (1)) of Khan et al. (`arXiv:2206.09424`), bridged directly to Boolean Fourier analysis in
`CslibFrontier.Foundations.BooleanAnalysis.Fourier`.

## Main definitions

* `Papers.arxiv_2206_09424.walshInt`, `Papers.arxiv_2206_09424.walshTransform`: integer and
  real Walsh–Hadamard transforms `S_g(φ) = ∑_x (-1)^{g(x) ⊕ (x · φ)}`.
* `Papers.arxiv_2206_09424.affineBool`, `Papers.arxiv_2206_09424.IsAffineBool`: affine
  Boolean functions `x ↦ c ⊕ (x · φ)`.
* `Papers.arxiv_2206_09424.IsBalancedBool`: balancedness of an `n`-bit Boolean function.
* `Papers.arxiv_2206_09424.maxAbsWalshNat`, `Papers.arxiv_2206_09424.maxAbsWalsh`,
  `Papers.arxiv_2206_09424.nonlinearity`: Walsh-spectrum nonlinearity (Eq. (1)).
* `Papers.arxiv_2206_09424.sboxMeanNonlinearity`,
  `Papers.arxiv_2206_09424.sboxMinNonlinearity`: mean coordinate nonlinearity and minimum
  nonzero component nonlinearity of an S-box.

## Main results

* `Papers.arxiv_2206_09424.walshTransform_eq_two_pow_mul_fourierCoeff`: exact bridge to
  `Cslib.BitString.fourierCoeff`.
* `Papers.arxiv_2206_09424.walshTransform_parseval`: Parseval's identity
  `∑_φ S_g(φ)^2 = (2^n)^2`.
* `Papers.arxiv_2206_09424.nonlinearity_le_hammingDist_affine` and
  `Papers.arxiv_2206_09424.exists_affineBool_hammingDist_eq_nonlinearity`: Eq. (1) equals the
  exact minimum Hamming distance from `g` to the set of affine Boolean functions.
* `Papers.arxiv_2206_09424.nonlinearity_le_coveringRadius`: Parseval covering-radius upper bound
  `N_g ≤ 2^(n - 1) - √(2^n) / 2`.
* `Papers.arxiv_2206_09424.componentFunc_balanced_of_bijective`: every nonzero component of a
  bijective S-box is balanced.
* `Papers.arxiv_2206_09424.nonlinearity_le_118_of_balanced`: every balanced `8`-bit Boolean
  function satisfies `N_g ≤ 118`.
* `Papers.arxiv_2206_09424.nonlinearity_affine_invariant`: adding an affine function preserves
  nonlinearity.
-/

public section

namespace Papers.arxiv_2206_09424

open Cslib Cslib.BitString Finset

/-- The integer-valued Walsh–Hadamard transform of a Boolean function `g : BooleanFunction n` at
mask `φ : BitString n`: `S_g(φ) = ∑_{x ∈ 𝔽₂ⁿ} (-1)^{g(x) ⊕ (x · φ)}` (Section 4.1, `paper.md:214`,
with the printed summation variable and inner product corrected). -/
def walshInt {n : ℕ} (g : BooleanFunction n) (φ : BitString n) : ℤ :=
  ∑ x : BitString n, if g x ^^ (x ⬝ᵥ φ) then (-1 : ℤ) else 1

/-- The real-valued Walsh–Hadamard transform `S_g(φ) = ∑_x (-1)^{g(x) ⊕ (x · φ)}`. -/
def walshTransform {n : ℕ} (g : BooleanFunction n) (φ : BitString n) : ℝ :=
  ∑ x : BitString n, signVal (g x ^^ (x ⬝ᵥ φ))

/-- `walshTransform` is the real cast of `walshInt`. -/
theorem walshTransform_eq_cast_walshInt {n : ℕ} (g : BooleanFunction n) (φ : BitString n) :
    walshTransform g φ = (walshInt g φ : ℝ) := by
  unfold walshTransform walshInt
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  cases g x ^^ (x ⬝ᵥ φ) <;> simp [signVal]

/-- Exact sum formula for `walshInt`. -/
theorem walshInt_eq_sum {n : ℕ} (g : BooleanFunction n) (φ : BitString n) :
    walshInt g φ = ∑ x : BitString n, if g x ^^ (x ⬝ᵥ φ) then (-1 : ℤ) else 1 := by
  rfl

/-- **Walsh–Fourier bridge**: the Walsh–Hadamard transform is `2^n` times the Boolean Fourier
coefficient `Cslib.BitString.fourierCoeff` on `maskSupport φ`. -/
theorem walshTransform_eq_two_pow_mul_fourierCoeff {n : ℕ} (g : BooleanFunction n)
    (φ : BitString n) :
    walshTransform g φ =
      (2 : ℝ) ^ n * BitString.fourierCoeff (fun x ↦ signVal (g x)) (maskSupport φ) := by
  rw [BitString.fourierCoeff_eq_sum, Fintype.card_fin]
  have hpos : ((2 : ℝ) ^ n) ≠ 0 := pow_ne_zero n two_ne_zero
  rw [mul_div_cancel₀ _ hpos, walshTransform]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [signVal_xor, dotProduct_eq_parityOn_maskSupport, BitString.chi_eq_signVal_parityOn]

/-- **Parseval's identity** for the Walsh–Hadamard transform (from
`Cslib.BitString.sum_fourierCoeff_sq_signVal`): `∑_φ S_g(φ)^2 = (2^n)^2`. -/
theorem walshTransform_parseval {n : ℕ} (g : BooleanFunction n) :
    ∑ φ : BitString n, walshTransform g φ ^ 2 = ((2 : ℝ) ^ n) ^ 2 := by
  have hsum :
      ∑ φ : BitString n, walshTransform g φ ^ 2 =
        ((2 : ℝ) ^ n) ^ 2 *
          ∑ φ : BitString n,
            BitString.fourierCoeff (fun x ↦ signVal (g x)) (maskSupport φ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    rw [walshTransform_eq_two_pow_mul_fourierCoeff, mul_pow]
  rw [hsum]
  have hbij :
      ∑ φ : BitString n,
          BitString.fourierCoeff (fun x ↦ signVal (g x)) (maskSupport φ) ^ 2 =
        ∑ S : Finset (Fin n), BitString.fourierCoeff (fun x ↦ signVal (g x)) S ^ 2 :=
    Fintype.sum_equiv (maskSupportEquiv n) _ _ fun φ ↦ by rw [maskSupportEquiv_apply]
  rw [hbij, BitString.sum_fourierCoeff_sq_signVal, mul_one]

/-- Integer form of Parseval's identity: `∑_φ walshInt g φ ^ 2 = (2^n)^2`. -/
theorem walshInt_parseval {n : ℕ} (g : BooleanFunction n) :
    ∑ φ : BitString n, walshInt g φ ^ 2 = (2 ^ n : ℤ) ^ 2 := by
  have h := walshTransform_parseval g
  have hcast :
      ((∑ φ : BitString n, walshInt g φ ^ 2 : ℤ) : ℝ) = (((2 ^ n : ℤ) ^ 2 : ℤ) : ℝ) := by
    push_cast
    simpa only [walshTransform_eq_cast_walshInt] using h
  exact Int.cast_injective hcast

/-- An affine Boolean function `x ↦ c ⊕ (x · φ)` on `n` bits. -/
def affineBool {n : ℕ} (c : Bool) (φ : BitString n) : BooleanFunction n :=
  fun x ↦ c ^^ (x ⬝ᵥ φ)

/-- Evaluation equation for `affineBool`. -/
theorem affineBool_apply {n : ℕ} (c : Bool) (φ x : BitString n) :
    affineBool c φ x = (c ^^ (x ⬝ᵥ φ)) := by
  rfl

/-- A Boolean function is affine if it has the form `x ↦ c ⊕ (x · φ)`. -/
def IsAffineBool {n : ℕ} (a : BooleanFunction n) : Prop :=
  ∃ c : Bool, ∃ φ : BitString n, a = affineBool c φ

/-- Characterization of `IsAffineBool`. -/
theorem isAffineBool_iff {n : ℕ} (a : BooleanFunction n) :
    IsAffineBool a ↔ ∃ c : Bool, ∃ φ : BitString n, a = affineBool c φ := by
  rfl

/-- Every `affineBool c φ` satisfies `IsAffineBool`. -/
theorem isAffineBool_affineBool {n : ℕ} (c : Bool) (φ : BitString n) :
    IsAffineBool (affineBool c φ) :=
  ⟨c, φ, rfl⟩

/-- Complementary affine functions have Hamming distances summing to `2^n`. -/
theorem hammingDist_affineBool_true_add_false {n : ℕ} (g : BooleanFunction n) (φ : BitString n) :
    hammingDist g (affineBool true φ) + hammingDist g (affineBool false φ) = 2 ^ n := by
  have hcard :
      #(Finset.univ.filter fun x : BitString n ↦ g x ≠ affineBool true φ x) +
        #(Finset.univ.filter fun x : BitString n ↦ g x ≠ affineBool false φ x) =
        #(Finset.univ : Finset (BitString n)) := by
    have hdisj :
        Disjoint
          (Finset.univ.filter fun x : BitString n ↦ g x ≠ affineBool true φ x)
          (Finset.univ.filter fun x : BitString n ↦ g x ≠ affineBool false φ x) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, affineBool_apply] at hx1 hx2
      cases g x <;> cases x ⬝ᵥ φ <;> simp_all
    have hunion :
        (Finset.univ.filter fun x : BitString n ↦ g x ≠ affineBool true φ x) ∪
          (Finset.univ.filter fun x : BitString n ↦ g x ≠ affineBool false φ x) =
          Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, affineBool_apply,
        iff_true]
      cases g x <;> cases x ⬝ᵥ φ <;> decide
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  simpa only [hammingDist, Finset.card_univ, BitString.card] using hcard

/-- Exact relation between `walshTransform g φ` and Hamming distance to the linear function
`affineBool false φ`. -/
theorem walshTransform_eq_sub_two_mul_hammingDist_false {n : ℕ} (g : BooleanFunction n)
    (φ : BitString n) :
    walshTransform g φ = (2 : ℝ) ^ n - 2 * (hammingDist g (affineBool false φ) : ℝ) := by
  have hpar : affineBool false φ = parityOn (maskSupport φ) := by
    funext x
    simp [affineBool, dotProduct_eq_parityOn_maskSupport]
  rw [walshTransform_eq_two_pow_mul_fourierCoeff, BitString.fourierCoeff_signVal,
    Fintype.card_fin, ← hpar]
  have hpos : ((2 : ℝ) ^ n) ≠ 0 := pow_ne_zero n two_ne_zero
  field_simp [hpos]

/-- Exact relation between `-walshTransform g φ` and Hamming distance to the complemented affine
function `affineBool true φ`. -/
theorem neg_walshTransform_eq_sub_two_mul_hammingDist_true {n : ℕ} (g : BooleanFunction n)
    (φ : BitString n) :
    -walshTransform g φ = (2 : ℝ) ^ n - 2 * (hammingDist g (affineBool true φ) : ℝ) := by
  have hsum := hammingDist_affineBool_true_add_false g φ
  have hsumR :
      (hammingDist g (affineBool true φ) : ℝ) + (hammingDist g (affineBool false φ) : ℝ) =
        (2 : ℝ) ^ n := by
    exact_mod_cast hsum
  have hfalse := walshTransform_eq_sub_two_mul_hammingDist_false g φ
  linarith

/-- Integer form of the Walsh–Hamming identity. -/
theorem walshInt_eq_sub_two_mul_hammingDist_false {n : ℕ} (g : BooleanFunction n)
    (φ : BitString n) :
    walshInt g φ = (2 ^ n : ℤ) - 2 * (hammingDist g (affineBool false φ) : ℤ) := by
  have h := walshTransform_eq_sub_two_mul_hammingDist_false g φ
  rw [walshTransform_eq_cast_walshInt] at h
  have hcast :
      ((walshInt g φ : ℤ) : ℝ) =
        (((2 ^ n : ℤ) - 2 * (hammingDist g (affineBool false φ) : ℤ) : ℤ) : ℝ) := by
    push_cast
    exact h
  exact Int.cast_injective hcast

/-- Maximum Walsh magnitude `max_{φ ∈ 𝔽₂ⁿ} |S_g(φ)|` as a natural number. -/
def maxAbsWalshNat {n : ℕ} (g : BooleanFunction n) : ℕ :=
  Finset.univ.sup fun φ : BitString n ↦ (walshInt g φ).natAbs

/-- Maximum Walsh magnitude `max_{φ ∈ 𝔽₂ⁿ} |S_g(φ)|` as a real number. -/
noncomputable def maxAbsWalsh {n : ℕ} (g : BooleanFunction n) : ℝ :=
  (maxAbsWalshNat g : ℝ)

/-- Real cast equality relating `maxAbsWalsh` and `maxAbsWalshNat`. -/
theorem maxAbsWalsh_eq_cast {n : ℕ} (g : BooleanFunction n) :
    maxAbsWalsh g = (maxAbsWalshNat g : ℝ) := by
  rfl

/-- Every Walsh coefficient has absolute value at most `maxAbsWalsh g`. -/
theorem abs_walshTransform_le_maxAbsWalsh {n : ℕ} (g : BooleanFunction n) (φ : BitString n) :
    |walshTransform g φ| ≤ maxAbsWalsh g := by
  rw [walshTransform_eq_cast_walshInt, maxAbsWalsh]
  have hle : (walshInt g φ).natAbs ≤ maxAbsWalshNat g :=
    Finset.le_sup (f := fun ψ : BitString n ↦ (walshInt g ψ).natAbs) (Finset.mem_univ φ)
  have habs : |(walshInt g φ : ℝ)| = ((walshInt g φ).natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [habs]
  exact_mod_cast hle

/-- Some mask `φ` attains `|S_g(φ)| = maxAbsWalsh g`. -/
theorem exists_abs_walshTransform_eq_maxAbsWalsh {n : ℕ} (g : BooleanFunction n) :
    ∃ φ : BitString n, |walshTransform g φ| = maxAbsWalsh g := by
  obtain ⟨φ, -, hφ⟩ :=
    Finset.exists_mem_eq_sup (s := (Finset.univ : Finset (BitString n)))
      Finset.univ_nonempty (fun ψ ↦ (walshInt g ψ).natAbs)
  refine ⟨φ, ?_⟩
  rw [walshTransform_eq_cast_walshInt, maxAbsWalsh, ← Int.cast_abs, Int.abs_eq_natAbs,
    Int.cast_natCast]
  exact congrArg Nat.cast hφ.symm

/-- Every integer Walsh magnitude is bounded above by `maxAbsWalshNat g`. -/
theorem natAbs_walshInt_le_maxAbsWalshNat {n : ℕ} (g : BooleanFunction n) (φ : BitString n) :
    (walshInt g φ).natAbs ≤ maxAbsWalshNat g :=
  Finset.le_sup (f := fun ψ : BitString n ↦ (walshInt g ψ).natAbs) (Finset.mem_univ φ)

/-- Natural-number upper bound criterion for `maxAbsWalshNat`. -/
theorem maxAbsWalshNat_le_iff {n : ℕ} (g : BooleanFunction n) (M : ℕ) :
    maxAbsWalshNat g ≤ M ↔ ∀ φ : BitString n, (walshInt g φ).natAbs ≤ M := by
  simp [maxAbsWalshNat]

/-- Exact characterization of `maxAbsWalshNat g = M` by an upper bound and a witnessing mask. -/
theorem maxAbsWalshNat_eq_of_bounds {n : ℕ} (g : BooleanFunction n) (M : ℕ)
    (hub : ∀ φ : BitString n, (walshInt g φ).natAbs ≤ M)
    (hlb : ∃ φ : BitString n, (walshInt g φ).natAbs = M) :
    maxAbsWalshNat g = M := by
  apply le_antisymm
  · exact (maxAbsWalshNat_le_iff g M).mpr hub
  · obtain ⟨φ, hφ⟩ := hlb
    rw [← hφ]
    exact Finset.le_sup (f := fun ψ : BitString n ↦ (walshInt g ψ).natAbs) (Finset.mem_univ φ)

/-- The Walsh-spectrum nonlinearity of a Boolean function `g : BooleanFunction n`
(Section 4.1, Eq. (1), `paper.md:211`):
`N_g = 2^(n - 1) * (1 - 2^(-n) * max_{φ ∈ 𝔽₂ⁿ} |S_g(φ)|)`. -/
noncomputable def nonlinearity {n : ℕ} (g : BooleanFunction n) : ℝ :=
  (2 : ℝ) ^ (n - 1) * (1 - ((2 : ℝ) ^ n)⁻¹ * maxAbsWalsh g)

/-- Simplified form of Eq. (1) for `1 ≤ n`: `N_g = (2^n - max_φ |S_g(φ)|) / 2`. -/
theorem nonlinearity_eq_sub_div_two {n : ℕ} (hn : 1 ≤ n) (g : BooleanFunction n) :
    nonlinearity g = ((2 : ℝ) ^ n - maxAbsWalsh g) / 2 := by
  unfold nonlinearity
  have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  have hne : ((2 : ℝ) ^ (n - 1)) ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [hpow]
  field_simp [hne]

/-- Exact evaluation formula for `nonlinearity` from `maxAbsWalshNat`. -/
theorem nonlinearity_eq_of_maxAbsWalshNat {n : ℕ} (hn : 1 ≤ n) (g : BooleanFunction n) {M : ℕ}
    (hM : maxAbsWalshNat g = M) :
    nonlinearity g = ((2 : ℝ) ^ n - (M : ℝ)) / 2 := by
  rw [nonlinearity_eq_sub_div_two hn, maxAbsWalsh_eq_cast, hM]

/-- **Section 4.1 (Walsh–Hamming lower bound)**: for `1 ≤ n`, `nonlinearity g` is at most the
Hamming distance from `g` to any affine Boolean function `a`. -/
theorem nonlinearity_le_hammingDist_affine {n : ℕ} (hn : 1 ≤ n) (g : BooleanFunction n)
    {a : BooleanFunction n} (ha : IsAffineBool a) :
    nonlinearity g ≤ (hammingDist g a : ℝ) := by
  obtain ⟨c, φ, rfl⟩ := ha
  rw [nonlinearity_eq_sub_div_two hn]
  have hle := abs_walshTransform_le_maxAbsWalsh g φ
  cases c
  · have hf := walshTransform_eq_sub_two_mul_hammingDist_false g φ
    have h1 : walshTransform g φ ≤ maxAbsWalsh g := (le_abs_self _).trans hle
    linarith
  · have ht := neg_walshTransform_eq_sub_two_mul_hammingDist_true g φ
    have h1 : -walshTransform g φ ≤ maxAbsWalsh g := (neg_le_abs _).trans hle
    linarith

/-- **Section 4.1 (Walsh–Hamming attainment)**: for `1 ≤ n`, there exists an affine Boolean
function `a` whose Hamming distance to `g` equals `nonlinearity g`. Together with
`nonlinearity_le_hammingDist_affine`, this proves that Eq. (1) equals the minimum Hamming distance
from `g` to the set of affine Boolean functions. -/
theorem exists_affineBool_hammingDist_eq_nonlinearity {n : ℕ} (hn : 1 ≤ n)
    (g : BooleanFunction n) :
    ∃ a : BooleanFunction n, IsAffineBool a ∧ (hammingDist g a : ℝ) = nonlinearity g := by
  obtain ⟨φ, hφ⟩ := exists_abs_walshTransform_eq_maxAbsWalsh g
  rw [nonlinearity_eq_sub_div_two hn]
  by_cases hsign : 0 ≤ walshTransform g φ
  · refine ⟨affineBool false φ, isAffineBool_affineBool false φ, ?_⟩
    rw [abs_of_nonneg hsign] at hφ
    have hf := walshTransform_eq_sub_two_mul_hammingDist_false g φ
    linarith
  · refine ⟨affineBool true φ, isAffineBool_affineBool true φ, ?_⟩
    rw [abs_of_neg (lt_of_not_ge hsign)] at hφ
    have ht := neg_walshTransform_eq_sub_two_mul_hammingDist_true g φ
    linarith

/-- Nonlinearity is always nonnegative (for `1 ≤ n`). -/
theorem nonlinearity_nonneg {n : ℕ} (hn : 1 ≤ n) (g : BooleanFunction n) :
    0 ≤ nonlinearity g := by
  obtain ⟨a, _, ha⟩ := exists_affineBool_hammingDist_eq_nonlinearity hn g
  rw [← ha]
  exact Nat.cast_nonneg _

/-- **Parseval Covering Radius Bound**: for every `1 ≤ n` and every `g : BooleanFunction n`,
`max_φ |S_g(φ)| ≥ √(2^n)` and therefore `nonlinearity g ≤ 2^(n - 1) - √(2^n) / 2`. -/
theorem sqrt_two_pow_le_maxAbsWalsh {n : ℕ} (g : BooleanFunction n) :
    Real.sqrt ((2 : ℝ) ^ n) ≤ maxAbsWalsh g := by
  have hparseval := walshTransform_parseval g
  have hbound :
      ∑ φ : BitString n, walshTransform g φ ^ 2 ≤ (2 : ℝ) ^ n * maxAbsWalsh g ^ 2 := by
    calc
      ∑ φ : BitString n, walshTransform g φ ^ 2
        ≤ ∑ _φ : BitString n, maxAbsWalsh g ^ 2 := by
          refine Finset.sum_le_sum fun φ _ ↦ ?_
          rw [← sq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg (walshTransform g φ),
            abs_walshTransform_le_maxAbsWalsh g φ]) (abs_walshTransform_le_maxAbsWalsh g φ)
      _ = (2 : ℝ) ^ n * maxAbsWalsh g ^ 2 := by
          simp
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hsq : (2 : ℝ) ^ n ≤ maxAbsWalsh g ^ 2 := by
    nlinarith
  have hnn : 0 ≤ maxAbsWalsh g := by
    rw [maxAbsWalsh]
    exact Nat.cast_nonneg _
  calc
    Real.sqrt ((2 : ℝ) ^ n) ≤ Real.sqrt (maxAbsWalsh g ^ 2) := Real.sqrt_le_sqrt hsq
    _ = maxAbsWalsh g := Real.sqrt_sq hnn

/-- **Covering radius upper bound on nonlinearity**: `N_g ≤ 2^(n - 1) - √(2^n) / 2`. -/
theorem nonlinearity_le_coveringRadius {n : ℕ} (hn : 1 ≤ n) (g : BooleanFunction n) :
    nonlinearity g ≤ (2 : ℝ) ^ (n - 1) - Real.sqrt ((2 : ℝ) ^ n) / 2 := by
  rw [nonlinearity_eq_sub_div_two hn]
  have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  have hsqrt := sqrt_two_pow_le_maxAbsWalsh g
  linarith

/-- For `n = 8`, every Boolean function has nonlinearity at most `120`. -/
theorem nonlinearity_le_120 (g : BooleanFunction 8) : nonlinearity g ≤ 120 := by
  have h := nonlinearity_le_coveringRadius (by omega : 1 ≤ 8) g
  have hsqrt : Real.sqrt ((2 : ℝ) ^ 8) = 16 := by
    rw [show ((2 : ℝ) ^ 8) = (16 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt] at h
  norm_num at h
  exact h

/-- A Boolean function on `n` bits is balanced if it takes the value `true` on exactly half of its
domain (`2^(n - 1)` inputs). -/
def IsBalancedBool {n : ℕ} (g : BooleanFunction n) : Prop :=
  #(Finset.univ.filter fun x : BitString n ↦ g x = true) = 2 ^ (n - 1)

/-- For `1 ≤ n`, `g` is balanced iff its zero-frequency Walsh coefficient `walshInt g 0` is `0`. -/
theorem isBalancedBool_iff_walshInt_zero {n : ℕ} (hn : 1 ≤ n) (g : BooleanFunction n) :
    IsBalancedBool g ↔ walshInt g 0 = 0 := by
  have hdist :
      hammingDist g (affineBool false 0) =
        #(Finset.univ.filter fun x : BitString n ↦ g x = true) := by
    simp [hammingDist, affineBool, Bool.zero_eq_false]
  have hw := walshInt_eq_sub_two_mul_hammingDist_false g 0
  rw [hdist] at hw
  have hpow : (2 ^ n : ℤ) = 2 * (2 ^ (n - 1) : ℤ) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  rw [hpow] at hw
  unfold IsBalancedBool
  constructor
  · intro h
    rw [hw, h]
    push_cast
    ring
  · intro h
    rw [h] at hw
    have : (2 * (#(Finset.univ.filter fun x : BitString n ↦ g x = true) : ℤ)) =
        2 * (2 ^ (n - 1) : ℤ) := by linarith
    exact_mod_cast (mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) this)

/-- Every nonzero linear component of a bijective S-box is balanced (`1 ≤ n`). -/
theorem componentFunc_balanced_of_bijective {n : ℕ} (hn : 1 ≤ n) (S : BijectiveSBox n)
    {β : BitString n} (hβ : β ≠ 0) :
    IsBalancedBool (componentFunc S β) := by
  unfold IsBalancedBool
  have hbij :
      #(Finset.univ.filter fun x : BitString n ↦ componentFunc S β x = true) =
        #(Finset.univ.filter fun y : BitString n ↦ y ⬝ᵥ β = true) := by
    refine Finset.card_bij (fun x _ ↦ S x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, componentFunc_apply] at hx ⊢
      exact hx
    · intro x₁ _ x₂ _ h
      exact S.injective h
    · intro y hy
      refine ⟨S.symm y, ?_, S.apply_symm_apply y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, componentFunc_apply,
        Equiv.apply_symm_apply] at hy ⊢
      exact hy
  rw [hbij]
  have hfalse : #(Finset.univ.filter fun y : BitString n ↦ y ⬝ᵥ β = false) = 2 ^ (n - 1) :=
    BitString.card_dotProduct_eq_false hβ
  have hsum :
      #(Finset.univ.filter fun y : BitString n ↦ y ⬝ᵥ β = true) +
        #(Finset.univ.filter fun y : BitString n ↦ y ⬝ᵥ β = false) = 2 ^ n := by
    have hdisj :
        Disjoint
          (Finset.univ.filter fun y : BitString n ↦ y ⬝ᵥ β = true)
          (Finset.univ.filter fun y : BitString n ↦ y ⬝ᵥ β = false) := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy1 hy2
      rw [hy1] at hy2
      exact Bool.noConfusion hy2
    have hunion :
        (Finset.univ.filter fun y : BitString n ↦ y ⬝ᵥ β = true) ∪
          (Finset.univ.filter fun y : BitString n ↦ y ⬝ᵥ β = false) = Finset.univ := by
      ext y
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases y ⬝ᵥ β <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, BitString.card]
  have hpow : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    omega
  omega

/-- For any bijective S-box and nonzero output mask `β ≠ 0`, the zero-frequency Walsh coefficient
vanishes (`1 ≤ n`). -/
theorem walshInt_componentFunc_zero_of_bijective {n : ℕ} (hn : 1 ≤ n) (S : BijectiveSBox n)
    {β : BitString n} (hβ : β ≠ 0) :
    walshInt (componentFunc S β) 0 = 0 :=
  (isBalancedBool_iff_walshInt_zero hn _).mp (componentFunc_balanced_of_bijective hn S hβ)

/-- Every Walsh coefficient of a balanced Boolean function on `n ≥ 2` bits is divisible by `4`. -/
theorem four_dvd_walshInt_of_balanced {n : ℕ} (hn : 2 ≤ n) {g : BooleanFunction n}
    (hbal : IsBalancedBool g) (φ : BitString n) :
    4 ∣ walshInt g φ := by
  by_cases hφ : φ = 0
  · subst hφ
    rw [(isBalancedBool_iff_walshInt_zero (by omega) g).mp hbal]
    exact dvd_zero 4
  · rw [walshInt_eq_sub_two_mul_hammingDist_false]
    have hpow4 : (4 : ℤ) ∣ (2 ^ n : ℤ) := by
      have hsplit : (2 ^ n : ℤ) = 4 * 2 ^ (n - 2) := by
        rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_add, show 2 + (n - 2) = n by omega]
      exact ⟨2 ^ (n - 2), hsplit⟩
    have hcard_g : #(Finset.univ.filter fun x : BitString n ↦ g x = true) = 2 ^ (n - 1) := hbal
    have hcard_l_false :
        #(Finset.univ.filter fun x : BitString n ↦ x ⬝ᵥ φ = false) = 2 ^ (n - 1) :=
      BitString.card_dotProduct_eq_false hφ
    have hcard_l : #(Finset.univ.filter fun x : BitString n ↦ x ⬝ᵥ φ = true) = 2 ^ (n - 1) := by
      have htot :
          #(Finset.univ.filter fun x : BitString n ↦ x ⬝ᵥ φ = true) +
            #(Finset.univ.filter fun x : BitString n ↦ x ⬝ᵥ φ = false) = 2 ^ n := by
        have hdisj :
            Disjoint
              (Finset.univ.filter fun x : BitString n ↦ x ⬝ᵥ φ = true)
              (Finset.univ.filter fun x : BitString n ↦ x ⬝ᵥ φ = false) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
          rw [hx1] at hx2
          exact Bool.noConfusion hx2
        have hunion :
            (Finset.univ.filter fun x : BitString n ↦ x ⬝ᵥ φ = true) ∪
              (Finset.univ.filter fun x : BitString n ↦ x ⬝ᵥ φ = false) = Finset.univ := by
          ext x
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          cases x ⬝ᵥ φ <;> simp
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, BitString.card]
      have hpow2 : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
        omega
      omega
    -- Hamming distance = |A| + |B| - 2 |A ∩ B| where A = {g = true}, B = {x · φ = true}
    set A := Finset.univ.filter fun x : BitString n ↦ g x = true
    set B := Finset.univ.filter fun x : BitString n ↦ x ⬝ᵥ φ = true
    have hdist_eq :
        hammingDist g (affineBool false φ) + 2 * #(A ∩ B) = #A + #B := by
      have hpt (x : BitString n) :
          (if g x ≠ affineBool false φ x then (1 : ℕ) else 0) +
            2 * (if x ∈ A ∩ B then 1 else 0) =
            (if x ∈ A then 1 else 0) + (if x ∈ B then 1 else 0) := by
        simp only [A, B, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
          affineBool_apply, Bool.false_xor]
        cases g x <;> cases x ⬝ᵥ φ <;> decide
      have hsum := Finset.sum_congr rfl fun x (_ : x ∈ (Finset.univ : Finset (BitString n))) ↦
        hpt x
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, Nat.cast_id] at hsum
      simpa only [hammingDist, Finset.filter_mem_eq_inter, Finset.univ_inter] using hsum
    have heven_dist : (2 : ℤ) ∣ (hammingDist g (affineBool false φ) : ℤ) := by
      have hsub : hammingDist g (affineBool false φ) = 2 * (2 ^ (n - 1) - #(A ∩ B)) := by
        omega
      exact ⟨(2 ^ (n - 1) - #(A ∩ B) : ℕ), by exact_mod_cast hsub⟩
    have h4mul : (4 : ℤ) ∣ 2 * (hammingDist g (affineBool false φ) : ℤ) := by
      obtain ⟨k, hk⟩ := heven_dist
      exact ⟨k, by linarith⟩
    exact dvd_sub hpow4 h4mul

/-- **Sharpened bound for balanced `8`-bit Boolean functions**: every balanced
`g : BooleanFunction 8` (in particular every coordinate and component function of any bijective
`8`-bit S-box) satisfies `nonlinearity g ≤ 118`. -/
theorem nonlinearity_le_118_of_balanced {g : BooleanFunction 8} (hbal : IsBalancedBool g) :
    nonlinearity g ≤ 118 := by
  have h20 : 20 ≤ maxAbsWalshNat g := by
    by_contra hlt
    have hle19 : maxAbsWalshNat g ≤ 19 := by omega
    have hle16 : ∀ φ : BitString 8, walshInt g φ ^ 2 ≤ 16 ^ 2 := by
      intro φ
      have h4 : 4 ∣ walshInt g φ := four_dvd_walshInt_of_balanced (by omega) hbal φ
      have hnat : (walshInt g φ).natAbs ≤ 19 :=
        ((maxAbsWalshNat_le_iff g 19).mp hle19) φ
      obtain ⟨k, hk⟩ := h4
      have hk4 : k.natAbs ≤ 4 := by
        have hmul : 4 * k.natAbs = (walshInt g φ).natAbs := by
          rw [hk, Int.natAbs_mul]
          rfl
        omega
      have hkabs : |k| ≤ 4 := by
        rw [Int.abs_eq_natAbs]
        exact_mod_cast hk4
      have hsqk : k ^ 2 ≤ 16 := by nlinarith [neg_le_of_abs_le hkabs, le_of_abs_le hkabs]
      rw [hk]
      nlinarith
    have hzero : walshInt g 0 = 0 := (isBalancedBool_iff_walshInt_zero (by omega) g).mp hbal
    have hparseval := walshInt_parseval g
    have hsum_split :
        ∑ φ : BitString 8, walshInt g φ ^ 2 =
          walshInt g 0 ^ 2 + ∑ φ ∈ Finset.univ.erase (0 : BitString 8), walshInt g φ ^ 2 :=
      (Finset.add_sum_erase Finset.univ (fun φ ↦ walshInt g φ ^ 2) (Finset.mem_univ 0)).symm
    have hsum_le :
        ∑ φ ∈ Finset.univ.erase (0 : BitString 8), walshInt g φ ^ 2 ≤
          255 * (16 : ℤ) ^ 2 := by
      calc
        ∑ φ ∈ Finset.univ.erase (0 : BitString 8), walshInt g φ ^ 2
          ≤ ∑ _φ ∈ Finset.univ.erase (0 : BitString 8), (16 : ℤ) ^ 2 :=
            Finset.sum_le_sum fun φ _ ↦ hle16 φ
        _ = 255 * (16 : ℤ) ^ 2 := by
            simp [Finset.card_erase_of_mem (Finset.mem_univ (0 : BitString 8))]
    rw [hsum_split, hzero] at hparseval
    norm_num at hparseval hsum_le
    omega
  rw [nonlinearity_eq_sub_div_two (by omega), maxAbsWalsh_eq_cast]
  have h20R : (20 : ℝ) ≤ (maxAbsWalshNat g : ℝ) := by exact_mod_cast h20
  norm_num
  linarith

/-- Adding an affine Boolean function `affineBool c a` permutes the Walsh spectrum up to sign. -/
theorem walshInt_xor_affineBool {n : ℕ} (g : BooleanFunction n) (c : Bool) (a φ : BitString n) :
    walshInt (fun x ↦ g x ^^ affineBool c a x) φ =
      (if c then (-1 : ℤ) else 1) * walshInt g (φ + a) := by
  unfold walshInt
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hdot : (x ⬝ᵥ (φ + a)) = ((x ⬝ᵥ φ) ^^ (x ⬝ᵥ a)) := by
    rw [dotProduct_add, Bool.add_eq_xor]
  simp only [affineBool_apply, hdot]
  cases c <;> cases g x <;> cases x ⬝ᵥ φ <;> cases x ⬝ᵥ a <;> decide

/-- **Affine invariance of nonlinearity**: XORing a Boolean function with any affine function
preserves its Walsh-spectrum nonlinearity. -/
theorem nonlinearity_affine_invariant {n : ℕ} (g : BooleanFunction n) (c : Bool)
    (a : BitString n) :
    nonlinearity (fun x ↦ g x ^^ affineBool c a x) = nonlinearity g := by
  have hmax : maxAbsWalshNat (fun x ↦ g x ^^ affineBool c a x) = maxAbsWalshNat g := by
    apply le_antisymm
    · rw [maxAbsWalshNat_le_iff]
      intro φ
      rw [walshInt_xor_affineBool, Int.natAbs_mul]
      have hc : (if c then (-1 : ℤ) else 1).natAbs = 1 := by cases c <;> rfl
      rw [hc, one_mul]
      exact Finset.le_sup (f := fun ψ : BitString n ↦ (walshInt g ψ).natAbs)
        (Finset.mem_univ (φ + a))
    · rw [maxAbsWalshNat_le_iff]
      intro ψ
      have hψ : ψ = (ψ + a) + a := by
        rw [add_assoc, BitString.add_self, add_zero]
      have heq := walshInt_xor_affineBool g c a (ψ + a)
      rw [← hψ] at heq
      have hnat : (walshInt (fun x ↦ g x ^^ affineBool c a x) (ψ + a)).natAbs =
          (walshInt g ψ).natAbs := by
        rw [heq, Int.natAbs_mul]
        have hc : (if c then (-1 : ℤ) else 1).natAbs = 1 := by cases c <;> rfl
        rw [hc, one_mul]
      rw [← hnat]
      exact Finset.le_sup (f := fun φ : BitString n ↦
        (walshInt (fun x ↦ g x ^^ affineBool c a x) φ).natAbs) (Finset.mem_univ (ψ + a))
  unfold nonlinearity maxAbsWalsh
  rw [hmax]

/-- The mean coordinate nonlinearity `(1 / m) ∑_w N_{g_w}` of an `(n, m)`-S-box (used in the
paper's numerical S-box reports, Section 3.2 `paper.md:75` and Section 4.1 `paper.md:208`). -/
noncomputable def sboxMeanNonlinearity {n m : ℕ} (S : SBox n m) : ℝ :=
  (∑ w : Fin m, nonlinearity (coordFunc S w)) / (m : ℝ)

/-- Evaluation formula for `sboxMeanNonlinearity`. -/
theorem sboxMeanNonlinearity_eq {n m : ℕ} (S : SBox n m) :
    sboxMeanNonlinearity S = (∑ w : Fin m, nonlinearity (coordFunc S w)) / (m : ℝ) := by
  rfl

/-- Maximum Walsh magnitude over all nonzero output component functions `β ≠ 0`. -/
def maxComponentAbsWalshNat {n m : ℕ} (S : SBox n m) : ℕ :=
  (Finset.univ.filter fun β : BitString m ↦ β ≠ 0).sup fun β ↦
    maxAbsWalshNat (componentFunc S β)

/-- Every nonzero component's maximum Walsh magnitude is at most `maxComponentAbsWalshNat S`. -/
theorem maxAbsWalshNat_le_maxComponentAbsWalshNat {n m : ℕ} (S : SBox n m)
    {β : BitString m} (hβ : β ≠ 0) :
    maxAbsWalshNat (componentFunc S β) ≤ maxComponentAbsWalshNat S :=
  Finset.le_sup (f := fun γ ↦ maxAbsWalshNat (componentFunc S γ))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ β, hβ⟩)

/-- Characterization of `maxComponentAbsWalshNat S ≤ M`. -/
theorem maxComponentAbsWalshNat_le_iff {n m : ℕ} (S : SBox n m) (M : ℕ) :
    maxComponentAbsWalshNat S ≤ M ↔
      ∀ β : BitString m, β ≠ 0 → maxAbsWalshNat (componentFunc S β) ≤ M := by
  simp [maxComponentAbsWalshNat]

/-- Exact characterization of `maxComponentAbsWalshNat S = M` by an upper bound and witness. -/
theorem maxComponentAbsWalshNat_eq_of_bounds {n m : ℕ} (S : SBox n m) (M : ℕ)
    (hub : ∀ β : BitString m, β ≠ 0 → maxAbsWalshNat (componentFunc S β) ≤ M)
    (hlb : ∃ β : BitString m, β ≠ 0 ∧ maxAbsWalshNat (componentFunc S β) = M) :
    maxComponentAbsWalshNat S = M := by
  apply le_antisymm
  · exact (maxComponentAbsWalshNat_le_iff S M).mpr hub
  · obtain ⟨β, hβ, heq⟩ := hlb
    rw [← heq]
    exact Finset.le_sup (f := fun γ ↦ maxAbsWalshNat (componentFunc S γ))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ β, hβ⟩)

/-- Cryptographic minimum component nonlinearity `min_{β ≠ 0} N_{S · β}` of an `(n, m)`-S-box. -/
noncomputable def sboxMinNonlinearity {n m : ℕ} (S : SBox n m) : ℝ :=
  (2 : ℝ) ^ (n - 1) * (1 - ((2 : ℝ) ^ n)⁻¹ * (maxComponentAbsWalshNat S : ℝ))

/-- Simplified formula for `sboxMinNonlinearity` (`1 ≤ n`). -/
theorem sboxMinNonlinearity_eq_sub_div_two {n m : ℕ} (hn : 1 ≤ n) (S : SBox n m) :
    sboxMinNonlinearity S = ((2 : ℝ) ^ n - (maxComponentAbsWalshNat S : ℝ)) / 2 := by
  unfold sboxMinNonlinearity
  have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  have hne : ((2 : ℝ) ^ (n - 1)) ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [hpow]
  field_simp [hne]

/-- `sboxMinNonlinearity S` is at most every nonzero component nonlinearity. -/
theorem sboxMinNonlinearity_le_component {n m : ℕ} (hn : 1 ≤ n) (S : SBox n m)
    {β : BitString m} (hβ : β ≠ 0) :
    sboxMinNonlinearity S ≤ nonlinearity (componentFunc S β) := by
  rw [sboxMinNonlinearity_eq_sub_div_two hn, nonlinearity_eq_sub_div_two hn, maxAbsWalsh_eq_cast]
  have hle : maxAbsWalshNat (componentFunc S β) ≤ maxComponentAbsWalshNat S :=
    Finset.le_sup (f := fun γ ↦ maxAbsWalshNat (componentFunc S γ))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ β, hβ⟩)
  have hleR : (maxAbsWalshNat (componentFunc S β) : ℝ) ≤ (maxComponentAbsWalshNat S : ℝ) := by
    exact_mod_cast hle
  linarith

/-- For `1 ≤ m`, `sboxMinNonlinearity S` is attained by some nonzero component `β ≠ 0`. -/
theorem exists_component_nonlinearity_eq_sboxMinNonlinearity {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (S : SBox n m) :
    ∃ β : BitString m, β ≠ 0 ∧ nonlinearity (componentFunc S β) = sboxMinNonlinearity S := by
  have hne : (Finset.univ.filter fun β : BitString m ↦ β ≠ 0).Nonempty :=
    ⟨unitVec ⟨0, hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, unitVec_ne_zero _⟩⟩
  obtain ⟨β, hβmem, hβeq⟩ :=
    Finset.exists_mem_eq_sup _ hne (fun γ ↦ maxAbsWalshNat (componentFunc S γ))
  have hβ : β ≠ 0 := (Finset.mem_filter.mp hβmem).2
  refine ⟨β, hβ, ?_⟩
  rw [nonlinearity_eq_sub_div_two hn, sboxMinNonlinearity_eq_sub_div_two hn, maxAbsWalsh_eq_cast]
  have hcast :
      (maxAbsWalshNat (componentFunc S β) : ℝ) = (maxComponentAbsWalshNat S : ℝ) := by
    exact_mod_cast hβeq.symm
  rw [hcast]

/-- Minimum component nonlinearity is at most mean coordinate nonlinearity (`1 ≤ n`, `1 ≤ m`). -/
theorem sboxMinNonlinearity_le_sboxMeanNonlinearity {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (S : SBox n m) :
    sboxMinNonlinearity S ≤ sboxMeanNonlinearity S := by
  rw [sboxMeanNonlinearity_eq]
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rw [le_div_iff₀ hmpos]
  calc
    sboxMinNonlinearity S * (m : ℝ)
      = ∑ _w : Fin m, sboxMinNonlinearity S := by simp [mul_comm]
    _ ≤ ∑ w : Fin m, nonlinearity (coordFunc S w) := by
        refine Finset.sum_le_sum fun w _ ↦ ?_
        rw [← componentFunc_unitVec]
        exact sboxMinNonlinearity_le_component hn S (unitVec_ne_zero w)

end Papers.arxiv_2206_09424
