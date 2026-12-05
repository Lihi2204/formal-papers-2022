module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Movasati, "Computing the lines of a
   smooth cubic surface", arXiv:2210.13947, https://arxiv.org/abs/2210.13947, DOI:
   https://doi.org/10.4310/arkiv.2025.v63.n2.a7. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariables.MonomialSeries.Abel
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Papers.arxiv_2210_13947.FermatLines

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.RingTheory.MvPowerSeries.Inverse

/-!
# Formal Period Series, Convergence, and Errata Counterexamples for Fermat Cubic Lines

Formalization under standard Lean axioms of the multivariate formal power series `p_{ij}(k, t)`
over `ℚ(ζ₆)`, the `2×2` determinants `c_{i₁ i₂ j₁ j₂}(k, t)`, their exact multinomial majorant
bound yielding absolute summability and complex-analyticity on `Metric.ball 0 (1 / 20)`, exact
evaluation at `t = 0`, invertibility of the key determinant series
`cSeries k 0 k.nCoord 0 k.nCoord`, and compiling disproofs for two errata in
`main.tex`.

## Main declarations

- **Formal series and evaluation**: `Papers.«arxiv-2210.13947».betaMat`,
  `Papers.«arxiv-2210.13947».aStar`,
  `Papers.«arxiv-2210.13947».IsAdmissibleExponent`,
  `Papers.«arxiv-2210.13947».pCoeff`, `Papers.«arxiv-2210.13947».pSeries`,
  `Papers.«arxiv-2210.13947».coeff_pSeries`,
  `Papers.«arxiv-2210.13947».pSeries_symm`,
  `Papers.«arxiv-2210.13947».cSeries`, `Papers.«arxiv-2210.13947».pTerm`,
  `Papers.«arxiv-2210.13947».pEval`, `Papers.«arxiv-2210.13947».cEval`.
- **Majorant, convergence, symmetry, and `t = 0` values**:
  `Papers.«arxiv-2210.13947».norm_cyclotomic6ToComplex_pCoeff_le`,
  `Papers.«arxiv-2210.13947».summable_norm_pEval`,
  `Papers.«arxiv-2210.13947».summable_pEval`,
  `Papers.«arxiv-2210.13947».analyticOnNhd_pEval`,
  `Papers.«arxiv-2210.13947».analyticOnNhd_cEval`,
  `Papers.«arxiv-2210.13947».pEval_symm`,
  `Papers.«arxiv-2210.13947».pCoeff_zero`,
  `Papers.«arxiv-2210.13947».pEval_zero`,
  `Papers.«arxiv-2210.13947».cEval_zero_key`,
  `Papers.«arxiv-2210.13947».cEval_zero_key_ne_zero`,
  `Papers.«arxiv-2210.13947».isUnit_cSeries_key`.
- **Errata disproofs and `t = 0` repair**:
  `Papers.«arxiv-2210.13947».carolinePilarLiteralEq₁`,
  `Papers.«arxiv-2210.13947».carolinePilarLiteralEq₂`,
  `Papers.«arxiv-2210.13947».carolinePilarLiteralLocus`,
  `Papers.«arxiv-2210.13947».erratum_carolinePilar_literal_zero_at_fermat`,
  `Papers.«arxiv-2210.13947».permutedCarolinePilarEq₁`,
  `Papers.«arxiv-2210.13947».permutedCarolinePilarEq₂`,
  `Papers.«arxiv-2210.13947».permutedCarolinePilarLocus`,
  `Papers.«arxiv-2210.13947».permutedCarolinePilarLocus_zero_eq_fermatLine`,
  `Papers.«arxiv-2210.13947».divergenceTestExponent`,
  `Papers.«arxiv-2210.13947».erratum_pSeries_diverges_on_smoothLocus`.

## Source correspondence

In `main.tex`:

- `\label{15.12.16-2022}` and `\label{TheLastMistake2017}` (lines 364--396): `betaMat`, `aStar`,
  `IsAdmissibleExponent`, `pCoeff`, `pSeries`, `cSeries`, `pEval`, `cEval`,
  `norm_cyclotomic6ToComplex_pCoeff_le`, `summable_pEval`, `analyticOnNhd_pEval`,
  `analyticOnNhd_cEval`, `isUnit_cSeries_key`.
- Lines 449--458 (`A(0)` and `c_{0202}(0) ≠ 0`): `pEval_zero`, `cEval_zero_key`,
  `cEval_zero_key_ne_zero`.
- `\label{CarolinePilar2022}` (lines 353--363) and `\label{main}` (lines 350--395):
  `erratum_carolinePilar_literal_zero_at_fermat`, `permutedCarolinePilarLocus_zero_eq_fermatLine`,
  `erratum_pSeries_diverges_on_smoothLocus`.

## Formalization notes

1. Literal `\label{CarolinePilar2022}` hardcodes rows `0, 2` and columns `0, 1, 2, 3`, so for
   `k.partition = .twoOneThree` all five coefficients vanish at `t = 0` and `[1 : 0 : 0 : 0]` is
   an off-surface zero (`erratum_carolinePilar_literal_zero_at_fermat`). Permuting via
   `(0, k.mCoord, k.nCoord, k.lCoord)` recovers `fermatLine k` at `t = 0`
   (`permutedCarolinePilarLocus_zero_eq_fermatLine`).
2. Statement `\label{main}` claims validity for all `t ∈ \T`, whereas
   `pEval ⟨.oneTwoThree, 0, 0⟩ 0 2` diverges at `t₀ = 2 · e_{(0,0,0,3)} ∈ cubicSmoothLocus`
   (`erratum_pSeries_diverges_on_smoothLocus`).
-/

@[expose] public section

namespace Papers.arxiv_2210_13947

open scoped LinearAlgebra.Projectivization

/-! ### Part 4: Formal Series `p_{ij}(k, t)` and Convergent Evaluation -/

section FormalSeries

/-- Exponent vector `\beta_{ij}` of the degree-2 monomial `x_i x_j`. -/
def betaMat (i j : Fin 4) : Fin 4 → ℕ :=
  Pi.single i 1 + Pi.single j 1

/-- Definitional unfolding of `betaMat`. -/
theorem betaMat_def (i j : Fin 4) : betaMat i j = Pi.single i 1 + Pi.single j 1 := by rfl

/-- `betaMat i j` is symmetric in `i` and `j`. -/
theorem betaMat_comm (i j : Fin 4) : betaMat i j = betaMat j i := by
  simp only [betaMat_def, add_comm]

private lemma betaMat_eq_ite (i j s : Fin 4) :
    betaMat i j s = (if s = i then 1 else 0) + (if s = j then 1 else 0) := by
  simp [betaMat_def, Pi.single_apply, eq_comm]

private lemma betaMat_add_one_of_ne {i j s : Fin 4} (hi : s ≠ i) (hj : s ≠ j) :
    betaMat i j s + 1 = 1 := by
  rw [betaMat_eq_ite, ite_eq_right (fun h ↦ (hi h).elim), ite_eq_right (fun h ↦ (hj h).elim)]

private lemma betaMat_add_one_of_eq_left {i j : Fin 4} (hne : i ≠ j) :
    betaMat i j i + 1 = 2 := by
  rw [betaMat_eq_ite]
  simp only [↓reduceIte, hne]

private lemma betaMat_add_one_of_eq_right {i j : Fin 4} (hne : i ≠ j) :
    betaMat i j j + 1 = 2 := by
  rw [betaMat_eq_ite]
  simp only [hne.symm, ↓reduceIte]

/-- Weighted sum `a^* = \sum_{\alpha} a_\alpha \cdot \alpha` in `Fin 4 → ℕ`. -/
def aStar (a : CubicExponent →₀ ℕ) : Fin 4 → ℕ :=
  ∑ α ∈ a.support, a α • α.1

/-- Definitional unfolding of `aStar`. -/
theorem aStar_def (a : CubicExponent →₀ ℕ) : aStar a = ∑ α ∈ a.support, a α • α.1 := by rfl

/-- Coordinatewise formula for `aStar`. -/
theorem aStar_apply (a : CubicExponent →₀ ℕ) (s : Fin 4) :
    aStar a s = ∑ α : CubicExponent, a α * α.1 s := by
  rw [aStar_def, Finset.sum_apply, Finset.sum_subset (Finset.subset_univ _)]
  · simp
  · intro α _ hα
    rw [Finsupp.notMem_support_iff.mp hα, zero_smul, Pi.zero_apply]

/-- `aStar 0 = 0`. -/
@[simp, grind =]
theorem aStar_zero : aStar (0 : CubicExponent →₀ ℕ) = 0 := by
  ext s; simp [aStar_apply]

/-- Total degree identity `\sum_s a^*_s = 3 \sum_\alpha a_\alpha`. -/
theorem sum_aStar (a : CubicExponent →₀ ℕ) :
    ∑ s : Fin 4, aStar a s = 3 * ∑ α : CubicExponent, a α := by
  simp_rw [aStar_apply]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← Finset.mul_sum, α.2, mul_comm]

/-- Paired fractional-part admissibility condition on `a : CubicExponent →₀ ℕ` for the Fermat
line period series. -/
def IsAdmissibleExponent (k : FermatLineIndex) (i j : Fin 4) (a : CubicExponent →₀ ℕ) : Prop :=
  fracPart (((betaMat i j 0 + aStar a 0 + 1 : ℕ) : ℚ) / 3) +
    fracPart (((betaMat i j k.mCoord + aStar a k.mCoord + 1 : ℕ) : ℚ) / 3) = 1 ∧
  fracPart (((betaMat i j k.nCoord + aStar a k.nCoord + 1 : ℕ) : ℚ) / 3) +
    fracPart (((betaMat i j k.lCoord + aStar a k.lCoord + 1 : ℕ) : ℚ) / 3) = 1

/-- Definitional unfolding of `IsAdmissibleExponent`. -/
theorem isAdmissibleExponent_def (k : FermatLineIndex) (i j : Fin 4)
    (a : CubicExponent →₀ ℕ) :
    IsAdmissibleExponent k i j a =
      (fracPart (((betaMat i j 0 + aStar a 0 + 1 : ℕ) : ℚ) / 3) +
          fracPart (((betaMat i j k.mCoord + aStar a k.mCoord + 1 : ℕ) : ℚ) / 3) = 1 ∧
        fracPart (((betaMat i j k.nCoord + aStar a k.nCoord + 1 : ℕ) : ℚ) / 3) +
          fracPart (((betaMat i j k.lCoord + aStar a k.lCoord + 1 : ℕ) : ℚ) / 3) = 1) := by
  rfl

instance (k : FermatLineIndex) (i j : Fin 4) (a : CubicExponent →₀ ℕ) :
    Decidable (IsAdmissibleExponent k i j a) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Symmetry of `IsAdmissibleExponent` in `(i, j)`. -/
theorem isAdmissibleExponent_comm (k : FermatLineIndex) (i j : Fin 4)
    (a : CubicExponent →₀ ℕ) :
    IsAdmissibleExponent k i j a ↔ IsAdmissibleExponent k j i a := by
  simp only [isAdmissibleExponent_def, betaMat_comm]

/-- Remainder-modulo-3 characterization of `IsAdmissibleExponent`. -/
theorem isAdmissibleExponent_iff_mod (k : FermatLineIndex) (i j : Fin 4)
    (a : CubicExponent →₀ ℕ) :
    IsAdmissibleExponent k i j a ↔
      (betaMat i j 0 + aStar a 0 + 1) % 3 +
          (betaMat i j k.mCoord + aStar a k.mCoord + 1) % 3 = 3 ∧
        (betaMat i j k.nCoord + aStar a k.nCoord + 1) % 3 +
          (betaMat i j k.lCoord + aStar a k.lCoord + 1) % 3 = 3 := by
  have hfrac (n : ℕ) : fracPart ((n : ℚ) / 3) = ((n % 3 : ℕ) : ℚ) / 3 := by
    have hdiv : n = 3 * (n / 3) + n % 3 := (Nat.div_add_mod n 3).symm
    conv_lhs => rw [hdiv]
    exact fracPart_add_div_three (Nat.mod_lt n (by norm_num))
  have hpair (u v : ℕ) :
      fracPart ((u : ℚ) / 3) + fracPart ((v : ℚ) / 3) = 1 ↔ u % 3 + v % 3 = 3 := by
    rw [hfrac u, hfrac v]
    constructor
    · intro h
      have hq : ((u % 3 + v % 3 : ℕ) : ℚ) = 3 := by push_cast; linarith
      exact_mod_cast hq
    · intro h
      have hq : ((u % 3 + v % 3 : ℕ) : ℚ) = 3 := by exact_mod_cast h
      push_cast at hq
      linarith
  rw [isAdmissibleExponent_def, hpair, hpair]

/-- Coefficient of `t^a` in the formal period series `p_{ij}(k, t)` over `ℚ(ζ₆)`. -/
noncomputable def pCoeff (k : FermatLineIndex) (i j : Fin 4) (a : CubicExponent →₀ ℕ) :
    CyclotomicField 6 ℚ :=
  if IsAdmissibleExponent k i j a then
    algebraMap ℚ (CyclotomicField 6 ℚ)
      ((∏ α : CubicExponent, ((a α).factorial : ℚ))⁻¹ *
        ∏ s : Fin 4, fallingRatProd (((betaMat i j s + aStar a s + 1 : ℕ) : ℚ) / 3)) *
      k.ζ₁ ^ modThree (betaMat i j 0 + aStar a 0 + 1 : ℕ) *
      k.ζ₂ ^ modThree (betaMat i j k.nCoord + aStar a k.nCoord + 1 : ℕ)
  else 0

/-- Definitional unfolding of `pCoeff`. -/
theorem pCoeff_def (k : FermatLineIndex) (i j : Fin 4) (a : CubicExponent →₀ ℕ) :
    pCoeff k i j a =
      if IsAdmissibleExponent k i j a then
        algebraMap ℚ (CyclotomicField 6 ℚ)
          ((∏ α : CubicExponent, ((a α).factorial : ℚ))⁻¹ *
            ∏ s : Fin 4, fallingRatProd (((betaMat i j s + aStar a s + 1 : ℕ) : ℚ) / 3)) *
          k.ζ₁ ^ modThree (betaMat i j 0 + aStar a 0 + 1 : ℕ) *
          k.ζ₂ ^ modThree (betaMat i j k.nCoord + aStar a k.nCoord + 1 : ℕ)
      else 0 := by
  rfl

/-- Symmetry `pCoeff k i j a = pCoeff k j i a`. -/
theorem pCoeff_symm (k : FermatLineIndex) (i j : Fin 4) (a : CubicExponent →₀ ℕ) :
    pCoeff k i j a = pCoeff k j i a := by
  simp only [pCoeff_def, isAdmissibleExponent_comm, betaMat_comm]

/-- Formal multivariate power series `p_{ij}(k, t) ∈ MvPowerSeries CubicExponent ℚ(ζ₆)`. -/
noncomputable def pSeries (k : FermatLineIndex) (i j : Fin 4) :
    MvPowerSeries CubicExponent (CyclotomicField 6 ℚ) :=
  fun a ↦ pCoeff k i j a

/-- Definitional unfolding of `pSeries`. -/
theorem pSeries_def (k : FermatLineIndex) (i j : Fin 4) :
    pSeries k i j = fun a ↦ pCoeff k i j a := by
  rfl

/-- Coefficient extraction for `pSeries`. -/
@[simp, grind =]
theorem coeff_pSeries (k : FermatLineIndex) (i j : Fin 4) (a : CubicExponent →₀ ℕ) :
    MvPowerSeries.coeff a (pSeries k i j) = pCoeff k i j a := by
  rfl

/-- Symmetry `pSeries k i j = pSeries k j i`. -/
theorem pSeries_symm (k : FermatLineIndex) (i j : Fin 4) : pSeries k i j = pSeries k j i := by
  ext a
  exact pCoeff_symm k i j a

/-- `2×2` determinant series `c_{i₁ i₂ j₁ j₂} = p_{i₁ j₁} p_{i₂ j₂} - p_{i₁ j₂} p_{i₂ j₁}`. -/
noncomputable def cSeries (k : FermatLineIndex) (i₁ i₂ j₁ j₂ : Fin 4) :
    MvPowerSeries CubicExponent (CyclotomicField 6 ℚ) :=
  pSeries k i₁ j₁ * pSeries k i₂ j₂ - pSeries k i₁ j₂ * pSeries k i₂ j₁

/-- Definitional unfolding of `cSeries`. -/
theorem cSeries_def (k : FermatLineIndex) (i₁ i₂ j₁ j₂ : Fin 4) :
    cSeries k i₁ i₂ j₁ j₂ =
      pSeries k i₁ j₁ * pSeries k i₂ j₂ - pSeries k i₁ j₂ * pSeries k i₂ j₁ := by
  rfl

/-- Individual `a`-th term of the complex evaluation of `pSeries k i j` at `t`. -/
noncomputable def pTerm (k : FermatLineIndex) (i j : Fin 4) (t : CubicExponent → ℂ)
    (a : CubicExponent →₀ ℕ) : ℂ :=
  (a.prod fun α n ↦ t α ^ n) * cyclotomic6ToComplex (pCoeff k i j a)

/-- Definitional unfolding of `pTerm`. -/
theorem pTerm_def (k : FermatLineIndex) (i j : Fin 4) (t : CubicExponent → ℂ)
    (a : CubicExponent →₀ ℕ) :
    pTerm k i j t a = (a.prod fun α n ↦ t α ^ n) * cyclotomic6ToComplex (pCoeff k i j a) := by
  rfl

/-- Complex evaluation `p_{ij}(k, t)` as an unconditional `tsum`. -/
noncomputable def pEval (k : FermatLineIndex) (i j : Fin 4) (t : CubicExponent → ℂ) : ℂ :=
  ∑' a : CubicExponent →₀ ℕ, pTerm k i j t a

/-- Definitional unfolding of `pEval`. -/
theorem pEval_def (k : FermatLineIndex) (i j : Fin 4) (t : CubicExponent → ℂ) :
    pEval k i j t = ∑' a : CubicExponent →₀ ℕ, pTerm k i j t a := by
  rfl

/-- Complex evaluation of the `2×2` determinant `c_{i₁ i₂ j₁ j₂}(k, t)`. -/
noncomputable def cEval (k : FermatLineIndex) (i₁ i₂ j₁ j₂ : Fin 4)
    (t : CubicExponent → ℂ) : ℂ :=
  pEval k i₁ j₁ t * pEval k i₂ j₂ t - pEval k i₁ j₂ t * pEval k i₂ j₁ t

/-- Definitional unfolding of `cEval`. -/
theorem cEval_def (k : FermatLineIndex) (i₁ i₂ j₁ j₂ : Fin 4) (t : CubicExponent → ℂ) :
    cEval k i₁ i₂ j₁ j₂ t =
      pEval k i₁ j₁ t * pEval k i₂ j₂ t - pEval k i₁ j₂ t * pEval k i₂ j₁ t := by
  rfl

private lemma coord_dichotomy (k : FermatLineIndex) (s : Fin 4) :
    (s = 0 ∨ s = k.mCoord) ∨ (s = k.nCoord ∨ s = k.lCoord) := by
  generalize hu_eq : k.perm.symm s = u
  have hu : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by fin_cases u <;> simp
  rcases hu with rfl | rfl | rfl | rfl
  · left; left; simpa using (congrArg k.perm hu_eq.symm).symm
  · left; right; simpa using (congrArg k.perm hu_eq.symm).symm
  · right; left; simpa using (congrArg k.perm hu_eq.symm).symm
  · right; right; simpa using (congrArg k.perm hu_eq.symm).symm

private lemma factorial_sum_le_card_pow_mul_prod {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∑ i ∈ s, f i).factorial ≤ s.card ^ (∑ i ∈ s, f i) * ∏ i ∈ s, (f i).factorial := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx, Finset.card_insert_of_notMem hx]
    set A := f x
    set B := ∑ i ∈ s, f i
    have hbin : (A + B).choose A * s.card ^ B ≤ (s.card + 1) ^ (A + B) := by
      rw [add_comm s.card 1, add_pow]
      have hterm := Finset.single_le_sum (f := fun j ↦ 1 ^ j * s.card ^ (A + B - j) *
          ((A + B).choose j : ℕ)) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_add_right A B)))
      rw [mul_comm]
      simpa only [one_pow, one_mul, Nat.add_sub_cancel_left, Nat.cast_id,
        Nat.succ_eq_add_one] using hterm
    calc
      (A + B).factorial = (A + B).choose A * A.factorial * B.factorial := by
        rw [← Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right A B),
          Nat.add_sub_cancel_left, mul_assoc]
      _ ≤ (A + B).choose A * A.factorial * (s.card ^ B * ∏ i ∈ s, (f i).factorial) :=
        Nat.mul_le_mul_left _ ih
      _ = ((A + B).choose A * s.card ^ B) * (A.factorial * ∏ i ∈ s, (f i).factorial) := by ring
      _ ≤ (s.card + 1) ^ (A + B) * (A.factorial * ∏ i ∈ s, (f i).factorial) :=
        Nat.mul_le_mul_right _ hbin

private lemma nat_pair_rem_mem_one_two {a b : ℕ} (ha : a < 3) (hb : b < 3) (hab : a + b = 3) :
    (a = 1 ∨ a = 2) ∧ (b = 1 ∨ b = 2) := by omega

private lemma nat_sum_eq_of_split {N Q R A : ℕ}
    (h1 : N = 3 * A + 6) (h2 : R = 6) (h3 : N = 3 * Q + R) : Q = A := by omega

private lemma falling_prod_le_sum_factorial (k : FermatLineIndex) (i j : Fin 4)
    (aF : CubicExponent →₀ ℕ) (hadm : IsAdmissibleExponent k i j aF) :
    0 < ∏ s : Fin 4, fallingRatProd (((betaMat i j s + aStar aF s + 1 : ℕ) : ℚ) / 3) ∧
      ∏ s : Fin 4, fallingRatProd (((betaMat i j s + aStar aF s + 1 : ℕ) : ℚ) / 3) ≤
        ((∑ α : CubicExponent, aF α).factorial : ℚ) := by
  have hbeta : ∑ s : Fin 4, betaMat i j s = 2 := by
    simp [betaMat_def, Finset.sum_add_distrib]
  set n : Fin 4 → ℕ := fun s ↦ betaMat i j s + aStar aF s + 1
  set q : Fin 4 → ℕ := fun s ↦ n s / 3
  set r : Fin 4 → ℕ := fun s ↦ n s % 3
  obtain ⟨hmod₁, hmod₂⟩ := (isAdmissibleExponent_iff_mod k i j aF).mp hadm
  have hrem : ∀ s : Fin 4, r s = 1 ∨ r s = 2 := by
    have h0m := nat_pair_rem_mem_one_two (Nat.mod_lt (n 0) (by norm_num))
      (Nat.mod_lt (n k.mCoord) (by norm_num)) hmod₁
    have hnl := nat_pair_rem_mem_one_two (Nat.mod_lt (n k.nCoord) (by norm_num))
      (Nat.mod_lt (n k.lCoord) (by norm_num)) hmod₂
    intro s
    rcases coord_dichotomy k s with (rfl | rfl) | (rfl | rfl)
    · exact h0m.1
    · exact h0m.2
    · exact hnl.1
    · exact hnl.2
  have hfall : ∀ s : Fin 4, 0 < fallingRatProd ((n s : ℚ) / 3) ∧
      fallingRatProd ((n s : ℚ) / 3) ≤ ((q s).factorial : ℚ) := fun s ↦ by
    have hdiv : n s = 3 * q s + r s := (Nat.div_add_mod (n s) 3).symm
    conv_lhs => rw [hdiv]
    conv_rhs => rw [hdiv]
    exact fallingRatProd_add_div_three (q s) (hrem s)
  have hsum_n : ∑ s : Fin 4, n s = 3 * (∑ α : CubicExponent, aF α) + 6 := by
    simp only [n, Finset.sum_add_distrib, hbeta, sum_aStar, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]; ring
  have hsum_r : ∑ s : Fin 4, r s = 6 := by
    rw [← Fintype.sum_equiv k.perm (fun s ↦ r (k.perm s)) r (fun _ ↦ rfl), Fin.sum_univ_four]
    simp only [FermatLineIndex.perm_zero, FermatLineIndex.perm_one, FermatLineIndex.perm_two,
      FermatLineIndex.perm_three]
    rw [add_assoc (r 0 + r k.mCoord), hmod₁, hmod₂]
  have hsplit : ∑ s : Fin 4, n s = 3 * ∑ s : Fin 4, q s + ∑ s : Fin 4, r s := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ (Nat.div_add_mod (n s) 3).symm
  have hsum_q := nat_sum_eq_of_split hsum_n hsum_r hsplit
  have hprod_le_q : ∏ s : Fin 4, fallingRatProd ((n s : ℚ) / 3) ≤
      ((∏ s : Fin 4, (q s).factorial : ℕ) : ℚ) := by
    rw [Nat.cast_prod]
    exact Finset.prod_le_prod₀ (fun s _ ↦ (hfall s).1.le) fun s _ ↦ (hfall s).2
  have hq_le_a : ∏ s : Fin 4, (q s).factorial ≤ (∑ α : CubicExponent, aF α).factorial := by
    rw [← hsum_q]
    exact Nat.le_of_dvd (Nat.factorial_pos _) (Nat.prod_factorial_dvd_factorial_sum _ _)
  exact ⟨Finset.prod_pos fun s _ ↦ (hfall s).1, hprod_le_q.trans (Nat.cast_le.mpr hq_le_a)⟩

private lemma cubic_factorial_sum_le_twenty_pow (aF : CubicExponent →₀ ℕ) :
    (∑ α : CubicExponent, aF α).factorial ≤
      20 ^ (∑ α : CubicExponent, aF α) * ∏ α : CubicExponent, (aF α).factorial := by
  have hgen :=
    factorial_sum_le_card_pow_mul_prod (Finset.univ : Finset CubicExponent) (fun α ↦ aF α)
  rw [Finset.card_univ, card_cubicExponent] at hgen; exact hgen

private lemma rat_inv_mul_le_of_bounds {x : ℚ} {P Q M : ℕ}
    (hx : 0 < x) (hP : 0 < P) (hxQ : x ≤ Q) (hQM : Q ≤ M * P) :
    0 ≤ (P : ℚ)⁻¹ * x ∧ (P : ℚ)⁻¹ * x ≤ M := by
  have hP_pos : (0 : ℚ) < P := Nat.cast_pos.mpr hP
  refine ⟨mul_nonneg (inv_nonneg.mpr hP_pos.le) hx.le, ?_⟩
  rw [inv_mul_le_iff₀ hP_pos]
  have h := Nat.cast_le (α := ℚ).mpr hQM
  rw [Nat.cast_mul, mul_comm] at h
  exact hxQ.trans h

private lemma falling_prod_bound_of_admissible (k : FermatLineIndex) (i j : Fin 4)
    (aF : CubicExponent →₀ ℕ) (hadm : IsAdmissibleExponent k i j aF) :
    0 ≤ (∏ α : CubicExponent, ((aF α).factorial : ℚ))⁻¹ *
        ∏ s : Fin 4, fallingRatProd (((betaMat i j s + aStar aF s + 1 : ℕ) : ℚ) / 3) ∧
      (∏ α : CubicExponent, ((aF α).factorial : ℚ))⁻¹ *
          ∏ s : Fin 4, fallingRatProd (((betaMat i j s + aStar aF s + 1 : ℕ) : ℚ) / 3) ≤
        (20 : ℚ) ^ (∑ α : CubicExponent, aF α) := by
  obtain ⟨hx, hxQ⟩ := falling_prod_le_sum_factorial k i j aF hadm
  have hP : 0 < ∏ α : CubicExponent, (aF α).factorial :=
    Finset.prod_pos fun α _ ↦ Nat.factorial_pos (aF α)
  have h := rat_inv_mul_le_of_bounds hx hP hxQ (cubic_factorial_sum_le_twenty_pow aF)
  rw [Nat.cast_prod] at h
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using h

/-- Exact multinomial majorant bound on the coefficients of `pSeries k i j`. -/
theorem norm_cyclotomic6ToComplex_pCoeff_le (k : FermatLineIndex) (i j : Fin 4)
    (a : CubicExponent → ℕ) :
    ‖cyclotomic6ToComplex (pCoeff k i j (Finsupp.equivFunOnFinite.symm a))‖ ≤
      (20 : ℝ) ^ (∑ α : CubicExponent, a α) := by
  set aF : CubicExponent →₀ ℕ := Finsupp.equivFunOnFinite.symm a
  have hsum_eq : ∑ α : CubicExponent, aF α = ∑ α : CubicExponent, a α := by
    refine Finset.sum_congr rfl fun α _ ↦ Finsupp.equivFunOnFinite_symm_apply_apply a α
  rw [pCoeff_def]
  split_ifs with hadm
  · rw [map_mul, map_mul, map_pow, map_pow, norm_mul, norm_mul,
      FermatLineIndex.ζ₁C_eq, FermatLineIndex.ζ₂C_eq, norm_pow, k.norm_ζ₁C, one_pow,
      norm_pow, k.norm_ζ₂C, one_pow, mul_one, mul_one, cyclotomic6ToComplex.commutes]
    change ‖((_ : ℚ) : ℂ)‖ ≤ _
    rw [Complex.norm_ratCast]
    obtain ⟨h0, hle⟩ := falling_prod_bound_of_admissible k i j aF hadm
    rw [abs_of_nonneg (Rat.cast_nonneg.mpr h0), ← hsum_eq]
    simpa only [Rat.cast_pow, Rat.cast_ofNat] using Rat.cast_le (K := ℝ).mpr hle
  · rw [map_zero, norm_zero]
    positivity

private lemma norm_smul_pCoeff_le_one (k : FermatLineIndex) (i j : Fin 4)
    (a : CubicExponent → ℕ) :
    ‖(∏ α : CubicExponent, ((1 / 20 : ℝ) : ℂ) ^ a α) •
      cyclotomic6ToComplex (pCoeff k i j (Finsupp.equivFunOnFinite.symm a))‖ ≤ 1 := by
  rw [norm_smul, norm_prod]
  have hnorm_w : ‖((1 / 20 : ℝ) : ℂ)‖ = (1 / 20 : ℝ) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  simp_rw [norm_pow, hnorm_w, Finset.prod_pow_eq_pow_sum]
  calc
    (1 / 20 : ℝ) ^ (∑ α : CubicExponent, a α) *
        ‖cyclotomic6ToComplex (pCoeff k i j (Finsupp.equivFunOnFinite.symm a))‖
        ≤ (1 / 20 : ℝ) ^ (∑ α : CubicExponent, a α) * (20 : ℝ) ^ (∑ α : CubicExponent, a α) :=
      mul_le_mul_of_nonneg_left (norm_cyclotomic6ToComplex_pCoeff_le k i j a) (by positivity)
    _ = ((1 / 20 : ℝ) * 20) ^ (∑ α : CubicExponent, a α) := by rw [← mul_pow]
    _ = 1 := by norm_num

private lemma pTerm_equiv_fun (k : FermatLineIndex) (i j : Fin 4) (t : CubicExponent → ℂ)
    (a : CubicExponent → ℕ) :
    pTerm k i j t (Finsupp.equivFunOnFinite.symm a) =
      (∏ α : CubicExponent, t α ^ a α) •
        cyclotomic6ToComplex (pCoeff k i j (Finsupp.equivFunOnFinite.symm a)) := by
  rw [pTerm_def, smul_eq_mul,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
  rfl

/-- Absolute summability of `pTerm k i j t` whenever `‖t α‖ < 1 / 20` for all `α`. -/
theorem summable_norm_pEval (k : FermatLineIndex) (i j : Fin 4) {t : CubicExponent → ℂ}
    (ht : ∀ α, ‖t α‖ < 1 / 20) : Summable (fun a ↦ ‖pTerm k i j t a‖) := by
  rw [← Finsupp.equivFunOnFinite.symm.summable_iff]
  dsimp only [Function.comp_def]
  simp_rw [pTerm_equiv_fun]
  refine Complex.summable_norm_monomial_of_norm_smul_le (norm_smul_pCoeff_le_one k i j) fun α ↦ ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact ht α

/-- Summability of `pTerm k i j t` whenever `‖t α‖ < 1 / 20` for all `α`. -/
theorem summable_pEval (k : FermatLineIndex) (i j : Fin 4) {t : CubicExponent → ℂ}
    (ht : ∀ α, ‖t α‖ < 1 / 20) : Summable (pTerm k i j t) :=
  (summable_norm_pEval k i j ht).of_norm

/-- `pEval k i j` is complex-analytic on `Metric.ball 0 (1 / 20)`. -/
theorem analyticOnNhd_pEval (k : FermatLineIndex) (i j : Fin 4) :
    AnalyticOnNhd ℂ (pEval k i j) (Metric.ball (0 : CubicExponent → ℂ) (1 / 20)) := by
  have hball : Metric.ball (0 : CubicExponent → ℂ) (1 / 20) =
      Set.univ.pi fun α : CubicExponent ↦ Metric.ball (0 : ℂ) ‖((1 / 20 : ℝ) : ℂ)‖ := by
    rw [ball_pi _ (by norm_num : (0 : ℝ) < 1 / 20)]
    refine Set.pi_congr rfl fun α _ ↦ ?_
    rw [Pi.zero_apply, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have heq : pEval k i j = fun t : CubicExponent → ℂ ↦
      ∑' a : CubicExponent → ℕ, (∏ α : CubicExponent, t α ^ a α) •
        cyclotomic6ToComplex (pCoeff k i j (Finsupp.equivFunOnFinite.symm a)) := by
    ext t
    rw [pEval_def, ← Finsupp.equivFunOnFinite.symm.tsum_eq (pTerm k i j t)]
    congr 1
    ext a
    exact pTerm_equiv_fun k i j t a
  rw [hball, heq]
  exact Complex.analyticOnNhd_monomial_tsum_of_norm_smul_le (norm_smul_pCoeff_le_one k i j)

/-- `cEval k i₁ i₂ j₁ j₂` is complex-analytic on `Metric.ball 0 (1 / 20)`. -/
theorem analyticOnNhd_cEval (k : FermatLineIndex) (i₁ i₂ j₁ j₂ : Fin 4) :
    AnalyticOnNhd ℂ (cEval k i₁ i₂ j₁ j₂) (Metric.ball (0 : CubicExponent → ℂ) (1 / 20)) :=
  ((analyticOnNhd_pEval k i₁ j₁).mul (analyticOnNhd_pEval k i₂ j₂)).sub
    ((analyticOnNhd_pEval k i₁ j₂).mul (analyticOnNhd_pEval k i₂ j₁))

/-- Symmetry `pEval k i j t = pEval k j i t`. -/
theorem pEval_symm (k : FermatLineIndex) (i j : Fin 4) (t : CubicExponent → ℂ) :
    pEval k i j t = pEval k j i t := by
  simp only [pEval_def, pTerm_def, pCoeff_symm]

private lemma pCoeff_zero_pair_left (k : FermatLineIndex) {i j : Fin 4}
    (hi : i = 0 ∨ i = k.mCoord) (hj : j = 0 ∨ j = k.mCoord) : pCoeff k i j 0 = 0 := by
  rw [pCoeff_def, ite_eq_right]
  intro hadm
  obtain ⟨_, hmod₂⟩ := (isAdmissibleExponent_iff_mod k i j 0).mp hadm
  have hne {s x : Fin 4} (hs : s = k.nCoord ∨ s = k.lCoord) (hx : x = 0 ∨ x = k.mCoord) :
      s ≠ x := by
    rcases hs with rfl | rfl <;> rcases hx with rfl | rfl
    · exact k.nCoord_ne_zero
    · exact k.mCoord_ne_nCoord.symm
    · exact k.lCoord_ne_zero
    · exact k.mCoord_ne_lCoord.symm
  have hn := betaMat_add_one_of_ne (hne (Or.inl rfl) hi) (hne (Or.inl rfl) hj)
  have hl := betaMat_add_one_of_ne (hne (Or.inr rfl) hi) (hne (Or.inr rfl) hj)
  simp only [aStar_zero, Pi.zero_apply, add_zero] at hmod₂
  rw [hn, hl] at hmod₂
  norm_num at hmod₂

private lemma pCoeff_zero_pair_right (k : FermatLineIndex) {i j : Fin 4}
    (hi : i = k.nCoord ∨ i = k.lCoord) (hj : j = k.nCoord ∨ j = k.lCoord) : pCoeff k i j 0 = 0 := by
  rw [pCoeff_def, ite_eq_right]
  intro hadm
  obtain ⟨hmod₁, _⟩ := (isAdmissibleExponent_iff_mod k i j 0).mp hadm
  have hne {s x : Fin 4} (hs : s = 0 ∨ s = k.mCoord) (hx : x = k.nCoord ∨ x = k.lCoord) :
      s ≠ x := by
    rcases hs with rfl | rfl <;> rcases hx with rfl | rfl
    · exact k.nCoord_ne_zero.symm
    · exact k.lCoord_ne_zero.symm
    · exact k.mCoord_ne_nCoord
    · exact k.mCoord_ne_lCoord
  have h0 := betaMat_add_one_of_ne (hne (Or.inl rfl) hi) (hne (Or.inl rfl) hj)
  have hm := betaMat_add_one_of_ne (hne (Or.inr rfl) hi) (hne (Or.inr rfl) hj)
  simp only [aStar_zero, Pi.zero_apply, add_zero] at hmod₁
  rw [h0, hm] at hmod₁
  norm_num at hmod₁

private lemma pCoeff_zero_cross (k : FermatLineIndex) {i j : Fin 4}
    (hi : i = 0 ∨ i = k.mCoord) (hj : j = k.nCoord ∨ j = k.lCoord) :
    pCoeff k i j 0 =
      (if i = 0 then k.ζ₁ ^ 2 else k.ζ₁) * (if j = k.nCoord then k.ζ₂ ^ 2 else k.ζ₂) := by
  have hij : i ≠ j := by
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact k.nCoord_ne_zero.symm
    · exact k.lCoord_ne_zero.symm
    · exact k.mCoord_ne_nCoord
    · exact k.mCoord_ne_lCoord
  have hb0 : betaMat i j 0 + 1 = if i = 0 then 2 else 1 := by
    rcases hi with rfl | rfl
    · simp only [↓reduceIte]; exact betaMat_add_one_of_eq_left hij
    · simp only [k.mCoord_ne_zero, ↓reduceIte]
      have h0j : (0 : Fin 4) ≠ j := by
        rcases hj with rfl | rfl <;> [exact k.nCoord_ne_zero.symm; exact k.lCoord_ne_zero.symm]
      exact betaMat_add_one_of_ne k.mCoord_ne_zero.symm h0j
  have hbm : betaMat i j k.mCoord + 1 = if i = 0 then 1 else 2 := by
    rcases hi with rfl | rfl
    · simp only [↓reduceIte]
      have hmj : k.mCoord ≠ j := by
        rcases hj with rfl | rfl <;> [exact k.mCoord_ne_nCoord; exact k.mCoord_ne_lCoord]
      exact betaMat_add_one_of_ne k.mCoord_ne_zero hmj
    · simp only [k.mCoord_ne_zero, ↓reduceIte]; exact betaMat_add_one_of_eq_left hij
  have hbn : betaMat i j k.nCoord + 1 = if j = k.nCoord then 2 else 1 := by
    rcases hj with rfl | rfl
    · simp only [↓reduceIte]; exact betaMat_add_one_of_eq_right hij
    · simp only [k.nCoord_ne_lCoord.symm, ↓reduceIte]
      have hni : k.nCoord ≠ i := by
        rcases hi with rfl | rfl <;> [exact k.nCoord_ne_zero; exact k.mCoord_ne_nCoord.symm]
      exact betaMat_add_one_of_ne hni k.nCoord_ne_lCoord
  have hbl : betaMat i j k.lCoord + 1 = if j = k.nCoord then 1 else 2 := by
    rcases hj with rfl | rfl
    · simp only [↓reduceIte]
      have hli : k.lCoord ≠ i := by
        rcases hi with rfl | rfl <;> [exact k.lCoord_ne_zero; exact k.mCoord_ne_lCoord.symm]
      exact betaMat_add_one_of_ne hli k.nCoord_ne_lCoord.symm
    · simp only [k.nCoord_ne_lCoord.symm, ↓reduceIte]; exact betaMat_add_one_of_eq_right hij
  have hadm : IsAdmissibleExponent k i j 0 := by
    rw [isAdmissibleExponent_iff_mod]
    simp only [aStar_zero, Pi.zero_apply, add_zero, hb0, hbm, hbn, hbl]
    split_ifs <;> decide
  have hprod :
      (∏ s : Fin 4, fallingRatProd (((betaMat i j s + aStar 0 s + 1 : ℕ) : ℚ) / 3)) = 1 := by
    rw [← Fintype.prod_equiv k.perm
      (fun s ↦ fallingRatProd (((betaMat i j (k.perm s) + aStar 0 (k.perm s) + 1 : ℕ) : ℚ) / 3))
      (fun s ↦ fallingRatProd (((betaMat i j s + aStar 0 s + 1 : ℕ) : ℚ) / 3)) (fun _ ↦ rfl),
      Fin.prod_univ_four]
    simp only [FermatLineIndex.perm_zero, FermatLineIndex.perm_one, FermatLineIndex.perm_two,
      FermatLineIndex.perm_three, aStar_zero, Pi.zero_apply, add_zero]
    rw [hb0, hbm, hbn, hbl]
    have hf1 : fallingRatProd (1 / 3 : ℚ) = 1 := fallingRatProd_lt_one (by norm_num)
    have hf2 : fallingRatProd (2 / 3 : ℚ) = 1 := fallingRatProd_lt_one (by norm_num)
    split_ifs <;> norm_num [hf1, hf2]
  rw [pCoeff_def, ite_eq_left hadm, hprod]
  simp only [Finsupp.coe_zero, Pi.zero_apply, Nat.factorial_zero, Nat.cast_one,
    Finset.prod_const_one, inv_one, mul_one, map_one, one_mul, aStar_zero, add_zero]
  rw [hb0, hbn]
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · simp only [↓reduceIte, modThree_natCast]
  · simp only [↓reduceIte, k.nCoord_ne_lCoord.symm, modThree_natCast]
    norm_num
  · simp only [k.mCoord_ne_zero, ↓reduceIte, modThree_natCast]
    norm_num
  · simp only [k.mCoord_ne_zero, ↓reduceIte, k.nCoord_ne_lCoord.symm, modThree_natCast]
    norm_num

/-- Complete closed-form evaluation of `pCoeff k i j 0` for all pairs `(i, j)`. -/
theorem pCoeff_zero (k : FermatLineIndex) (i j : Fin 4) :
    pCoeff k i j 0 =
      if (i = 0 ∨ i = k.mCoord) ∧ (j = k.nCoord ∨ j = k.lCoord) then
        (if i = 0 then k.ζ₁ ^ 2 else k.ζ₁) * (if j = k.nCoord then k.ζ₂ ^ 2 else k.ζ₂)
      else if (j = 0 ∨ j = k.mCoord) ∧ (i = k.nCoord ∨ i = k.lCoord) then
        (if j = 0 then k.ζ₁ ^ 2 else k.ζ₁) * (if i = k.nCoord then k.ζ₂ ^ 2 else k.ζ₂)
      else 0 := by
  have hnot_nl {s : Fin 4} (hs : s = 0 ∨ s = k.mCoord) : ¬(s = k.nCoord ∨ s = k.lCoord) := by
    rcases hs with rfl | rfl
    · exact not_or.mpr ⟨k.nCoord_ne_zero.symm, k.lCoord_ne_zero.symm⟩
    · exact not_or.mpr ⟨k.mCoord_ne_nCoord, k.mCoord_ne_lCoord⟩
  have hnot_0m {s : Fin 4} (hs : s = k.nCoord ∨ s = k.lCoord) : ¬(s = 0 ∨ s = k.mCoord) := by
    rcases hs with rfl | rfl
    · exact not_or.mpr ⟨k.nCoord_ne_zero, k.mCoord_ne_nCoord.symm⟩
    · exact not_or.mpr ⟨k.lCoord_ne_zero, k.mCoord_ne_lCoord.symm⟩
  rcases coord_dichotomy k i with hi | hi <;> rcases coord_dichotomy k j with hj | hj
  · rw [pCoeff_zero_pair_left k hi hj]; simp only [hnot_nl hj, and_false, ↓reduceIte, hnot_nl hi]
  · rw [pCoeff_zero_cross k hi hj]; simp only [hi, hj, and_self, ↓reduceIte]
  · rw [pCoeff_symm, pCoeff_zero_cross k hj hi]
    simp only [hnot_0m hi, false_and, ↓reduceIte, hi, hj, and_self]
  · rw [pCoeff_zero_pair_right k hi hj]; simp only [hnot_0m hi, false_and, ↓reduceIte, hnot_0m hj]

private lemma pEval_zero_eq_map_pCoeff (k : FermatLineIndex) (i j : Fin 4) :
    pEval k i j 0 = cyclotomic6ToComplex (pCoeff k i j 0) := by
  rw [pEval_def, tsum_eq_single (0 : CubicExponent →₀ ℕ)]
  · simp [pTerm_def]
  · intro a ha
    obtain ⟨α, hα⟩ := Finsupp.ne_iff.mp ha
    have hprod : (a.prod fun _ n ↦ (0 : ℂ) ^ n) = 0 :=
      Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hα) (zero_pow hα)
    simp [pTerm_def, hprod]

/-- Complete closed-form evaluation of `pEval k i j 0` for all pairs `(i, j)`. -/
theorem pEval_zero (k : FermatLineIndex) (i j : Fin 4) :
    pEval k i j 0 =
      if (i = 0 ∨ i = k.mCoord) ∧ (j = k.nCoord ∨ j = k.lCoord) then
        (if i = 0 then k.ζ₁C ^ 2 else k.ζ₁C) * (if j = k.nCoord then k.ζ₂C ^ 2 else k.ζ₂C)
      else if (j = 0 ∨ j = k.mCoord) ∧ (i = k.nCoord ∨ i = k.lCoord) then
        (if j = 0 then k.ζ₁C ^ 2 else k.ζ₁C) * (if i = k.nCoord then k.ζ₂C ^ 2 else k.ζ₂C)
      else 0 := by
  rw [pEval_zero_eq_map_pCoeff, pCoeff_zero]
  split_ifs <;> simp [FermatLineIndex.ζ₁C_eq, FermatLineIndex.ζ₂C_eq]

private lemma pEval_zero_of_pair_left (k : FermatLineIndex) {i j : Fin 4}
    (hi : i = 0 ∨ i = k.mCoord) (hj : j = 0 ∨ j = k.mCoord) : pEval k i j 0 = 0 := by
  rw [pEval_zero_eq_map_pCoeff, pCoeff_zero_pair_left k hi hj, map_zero]

private lemma pEval_zero_of_pair_right (k : FermatLineIndex) {i j : Fin 4}
    (hi : i = k.nCoord ∨ i = k.lCoord) (hj : j = k.nCoord ∨ j = k.lCoord) : pEval k i j 0 = 0 := by
  rw [pEval_zero_eq_map_pCoeff, pCoeff_zero_pair_right k hi hj, map_zero]

private lemma pEval_zero_cross (k : FermatLineIndex) {i j : Fin 4}
    (hi : i = 0 ∨ i = k.mCoord) (hj : j = k.nCoord ∨ j = k.lCoord) :
    pEval k i j 0 =
      (if i = 0 then k.ζ₁C ^ 2 else k.ζ₁C) * (if j = k.nCoord then k.ζ₂C ^ 2 else k.ζ₂C) := by
  rw [pEval_zero_eq_map_pCoeff, pCoeff_zero_cross k hi hj]
  split_ifs <;> simp

/-- Exact value of `cEval k 0 k.nCoord 0 k.nCoord 0 = -(k.ζ₁C * k.ζ₂C)`. -/
theorem cEval_zero_key (k : FermatLineIndex) :
    cEval k 0 k.nCoord 0 k.nCoord 0 = -(k.ζ₁C * k.ζ₂C) := by
  have hp00 := pEval_zero_of_pair_left k (Or.inl rfl) (Or.inl rfl)
  have hpnn := pEval_zero_of_pair_right k (Or.inl rfl) (Or.inl rfl)
  have hp0n : pEval k 0 k.nCoord 0 = k.ζ₁C ^ 2 * k.ζ₂C ^ 2 := by
    simpa using pEval_zero_cross k (Or.inl rfl) (Or.inl rfl)
  have hpn0 : pEval k k.nCoord 0 0 = k.ζ₁C ^ 2 * k.ζ₂C ^ 2 := by rw [pEval_symm, hp0n]
  rw [cEval_def, hp00, hpnn, hp0n, hpn0, zero_mul, zero_sub]
  linear_combination -(k.ζ₁C * k.ζ₂C ^ 4) * k.ζ₁C_pow_three + k.ζ₁C * k.ζ₂C * k.ζ₂C_pow_three

/-- Nonvanishing of the key determinant `cEval k 0 k.nCoord 0 k.nCoord 0`. -/
theorem cEval_zero_key_ne_zero (k : FermatLineIndex) :
    cEval k 0 k.nCoord 0 k.nCoord 0 ≠ 0 := by
  rw [cEval_zero_key, neg_ne_zero]; exact mul_ne_zero k.ζ₁C_ne_zero k.ζ₂C_ne_zero

/-- The formal determinant series `cSeries k 0 k.nCoord 0 k.nCoord` is a unit in
`MvPowerSeries CubicExponent (CyclotomicField 6 ℚ)`. -/
theorem isUnit_cSeries_key (k : FermatLineIndex) : IsUnit (cSeries k 0 k.nCoord 0 k.nCoord) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
  have hp00 := pCoeff_zero_pair_left k (Or.inl rfl) (Or.inl rfl)
  have hpnn := pCoeff_zero_pair_right k (Or.inl rfl) (Or.inl rfl)
  have hp0n : pCoeff k 0 k.nCoord 0 = k.ζ₁ ^ 2 * k.ζ₂ ^ 2 := by
    simpa using pCoeff_zero_cross k (Or.inl rfl) (Or.inl rfl)
  have hpn0 : pCoeff k k.nCoord 0 0 = k.ζ₁ ^ 2 * k.ζ₂ ^ 2 := by rw [pCoeff_symm, hp0n]
  have hconst : MvPowerSeries.constantCoeff (cSeries k 0 k.nCoord 0 k.nCoord) = -(k.ζ₁ * k.ζ₂) := by
    rw [cSeries_def, map_sub, map_mul, map_mul]
    simp only [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_pSeries,
      hp00, hpnn, hp0n, hpn0, zero_mul, zero_sub]
    linear_combination -(k.ζ₁ * k.ζ₂ ^ 4) * k.ζ₁_pow_three + k.ζ₁ * k.ζ₂ * k.ζ₂_pow_three
  rw [hconst, neg_ne_zero]; exact mul_ne_zero k.ζ₁_ne_zero k.ζ₂_ne_zero

end FormalSeries

/-! ### Part 5: Compiling Errata Disproofs and `t = 0` Permutation Repair -/

section ErrataAndRepair

/-- First literal equation of the paper's main line system:
`c_{0212} x₀ - c_{0202} x₁ + c_{0201} x₂ = 0`. -/
noncomputable def carolinePilarLiteralEq₁ (k : FermatLineIndex) (t : CubicExponent → ℂ) :
    MvPolynomial (Fin 4) ℂ :=
  MvPolynomial.C (cEval k 0 2 1 2 t) * MvPolynomial.X 0 -
    MvPolynomial.C (cEval k 0 2 0 2 t) * MvPolynomial.X 1 +
    MvPolynomial.C (cEval k 0 2 0 1 t) * MvPolynomial.X 2

/-- Second literal equation of the paper's main line system:
`c_{0223} x₀ - c_{0203} x₂ + c_{0202} x₃ = 0`. -/
noncomputable def carolinePilarLiteralEq₂ (k : FermatLineIndex) (t : CubicExponent → ℂ) :
    MvPolynomial (Fin 4) ℂ :=
  MvPolynomial.C (cEval k 0 2 2 3 t) * MvPolynomial.X 0 -
    MvPolynomial.C (cEval k 0 2 0 3 t) * MvPolynomial.X 2 +
    MvPolynomial.C (cEval k 0 2 0 2 t) * MvPolynomial.X 3

/-- Projective zero locus of the literal unpermuted linear system. -/
noncomputable def carolinePilarLiteralLocus (k : FermatLineIndex) (t : CubicExponent → ℂ) :
    Set (ℙ ℂ (Fin 4 → ℂ)) :=
  Projectivization.zeroLocus ![carolinePilarLiteralEq₁ k t, carolinePilarLiteralEq₂ k t]

/-- **Erratum 1 disproof**: when `k.partition = .twoOneThree`, all five coefficients in the
literal unpermuted linear system vanish at `t = 0`, so the off-surface point `[1 : 0 : 0 : 0]`
satisfies both literal equations while `[1 : 0 : 0 : 0] ∉ cubicSurface 0`. -/
theorem erratum_carolinePilar_literal_zero_at_fermat (k : FermatLineIndex)
    (hk : k.partition = .twoOneThree) :
    cEval k 0 2 1 2 0 = 0 ∧ cEval k 0 2 0 2 0 = 0 ∧ cEval k 0 2 0 1 0 = 0 ∧
      cEval k 0 2 2 3 0 = 0 ∧ cEval k 0 2 0 3 0 = 0 ∧
      ∃ (v : Fin 4 → ℂ) (hv : v ≠ 0), v = (fun | 0 => 1 | _ => 0) ∧
        Projectivization.mk ℂ v hv ∈ carolinePilarLiteralLocus k 0 ∧
        Projectivization.mk ℂ v hv ∉ cubicSurface 0 := by
  have hm : k.mCoord = 2 := by rw [FermatLineIndex.mCoord_def, hk]; rfl
  have hp00 := pEval_zero_of_pair_left k (Or.inl rfl) (Or.inl rfl)
  have hp02 := pEval_zero_of_pair_left k (Or.inl rfl) (Or.inr hm.symm)
  have hp20 := pEval_zero_of_pair_left k (Or.inr hm.symm) (Or.inl rfl)
  have hp22 := pEval_zero_of_pair_left k (Or.inr hm.symm) (Or.inr hm.symm)
  have hc1 : cEval k 0 2 1 2 0 = 0 := by simp [cEval_def, hp02, hp22]
  have hc2 : cEval k 0 2 0 2 0 = 0 := by simp [cEval_def, hp00, hp02, hp20, hp22]
  have hc3 : cEval k 0 2 0 1 0 = 0 := by simp [cEval_def, hp00, hp20]
  have hc4 : cEval k 0 2 2 3 0 = 0 := by simp [cEval_def, hp02, hp22]
  have hc5 : cEval k 0 2 0 3 0 = 0 := by simp [cEval_def, hp00, hp20]
  refine ⟨hc1, hc2, hc3, hc4, hc5, ?_⟩
  let v₀ : Fin 4 → ℂ := fun | 0 => 1 | _ => 0
  have hv₀ : v₀ ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 0)
  refine ⟨v₀, hv₀, rfl, ?_, ?_⟩
  · have hhom : ∀ i : Fin 2,
        (![carolinePilarLiteralEq₁ k 0, carolinePilarLiteralEq₂ k 0] i).IsHomogeneous 1 :=
      fun i ↦ by
        fin_cases i
        · simp [carolinePilarLiteralEq₁, hc1, hc2, hc3, MvPolynomial.isHomogeneous_zero]
        · simp [carolinePilarLiteralEq₂, hc4, hc5, hc2, MvPolynomial.isHomogeneous_zero]
    rw [carolinePilarLiteralLocus, Projectivization.mk_mem_zeroLocus_iff hhom, Fin.forall_fin_two]
    simp [carolinePilarLiteralEq₁, carolinePilarLiteralEq₂, hc1, hc2, hc3, hc4, hc5]
  · rw [mk_mem_cubicSurface_iff, eval_cubicFamilyPoly]; simp [v₀, Fin.sum_univ_four]

/-- Repaired first equation permuting `(0, 1, 2, 3)` to `(0, k.mCoord, k.nCoord, k.lCoord)`. -/
noncomputable def permutedCarolinePilarEq₁ (k : FermatLineIndex) (t : CubicExponent → ℂ) :
    MvPolynomial (Fin 4) ℂ :=
  MvPolynomial.C (cEval k 0 k.nCoord k.mCoord k.nCoord t) * MvPolynomial.X 0 -
    MvPolynomial.C (cEval k 0 k.nCoord 0 k.nCoord t) * MvPolynomial.X k.mCoord +
    MvPolynomial.C (cEval k 0 k.nCoord 0 k.mCoord t) * MvPolynomial.X k.nCoord

/-- Repaired second equation permuting `(0, 1, 2, 3)` to `(0, k.mCoord, k.nCoord, k.lCoord)`. -/
noncomputable def permutedCarolinePilarEq₂ (k : FermatLineIndex) (t : CubicExponent → ℂ) :
    MvPolynomial (Fin 4) ℂ :=
  MvPolynomial.C (cEval k 0 k.nCoord k.nCoord k.lCoord t) * MvPolynomial.X 0 -
    MvPolynomial.C (cEval k 0 k.nCoord 0 k.lCoord t) * MvPolynomial.X k.nCoord +
    MvPolynomial.C (cEval k 0 k.nCoord 0 k.nCoord t) * MvPolynomial.X k.lCoord

/-- Zero locus of the permuted equations `permutedCarolinePilarEq₁`, `permutedCarolinePilarEq₂`. -/
noncomputable def permutedCarolinePilarLocus (k : FermatLineIndex) (t : CubicExponent → ℂ) :
    Set (ℙ ℂ (Fin 4 → ℂ)) :=
  Projectivization.zeroLocus ![permutedCarolinePilarEq₁ k t, permutedCarolinePilarEq₂ k t]

private lemma isHomogeneous_C_mul_X (c : ℂ) (i : Fin 4) :
    (MvPolynomial.C c * MvPolynomial.X i : MvPolynomial (Fin 4) ℂ).IsHomogeneous 1 := by
  simpa using (MvPolynomial.isHomogeneous_C (Fin 4) c).mul (MvPolynomial.isHomogeneous_X ℂ i)

/-- At `t = 0`, the coordinate-permuted equations recover every Fermat line `fermatLine k`
for all `27` indices `k : FermatLineIndex`. -/
theorem permutedCarolinePilarLocus_zero_eq_fermatLine (k : FermatLineIndex) :
    permutedCarolinePilarLocus k 0 = fermatLine k := by
  have hp00 := pEval_zero_of_pair_left k (Or.inl rfl) (Or.inl rfl)
  have hp0m := pEval_zero_of_pair_left k (Or.inl rfl) (Or.inr rfl)
  have hpnn := pEval_zero_of_pair_right k (Or.inl rfl) (Or.inl rfl)
  have hpnl := pEval_zero_of_pair_right k (Or.inl rfl) (Or.inr rfl)
  have hp0n : pEval k 0 k.nCoord 0 = k.ζ₁C ^ 2 * k.ζ₂C ^ 2 := by
    simpa using pEval_zero_cross k (Or.inl rfl) (Or.inl rfl)
  have hp0l : pEval k 0 k.lCoord 0 = k.ζ₁C ^ 2 * k.ζ₂C := by
    have h := pEval_zero_cross k (Or.inl rfl) (Or.inr rfl)
    simpa [k.nCoord_ne_lCoord.symm] using h
  have hpmn : pEval k k.mCoord k.nCoord 0 = k.ζ₁C * k.ζ₂C ^ 2 := by
    have h := pEval_zero_cross k (Or.inr rfl) (Or.inl rfl)
    simpa [k.mCoord_ne_zero] using h
  have hpn0 : pEval k k.nCoord 0 0 = k.ζ₁C ^ 2 * k.ζ₂C ^ 2 := by rw [pEval_symm, hp0n]
  have hpnm : pEval k k.nCoord k.mCoord 0 = k.ζ₁C * k.ζ₂C ^ 2 := by rw [pEval_symm, hpmn]
  have hcnmn : cEval k 0 k.nCoord k.mCoord k.nCoord 0 = -k.ζ₂C := by
    rw [cEval_def, hp0m, hpnn, hp0n, hpnm, zero_mul, zero_sub]
    linear_combination -(k.ζ₂C ^ 4) * k.ζ₁C_pow_three + k.ζ₂C * k.ζ₂C_pow_three
  have hcn0m : cEval k 0 k.nCoord 0 k.mCoord 0 = 0 := by
    rw [cEval_def, hp00, hp0m, hpn0, zero_mul, zero_mul, sub_zero]
  have hcnnl : cEval k 0 k.nCoord k.nCoord k.lCoord 0 = 0 := by
    rw [cEval_def, hp0n, hpnl, hpnn, mul_zero, mul_zero, sub_self]
  have hcn0l : cEval k 0 k.nCoord 0 k.lCoord 0 = -k.ζ₁C := by
    rw [cEval_def, hp00, hpnl, hp0l, hpn0, zero_mul, zero_sub]
    linear_combination -(k.ζ₁C * k.ζ₂C ^ 3) * k.ζ₁C_pow_three + k.ζ₁C * k.ζ₂C_pow_three
  have hcn0n := cEval_zero_key k
  ext p
  rw [← p.mk_rep]
  have hhom : ∀ i : Fin 2,
      (![permutedCarolinePilarEq₁ k 0, permutedCarolinePilarEq₂ k 0] i).IsHomogeneous 1 :=
    fun i ↦ by
      fin_cases i
      · exact ((isHomogeneous_C_mul_X _ 0).sub (isHomogeneous_C_mul_X _ k.mCoord)).add
          (isHomogeneous_C_mul_X _ k.nCoord)
      · exact ((isHomogeneous_C_mul_X _ 0).sub (isHomogeneous_C_mul_X _ k.nCoord)).add
          (isHomogeneous_C_mul_X _ k.lCoord)
  rw [permutedCarolinePilarLocus, Projectivization.mk_mem_zeroLocus_iff hhom, Fin.forall_fin_two,
    mk_mem_fermatLine_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    permutedCarolinePilarEq₁, permutedCarolinePilarEq₂, map_add, map_sub, map_mul,
    MvPolynomial.eval_C, MvPolynomial.eval_X, hcnmn, hcn0n, hcn0m, hcnnl, hcn0l]
  constructor
  · rintro ⟨heq1, heq2⟩
    have hz1 : -k.ζ₂C * (p.rep 0 - k.ζ₁C * p.rep k.mCoord) = 0 := by linear_combination heq1
    have hz2 : k.ζ₁C * (p.rep k.nCoord - k.ζ₂C * p.rep k.lCoord) = 0 := by linear_combination heq2
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hz1).resolve_left (neg_ne_zero.mpr k.ζ₂C_ne_zero)),
      sub_eq_zero.mp ((mul_eq_zero.mp hz2).resolve_left k.ζ₁C_ne_zero)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination -k.ζ₂C * h1, by linear_combination k.ζ₁C * h2⟩

/-- The degree-3 monomial exponent `(0, 0, 0, 3)` corresponding to `x₃³`. -/
def divergenceTestExponent : CubicExponent :=
  mkCubicExponent 0 0 0 3 rfl

private lemma pderiv_divergenceTestExponent (i : Fin 4) :
    MvPolynomial.pderiv i
      (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm divergenceTestExponent.1) (1 : ℂ)) =
      if i = 3 then 3 * MvPolynomial.X 3 ^ 2 else 0 := by
  have hsupp : Finsupp.equivFunOnFinite.symm divergenceTestExponent.1 =
      Finsupp.single (3 : Fin 4) 3 := by
    ext j
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, divergenceTestExponent,
      mkCubicExponent_val]
    fin_cases j <;> simp
  have hmon : MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm divergenceTestExponent.1)
      (1 : ℂ) = MvPolynomial.X 3 ^ 3 := by
    rw [hsupp, MvPolynomial.X_pow_eq_monomial]
  rw [hmon, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X]
  fin_cases i <;> simp

private lemma divergence_lower_bound :
    ∀ m : ℕ, 1 ≤ m →
      (2 / 3 : ℝ) ≤ (2 : ℝ) ^ m * (m.factorial : ℝ)⁻¹ *
        ((fallingRatProd (((3 * m + 1 : ℕ) : ℚ) / 3) : ℚ) : ℝ)
  | 0, hm => by omega
  | 1, _ => by
    have hf : fallingRatProd (((3 * 1 + 1 : ℕ) : ℚ) / 3) = 1 / 3 := by
      have h1 : fallingRatProd (1 / 3 : ℚ) = 1 := fallingRatProd_lt_one (by norm_num)
      have h4 : (((3 * 1 + 1 : ℕ) : ℚ) / 3) = (1 / 3 : ℚ) + 1 := by norm_num
      rw [h4, fallingRatProd_add_one (by norm_num), h1]
      norm_num
    rw [hf]
    norm_num
  | m + 2, _ => by
    have ih := divergence_lower_bound (m + 1) (by omega)
    have hstep : (((3 * (m + 2) + 1 : ℕ) : ℚ) / 3) =
        (((3 * (m + 1) + 1 : ℕ) : ℚ) / 3) + 1 := by
      push_cast; ring
    rw [hstep, fallingRatProd_add_one (by positivity), Rat.cast_mul]
    have hpos_rat :
        (0 : ℝ) ≤ ((fallingRatProd (((3 * (m + 1) + 1 : ℕ) : ℚ) / 3) : ℚ) : ℝ) := by
      exact_mod_cast (fallingRatProd_add_div_three (m + 1) (Or.inl rfl)).1.le
    have hcoeff : ((m + 2 : ℕ) : ℝ) ≤ 2 * ((((3 * (m + 1) + 1 : ℕ) : ℚ) / 3 : ℚ) : ℝ) := by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hfac : ((m + 2).factorial : ℝ) = ((m + 2 : ℕ) : ℝ) * ((m + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hm2_pos : (0 : ℝ) < (m + 2 : ℕ) := by positivity
    have hm1_fac_pos : (0 : ℝ) < (m + 1).factorial := by positivity
    calc
      (2 / 3 : ℝ) ≤ (2 : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ)⁻¹ *
          ((fallingRatProd (((3 * (m + 1) + 1 : ℕ) : ℚ) / 3) : ℚ) : ℝ) := ih
      _ = (((m + 2 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)⁻¹) *
            ((2 : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ)⁻¹ *
              ((fallingRatProd (((3 * (m + 1) + 1 : ℕ) : ℚ) / 3) : ℚ) : ℝ)) := by
            rw [mul_inv_cancel₀ hm2_pos.ne', one_mul]
      _ ≤ (2 * ((((3 * (m + 1) + 1 : ℕ) : ℚ) / 3 : ℚ) : ℝ) * ((m + 2 : ℕ) : ℝ)⁻¹) *
            ((2 : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ)⁻¹ *
              ((fallingRatProd (((3 * (m + 1) + 1 : ℕ) : ℚ) / 3) : ℚ) : ℝ)) := by gcongr
      _ = (2 : ℝ) ^ (m + 2) * ((m + 2).factorial : ℝ)⁻¹ *
            (((((3 * (m + 1) + 1 : ℕ) : ℚ) / 3 : ℚ) : ℝ) *
              ((fallingRatProd (((3 * (m + 1) + 1 : ℕ) : ℚ) / 3) : ℚ) : ℝ)) := by
            rw [pow_succ', hfac, mul_inv]; ring

/-- **Erratum 2 disproof**: for `α₀ = (0, 0, 0, 3)` and `t₀ = Pi.single α₀ 2`, we have
`t₀ ∈ cubicSmoothLocus`, yet for `k = ⟨.oneTwoThree, 0, 0⟩` the term family `pTerm k 0 2 t₀`
has norm `≥ 2 / 3` on every `a = Finsupp.single α₀ m` (`m ≥ 1`) and is not summable. -/
theorem erratum_pSeries_diverges_on_smoothLocus :
    let α₀ := divergenceTestExponent
    let t₀ : CubicExponent → ℂ := Pi.single α₀ (2 : ℂ)
    let k : FermatLineIndex := ⟨.oneTwoThree, 0, 0⟩
    t₀ ∈ cubicSmoothLocus ∧
      (∀ m : ℕ, 1 ≤ m → (2 / 3 : ℝ) ≤ ‖pTerm k 0 2 t₀ (Finsupp.single α₀ m)‖) ∧
      ¬ Summable (pTerm k 0 2 t₀) := by
  intro α₀ t₀ k
  have hsmooth : t₀ ∈ cubicSmoothLocus := by
    rw [mem_cubicSmoothLocus_iff, MvPolynomial.isSmoothHypersurfaceForm_iff]
    refine ⟨isHomogeneous_cubicFamilyPoly t₀, fun v hv _ ↦ ?_⟩
    obtain ⟨i, hiv⟩ := Function.ne_iff.mp hv
    have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
    refine ⟨i, ?_⟩
    have hpderiv : MvPolynomial.pderiv i (cubicFamilyPoly t₀) =
        MvPolynomial.pderiv i (MvPolynomial.fermatPoly 3 4) -
          MvPolynomial.C (2 : ℂ) * MvPolynomial.pderiv i (MvPolynomial.monomial
            (Finsupp.equivFunOnFinite.symm α₀.1) (1 : ℂ)) := by
      rw [cubicFamilyPoly_def, map_sub, map_sum, Finset.sum_eq_single α₀]
      · simp [t₀]
      · intro α _ hα; simp [t₀, Pi.single_eq_of_ne hα]
      · intro hmem; exact (hmem (Finset.mem_univ α₀)).elim
    rw [hpderiv, map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.pderiv_fermatPoly,
      pderiv_divergenceTestExponent]
    rcases hi_cases with rfl | rfl | rfl | rfl
    · simpa [MvPolynomial.eval_X] using hiv
    · simpa [MvPolynomial.eval_X] using hiv
    · simpa [MvPolynomial.eval_X] using hiv
    · simp only [↓reduceIte, map_mul, map_natCast, map_ofNat, map_pow, MvPolynomial.eval_X]
      have hne : ((3 : ℕ) : ℂ) * v 3 ^ (3 - 1) - 2 * (3 * v 3 ^ 2) = -(3 * v 3 ^ 2) := by
        norm_num; ring
      rw [hne, neg_ne_zero]
      exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hiv)
  have hnorm : ∀ m : ℕ, 1 ≤ m → (2 / 3 : ℝ) ≤ ‖pTerm k 0 2 t₀ (Finsupp.single α₀ m)‖ := by
    intro m hm
    let a := Finsupp.single α₀ m
    have haStar : ∀ s : Fin 4, aStar a s = m * α₀.1 s := fun s ↦ by
      rw [aStar_apply, Finset.sum_eq_single α₀]
      · dsimp [a]; rw [Finsupp.single_eq_same]
      · intro α _ hα; dsimp [a]; rw [Finsupp.single_eq_of_ne hα, zero_mul]
      · intro hmem; exact (hmem (Finset.mem_univ α₀)).elim
    have ha0 : aStar a 0 = 0 := by simp [haStar, α₀, divergenceTestExponent]
    have ha1 : aStar a 1 = 0 := by simp [haStar, α₀, divergenceTestExponent]
    have ha2 : aStar a 2 = 0 := by simp [haStar, α₀, divergenceTestExponent]
    have ha3 : aStar a 3 = 3 * m := by simp [haStar, α₀, divergenceTestExponent, mul_comm]
    have hb0 : betaMat 0 2 0 = 1 := by simp [betaMat_eq_ite]
    have hb1 : betaMat 0 2 1 = 0 := by simp [betaMat_eq_ite]
    have hb2 : betaMat 0 2 2 = 1 := by simp [betaMat_eq_ite]
    have hb3 : betaMat 0 2 3 = 0 := by simp [betaMat_eq_ite]
    have hadm : IsAdmissibleExponent k 0 2 a := by
      rw [isAdmissibleExponent_iff_mod]
      simp only [k, FermatLineIndex.mCoord_def, FermatLineIndex.nCoord_def,
        FermatLineIndex.lCoord_def, FermatLinePartition.mCoord_oneTwoThree,
        FermatLinePartition.nCoord_oneTwoThree, FermatLinePartition.lCoord_oneTwoThree,
        hb0, hb1, hb2, hb3, ha0, ha1, ha2, ha3]
      norm_num
    have hprod_t : (a.prod fun α n ↦ t₀ α ^ n) = (2 : ℂ) ^ m := by
      rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
        Finset.prod_eq_single α₀]
      · dsimp [a, t₀]; rw [Pi.single_eq_same, Finsupp.single_eq_same]
      · intro α _ hα; dsimp [a]; rw [Finsupp.single_eq_of_ne hα, pow_zero]
      · intro hmem; exact (hmem (Finset.mem_univ α₀)).elim
    have hfac_prod : (∏ α : CubicExponent, ((a α).factorial : ℚ)) = (m.factorial : ℚ) := by
      rw [Finset.prod_eq_single α₀]
      · dsimp [a]; rw [Finsupp.single_eq_same]
      · intro α _ hα; dsimp [a]; rw [Finsupp.single_eq_of_ne hα, Nat.factorial_zero, Nat.cast_one]
      · intro hmem; exact (hmem (Finset.mem_univ α₀)).elim
    have hfall_prod :
        (∏ s : Fin 4, fallingRatProd (((betaMat 0 2 s + aStar a s + 1 : ℕ) : ℚ) / 3)) =
          fallingRatProd (((3 * m + 1 : ℕ) : ℚ) / 3) := by
      rw [Fin.prod_univ_four]
      simp only [hb0, hb1, hb2, hb3, ha0, ha1, ha2, ha3, zero_add]
      have hf1 : fallingRatProd (1 / 3 : ℚ) = 1 := fallingRatProd_lt_one (by norm_num)
      have hf2 : fallingRatProd (2 / 3 : ℚ) = 1 := fallingRatProd_lt_one (by norm_num)
      norm_num [hf1, hf2]
    have hp_norm : ‖cyclotomic6ToComplex (pCoeff k 0 2 a)‖ =
        (m.factorial : ℝ)⁻¹ * ((fallingRatProd (((3 * m + 1 : ℕ) : ℚ) / 3) : ℚ) : ℝ) := by
      rw [pCoeff_def, ite_eq_left hadm, map_mul, map_mul, map_pow, map_pow, norm_mul, norm_mul,
        FermatLineIndex.ζ₁C_eq, FermatLineIndex.ζ₂C_eq, norm_pow, k.norm_ζ₁C, one_pow,
        norm_pow, k.norm_ζ₂C, one_pow, mul_one, mul_one, cyclotomic6ToComplex.commutes]
      change ‖((_ : ℚ) : ℂ)‖ = _
      rw [Complex.norm_ratCast, hfac_prod, hfall_prod, abs_of_nonneg (Rat.cast_nonneg.mpr
        (mul_nonneg (inv_nonneg.mpr (by positivity))
          (fallingRatProd_add_div_three m (Or.inl rfl)).1.le))]
      push_cast; rfl
    rw [pTerm_def, norm_mul, hprod_t, norm_pow, Complex.norm_ofNat, hp_norm, ← mul_assoc]
    exact divergence_lower_bound m hm
  refine ⟨hsmooth, hnorm, fun hsum ↦ ?_⟩
  have hcomp := hsum.comp_injective (fun m₁ m₂ (hm : Finsupp.single α₀ m₁ = Finsupp.single α₀ m₂) ↦
    by simpa using DFunLike.congr_fun hm α₀)
  have htend : Filter.Tendsto (fun m : ℕ ↦ ‖pTerm k 0 2 t₀ (Finsupp.single α₀ m)‖)
      Filter.atTop (nhds 0) := by simpa using hcomp.tendsto_atTop_zero.norm
  have hlim : (2 / 3 : ℝ) ≤ 0 := ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨1, hnorm⟩)
  norm_num at hlim

end ErrataAndRepair

end Papers.arxiv_2210_13947
