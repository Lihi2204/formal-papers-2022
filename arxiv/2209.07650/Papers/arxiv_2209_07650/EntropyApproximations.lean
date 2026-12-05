module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Eduarda T. C. Chagas, Alejandro C. Frery, Juliana Gambini, Magdalena M. Lucini, Heitor S. Ramos,
and Andrea A. Rey, "Statistical Properties of the Entropy from Ordinal Patterns",
arXiv:2209.07650 (v1), https://arxiv.org/abs/2209.07650v1. Original paper copyright (c) 2022 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2209_07650.ExactEntropyVariance

/-!
# Approximations of Empirical Shannon Entropy (`arXiv:2209.07650`, Sections 3.2–3.3)

This module formalizes Sections 3.2–3.3 of Chagas, Frery, Gambini, Lucini, Ramos, and Rey
(*"Statistical Properties of the Entropy from Ordinal Patterns"*, `arXiv:2209.07650v1`):

1. **First-order Basharin approximations (`Sec:FirstOrder`, Eqs. (14)–(15))**: defines
   `basharinMeanNat`, `basharinVarNat`, `basharinMeanBits`, and `basharinVarBits`, proving
   nonnegativity of the variance approximations and exact base-conversion scaling by `ln 2`.
2. **Second- and third-order Hutcheson approximations (`Sec:SecondOrder`, `Eq:ApproxMeanH`,
   `Eq:ApproxVarH`, Eqs. (16)–(17))**: defines `hutchesonSecondOrderMean`,
   `hutchesonThirdOrderMean`, `hutchesonSecondOrderVar`, and `hutchesonThirdOrderVar`, and proves
   nonnegativity of `hutchesonSecondOrderVar`.
3. **Intended-domain non-vacuity witness**: establishes `exists_entropyMoments_witness` on a
   non-degenerate `Fin 3` distribution, jointly verifying `0 < H(p) < ln 3`, exact finite-sample
   mean and variance identities for all `n : ℕ`, and negative third-order finite-sample bias.

## Main declarations

- `Papers.arxiv_2209_07650.basharinMeanNat`,
  `Papers.arxiv_2209_07650.basharinVarNat`,
  `Papers.arxiv_2209_07650.basharinVarNat_nonneg`,
  `Papers.arxiv_2209_07650.basharinMeanBits`,
  `Papers.arxiv_2209_07650.basharinVarBits`: Basharin's first-order approximations.
- `Papers.arxiv_2209_07650.hutchesonSecondOrderMean`,
  `Papers.arxiv_2209_07650.hutchesonThirdOrderMean`,
  `Papers.arxiv_2209_07650.hutchesonSecondOrderVar`,
  `Papers.arxiv_2209_07650.hutchesonSecondOrderVar_nonneg`,
  `Papers.arxiv_2209_07650.hutchesonThirdOrderVar`: Hutcheson's second- and third-order
  series approximations.
- `Papers.arxiv_2209_07650.exists_entropyMoments_witness`: active non-vacuity witness
  verifying the exact mean and variance formulas on a non-degenerate `Fin 3` distribution.

## Source correspondence

- `main.tex` (`\label{Sec:FirstOrder}`,
  lines 252–291):
  - First-order approximations Eqs. (14)–(15) (`\label{Eq:FirstOrderMean}`, lines 252–262):
    `basharinMeanNat`, `basharinVarNat`,
    `basharinVarNat_nonneg`, `basharinMeanBits`, `basharinMeanBits_eq`, `basharinVarBits`,
    `basharinVarBits_eq`.
  - Second- and third-order approximations Eqs. (16)–(17) (`\label{Eq:ApproxMeanH}`, lines
    265–291): `hutchesonSecondOrderMean`,
    `hutchesonThirdOrderMean`, `hutchesonSecondOrderVar`, `hutchesonSecondOrderVar_nonneg`,
    `hutchesonThirdOrderVar`.

## Formalization Notes

- In Eqs. (14)–(15) (`\label{Eq:FirstOrderMean}`,
  `main.tex:257–258`), the base-2 denominators `ln 2` are mixed with natural-log `H(p)` in nats;
  `basharinMeanNat` / `basharinVarNat` state the natural-log expressions and
  `basharinMeanBits` / `basharinVarBits` state the consistent base-2 expressions.
-/

@[expose] public section

noncomputable section

open Convexity Filter InformationTheory MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2209_07650

section MomentApproximations

variable {ι : Type*}

/-- **Basharin's first-order mean approximation in nats** (`Eq:FirstOrderMean`, `main.tex:257`):
`E_1[H(p̂)] = H(p) - (k - 1) / (2 * n)`. -/
def basharinMeanNat [Fintype ι] (n : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι) : ℝ :=
  simplexShannonEntropy p - ((Fintype.card ι : ℝ) - 1) / (2 * (n : ℝ))

/-- Definitional unfolding of `basharinMeanNat`. -/
@[grind =]
lemma basharinMeanNat_def [Fintype ι] (n : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι) :
    basharinMeanNat n p =
      simplexShannonEntropy p - ((Fintype.card ι : ℝ) - 1) / (2 * (n : ℝ)) := rfl

/-- **Basharin's first-order variance approximation in nats** (`Eq:FirstOrderVariance`,
`main.tex:258`): `Var_1[H(p̂)] = (1 / n) (∑_l p_l (ln p_l)^2 - H(p)^2)`. -/
def basharinVarNat [Fintype ι] (n : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι) : ℝ :=
  ((∑ l : ι, (p.weights l : ℝ) * Real.log (p.weights l : ℝ) ^ 2) -
    simplexShannonEntropy p ^ 2) / (n : ℝ)

/-- Definitional unfolding of `basharinVarNat`. -/
@[grind =]
lemma basharinVarNat_def [Fintype ι] (n : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι) :
    basharinVarNat n p =
      ((∑ l : ι, (p.weights l : ℝ) * Real.log (p.weights l : ℝ) ^ 2) -
        simplexShannonEntropy p ^ 2) / (n : ℝ) := rfl

/-- Nonnegativity of `basharinVarNat` by Jensen's / Cauchy–Schwarz inequality. -/
theorem basharinVarNat_nonneg [Fintype ι] (n : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι) :
    0 ≤ basharinVarNat n p := by
  rw [basharinVarNat_def]
  refine div_nonneg ?_ (Nat.cast_nonneg n)
  have hsq :
      (∑ l : ι, (p.weights l : ℝ) * Real.log (p.weights l : ℝ) ^ 2) -
          simplexShannonEntropy p ^ 2 =
        ∑ l : ι, (p.weights l : ℝ) *
          (Real.log (p.weights l : ℝ) + simplexShannonEntropy p) ^ 2 := by
    have h1 : ∀ l : ι,
        (p.weights l : ℝ) * (Real.log (p.weights l : ℝ) + simplexShannonEntropy p) ^ 2 =
          (p.weights l : ℝ) * Real.log (p.weights l : ℝ) ^ 2 +
            2 * simplexShannonEntropy p * ((p.weights l : ℝ) * Real.log (p.weights l : ℝ)) +
            simplexShannonEntropy p ^ 2 * (p.weights l : ℝ) := fun l ↦ by ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sum_coe_weights_simplex p]
    have hH : ∑ l : ι, (p.weights l : ℝ) * Real.log (p.weights l : ℝ) =
        -simplexShannonEntropy p := by
      rw [simplexShannonEntropy_def, neg_neg]
    rw [hH]
    ring
  rw [hsq]
  exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (p.weights l).coe_nonneg (sq_nonneg _)

/-- **Basharin's first-order mean approximation in bits** (Basharin 1959, Eq. (10)):
`H_2(p) - (k - 1) / (2 * n * ln 2)`. -/
def basharinMeanBits [Fintype ι] (n : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι) : ℝ :=
  simplexShannonEntropy p / Real.log 2 - ((Fintype.card ι : ℝ) - 1) / (2 * (n : ℝ) * Real.log 2)

/-- Definitional unfolding of `basharinMeanBits`. -/
@[grind =]
lemma basharinMeanBits_def [Fintype ι] (n : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι) :
    basharinMeanBits n p =
      simplexShannonEntropy p / Real.log 2 -
        ((Fintype.card ι : ℝ) - 1) / (2 * (n : ℝ) * Real.log 2) := rfl

/-- `basharinMeanBits n p` equals `basharinMeanNat n p / Real.log 2`. -/
theorem basharinMeanBits_eq [Fintype ι] (n : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι) :
    basharinMeanBits n p = basharinMeanNat n p / Real.log 2 := by
  rw [basharinMeanBits_def, basharinMeanNat_def]
  ring

/-- **Basharin's first-order variance approximation in bits** (Basharin 1959, Eq. (11)):
`(1 / n) (∑_l p_l (ln p_l / ln 2)^2 - (H(p) / ln 2)^2)`. -/
def basharinVarBits [Fintype ι] (n : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι) : ℝ :=
  ((∑ l : ι, (p.weights l : ℝ) * (Real.log (p.weights l : ℝ) / Real.log 2) ^ 2) -
    (simplexShannonEntropy p / Real.log 2) ^ 2) / (n : ℝ)

/-- Definitional unfolding of `basharinVarBits`. -/
@[grind =]
lemma basharinVarBits_def [Fintype ι] (n : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι) :
    basharinVarBits n p =
      ((∑ l : ι, (p.weights l : ℝ) * (Real.log (p.weights l : ℝ) / Real.log 2) ^ 2) -
        (simplexShannonEntropy p / Real.log 2) ^ 2) / (n : ℝ) := rfl

/-- `basharinVarBits n p` equals `basharinVarNat n p / Real.log 2 ^ 2`. -/
theorem basharinVarBits_eq [Fintype ι] (n : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι) :
    basharinVarBits n p = basharinVarNat n p / Real.log 2 ^ 2 := by
  rw [basharinVarBits_def, basharinVarNat_def]
  have hsum :
      (∑ l : ι, (p.weights l : ℝ) * (Real.log (p.weights l : ℝ) / Real.log 2) ^ 2) =
        (∑ l : ι, (p.weights l : ℝ) * Real.log (p.weights l : ℝ) ^ 2) / Real.log 2 ^ 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  rw [hsum]
  ring

/-- **Hutcheson's second-order mean approximation** (`Sec:SecondOrder`, `main.tex:284`):
`E_2[H(p̂)] = H(p) - (k - 1) / (2 n) + (1 - ∑_l p_l⁻¹) / (12 n^2)`. -/
def hutchesonSecondOrderMean [Fintype ι] (n : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι) : ℝ :=
  simplexShannonEntropy p - ((Fintype.card ι : ℝ) - 1) / (2 * (n : ℝ)) +
    (1 - ∑ l : ι, (p.weights l : ℝ)⁻¹) / (12 * (n : ℝ) ^ 2)

/-- Definitional unfolding of `hutchesonSecondOrderMean`. -/
@[grind =]
lemma hutchesonSecondOrderMean_def [Fintype ι] (n : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι) :
    hutchesonSecondOrderMean n p =
      simplexShannonEntropy p - ((Fintype.card ι : ℝ) - 1) / (2 * (n : ℝ)) +
        (1 - ∑ l : ι, (p.weights l : ℝ)⁻¹) / (12 * (n : ℝ) ^ 2) := rfl

/-- **Hutcheson's third-order mean approximation** (`Eq:ApproxMeanH`, `main.tex:270–275`):
`E_3[H(p̂)] = H(p) - (k - 1) / (2 n) + (1 - ∑_l p_l⁻¹) / (12 n^2)`
`  + ∑_l (p_l⁻¹ - p_l⁻²) / (12 n^3)`. -/
def hutchesonThirdOrderMean [Fintype ι] (n : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι) : ℝ :=
  hutchesonSecondOrderMean n p +
    (∑ l : ι, ((p.weights l : ℝ)⁻¹ - (p.weights l : ℝ)⁻¹ ^ 2)) / (12 * (n : ℝ) ^ 3)

/-- Definitional unfolding of `hutchesonThirdOrderMean`. -/
@[grind =]
lemma hutchesonThirdOrderMean_def [Fintype ι] (n : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι) :
    hutchesonThirdOrderMean n p =
      simplexShannonEntropy p - ((Fintype.card ι : ℝ) - 1) / (2 * (n : ℝ)) +
        (1 - ∑ l : ι, (p.weights l : ℝ)⁻¹) / (12 * (n : ℝ) ^ 2) +
        (∑ l : ι, ((p.weights l : ℝ)⁻¹ - (p.weights l : ℝ)⁻¹ ^ 2)) / (12 * (n : ℝ) ^ 3) :=
  rfl

/-- **Hutcheson's second-order variance approximation** (`Sec:SecondOrder`, `main.tex:284`):
`Var_2[H(p̂)] = (∑_l p_l (ln p_l)^2 - H(p)^2) / n + (k - 1) / (2 n^2)`. -/
def hutchesonSecondOrderVar [Fintype ι] (n : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι) : ℝ :=
  basharinVarNat n p + ((Fintype.card ι : ℝ) - 1) / (2 * (n : ℝ) ^ 2)

/-- Definitional unfolding of `hutchesonSecondOrderVar`. -/
@[grind =]
lemma hutchesonSecondOrderVar_def [Fintype ι] (n : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι) :
    hutchesonSecondOrderVar n p =
      ((∑ l : ι, (p.weights l : ℝ) * Real.log (p.weights l : ℝ) ^ 2) -
        simplexShannonEntropy p ^ 2) / (n : ℝ) +
        ((Fintype.card ι : ℝ) - 1) / (2 * (n : ℝ) ^ 2) :=
  rfl

/-- Nonnegativity of `hutchesonSecondOrderVar` for all nonempty `ι` and `n : ℕ`. -/
theorem hutchesonSecondOrderVar_nonneg [Fintype ι] [Nonempty ι]
    (n : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι) :
    0 ≤ hutchesonSecondOrderVar n p := by
  rw [hutchesonSecondOrderVar_def]
  have h1 : 0 ≤ basharinVarNat n p := basharinVarNat_nonneg n p
  rw [basharinVarNat_def] at h1
  have h2 : 0 ≤ ((Fintype.card ι : ℝ) - 1) / (2 * (n : ℝ) ^ 2) := by
    have hcard : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
    exact div_nonneg (sub_nonneg.mpr hcard) (by positivity)
  exact add_nonneg h1 h2

/-- **Hutcheson's third-order variance approximation** (`Eq:ApproxVarH`, `main.tex:277–283`):
`Var_3[H(p̂)] = Var_2[H(p̂)]`
`  + (∑_l p_l⁻¹ - ∑_l p_l⁻¹ ln p_l + (∑_l p_l⁻¹) (∑_l p_l ln p_l) - 1) / (6 n^3)`. -/
def hutchesonThirdOrderVar [Fintype ι] (n : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι) : ℝ :=
  hutchesonSecondOrderVar n p +
    ((∑ l : ι, (p.weights l : ℝ)⁻¹) -
      (∑ l : ι, (p.weights l : ℝ)⁻¹ * Real.log (p.weights l : ℝ)) +
      (∑ l : ι, (p.weights l : ℝ)⁻¹) * (∑ l : ι, (p.weights l : ℝ) * Real.log (p.weights l : ℝ)) -
      1) / (6 * (n : ℝ) ^ 3)

/-- Definitional unfolding of `hutchesonThirdOrderVar`. -/
@[grind =]
lemma hutchesonThirdOrderVar_def [Fintype ι] (n : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι) :
    hutchesonThirdOrderVar n p =
      ((∑ l : ι, (p.weights l : ℝ) * Real.log (p.weights l : ℝ) ^ 2) -
        simplexShannonEntropy p ^ 2) / (n : ℝ) +
        ((Fintype.card ι : ℝ) - 1) / (2 * (n : ℝ) ^ 2) +
        ((∑ l : ι, (p.weights l : ℝ)⁻¹) -
          (∑ l : ι, (p.weights l : ℝ)⁻¹ * Real.log (p.weights l : ℝ)) +
          (∑ l : ι, (p.weights l : ℝ)⁻¹) *
            (∑ l : ι, (p.weights l : ℝ) * Real.log (p.weights l : ℝ)) - 1) /
          (6 * (n : ℝ) ^ 3) :=
  rfl

end MomentApproximations

/-! ### Active Intended-Domain Non-Vacuity Witness -/

section Witness

private def momentsWitnessWeights : Fin 3 → ℝ≥0 :=
  ![1 / 2, 1 / 3, 1 / 6]

private def momentsWitnessSimplex : Convexity.StdSimplex ℝ≥0 (Fin 3) where
  weights := Finsupp.equivFunOnFinite.symm momentsWitnessWeights
  nonneg _ := bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    apply NNReal.coe_injective
    push_cast
    simp [Fin.sum_univ_three, momentsWitnessWeights]
    norm_num

/-- Active non-vacuity witness on `Fin 3` with `p = (1/2, 1/3, 1/6)` and `n = 4`:
verifies `0 < H(p) < ln 3`, exact finite-sample expectation `E[H(p̂)] = exactEntropyMean 4 p`,
exact finite-sample variance `Var[H(p̂)] = exactEntropyVar 4 p`, and negative finite-sample bias
`hutchesonThirdOrderMean 4 p < H(p)`. -/
theorem exists_entropyMoments_witness :
    ∃ (p : Convexity.StdSimplex ℝ≥0 (Fin 3)),
      0 < simplexShannonEntropy p ∧
      simplexShannonEntropy p < Real.log 3 ∧
      (∀ n : ℕ,
        (∫ k : Fin 3 → ℕ, InformationTheory.finiteShannonEntropy (multinomialFreq n k)
          ∂multinomialMeasure n p) = exactEntropyMean n p) ∧
      (∀ n : ℕ,
        ProbabilityTheory.variance
          (fun k : Fin 3 → ℕ ↦ InformationTheory.finiteShannonEntropy (multinomialFreq n k))
          (multinomialMeasure n p) = exactEntropyVar n p) ∧
      hutchesonThirdOrderMean 4 p < simplexShannonEntropy p := by
  have hne_dirac : ¬ ∃ l₀ : Fin 3, (momentsWitnessSimplex.weights l₀ : ℝ) = 1 := by
    rintro ⟨l₀, hl₀⟩
    fin_cases l₀ <;> simp [momentsWitnessSimplex, momentsWitnessWeights] at hl₀
  have hne_unif : ¬ ∀ l : Fin 3, (momentsWitnessSimplex.weights l : ℝ) = (3 : ℝ)⁻¹ := by
    intro h
    have h0 := h 0
    simp [momentsWitnessSimplex, momentsWitnessWeights] at h0
  have hgt0 : 0 < simplexShannonEntropy momentsWitnessSimplex :=
    lt_of_le_of_ne (simplexShannonEntropy_nonneg momentsWitnessSimplex)
      (Ne.symm ((simplexShannonEntropy_eq_zero_iff momentsWitnessSimplex).not.mpr hne_dirac))
  have hlt_log : simplexShannonEntropy momentsWitnessSimplex < Real.log 3 := by
    have hle := simplexShannonEntropy_le_log_card momentsWitnessSimplex
    rw [Fintype.card_fin, Nat.cast_ofNat] at hle
    exact lt_of_le_of_ne hle (by
      intro heq
      exact hne_unif ((simplexShannonEntropy_eq_log_card_iff momentsWitnessSimplex).mp
        (by simpa [Fintype.card_fin] using heq)))
  have hbias : hutchesonThirdOrderMean 4 momentsWitnessSimplex <
      simplexShannonEntropy momentsWitnessSimplex := by
    simp only [hutchesonThirdOrderMean_def, Fin.sum_univ_three, Fintype.card_fin]
    have w0 : (momentsWitnessSimplex.weights 0 : ℝ) = 1 / 2 := by
      simp [momentsWitnessSimplex, momentsWitnessWeights]
    have w1 : (momentsWitnessSimplex.weights 1 : ℝ) = 1 / 3 := by
      simp [momentsWitnessSimplex, momentsWitnessWeights]
    have w2 : (momentsWitnessSimplex.weights 2 : ℝ) = 1 / 6 := by
      simp [momentsWitnessSimplex, momentsWitnessWeights]
    rw [w0, w1, w2]
    linarith
  exact ⟨momentsWitnessSimplex, hgt0, hlt_log,
    fun n ↦ integral_finiteShannonEntropy_multinomialFreq n momentsWitnessSimplex,
    fun n ↦ variance_finiteShannonEntropy_multinomialFreq n momentsWitnessSimplex,
    hbias⟩

end Witness

end Papers.arxiv_2209_07650

end
