module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shun Watanabe, "On Sub-optimality of Random
   Binning for Distributed Hypothesis Testing", arXiv:2201.13005 (v2),
   https://arxiv.org/abs/2201.13005. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.DistributedTesting.Exponents
public import PaperLib.InformationTheory.Entropy.DistributedTesting.SteinRegime
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Papers.arxiv_2201_13005.NormalizedLLR

import PaperLib.InformationTheory.Entropy.DistributedTesting.BinningAchievability
import PaperLib.InformationTheory.Entropy.DistributedTesting.Converse
import PaperLib.InformationTheory.Entropy.DistributedTesting.IProjection
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Binary Symmetric Double Source (BSDS)

This module formalizes Section IV ("Binary Symmetric Double Source (BSDS)") of Shun Watanabe, *"On
Sub-optimality of Random Binning for Distributed Hypothesis Testing"* (`arXiv:2201.13005v2`),
under standard Lean axioms:

1. **BSDS joint distribution (`bsdsPMF`)**: the doubly symmetric binary source on `Fin 2 × Fin 2`
   with crossover parameter `p : unitInterval`, uniform marginals (`bsdsPMF_map_fst`,
   `bsdsPMF_map_snd`), conditional entropy `pmfCondEntropy (bsdsPMF p) = Real.binEntropy (p : ℝ)`
   (`pmfCondEntropy_bsdsPMF`), and Kullback–Leibler divergence
   `klDiv (bsdsPMF p).toMeasure (bsdsPMF q).toMeasure = binaryKL p q` (`klDiv_bsdsPMF`).
2. **Row distinctness of `normalizedLLR` and necessity of no quantization**: for interior
   parameters `0 < p, q < 1` with `p ≠ q`, rows `0` and `1` of
   `normalizedLLR (bsdsPMF p) (bsdsPMF q) 0` are distinct (`bsds_normalizedLLR_row_ne`), ruling out
   non-trivial quantization (`bsds_no_quantization`, `bsds_no_quantization_sha`)
   and equating the    SHA exponent to the unquantized binning exponent
   (`bsds_shaExponent_eq_binningExponent_of_attain`).
3. **Exact Slepian–Wolf binning exponent and unconditional critical-rate bounds**:
   - Exact characterization of `noQuantBinningConstraintSet (bsdsPMF p)` as BSDS distributions
     `bsdsPMF r` with `|(r : ℝ) - 1 / 2| ≤ |(p : ℝ) - 1 / 2|`
     (`mem_noQuantBinningConstraintSet_bsdsPMF_iff`).
   - Closed-form formula for `binningExponent (bsdsPMF p) (bsdsPMF q) R`
     (`binningExponent_bsdsPMF_eq`), recovering both branches of Watanabe's eq. (7) when
     `Real.binEntropy p ≤ Real.binEntropy q` or `((p : ℝ) - 1 / 2) * ((q : ℝ) - 1 / 2) ≥ 0`, as
     well as the general formula with `pStar = unitInterval.symm p` when
     `Real.binEntropy q < Real.binEntropy p` and `((p : ℝ) - 1 / 2) * ((q : ℝ) - 1 / 2) < 0`.
   - Concrete counterexample `(p, q) = (3/4, 1/8)` at `R = Real.binEntropy (3/4)` showing that
     `binningExponent (bsdsPMF p) (bsdsPMF q) R < binaryKL p q` when `(p - 1/2)(q - 1/2) < 0`
     (`bsds_binningExponent_errata_counterexample`).
   - Unconditional critical-rate upper bounds corresponding to eq. (8)
     (`criticalRate_bsdsPMF_le_of_thresh`, `criticalRate_bsdsPMF_le_add_binaryKL`,
     `criticalRate_bsdsPMF_le_binEntropy`).

## Main declarations

- `Papers.arxiv_2201_13005.bsdsPMF`
- `Papers.arxiv_2201_13005.pmfCondEntropy_bsdsPMF`,
  `Papers.arxiv_2201_13005.klDiv_bsdsPMF`
- `Papers.arxiv_2201_13005.bsds_normalizedLLR_row_ne`,
  `Papers.arxiv_2201_13005.bsds_no_quantization`,
  `Papers.arxiv_2201_13005.bsds_no_quantization_sha`,
  `Papers.arxiv_2201_13005.bsds_shaExponent_eq_binningExponent_of_attain`
- `Papers.arxiv_2201_13005.mem_noQuantBinningConstraintSet_bsdsPMF_iff`
- `Papers.arxiv_2201_13005.binningExponent_bsdsPMF_eq`
- `Papers.arxiv_2201_13005.bsds_binningExponent_errata_counterexample`
- `Papers.arxiv_2201_13005.criticalRate_bsdsPMF_le_add_binaryKL`,
  `Papers.arxiv_2201_13005.criticalRate_bsdsPMF_le_binEntropy`

## Source correspondence

Formalizes `isit2022hypo.tex` (`arXiv:2201.13005v2`), Section IV,
eqs. (7)–(8).

## Formalization Notes

See `README.md#formalization-notes` for the same-side alignment condition
$((p - 1/2)(q - 1/2) \ge 0)$ required in the second branch of eqs. (7)–(8) when $h(p) > h(q)$.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory PaperLib.InformationTheory Set

namespace Papers.arxiv_2201_13005

/-! ### BSDS joint distribution and basic information quantities -/

section BSDSDefinition

private lemma bsds_entry_nonneg (p : unitInterval) (z : Fin 2 × Fin 2) :
    0 ≤ if z.1 = z.2 then (1 - (p : ℝ)) / 2 else (p : ℝ) / 2 := by
  split_ifs
  · have hp1 : (p : ℝ) ≤ 1 := p.2.2
    linarith
  · have hp0 : 0 ≤ (p : ℝ) := p.2.1
    linarith

private lemma sum_bsds_entries (p : unitInterval) :
    ∑ z : Fin 2 × Fin 2, (if z.1 = z.2 then (1 - (p : ℝ)) / 2 else (p : ℝ) / 2) = 1 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, ↓reduceIte, zero_ne_one, one_ne_zero]
  ring

/-- Binary Symmetric Double Source (BSDS) joint distribution on `Fin 2 × Fin 2` with crossover
parameter `p : unitInterval`:
$P_{XY} = \begin{bmatrix} \frac{1-p}{2} & \frac{p}{2} \\ \frac{p}{2} & \frac{1-p}{2}
\end{bmatrix}$. -/
def bsdsPMF (p : unitInterval) : PMF (Fin 2 × Fin 2) :=
  PMF.ofFintype
    (fun z ↦ ENNReal.ofReal (if z.1 = z.2 then (1 - (p : ℝ)) / 2 else (p : ℝ) / 2))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ bsds_entry_nonneg p z), sum_bsds_entries,
        ENNReal.ofReal_one])

private lemma bsdsPMF_apply_val (p : unitInterval) (z : Fin 2 × Fin 2) :
    bsdsPMF p z = ENNReal.ofReal (if z.1 = z.2 then (1 - (p : ℝ)) / 2 else (p : ℝ) / 2) := by
  rw [bsdsPMF, PMF.ofFintype_apply]

/-- Definitional unfolding of `bsdsPMF`. -/
lemma bsdsPMF_def (p : unitInterval) :
    bsdsPMF p =
      PMF.ofFintype
        (fun z ↦ ENNReal.ofReal (if z.1 = z.2 then (1 - (p : ℝ)) / 2 else (p : ℝ) / 2))
        (by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ bsds_entry_nonneg p z), sum_bsds_entries,
            ENNReal.ofReal_one]) :=
  PMF.ext fun z ↦ by rw [bsdsPMF_apply_val, PMF.ofFintype_apply]

private lemma bsdsPMF_apply_toReal_val (p : unitInterval) (z : Fin 2 × Fin 2) :
    (bsdsPMF p z).toReal = if z.1 = z.2 then (1 - (p : ℝ)) / 2 else (p : ℝ) / 2 := by
  rw [bsdsPMF_apply_val, ENNReal.toReal_ofReal (bsds_entry_nonneg p z)]

@[simp]
theorem bsdsPMF_apply_zero_zero (p : unitInterval) :
    bsdsPMF p (0, 0) = ENNReal.ofReal ((1 - (p : ℝ)) / 2) := by
  rw [bsdsPMF_apply_val, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

@[simp]
theorem bsdsPMF_apply_zero_one (p : unitInterval) :
    bsdsPMF p (0, 1) = ENNReal.ofReal ((p : ℝ) / 2) := by
  rw [bsdsPMF_apply_val, ite_eq_right_iff.mpr (fun h ↦ absurd h zero_ne_one)]

@[simp]
theorem bsdsPMF_apply_one_zero (p : unitInterval) :
    bsdsPMF p (1, 0) = ENNReal.ofReal ((p : ℝ) / 2) := by
  rw [bsdsPMF_apply_val, ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero)]

@[simp]
theorem bsdsPMF_apply_one_one (p : unitInterval) :
    bsdsPMF p (1, 1) = ENNReal.ofReal ((1 - (p : ℝ)) / 2) := by
  rw [bsdsPMF_apply_val, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

/-- For interior crossover parameter `0 < (p : ℝ) < 1`, `bsdsPMF p` has full support on
`Fin 2 × Fin 2`. -/
theorem bsdsPMF_ne_zero {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (z : Fin 2 × Fin 2) : bsdsPMF p z ≠ 0 := by
  rw [bsdsPMF_apply_val, ne_eq, ENNReal.ofReal_eq_zero, not_le]
  split_ifs <;> linarith

/-- The first marginal of `bsdsPMF p` is uniform on `Fin 2`. -/
theorem bsdsPMF_map_fst (p : unitInterval) :
    (bsdsPMF p).map Prod.fst = PMF.uniformFintype (Fin 2) := by
  ext x
  rw [PMF.map_fst_apply_fintype, Fin.sum_univ_two, PMF.uniformFintype_apply, Fintype.card_fin]
  have h1 : (1 - (p : ℝ)) / 2 + (p : ℝ) / 2 = 2⁻¹ := by ring
  have h2 : (p : ℝ) / 2 + (1 - (p : ℝ)) / 2 = 2⁻¹ := by ring
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  fin_cases x <;>
    simp only [Fin.zero_eta, Fin.mk_one, bsdsPMF_apply_zero_zero, bsdsPMF_apply_zero_one,
      bsdsPMF_apply_one_zero, bsdsPMF_apply_one_one, Nat.cast_ofNat]
  · rw [← ENNReal.ofReal_add (by linarith) (by linarith), h1, ENNReal.ofReal_inv_of_pos zero_lt_two]
    norm_num
  · rw [← ENNReal.ofReal_add (by linarith) (by linarith), h2, ENNReal.ofReal_inv_of_pos zero_lt_two]
    norm_num

/-- Pointwise evaluation of `(bsdsPMF p).map Prod.fst`. -/
theorem bsdsPMF_map_fst_apply (p : unitInterval) (x : Fin 2) :
    (bsdsPMF p).map Prod.fst x = (2 : ℝ≥0∞)⁻¹ := by
  rw [bsdsPMF_map_fst, PMF.uniformFintype_apply, Fintype.card_fin]
  norm_num

/-- The second marginal of `bsdsPMF p` is uniform on `Fin 2`. -/
theorem bsdsPMF_map_snd (p : unitInterval) :
    (bsdsPMF p).map Prod.snd = PMF.uniformFintype (Fin 2) := by
  ext y
  rw [PMF.map_snd_apply_fintype, Fin.sum_univ_two, PMF.uniformFintype_apply, Fintype.card_fin]
  have h1 : (1 - (p : ℝ)) / 2 + (p : ℝ) / 2 = 2⁻¹ := by ring
  have h2 : (p : ℝ) / 2 + (1 - (p : ℝ)) / 2 = 2⁻¹ := by ring
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  fin_cases y <;>
    simp only [Fin.zero_eta, Fin.mk_one, bsdsPMF_apply_zero_zero, bsdsPMF_apply_zero_one,
      bsdsPMF_apply_one_zero, bsdsPMF_apply_one_one, Nat.cast_ofNat]
  · rw [← ENNReal.ofReal_add (by linarith) (by linarith), h1, ENNReal.ofReal_inv_of_pos zero_lt_two]
    norm_num
  · rw [← ENNReal.ofReal_add (by linarith) (by linarith), h2, ENNReal.ofReal_inv_of_pos zero_lt_two]
    norm_num

/-- Pointwise evaluation of `(bsdsPMF p).map Prod.snd`. -/
theorem bsdsPMF_map_snd_apply (p : unitInterval) (y : Fin 2) :
    (bsdsPMF p).map Prod.snd y = (2 : ℝ≥0∞)⁻¹ := by
  rw [bsdsPMF_map_snd, PMF.uniformFintype_apply, Fintype.card_fin]
  norm_num

/-- Conditional Shannon entropy $H(X \mid Y)$ of `bsdsPMF p` equals the binary entropy
`Real.binEntropy (p : ℝ)`. -/
theorem pmfCondEntropy_bsdsPMF (p : unitInterval) :
    pmfCondEntropy (bsdsPMF p) = Real.binEntropy (p : ℝ) := by
  rw [pmfCondEntropy_eq_sum]
  simp only [Fin.sum_univ_two, bsdsPMF_map_snd_apply, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    bsdsPMF_apply_toReal_val, ↓reduceIte, zero_ne_one, one_ne_zero]
  have hdiv1 : (2 : ℝ)⁻¹ / ((1 - (p : ℝ)) / 2) = (1 - (p : ℝ))⁻¹ := by field_simp
  have hdiv2 : (2 : ℝ)⁻¹ / ((p : ℝ) / 2) = (p : ℝ)⁻¹ := by field_simp
  rw [hdiv1, hdiv2, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog,
    Real.negMulLog, Real.log_inv, Real.log_inv]
  ring

/-- Kullback–Leibler divergence $D(P_{XY} \Vert Q_{XY})$ between two BSDS distributions equals
the binary relative entropy `binaryKL p q`. -/
theorem klDiv_bsdsPMF (p q : unitInterval) :
    klDiv (bsdsPMF p).toMeasure (bsdsPMF q).toMeasure = binaryKL p q := by
  rcases (unitInterval.nonneg q).eq_or_lt with hq0 | hq0
  · have hq : q = 0 := Subtype.ext hq0.symm
    subst hq
    rw [binaryKL_zero_right]
    split_ifs with hp
    · subst hp; simp
    · have hp_pos : 0 < (p : ℝ) := lt_of_le_of_ne (unitInterval.nonneg p)
        (fun h ↦ hp (Subtype.ext h.symm))
      refine klDiv_of_not_ac fun hac ↦ ?_
      have h0 : (bsdsPMF p).toMeasure {(0, 1)} = 0 := hac (by
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), bsdsPMF_apply_zero_one]
        simp)
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), bsdsPMF_apply_zero_one,
        ENNReal.ofReal_eq_zero] at h0
      linarith
  rcases (unitInterval.le_one q).eq_or_lt with hq1 | hq1
  · have hq : q = 1 := Subtype.ext hq1
    subst hq
    rw [binaryKL_one_right]
    split_ifs with hp
    · subst hp; simp
    · have hp_lt : (p : ℝ) < 1 := lt_of_le_of_ne (unitInterval.le_one p)
        (fun h ↦ hp (Subtype.ext h))
      refine klDiv_of_not_ac fun hac ↦ ?_
      have h0 : (bsdsPMF p).toMeasure {(0, 0)} = 0 := hac (by
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), bsdsPMF_apply_zero_zero]
        simp)
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), bsdsPMF_apply_zero_zero,
        ENNReal.ofReal_eq_zero] at h0
      linarith
  rw [klDiv_pmf_eq_ofReal_sum (fun z _ ↦ bsdsPMF_ne_zero hq0 hq1 z),
    binaryKL_of_pos_of_lt_one p hq0 hq1]
  congr 1
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, bsdsPMF_apply_toReal_val, ↓reduceIte,
    zero_ne_one, one_ne_zero]
  have hd1 : ((1 - (p : ℝ)) / 2) / ((1 - (q : ℝ)) / 2) = (1 - (p : ℝ)) / (1 - (q : ℝ)) := by
    field_simp
  have hd2 : ((p : ℝ) / 2) / ((q : ℝ) / 2) = (p : ℝ) / (q : ℝ) := by
    field_simp
  rw [hd1, hd2]
  ring

end BSDSDefinition

/-! ### Row distinctness of `normalizedLLR` and no quantization -/

section BSDSNoQuantization

/-- Row `0` of `normalizedLLR (bsdsPMF p) (bsdsPMF q) 0` evaluated at `1` equals
$\log \frac{(1 - q) p}{(1 - p) q}$. -/
theorem bsds_normalizedLLR_row_zero_one {p q : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    normalizedLLR (bsdsPMF p) (bsdsPMF q) 0 0 1 =
      Real.log (((1 - (q : ℝ)) * p) / ((1 - (p : ℝ)) * q)) := by
  rw [normalizedLLR_def]
  simp only [bsdsPMF_apply_toReal_val, zero_ne_one, ↓reduceIte]
  have hd1 : ((p : ℝ) / 2) / ((q : ℝ) / 2) = (p : ℝ) / (q : ℝ) := by field_simp
  have hd2 : ((1 - (p : ℝ)) / 2) / ((1 - (q : ℝ)) / 2) = (1 - (p : ℝ)) / (1 - (q : ℝ)) := by
    field_simp
  have hr1 : 0 < (p : ℝ) / (q : ℝ) := div_pos hp0 hq0
  have hr2 : 0 < (1 - (p : ℝ)) / (1 - (q : ℝ)) := div_pos (by linarith) (by linarith)
  rw [hd1, hd2, ← Real.log_div hr1.ne' hr2.ne', div_div_div_eq]
  congr 1; ring

/-- Row `1` of `normalizedLLR (bsdsPMF p) (bsdsPMF q) 0` evaluated at `1` equals
$\log \frac{(1 - p) q}{(1 - q) p}$. -/
theorem bsds_normalizedLLR_row_one_one {p q : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    normalizedLLR (bsdsPMF p) (bsdsPMF q) 0 1 1 =
      Real.log (((1 - (p : ℝ)) * q) / ((1 - (q : ℝ)) * p)) := by
  rw [normalizedLLR_def]
  simp only [bsdsPMF_apply_toReal_val, one_ne_zero, ↓reduceIte]
  have hd1 : ((1 - (p : ℝ)) / 2) / ((1 - (q : ℝ)) / 2) = (1 - (p : ℝ)) / (1 - (q : ℝ)) := by
    field_simp
  have hd2 : ((p : ℝ) / 2) / ((q : ℝ) / 2) = (p : ℝ) / (q : ℝ) := by field_simp
  have hr1 : 0 < (1 - (p : ℝ)) / (1 - (q : ℝ)) := div_pos (by linarith) (by linarith)
  have hr2 : 0 < (p : ℝ) / (q : ℝ) := div_pos hp0 hq0
  rw [hd1, hd2, ← Real.log_div hr1.ne' hr2.ne', div_div_div_eq]

/-- For distinct interior parameters `p ≠ q`, rows `0` and `1` of
`normalizedLLR (bsdsPMF p) (bsdsPMF q) 0` are distinct. -/
theorem bsds_normalizedLLR_row_ne {p q : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (hpq : p ≠ q) :
    normalizedLLR (bsdsPMF p) (bsdsPMF q) 0 0 ≠ normalizedLLR (bsdsPMF p) (bsdsPMF q) 0 1 := by
  intro heq
  have h1 := congrFun heq 1
  rw [bsds_normalizedLLR_row_zero_one hp0 hp1 hq0 hq1,
    bsds_normalizedLLR_row_one_one hp0 hp1 hq0 hq1] at h1
  have ha : 0 < ((1 - (q : ℝ)) * p) / ((1 - (p : ℝ)) * q) :=
    div_pos (mul_pos (by linarith) hp0) (mul_pos (by linarith) hq0)
  have hb : 0 < ((1 - (p : ℝ)) * q) / ((1 - (q : ℝ)) * p) :=
    div_pos (mul_pos (by linarith) hq0) (mul_pos (by linarith) hp0)
  have hdiv : ((1 - (q : ℝ)) * p) / ((1 - (p : ℝ)) * q) =
      ((1 - (p : ℝ)) * q) / ((1 - (q : ℝ)) * p) :=
    Real.log_injOn_pos (Set.mem_Ioi.mpr ha) (Set.mem_Ioi.mpr hb) h1
  have hsq : ((1 - (q : ℝ)) * p) ^ 2 = ((1 - (p : ℝ)) * q) ^ 2 := by
    rw [div_eq_div_iff (mul_pos (by linarith) hq0).ne' (mul_pos (by linarith) hp0).ne'] at hdiv
    linarith
  have hlin : (1 - (q : ℝ)) * p = (1 - (p : ℝ)) * q := by
    nlinarith [mul_pos (by linarith : 0 < 1 - (q : ℝ)) hp0,
      mul_pos (by linarith : 0 < 1 - (p : ℝ)) hq0]
  apply hpq
  ext
  linarith

private lemma bsds_normalizedLLR_row_ne_of_ne {p q : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (hpq : p ≠ q)
    {x x' : Fin 2} (hxx' : x ≠ x') :
    normalizedLLR (bsdsPMF p) (bsdsPMF q) 0 x ≠ normalizedLLR (bsdsPMF p) (bsdsPMF q) 0 x' := by
  have h01 := bsds_normalizedLLR_row_ne hp0 hp1 hq0 hq1 hpq
  fin_cases x <;> fin_cases x' <;> simp_all [Ne.symm]

/-- For interior parameters `0 < p, q < 1` with `p ≠ q`, any test channel `W` attaining Han's
exponent equal to `klDiv (bsdsPMF p).toMeasure (bsdsPMF q).toMeasure` cannot merge `0` and `1`
into the same auxiliary symbol `u`. -/
theorem bsds_no_quantization
    {U : Type*} [Finite U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {p q : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (hpq : p ≠ q)
    {W : Fin 2 → PMF U}
    (hAttain : hanExponent (bsdsPMF p) (bsdsPMF q) W =
      klDiv (bsdsPMF p).toMeasure (bsdsPMF q).toMeasure)
    (u : U) {x x' : Fin 2} (hxx' : x ≠ x') :
    W x u * W x' u = 0 :=
  no_quantization_of_hanExponent_eq_klDiv
    (bsdsPMF_ne_zero hp0 hp1) (bsdsPMF_ne_zero hq0 hq1) 0
    (fun _ _ haa' ↦ bsds_normalizedLLR_row_ne_of_ne hp0 hp1 hq0 hq1 hpq haa')
    hAttain u hxx'

/-- For interior parameters `0 < p, q < 1` with `p ≠ q`, any test channel `W` attaining
`shaExponent (bsdsPMF p) (bsdsPMF q) W R = klDiv (bsdsPMF p).toMeasure (bsdsPMF q).toMeasure`
satisfies `W x u * W x' u = 0` for all `u` and `x ≠ x'`. -/
theorem bsds_no_quantization_sha
    {U : Type*} [Fintype U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {p q : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (hpq : p ≠ q)
    {W : Fin 2 → PMF U} {R : ℝ}
    (hAttain : shaExponent (bsdsPMF p) (bsdsPMF q) W R =
      klDiv (bsdsPMF p).toMeasure (bsdsPMF q).toMeasure)
    (u : U) {x x' : Fin 2} (hxx' : x ≠ x') :
    W x u * W x' u = 0 :=
  no_quantization_of_shaExponent_eq_klDiv
    (bsdsPMF_ne_zero hp0 hp1) (bsdsPMF_ne_zero hq0 hq1) 0
    (fun _ _ haa' ↦ bsds_normalizedLLR_row_ne_of_ne hp0 hp1 hq0 hq1 hpq haa')
    hAttain u hxx'

/-- For interior parameters `0 < p, q < 1` with `p ≠ q`, any test channel `W` attaining
`shaExponent (bsdsPMF p) (bsdsPMF q) W R = klDiv (bsdsPMF p).toMeasure (bsdsPMF q).toMeasure`
achieves the same exponent as the unquantized binning exponent:
`shaExponent (bsdsPMF p) (bsdsPMF q) W R = binningExponent (bsdsPMF p) (bsdsPMF q) R`. -/
theorem bsds_shaExponent_eq_binningExponent_of_attain
    {U : Type*} [Fintype U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {p q : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (hpq : p ≠ q)
    {W : Fin 2 → PMF U} {R : ℝ}
    (hAttain : shaExponent (bsdsPMF p) (bsdsPMF q) W R =
      klDiv (bsdsPMF p).toMeasure (bsdsPMF q).toMeasure) :
    shaExponent (bsdsPMF p) (bsdsPMF q) W R = binningExponent (bsdsPMF p) (bsdsPMF q) R :=
  shaExponent_eq_binningExponent_of_shaExponent_eq_klDiv
    (bsdsPMF_ne_zero hp0 hp1) (bsdsPMF_ne_zero hq0 hq1) 0
    (fun _ _ haa' ↦ bsds_normalizedLLR_row_ne_of_ne hp0 hp1 hq0 hq1 hpq haa')
    hAttain

end BSDSNoQuantization

/-! ### Exact characterization of `noQuantBinningConstraintSet (bsdsPMF p)` -/

section BSDSConstraintSet

private lemma binEntropy_fold_eq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.binEntropy (1 / 2 - |x - 1 / 2|) = Real.binEntropy x ∧
      1 / 2 - |x - 1 / 2| ∈ Icc (0 : ℝ) 2⁻¹ := by
  rcases le_or_gt x (1 / 2) with hle | hgt
  · have habs : |x - 1 / 2| = 1 / 2 - x := by
      rw [abs_of_nonpos (by linarith)]; ring
    have hfold : 1 / 2 - |x - 1 / 2| = x := by linarith
    rw [hfold]
    exact ⟨rfl, ⟨hx0, by linarith⟩⟩
  · have habs : |x - 1 / 2| = x - 1 / 2 := abs_of_pos (by linarith)
    have hfold : 1 / 2 - |x - 1 / 2| = 1 - x := by linarith
    rw [hfold]
    exact ⟨Real.binEntropy_one_sub x, ⟨by linarith, by linarith⟩⟩

private lemma binEntropy_le_iff_abs_sub_half_ge {x y : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    Real.binEntropy x ≤ Real.binEntropy y ↔ |y - 1 / 2| ≤ |x - 1 / 2| := by
  obtain ⟨hfx_eq, hfx_mem⟩ := binEntropy_fold_eq hx0 hx1
  obtain ⟨hfy_eq, hfy_mem⟩ := binEntropy_fold_eq hy0 hy1
  rw [← hfx_eq, ← hfy_eq, Real.binEntropy_strictMonoOn.le_iff_le hfx_mem hfy_mem]
  constructor <;> intro h <;> linarith

private lemma binEntropy_lt_iff_abs_sub_half_gt {x y : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    Real.binEntropy x < Real.binEntropy y ↔ |y - 1 / 2| < |x - 1 / 2| := by
  rw [← not_le, binEntropy_le_iff_abs_sub_half_ge hy0 hy1 hx0 hx1, not_le]

private lemma eq_bsdsPMF_of_uniform_marginals {P' : PMF (Fin 2 × Fin 2)}
    (hfst : P'.map Prod.fst = PMF.uniformFintype (Fin 2))
    (hsnd : P'.map Prod.snd = PMF.uniformFintype (Fin 2)) :
    ∃ r : unitInterval, P' = bsdsPMF r := by
  have hfst0 : (P' (0, 0)).toReal + (P' (0, 1)).toReal = 1 / 2 := by
    have h := congrArg (fun μ : PMF (Fin 2) ↦ (μ 0).toReal) hfst
    rw [PMF.map_fst_apply_fintype, Fin.sum_univ_two,
      ENNReal.toReal_add (P'.apply_ne_top _) (P'.apply_ne_top _),
      PMF.uniformFintype_apply, Fintype.card_fin, Nat.cast_ofNat, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat] at h
    linarith
  have hfst1 : (P' (1, 0)).toReal + (P' (1, 1)).toReal = 1 / 2 := by
    have h := congrArg (fun μ : PMF (Fin 2) ↦ (μ 1).toReal) hfst
    rw [PMF.map_fst_apply_fintype, Fin.sum_univ_two,
      ENNReal.toReal_add (P'.apply_ne_top _) (P'.apply_ne_top _),
      PMF.uniformFintype_apply, Fintype.card_fin, Nat.cast_ofNat, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat] at h
    linarith
  have hsnd0 : (P' (0, 0)).toReal + (P' (1, 0)).toReal = 1 / 2 := by
    have h := congrArg (fun μ : PMF (Fin 2) ↦ (μ 0).toReal) hsnd
    rw [PMF.map_snd_apply_fintype, Fin.sum_univ_two,
      ENNReal.toReal_add (P'.apply_ne_top _) (P'.apply_ne_top _),
      PMF.uniformFintype_apply, Fintype.card_fin, Nat.cast_ofNat, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat] at h
    linarith
  have hr0 : 0 ≤ 2 * (P' (0, 1)).toReal :=
    mul_nonneg zero_le_two ENNReal.toReal_nonneg
  have hr1 : 2 * (P' (0, 1)).toReal ≤ 1 := by
    linarith [ENNReal.toReal_nonneg (a := P' (0, 0))]
  let r : unitInterval := ⟨2 * (P' (0, 1)).toReal, ⟨hr0, hr1⟩⟩
  refine ⟨r, PMF.ext fun z ↦ ?_⟩
  apply (ENNReal.toReal_eq_toReal_iff' (P'.apply_ne_top z) ((bsdsPMF r).apply_ne_top z)).mp
  rw [bsdsPMF_apply_toReal_val]
  rcases z with ⟨x, y⟩
  fin_cases x <;> fin_cases y <;> simp only [↓reduceIte]
  · change (P' (0, 0)).toReal = (1 - 2 * (P' (0, 1)).toReal) / 2; linarith
  · change (P' (0, 1)).toReal = (2 * (P' (0, 1)).toReal) / 2; ring
  · change (P' (1, 0)).toReal = (2 * (P' (0, 1)).toReal) / 2; linarith
  · change (P' (1, 1)).toReal = (1 - 2 * (P' (0, 1)).toReal) / 2; linarith

/-- Exact characterization of `noQuantBinningConstraintSet (bsdsPMF p)` in terms of binary
entropy: `P' ∈ noQuantBinningConstraintSet (bsdsPMF p)` if and only if `P' = bsdsPMF r` for some
`r : unitInterval` with `Real.binEntropy (p : ℝ) ≤ Real.binEntropy (r : ℝ)`. -/
theorem mem_noQuantBinningConstraintSet_bsdsPMF_iff_binEntropy (p : unitInterval)
    (P' : PMF (Fin 2 × Fin 2)) :
    P' ∈ noQuantBinningConstraintSet (bsdsPMF p) ↔
      ∃ r : unitInterval, P' = bsdsPMF r ∧ Real.binEntropy (p : ℝ) ≤ Real.binEntropy (r : ℝ) := by
  rw [mem_noQuantBinningConstraintSet_iff, bsdsPMF_map_fst, bsdsPMF_map_snd]
  refine ⟨fun ⟨hfst, hsnd, hent⟩ ↦ ?_, ?_⟩
  · obtain ⟨r, rfl⟩ := eq_bsdsPMF_of_uniform_marginals hfst hsnd
    rw [pmfCondEntropy_bsdsPMF, pmfCondEntropy_bsdsPMF] at hent
    exact ⟨r, rfl, hent⟩
  · rintro ⟨r, rfl, hent⟩
    refine ⟨bsdsPMF_map_fst r, bsdsPMF_map_snd r, ?_⟩
    rwa [pmfCondEntropy_bsdsPMF, pmfCondEntropy_bsdsPMF]

/-- Exact characterization of `noQuantBinningConstraintSet (bsdsPMF p)` in terms of distance to
`1 / 2`: `P' ∈ noQuantBinningConstraintSet (bsdsPMF p)` if and only if `P' = bsdsPMF r` for some
`r : unitInterval` with `|(r : ℝ) - 1 / 2| ≤ |(p : ℝ) - 1 / 2|`. -/
theorem mem_noQuantBinningConstraintSet_bsdsPMF_iff (p : unitInterval)
    (P' : PMF (Fin 2 × Fin 2)) :
    P' ∈ noQuantBinningConstraintSet (bsdsPMF p) ↔
      ∃ r : unitInterval, P' = bsdsPMF r ∧ |(r : ℝ) - 1 / 2| ≤ |(p : ℝ) - 1 / 2| := by
  rw [mem_noQuantBinningConstraintSet_bsdsPMF_iff_binEntropy]
  refine exists_congr fun r ↦ and_congr_right fun _ ↦ ?_
  exact binEntropy_le_iff_abs_sub_half_ge p.2.1 p.2.2 r.2.1 r.2.2

end BSDSConstraintSet

/-! ### Closed-form Slepian–Wolf binning exponent for BSDS -/

section BSDSBinningExponent

private def binaryKLReal (x q : ℝ) : ℝ :=
  -Real.binEntropy x - x * Real.log q - (1 - x) * Real.log (1 - q)

private lemma binaryKL_eq_ofReal_binaryKLReal (r : unitInterval) {q : unitInterval}
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    binaryKL r q = ENNReal.ofReal (binaryKLReal (r : ℝ) (q : ℝ)) := by
  rw [binaryKL_of_pos_of_lt_one r hq0 hq1]
  congr 1
  dsimp only [binaryKLReal]
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  have ht1 : (r : ℝ) * Real.log ((r : ℝ) / (q : ℝ)) =
      -Real.negMulLog (r : ℝ) - (r : ℝ) * Real.log (q : ℝ) := by
    rcases eq_or_ne (r : ℝ) 0 with hr | hr
    · simp [hr]
    · rw [Real.log_div hr hq0.ne', Real.negMulLog]; ring
  have ht2 : (1 - (r : ℝ)) * Real.log ((1 - (r : ℝ)) / (1 - (q : ℝ))) =
      -Real.negMulLog (1 - (r : ℝ)) - (1 - (r : ℝ)) * Real.log (1 - (q : ℝ)) := by
    rcases eq_or_ne (1 - (r : ℝ)) 0 with hr1 | hr1
    · simp [hr1]
    · rw [Real.log_div hr1 (by linarith), Real.negMulLog]; ring
  rw [ht1, ht2]
  ring

private lemma binaryKLReal_continuous (q : ℝ) : Continuous (fun x ↦ binaryKLReal x q) := by
  unfold binaryKLReal
  fun_prop

private lemma hasDerivAt_binaryKLReal {x q : ℝ} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    HasDerivAt (fun t ↦ binaryKLReal t q)
      (Real.log x - Real.log (1 - x) - Real.log q + Real.log (1 - q)) x := by
  unfold binaryKLReal
  have h1 : HasDerivAt (fun t ↦ -Real.binEntropy t) (-(Real.log (1 - x) - Real.log x)) x :=
    (Real.hasDerivAt_binEntropy hx0 hx1).neg
  have h2 : HasDerivAt (fun t ↦ t * Real.log q) (1 * Real.log q) x :=
    (hasDerivAt_id x).mul_const (Real.log q)
  have h3 : HasDerivAt (fun t ↦ (1 - t) * Real.log (1 - q)) ((-1) * Real.log (1 - q)) x :=
    ((hasDerivAt_id x).const_sub 1).mul_const (Real.log (1 - q))
  convert (h1.sub h2).sub h3 using 1
  ring

private lemma binaryKLReal_antitoneOn {q : ℝ} (hq1 : q < 1) :
    AntitoneOn (fun x ↦ binaryKLReal x q) (Icc 0 q) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc 0 q) (binaryKLReal_continuous q).continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_binaryKLReal (q := q)
      hx.1.ne' (by linarith [hx.2])).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_binaryKLReal (q := q) hx.1.ne' (by linarith [hx.2])).deriv]
    have hlog1 : Real.log x ≤ Real.log q := Real.log_le_log hx.1 hx.2.le
    have hlog2 : Real.log (1 - q) ≤ Real.log (1 - x) :=
      Real.log_le_log (by linarith) (by linarith [hx.2])
    linarith

private lemma binaryKLReal_monotoneOn {q : ℝ} (hq0 : 0 < q) :
    MonotoneOn (fun x ↦ binaryKLReal x q) (Icc q 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc q 1) (binaryKLReal_continuous q).continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_binaryKLReal (q := q)
      (by linarith [hx.1]) hx.2.ne).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_binaryKLReal (q := q) (by linarith [hx.1]) hx.2.ne).deriv]
    have hlog1 : Real.log q ≤ Real.log x := Real.log_le_log hq0 hx.1.le
    have hlog2 : Real.log (1 - x) ≤ Real.log (1 - q) :=
      Real.log_le_log (by linarith [hx.2]) (by linarith [hx.1])
    linarith

private lemma binaryKLReal_strictMonoOn {q : ℝ} (hq0 : 0 < q) :
    StrictMonoOn (fun x ↦ binaryKLReal x q) (Icc q 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc q 1) (binaryKLReal_continuous q).continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [(hasDerivAt_binaryKLReal (q := q) (by linarith [hx.1]) hx.2.ne).deriv]
  have hlog1 : Real.log q < Real.log x := Real.log_lt_log hq0 hx.1
  have hlog2 : Real.log (1 - x) < Real.log (1 - q) :=
    Real.log_lt_log (by linarith [hx.2]) (by linarith [hx.1])
  linarith

private lemma binaryKL_le_of_le_of_le_right {r₁ r₂ q : unitInterval}
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    (h12 : (r₁ : ℝ) ≤ (r₂ : ℝ)) (h2q : (r₂ : ℝ) ≤ (q : ℝ)) :
    binaryKL r₂ q ≤ binaryKL r₁ q := by
  rw [binaryKL_eq_ofReal_binaryKLReal r₁ hq0 hq1, binaryKL_eq_ofReal_binaryKLReal r₂ hq0 hq1]
  exact ENNReal.ofReal_le_ofReal
    (binaryKLReal_antitoneOn hq1 ⟨r₁.2.1, h12.trans h2q⟩ ⟨r₂.2.1, h2q⟩ h12)

private lemma binaryKL_le_of_le_of_left_le {r₁ r₂ q : unitInterval}
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    (hq1' : (q : ℝ) ≤ (r₁ : ℝ)) (h12 : (r₁ : ℝ) ≤ (r₂ : ℝ)) :
    binaryKL r₁ q ≤ binaryKL r₂ q := by
  rw [binaryKL_eq_ofReal_binaryKLReal r₁ hq0 hq1, binaryKL_eq_ofReal_binaryKLReal r₂ hq0 hq1]
  exact ENNReal.ofReal_le_ofReal
    (binaryKLReal_monotoneOn hq0 ⟨hq1', r₁.2.2⟩ ⟨hq1'.trans h12, r₂.2.2⟩ h12)

private lemma binaryKL_lt_of_lt_of_left_le {r₁ r₂ q : unitInterval}
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    (hq1' : (q : ℝ) ≤ (r₁ : ℝ)) (h12 : (r₁ : ℝ) < (r₂ : ℝ)) :
    binaryKL r₁ q < binaryKL r₂ q := by
  rw [binaryKL_eq_ofReal_binaryKLReal r₁ hq0 hq1, binaryKL_eq_ofReal_binaryKLReal r₂ hq0 hq1]
  have hlt : binaryKLReal (r₁ : ℝ) (q : ℝ) < binaryKLReal (r₂ : ℝ) (q : ℝ) :=
    binaryKLReal_strictMonoOn hq0 ⟨hq1', r₁.2.2⟩ ⟨hq1'.trans h12.le, r₂.2.2⟩ h12
  have hq_val : binaryKLReal (q : ℝ) (q : ℝ) = 0 := by
    unfold binaryKLReal
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
    ring
  have hle : binaryKLReal (q : ℝ) (q : ℝ) ≤ binaryKLReal (r₁ : ℝ) (q : ℝ) :=
    binaryKLReal_monotoneOn hq0 ⟨le_rfl, q.2.2⟩ ⟨hq1', r₁.2.2⟩ hq1'
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hlt

private lemma inf_klDiv_noQuantBinning_bsdsPMF_of_binEntropy_le {p q : unitInterval}
    (hpq_ent : Real.binEntropy (p : ℝ) ≤ Real.binEntropy (q : ℝ)) :
    (⨅ P' ∈ noQuantBinningConstraintSet (bsdsPMF p),
      klDiv P'.toMeasure (bsdsPMF q).toMeasure) = 0 := by
  refine le_antisymm ?_ bot_le
  have hmem : bsdsPMF q ∈ noQuantBinningConstraintSet (bsdsPMF p) :=
    (mem_noQuantBinningConstraintSet_bsdsPMF_iff_binEntropy p (bsdsPMF q)).mpr
      ⟨q, rfl, hpq_ent⟩
  exact (iInf₂_le (bsdsPMF q) hmem).trans_eq (by simp)

private lemma inf_klDiv_noQuantBinning_bsdsPMF_of_binEntropy_gt {p q : unitInterval}
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    (hpq_ent : Real.binEntropy (q : ℝ) < Real.binEntropy (p : ℝ)) :
    (⨅ P' ∈ noQuantBinningConstraintSet (bsdsPMF p),
      klDiv P'.toMeasure (bsdsPMF q).toMeasure) =
      binaryKL
        (if 0 ≤ ((p : ℝ) - 1 / 2) * ((q : ℝ) - 1 / 2) then p else unitInterval.symm p) q := by
  set pStar : unitInterval :=
    if 0 ≤ ((p : ℝ) - 1 / 2) * ((q : ℝ) - 1 / 2) then p else unitInterval.symm p
  have hpStar_abs : |(pStar : ℝ) - 1 / 2| = |(p : ℝ) - 1 / 2| := by
    dsimp only [pStar]
    split_ifs
    · rfl
    · rw [unitInterval.coe_symm_eq, show 1 - (p : ℝ) - 1 / 2 = -((p : ℝ) - 1 / 2) by ring,
        abs_neg]
  have hpStar_mem : bsdsPMF pStar ∈ noQuantBinningConstraintSet (bsdsPMF p) :=
    (mem_noQuantBinningConstraintSet_bsdsPMF_iff p (bsdsPMF pStar)).mpr
      ⟨pStar, rfl, hpStar_abs.le⟩
  have hdist : |(p : ℝ) - 1 / 2| < |(q : ℝ) - 1 / 2| :=
    (binEntropy_lt_iff_abs_sub_half_gt q.2.1 q.2.2 p.2.1 p.2.2).mp hpq_ent
  refine le_antisymm ?_ ?_
  · exact (iInf₂_le (bsdsPMF pStar) hpStar_mem).trans_eq (klDiv_bsdsPMF pStar q)
  · refine le_iInf₂ fun P' hP' ↦ ?_
    obtain ⟨r, rfl, hr_abs⟩ := (mem_noQuantBinningConstraintSet_bsdsPMF_iff p P').mp hP'
    rw [klDiv_bsdsPMF]
    rcases lt_or_ge (q : ℝ) (1 / 2) with hq_lt | hq_ge
    · have hq_abs : |(q : ℝ) - 1 / 2| = 1 / 2 - (q : ℝ) := by
        rw [abs_of_neg (by linarith)]; ring
      have hq_bound : (q : ℝ) < 1 / 2 - |(p : ℝ) - 1 / 2| := by linarith
      have hpStar_eq : (pStar : ℝ) = 1 / 2 - |(p : ℝ) - 1 / 2| := by
        dsimp only [pStar]
        split_ifs with hsign
        · have hp_le : (p : ℝ) ≤ 1 / 2 := by nlinarith [show (q : ℝ) - 1 / 2 < 0 by linarith]
          rw [abs_of_nonpos (by linarith)]; ring
        · push Not at hsign
          have hp_gt : 1 / 2 < (p : ℝ) := by nlinarith [show (q : ℝ) - 1 / 2 < 0 by linarith]
          rw [unitInterval.coe_symm_eq, abs_of_pos (by linarith)]; ring
      have hr_ge : (pStar : ℝ) ≤ (r : ℝ) := by
        rw [hpStar_eq]
        linarith [(abs_le.mp hr_abs).1]
      exact binaryKL_le_of_le_of_left_le hq0 hq1 (hpStar_eq ▸ hq_bound.le) hr_ge
    · have hq_abs : |(q : ℝ) - 1 / 2| = (q : ℝ) - 1 / 2 := abs_of_nonneg (by linarith)
      have hq_bound : 1 / 2 + |(p : ℝ) - 1 / 2| < (q : ℝ) := by linarith
      have hq_pos_half : 0 < (q : ℝ) - 1 / 2 := by linarith [abs_nonneg ((p : ℝ) - 1 / 2)]
      have hpStar_eq : (pStar : ℝ) = 1 / 2 + |(p : ℝ) - 1 / 2| := by
        dsimp only [pStar]
        split_ifs with hsign
        · have hp_ge : 1 / 2 ≤ (p : ℝ) := by nlinarith
          rw [abs_of_nonneg (by linarith)]; ring
        · push Not at hsign
          have hp_lt : (p : ℝ) < 1 / 2 := by nlinarith
          rw [unitInterval.coe_symm_eq, abs_of_neg (by linarith)]; ring
      have hr_le : (r : ℝ) ≤ (pStar : ℝ) := by
        rw [hpStar_eq]
        linarith [(abs_le.mp hr_abs).2]
      exact binaryKL_le_of_le_of_le_right hq0 hq1 hr_le (hpStar_eq ▸ hq_bound.le)

/-- Closed-form Slepian–Wolf binning exponent for BSDS when
`Real.binEntropy (p : ℝ) ≤ Real.binEntropy (q : ℝ)`:
`binningExponent (bsdsPMF p) (bsdsPMF q) R` equals
`min (ENNReal.ofReal (max (R - Real.binEntropy (p : ℝ)) 0)) (binaryKL p q)`. -/
theorem binningExponent_bsdsPMF_eq_of_binEntropy_le (p q : unitInterval) (R : ℝ)
    (hpq_ent : Real.binEntropy (p : ℝ) ≤ Real.binEntropy (q : ℝ)) :
    binningExponent (bsdsPMF p) (bsdsPMF q) R =
      min (ENNReal.ofReal (max (R - Real.binEntropy (p : ℝ)) 0)) (binaryKL p q) := by
  rw [binningExponent_def, klDiv_bsdsPMF, pmfCondEntropy_bsdsPMF,
    inf_klDiv_noQuantBinning_bsdsPMF_of_binEntropy_le hpq_ent, zero_add, min_comm]

/-- General Slepian–Wolf binning exponent for BSDS when `h(q) < h(p)`: for interior
parameter `0 < q < 1` with `Real.binEntropy (q : ℝ) < Real.binEntropy (p : ℝ)`, letting
`pStar := if 0 ≤ ((p : ℝ) - 1 / 2) * ((q : ℝ) - 1 / 2) then p else unitInterval.symm p`, we have
`binningExponent (bsdsPMF p) (bsdsPMF q) R` equal to
`min (binaryKL p q) (binaryKL pStar q + ENNReal.ofReal (max (R - Real.binEntropy (p : ℝ)) 0))`. -/
theorem binningExponent_bsdsPMF_eq_of_binEntropy_gt {p q : unitInterval}
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    (hpq_ent : Real.binEntropy (q : ℝ) < Real.binEntropy (p : ℝ)) (R : ℝ) :
    let pStar : unitInterval :=
      if 0 ≤ ((p : ℝ) - 1 / 2) * ((q : ℝ) - 1 / 2) then p else unitInterval.symm p
    binningExponent (bsdsPMF p) (bsdsPMF q) R =
      min (binaryKL p q)
        (binaryKL pStar q + ENNReal.ofReal (max (R - Real.binEntropy (p : ℝ)) 0)) := by
  dsimp only
  rw [binningExponent_def, klDiv_bsdsPMF, pmfCondEntropy_bsdsPMF,
    inf_klDiv_noQuantBinning_bsdsPMF_of_binEntropy_gt hq0 hq1 hpq_ent]

/-- Closed-form Slepian–Wolf binning exponent for BSDS when
`Real.binEntropy (q : ℝ) < Real.binEntropy (p : ℝ)` and `p` and `q` lie on the same side of `1 / 2`
(`0 ≤ ((p : ℝ) - 1 / 2) * ((q : ℝ) - 1 / 2)`):
`binningExponent (bsdsPMF p) (bsdsPMF q) R = binaryKL p q`. -/
theorem binningExponent_bsdsPMF_eq_of_binEntropy_gt_of_same_side {p q : unitInterval}
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    (hpq_ent : Real.binEntropy (q : ℝ) < Real.binEntropy (p : ℝ))
    (hsame : 0 ≤ ((p : ℝ) - 1 / 2) * ((q : ℝ) - 1 / 2)) (R : ℝ) :
    binningExponent (bsdsPMF p) (bsdsPMF q) R = binaryKL p q := by
  have hgen := binningExponent_bsdsPMF_eq_of_binEntropy_gt hq0 hq1 hpq_ent R
  dsimp only at hgen
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hsame h)] at hgen
  exact hgen.trans (min_eq_left le_self_add)

/-- Combined exact formula for `binningExponent (bsdsPMF p) (bsdsPMF q) R`: for interior
alternative parameter `0 < q < 1` and rate `R : ℝ`, `binningExponent (bsdsPMF p) (bsdsPMF q) R`
equals `min (ENNReal.ofReal (max (R - Real.binEntropy (p : ℝ)) 0)) (binaryKL p q)` when
`Real.binEntropy (p : ℝ) ≤ Real.binEntropy (q : ℝ)` and
`min (binaryKL p q) (binaryKL pStar q + ENNReal.ofReal (max (R - Real.binEntropy (p : ℝ)) 0))`
otherwise, where `pStar` flips `p` across `1 / 2` when `(p - 1 / 2)(q - 1 / 2) < 0`. -/
theorem binningExponent_bsdsPMF_eq (p : unitInterval) {q : unitInterval}
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (R : ℝ) :
    let pStar : unitInterval :=
      if 0 ≤ ((p : ℝ) - 1 / 2) * ((q : ℝ) - 1 / 2) then p else unitInterval.symm p
    binningExponent (bsdsPMF p) (bsdsPMF q) R =
      if Real.binEntropy (p : ℝ) ≤ Real.binEntropy (q : ℝ) then
        min (ENNReal.ofReal (max (R - Real.binEntropy (p : ℝ)) 0)) (binaryKL p q)
      else
        min (binaryKL p q)
          (binaryKL pStar q + ENNReal.ofReal (max (R - Real.binEntropy (p : ℝ)) 0)) := by
  dsimp only
  by_cases hpq_ent : Real.binEntropy (p : ℝ) ≤ Real.binEntropy (q : ℝ)
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpq_ent h)]
    exact binningExponent_bsdsPMF_eq_of_binEntropy_le p q R hpq_ent
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpq_ent)]
    exact binningExponent_bsdsPMF_eq_of_binEntropy_gt hq0 hq1 (not_le.mp hpq_ent) R

end BSDSBinningExponent

/-! ### Erratum counterexample for opposite-side BSDS parameters -/

section BSDSErrataCounterexample

/-- Counterexample for opposite-side BSDS parameters: for `p = 3/4` and `q = 1/8` (so
`0 < p, q < 1`, `p ≠ q`, and `h(3/4) > h(1/8)`), at rate `R = h(3/4)`, the unquantized binning
exponent `binningExponent (bsdsPMF p) (bsdsPMF q) R` is strictly less than `binaryKL p q`. -/
theorem bsds_binningExponent_errata_counterexample :
    let p : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
    let q : unitInterval := ⟨1 / 8, by norm_num, by norm_num⟩
    0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧ 0 < (q : ℝ) ∧ (q : ℝ) < 1 ∧ p ≠ q ∧
      Real.binEntropy (q : ℝ) < Real.binEntropy (p : ℝ) ∧
      binningExponent (bsdsPMF p) (bsdsPMF q) (Real.binEntropy (p : ℝ)) < binaryKL p q := by
  let p : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  let q : unitInterval := ⟨1 / 8, by norm_num, by norm_num⟩
  have hp0 : 0 < (p : ℝ) := by dsimp [p]; norm_num
  have hp1 : (p : ℝ) < 1 := by dsimp [p]; norm_num
  have hq0 : 0 < (q : ℝ) := by dsimp [q]; norm_num
  have hq1 : (q : ℝ) < 1 := by dsimp [q]; norm_num
  have hpq : p ≠ q := by
    intro h; have := congrArg Subtype.val h; dsimp [p, q] at this; norm_num at this
  have hpq_ent : Real.binEntropy (q : ℝ) < Real.binEntropy (p : ℝ) := by
    rw [binEntropy_lt_iff_abs_sub_half_gt q.2.1 q.2.2 p.2.1 p.2.2]
    dsimp [p, q]; norm_num
  have hopp : ¬ (0 ≤ ((p : ℝ) - 1 / 2) * ((q : ℝ) - 1 / 2)) := by
    dsimp [p, q]; norm_num
  have hexp := binningExponent_bsdsPMF_eq_of_binEntropy_gt hq0 hq1 hpq_ent (Real.binEntropy (p : ℝ))
  dsimp only at hexp
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hopp), sub_self, max_self, ENNReal.ofReal_zero,
    add_zero] at hexp
  have hlt : binaryKL (unitInterval.symm p) q < binaryKL p q := by
    refine binaryKL_lt_of_lt_of_left_le hq0 hq1 ?_ ?_
    · rw [unitInterval.coe_symm_eq]; dsimp [p, q]; norm_num
    · rw [unitInterval.coe_symm_eq]; dsimp [p]; norm_num
  refine ⟨hp0, hp1, hq0, hq1, hpq, hpq_ent, ?_⟩
  rw [hexp, min_eq_right hlt.le]
  exact hlt

end BSDSErrataCounterexample

/-! ### Unconditional critical-rate upper bounds for BSDS -/

section BSDSCriticalRate

private lemma binningExponent_bsdsPMF_eq_klDiv_of_thresh {p q : unitInterval}
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) {R : ℝ} (hR : Real.binEntropy (p : ℝ) ≤ R)
    (hThresh :
      (if Real.binEntropy (p : ℝ) ≤ Real.binEntropy (q : ℝ) then
        Real.binEntropy (p : ℝ) + (binaryKL p q).toReal
      else
        Real.binEntropy (p : ℝ) + ((binaryKL p q).toReal -
          (binaryKL (if 0 ≤ ((p : ℝ) - 1 / 2) * ((q : ℝ) - 1 / 2) then p else unitInterval.symm p)
            q).toReal)) ≤ R) :
    binningExponent (bsdsPMF p) (bsdsPMF q) R =
      klDiv (bsdsPMF p).toMeasure (bsdsPMF q).toMeasure := by
  rw [klDiv_bsdsPMF]
  set pStar : unitInterval :=
    if 0 ≤ ((p : ℝ) - 1 / 2) * ((q : ℝ) - 1 / 2) then p else unitInterval.symm p
  have hfin_pq : binaryKL p q ≠ ∞ := binaryKL_ne_top_of_pos_of_lt_one p hq0 hq1
  have hfin_pStar : binaryKL pStar q ≠ ∞ := binaryKL_ne_top_of_pos_of_lt_one pStar hq0 hq1
  have hmax : max (R - Real.binEntropy (p : ℝ)) 0 = R - Real.binEntropy (p : ℝ) :=
    max_eq_left (sub_nonneg.mpr hR)
  rcases le_or_gt (Real.binEntropy (p : ℝ)) (Real.binEntropy (q : ℝ)) with hpq_ent | hpq_ent
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpq_ent h)] at hThresh
    rw [binningExponent_bsdsPMF_eq_of_binEntropy_le p q R hpq_ent, hmax, min_eq_right]
    rw [← ENNReal.ofReal_toReal hfin_pq]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hpq_ent))] at hThresh
    have hgen := binningExponent_bsdsPMF_eq_of_binEntropy_gt hq0 hq1 hpq_ent R
    dsimp only at hgen
    rw [hgen, hmax, min_eq_left]
    rw [← ENNReal.ofReal_toReal hfin_pq, ← ENNReal.ofReal_toReal hfin_pStar,
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg (sub_nonneg.mpr hR)]
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Unconditional critical-rate upper bound for BSDS: for `0 < q < 1`, any rate `R ≥ h(p)` at
or above the exact binning saturation threshold satisfies
`criticalRate (bsdsPMF p) (bsdsPMF q) ≤ R`. -/
theorem criticalRate_bsdsPMF_le_of_thresh
    {p q : unitInterval} (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    {R : ℝ} (hR : Real.binEntropy (p : ℝ) ≤ R)
    (hThresh :
      (if Real.binEntropy (p : ℝ) ≤ Real.binEntropy (q : ℝ) then
        Real.binEntropy (p : ℝ) + (binaryKL p q).toReal
      else
        Real.binEntropy (p : ℝ) + ((binaryKL p q).toReal -
          (binaryKL (if 0 ≤ ((p : ℝ) - 1 / 2) * ((q : ℝ) - 1 / 2) then p else unitInterval.symm p)
            q).toReal)) ≤ R) :
    criticalRate (bsdsPMF p) (bsdsPMF q) ≤ R := by
  have hR_cond : pmfCondEntropy (bsdsPMF p) ≤ R := by
    rw [pmfCondEntropy_bsdsPMF]; exact hR
  have hbin := binningExponent_bsdsPMF_eq_klDiv_of_thresh hq0 hq1 hR hThresh
  have hmax_eq : maxExponent (bsdsPMF p) (bsdsPMF q) R =
      klDiv (bsdsPMF p).toMeasure (bsdsPMF q).toMeasure :=
    le_antisymm (maxExponent_le_klDiv _ _ _)
      (hbin.symm.trans_le (binningExponent_le_maxExponent _ _ hR_cond))
  have hR_nn : 0 ≤ R := (Real.binEntropy_nonneg p.2.1 p.2.2).trans hR
  rw [criticalRate_def]
  exact csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hR_nn, hmax_eq⟩

/-- Unconditional critical-rate upper bound for BSDS when
`Real.binEntropy (p : ℝ) ≤ Real.binEntropy (q : ℝ)`:
`criticalRate (bsdsPMF p) (bsdsPMF q) ≤ Real.binEntropy (p : ℝ) + (binaryKL p q).toReal`. -/
theorem criticalRate_bsdsPMF_le_add_binaryKL
    {p q : unitInterval} (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    (hpq_ent : Real.binEntropy (p : ℝ) ≤ Real.binEntropy (q : ℝ)) :
    criticalRate (bsdsPMF p) (bsdsPMF q) ≤ Real.binEntropy (p : ℝ) + (binaryKL p q).toReal := by
  have hnn : 0 ≤ (binaryKL p q).toReal := ENNReal.toReal_nonneg
  refine criticalRate_bsdsPMF_le_of_thresh hq0 hq1 (by linarith) ?_
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpq_ent h)]

/-- Unconditional critical-rate upper bound for BSDS when
`Real.binEntropy (q : ℝ) < Real.binEntropy (p : ℝ)` and
`0 ≤ ((p : ℝ) - 1 / 2) * ((q : ℝ) - 1 / 2)`:
`criticalRate (bsdsPMF p) (bsdsPMF q) ≤ Real.binEntropy (p : ℝ)`. -/
theorem criticalRate_bsdsPMF_le_binEntropy
    {p q : unitInterval} (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    (hpq_ent : Real.binEntropy (q : ℝ) < Real.binEntropy (p : ℝ))
    (hsame : 0 ≤ ((p : ℝ) - 1 / 2) * ((q : ℝ) - 1 / 2)) :
    criticalRate (bsdsPMF p) (bsdsPMF q) ≤ Real.binEntropy (p : ℝ) := by
  refine criticalRate_bsdsPMF_le_of_thresh hq0 hq1 le_rfl ?_
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hpq_ent)),
    ite_eq_left_iff.mpr (fun h ↦ absurd hsame h)]
  linarith

end BSDSCriticalRate

end Papers.arxiv_2201_13005

end
