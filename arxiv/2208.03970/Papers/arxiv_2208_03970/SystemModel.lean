module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chikun Liao, Feng Wang, Vincent K. N. Lau,
   "Optimized Design for IRS-Assisted Integrated Sensing and Communication Systems in Clutter
   Environments", arXiv:2208.03970 (v1), https://arxiv.org/abs/2208.03970v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_03970.SignalModel

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.MeanInequalitiesPow
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Performance Metrics and Optimization Formulations `(P1)` and `(P2)`

Type-I and Type-II CU SINR expressions, target sensing beampattern gain, target cross-correlation
pattern, clutter interference power, max-min optimization problems `(P1)` and `(P2)`, universal
boundedness of feasible objectives, without-IRS and information-beamforming benchmark properties,
and Type-I vs. Type-II optimal-value dominance, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2208_03970.sinrTypeI`, `Papers.arxiv_2208_03970.sinrTypeII`,
  `Papers.arxiv_2208_03970.sinrTypeI_ge_iff`, `Papers.arxiv_2208_03970.sinrTypeII_ge_iff`,
  and `Papers.arxiv_2208_03970.sinrTypeII_le_sinrTypeI`: Type-I and Type-II SINRs, linearized
  threshold equivalences, and pointwise SINR dominance.
- `Papers.arxiv_2208_03970.beampatternGain`, `Papers.arxiv_2208_03970.minBeampatternGain`,
  `Papers.arxiv_2208_03970.crossCorrCoeff`, `Papers.arxiv_2208_03970.crossCorrComplex`,
  `Papers.arxiv_2208_03970.crossCorrRe`, `Papers.arxiv_2208_03970.meanSqCrossCorr`, and
  `Papers.arxiv_2208_03970.clutterPower`: target beampattern gain, cross-correlation pattern,
  and clutter interference power.
- `Papers.arxiv_2208_03970.FeasibleTypeI`, `Papers.arxiv_2208_03970.FeasibleTypeII`,
  `Papers.arxiv_2208_03970.optValTypeI`, `Papers.arxiv_2208_03970.optValTypeII`,
  `Papers.arxiv_2208_03970.optValTypeIInfoOnly`,
  `Papers.arxiv_2208_03970.feasibleTypeI_of_feasibleTypeII`, and
  `Papers.arxiv_2208_03970.optValTypeII_le_optValTypeI`: max-min formulations `(P1)` and `(P2)`
  and proof that Type-I CUs always achieve greater or equal minimum beampattern gain than Type-II
  CUs.

## Source correspondence

- `arXiv:2208.03970v1`, Section II.A (`main.tex`, eqs. (4)–(5), lines 114–122): `sinrTypeI`,
  `sinrTypeII`, `sinrTypeII_le_sinrTypeI`.
- `arXiv:2208.03970v1`, Section II.B (`main.tex`, eqs. (7)–(9), lines 130–147):
  `beampatternGain`, `minBeampatternGain`, `crossCorrCoeff`, `crossCorrComplex`, `crossCorrRe`,
  `meanSqCrossCorr`.
- `arXiv:2208.03970v1`, Section II.C (`main.tex`, eq. (10), lines 150–157): `clutterPower`.
- `arXiv:2208.03970v1`, Section II.D (`main.tex`, eqs. (11)–(12), lines 160–185), Section IV.A
  (`main.tex`, line 308), & Section V (`main.tex`, lines 400–404, 452): `FeasibleTypeI`,
  `FeasibleTypeII`, `optValTypeI`, `optValTypeII`, `optValTypeII_le_optValTypeI`,
  `optValTypeIInfoOnly_le_optValTypeI`, `minBeampatternGain_zero_phaseMatrix`.

## Formalization Notes

See `README.md#formalization-notes` (Item 2) regarding the complex-valued upper-triangular
cross-correlation sum $P^{\mathrm{cross}}$ in eq. (8) versus its Hermitianized real part
`crossCorrRe` and mean-squared counterpart `meanSqCrossCorr`.
-/

@[expose] public section

namespace Papers.arxiv_2208_03970

open scoped ComplexConjugate ComplexOrder Matrix

/-! ### SINR, Beampattern Gain, Cross-Correlation, and Clutter Power -/

/-- Type-I CU SINR $\gamma_k^{\mathrm{I}}$, where dedicated sensing interference is cancelled:
$\gamma_k^{\mathrm{I}} = \frac{|\boldsymbol{h}_{\mathrm{CU},k}^H \boldsymbol{w}_k|^2}
{\sum_{j \ne k} |\boldsymbol{h}_{\mathrm{CU},k}^H \boldsymbol{w}_j|^2 + \sigma_k^2}$. -/
noncomputable def sinrTypeI {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (w : Fin K → Fin M → ℂ) (k : Fin K) : ℝ :=
  quadFormRe (Matrix.vecMulVec (w k) (star (w k))) (effectiveCuChannel ch Φ k) /
    (∑ j ∈ Finset.univ.erase k,
      quadFormRe (Matrix.vecMulVec (w j) (star (w j))) (effectiveCuChannel ch Φ k) +
      ch.noiseVar k)

lemma sinrTypeI_def {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (w : Fin K → Fin M → ℂ) (k : Fin K) :
    sinrTypeI ch Φ w k =
      quadFormRe (Matrix.vecMulVec (w k) (star (w k))) (effectiveCuChannel ch Φ k) /
        (∑ j ∈ Finset.univ.erase k,
          quadFormRe (Matrix.vecMulVec (w j) (star (w j))) (effectiveCuChannel ch Φ k) +
          ch.noiseVar k) := rfl

/-- Linearized equivalence for Type-I CU SINR constraint $\gamma_k^{\mathrm{I}} \ge \Gamma_k$. -/
theorem sinrTypeI_ge_iff {M N K Q L : ℕ} {ch : IrsIsacChannel M N K Q L} {k : Fin K}
    (hnoise : 0 < ch.noiseVar k) (hgamma : 0 < ch.sinrThresh k)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (w : Fin K → Fin M → ℂ) :
    ch.sinrThresh k ≤ sinrTypeI ch Φ w k ↔
      0 ≤ (1 / ch.sinrThresh k) *
          quadFormRe (Matrix.vecMulVec (w k) (star (w k))) (effectiveCuChannel ch Φ k) -
        ∑ j ∈ Finset.univ.erase k,
          quadFormRe (Matrix.vecMulVec (w j) (star (w j))) (effectiveCuChannel ch Φ k) -
        ch.noiseVar k := by
  rw [sinrTypeI_def]
  set sig := quadFormRe (Matrix.vecMulVec (w k) (star (w k))) (effectiveCuChannel ch Φ k)
  set interf := ∑ j ∈ Finset.univ.erase k,
    quadFormRe (Matrix.vecMulVec (w j) (star (w j))) (effectiveCuChannel ch Φ k)
  have hinterf : 0 ≤ interf := by
    simp only [interf, quadFormRe_vecMulVec]
    exact Finset.sum_nonneg fun j _ ↦ Complex.normSq_nonneg _
  have hden : 0 < interf + ch.noiseVar k := add_pos_of_nonneg_of_pos hinterf hnoise
  rw [le_div_iff₀ hden]
  constructor
  · intro h
    have hmul : (interf + ch.noiseVar k) * ch.sinrThresh k ≤ sig := by linarith
    have hdiv := (le_div_iff₀ hgamma).mpr hmul
    rw [one_div, inv_mul_eq_div]
    linarith
  · intro h
    rw [one_div, inv_mul_eq_div] at h
    have hdiv : interf + ch.noiseVar k ≤ sig / ch.sinrThresh k := by linarith
    have hmul := (le_div_iff₀ hgamma).mp hdiv
    linarith

/-- Type-II CU SINR $\gamma_k^{\mathrm{II}}$, where dedicated sensing covariance $\boldsymbol{R}_0$
acts as uncancelled interference:
$\gamma_k^{\mathrm{II}} = \frac{|\boldsymbol{h}_{\mathrm{CU},k}^H \boldsymbol{w}_k|^2}
{\sum_{j \ne k} |\boldsymbol{h}_{\mathrm{CU},k}^H \boldsymbol{w}_j|^2 +
\mathrm{Re}(\boldsymbol{h}_{\mathrm{CU},k}^H \boldsymbol{R}_0 \boldsymbol{h}_{\mathrm{CU},k}) +
\sigma_k^2}$. -/
noncomputable def sinrTypeII {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (w : Fin K → Fin M → ℂ)
    (R0 : Matrix (Fin M) (Fin M) ℂ) (k : Fin K) : ℝ :=
  quadFormRe (Matrix.vecMulVec (w k) (star (w k))) (effectiveCuChannel ch Φ k) /
    (∑ j ∈ Finset.univ.erase k,
      quadFormRe (Matrix.vecMulVec (w j) (star (w j))) (effectiveCuChannel ch Φ k) +
      quadFormRe R0 (effectiveCuChannel ch Φ k) + ch.noiseVar k)

lemma sinrTypeII_def {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (w : Fin K → Fin M → ℂ)
    (R0 : Matrix (Fin M) (Fin M) ℂ) (k : Fin K) :
    sinrTypeII ch Φ w R0 k =
      quadFormRe (Matrix.vecMulVec (w k) (star (w k))) (effectiveCuChannel ch Φ k) /
        (∑ j ∈ Finset.univ.erase k,
          quadFormRe (Matrix.vecMulVec (w j) (star (w j))) (effectiveCuChannel ch Φ k) +
          quadFormRe R0 (effectiveCuChannel ch Φ k) + ch.noiseVar k) := rfl

/-- When dedicated sensing covariance is zero, Type-II SINR coincides with Type-I SINR. -/
@[simp]
theorem sinrTypeII_zero_sensingCov {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (w : Fin K → Fin M → ℂ) (k : Fin K) :
    sinrTypeII ch Φ w 0 k = sinrTypeI ch Φ w k := by
  simp [sinrTypeII_def, sinrTypeI_def]

/-- Linearized equivalence for Type-II CU SINR constraint $\gamma_k^{\mathrm{II}} \ge \Gamma_k$. -/
theorem sinrTypeII_ge_iff {M N K Q L : ℕ} {ch : IrsIsacChannel M N K Q L}
    {R0 : Matrix (Fin M) (Fin M) ℂ} (hR0 : R0.PosSemidef) {k : Fin K}
    (hnoise : 0 < ch.noiseVar k) (hgamma : 0 < ch.sinrThresh k)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (w : Fin K → Fin M → ℂ) :
    ch.sinrThresh k ≤ sinrTypeII ch Φ w R0 k ↔
      0 ≤ (1 / ch.sinrThresh k) *
          quadFormRe (Matrix.vecMulVec (w k) (star (w k))) (effectiveCuChannel ch Φ k) -
        ∑ j ∈ Finset.univ.erase k,
          quadFormRe (Matrix.vecMulVec (w j) (star (w j))) (effectiveCuChannel ch Φ k) -
        quadFormRe R0 (effectiveCuChannel ch Φ k) - ch.noiseVar k := by
  rw [sinrTypeII_def]
  set sig := quadFormRe (Matrix.vecMulVec (w k) (star (w k))) (effectiveCuChannel ch Φ k)
  set interf := ∑ j ∈ Finset.univ.erase k,
    quadFormRe (Matrix.vecMulVec (w j) (star (w j))) (effectiveCuChannel ch Φ k)
  set sens := quadFormRe R0 (effectiveCuChannel ch Φ k)
  have hinterf : 0 ≤ interf := by
    simp only [interf, quadFormRe_vecMulVec]
    exact Finset.sum_nonneg fun j _ ↦ Complex.normSq_nonneg _
  have hsens : 0 ≤ sens := quadFormRe_posSemidef_nonneg hR0 _
  have hden : 0 < interf + sens + ch.noiseVar k := by linarith
  rw [le_div_iff₀ hden]
  constructor
  · intro h
    have hdiv := (le_div_iff₀ hgamma).mpr
      (by linarith : (interf + sens + ch.noiseVar k) * ch.sinrThresh k ≤ sig)
    rw [one_div, inv_mul_eq_div]
    linarith
  · intro h
    rw [one_div, inv_mul_eq_div] at h
    have hmul := (le_div_iff₀ hgamma).mp
      (by linarith : interf + sens + ch.noiseVar k ≤ sig / ch.sinrThresh k)
    linarith

/-- For any positive-semidefinite sensing covariance $\boldsymbol{R}_0 \succeq \boldsymbol{0}$,
Type-II CU SINR never exceeds Type-I CU SINR: $\gamma_k^{\mathrm{II}} \le \gamma_k^{\mathrm{I}}$. -/
theorem sinrTypeII_le_sinrTypeI {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    {k : Fin K} (hnoise : 0 < ch.noiseVar k) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (w : Fin K → Fin M → ℂ) {R0 : Matrix (Fin M) (Fin M) ℂ} (hR0 : R0.PosSemidef) :
    sinrTypeII ch Φ w R0 k ≤ sinrTypeI ch Φ w k := by
  rw [sinrTypeII_def, sinrTypeI_def]
  have hnum : 0 ≤ quadFormRe (Matrix.vecMulVec (w k) (star (w k))) (effectiveCuChannel ch Φ k) := by
    rw [quadFormRe_vecMulVec]
    exact Complex.normSq_nonneg _
  have hinterf : 0 ≤ ∑ j ∈ Finset.univ.erase k,
      quadFormRe (Matrix.vecMulVec (w j) (star (w j))) (effectiveCuChannel ch Φ k) := by
    simp only [quadFormRe_vecMulVec]
    exact Finset.sum_nonneg fun j _ ↦ Complex.normSq_nonneg _
  have hsens : 0 ≤ quadFormRe R0 (effectiveCuChannel ch Φ k) :=
    quadFormRe_posSemidef_nonneg hR0 _
  have hden1 : 0 < ∑ j ∈ Finset.univ.erase k,
      quadFormRe (Matrix.vecMulVec (w j) (star (w j))) (effectiveCuChannel ch Φ k) +
      ch.noiseVar k := add_pos_of_nonneg_of_pos hinterf hnoise
  exact div_le_div_of_nonneg_left hnum hden1 (by linarith)

/-- Target sensing beampattern gain $\rho(\theta_l) =
\mathrm{Re}(\boldsymbol{h}_{\mathrm{target},l}^H \boldsymbol{R}
\boldsymbol{h}_{\mathrm{target},l})$. -/
noncomputable def beampatternGain {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (R0 : Matrix (Fin M) (Fin M) ℂ)
    (w : Fin K → Fin M → ℂ) (l : Fin L) : ℝ :=
  quadFormRe (totalCov R0 w) (effectiveTargetChannel ch Φ l)

lemma beampatternGain_def {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (R0 : Matrix (Fin M) (Fin M) ℂ)
    (w : Fin K → Fin M → ℂ) (l : Fin L) :
    beampatternGain ch Φ R0 w l =
      quadFormRe (totalCov R0 w) (effectiveTargetChannel ch Φ l) := rfl

/-- Without IRS reflection ($\boldsymbol{\Phi} = \boldsymbol{0}$), target sensing beampattern gain
is identically zero due to direct-link blockage. -/
@[simp]
theorem beampatternGain_zero_phaseMatrix {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (R0 : Matrix (Fin M) (Fin M) ℂ) (w : Fin K → Fin M → ℂ) (l : Fin L) :
    beampatternGain ch 0 R0 w l = 0 := by
  simp [beampatternGain_def]

/-- Minimum target sensing beampattern gain $\min_{l \in \mathcal{L}} \rho(\theta_l)$ over all
$L > 0$ targets. -/
noncomputable def minBeampatternGain {M N K Q L : ℕ} (hL : 0 < L)
    (ch : IrsIsacChannel M N K Q L) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (R0 : Matrix (Fin M) (Fin M) ℂ) (w : Fin K → Fin M → ℂ) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hL⟩, Finset.mem_univ _⟩ (fun l ↦ beampatternGain ch Φ R0 w l)

lemma minBeampatternGain_def {M N K Q L : ℕ} (hL : 0 < L)
    (ch : IrsIsacChannel M N K Q L) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (R0 : Matrix (Fin M) (Fin M) ℂ) (w : Fin K → Fin M → ℂ) :
    minBeampatternGain hL ch Φ R0 w =
      Finset.univ.inf' ⟨⟨0, hL⟩, Finset.mem_univ _⟩ (fun l ↦ beampatternGain ch Φ R0 w l) := rfl

/-- Without IRS reflection ($\boldsymbol{\Phi} = \boldsymbol{0}$), the minimum target sensing
beampattern gain is identically zero for every BS transmission design. -/
@[simp]
theorem minBeampatternGain_zero_phaseMatrix {M N K Q L : ℕ} (hL : 0 < L)
    (ch : IrsIsacChannel M N K Q L) (R0 : Matrix (Fin M) (Fin M) ℂ)
    (w : Fin K → Fin M → ℂ) :
    minBeampatternGain hL ch 0 R0 w = 0 := by
  simp only [minBeampatternGain_def, beampatternGain_zero_phaseMatrix]
  exact Finset.inf'_const ⟨⟨0, hL⟩, Finset.mem_univ _⟩ 0

/-- Exact characterization of lower bounds on `minBeampatternGain`. -/
@[simp]
theorem le_minBeampatternGain_iff {M N K Q L : ℕ} (hL : 0 < L)
    (ch : IrsIsacChannel M N K Q L) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (R0 : Matrix (Fin M) (Fin M) ℂ) (w : Fin K → Fin M → ℂ) (t : ℝ) :
    t ≤ minBeampatternGain hL ch Φ R0 w ↔ ∀ l : Fin L, t ≤ beampatternGain ch Φ R0 w l := by
  rw [minBeampatternGain_def, @Finset.le_inf'_iff _ _ _ _ ⟨⟨0, hL⟩, Finset.mem_univ _⟩]
  simp

/-- Target cross-correlation coefficient
$P(\theta_l, \theta_i) = \boldsymbol{h}_{\mathrm{target},l}^H \boldsymbol{R}
\boldsymbol{h}_{\mathrm{target},i}$. -/
noncomputable def crossCorrCoeff {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (R0 : Matrix (Fin M) (Fin M) ℂ)
    (w : Fin K → Fin M → ℂ) (l i : Fin L) : ℂ :=
  bilinearForm (totalCov R0 w) (effectiveTargetChannel ch Φ l) (effectiveTargetChannel ch Φ i)

lemma crossCorrCoeff_def {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (R0 : Matrix (Fin M) (Fin M) ℂ)
    (w : Fin K → Fin M → ℂ) (l i : Fin L) :
    crossCorrCoeff ch Φ R0 w l i =
      bilinearForm (totalCov R0 w)
        (effectiveTargetChannel ch Φ l) (effectiveTargetChannel ch Φ i) := rfl

/-- Conjugate symmetry $P(\theta_i, \theta_l) = \overline{P(\theta_l, \theta_i)}$ when
$\boldsymbol{R}_0$ is Hermitian. -/
theorem crossCorrCoeff_symm {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (Φ : Matrix (Fin N) (Fin N) ℂ) {R0 : Matrix (Fin M) (Fin M) ℂ} (hR0 : R0.IsHermitian)
    (w : Fin K → Fin M → ℂ) (l i : Fin L) :
    crossCorrCoeff ch Φ R0 w i l = star (crossCorrCoeff ch Φ R0 w l i) := by
  simpa [crossCorrCoeff_def, bilinearForm_def] using
    ((isHermitian_totalCov hR0 w).star_dotProduct_mulVec_comm
      (effectiveTargetChannel ch Φ l) (effectiveTargetChannel ch Φ i)).symm

/-- Upper-triangular complex cross-correlation pattern sum
$P^{\mathrm{cross}} = \frac{2}{L(L-1)} \sum_{l < i} P(\theta_l, \theta_i)$. -/
noncomputable def crossCorrComplex {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (R0 : Matrix (Fin M) (Fin M) ℂ)
    (w : Fin K → Fin M → ℂ) : ℂ :=
  (2 : ℂ) / ((L : ℂ) * ((L : ℂ) - 1)) *
    ∑ l : Fin L, ∑ i ∈ Finset.univ.filter (fun i : Fin L ↦ l < i),
      crossCorrCoeff ch Φ R0 w l i

lemma crossCorrComplex_def {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (R0 : Matrix (Fin M) (Fin M) ℂ)
    (w : Fin K → Fin M → ℂ) :
    crossCorrComplex ch Φ R0 w =
      (2 : ℂ) / ((L : ℂ) * ((L : ℂ) - 1)) *
        ∑ l : Fin L, ∑ i ∈ Finset.univ.filter (fun i : Fin L ↦ l < i),
          crossCorrCoeff ch Φ R0 w l i := rfl

/-- Real part $\mathrm{Re}(P^{\mathrm{cross}}) = \frac{2}{L(L-1)} \sum_{l < i}
\mathrm{Re}(P(\theta_l, \theta_i))$ of the upper-triangular cross-correlation pattern sum. -/
noncomputable def crossCorrRe {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (R0 : Matrix (Fin M) (Fin M) ℂ)
    (w : Fin K → Fin M → ℂ) : ℝ :=
  (crossCorrComplex ch Φ R0 w).re

lemma crossCorrRe_def {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (R0 : Matrix (Fin M) (Fin M) ℂ)
    (w : Fin K → Fin M → ℂ) :
    crossCorrRe ch Φ R0 w = (crossCorrComplex ch Φ R0 w).re := rfl

/-- Mean-squared cross-correlation pattern $\frac{2}{L(L-1)} \sum_{l < i}
|P(\theta_l, \theta_i)|^2$. -/
noncomputable def meanSqCrossCorr {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (R0 : Matrix (Fin M) (Fin M) ℂ)
    (w : Fin K → Fin M → ℂ) : ℝ :=
  (2 : ℝ) / ((L : ℝ) * ((L : ℝ) - 1)) *
    ∑ l : Fin L, ∑ i ∈ Finset.univ.filter (fun i : Fin L ↦ l < i),
      Complex.normSq (crossCorrCoeff ch Φ R0 w l i)

lemma meanSqCrossCorr_def {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (R0 : Matrix (Fin M) (Fin M) ℂ)
    (w : Fin K → Fin M → ℂ) :
    meanSqCrossCorr ch Φ R0 w =
      (2 : ℝ) / ((L : ℝ) * ((L : ℝ) - 1)) *
        ∑ l : Fin L, ∑ i ∈ Finset.univ.filter (fun i : Fin L ↦ l < i),
          Complex.normSq (crossCorrCoeff ch Φ R0 w l i) := rfl

/-- Symmetrized off-diagonal sum identity:
$\mathrm{Re}(P^{\mathrm{cross}}) = \frac{1}{L(L-1)} \mathrm{Re}\!\left(\sum_{l \ne i}
P(\theta_l, \theta_i)\right)$ when $\boldsymbol{R}_0$ is Hermitian. -/
theorem crossCorrRe_eq_sum_offDiag {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (Φ : Matrix (Fin N) (Fin N) ℂ) {R0 : Matrix (Fin M) (Fin M) ℂ} (hR0 : R0.IsHermitian)
    (w : Fin K → Fin M → ℂ) :
    crossCorrRe ch Φ R0 w =
      (1 : ℝ) / ((L : ℝ) * ((L : ℝ) - 1)) *
        (∑ l : Fin L, ∑ i ∈ Finset.univ.erase l, crossCorrCoeff ch Φ R0 w l i).re := by
  have hcoeff : (2 : ℂ) / ((L : ℂ) * ((L : ℂ) - 1)) =
      (((2 : ℝ) / ((L : ℝ) * ((L : ℝ) - 1)) : ℝ) : ℂ) := by push_cast; rfl
  rw [crossCorrRe_def, crossCorrComplex_def, hcoeff, Complex.re_ofReal_mul]
  have hpair : ∑ l : Fin L, ∑ i ∈ Finset.univ.erase l, (crossCorrCoeff ch Φ R0 w l i).re =
      2 * ∑ l : Fin L, ∑ i ∈ Finset.univ.filter (fun i : Fin L ↦ l < i),
        (crossCorrCoeff ch Φ R0 w l i).re := by
    have hsplit : ∀ l : Fin L,
        ∑ i ∈ Finset.univ.erase l, (crossCorrCoeff ch Φ R0 w l i).re =
          (∑ i ∈ Finset.univ.filter (fun i : Fin L ↦ l < i),
            (crossCorrCoeff ch Φ R0 w l i).re) +
          (∑ i ∈ Finset.univ.filter (fun i : Fin L ↦ i < l),
            (crossCorrCoeff ch Φ R0 w l i).re) := by
      intro l
      have hdisj : Disjoint (Finset.univ.filter (fun i : Fin L ↦ l < i))
          (Finset.univ.filter (fun i : Fin L ↦ i < l)) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
      have hunion : Finset.univ.filter (fun i : Fin L ↦ l < i) ∪
          Finset.univ.filter (fun i : Fin L ↦ i < l) = Finset.univ.erase l := by
        ext i
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, and_true,
          Finset.mem_erase]
        rw [or_comm]
        exact @lt_or_lt_iff_ne (Fin L) _ i l
      rw [← hunion, Finset.sum_union hdisj]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hswap : (∑ l : Fin L, ∑ i ∈ Finset.univ.filter (fun i : Fin L ↦ i < l),
          (crossCorrCoeff ch Φ R0 w l i).re) =
        ∑ l : Fin L, ∑ i ∈ Finset.univ.filter (fun i : Fin L ↦ l < i),
          (crossCorrCoeff ch Φ R0 w l i).re := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with hli
      · rw [crossCorrCoeff_symm ch Φ hR0 w l i, Complex.star_def, Complex.conj_re]
      · rfl
    rw [hswap, two_mul]
  have hre_sum : (∑ l : Fin L, ∑ i ∈ Finset.univ.erase l, crossCorrCoeff ch Φ R0 w l i).re =
      ∑ l : Fin L, ∑ i ∈ Finset.univ.erase l, (crossCorrCoeff ch Φ R0 w l i).re := by
    simp [Complex.re_sum]
  have hre_lt : (∑ l : Fin L, ∑ i ∈ Finset.univ.filter (fun i : Fin L ↦ l < i),
        crossCorrCoeff ch Φ R0 w l i).re =
      ∑ l : Fin L, ∑ i ∈ Finset.univ.filter (fun i : Fin L ↦ l < i),
        (crossCorrCoeff ch Φ R0 w l i).re := by
    simp [Complex.re_sum]
  rw [hre_sum, hre_lt, hpair]
  ring

/-- Clutter interference power $P_q^{\mathrm{clutter}} =
\mathrm{Re}(\boldsymbol{g}_{\mathrm{clutter},q}^H \boldsymbol{R}
\boldsymbol{g}_{\mathrm{clutter},q})$. -/
noncomputable def clutterPower {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (R0 : Matrix (Fin M) (Fin M) ℂ)
    (w : Fin K → Fin M → ℂ) (q : Fin Q) : ℝ :=
  quadFormRe (totalCov R0 w) (effectiveClutterChannel ch Φ q)

lemma clutterPower_def {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (R0 : Matrix (Fin M) (Fin M) ℂ)
    (w : Fin K → Fin M → ℂ) (q : Fin Q) :
    clutterPower ch Φ R0 w q =
      quadFormRe (totalCov R0 w) (effectiveClutterChannel ch Φ q) := rfl

/-! ### Optimization Problems `(P1)` and `(P2)` & Dominance -/

/-- Feasibility predicate for joint BS beamforming, sensing covariance, and IRS phase design with
Type-I CUs. -/
def FeasibleTypeI {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (w : Fin K → Fin M → ℂ) (R0 : Matrix (Fin M) (Fin M) ℂ) (φ : Fin N → ℝ) : Prop :=
  R0.PosSemidef ∧
  transmitPower R0 w ≤ ch.maxPower ∧
  (∀ k : Fin K, ch.sinrThresh k ≤ sinrTypeI ch (phaseMatrix φ) w k) ∧
  (∀ q : Fin Q, clutterPower ch (phaseMatrix φ) R0 w q ≤ ch.clutterThresh q) ∧
  crossCorrRe ch (phaseMatrix φ) R0 w ≤ ch.crossThresh

lemma FeasibleTypeI_def {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (w : Fin K → Fin M → ℂ) (R0 : Matrix (Fin M) (Fin M) ℂ) (φ : Fin N → ℝ) :
    FeasibleTypeI ch w R0 φ =
      (R0.PosSemidef ∧
      transmitPower R0 w ≤ ch.maxPower ∧
      (∀ k : Fin K, ch.sinrThresh k ≤ sinrTypeI ch (phaseMatrix φ) w k) ∧
      (∀ q : Fin Q, clutterPower ch (phaseMatrix φ) R0 w q ≤ ch.clutterThresh q) ∧
      crossCorrRe ch (phaseMatrix φ) R0 w ≤ ch.crossThresh) := rfl

@[simp, grind =]
theorem FeasibleTypeI_iff {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (w : Fin K → Fin M → ℂ) (R0 : Matrix (Fin M) (Fin M) ℂ) (φ : Fin N → ℝ) :
    FeasibleTypeI ch w R0 φ ↔
      R0.PosSemidef ∧
      transmitPower R0 w ≤ ch.maxPower ∧
      (∀ k : Fin K, ch.sinrThresh k ≤ sinrTypeI ch (phaseMatrix φ) w k) ∧
      (∀ q : Fin Q, clutterPower ch (phaseMatrix φ) R0 w q ≤ ch.clutterThresh q) ∧
      crossCorrRe ch (phaseMatrix φ) R0 w ≤ ch.crossThresh := Iff.rfl

/-- Feasibility predicate for joint BS beamforming, sensing covariance, and IRS phase design with
Type-II CUs. -/
def FeasibleTypeII {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (w : Fin K → Fin M → ℂ) (R0 : Matrix (Fin M) (Fin M) ℂ) (φ : Fin N → ℝ) : Prop :=
  R0.PosSemidef ∧
  transmitPower R0 w ≤ ch.maxPower ∧
  (∀ k : Fin K, ch.sinrThresh k ≤ sinrTypeII ch (phaseMatrix φ) w R0 k) ∧
  (∀ q : Fin Q, clutterPower ch (phaseMatrix φ) R0 w q ≤ ch.clutterThresh q) ∧
  crossCorrRe ch (phaseMatrix φ) R0 w ≤ ch.crossThresh

lemma FeasibleTypeII_def {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (w : Fin K → Fin M → ℂ) (R0 : Matrix (Fin M) (Fin M) ℂ) (φ : Fin N → ℝ) :
    FeasibleTypeII ch w R0 φ =
      (R0.PosSemidef ∧
      transmitPower R0 w ≤ ch.maxPower ∧
      (∀ k : Fin K, ch.sinrThresh k ≤ sinrTypeII ch (phaseMatrix φ) w R0 k) ∧
      (∀ q : Fin Q, clutterPower ch (phaseMatrix φ) R0 w q ≤ ch.clutterThresh q) ∧
      crossCorrRe ch (phaseMatrix φ) R0 w ≤ ch.crossThresh) := rfl

@[simp, grind =]
theorem FeasibleTypeII_iff {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (w : Fin K → Fin M → ℂ) (R0 : Matrix (Fin M) (Fin M) ℂ) (φ : Fin N → ℝ) :
    FeasibleTypeII ch w R0 φ ↔
      R0.PosSemidef ∧
      transmitPower R0 w ≤ ch.maxPower ∧
      (∀ k : Fin K, ch.sinrThresh k ≤ sinrTypeII ch (phaseMatrix φ) w R0 k) ∧
      (∀ q : Fin Q, clutterPower ch (phaseMatrix φ) R0 w q ≤ ch.clutterThresh q) ∧
      crossCorrRe ch (phaseMatrix φ) R0 w ≤ ch.crossThresh := Iff.rfl

/-- Feasibility predicate for Type-I CUs under the mean-squared cross-correlation constraint. -/
def FeasibleTypeIMeanSq {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (w : Fin K → Fin M → ℂ) (R0 : Matrix (Fin M) (Fin M) ℂ) (φ : Fin N → ℝ) : Prop :=
  R0.PosSemidef ∧
  transmitPower R0 w ≤ ch.maxPower ∧
  (∀ k : Fin K, ch.sinrThresh k ≤ sinrTypeI ch (phaseMatrix φ) w k) ∧
  (∀ q : Fin Q, clutterPower ch (phaseMatrix φ) R0 w q ≤ ch.clutterThresh q) ∧
  meanSqCrossCorr ch (phaseMatrix φ) R0 w ≤ ch.crossThresh

@[simp, grind =]
theorem FeasibleTypeIMeanSq_iff {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (w : Fin K → Fin M → ℂ) (R0 : Matrix (Fin M) (Fin M) ℂ) (φ : Fin N → ℝ) :
    FeasibleTypeIMeanSq ch w R0 φ ↔
      R0.PosSemidef ∧
      transmitPower R0 w ≤ ch.maxPower ∧
      (∀ k : Fin K, ch.sinrThresh k ≤ sinrTypeI ch (phaseMatrix φ) w k) ∧
      (∀ q : Fin Q, clutterPower ch (phaseMatrix φ) R0 w q ≤ ch.clutterThresh q) ∧
      meanSqCrossCorr ch (phaseMatrix φ) R0 w ≤ ch.crossThresh := Iff.rfl

/-- Feasibility predicate for Type-II CUs under the mean-squared cross-correlation constraint. -/
def FeasibleTypeIIMeanSq {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (w : Fin K → Fin M → ℂ) (R0 : Matrix (Fin M) (Fin M) ℂ) (φ : Fin N → ℝ) : Prop :=
  R0.PosSemidef ∧
  transmitPower R0 w ≤ ch.maxPower ∧
  (∀ k : Fin K, ch.sinrThresh k ≤ sinrTypeII ch (phaseMatrix φ) w R0 k) ∧
  (∀ q : Fin Q, clutterPower ch (phaseMatrix φ) R0 w q ≤ ch.clutterThresh q) ∧
  meanSqCrossCorr ch (phaseMatrix φ) R0 w ≤ ch.crossThresh

@[simp, grind =]
theorem FeasibleTypeIIMeanSq_iff {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (w : Fin K → Fin M → ℂ) (R0 : Matrix (Fin M) (Fin M) ℂ) (φ : Fin N → ℝ) :
    FeasibleTypeIIMeanSq ch w R0 φ ↔
      R0.PosSemidef ∧
      transmitPower R0 w ≤ ch.maxPower ∧
      (∀ k : Fin K, ch.sinrThresh k ≤ sinrTypeII ch (phaseMatrix φ) w R0 k) ∧
      (∀ q : Fin Q, clutterPower ch (phaseMatrix φ) R0 w q ≤ ch.clutterThresh q) ∧
      meanSqCrossCorr ch (phaseMatrix φ) R0 w ≤ ch.crossThresh := Iff.rfl

/-- Every feasible design for Type-II CUs is feasible for Type-I CUs. -/
theorem feasibleTypeI_of_feasibleTypeII {M N K Q L : ℕ} {ch : IrsIsacChannel M N K Q L}
    (hnoise : ∀ k : Fin K, 0 < ch.noiseVar k)
    {w : Fin K → Fin M → ℂ} {R0 : Matrix (Fin M) (Fin M) ℂ} {φ : Fin N → ℝ}
    (h : FeasibleTypeII ch w R0 φ) : FeasibleTypeI ch w R0 φ := by
  rcases h with ⟨hR0, hpow, hsinr, hclut, hcross⟩
  exact ⟨hR0, hpow, fun k ↦ (hsinr k).trans (sinrTypeII_le_sinrTypeI ch (hnoise k) _ w hR0),
    hclut, hcross⟩

/-- Every feasible design for Type-II CUs under mean-squared cross-correlation is feasible for
Type-I CUs under mean-squared cross-correlation. -/
theorem feasibleTypeIMeanSq_of_feasibleTypeIIMeanSq {M N K Q L : ℕ} {ch : IrsIsacChannel M N K Q L}
    (hnoise : ∀ k : Fin K, 0 < ch.noiseVar k)
    {w : Fin K → Fin M → ℂ} {R0 : Matrix (Fin M) (Fin M) ℂ} {φ : Fin N → ℝ}
    (h : FeasibleTypeIIMeanSq ch w R0 φ) : FeasibleTypeIMeanSq ch w R0 φ := by
  rcases h with ⟨hR0, hpow, hsinr, hclut, hcross⟩
  exact ⟨hR0, hpow, fun k ↦ (hsinr k).trans (sinrTypeII_le_sinrTypeI ch (hnoise k) _ w hR0),
    hclut, hcross⟩

/-- Trace Cauchy–Schwarz bound for positive-semidefinite matrices:
$\mathrm{Re}(\boldsymbol{x}^H \boldsymbol{R} \boldsymbol{x}) \le
\mathrm{Re}(\mathrm{tr}(\boldsymbol{R})) \|\boldsymbol{x}\|^2$. -/
theorem quadFormRe_le_trace_mul_normSq {M : ℕ} {R : Matrix (Fin M) (Fin M) ℂ}
    (hR : R.PosSemidef) (x : Fin M → ℂ) :
    quadFormRe R x ≤ R.trace.re * (star x ⬝ᵥ x).re := by
  obtain ⟨A, rfl⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hR
  have hA : Aᴴ * A = Aᴴ * 1 * A := by simp
  conv_lhs => rw [hA, quadFormRe_conjTranspose_mul_mul]
  have hq : quadFormRe (1 : Matrix (Fin M) (Fin M) ℂ) (A *ᵥ x) =
      ∑ i : Fin M, ‖(A *ᵥ x) i‖ ^ 2 := by
    simp only [quadFormRe_def, quadForm_def, Matrix.one_mulVec, dotProduct, Pi.star_apply,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← starRingEnd_apply, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hq]
  have hcs : ∀ i : Fin M, ‖(A *ᵥ x) i‖ ^ 2 ≤
      (∑ j : Fin M, ‖A i j‖ ^ 2) * (∑ j : Fin M, ‖x j‖ ^ 2) := by
    intro i
    simp only [Matrix.mulVec, dotProduct]
    calc ‖∑ j : Fin M, A i j * x j‖ ^ 2
        ≤ (∑ j : Fin M, ‖A i j * x j‖) ^ 2 := by gcongr; exact norm_sum_le _ _
      _ = (∑ j : Fin M, ‖A i j‖ * ‖x j‖) ^ 2 := by simp only [norm_mul]
      _ ≤ (∑ j : Fin M, ‖A i j‖ ^ 2) * (∑ j : Fin M, ‖x j‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖A i j‖) (fun j ↦ ‖x j‖)
  have htr : (Aᴴ * A).trace.re = ∑ i : Fin M, ∑ j : Fin M, ‖A i j‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← starRingEnd_apply, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hx : (star x ⬝ᵥ x).re = ∑ j : Fin M, ‖x j‖ ^ 2 := by
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← starRingEnd_apply, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [htr, hx, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ ↦ hcs i

/-- Universal upper bound on the target beampattern gain $\rho(\theta_l)$ under any unit-modulus
IRS phase vector $\boldsymbol{\phi}$ and transmit covariance $\boldsymbol{R} \succeq \boldsymbol{0}$
satisfying the BS power budget $\mathrm{Re}(\mathrm{tr}(\boldsymbol{R})) \le P_0$. -/
theorem quadFormRe_effectiveTargetChannel_le {M N K Q L : ℕ}
    (ch : IrsIsacChannel M N K Q L) (hP0 : 0 ≤ ch.maxPower) (φ : Fin N → ℝ)
    {R : Matrix (Fin M) (Fin M) ℂ} (hR : R.PosSemidef)
    (htr : R.trace.re ≤ ch.maxPower) (l : Fin L) :
    quadFormRe R (effectiveTargetChannel ch (phaseMatrix φ) l) ≤
      ch.maxPower * ((∑ n : Fin N, ∑ m : Fin M, ‖ch.bsToIrs n m‖ ^ 2) * (N : ℝ)) := by
  have h1 := quadFormRe_le_trace_mul_normSq hR (effectiveTargetChannel ch (phaseMatrix φ) l)
  have h2 : (star (effectiveTargetChannel ch (phaseMatrix φ) l) ⬝ᵥ
      effectiveTargetChannel ch (phaseMatrix φ) l).re ≤
      (∑ n : Fin N, ∑ m : Fin M, ‖ch.bsToIrs n m‖ ^ 2) * (N : ℝ) := by
    set u : Fin N → ℂ := (phaseMatrix φ)ᴴ *ᵥ steeringVec ch l
    have hu_norm : ∀ n : Fin N, ‖u n‖ = 1 := by
      intro n
      have hneg : -((φ n : ℂ) * Complex.I) = (((-φ n : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      dsimp only [u]
      rw [conjTranspose_phaseMatrix, Matrix.mulVec_diagonal, hneg, norm_mul,
        Complex.norm_exp_ofReal_mul_I, norm_steeringVec_apply, mul_one]
    have hvec : effectiveTargetChannel ch (phaseMatrix φ) l = ch.bsToIrsᴴ *ᵥ u := by
      rw [effectiveTargetChannel_def, Matrix.mulVec_mulVec]
    rw [hvec]
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    have hcomp : ∀ m : Fin M,
        (star ((ch.bsToIrsᴴ *ᵥ u) m) * (ch.bsToIrsᴴ *ᵥ u) m).re ≤
          (∑ n : Fin N, ‖ch.bsToIrs n m‖ ^ 2) * (N : ℝ) := by
      intro m
      rw [← starRingEnd_apply, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
      calc ‖∑ n : Fin N, star (ch.bsToIrs n m) * u n‖ ^ 2
          ≤ (∑ n : Fin N, ‖star (ch.bsToIrs n m) * u n‖) ^ 2 := by gcongr; exact norm_sum_le _ _
        _ = (∑ n : Fin N, ‖ch.bsToIrs n m‖ * 1) ^ 2 := by simp_rw [norm_mul, norm_star, hu_norm]
        _ ≤ (∑ n : Fin N, ‖ch.bsToIrs n m‖ ^ 2) * (∑ _n : Fin N, (1 : ℝ) ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun n ↦ ‖ch.bsToIrs n m‖) (fun _ ↦ 1)
        _ = (∑ n : Fin N, ‖ch.bsToIrs n m‖ ^ 2) * (N : ℝ) := by simp
    calc ∑ m : Fin M, (star ((ch.bsToIrsᴴ *ᵥ u) m) * (ch.bsToIrsᴴ *ᵥ u) m).re
        ≤ ∑ m : Fin M, (∑ n : Fin N, ‖ch.bsToIrs n m‖ ^ 2) * (N : ℝ) :=
          Finset.sum_le_sum fun m _ ↦ hcomp m
      _ = (∑ n : Fin N, ∑ m : Fin M, ‖ch.bsToIrs n m‖ ^ 2) * (N : ℝ) := by
          rw [← Finset.sum_mul, Finset.sum_comm]
  have hnorm_nonneg : 0 ≤ (star (effectiveTargetChannel ch (phaseMatrix φ) l) ⬝ᵥ
      effectiveTargetChannel ch (phaseMatrix φ) l).re := by
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_nonneg fun m _ ↦ ?_
    rw [← starRingEnd_apply, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    positivity
  exact h1.trans (mul_le_mul htr h2 hnorm_nonneg hP0)

/-- The set of achievable minimum sensing beampattern gains for Type-I CUs is bounded above. -/
theorem bddAbove_objTypeI {M N K Q L : ℕ} (hL : 0 < L) (ch : IrsIsacChannel M N K Q L)
    (hP0 : 0 ≤ ch.maxPower) :
    BddAbove {v : ℝ | ∃ w R0 φ,
      FeasibleTypeI ch w R0 φ ∧ v = minBeampatternGain hL ch (phaseMatrix φ) R0 w} := by
  refine ⟨ch.maxPower * ((∑ n : Fin N, ∑ m : Fin M, ‖ch.bsToIrs n m‖ ^ 2) * (N : ℝ)), ?_⟩
  rintro v ⟨w, R0, φ, ⟨hR0, hpow, _⟩, rfl⟩
  have htr : (totalCov R0 w).trace.re ≤ ch.maxPower := by rwa [← transmitPower_eq_trace_totalCov]
  have hl0 := quadFormRe_effectiveTargetChannel_le ch hP0 φ
    (posSemidef_totalCov hR0 w) htr ⟨0, hL⟩
  rw [← beampatternGain_def] at hl0
  rw [minBeampatternGain_def, @Finset.inf'_le_iff _ _ _ _ ⟨⟨0, hL⟩, Finset.mem_univ _⟩]
  exact ⟨⟨0, hL⟩, Finset.mem_univ _, hl0⟩

/-- The set of achievable minimum sensing beampattern gains for Type-II CUs is bounded above. -/
theorem bddAbove_objTypeII {M N K Q L : ℕ} (hL : 0 < L) (ch : IrsIsacChannel M N K Q L)
    (hP0 : 0 ≤ ch.maxPower) (hnoise : ∀ k : Fin K, 0 < ch.noiseVar k) :
    BddAbove {v : ℝ | ∃ w R0 φ,
      FeasibleTypeII ch w R0 φ ∧ v = minBeampatternGain hL ch (phaseMatrix φ) R0 w} := by
  obtain ⟨B, hB⟩ := bddAbove_objTypeI hL ch hP0
  refine ⟨B, fun v ⟨w, R0, φ, hII, hv⟩ ↦ ?_⟩
  exact hB ⟨w, R0, φ, feasibleTypeI_of_feasibleTypeII hnoise hII, hv⟩

/-- Optimal minimum sensing beampattern gain for Type-I CUs. -/
noncomputable def optValTypeI {M N K Q L : ℕ} (hL : 0 < L)
    (ch : IrsIsacChannel M N K Q L) : ℝ :=
  sSup {v : ℝ | ∃ w R0 φ,
    FeasibleTypeI ch w R0 φ ∧ v = minBeampatternGain hL ch (phaseMatrix φ) R0 w}

/-- Optimal minimum sensing beampattern gain for Type-II CUs. -/
noncomputable def optValTypeII {M N K Q L : ℕ} (hL : 0 < L)
    (ch : IrsIsacChannel M N K Q L) : ℝ :=
  sSup {v : ℝ | ∃ w R0 φ,
    FeasibleTypeII ch w R0 φ ∧ v = minBeampatternGain hL ch (phaseMatrix φ) R0 w}

/-- Optimal minimum sensing beampattern gain for Type-I CUs under the information-beamforming-only
benchmark ($\boldsymbol{R}_0 = \boldsymbol{0}$). -/
noncomputable def optValTypeIInfoOnly {M N K Q L : ℕ} (hL : 0 < L)
    (ch : IrsIsacChannel M N K Q L) : ℝ :=
  sSup {v : ℝ | ∃ w φ,
    FeasibleTypeI ch w 0 φ ∧ v = minBeampatternGain hL ch (phaseMatrix φ) 0 w}

/-- When the Type-II problem is feasible, the optimal minimum sensing beampattern gain achieved
with Type-I CUs is at least that achieved with Type-II CUs:
`optValTypeII hL ch ≤ optValTypeI hL ch`. -/
theorem optValTypeII_le_optValTypeI {M N K Q L : ℕ} (hL : 0 < L)
    {ch : IrsIsacChannel M N K Q L} (hP0 : 0 ≤ ch.maxPower)
    (hnoise : ∀ k : Fin K, 0 < ch.noiseVar k)
    (hfeas : ∃ w R0 φ, FeasibleTypeII ch w R0 φ) :
    optValTypeII hL ch ≤ optValTypeI hL ch := by
  rcases hfeas with ⟨w₀, R0₀, φ₀, h0⟩
  refine csSup_le ⟨minBeampatternGain hL ch (phaseMatrix φ₀) R0₀ w₀, w₀, R0₀, φ₀, h0, rfl⟩ ?_
  rintro v ⟨w, R0, φ, hII, rfl⟩
  exact le_csSup (bddAbove_objTypeI hL ch hP0)
    ⟨w, R0, φ, feasibleTypeI_of_feasibleTypeII hnoise hII, rfl⟩

/-- Dedicated sensing covariance at the BS never degrades Type-I sensing performance relative to
the information-beamforming-only benchmark ($\boldsymbol{R}_0 = \boldsymbol{0}$). -/
theorem optValTypeIInfoOnly_le_optValTypeI {M N K Q L : ℕ} (hL : 0 < L)
    {ch : IrsIsacChannel M N K Q L} (hP0 : 0 ≤ ch.maxPower)
    (hfeas : ∃ w φ, FeasibleTypeI ch w 0 φ) :
    optValTypeIInfoOnly hL ch ≤ optValTypeI hL ch := by
  rcases hfeas with ⟨w₀, φ₀, h0⟩
  refine csSup_le ⟨minBeampatternGain hL ch (phaseMatrix φ₀) 0 w₀, w₀, φ₀, h0, rfl⟩ ?_
  rintro v ⟨w, φ, hI, rfl⟩
  exact le_csSup (bddAbove_objTypeI hL ch hP0) ⟨w, 0, φ, hI, rfl⟩

end Papers.arxiv_2208_03970
