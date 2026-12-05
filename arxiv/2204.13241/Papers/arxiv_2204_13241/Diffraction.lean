module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaswat Mohanty, Christopher B. Cooper, Hui
   Wang, Mengning Liang, Wei Cai, "Computational Approaches to Model X-ray Photon Correlation
   Spectroscopy from Molecular Dynamics", arXiv:2204.13241v2,
   https://arxiv.org/abs/2204.13241, DOI: https://doi.org/10.1088/1361-651X/ac860c. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Papers.arxiv_2204_13241.DiffractionKinematics
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import TauCeti.Probability.Distributions.Beta.Uniform
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Static Structure Factors, Pair Distribution Measures, Cutoff Aliasing, and Interatomic Potential

Formalization (under standard Lean axioms) of distinct and full pair distribution measures, single-
and multi-species static structure factors, real-space pair-cutoff aliasing, isotropic
angular-averaged Debye structure factors, and the 12-6 Lennard-Jones interatomic potential in
`namespace Papers.arxiv_2204_13241` from Shaswat Mohanty, Christopher B. Cooper, Hui Wang,
Mengning Liang, and Wei Cai, *Computational Approaches to Model X-ray Photon Correlation
Spectroscopy from Molecular Dynamics*, `arXiv:2204.13241v2`
(`XPCS_paper.tex`, Sections 2.2, 3.1, and 4.1).

## Main declarations

- **Section 2.2 & Section 3.1 — Pair distribution measures, static structure factors, pair
  cutoff & angular averaging**:
  - `pairDistributionMeasure`, `pairDistributionMeasure_def`,
    `pairDistributionMeasure_zero_density`, `fullPairDistributionMeasure`,
    `fullPairDistributionMeasure_def`, `fullPairDistributionMeasure_zero_density`,
    `fullPairDistributionMeasure_eq_add_dirac`: distinct-pair and full pair distribution measures
    $g(\bm{r})$ and $\tilde{g}(\bm{r}) = g(\bm{r}) + \rho_0^{-1}\delta(\bm{r})$.
  - `pureStructureFactor_zero`, `pureStructureFactor_nonneg`,
    `ofReal_pureStructureFactor_eq_mul_conj`, `ofReal_pureStructureFactor_eq_sum_mul_sum`,
    `ofReal_pureStructureFactor_eq_double_sum`, `integral_fullPairDistributionMeasure_fourier`:
    pure-species structure factor
    $\tilde{S}(\bm{q}) = N^{-1}|p(\bm{q})|^2 = N^{-1}p(\bm{q})p^*(\bm{q})$ as the Fourier integral
    of $\rho_0\,\tilde{g}$.
  - `formFactorSqSum_nonneg`, `formFactorSqSum_eq_zero_iff`, `formFactorSqSum_pos_iff`,
    `formFactorSqSum_ne_zero_iff`, `structureFactor_zero_fn`, `structureFactor_nonneg`,
    `ofReal_structureFactor_eq_double_sum`, `ofReal_structureFactor_eq_mul_conj_div`,
    `structureFactor_eq_pureStructureFactor`, `scatteringIntensity_eq_structureFactor_mul`:
    multi-species structure factor $S(\bm{q})$, single-species reduction, and
    $I(\bm{q}) = S(\bm{q})\sum_j f_j(\bm{q})^2$.
  - `cutoffPureStructureFactor`, `cutoffPureStructureFactor_def`,
    `cutoffPureStructureFactor_of_nonpos`,
    `cutoffPureStructureFactor_eq_pureStructureFactor_of_lt`,
    `exists_cutoffPureStructureFactor_lt_zero`, `sphericalAverage_exp_neg_I_inner`,
    `isotropicStructureFactor`, `isotropicStructureFactor_def`,
    `isotropicStructureFactor_zero_mag`, `sphericalAverage_pureStructureFactor`:
    sharp real-space pair-cutoff sum ($|\bm{r}_i - \bm{r}_j| < r_{\mathrm{cut}}$) with an explicit
    unphysical negativity counterexample contrasting with $0 \le \tilde{S}(\bm{q})$, and the smooth
    angularly averaged Debye structure factor
    $S(q) = N^{-1}\sum_{i,j}\mathrm{sinc}(q|\bm{r}_i - \bm{r}_j|)$ derived via uniform unit-sphere
    integration.
- **Section 4.1 — Lennard-Jones interatomic potential**:
  - `lennardJonesPotential`, `lennardJonesPotential_def`, `lennardJonesPotential_zero_left`,
    `lennardJonesPotential_zero_sigma`, `lennardJonesPotential_eq_zero_iff`,
    `lennardJonesPotential_pos_of_lt`, `lennardJonesPotential_neg_of_gt`,
    `lennardJonesPotential_at_equilibrium`, `neg_le_lennardJonesPotential`,
    `lennardJonesPotential_eq_neg_iff`, `hasDerivAt_lennardJonesPotential`,
    `deriv_lennardJonesPotential_at_equilibrium`: sign regimes, zero crossing at $r = \sigma$,
    global minimum $-\varepsilon$ uniquely attained on $(0, \infty)$ at $r = 2^{1/6}\sigma$,
    explicit derivative, and vanishing equilibrium force.

## Source correspondence

- `XPCS_paper.tex`:
  - Section 2.2, lines 285--320 ($g(\bm{r}, t)$ and $\tilde{g}(\bm{r}, t)$ on lines 285--292,
     on lines 299--301,  on lines 308--309,
     on line 318).
  - Section 3.1, lines 470--483 (sharp pair-cutoff structure factor $|\bm{r}_i - \bm{r}_j| <
    r_{\mathrm{cut}}$ and its aliasing/negativity artifact on lines 470--476, smooth angularly
    averaged structure factor $S(q)$ on line 474, and  on lines 480--483).
  - Section 4.1, lines 621--636 (, Lennard-Jones potential $V_{\mathrm{LJ}}$
    on line 628).

## Formalization notes

None.
-/

public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace Papers.arxiv_2204_13241

/-! ### 1. Pair Distribution Measures and Static Structure Factors -/

/-- Distinct-atom pair distribution measure
$$g(\bm{r}) = \frac{1}{N\rho_0}
  \sum_{i=1}^{N} \sum_{j \neq i} \delta(\bm{r} - (\bm{r}_i - \bm{r}_j))$$
for bulk atomic number density `ρ₀` and atomic positions `r`. -/
noncomputable def pairDistributionMeasure {N : ℕ} (ρ₀ : ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) : Measure (EuclideanSpace ℝ (Fin 3)) :=
  ENNReal.ofReal (1 / ((N : ℝ) * ρ₀)) •
    ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, Measure.dirac (r i - r j)

/-- Definitional unfolding of `pairDistributionMeasure`. -/
theorem pairDistributionMeasure_def {N : ℕ} (ρ₀ : ℝ) (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    pairDistributionMeasure ρ₀ r =
      ENNReal.ofReal (1 / ((N : ℝ) * ρ₀)) •
        ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, Measure.dirac (r i - r j) := by rfl

/-- At zero bulk density parameter, `pairDistributionMeasure` vanishes. -/
@[simp]
theorem pairDistributionMeasure_zero_density {N : ℕ} (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    pairDistributionMeasure 0 r = 0 := by
  simp [pairDistributionMeasure_def]

/-- Full pair distribution measure including self-correlations
$$\tilde{g}(\bm{r}) = \frac{1}{N\rho_0}
  \sum_{i=1}^{N} \sum_{j=1}^{N} \delta(\bm{r} - (\bm{r}_i - \bm{r}_j))$$
for bulk atomic number density `ρ₀` and atomic positions `r`. -/
noncomputable def fullPairDistributionMeasure {N : ℕ} (ρ₀ : ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) : Measure (EuclideanSpace ℝ (Fin 3)) :=
  ENNReal.ofReal (1 / ((N : ℝ) * ρ₀)) •
    ∑ i : Fin N, ∑ j : Fin N, Measure.dirac (r i - r j)

/-- Definitional unfolding of `fullPairDistributionMeasure`. -/
theorem fullPairDistributionMeasure_def {N : ℕ} (ρ₀ : ℝ) (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    fullPairDistributionMeasure ρ₀ r =
      ENNReal.ofReal (1 / ((N : ℝ) * ρ₀)) •
        ∑ i : Fin N, ∑ j : Fin N, Measure.dirac (r i - r j) := by rfl

/-- At zero bulk density parameter, `fullPairDistributionMeasure` vanishes. -/
@[simp]
theorem fullPairDistributionMeasure_zero_density {N : ℕ} (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    fullPairDistributionMeasure 0 r = 0 := by
  simp [fullPairDistributionMeasure_def]

/-- Decomposition of the full pair distribution measure into the distinct-atom pair distribution
measure plus the self-correlation origin peak:
$\tilde{g}(\bm{r}) = g(\bm{r}) + \rho_0^{-1}\delta(\bm{r})$. -/
theorem fullPairDistributionMeasure_eq_add_dirac {N : ℕ} {ρ₀ : ℝ}
    (hN : 0 < N) (hρ₀ : 0 < ρ₀) (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    fullPairDistributionMeasure ρ₀ r =
      pairDistributionMeasure ρ₀ r + ENNReal.ofReal (1 / ρ₀) • Measure.dirac 0 := by
  have hsplit :
      (∑ i : Fin N, ∑ j : Fin N, Measure.dirac (r i - r j)) =
        (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, Measure.dirac (r i - r j)) +
          (N : ENNReal) • Measure.dirac (0 : EuclideanSpace ℝ (Fin 3)) := by
    have hinner :
        ∀ i : Fin N,
          (∑ j : Fin N, Measure.dirac (r i - r j)) =
            (∑ j ∈ Finset.univ.erase i, Measure.dirac (r i - r j)) + Measure.dirac 0 := by
      intro i
      conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ i)]
      rw [Finset.sum_insert (Finset.notMem_erase i _), sub_self, add_comm]
    simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    congr 1; ext s hs; simp
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hcoeff :
      ENNReal.ofReal (1 / ((N : ℝ) * ρ₀)) * (N : ENNReal) = ENNReal.ofReal (1 / ρ₀) := by
    rw [← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [one_div_mul_eq_div]
    exact (div_eq_div_iff (mul_ne_zero hN_ne hρ₀.ne') hρ₀.ne').mpr (by ring)
  rw [fullPairDistributionMeasure_def, pairDistributionMeasure_def, hsplit, smul_add, smul_smul,
    hcoeff]

/-- Forward-scattering value of `pureStructureFactor` at `q = 0` equals `N`. -/
@[simp]
theorem pureStructureFactor_zero {N : ℕ} (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    pureStructureFactor r 0 = (N : ℝ) := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [pureStructureFactor_def]
  · have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    rw [pureStructureFactor_def, atomicStructureAmplitude_zero, Complex.norm_natCast]
    field_simp [hN']

/-- The single-species structure factor is everywhere nonnegative. -/
theorem pureStructureFactor_nonneg {N : ℕ}
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ pureStructureFactor r q := by
  rw [pureStructureFactor_def]; positivity

/-- Conjugate-product representation $\tilde{S}(\bm{q}) = \frac{1}{N}\,p(\bm{q})\,p^*(\bm{q})$
of the single-species structure factor. -/
theorem ofReal_pureStructureFactor_eq_mul_conj {N : ℕ}
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin 3)) :
    (pureStructureFactor r q : ℂ) =
      (1 / (N : ℂ)) *
        (atomicStructureAmplitude r q * starRingEnd ℂ (atomicStructureAmplitude r q)) := by
  rw [pureStructureFactor_def, Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj']
  simp

/-- Factored sum-product phase representation (`eq:sq_cut_simple`)
$$\tilde{S}(\bm{q}) = \frac{1}{N}
  \left(\sum_{i=1}^{N} \mathrm{e}^{-\mathrm{i}\,\bm{q}\cdot\bm{r}_i}\right)
  \left(\sum_{j=1}^{N} \mathrm{e}^{\mathrm{i}\,\bm{q}\cdot\bm{r}_j}\right)$$
of the single-species structure factor. -/
theorem ofReal_pureStructureFactor_eq_sum_mul_sum {N : ℕ}
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin 3)) :
    (pureStructureFactor r q : ℂ) =
      (1 / (N : ℂ)) * (∑ i : Fin N, Complex.exp (-Complex.I * ↑(inner ℝ q (r i)))) *
        (∑ j : Fin N, Complex.exp (Complex.I * ↑(inner ℝ q (r j)))) := by
  rw [ofReal_pureStructureFactor_eq_mul_conj, star_atomicStructureAmplitude,
    atomicStructureAmplitude_def, mul_assoc]

/-- Double-sum phase representation
$$\tilde{S}(\bm{q}) = \frac{1}{N}
  \sum_{i=1}^{N}\sum_{j=1}^{N} \mathrm{e}^{-\mathrm{i}\,\bm{q}\cdot(\bm{r}_i - \bm{r}_j)}$$
of the single-species structure factor. -/
theorem ofReal_pureStructureFactor_eq_double_sum {N : ℕ}
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin 3)) :
    (pureStructureFactor r q : ℂ) =
      (1 / (N : ℂ)) *
        ∑ i : Fin N, ∑ j : Fin N, Complex.exp (-Complex.I * ↑(inner ℝ q (r i - r j))) := by
  have hunit :
      atomicStructureAmplitude r q = electronStructureAmplitude (fun _ _ ↦ (1 : ℝ)) r q := by
    simp [atomicStructureAmplitude_def, electronStructureAmplitude_def]
  rw [ofReal_pureStructureFactor_eq_mul_conj, hunit, ← ofReal_scatteringIntensity_eq_mul_conj,
    ofReal_scatteringIntensity_eq_double_sum]
  simp

/-- Integrating $\mathrm{e}^{-\mathrm{i}\,\bm{q}\cdot\bm{r}}$ against $\rho_0\,\tilde{g}(\bm{r})$
yields the single-species structure factor $\tilde{S}(\bm{q})$. -/
theorem integral_fullPairDistributionMeasure_fourier {N : ℕ} {ρ₀ : ℝ}
    (hN : 0 < N) (hρ₀ : 0 < ρ₀)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin 3)) :
    ∫ x : EuclideanSpace ℝ (Fin 3),
        Complex.exp (-Complex.I * ↑(inner ℝ q x))
        ∂(ENNReal.ofReal ρ₀ • fullPairDistributionMeasure ρ₀ r) =
      (pureStructureFactor r q : ℂ) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hcoeff_real : ρ₀ * (1 / ((N : ℝ) * ρ₀)) = 1 / (N : ℝ) := by
    rw [mul_one_div]
    exact (div_eq_div_iff (mul_ne_zero hN_ne hρ₀.ne') hN_ne).mpr (by ring)
  have hcoeff :
      ENNReal.ofReal ρ₀ * ENNReal.ofReal (1 / ((N : ℝ) * ρ₀)) =
        ENNReal.ofReal (1 / (N : ℝ)) := by
    rw [← ENNReal.ofReal_mul hρ₀.le, hcoeff_real]
  rw [fullPairDistributionMeasure_def, smul_smul, hcoeff, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), Complex.real_smul,
    ofReal_pureStructureFactor_eq_double_sum]
  congr 1
  · simp
  · rw [integral_finsetSum_measure]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum_measure]
      · exact Finset.sum_congr rfl fun j _ ↦ integral_dirac _ (r i - r j)
      · intro j _; exact integrable_dirac (by simp)
    · intro i _
      exact integrable_finsetSum_measure.mpr fun j _ ↦ integrable_dirac (by simp)

/-- The sum of squared atomic form factors is everywhere nonnegative. -/
theorem formFactorSqSum_nonneg {N : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ formFactorSqSum f q := by
  rw [formFactorSqSum_def]
  exact Finset.sum_nonneg fun j _ ↦ sq_nonneg (f j q)

/-- `formFactorSqSum f q` vanishes if and only if every atomic form factor vanishes at `q`. -/
@[simp]
theorem formFactorSqSum_eq_zero_iff {N : ℕ}
    {f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ} {q : EuclideanSpace ℝ (Fin 3)} :
    formFactorSqSum f q = 0 ↔ ∀ j : Fin N, f j q = 0 := by
  rw [formFactorSqSum_def, Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (f j q))]; simp

/-- `formFactorSqSum f q` is strictly positive if and only if at least one atom has a nonzero form
factor at `q`. -/
@[simp]
theorem formFactorSqSum_pos_iff {N : ℕ}
    {f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ} {q : EuclideanSpace ℝ (Fin 3)} :
    0 < formFactorSqSum f q ↔ ∃ j : Fin N, f j q ≠ 0 := by
  rw [(formFactorSqSum_nonneg f q).lt_iff_ne', ne_eq, formFactorSqSum_eq_zero_iff]
  push Not; rfl

/-- `formFactorSqSum f q` is nonzero if and only if at least one atom has a nonzero form factor
at `q`. -/
theorem formFactorSqSum_ne_zero_iff {N : ℕ}
    {f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ} {q : EuclideanSpace ℝ (Fin 3)} :
    formFactorSqSum f q ≠ 0 ↔ ∃ j : Fin N, f j q ≠ 0 := by
  rw [← (formFactorSqSum_nonneg f q).lt_iff_ne', formFactorSqSum_pos_iff]

/-- When all atomic form factors vanish identically, `structureFactor` evaluates to zero. -/
@[simp]
theorem structureFactor_zero_fn {N : ℕ}
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin 3)) :
    structureFactor (fun _ _ ↦ (0 : ℝ)) r q = 0 := by
  simp [structureFactor_def, formFactorSqSum_def]

/-- The multi-species structure factor is everywhere nonnegative. -/
theorem structureFactor_nonneg {N : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ structureFactor f r q := by
  rw [structureFactor_def]
  exact div_nonneg (scatteringIntensity_nonneg f r q) (formFactorSqSum_nonneg f q)

/-- Double-sum phase formula
$$S(\bm{q}) = \frac{1}{\sum_j f_j(\bm{q})^2}
  \sum_{i,j} f_i(\bm{q}) f_j(\bm{q})\,\mathrm{e}^{-\mathrm{i}\,\bm{q}\cdot(\bm{r}_i - \bm{r}_j)}$$
for the multi-species structure factor. -/
theorem ofReal_structureFactor_eq_double_sum {N : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin 3)) :
    (structureFactor f r q : ℂ) =
      (∑ i : Fin N, ∑ j : Fin N,
        (f i q : ℂ) * (f j q : ℂ) * Complex.exp (-Complex.I * ↑(inner ℝ q (r i - r j)))) /
        (formFactorSqSum f q : ℂ) := by
  rw [structureFactor_def, Complex.ofReal_div, ofReal_scatteringIntensity_eq_double_sum]

/-- Conjugate-amplitude ratio formula
$S(\bm{q}) = \frac{p^{\mathrm{e}}(\bm{q})\,p^{\mathrm{e}*}(\bm{q})}{\sum_j f_j(\bm{q})^2}$ for
the multi-species structure factor. -/
theorem ofReal_structureFactor_eq_mul_conj_div {N : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin 3)) :
    (structureFactor f r q : ℂ) =
      (electronStructureAmplitude f r q *
          starRingEnd ℂ (electronStructureAmplitude f r q)) /
        (formFactorSqSum f q : ℂ) := by
  rw [structureFactor_def, Complex.ofReal_div, ofReal_scatteringIntensity_eq_mul_conj]

/-- Single-species reduction of `structureFactor`: when `N > 0` and all atoms share a common
nonzero form factor `f₀` at `q`, `structureFactor f r q = pureStructureFactor r q`. -/
theorem structureFactor_eq_pureStructureFactor {N : ℕ}
    {f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ} {q : EuclideanSpace ℝ (Fin 3)} {f₀ : ℝ}
    (hN : 0 < N) (hf₀ : f₀ ≠ 0) (r : Fin N → EuclideanSpace ℝ (Fin 3))
    (hf : ∀ j : Fin N, f j q = f₀) :
    structureFactor f r q = pureStructureFactor r q := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hf₀_sq : f₀ ^ 2 ≠ 0 := pow_ne_zero 2 hf₀
  have hnum : scatteringIntensity f r q = f₀ ^ 2 * ‖atomicStructureAmplitude r q‖ ^ 2 := by
    rw [scatteringIntensity_eq_norm_sq, electronStructureAmplitude_const r hf, norm_mul,
      Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
  have hden : formFactorSqSum f q = (N : ℝ) * f₀ ^ 2 := by rw [formFactorSqSum_def]; simp [hf]
  rw [structureFactor_def, pureStructureFactor_def, hnum, hden, one_div_mul_eq_div]
  exact (div_eq_div_iff (mul_ne_zero hN_ne hf₀_sq) hN_ne).mpr (by ring)

/-- Reconstruction of the diffracted intensity from the multi-species structure factor:
$I(\bm{q}) = S(\bm{q}) \cdot \sum_{j=1}^{N} f_j(\bm{q})^2$ whenever at least one atom has a
nonzero form factor at `q`. -/
theorem scatteringIntensity_eq_structureFactor_mul {N : ℕ}
    {f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (hf : ∃ j : Fin N, f j q ≠ 0) :
    scatteringIntensity f r q = structureFactor f r q * formFactorSqSum f q := by
  rw [structureFactor_def]
  exact (div_mul_cancel₀ _ (formFactorSqSum_ne_zero_iff.mpr hf)).symm

/-! ### 2. Lennard-Jones Interatomic Potential -/

/-- The 12-6 Lennard-Jones interatomic pair potential
$$V_{\mathrm{LJ}}(r) =
  4\varepsilon\left[\left(\frac{\sigma}{r}\right)^{12} - \left(\frac{\sigma}{r}\right)^6\right]$$
with potential well depth `ε`, characteristic atomic diameter `σ`, and pair separation `r`. -/
noncomputable def lennardJonesPotential (ε σ r : ℝ) : ℝ :=
  4 * ε * ((σ / r) ^ 12 - (σ / r) ^ 6)

/-- Definitional unfolding of `lennardJonesPotential`. -/
theorem lennardJonesPotential_def (ε σ r : ℝ) :
    lennardJonesPotential ε σ r = 4 * ε * ((σ / r) ^ 12 - (σ / r) ^ 6) := by rfl

/-- At zero well depth `ε = 0`, `lennardJonesPotential` vanishes identically. -/
@[simp]
theorem lennardJonesPotential_zero_left (σ r : ℝ) : lennardJonesPotential 0 σ r = 0 := by
  simp [lennardJonesPotential_def]

/-- At zero characteristic diameter `σ = 0`, `lennardJonesPotential` vanishes identically. -/
@[simp]
theorem lennardJonesPotential_zero_sigma (ε r : ℝ) : lennardJonesPotential ε 0 r = 0 := by
  simp [lennardJonesPotential_def]

private lemma lennardJonesPotential_eq_factored (ε σ r : ℝ) :
    lennardJonesPotential ε σ r = 4 * ε * (σ / r) ^ 6 * ((σ / r) ^ 6 - 1) := by
  rw [lennardJonesPotential_def]; ring

private lemma lennardJonesPotential_eq_complete_sq (ε σ r : ℝ) :
    lennardJonesPotential ε σ r = 4 * ε * ((σ / r) ^ 6 - 1 / 2) ^ 2 - ε := by
  rw [lennardJonesPotential_def]; ring

private lemma two_rpow_sixth_pow_six : ((2 : ℝ) ^ ((1 : ℝ) / 6)) ^ 6 = 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

/-- For `ε > 0`, `σ > 0`, and `r > 0`, the Lennard-Jones potential vanishes if and only if
`r = σ`. -/
theorem lennardJonesPotential_eq_zero_iff {ε σ r : ℝ}
    (hε : 0 < ε) (hσ : 0 < σ) (hr : 0 < r) :
    lennardJonesPotential ε σ r = 0 ↔ r = σ := by
  have hratio_pos : 0 < σ / r := div_pos hσ hr
  have hpref_ne : 4 * ε * (σ / r) ^ 6 ≠ 0 := by positivity
  rw [lennardJonesPotential_eq_factored, mul_eq_zero, or_iff_right hpref_ne, sub_eq_zero]
  constructor
  · intro hpow
    have hone : σ / r = 1 :=
      (pow_left_inj₀ hratio_pos.le zero_le_one (by decide : 6 ≠ 0)).mp (by simpa using hpow)
    exact ((div_eq_one_iff_eq hr.ne').mp hone).symm
  · rintro rfl
    rw [div_self hσ.ne', one_pow]

/-- Repulsive core regime: for `ε > 0` and `0 < r < σ`, the Lennard-Jones potential is strictly
positive. -/
theorem lennardJonesPotential_pos_of_lt {ε σ r : ℝ}
    (hε : 0 < ε) (hr : 0 < r) (hrσ : r < σ) :
    0 < lennardJonesPotential ε σ r := by
  have hratio : 1 < σ / r := (one_lt_div hr).mpr hrσ
  have hpow : 1 < (σ / r) ^ 6 := one_lt_pow₀ hratio (by decide : 6 ≠ 0)
  rw [lennardJonesPotential_eq_factored]
  exact mul_pos (mul_pos (by positivity) (lt_trans zero_lt_one hpow)) (sub_pos.mpr hpow)

/-- Attractive tail regime: for `ε > 0` and `0 < σ < r`, the Lennard-Jones potential is strictly
negative. -/
theorem lennardJonesPotential_neg_of_gt {ε σ r : ℝ}
    (hε : 0 < ε) (hσ : 0 < σ) (hσr : σ < r) :
    lennardJonesPotential ε σ r < 0 := by
  have hr : 0 < r := hσ.trans hσr
  have hratio_pos : 0 < σ / r := div_pos hσ hr
  have hratio_lt : σ / r < 1 := (div_lt_one hr).mpr hσr
  have hpow_lt : (σ / r) ^ 6 < 1 := pow_lt_one₀ hratio_pos.le hratio_lt (by decide : 6 ≠ 0)
  rw [lennardJonesPotential_eq_factored]
  exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hpow_lt)

/-- Value of the Lennard-Jones potential at the equilibrium pair separation $r = 2^{1/6}\sigma$:
$V_{\mathrm{LJ}}(2^{1/6}\sigma) = -\varepsilon$. -/
theorem lennardJonesPotential_at_equilibrium (ε : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    lennardJonesPotential ε σ ((2 : ℝ) ^ ((1 : ℝ) / 6) * σ) = -ε := by
  have hc_pos : (0 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 6) := by positivity
  have hdiv : σ / ((2 : ℝ) ^ ((1 : ℝ) / 6) * σ) = ((2 : ℝ) ^ ((1 : ℝ) / 6))⁻¹ := by
    field_simp [hσ, hc_pos.ne']
  rw [lennardJonesPotential_eq_complete_sq, hdiv, inv_pow, two_rpow_sixth_pow_six]; ring

/-- Global lower bound on the Lennard-Jones potential: for `ε ≥ 0`, every separation `r` satisfies
$-\varepsilon \le V_{\mathrm{LJ}}(r)$. -/
theorem neg_le_lennardJonesPotential {ε : ℝ} (hε : 0 ≤ ε) (σ r : ℝ) :
    -ε ≤ lennardJonesPotential ε σ r := by
  rw [lennardJonesPotential_eq_complete_sq]
  have hsq : 0 ≤ 4 * ε * ((σ / r) ^ 6 - 1 / 2) ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
  linarith

/-- Uniqueness of the Lennard-Jones potential well minimum on `(0, ∞)`: for `ε > 0`, `σ > 0`, and
`r > 0`, $V_{\mathrm{LJ}}(r) = -\varepsilon$ holds if and only if $r = 2^{1/6}\sigma$. -/
theorem lennardJonesPotential_eq_neg_iff {ε σ r : ℝ}
    (hε : 0 < ε) (hσ : 0 < σ) (hr : 0 < r) :
    lennardJonesPotential ε σ r = -ε ↔ r = (2 : ℝ) ^ ((1 : ℝ) / 6) * σ := by
  constructor
  · intro heq
    have hsq_zero : ((σ / r) ^ 6 - 1 / 2) ^ 2 = 0 := by
      have h4ε : (4 * ε : ℝ) ≠ 0 := by positivity
      have hprod : 4 * ε * ((σ / r) ^ 6 - 1 / 2) ^ 2 = 0 := by
        linarith [lennardJonesPotential_eq_complete_sq ε σ r]
      exact (mul_eq_zero.mp hprod).resolve_left h4ε
    have hpow : (σ / r) ^ 6 = 1 / 2 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)
    have hc_pos : (0 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 6) := by positivity
    have hpow_rhs : (((2 : ℝ) ^ ((1 : ℝ) / 6))⁻¹) ^ 6 = 1 / 2 := by
      rw [inv_pow, two_rpow_sixth_pow_six, one_div]
    have hratio_eq : σ / r = ((2 : ℝ) ^ ((1 : ℝ) / 6))⁻¹ :=
      (pow_left_inj₀ (div_pos hσ hr).le (inv_nonneg.mpr hc_pos.le) (by decide : 6 ≠ 0)).mp
        (hpow.trans hpow_rhs.symm)
    field_simp [hr.ne', hc_pos.ne'] at hratio_eq
    linarith
  · rintro rfl
    exact lennardJonesPotential_at_equilibrium ε hσ.ne'

/-- Explicit classical derivative of the Lennard-Jones potential at any nonzero separation `r`:
$$\frac{\mathrm{d}}{\mathrm{d}r} V_{\mathrm{LJ}}(r) =
  4\varepsilon\left(-\frac{12\sigma^{12}}{r^{13}} + \frac{6\sigma^6}{r^7}\right).$$ -/
theorem hasDerivAt_lennardJonesPotential (ε σ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (lennardJonesPotential ε σ)
      (4 * ε * (-12 * σ ^ 12 / r ^ 13 + 6 * σ ^ 6 / r ^ 7)) r := by
  have hrew : lennardJonesPotential ε σ = fun x ↦ 4 * ε * ((σ * x⁻¹) ^ 12 - (σ * x⁻¹) ^ 6) := by
    ext x; simp only [lennardJonesPotential_def, div_eq_mul_inv]
  rw [hrew]
  have hquot : HasDerivAt (fun x : ℝ ↦ σ * x⁻¹) (σ * -(r ^ 2)⁻¹) r :=
    (hasDerivAt_inv hr).const_mul σ
  have hd_inner :
      HasDerivAt (fun x : ℝ ↦ (σ * x⁻¹) ^ 12 - (σ * x⁻¹) ^ 6)
        (↑(12 : ℕ) * (σ * r⁻¹) ^ (12 - 1) * (σ * -(r ^ 2)⁻¹) -
          ↑(6 : ℕ) * (σ * r⁻¹) ^ (6 - 1) * (σ * -(r ^ 2)⁻¹)) r :=
    (hquot.pow 12).sub (hquot.pow 6)
  refine (hd_inner.const_mul (4 * ε)).congr_deriv ?_
  congr 1
  rw [show 12 - 1 = 11 from rfl, show 6 - 1 = 5 from rfl,
    mul_pow, mul_pow, inv_pow, inv_pow]
  field_simp [hr]; ring

/-- The derivative of the Lennard-Jones potential vanishes at the equilibrium pair separation
$r = 2^{1/6}\sigma$. -/
theorem deriv_lennardJonesPotential_at_equilibrium (ε σ : ℝ) :
    deriv (lennardJonesPotential ε σ) ((2 : ℝ) ^ ((1 : ℝ) / 6) * σ) = 0 := by
  rcases eq_or_ne σ 0 with rfl | hσ
  · have hzero : lennardJonesPotential ε 0 = fun _ ↦ 0 :=
      funext (lennardJonesPotential_zero_sigma ε)
    rw [hzero, mul_zero, deriv_const]
  · have hc_pos : (0 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 6) := by positivity
    have hr_ne : (2 : ℝ) ^ ((1 : ℝ) / 6) * σ ≠ 0 := mul_ne_zero hc_pos.ne' hσ
    rw [(hasDerivAt_lennardJonesPotential ε σ hr_ne).deriv]
    have hr6 : ((2 : ℝ) ^ ((1 : ℝ) / 6) * σ) ^ 6 = 2 * σ ^ 6 := by
      rw [mul_pow, two_rpow_sixth_pow_six]
    have hr12 : ((2 : ℝ) ^ ((1 : ℝ) / 6) * σ) ^ 12 = 4 * σ ^ 12 := by
      calc
        ((2 : ℝ) ^ ((1 : ℝ) / 6) * σ) ^ 12 = (((2 : ℝ) ^ ((1 : ℝ) / 6) * σ) ^ 6) ^ 2 := by ring
        _ = 4 * σ ^ 12 := by rw [hr6]; ring
    set r₀ := (2 : ℝ) ^ ((1 : ℝ) / 6) * σ
    have hsub : -12 * σ ^ 12 / r₀ ^ 13 + 6 * σ ^ 6 / r₀ ^ 7 = 0 := by
      have hr13 : r₀ ^ 13 = r₀ ^ 12 * r₀ := by ring
      have hr7 : r₀ ^ 7 = r₀ ^ 6 * r₀ := by ring
      rw [hr13, hr7, hr12, hr6]
      field_simp [hσ, hr_ne]; ring
    rw [hsub, mul_zero]

/-! ### 3. Sharp Pair-Cutoff Structure Factor and Isotropic Angular Averaging -/

/-- Sharp real-space pair-cutoff single-species structure factor
$$\tilde{S}_{< r_{\mathrm{cut}}}(\bm{q}) = \frac{1}{N} \mathrm{Re}
  \sum_{\lvert \bm{r}_i - \bm{r}_j \rvert < r_{\mathrm{cut}}}
  \mathrm{e}^{-\mathrm{i}\,\bm{q}\cdot(\bm{r}_i - \bm{r}_j)}$$
retaining only atomic pairs strictly within real-space cutoff radius `r_cut`. -/
noncomputable def cutoffPureStructureFactor {N : ℕ} (r_cut : ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / (N : ℝ)) *
    (∑ i : Fin N, ∑ j : Fin N,
      if ‖r i - r j‖ < r_cut then
        Complex.exp (-Complex.I * ↑(inner ℝ q (r i - r j)))
      else 0).re

theorem cutoffPureStructureFactor_def {N : ℕ} (r_cut : ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin 3)) :
    cutoffPureStructureFactor r_cut r q =
      (1 / (N : ℝ)) *
        (∑ i : Fin N, ∑ j : Fin N,
          if ‖r i - r j‖ < r_cut then
            Complex.exp (-Complex.I * ↑(inner ℝ q (r i - r j)))
          else 0).re := by rfl

/-- When `r_cut ≤ 0`, no atomic pair satisfies `‖r i - r j‖ < r_cut`, so
`cutoffPureStructureFactor` vanishes identically. -/
@[simp]
theorem cutoffPureStructureFactor_of_nonpos {r_cut : ℝ} (hcut : r_cut ≤ 0) {N : ℕ}
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin 3)) :
    cutoffPureStructureFactor r_cut r q = 0 := by
  have hfalse : ∀ i j : Fin N, ¬ ‖r i - r j‖ < r_cut :=
    fun i j hlt ↦ (norm_nonneg (r i - r j)).not_gt (hlt.trans_le hcut)
  simp [cutoffPureStructureFactor_def, hfalse]

/-- Whenever every pair separation lies strictly inside `r_cut`, `cutoffPureStructureFactor` agrees
identically with the full `pureStructureFactor`. -/
theorem cutoffPureStructureFactor_eq_pureStructureFactor_of_lt {N : ℕ} (r_cut : ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (hr : ∀ i j : Fin N, ‖r i - r j‖ < r_cut)
    (q : EuclideanSpace ℝ (Fin 3)) :
    cutoffPureStructureFactor r_cut r q = pureStructureFactor r q := by
  have hsum : (∑ i : Fin N, ∑ j : Fin N,
      if ‖r i - r j‖ < r_cut then Complex.exp (-Complex.I * ↑(inner ℝ q (r i - r j))) else 0) =
      (((N : ℝ) * pureStructureFactor r q : ℝ) : ℂ) := by
    have hite : ∀ i j : Fin N,
        (if ‖r i - r j‖ < r_cut then
          Complex.exp (-Complex.I * ↑(inner ℝ q (r i - r j))) else 0) =
          Complex.exp (-Complex.I * ↑(inner ℝ q (r i - r j))) :=
      fun i j ↦ ite_eq_left_iff.mpr fun h ↦ False.elim (h (hr i j))
    simp_rw [hite]
    have hD := (ofReal_pureStructureFactor_eq_double_sum r q).symm
    rcases eq_or_ne N 0 with rfl | hN
    · simp [pureStructureFactor_def]
    · have hN_C : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
      calc (∑ i : Fin N, ∑ j : Fin N, Complex.exp (-Complex.I * ↑(inner ℝ q (r i - r j))))
          = (N : ℂ) * ((1 / (N : ℂ)) *
              ∑ i : Fin N, ∑ j : Fin N,
                Complex.exp (-Complex.I * ↑(inner ℝ q (r i - r j)))) := by
            field_simp [hN_C]
        _ = (N : ℂ) * (pureStructureFactor r q : ℂ) := by rw [← hD]
        _ = (((N : ℝ) * pureStructureFactor r q : ℝ) : ℂ) := by push_cast; rfl
  rw [cutoffPureStructureFactor_def, hsum, Complex.ofReal_re]
  rcases eq_or_ne N 0 with rfl | hN
  · simp [pureStructureFactor_def]
  · have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    field_simp [hN']

/-- **Aliasing Negativity of Sharp Real-Space Cutoff**: there exist a positive cutoff `r_cut > 0`,
a three-atom configuration `r : Fin 3 → ℝ^3`, and a nonzero wavevector `q ≠ 0` such that
`cutoffPureStructureFactor r_cut r q < 0`, violating the everywhere nonnegativity
`0 ≤ pureStructureFactor r q` of the true structure factor. -/
theorem exists_cutoffPureStructureFactor_lt_zero :
    ∃ (r_cut : ℝ) (r : Fin 3 → EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin 3)),
      0 < r_cut ∧ q ≠ 0 ∧ cutoffPureStructureFactor r_cut r q < 0 := by
  let r_cut : ℝ := 3 / 2
  let r : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
    ![0, WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![2, 0, 0]]
  let q : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![Real.pi, 0, 0]
  have hq : q ≠ 0 := fun h0 ↦ Real.pi_ne_zero (by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0
    simp [q] at this)
  have hr01 : r 0 - r 1 = WithLp.toLp 2 ![-1, 0, 0] := by ext μ; fin_cases μ <;> simp [r]
  have hr10 : r 1 - r 0 = WithLp.toLp 2 ![1, 0, 0] := by ext μ; fin_cases μ <;> simp [r]
  have hr12 : r 1 - r 2 = WithLp.toLp 2 ![-1, 0, 0] := by
    ext μ; fin_cases μ <;> simp [r]; norm_num
  have hr21 : r 2 - r 1 = WithLp.toLp 2 ![1, 0, 0] := by
    ext μ; fin_cases μ <;> simp [r]; norm_num
  have hr02 : r 0 - r 2 = WithLp.toLp 2 ![-2, 0, 0] := by ext μ; fin_cases μ <;> simp [r]
  have hr20 : r 2 - r 0 = WithLp.toLp 2 ![2, 0, 0] := by ext μ; fin_cases μ <;> simp [r]
  have hnorm_unit_neg : ‖WithLp.toLp 2 (![-1, 0, 0] : Fin 3 → ℝ)‖ = 1 := by
    rw [PiLp.norm_eq_of_L2]; simp [Fin.sum_univ_three]
  have hnorm_unit_pos : ‖WithLp.toLp 2 (![1, 0, 0] : Fin 3 → ℝ)‖ = 1 := by
    rw [PiLp.norm_eq_of_L2]; simp [Fin.sum_univ_three]
  have hnorm_two_neg : ‖WithLp.toLp 2 (![-2, 0, 0] : Fin 3 → ℝ)‖ = 2 := by
    rw [PiLp.norm_eq_of_L2]
    have h4 : (∑ i : Fin 3, ‖(![-2, 0, 0] : Fin 3 → ℝ) i‖ ^ 2) = 2 ^ 2 := by
      simp [Fin.sum_univ_three]
    rw [h4, Real.sqrt_sq (by norm_num)]
  have hnorm_two_pos : ‖WithLp.toLp 2 (![2, 0, 0] : Fin 3 → ℝ)‖ = 2 := by
    rw [PiLp.norm_eq_of_L2]
    have h4 : (∑ i : Fin 3, ‖(![2, 0, 0] : Fin 3 → ℝ) i‖ ^ 2) = 2 ^ 2 := by
      simp [Fin.sum_univ_three]
    rw [h4, Real.sqrt_sq (by norm_num)]
  have hnorm01 : ‖r 0 - r 1‖ < r_cut := by rw [hr01, hnorm_unit_neg]; norm_num [r_cut]
  have hnorm10 : ‖r 1 - r 0‖ < r_cut := by rw [hr10, hnorm_unit_pos]; norm_num [r_cut]
  have hnorm12 : ‖r 1 - r 2‖ < r_cut := by rw [hr12, hnorm_unit_neg]; norm_num [r_cut]
  have hnorm21 : ‖r 2 - r 1‖ < r_cut := by rw [hr21, hnorm_unit_pos]; norm_num [r_cut]
  have hnorm02 : ¬ ‖r 0 - r 2‖ < r_cut := by rw [hr02, hnorm_two_neg]; norm_num [r_cut]
  have hnorm20 : ¬ ‖r 2 - r 0‖ < r_cut := by rw [hr20, hnorm_two_pos]; norm_num [r_cut]
  have hi01 : inner ℝ q (r 0 - r 1) = -Real.pi := by
    rw [hr01, PiLp.inner_apply, Fin.sum_univ_three]; simp [q]
  have hi10 : inner ℝ q (r 1 - r 0) = Real.pi := by
    rw [hr10, PiLp.inner_apply, Fin.sum_univ_three]; simp [q]
  have hi12 : inner ℝ q (r 1 - r 2) = -Real.pi := by
    rw [hr12, PiLp.inner_apply, Fin.sum_univ_three]; simp [q]
  have hi21 : inner ℝ q (r 2 - r 1) = Real.pi := by
    rw [hr21, PiLp.inner_apply, Fin.sum_univ_three]; simp [q]
  have hexp_neg_pi : Complex.exp (-Complex.I * ↑(-Real.pi)) = -1 := by
    rw [show -Complex.I * ↑(-Real.pi) = (Real.pi : ℂ) * Complex.I by push_cast; ring]
    exact Complex.exp_pi_mul_I
  have hexp_pi : Complex.exp (-Complex.I * ↑Real.pi) = -1 := by
    rw [show -Complex.I * ↑Real.pi = -(Real.pi * Complex.I) by ring, Complex.exp_neg,
      Complex.exp_pi_mul_I, inv_neg, inv_one]
  refine ⟨r_cut, r, q, by norm_num [r_cut], hq, ?_⟩
  rw [cutoffPureStructureFactor_def, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three,
    Fin.sum_univ_three]
  simp only [hnorm01, hnorm10, hnorm12, hnorm21, hnorm02, hnorm20, ↓reduceIte, sub_self, norm_zero,
    show (0 : ℝ) < r_cut by norm_num [r_cut], inner_zero_right, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, hi01, hi10, hi12, hi21, hexp_neg_pi, hexp_pi]
  norm_num

/-- Three-dimensional uniform unit-sphere average of a plane wave:
$\int_{\mathbb{S}^2} \mathrm{e}^{-\mathrm{i}\,q(\bm{u}\cdot\bm{r})}\,\mathrm{d}\sigma(\bm{u}) =
  \mathrm{sinc}(q \lvert\bm{r}\rvert)$. -/
theorem sphericalAverage_exp_neg_I_inner
    (q_mag : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        Complex.exp (-Complex.I * ↑(inner ℝ (q_mag • (u : EuclideanSpace ℝ (Fin 3))) r))
        ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))) =
      (Real.sinc (q_mag * ‖r‖) : ℂ) := by
  let μs := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
  have _ : IsProbabilityMeasure μs := inferInstance
  have hrew : (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        Complex.exp (-Complex.I * ↑(inner ℝ (q_mag • (u : EuclideanSpace ℝ (Fin 3))) r))) =
      fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        (fun x : ℝ ↦ Complex.exp (-Complex.I * ↑(q_mag * x)))
          ⟪r, (u : EuclideanSpace ℝ (Fin 3))⟫ := by
    ext u; rw [inner_smul_left, real_inner_comm]; push_cast; rfl
  rw [hrew]
  have hm_lin : AEMeasurable (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      ⟪r, (u : EuclideanSpace ℝ (Fin 3))⟫) μs :=
    (Continuous.inner continuous_const continuous_subtype_val).measurable.aemeasurable
  have hg_cont : Continuous (fun x : ℝ ↦ Complex.exp (-Complex.I * ↑(q_mag * x))) := by fun_prop
  rw [← integral_map hm_lin hg_cont.aestronglyMeasurable]
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hhd : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by rw [hfin]; norm_num
  have hmap := TauCeti.Probability.map_inner_uniformSphereMeasure hhd r
  simp only [hfin] at hmap
  norm_num [TauCeti.Probability.betaMeasure_one_one] at hmap
  rw [hmap, integral_map (by fun_prop) hg_cont.aestronglyMeasurable]
  have hu : TauCeti.Probability.uniformMeasure (0 : ℝ) 1 =
      MeasureTheory.volume.restrict (Set.Ioc 0 1) := by
    simp [TauCeti.Probability.uniformMeasure_eq_smul]
  rw [hu, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rcases eq_or_ne (q_mag * ‖r‖) 0 with h0 | hne
  · have hq0 : ∀ x : ℝ, q_mag * (‖r‖ * (-1 + 2 * x)) = 0 := fun x ↦ by
      calc q_mag * (‖r‖ * (-1 + 2 * x)) = (q_mag * ‖r‖) * (-1 + 2 * x) := by ring
        _ = 0 := by rw [h0, zero_mul]
    simp [hq0, h0]
  · let a : ℝ := q_mag * ‖r‖
    have ha_ne : a ≠ 0 := hne
    let c : ℂ := -Complex.I * (2 * (a : ℂ))
    have hc_ne : c ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
        (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr ha_ne))
    have hfun_eq : (fun x : ℝ ↦ Complex.exp (-Complex.I * ↑(q_mag * (‖r‖ * (-1 + 2 * x))))) =
        fun x : ℝ ↦ Complex.exp ((a : ℂ) * Complex.I + c * (x : ℂ)) := by
      ext x; congr 1; dsimp only [c, a]; push_cast; ring
    rw [hfun_eq]
    let F : ℝ → ℂ := fun x ↦ Complex.exp ((a : ℂ) * Complex.I + c * (x : ℂ)) / c
    have hderiv : ∀ x : ℝ, HasDerivAt F (Complex.exp ((a : ℂ) * Complex.I + c * (x : ℂ))) x :=
      fun x ↦ by
        have hlin : HasDerivAt (fun t : ℝ ↦ (a : ℂ) * Complex.I + c * (t : ℂ)) (0 + c * 1) x :=
          (hasDerivAt_const x ((a : ℂ) * Complex.I)).add
            ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c)
        have hlin' : HasDerivAt (fun t : ℝ ↦ (a : ℂ) * Complex.I + c * (t : ℂ)) c x := by
          simpa using hlin
        refine (hlin'.cexp.div_const c).congr_deriv ?_
        rw [mul_div_cancel_right₀ _ hc_ne]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
      ((by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp ((a : ℂ) * Complex.I + c * (x : ℂ))).intervalIntegrable _ _)]
    dsimp only [F]
    rw [Real.sinc_of_ne_zero hne]
    have h1 : (a : ℂ) * Complex.I + c * ((1 : ℝ) : ℂ) = ↑(-a) * Complex.I := by
      dsimp only [c]; push_cast; ring
    have h0 : (a : ℂ) * Complex.I + c * ((0 : ℝ) : ℂ) = (a : ℂ) * Complex.I := by
      dsimp only [c]; push_cast; ring
    rw [h1, h0, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
    simp only [Real.cos_neg, Real.sin_neg]
    have hsin : (((Real.cos a : ℂ) + ↑(-Real.sin a) * Complex.I) -
        ((Real.cos a : ℂ) + (Real.sin a : ℂ) * Complex.I)) =
        -2 * (Real.sin a : ℂ) * Complex.I := by push_cast; ring
    rw [← sub_div, hsin]
    have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_ne
    dsimp only [c, a]
    rw [Complex.ofReal_div]
    field_simp [haC]

/-- Angularly averaged (Debye isotropic) single-species static structure factor
$$S(q) = \frac{1}{N} \sum_{i=1}^{N} \sum_{j=1}^{N}
  \mathrm{sinc}\!\left(q \lvert \bm{r}_i - \bm{r}_j \rvert\right)$$
over wavevector magnitude `q_mag`. -/
noncomputable def isotropicStructureFactor {N : ℕ}
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (q_mag : ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N, Real.sinc (q_mag * ‖r i - r j‖)

theorem isotropicStructureFactor_def {N : ℕ}
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (q_mag : ℝ) :
    isotropicStructureFactor r q_mag =
      (1 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N, Real.sinc (q_mag * ‖r i - r j‖) := by rfl

@[simp]
theorem isotropicStructureFactor_zero_mag {N : ℕ} (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    isotropicStructureFactor r 0 = (N : ℝ) := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [isotropicStructureFactor_def]
  · have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    simp [isotropicStructureFactor_def]
    field_simp [hN']

/-- **Isotropic Angular Averaging of the Structure Factor**: integrating
`pureStructureFactor r (q_mag • u)` over the unit sphere `Metric.sphere 0 1` with respect to
`TauCeti.Probability.uniformSphereMeasure` yields the smooth Debye formula
`isotropicStructureFactor r q_mag`. -/
theorem sphericalAverage_pureStructureFactor {N : ℕ}
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (q_mag : ℝ) :
    (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        pureStructureFactor r (q_mag • (u : EuclideanSpace ℝ (Fin 3)))
        ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))) =
      isotropicStructureFactor r q_mag := by
  let μs := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
  have _ : IsProbabilityMeasure μs := inferInstance
  apply Complex.ofReal_injective
  have hint_c :
      (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          (pureStructureFactor r (q_mag • (u : EuclideanSpace ℝ (Fin 3))) : ℂ) ∂μs) =
        ((∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          pureStructureFactor r (q_mag • (u : EuclideanSpace ℝ (Fin 3))) ∂μs : ℝ) : ℂ) :=
    integral_complex_ofReal
  rw [← hint_c]
  simp_rw [ofReal_pureStructureFactor_eq_double_sum]
  rw [integral_const_mul]
  have hint_pair : ∀ i j : Fin N,
      Integrable (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        Complex.exp (-Complex.I * ↑(inner ℝ (q_mag • (u : EuclideanSpace ℝ (Fin 3)))
          (r i - r j)))) μs :=
    fun i j ↦ (by fun_prop : Continuous fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      Complex.exp (-Complex.I * ↑(inner ℝ (q_mag • (u : EuclideanSpace ℝ (Fin 3)))
        (r i - r j)))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint_pair i j]
  have hinner_sum : (∑ i : Fin N, ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        (∑ j : Fin N, Complex.exp (-Complex.I *
          ↑(inner ℝ (q_mag • (u : EuclideanSpace ℝ (Fin 3))) (r i - r j)))) ∂μs) =
      ∑ i : Fin N, ∑ j : Fin N, (Real.sinc (q_mag * ‖r i - r j‖) : ℂ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ hint_pair i j]
    exact Finset.sum_congr rfl fun j _ ↦ sphericalAverage_exp_neg_I_inner q_mag (r i - r j)
  rw [hinner_sum, isotropicStructureFactor_def]
  push_cast; rfl

end Papers.arxiv_2204_13241
