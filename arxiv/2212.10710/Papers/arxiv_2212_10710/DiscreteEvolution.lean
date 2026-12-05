module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki, "Quantum vs classical birth and
   death processes; exactly solvable examples", arXiv:2212.10710,
   https://arxiv.org/abs/2212.10710v1, DOI: https://doi.org/10.1063/5.0161779. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_10710.ContinuousEvolution
public import Papers.arxiv_2212_10710.DiscreteProcess

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Multi-Step Discrete Evolution, Spectral Expansion, Ergodicity, and Timescale Rescaling

Formalization of the multi-step discrete-time probability evolution `𝒫ᵈ(x; ℓ)` and transition
probabilities `𝒫ᵈ(x, y; ℓ)`, spectral expansion formulas, discrete Chapman–Kolmogorov semigroup
equations, probability conservation, ergodic convergence to the stationary distribution `π(x)` on
both `Fin (N + 1)` and `ℕ`, and Section 5.2 continuous-to-discrete timescale rescaling `b = t_S B`,
`d = t_S D` together with semi-infinite rate unboundedness for `arXiv:2212.10710`
(`arXiv:2212.10710v1`), verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_10710.finDiscreteEvolution`,
  `Papers.arxiv_2212_10710.finDiscreteTransition`: finite multi-step probability evolution
  `𝒫ᵈ(x; ℓ) = (K^ℓ P₀)(x)` and transition matrix `(K^ℓ)_{x,y}`, together with
  `finDiscreteEvolution_succ`, `finDiscreteTransition_chapman_kolmogorov`,
  `finDiscreteEvolution_nonneg`, `finDiscreteEvolution_sum_eq_one`,
  `finDiscreteTransition_eq_spectral`, `finDiscreteEvolution_eq_spectral`,
  `finDiscreteTransition_tendsto`, and `finDiscreteEvolution_tendsto`.
* `Papers.arxiv_2212_10710.natDiscreteEvolution`,
  `Papers.arxiv_2212_10710.natDiscreteTransition`: semi-infinite spectral probability evolution
  and transition kernel on `ℓ²(ℕ, ℝ)`, together with `natDiscreteEvolution_summable`,
  `natDiscreteTransition_summable`, `natDiscreteEvolution_zero`, `natDiscreteTransition_zero`,
  `natDiscreteEvolution_succ`, `natDiscreteTransition_chapman_kolmogorov`,
  `natDiscreteEvolution_eq_tsum_transition`, `natDiscreteTransition_hasSum`,
  `natDiscreteEvolution_hasSum`, `natDiscreteEvolution_tendsto`, and
  `natDiscreteTransition_tendsto`.
* `Papers.arxiv_2212_10710.IsFinBirthDeathRates.const_mul`,
  `Papers.arxiv_2212_10710.rescaled_sum_lt_one_iff_sup'`,
  `Papers.arxiv_2212_10710.isFinDiscreteBirthDeathRates_rescale`,
  `Papers.arxiv_2212_10710.finPhi0_rescale`,
  `Papers.arxiv_2212_10710.finStationaryDist_rescale`,
  `Papers.arxiv_2212_10710.finDiscreteHamiltonian_rescale`,
  `Papers.arxiv_2212_10710.finEigenvalue_rescale`,
  `Papers.arxiv_2212_10710.finPhiHat_rescale`,
  `Papers.arxiv_2212_10710.finHilbertBasis_rescale`,
  `Papers.arxiv_2212_10710.charlier_rates_sum_not_bddAbove`,
  `Papers.arxiv_2212_10710.charlier_rates_no_timescale_bound`,
  `Papers.arxiv_2212_10710.charlier_rates_no_discrete_rescale`: timescale rescaling `b = t_S B`,
  `d = t_S D` and Charlier unboundedness obstruction.

## Source correspondence

* `main.tex` (`arXiv:2212.10710v1`):
  - Section 3, `\eqref{nextstep}`–`\eqref{Kbdproconv}`:
    `finDiscreteEvolution`, `finDiscreteTransition`, `finDiscreteEvolution_succ`,
    `finDiscreteEvolution_eq_sum_transition`, `finDiscreteEvolution_nonneg`,
    `finDiscreteEvolution_sum`, `finDiscreteEvolution_sum_eq_one`,
    `finDiscreteTransition_chapman_kolmogorov`.
  - Section 3 (`\label{theo2}`, `\eqref{ctbdsol2}`–`\eqref{ltrpr}`, lines 595–619):
    `finDiscreteEvolution_eq_spectral`, `finDiscreteTransition_eq_spectral`,
    `finDiscreteEvolution_tendsto`, `finDiscreteTransition_tendsto`,
    `natDiscreteEvolution`, `natDiscreteTransition`, `natDiscreteEvolution_summable`,
    `natDiscreteTransition_summable`, `natDiscreteEvolution_zero`, `natDiscreteTransition_zero`,
    `natDiscreteEvolution_succ`, `natDiscreteTransition_chapman_kolmogorov`,
    `natDiscreteEvolution_eq_tsum_transition`, `natDiscreteTransition_hasSum`,
    `natDiscreteEvolution_hasSum`, `natDiscreteEvolution_tendsto`,
    `natDiscreteTransition_tendsto`.
  - Section 5.2 (`\label{sec:dBDex}`, `\eqref{bdts}`–`\eqref{cdErel}`, lines 857–876):
    `rescaled_sum_lt_one_iff_sup'`, `isFinDiscreteBirthDeathRates_rescale`,
    `finPhi0_rescale`, `finNormConst0_rescale`, `finStationaryDist_rescale`,
    `finDiscreteHamiltonian_rescale`, `finEigenvalue_rescale`, `finPhiHat_rescale`,
    `finHilbertBasis_rescale`, `natPhi0_rescale`, `natNormConst0_rescale`,
    `natStationaryDist_rescale`, `natDiscreteHamiltonianApply_rescale`,
    `charlier_rates_sum_not_bddAbove`, `charlier_rates_no_timescale_bound`,
    `charlier_rates_no_discrete_rescale`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_10710

open Finset Filter
open scoped ENNReal BigOperators Matrix Topology RealInnerProductSpace

/-! ### Section 1: Multi-Step Finite Discrete Evolution and Spectral Expansion -/

/-- Multi-step discrete-time probability distribution `𝒫ᵈ(x; ℓ) = (K^ℓ P₀)(x)` on `Fin (N + 1)`. -/
def finDiscreteEvolution {N : ℕ} (b d : Fin (N + 1) → ℝ) (P0 : Fin (N + 1) → ℝ) (ℓ : ℕ) :
    Fin (N + 1) → ℝ :=
  (finTransitionMatrix b d ^ ℓ) *ᵥ P0

theorem finDiscreteEvolution_def {N : ℕ} (b d : Fin (N + 1) → ℝ) (P0 : Fin (N + 1) → ℝ) :
    finDiscreteEvolution b d P0 = fun ℓ ↦ (finTransitionMatrix b d ^ ℓ) *ᵥ P0 := by
  rfl

@[simp]
theorem finDiscreteEvolution_apply {N : ℕ} (b d : Fin (N + 1) → ℝ) (P0 : Fin (N + 1) → ℝ)
    (ℓ : ℕ) (x : Fin (N + 1)) :
    finDiscreteEvolution b d P0 ℓ x = ((finTransitionMatrix b d ^ ℓ) *ᵥ P0) x := by
  rfl

/-- Multi-step discrete-time transition probability `𝒫ᵈ(x, y; ℓ) = (K^ℓ)_{x,y}` on
`Fin (N + 1)`. -/
def finDiscreteTransition {N : ℕ} (b d : Fin (N + 1) → ℝ) (ℓ : ℕ) (x y : Fin (N + 1)) : ℝ :=
  (finTransitionMatrix b d ^ ℓ) x y

theorem finDiscreteTransition_def {N : ℕ} (b d : Fin (N + 1) → ℝ) :
    finDiscreteTransition b d = fun ℓ x y ↦ (finTransitionMatrix b d ^ ℓ) x y := by
  rfl

@[simp]
theorem finDiscreteTransition_apply {N : ℕ} (b d : Fin (N + 1) → ℝ) (ℓ : ℕ)
    (x y : Fin (N + 1)) :
    finDiscreteTransition b d ℓ x y = (finTransitionMatrix b d ^ ℓ) x y := by
  rfl

/-- Initial distribution `𝒫ᵈ(·; 0) = P₀` at step `ℓ = 0`. -/
@[simp]
theorem finDiscreteEvolution_zero {N : ℕ} (b d : Fin (N + 1) → ℝ) (P0 : Fin (N + 1) → ℝ) :
    finDiscreteEvolution b d P0 0 = P0 := by
  simp [finDiscreteEvolution_def]

/-- Initial transition matrix `𝒫ᵈ(x, y; 0) = δ_{x,y}` at step `ℓ = 0`. -/
theorem finDiscreteTransition_zero {N : ℕ} (b d : Fin (N + 1) → ℝ) (x y : Fin (N + 1)) :
    finDiscreteTransition b d 0 x y = if x = y then 1 else 0 := by
  simp [Matrix.one_apply]

/-- Single-step transition probability `𝒫ᵈ(x, y; 1) = K_{x,y}`. -/
theorem finDiscreteTransition_one {N : ℕ} (b d : Fin (N + 1) → ℝ) (x y : Fin (N + 1)) :
    finDiscreteTransition b d 1 x y = finTransitionMatrix b d x y := by
  simp

/-- One-step Markov evolution `𝒫ᵈ(·; ℓ + 1) = K 𝒫ᵈ(·; ℓ)` on `Fin (N + 1)`. -/
theorem finDiscreteEvolution_succ {N : ℕ} (b d : Fin (N + 1) → ℝ) (P0 : Fin (N + 1) → ℝ)
    (ℓ : ℕ) :
    finDiscreteEvolution b d P0 (ℓ + 1) =
      finTransitionMatrix b d *ᵥ finDiscreteEvolution b d P0 ℓ := by
  change (finTransitionMatrix b d ^ (ℓ + 1)) *ᵥ P0 =
    finTransitionMatrix b d *ᵥ ((finTransitionMatrix b d ^ ℓ) *ᵥ P0)
  rw [pow_succ', ← Matrix.mulVec_mulVec]

/-- Initial-value matrix-power expansion `𝒫ᵈ(x; ℓ) = ∑_y 𝒫ᵈ(x, y; ℓ) P₀(y)` on `Fin (N + 1)`. -/
theorem finDiscreteEvolution_eq_sum_transition {N : ℕ} (b d : Fin (N + 1) → ℝ)
    (P0 : Fin (N + 1) → ℝ) (ℓ : ℕ) (x : Fin (N + 1)) :
    finDiscreteEvolution b d P0 ℓ x =
      ∑ y : Fin (N + 1), finDiscreteTransition b d ℓ x y * P0 y := by
  rfl

/-- Discrete Chapman–Kolmogorov equation
`𝒫ᵈ(x, y; ℓ₁ + ℓ₂) = ∑_z 𝒫ᵈ(x, z; ℓ₁) 𝒫ᵈ(z, y; ℓ₂)` on `Fin (N + 1)`. -/
theorem finDiscreteTransition_chapman_kolmogorov {N : ℕ} (b d : Fin (N + 1) → ℝ)
    (ℓ₁ ℓ₂ : ℕ) (x y : Fin (N + 1)) :
    finDiscreteTransition b d (ℓ₁ + ℓ₂) x y =
      ∑ z : Fin (N + 1),
        finDiscreteTransition b d ℓ₁ x z * finDiscreteTransition b d ℓ₂ z y := by
  simp only [finDiscreteTransition_apply, pow_add, Matrix.mul_apply]

/-- Entrywise nonnegativity `𝒫ᵈ(x, y; ℓ) ≥ 0` for all `ℓ : ℕ` under
`IsFinDiscreteBirthDeathRates`. -/
theorem finDiscreteTransition_nonneg {N : ℕ} {b d : Fin (N + 1) → ℝ}
    (hbd : IsFinDiscreteBirthDeathRates b d) (ℓ : ℕ) (x y : Fin (N + 1)) :
    0 ≤ finDiscreteTransition b d ℓ x y := by
  induction ℓ generalizing x y with
  | zero => rw [finDiscreteTransition_zero]; split_ifs <;> norm_num
  | succ m ih =>
    rw [show m + 1 = 1 + m by omega, finDiscreteTransition_chapman_kolmogorov]
    refine Finset.sum_nonneg fun z _ ↦ mul_nonneg ?_ (ih z y)
    rw [finDiscreteTransition_one]; exact finTransitionMatrix_nonneg hbd x z

/-- Nonnegativity `𝒫ᵈ(x; ℓ) ≥ 0` for any nonnegative initial distribution `P₀ ≥ 0`. -/
theorem finDiscreteEvolution_nonneg {N : ℕ} {b d : Fin (N + 1) → ℝ}
    (hbd : IsFinDiscreteBirthDeathRates b d) {P0 : Fin (N + 1) → ℝ}
    (hP0 : ∀ x : Fin (N + 1), 0 ≤ P0 x) (ℓ : ℕ) (x : Fin (N + 1)) :
    0 ≤ finDiscreteEvolution b d P0 ℓ x := by
  rw [finDiscreteEvolution_eq_sum_transition]
  exact Finset.sum_nonneg fun y _ ↦ mul_nonneg (finDiscreteTransition_nonneg hbd ℓ x y) (hP0 y)

/-- Column stochasticity `∑_x 𝒫ᵈ(x, y; ℓ) = 1` of the `ℓ`-step transition matrix. -/
theorem finDiscreteTransition_col_sum {N : ℕ} {b d : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates b d) (ℓ : ℕ) (y : Fin (N + 1)) :
    ∑ x : Fin (N + 1), finDiscreteTransition b d ℓ x y = 1 := by
  induction ℓ generalizing y with
  | zero => simp [Matrix.one_apply]
  | succ m ih =>
    simp_rw [show m + 1 = 1 + m by omega, finDiscreteTransition_chapman_kolmogorov,
      finDiscreteTransition_one]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, finTransitionMatrix_col_sum hBD, one_mul]
    exact ih y

/-- Conservation of total mass `∑_x 𝒫ᵈ(x; ℓ) = ∑_x P₀(x)` on `Fin (N + 1)`. -/
theorem finDiscreteEvolution_sum {N : ℕ} {b d : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates b d) (P0 : Fin (N + 1) → ℝ) (ℓ : ℕ) :
    (∑ x : Fin (N + 1), finDiscreteEvolution b d P0 ℓ x) = ∑ x : Fin (N + 1), P0 x := by
  simp_rw [finDiscreteEvolution_eq_sum_transition]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, finDiscreteTransition_col_sum hBD, one_mul]

/-- Total probability conservation `∑_x 𝒫ᵈ(x; ℓ) = 1` for normalized `P₀` on `Fin (N + 1)`. -/
theorem finDiscreteEvolution_sum_eq_one {N : ℕ} {b d : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates b d) {P0 : Fin (N + 1) → ℝ}
    (hP0 : ∑ x : Fin (N + 1), P0 x = 1) (ℓ : ℕ) :
    ∑ x : Fin (N + 1), finDiscreteEvolution b d P0 ℓ x = 1 := by
  rw [finDiscreteEvolution_sum hBD P0 ℓ, hP0]

private lemma finPhiHat_zero_ne_zero {N : ℕ} {b d : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates b d) (x : Fin (N + 1)) :
    finPhiHat b d hBD 0 x ≠ 0 := by
  rw [finPhiHat_zero_apply hBD x]
  exact mul_ne_zero (finNormConst0_pos b d).ne' (finPhi0_pos hBD x).ne'

/-- Spectral decomposition of the `ℓ`-step finite transition probability matrix
`𝒫ᵈ(x, y; ℓ) = φ̂₀(x) φ̂₀(y)⁻¹ ∑_n κ(n)^ℓ φ̂_n(x) φ̂_n(y)`. -/
theorem finDiscreteTransition_eq_spectral {N : ℕ} {b d : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates b d) (ℓ : ℕ) (x y : Fin (N + 1)) :
    finDiscreteTransition b d ℓ x y =
      finPhiHat b d hBD 0 x * (finPhiHat b d hBD 0 y)⁻¹ *
        ∑ n : Fin (N + 1),
          finDiscreteKappa b d hBD n ^ ℓ * finPhiHat b d hBD n x * finPhiHat b d hBD n y := by
  induction ℓ generalizing x y with
  | zero =>
    simp only [pow_zero, one_mul, finDiscreteTransition_zero, finPhiHat_complete hBD x y]
    by_cases hxy : x = y
    · subst hxy; simp [mul_inv_cancel₀ (finPhiHat_zero_ne_zero hBD x)]
    · simp [hxy]
  | succ m ih =>
    rw [show m + 1 = 1 + m by omega, finDiscreteTransition_chapman_kolmogorov]
    have hstep : ∀ z : Fin (N + 1),
        finDiscreteTransition b d 1 x z * finDiscreteTransition b d m z y =
          finPhiHat b d hBD 0 x * (finPhiHat b d hBD 0 y)⁻¹ *
            ∑ n : Fin (N + 1), ∑ k : Fin (N + 1),
              finDiscreteKappa b d hBD n * finDiscreteKappa b d hBD k ^ m *
                finPhiHat b d hBD n x * finPhiHat b d hBD k y *
                (finPhiHat b d hBD n z * finPhiHat b d hBD k z) := fun z ↦ by
      rw [finDiscreteTransition_one, finTransitionMatrix_eq_spectral hBD x z, ih z y]
      have hz0 : finPhiHat b d hBD 0 z ≠ 0 := finPhiHat_zero_ne_zero hBD z
      calc (finPhiHat b d hBD 0 x *
              (∑ n, finDiscreteKappa b d hBD n * finPhiHat b d hBD n x * finPhiHat b d hBD n z) *
              (finPhiHat b d hBD 0 z)⁻¹) *
            (finPhiHat b d hBD 0 z * (finPhiHat b d hBD 0 y)⁻¹ *
              ∑ k, finDiscreteKappa b d hBD k ^ m * finPhiHat b d hBD k z * finPhiHat b d hBD k y)
          = finPhiHat b d hBD 0 x * (finPhiHat b d hBD 0 y)⁻¹ *
              ((finPhiHat b d hBD 0 z)⁻¹ * finPhiHat b d hBD 0 z) *
              ((∑ n, finDiscreteKappa b d hBD n * finPhiHat b d hBD n x * finPhiHat b d hBD n z) *
                ∑ k, finDiscreteKappa b d hBD k ^ m *
                  finPhiHat b d hBD k z * finPhiHat b d hBD k y) := by ring
        _ = _ := by
            rw [inv_mul_cancel₀ hz0, mul_one, Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
    simp_rw [hstep, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, finPhiHat_orthonormal hBD n]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [pow_add, pow_one]

/-- Spectral expansion `𝒫ᵈ(x; ℓ) = φ̂₀(x) ∑_n c_n κ(n)^ℓ φ̂_n(x)` of the finite discrete-time
probability evolution. -/
theorem finDiscreteEvolution_eq_spectral {N : ℕ} {b d : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates b d) (P0 : Fin (N + 1) → ℝ) (ℓ : ℕ) (x : Fin (N + 1)) :
    finDiscreteEvolution b d P0 ℓ x =
      finPhiHat b d hBD 0 x *
        ∑ n : Fin (N + 1),
          finClassicalCoeff b d hBD P0 n * finDiscreteKappa b d hBD n ^ ℓ *
            finPhiHat b d hBD n x := by
  rw [finDiscreteEvolution_eq_sum_transition]
  simp_rw [finDiscreteTransition_eq_spectral hBD ℓ x, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [finClassicalCoeff_apply, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by ring

/-- Ergodic convergence `lim_{ℓ → ∞} 𝒫ᵈ(x, y; ℓ) = π(x)` of the finite discrete transition
probabilities under `IsFinDiscreteBirthDeathRates`. -/
theorem finDiscreteTransition_tendsto {N : ℕ} {b d : Fin (N + 1) → ℝ}
    (hbd : IsFinDiscreteBirthDeathRates b d) (x y : Fin (N + 1)) :
    Tendsto (fun ℓ : ℕ ↦ finDiscreteTransition b d ℓ x y)
      atTop (𝓝 (finStationaryDist b d x)) := by
  let hBD := hbd.toIsFinBirthDeathRates
  have heq : (fun ℓ : ℕ ↦ finDiscreteTransition b d ℓ x y) = fun ℓ ↦
      finPhiHat b d hBD 0 x * (finPhiHat b d hBD 0 y)⁻¹ *
        ∑ n : Fin (N + 1),
          finDiscreteKappa b d hBD n ^ ℓ * finPhiHat b d hBD n x * finPhiHat b d hBD n y :=
    funext fun ℓ ↦ finDiscreteTransition_eq_spectral hBD ℓ x y
  rw [heq]
  have hlim_sum : Tendsto
      (fun ℓ : ℕ ↦ ∑ n : Fin (N + 1),
        finDiscreteKappa b d hBD n ^ ℓ * finPhiHat b d hBD n x * finPhiHat b d hBD n y)
      atTop (𝓝 (∑ n : Fin (N + 1),
        if n = 0 then finPhiHat b d hBD 0 x * finPhiHat b d hBD 0 y else 0)) := by
    refine tendsto_finsetSum _ fun n _ ↦ ?_
    by_cases hn : n = 0
    · subst hn; simp
    · simp only [hn, ↓reduceIte]
      have hpow := tendsto_pow_atTop_nhds_zero_of_abs_lt_one (finDiscreteKappa_abs_lt_one hbd hn)
      simpa using (hpow.mul_const (finPhiHat b d hBD n x)).mul_const (finPhiHat b d hBD n y)
  have hval : finPhiHat b d hBD 0 x * (finPhiHat b d hBD 0 y)⁻¹ *
      (∑ n : Fin (N + 1),
        if n = 0 then finPhiHat b d hBD 0 x * finPhiHat b d hBD 0 y else 0) =
      finStationaryDist b d x := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← finPhiHat_zero_sq hBD]
    calc finPhiHat b d hBD 0 x * (finPhiHat b d hBD 0 y)⁻¹ *
          (finPhiHat b d hBD 0 x * finPhiHat b d hBD 0 y)
        = finPhiHat b d hBD 0 x ^ 2 *
            ((finPhiHat b d hBD 0 y)⁻¹ * finPhiHat b d hBD 0 y) := by ring
      _ = finPhiHat b d hBD 0 x ^ 2 := by
            rw [inv_mul_cancel₀ (finPhiHat_zero_ne_zero hBD y), mul_one]
  rw [← hval]
  exact hlim_sum.const_mul _

/-- Ergodic convergence `lim_{ℓ → ∞} 𝒫ᵈ(x; ℓ) = π(x)` for any normalized initial distribution on
`Fin (N + 1)` under `IsFinDiscreteBirthDeathRates`. -/
theorem finDiscreteEvolution_tendsto {N : ℕ} {b d : Fin (N + 1) → ℝ}
    (hbd : IsFinDiscreteBirthDeathRates b d) {P0 : Fin (N + 1) → ℝ}
    (hP0 : ∑ y : Fin (N + 1), P0 y = 1) (x : Fin (N + 1)) :
    Tendsto (fun ℓ : ℕ ↦ finDiscreteEvolution b d P0 ℓ x)
      atTop (𝓝 (finStationaryDist b d x)) := by
  have heq : (fun ℓ : ℕ ↦ finDiscreteEvolution b d P0 ℓ x) =
      fun ℓ ↦ ∑ y : Fin (N + 1), finDiscreteTransition b d ℓ x y * P0 y :=
    funext fun _ ↦ rfl
  rw [heq, show finStationaryDist b d x = ∑ y : Fin (N + 1), finStationaryDist b d x * P0 y by
    rw [← Finset.mul_sum, hP0, mul_one]]
  exact tendsto_finsetSum _ fun y _ ↦ (finDiscreteTransition_tendsto hbd x y).mul_const (P0 y)

/-! ### Section 2: Semi-Infinite Discrete Evolution on `ℕ` -/

/-- Semi-infinite classical discrete-time evolution
`𝒫ᵈ(x; ℓ) = φ̂₀(x) ∑'_{n : ℕ} c_n (1 - ℰᵈ(n))^ℓ φ̂_n(x)`. -/
def natDiscreteEvolution (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    (E : ℕ → ℝ) (P0 : ℕ → ℝ) (ℓ : ℕ) (x : ℕ) : ℝ :=
  phiHat 0 x * ∑' n : ℕ, natClassicalCoeff phiHat P0 n * (1 - E n) ^ ℓ * phiHat n x

theorem natDiscreteEvolution_def (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    (E : ℕ → ℝ) (P0 : ℕ → ℝ) :
    natDiscreteEvolution phiHat E P0 = fun ℓ x ↦
      phiHat 0 x * ∑' n : ℕ, natClassicalCoeff phiHat P0 n * (1 - E n) ^ ℓ * phiHat n x := by
  rfl

@[simp]
theorem natDiscreteEvolution_apply (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    (E : ℕ → ℝ) (P0 : ℕ → ℝ) (ℓ : ℕ) (x : ℕ) :
    natDiscreteEvolution phiHat E P0 ℓ x =
      phiHat 0 x * ∑' n : ℕ, natClassicalCoeff phiHat P0 n * (1 - E n) ^ ℓ * phiHat n x := by
  rfl

/-- Semi-infinite classical discrete-time transition kernel
`𝒫ᵈ(x, y; ℓ) = φ̂₀(x) φ̂₀(y)⁻¹ ∑'_{n : ℕ} (1 - ℰᵈ(n))^ℓ φ̂_n(x) φ̂_n(y)`. -/
def natDiscreteTransition (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    (E : ℕ → ℝ) (ℓ : ℕ) (x y : ℕ) : ℝ :=
  phiHat 0 x * (phiHat 0 y)⁻¹ * ∑' n : ℕ, (1 - E n) ^ ℓ * phiHat n x * phiHat n y

theorem natDiscreteTransition_def (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    (E : ℕ → ℝ) :
    natDiscreteTransition phiHat E = fun ℓ x y ↦
      phiHat 0 x * (phiHat 0 y)⁻¹ * ∑' n : ℕ, (1 - E n) ^ ℓ * phiHat n x * phiHat n y := by
  rfl

@[simp]
theorem natDiscreteTransition_apply (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    (E : ℕ → ℝ) (ℓ : ℕ) (x y : ℕ) :
    natDiscreteTransition phiHat E ℓ x y =
      phiHat 0 x * (phiHat 0 y)⁻¹ * ∑' n : ℕ, (1 - E n) ^ ℓ * phiHat n x * phiHat n y := by
  rfl

private lemma realVertexKet_eq_single (x : ℕ) : realVertexKet x = lp.single 2 x (1 : ℝ) := by
  refine lp.ext (funext fun y ↦ ?_)
  by_cases hy : y = x
  · subst hy; simp
  · rw [realVertexKet_apply_of_ne hy, lp.single_apply, Pi.single_eq_of_ne hy]

private lemma inner_realVertexKet_right (u : lp (fun _ : ℕ ↦ ℝ) 2) (x : ℕ) :
    ⟪u, realVertexKet x⟫ = u x := by rw [realVertexKet_eq_single, lp.inner_single_right]; simp

private lemma inner_realVertexKet_left (x : ℕ) (u : lp (fun _ : ℕ ↦ ℝ) 2) :
    ⟪realVertexKet x, u⟫ = u x := by rw [realVertexKet_eq_single, lp.inner_single_left]; simp

private lemma repr_realVertexKet_apply (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    (x n : ℕ) : phiHat.repr (realVertexKet x) n = phiHat n x := by
  rw [phiHat.repr_apply_apply, inner_realVertexKet_right]

private lemma holderConjugate_two_two :
    Real.HolderConjugate (2 : ℝ≥0∞).toReal (2 : ℝ≥0∞).toReal := by
  rw [Real.holderConjugate_iff]; norm_num

private lemma lp2_summable_mul (u w : lp (fun _ : ℕ ↦ ℝ) 2) :
    Summable fun i : ℕ ↦ u i * w i :=
  Summable.of_norm <| by simpa [norm_mul] using lp.summable_mul holderConjugate_two_two u w

private lemma natClassicalCoeff_eq_repr (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    {P0 : ℕ → ℝ} (hP0_l2 : Memℓp (fun x ↦ P0 x / phiHat 0 x) 2) (n : ℕ) :
    natClassicalCoeff phiHat P0 n = phiHat.repr ⟨fun x ↦ P0 x / phiHat 0 x, hP0_l2⟩ n := by
  rw [phiHat.repr_apply_apply, lp.inner_eq_tsum, natClassicalCoeff_apply]
  exact tsum_congr fun x ↦ by
    change phiHat n x * (phiHat 0 x)⁻¹ * P0 x = (P0 x / phiHat 0 x) * phiHat n x; ring

private lemma abs_one_sub_pow_le_one {a : ℝ} (ha0 : 0 ≤ a) (ha2 : a ≤ 2) (ℓ : ℕ) :
    |(1 - a) ^ ℓ| ≤ 1 := by
  rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩)

private lemma memℓp_pow_mul {E : ℕ → ℝ} (hE0 : ∀ n, 0 ≤ E n) (hE2 : ∀ n, E n ≤ 2)
    (ℓ : ℕ) (c : lp (fun _ : ℕ ↦ ℝ) 2) : Memℓp (fun n : ℕ ↦ (1 - E n) ^ ℓ * c n) 2 := by
  have hc : Memℓp (fun n : ℕ ↦ c n) 2 := lp.memℓp c
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hc ⊢
  refine hc.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) fun n ↦ ?_
  gcongr; rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (abs_one_sub_pow_le_one (hE0 n) (hE2 n) ℓ)

private def diagPowLp {E : ℕ → ℝ} (hE0 : ∀ n, 0 ≤ E n) (hE2 : ∀ n, E n ≤ 2)
    (ℓ : ℕ) (c : lp (fun _ : ℕ ↦ ℝ) 2) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨fun n ↦ (1 - E n) ^ ℓ * c n, memℓp_pow_mul hE0 hE2 ℓ c⟩

@[simp] private lemma diagPowLp_apply {E : ℕ → ℝ} (hE0 : ∀ n, 0 ≤ E n) (hE2 : ∀ n, E n ≤ 2)
    (ℓ : ℕ) (c : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    diagPowLp hE0 hE2 ℓ c n = (1 - E n) ^ ℓ * c n := rfl

private def discreteSpectralPow (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    {E : ℕ → ℝ} (hE0 : ∀ n, 0 ≤ E n) (hE2 : ∀ n, E n ≤ 2) (ℓ : ℕ)
    (u : lp (fun _ : ℕ ↦ ℝ) 2) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  phiHat.repr.symm (diagPowLp hE0 hE2 ℓ (phiHat.repr u))

private lemma repr_discreteSpectralPow (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    {E : ℕ → ℝ} (hE0 : ∀ n, 0 ≤ E n) (hE2 : ∀ n, E n ≤ 2) (ℓ : ℕ)
    (u : lp (fun _ : ℕ ↦ ℝ) 2) :
    phiHat.repr (discreteSpectralPow phiHat hE0 hE2 ℓ u) =
      diagPowLp hE0 hE2 ℓ (phiHat.repr u) :=
  phiHat.repr.apply_symm_apply _

private lemma discreteSpectralPow_apply (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    {E : ℕ → ℝ} (hE0 : ∀ n, 0 ≤ E n) (hE2 : ∀ n, E n ≤ 2) (ℓ : ℕ)
    (u : lp (fun _ : ℕ ↦ ℝ) 2) (x : ℕ) :
    discreteSpectralPow phiHat hE0 hE2 ℓ u x =
      ∑' n : ℕ, phiHat.repr u n * (1 - E n) ^ ℓ * phiHat n x := by
  rw [← inner_realVertexKet_left, ← phiHat.repr.inner_map_map, repr_discreteSpectralPow,
    lp.inner_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  change diagPowLp hE0 hE2 ℓ (phiHat.repr u) n * phiHat.repr (realVertexKet x) n = _
  rw [diagPowLp_apply, repr_realVertexKet_apply]; ring

/-- Summability of the defining series for `natDiscreteEvolution phiHat E P0 ℓ x` whenever
`0 ≤ E n ≤ 2` and `P₀ / φ̂₀ ∈ ℓ²(ℕ)`. -/
theorem natDiscreteEvolution_summable (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    {E : ℕ → ℝ} (hE0 : ∀ n, 0 ≤ E n) (hE2 : ∀ n, E n ≤ 2)
    {P0 : ℕ → ℝ} (hP0_l2 : Memℓp (fun x ↦ P0 x / phiHat 0 x) 2) (ℓ x : ℕ) :
    Summable fun n : ℕ ↦ natClassicalCoeff phiHat P0 n * (1 - E n) ^ ℓ * phiHat n x := by
  let q0 : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun y ↦ P0 y / phiHat 0 y, hP0_l2⟩
  refine (lp2_summable_mul (diagPowLp hE0 hE2 ℓ (phiHat.repr q0))
    (phiHat.repr (realVertexKet x))).congr fun n ↦ ?_
  rw [diagPowLp_apply, repr_realVertexKet_apply]
  have hcoeff := natClassicalCoeff_eq_repr phiHat hP0_l2 n
  dsimp [q0]; rw [← hcoeff]; ring

/-- Summability of the defining series for `natDiscreteTransition phiHat E ℓ x y` whenever
`0 ≤ E n ≤ 2`. -/
theorem natDiscreteTransition_summable (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    {E : ℕ → ℝ} (hE0 : ∀ n, 0 ≤ E n) (hE2 : ∀ n, E n ≤ 2) (ℓ x y : ℕ) :
    Summable fun n : ℕ ↦ (1 - E n) ^ ℓ * phiHat n x * phiHat n y := by
  refine (lp2_summable_mul (diagPowLp hE0 hE2 ℓ (phiHat.repr (realVertexKet y)))
    (phiHat.repr (realVertexKet x))).congr fun n ↦ ?_
  rw [diagPowLp_apply, repr_realVertexKet_apply, repr_realVertexKet_apply]; ring

private lemma natPhiHat_zero_ne_zero {b d : ℕ → ℝ} (hBD : IsSummableNatBirthDeathRates b d)
    {phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)}
    (hphi0 : ∀ x : ℕ, phiHat 0 x = natNormConst0 b d * natPhi0 b d x) (x : ℕ) :
    phiHat 0 x ≠ 0 := by
  rw [hphi0 x]
  exact mul_ne_zero (natNormConst0_pos hBD).ne'
    (natPhi0_pos ((isSummableNatBirthDeathRates_iff b d).mp hBD).1 x).ne'

/-- Initial value `𝒫ᵈ(x; 0) = P₀(x)` of the semi-infinite discrete-time evolution. -/
theorem natDiscreteEvolution_zero {b d : ℕ → ℝ} (hBD : IsSummableNatBirthDeathRates b d)
    {phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)}
    (hphi0 : ∀ x : ℕ, phiHat 0 x = natNormConst0 b d * natPhi0 b d x)
    (E : ℕ → ℝ) {P0 : ℕ → ℝ} (hP0_l2 : Memℓp (fun x ↦ P0 x / phiHat 0 x) 2) (x : ℕ) :
    natDiscreteEvolution phiHat E P0 0 x = P0 x := by
  let q0 : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun y ↦ P0 y / phiHat 0 y, hP0_l2⟩
  have htsum : (∑' n : ℕ, natClassicalCoeff phiHat P0 n * (1 - E n) ^ 0 * phiHat n x) =
      P0 x / phiHat 0 x := by
    have h1 := phiHat.tsum_inner_mul_inner (realVertexKet x) q0
    simp only [inner_realVertexKet_left, ← phiHat.repr_apply_apply] at h1
    exact h1.symm.trans (tsum_congr fun n ↦ by
      rw [pow_zero, mul_one, natClassicalCoeff_eq_repr phiHat hP0_l2 n]
      dsimp [q0]; ring) |>.symm
  rw [natDiscreteEvolution_apply, htsum, mul_div_cancel₀ _ (natPhiHat_zero_ne_zero hBD hphi0 x)]

/-- Initial value `𝒫ᵈ(x, y; 0) = δ_{x,y}` of the semi-infinite discrete transition kernel. -/
theorem natDiscreteTransition_zero {b d : ℕ → ℝ} (hBD : IsSummableNatBirthDeathRates b d)
    {phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)}
    (hphi0 : ∀ x : ℕ, phiHat 0 x = natNormConst0 b d * natPhi0 b d x)
    (E : ℕ → ℝ) (x y : ℕ) :
    natDiscreteTransition phiHat E 0 x y = if x = y then 1 else 0 := by
  rw [natDiscreteTransition_apply]
  have hcomp : (∑' n : ℕ, (1 - E n) ^ 0 * phiHat n x * phiHat n y) =
      if x = y then 1 else 0 := by simpa using (natHilbertBasis_complete phiHat x y).2
  rw [hcomp]
  by_cases hxy : x = y
  · subst hxy; simp [mul_inv_cancel₀ (natPhiHat_zero_ne_zero hBD hphi0 x)]
  · simp [hxy]

/-- One-step recurrence `𝒫ᵈ(x; ℓ + 1) = (K 𝒫ᵈ(·; ℓ))(x)` of the semi-infinite discrete evolution
on `ℕ`. -/
theorem natDiscreteEvolution_succ {b d : ℕ → ℝ} (hBD : IsSummableNatBirthDeathRates b d)
    {phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)}
    (hphi0 : ∀ x : ℕ, phiHat 0 x = natNormConst0 b d * natPhi0 b d x)
    {E : ℕ → ℝ} (hE0 : ∀ n, 0 ≤ E n) (hE2 : ∀ n, E n ≤ 2)
    (heig : ∀ n x : ℕ, natDiscreteHamiltonianApply b d (phiHat n) x = E n * phiHat n x)
    {P0 : ℕ → ℝ} (hP0_l2 : Memℓp (fun x ↦ P0 x / phiHat 0 x) 2) (ℓ x : ℕ) :
    natDiscreteEvolution phiHat E P0 (ℓ + 1) x =
      natTransitionApply b d (natDiscreteEvolution phiHat E P0 ℓ) x := by
  have hRates := ((isSummableNatBirthDeathRates_iff b d).mp hBD).1
  let s : ℕ → ℕ → ℝ := fun y n ↦
    natClassicalCoeff phiHat P0 n * (1 - E n) ^ ℓ * (phiHat 0 y * phiHat n y)
  have hs_sum : ∀ y : ℕ, Summable (s y) := fun y ↦
    ((natDiscreteEvolution_summable phiHat hE0 hE2 hP0_l2 ℓ y).mul_left (phiHat 0 y)).congr
      fun n ↦ by dsimp [s]; ring
  have hs_tsum : ∀ y : ℕ, natDiscreteEvolution phiHat E P0 ℓ y = ∑' n : ℕ, s y n := fun y ↦ by
    rw [natDiscreteEvolution_apply, ← tsum_mul_left]
    exact tsum_congr fun n ↦ by dsimp [s]; ring
  have hite : ∀ f : ℕ → ℝ,
      (if x = 0 then 0 else b (x - 1) * f (x - 1)) =
        (if x = 0 then 0 else b (x - 1)) * f (x - 1) := fun f ↦ by split_ifs <;> ring
  rw [natTransitionApply_apply, hite, hs_tsum x, hs_tsum (x - 1), hs_tsum (x + 1),
    ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
    ← Summable.tsum_add ((hs_sum x).mul_left _) ((hs_sum (x - 1)).mul_left _),
    ← Summable.tsum_add (((hs_sum x).mul_left _).add ((hs_sum (x - 1)).mul_left _))
      ((hs_sum (x + 1)).mul_left _)]
  have hterm : ∀ n : ℕ,
      (1 - b x - d x) * s x n + (if x = 0 then 0 else b (x - 1)) * s (x - 1) n +
        d (x + 1) * s (x + 1) n =
      phiHat 0 x * (natClassicalCoeff phiHat P0 n * (1 - E n) ^ (ℓ + 1) * phiHat n x) := fun n ↦ by
    have hlin : (1 - b x - d x) * s x n + (if x = 0 then 0 else b (x - 1)) * s (x - 1) n +
        d (x + 1) * s (x + 1) n =
        (natClassicalCoeff phiHat P0 n * (1 - E n) ^ ℓ * natNormConst0 b d) *
          natTransitionApply b d (fun y ↦ natPhi0 b d y * phiHat n y) x := by
      rw [natTransitionApply_apply]
      dsimp [s]
      rw [hphi0 x, hphi0 (x - 1), hphi0 (x + 1)]
      split_ifs <;> ring
    have hsym : natSymTransitionApply b d (phiHat n) x = (1 - E n) * phiHat n x := by
      have hdef := natDiscreteHamiltonianApply_def b d (phiHat n)
      have hval : natDiscreteHamiltonianApply b d (phiHat n) x =
          phiHat n x - natSymTransitionApply b d (phiHat n) x := congr_fun hdef x
      linarith [heig n x]
    rw [hlin, natTransitionApply_natPhi0_mul hRates (phiHat n) x, hsym, hphi0 x, pow_succ]
    ring
  simp_rw [hterm, tsum_mul_left]
  rfl

/-- Discrete Chapman–Kolmogorov equation
`𝒫ᵈ(x, y; ℓ₁ + ℓ₂) = ∑'_{z : ℕ} 𝒫ᵈ(x, z; ℓ₁) 𝒫ᵈ(z, y; ℓ₂)` on `ℕ`. -/
theorem natDiscreteTransition_chapman_kolmogorov {b d : ℕ → ℝ}
    (hBD : IsSummableNatBirthDeathRates b d)
    {phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)}
    (hphi0 : ∀ x : ℕ, phiHat 0 x = natNormConst0 b d * natPhi0 b d x)
    {E : ℕ → ℝ} (hE0 : ∀ n, 0 ≤ E n) (hE2 : ∀ n, E n ≤ 2) (ℓ₁ ℓ₂ x y : ℕ) :
    Summable (fun z : ℕ ↦
      natDiscreteTransition phiHat E ℓ₁ x z * natDiscreteTransition phiHat E ℓ₂ z y) ∧
      natDiscreteTransition phiHat E (ℓ₁ + ℓ₂) x y =
        ∑' z : ℕ,
          natDiscreteTransition phiHat E ℓ₁ x z * natDiscreteTransition phiHat E ℓ₂ z y := by
  have htrans_eq : ∀ (m a c : ℕ),
      natDiscreteTransition phiHat E m a c =
        phiHat 0 a * (phiHat 0 c)⁻¹ * discreteSpectralPow phiHat hE0 hE2 m (realVertexKet c) a := by
    intro m a c
    rw [natDiscreteTransition_apply, discreteSpectralPow_apply]
    congr 1; refine tsum_congr fun n ↦ by rw [repr_realVertexKet_apply]; ring
  have hsym_ket : ∀ (m a c : ℕ),
      discreteSpectralPow phiHat hE0 hE2 m (realVertexKet c) a =
        discreteSpectralPow phiHat hE0 hE2 m (realVertexKet a) c := by
    intro m a c
    rw [discreteSpectralPow_apply, discreteSpectralPow_apply]
    refine tsum_congr fun n ↦ by rw [repr_realVertexKet_apply, repr_realVertexKet_apply]; ring
  have hterm : ∀ z : ℕ,
      natDiscreteTransition phiHat E ℓ₁ x z * natDiscreteTransition phiHat E ℓ₂ z y =
        (phiHat 0 x * (phiHat 0 y)⁻¹) *
          (discreteSpectralPow phiHat hE0 hE2 ℓ₁ (realVertexKet x) z *
            discreteSpectralPow phiHat hE0 hE2 ℓ₂ (realVertexKet y) z) := fun z ↦ by
    rw [htrans_eq ℓ₁ x z, htrans_eq ℓ₂ z y, hsym_ket ℓ₁ x z]
    calc (phiHat 0 x * (phiHat 0 z)⁻¹ *
            discreteSpectralPow phiHat hE0 hE2 ℓ₁ (realVertexKet x) z) *
          (phiHat 0 z * (phiHat 0 y)⁻¹ *
            discreteSpectralPow phiHat hE0 hE2 ℓ₂ (realVertexKet y) z)
        = phiHat 0 x * (phiHat 0 y)⁻¹ * ((phiHat 0 z)⁻¹ * phiHat 0 z) *
            (discreteSpectralPow phiHat hE0 hE2 ℓ₁ (realVertexKet x) z *
              discreteSpectralPow phiHat hE0 hE2 ℓ₂ (realVertexKet y) z) := by ring
      _ = _ := by rw [inv_mul_cancel₀ (natPhiHat_zero_ne_zero hBD hphi0 z), mul_one]
  have hsum_z : Summable (fun z : ℕ ↦
      natDiscreteTransition phiHat E ℓ₁ x z * natDiscreteTransition phiHat E ℓ₂ z y) :=
    ((lp2_summable_mul (discreteSpectralPow phiHat hE0 hE2 ℓ₁ (realVertexKet x))
      (discreteSpectralPow phiHat hE0 hE2 ℓ₂ (realVertexKet y))).mul_left
      (phiHat 0 x * (phiHat 0 y)⁻¹)).congr fun z ↦ (hterm z).symm
  refine ⟨hsum_z, ?_⟩
  simp_rw [hterm, tsum_mul_left]
  rw [htrans_eq (ℓ₁ + ℓ₂) x y]
  congr 1
  have hinner_z : (∑' z : ℕ, discreteSpectralPow phiHat hE0 hE2 ℓ₁ (realVertexKet x) z *
      discreteSpectralPow phiHat hE0 hE2 ℓ₂ (realVertexKet y) z) =
      ⟪discreteSpectralPow phiHat hE0 hE2 ℓ₁ (realVertexKet x),
        discreteSpectralPow phiHat hE0 hE2 ℓ₂ (realVertexKet y)⟫ := by
    rw [lp.inner_eq_tsum]; exact tsum_congr fun z ↦ mul_comm _ _
  rw [hinner_z, ← phiHat.repr.inner_map_map, repr_discreteSpectralPow, repr_discreteSpectralPow,
    lp.inner_eq_tsum, discreteSpectralPow_apply]
  refine tsum_congr fun n ↦ ?_
  change phiHat.repr (realVertexKet y) n * (1 - E n) ^ (ℓ₁ + ℓ₂) * phiHat n x =
    diagPowLp hE0 hE2 ℓ₂ (phiHat.repr (realVertexKet y)) n *
      diagPowLp hE0 hE2 ℓ₁ (phiHat.repr (realVertexKet x)) n
  rw [diagPowLp_apply, diagPowLp_apply, repr_realVertexKet_apply phiHat x n, pow_add]
  ring

/-- Transition-kernel superposition `𝒫ᵈ(x; ℓ) = ∑'_{y : ℕ} 𝒫ᵈ(x, y; ℓ) P₀(y)` on `ℕ`. -/
theorem natDiscreteEvolution_eq_tsum_transition
    (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    {E : ℕ → ℝ} (hE0 : ∀ n, 0 ≤ E n) (hE2 : ∀ n, E n ≤ 2)
    {P0 : ℕ → ℝ} (hP0_l2 : Memℓp (fun y ↦ P0 y / phiHat 0 y) 2) (ℓ x : ℕ) :
    Summable (fun y : ℕ ↦ natDiscreteTransition phiHat E ℓ x y * P0 y) ∧
      natDiscreteEvolution phiHat E P0 ℓ x =
        ∑' y : ℕ, natDiscreteTransition phiHat E ℓ x y * P0 y := by
  let q0 : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun y ↦ P0 y / phiHat 0 y, hP0_l2⟩
  have hterm : ∀ y : ℕ, natDiscreteTransition phiHat E ℓ x y * P0 y =
      phiHat 0 x * (discreteSpectralPow phiHat hE0 hE2 ℓ (realVertexKet x) y * q0 y) := fun y ↦ by
    have htrans : natDiscreteTransition phiHat E ℓ x y =
        phiHat 0 x * (phiHat 0 y)⁻¹ *
          discreteSpectralPow phiHat hE0 hE2 ℓ (realVertexKet x) y := by
      rw [natDiscreteTransition_apply, discreteSpectralPow_apply]
      congr 1; refine tsum_congr fun n ↦ by rw [repr_realVertexKet_apply]; ring
    rw [htrans]; dsimp [q0]; rw [div_eq_mul_inv]; ring
  have hsum : Summable (fun y : ℕ ↦ natDiscreteTransition phiHat E ℓ x y * P0 y) :=
    ((lp2_summable_mul (discreteSpectralPow phiHat hE0 hE2 ℓ (realVertexKet x)) q0).mul_left
      (phiHat 0 x)).congr fun y ↦ (hterm y).symm
  refine ⟨hsum, ?_⟩
  simp_rw [hterm, tsum_mul_left]
  rw [natDiscreteEvolution_apply]
  congr 1
  have hinner : (∑' y : ℕ, discreteSpectralPow phiHat hE0 hE2 ℓ (realVertexKet x) y * q0 y) =
      ⟪discreteSpectralPow phiHat hE0 hE2 ℓ (realVertexKet x), q0⟫ := by
    rw [lp.inner_eq_tsum]; exact tsum_congr fun y ↦ mul_comm _ _
  rw [hinner, ← phiHat.repr.inner_map_map, repr_discreteSpectralPow, lp.inner_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  change natClassicalCoeff phiHat P0 n * (1 - E n) ^ ℓ * phiHat n x =
    (phiHat.repr q0) n * diagPowLp hE0 hE2 ℓ (phiHat.repr (realVertexKet x)) n
  rw [diagPowLp_apply, repr_realVertexKet_apply, ← natClassicalCoeff_eq_repr phiHat hP0_l2 n]
  ring

/-- Column probability conservation `∑'_{x : ℕ} 𝒫ᵈ(x, y; ℓ) = 1` of the semi-infinite discrete
transition kernel. -/
theorem natDiscreteTransition_hasSum {b d : ℕ → ℝ} (hBD : IsSummableNatBirthDeathRates b d)
    {phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)}
    (hphi0 : ∀ x : ℕ, phiHat 0 x = natNormConst0 b d * natPhi0 b d x)
    {E : ℕ → ℝ} (hE_zero : E 0 = 0) (hE0 : ∀ n, 0 ≤ E n) (hE2 : ∀ n, E n ≤ 2) (ℓ y : ℕ) :
    HasSum (fun x : ℕ ↦ natDiscreteTransition phiHat E ℓ x y) 1 := by
  have hterm : ∀ x : ℕ, natDiscreteTransition phiHat E ℓ x y =
      (phiHat 0 y)⁻¹ *
        (phiHat 0 x * discreteSpectralPow phiHat hE0 hE2 ℓ (realVertexKet y) x) := fun x ↦ by
    rw [natDiscreteTransition_apply, discreteSpectralPow_apply]
    have hts : (∑' n : ℕ, (1 - E n) ^ ℓ * phiHat n x * phiHat n y) =
        ∑' n : ℕ, phiHat.repr (realVertexKet y) n * (1 - E n) ^ ℓ * phiHat n x :=
      tsum_congr fun n ↦ by rw [repr_realVertexKet_apply]; ring
    rw [hts]; ring
  have hsum : Summable (fun x : ℕ ↦ natDiscreteTransition phiHat E ℓ x y) :=
    ((lp2_summable_mul (phiHat 0)
      (discreteSpectralPow phiHat hE0 hE2 ℓ (realVertexKet y))).mul_left
      (phiHat 0 y)⁻¹).congr fun x ↦ (hterm x).symm
  have htsum : (∑' x : ℕ, natDiscreteTransition phiHat E ℓ x y) = 1 := by
    simp_rw [hterm, tsum_mul_left]
    have hinner : (∑' x : ℕ, phiHat 0 x *
        discreteSpectralPow phiHat hE0 hE2 ℓ (realVertexKet y) x) =
        ⟪phiHat 0, discreteSpectralPow phiHat hE0 hE2 ℓ (realVertexKet y)⟫ := by
      rw [lp.inner_eq_tsum]; exact tsum_congr fun x ↦ mul_comm _ _
    rw [hinner, ← phiHat.repr.inner_map_map, phiHat.repr_self, repr_discreteSpectralPow,
      lp.inner_single_left, diagPowLp_apply, repr_realVertexKet_apply]
    simp [hE_zero, inv_mul_cancel₀ (natPhiHat_zero_ne_zero hBD hphi0 y)]
  exact htsum ▸ hsum.hasSum

/-- Conservation of total probability `∑'_{x : ℕ} 𝒫ᵈ(x; ℓ) = 1` on `ℕ`. -/
theorem natDiscreteEvolution_hasSum {b d : ℕ → ℝ} (hBD : IsSummableNatBirthDeathRates b d)
    {phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)}
    (hphi0 : ∀ x : ℕ, phiHat 0 x = natNormConst0 b d * natPhi0 b d x)
    {E : ℕ → ℝ} (hE_zero : E 0 = 0) (hE0 : ∀ n, 0 ≤ E n) (hE2 : ∀ n, E n ≤ 2)
    {P0 : ℕ → ℝ} (hP0_sum : HasSum P0 1) (hP0_l2 : Memℓp (fun x ↦ P0 x / phiHat 0 x) 2)
    (ℓ : ℕ) :
    HasSum (natDiscreteEvolution phiHat E P0 ℓ) 1 := by
  let q0 : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun x ↦ P0 x / phiHat 0 x, hP0_l2⟩
  have hterm : ∀ x : ℕ, natDiscreteEvolution phiHat E P0 ℓ x =
      phiHat 0 x * discreteSpectralPow phiHat hE0 hE2 ℓ q0 x := fun x ↦ by
    rw [natDiscreteEvolution_apply, discreteSpectralPow_apply]
    congr 1; exact tsum_congr fun n ↦ by rw [← natClassicalCoeff_eq_repr phiHat hP0_l2 n]
  have hsum : Summable (natDiscreteEvolution phiHat E P0 ℓ) :=
    (lp2_summable_mul (phiHat 0) (discreteSpectralPow phiHat hE0 hE2 ℓ q0)).congr
      fun x ↦ (hterm x).symm
  have htsum : (∑' x : ℕ, natDiscreteEvolution phiHat E P0 ℓ x) = 1 := by
    simp_rw [hterm]
    have hinner : (∑' x : ℕ, phiHat 0 x * discreteSpectralPow phiHat hE0 hE2 ℓ q0 x) =
        ⟪phiHat 0, discreteSpectralPow phiHat hE0 hE2 ℓ q0⟫ := by
      rw [lp.inner_eq_tsum]; exact tsum_congr fun x ↦ mul_comm _ _
    rw [hinner, ← phiHat.repr.inner_map_map, phiHat.repr_self, repr_discreteSpectralPow,
      lp.inner_single_left, diagPowLp_apply, ← natClassicalCoeff_eq_repr phiHat hP0_l2 0,
      hE_zero, sub_zero, one_pow, one_mul, natClassicalCoeff_zero hBD hphi0 hP0_sum]
    simp
  exact htsum ▸ hsum.hasSum

private lemma discrete_spectral_tsum_tendsto (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    {E : ℕ → ℝ} (hE_zero : E 0 = 0) (hE_bounds : ∀ n : ℕ, n ≠ 0 → 0 < E n ∧ E n < 2)
    (c : lp (fun _ : ℕ ↦ ℝ) 2) (x : ℕ) :
    Tendsto (fun ℓ : ℕ ↦ ∑' n : ℕ, c n * (1 - E n) ^ ℓ * phiHat n x)
      atTop (𝓝 (c 0 * phiHat 0 x)) := by
  have hE0 : ∀ n : ℕ, 0 ≤ E n := fun n ↦ by
    by_cases hn : n = 0
    · simp [hn, hE_zero]
    · exact (hE_bounds n hn).1.le
  have hE2 : ∀ n : ℕ, E n ≤ 2 := fun n ↦ by
    by_cases hn : n = 0
    · subst hn; linarith [hE_zero]
    · exact (hE_bounds n hn).2.le
  have hbound_sum : Summable (fun n : ℕ ↦ ‖c n‖ * ‖phiHat n x‖) :=
    (lp.summable_mul holderConjugate_two_two c (phiHat.repr (realVertexKet x))).congr fun n ↦ by
      rw [repr_realVertexKet_apply]
  let g : ℕ → ℝ := fun n ↦ if n = 0 then c 0 * phiHat 0 x else 0
  have hlim_term : ∀ n : ℕ,
      Tendsto (fun ℓ : ℕ ↦ c n * (1 - E n) ^ ℓ * phiHat n x) atTop (𝓝 (g n)) := fun n ↦ by
    by_cases hn : n = 0
    · subst hn; simp [g, hE_zero]
    · dsimp [g]; simp only [hn, ↓reduceIte]
      have habs : |1 - E n| < 1 :=
        abs_lt.mpr ⟨by linarith [(hE_bounds n hn).2], by linarith [(hE_bounds n hn).1]⟩
      have hpow := tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs
      simpa using ((hpow.const_mul (c n)).mul_const (phiHat n x))
  have hbound : ∀ᶠ ℓ : ℕ in atTop, ∀ n : ℕ,
      ‖c n * (1 - E n) ^ ℓ * phiHat n x‖ ≤ ‖c n‖ * ‖phiHat n x‖ := by
    refine Eventually.of_forall fun ℓ n ↦ ?_
    rw [norm_mul, norm_mul, Real.norm_eq_abs ((1 - E n) ^ ℓ)]
    have hle := abs_one_sub_pow_le_one (hE0 n) (hE2 n) ℓ
    calc ‖c n‖ * |(1 - E n) ^ ℓ| * ‖phiHat n x‖
        ≤ ‖c n‖ * 1 * ‖phiHat n x‖ := by gcongr
      _ = ‖c n‖ * ‖phiHat n x‖ := by ring
  have htannery := tendsto_tsum_of_dominated_convergence hbound_sum hlim_term hbound
  rwa [show (∑' n : ℕ, g n) = c 0 * phiHat 0 x by simp [g]] at htannery

/-- Ergodic convergence `lim_{ℓ → ∞} 𝒫ᵈ(x; ℓ) = π(x)` of the semi-infinite discrete evolution. -/
theorem natDiscreteEvolution_tendsto {b d : ℕ → ℝ} (hBD : IsSummableNatBirthDeathRates b d)
    {phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)}
    (hphi0 : ∀ x : ℕ, phiHat 0 x = natNormConst0 b d * natPhi0 b d x)
    {E : ℕ → ℝ} (hE_zero : E 0 = 0) (hE_bounds : ∀ n : ℕ, n ≠ 0 → 0 < E n ∧ E n < 2)
    {P0 : ℕ → ℝ} (hP0_sum : HasSum P0 1) (hP0_l2 : Memℓp (fun x ↦ P0 x / phiHat 0 x) 2)
    (x : ℕ) :
    Tendsto (fun ℓ : ℕ ↦ natDiscreteEvolution phiHat E P0 ℓ x)
      atTop (𝓝 (natStationaryDist b d x)) := by
  let c : lp (fun _ : ℕ ↦ ℝ) 2 :=
    ⟨natClassicalCoeff phiHat P0, natClassicalCoeff_memℓp phiHat hP0_l2⟩
  have hlim := (discrete_spectral_tsum_tendsto phiHat hE_zero hE_bounds c x).const_mul (phiHat 0 x)
  have hval : phiHat 0 x * (c 0 * phiHat 0 x) = natStationaryDist b d x := by
    change phiHat 0 x * (natClassicalCoeff phiHat P0 0 * phiHat 0 x) = natStationaryDist b d x
    rw [natClassicalCoeff_zero hBD hphi0 hP0_sum, one_mul, hphi0 x, natStationaryDist_apply]
    ring
  rwa [hval] at hlim

/-- Ergodic convergence `lim_{ℓ → ∞} 𝒫ᵈ(x, y; ℓ) = π(x)` of the semi-infinite discrete transition
kernel. -/
theorem natDiscreteTransition_tendsto {b d : ℕ → ℝ} (hBD : IsSummableNatBirthDeathRates b d)
    {phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)}
    (hphi0 : ∀ x : ℕ, phiHat 0 x = natNormConst0 b d * natPhi0 b d x)
    {E : ℕ → ℝ} (hE_zero : E 0 = 0) (hE_bounds : ∀ n : ℕ, n ≠ 0 → 0 < E n ∧ E n < 2)
    (x y : ℕ) :
    Tendsto (fun ℓ : ℕ ↦ natDiscreteTransition phiHat E ℓ x y)
      atTop (𝓝 (natStationaryDist b d x)) := by
  let c : lp (fun _ : ℕ ↦ ℝ) 2 := phiHat.repr (realVertexKet y)
  have hlim := (discrete_spectral_tsum_tendsto phiHat hE_zero hE_bounds c x).const_mul
    (phiHat 0 x * (phiHat 0 y)⁻¹)
  have hcongr : (fun ℓ : ℕ ↦
      phiHat 0 x * (phiHat 0 y)⁻¹ * ∑' n : ℕ, c n * (1 - E n) ^ ℓ * phiHat n x) =
      fun ℓ : ℕ ↦ natDiscreteTransition phiHat E ℓ x y := by
    ext ℓ; rw [natDiscreteTransition_apply]; congr 1
    refine tsum_congr fun n ↦ ?_
    change phiHat.repr (realVertexKet y) n * (1 - E n) ^ ℓ * phiHat n x = _
    rw [repr_realVertexKet_apply]; ring
  have hval : phiHat 0 x * (phiHat 0 y)⁻¹ * (c 0 * phiHat 0 x) = natStationaryDist b d x := by
    change phiHat 0 x * (phiHat 0 y)⁻¹ * (phiHat.repr (realVertexKet y) 0 * phiHat 0 x) = _
    rw [repr_realVertexKet_apply, hphi0 x, natStationaryDist_apply]
    calc natNormConst0 b d * natPhi0 b d x * (phiHat 0 y)⁻¹ *
          (phiHat 0 y * (natNormConst0 b d * natPhi0 b d x))
        = (natNormConst0 b d ^ 2 * natPhi0 b d x ^ 2) * ((phiHat 0 y)⁻¹ * phiHat 0 y) := by ring
      _ = _ := by rw [inv_mul_cancel₀ (natPhiHat_zero_ne_zero hBD hphi0 y), mul_one]
  rwa [hcongr, hval] at hlim

/-! ### Section 3: Timescale Rescaling (`b = t_S B`, `d = t_S D`) and Rate Unboundedness -/

/-- Positive scalar rescaling `b(x) = t_S B(x)`, `d(x) = t_S D(x)` (`t_S > 0`) preserves
`IsFinBirthDeathRates`. -/
theorem IsFinBirthDeathRates.const_mul {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) {tS : ℝ} (htS : 0 < tS) :
    IsFinBirthDeathRates (fun x ↦ tS * B x) (fun x ↦ tS * D x) := by
  rcases (isFinBirthDeathRates_iff B D).mp hBD with ⟨hB, hBN, hD0, hD⟩
  rw [isFinBirthDeathRates_iff]
  exact ⟨fun x hx ↦ mul_pos htS (hB x hx), by simp [hBN], by simp [hD0],
    fun x hx ↦ mul_pos htS (hD x hx)⟩

/-- Equivalence of `t_S max_x (B(x) + D(x)) < 1` with pointwise `t_S (B(x) + D(x)) < 1` for
`t_S > 0` on `Fin (N + 1)`. -/
theorem rescaled_sum_lt_one_iff_sup' {N : ℕ} (B D : Fin (N + 1) → ℝ) {tS : ℝ} (htS : 0 < tS) :
    tS * Finset.univ.sup' Finset.univ_nonempty (fun x : Fin (N + 1) ↦ B x + D x) < 1 ↔
      ∀ x : Fin (N + 1), tS * (B x + D x) < 1 := by
  rw [mul_comm, ← lt_div_iff₀ htS, Finset.sup'_lt_iff]
  refine ⟨fun h x ↦ ?_, fun h x _ ↦ ?_⟩
  · have hx := h x (Finset.mem_univ x)
    rwa [lt_div_iff₀ htS, mul_comm] at hx
  · rw [lt_div_iff₀ htS, mul_comm]
    exact h x

/-- Rescaling `(B, D)` by `t_S > 0` with `0 < N` and `t_S (B(x) + D(x)) < 1` yields valid
discrete-time rates `IsFinDiscreteBirthDeathRates (t_S B) (t_S D)`. -/
theorem isFinDiscreteBirthDeathRates_rescale {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (hN : 0 < N) {tS : ℝ} (htS : 0 < tS)
    (hmax : ∀ x : Fin (N + 1), tS * (B x + D x) < 1) :
    IsFinDiscreteBirthDeathRates (fun x ↦ tS * B x) (fun x ↦ tS * D x) := by
  rw [isFinDiscreteBirthDeathRates_iff_of_pos hN]
  exact ⟨hBD.const_mul htS, fun x ↦ by linarith [hmax x]⟩

/-- Invariance of `finPhi0` under nonzero timescale rescaling `b = t_S B`, `d = t_S D`. -/
theorem finPhi0_rescale {N : ℕ} (B D : Fin (N + 1) → ℝ) {tS : ℝ} (htS : tS ≠ 0) :
    finPhi0 (fun x ↦ tS * B x) (fun x ↦ tS * D x) = finPhi0 B D := by
  ext x
  rw [finPhi0_def, finPhi0_def]
  dsimp only
  congr 1
  refine Finset.prod_congr rfl fun y hy ↦ ?_
  have hyN : y < N := Nat.lt_of_lt_of_le (Finset.mem_range.mp hy) (Nat.le_of_lt_succ x.2)
  rw [finRateRatio_of_lt _ _ hyN, finRateRatio_of_lt B D hyN, mul_div_mul_left _ _ htS]

/-- Invariance of `finPhiDiag` under nonzero timescale rescaling. -/
theorem finPhiDiag_rescale {N : ℕ} (B D : Fin (N + 1) → ℝ) {tS : ℝ} (htS : tS ≠ 0) :
    finPhiDiag (fun x ↦ tS * B x) (fun x ↦ tS * D x) = finPhiDiag B D := by
  rw [finPhiDiag_def, finPhiDiag_def, finPhi0_rescale B D htS]

/-- Invariance of `finNormConst0` under nonzero timescale rescaling. -/
theorem finNormConst0_rescale {N : ℕ} (B D : Fin (N + 1) → ℝ) {tS : ℝ} (htS : tS ≠ 0) :
    finNormConst0 (fun x ↦ tS * B x) (fun x ↦ tS * D x) = finNormConst0 B D := by
  rw [finNormConst0_def, finNormConst0_def, finPhi0_rescale B D htS]

/-- Invariance of `finStationaryDist` under nonzero timescale rescaling. -/
theorem finStationaryDist_rescale {N : ℕ} (B D : Fin (N + 1) → ℝ) {tS : ℝ} (htS : tS ≠ 0) :
    finStationaryDist (fun x ↦ tS * B x) (fun x ↦ tS * D x) = finStationaryDist B D := by
  ext x
  rw [finStationaryDist_apply, finStationaryDist_apply, finNormConst0_rescale B D htS,
    finPhi0_rescale B D htS]

/-- Hamiltonian scaling `ℋᵈ(t_S B, t_S D) = t_S ℋ(B, D)` for `t_S ≥ 0` on `Fin (N + 1)`. -/
theorem finDiscreteHamiltonian_rescale {N : ℕ} (B D : Fin (N + 1) → ℝ)
    {tS : ℝ} (htS : 0 ≤ tS) :
    finDiscreteHamiltonian (fun x ↦ tS * B x) (fun x ↦ tS * D x) =
      tS • finQuantumHamiltonian B D := by
  rw [finDiscreteHamiltonian_eq_quantumHamiltonian]
  ext x y
  rw [finQuantumHamiltonian_apply, Matrix.smul_apply, smul_eq_mul, finQuantumHamiltonian_apply]
  have hrad : ∀ a c : ℝ, √((tS * a) * (tS * c)) = tS * √(a * c) := fun a c ↦ by
    rw [show (tS * a) * (tS * c) = tS ^ 2 * (a * c) by ring,
      Real.sqrt_mul (sq_nonneg tS), Real.sqrt_sq htS]
  split_ifs <;> first | ring1 | (rw [hrad]; ring1)

private lemma fin_eigensystem_rescale_aux {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) {tS : ℝ} (htS : 0 < tS) :
    (fun n ↦ tS * finEigenvalue B D hBD n) =
        finEigenvalue (fun x ↦ tS * B x) (fun x ↦ tS * D x) (hBD.const_mul htS) ∧
      finPhiHat (fun x ↦ tS * B x) (fun x ↦ tS * D x) (hBD.const_mul htS) =
        finPhiHat B D hBD := by
  let P := finDualMode B D hBD
  have hP0 : ∀ n : Fin (N + 1), P n 0 = 1 := finDualMode_zero hBD
  have hDiff_base : ∀ n x : Fin (N + 1), finDiffOp B D (P n) x = finEigenvalue B D hBD n * P n x :=
    finDiffOp_finDualMode hBD
  have hDiff_scaled : ∀ n x : Fin (N + 1),
      finDiffOp (fun y ↦ tS * B y) (fun y ↦ tS * D y) (P n) x =
        (tS * finEigenvalue B D hBD n) * P n x := fun n x ↦ by
    have hlin : finDiffOp (fun y ↦ tS * B y) (fun y ↦ tS * D y) (P n) x =
        tS * finDiffOp B D (P n) x := by simp only [finDiffOp_apply]; split_ifs <;> ring
    rw [hlin, hDiff_base n x, mul_assoc]
  have hmono_scaled : StrictMono (fun n ↦ tS * finEigenvalue B D hBD n) :=
    fun a b hab ↦ mul_lt_mul_of_pos_left (finEigenvalue_strictMono hBD hab) htS
  have h1 := fin_polynomial_eigensystem_eq hBD hP0 (finEigenvalue_strictMono hBD) hDiff_base
  have h2 := fin_polynomial_eigensystem_eq (hBD.const_mul htS) hP0 hmono_scaled hDiff_scaled
  refine ⟨h2.2.2.2.1, ?_⟩
  ext n x
  have heq1 := h1.2.2.2.2 n x
  have heq2 := h2.2.2.2.2 n x
  simp only [finPhi0_rescale B D htS.ne'] at heq2
  exact heq2.symm.trans heq1

/-- Eigenvalue scaling `ℰᵈ(n) = t_S ℰ(n)` under timescale rescaling `b = t_S B`, `d = t_S D`
(`t_S > 0`) on `Fin (N + 1)`. -/
theorem finEigenvalue_rescale {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) {tS : ℝ} (htS : 0 < tS) (n : Fin (N + 1)) :
    finEigenvalue (fun x ↦ tS * B x) (fun x ↦ tS * D x) (hBD.const_mul htS) n =
      tS * finEigenvalue B D hBD n :=
  (congr_fun (fin_eigensystem_rescale_aux hBD htS).1 n).symm

/-- Invariance of the canonical orthonormal eigenmodes `finPhiHat` under positive timescale
rescaling `b = t_S B`, `d = t_S D` (`t_S > 0`). -/
theorem finPhiHat_rescale {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) {tS : ℝ} (htS : 0 < tS) :
    finPhiHat (fun x ↦ tS * B x) (fun x ↦ tS * D x) (hBD.const_mul htS) = finPhiHat B D hBD :=
  (fin_eigensystem_rescale_aux hBD htS).2

/-- Invariance of `finHilbertBasis` under positive timescale rescaling `b = t_S B`, `d = t_S D`
(`t_S > 0`). -/
theorem finHilbertBasis_rescale {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) {tS : ℝ} (htS : 0 < tS) :
    finHilbertBasis (fun x ↦ tS * B x) (fun x ↦ tS * D x) (hBD.const_mul htS) =
      finHilbertBasis B D hBD :=
  DFunLike.ext _ _ fun n ↦ lp.ext <| funext fun x ↦ by
    rw [finHilbertBasis_apply, finHilbertBasis_apply, finPhiHat_rescale hBD htS]

/-- Invariance of `natPhi0` under nonzero timescale rescaling on `ℕ`. -/
theorem natPhi0_rescale (B D : ℕ → ℝ) {tS : ℝ} (htS : tS ≠ 0) :
    natPhi0 (fun x ↦ tS * B x) (fun x ↦ tS * D x) = natPhi0 B D := by
  ext x
  simp only [natPhi0_def, mul_div_mul_left _ _ htS]

/-- Invariance of `natNormConst0` under nonzero timescale rescaling on `ℕ`. -/
theorem natNormConst0_rescale (B D : ℕ → ℝ) {tS : ℝ} (htS : tS ≠ 0) :
    natNormConst0 (fun x ↦ tS * B x) (fun x ↦ tS * D x) = natNormConst0 B D := by
  rw [natNormConst0_def, natNormConst0_def, natPhi0_rescale B D htS]

/-- Invariance of `natStationaryDist` under nonzero timescale rescaling on `ℕ`. -/
theorem natStationaryDist_rescale (B D : ℕ → ℝ) {tS : ℝ} (htS : tS ≠ 0) :
    natStationaryDist (fun x ↦ tS * B x) (fun x ↦ tS * D x) = natStationaryDist B D := by
  ext x
  rw [natStationaryDist_apply, natStationaryDist_apply, natNormConst0_rescale B D htS,
    natPhi0_rescale B D htS]

/-- Semi-infinite Hamiltonian scaling `(ℋᵈ(t_S B, t_S D) u)(x) = t_S (ℋ(B, D) u)(x)` for
`t_S ≥ 0` on `ℕ`. -/
theorem natDiscreteHamiltonianApply_rescale (B D u : ℕ → ℝ) {tS : ℝ} (htS : 0 ≤ tS) (x : ℕ) :
    natDiscreteHamiltonianApply (fun y ↦ tS * B y) (fun y ↦ tS * D y) u x =
      tS * natQuantumHamiltonianApply B D u x := by
  rw [natDiscreteHamiltonianApply_eq_quantumHamiltonianApply, natQuantumHamiltonianApply_apply,
    natQuantumHamiltonianApply_apply]
  have hrad : ∀ a c : ℝ, √((tS * a) * (tS * c)) = tS * √(a * c) := fun a c ↦ by
    rw [show (tS * a) * (tS * c) = tS ^ 2 * (a * c) by ring,
      Real.sqrt_mul (sq_nonneg tS), Real.sqrt_sq htS]
  split_ifs <;> simp only [hrad] <;> ring

/-- Unboundedness of the total continuous-time transition rate `B(x) + D(x) = a + x` for the
semi-infinite Charlier birth and death process on `ℕ`. -/
theorem charlier_rates_sum_not_bddAbove (a : ℝ) :
    ¬ BddAbove (Set.range fun x : ℕ ↦ a + (x : ℝ)) := by
  rintro ⟨M, hM⟩
  obtain ⟨x, hx⟩ := exists_nat_gt (M - a)
  have hle : a + (x : ℝ) ≤ M := hM ⟨x, rfl⟩
  linarith

/-- Nonexistence of any positive timescale `t_S > 0` satisfying `t_S (a + x) < 1` for all `x : ℕ`
for Charlier rates `B(x) = a`, `D(x) = x`. -/
theorem charlier_rates_no_timescale_bound (a : ℝ) :
    ¬ ∃ tS : ℝ, 0 < tS ∧ ∀ x : ℕ, tS * (a + (x : ℝ)) < 1 := by
  rintro ⟨tS, htS, hlt⟩
  obtain ⟨x, hx⟩ := exists_nat_gt (tS⁻¹ - a)
  have h1 : 1 < tS * (a + (x : ℝ)) := by
    have hmul : tS * tS⁻¹ < tS * (a + (x : ℝ)) :=
      mul_lt_mul_of_pos_left (by linarith) htS
    rwa [mul_inv_cancel₀ htS.ne'] at hmul
  linarith [hlt x]

/-- Nonexistence of any positive timescale rescaling `t_S > 0` turning Charlier rates
`B(x) = a`, `D(x) = x` into `IsNatDiscreteBirthDeathRates (t_S B) (t_S D)`. -/
theorem charlier_rates_no_discrete_rescale (a : ℝ) :
    ¬ ∃ tS : ℝ, 0 < tS ∧
      IsNatDiscreteBirthDeathRates (fun _ : ℕ ↦ tS * a) (fun x : ℕ ↦ tS * (x : ℝ)) := by
  rintro ⟨tS, htS, hbd⟩
  refine charlier_rates_no_timescale_bound a ⟨tS, htS, fun x ↦ ?_⟩
  have hlt := (((isNatDiscreteBirthDeathRates_iff _ _).mp hbd).2 x).2
  linarith

end Papers.arxiv_2212_10710
