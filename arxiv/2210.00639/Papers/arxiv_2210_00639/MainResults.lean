module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Bavaud, "Exact first moments of
   the RV coefficient by invariant orthogonal integration", arXiv:2210.00639,
   https://arxiv.org/abs/2210.00639. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00639.RVCumulants
public import Papers.arxiv_2210_00639.WeingartenFourthOrder

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Main Results: Theorem 1, Corollary 1, Significance Testing, Non-Vacuity, and Erratum Witness

This module assembles the main theorems of François Bavaud's *"Exact first moments of the RV
coefficient by invariant orthogonal integration"* (`arXiv:2210.00639v1`):

1. **Theorem 1 (, Equations (6)--(9))**:
   `Papers.arxiv_2210_00639.theorem1_cvMoments` (on reduced spectral frames `(U, lam)` and
   `(V, μ)`) and `Papers.arxiv_2210_00639.theorem1_cvMoments_of_standardKernels` (for any two
   standard kernels $\mathbf{K}_X, \mathbf{K}_Y$ via `exists_reduced_spectral_decomp`).
2. **Corollary 1 (, Equations (11)--(15))**:
   `Papers.arxiv_2210_00639.rvExcessKurtosis_eq_cv`,
   `Papers.arxiv_2210_00639.rvExcessKurtosis_eq`,
   `Papers.arxiv_2210_00639.corollary1_rvCumulants`,
   `Papers.arxiv_2210_00639.rvMoment_one_eq_trace`, and
   `Papers.arxiv_2210_00639.rvCoeffRot_eq_const_of_const`.
3. **Second-Order Cornish--Fisher Significance Test (Equation (16) / )**:
   `Papers.arxiv_2210_00639.rvZScore`, `Papers.arxiv_2210_00639.cornishFisherThreshold`,
   `Papers.arxiv_2210_00639.isSignificantRV`, and
   `Papers.arxiv_2210_00639.cornishFisherThreshold_zero`.
4. **Moment Generating Function Trace Formula (Equation (22) / )**:
   `Papers.arxiv_2210_00639.cvMGF_eq_integral_exp_trace`.
5. **Counterexample Witness for Equation (40) Typographical Erratum**:
   `Papers.arxiv_2210_00639.erratum_thirdmoment_counterexample`.
6. **Joint Non-Vacuity Witness**:
   `Papers.arxiv_2210_00639.nonvacuity_weighted_configs_five`.

## Source correspondence

- `ArXivVersionFirstRvMomentsFB.tex`:
  - Section 3.1 (, lines 253--319): `theorem1_cvMoments` (Theorem 1 /
    , Equations (6)--(9)), `theorem1_cvMoments_of_standardKernels`,
    `rvExcessKurtosis_eq_cv`, `rvExcessKurtosis_eq`, `corollary1_rvCumulants` (Corollary 1 /
    , Equations (11)--(14)), `rvMoment_one_eq_trace`,
    `rvCoeffRot_eq_const_of_const` (remark following Eq. (15) / ), `rvZScore`,
    `cornishFisherThreshold`, `isSignificantRV` (Equation (16) / ).
  - Section 3.2 (, lines 367--371): `cvMGF_eq_integral_exp_trace`
    (Equation (22) / ).
  - Section 3.5 (, lines 583--590): `erratum_thirdmoment_counterexample`
    (Equation (40) / ).

## Formalization Notes

- In Equation (40) of `arXiv:2210.00639v1`, a closing parenthesis is
  omitted after $\overline{\bm{\lambda}}^3\overline{\bm{\mu}^3}$ in the
  $16(\overline{\bm{\lambda}^3}\overline{\bm{\mu}}^3 +
  \overline{\bm{\lambda}}^3\overline{\bm{\mu}^3})$ term. Theorem
  `erratum_thirdmoment_counterexample` exhibits a concrete four-point standard-kernel instance
  showing that the unparenthesized literal reading disagrees with
  $\mathbb{E}({\tt CV}^3)/((n-1)^4\hat{\kappa})$ ($70 \ne 1180$), whereas `cvMoment_three`
  matches the exact third moment.
-/

@[expose] public section

open Finset Matrix
open scoped Matrix

namespace Papers.arxiv_2210_00639

/-! ### 1. Theorem 1 (`CVtheo`, Equations (6)--(9)) -/

section MainTheorems

/-- Theorem 1 (, Equations (6)--(9) of `arXiv:2210.00639v1`): exact expectation
and second, third, and fourth centered moments of the rotated CV coefficient for two reduced
spectral frames `(U, lam)` and `(V, μ)` on a weighted configuration with `5 ≤ n`. -/
theorem theorem1_cvMoments {n : ℕ} (hn : 5 ≤ n) {f : Fin n → ℝ}
    {U V : Matrix (Fin n) (Fin (n - 1)) ℝ}
    (hU : IsReducedFrame f U) (hV : IsReducedFrame f V)
    (lam μ : Fin (n - 1) → ℝ) :
    (cvMoment U V lam μ 1 = ((n : ℝ) - 1) * spectralMoment lam 1 * spectralMoment μ 1) ∧
    (cvCenteredMoment U V lam μ 2 =
      2 * ((n : ℝ) - 1) ^ 2 / (((n : ℝ) - 2) * ((n : ℝ) + 1)) *
        centeredSpectralMoment lam 2 * centeredSpectralMoment μ 2) ∧
    (cvCenteredMoment U V lam μ 3 =
      8 * ((n : ℝ) - 1) ^ 3 /
        (((n : ℝ) - 3) * ((n : ℝ) - 2) * ((n : ℝ) + 1) * ((n : ℝ) + 3)) *
        centeredSpectralMoment lam 3 * centeredSpectralMoment μ 3) ∧
    (cvCenteredMoment U V lam μ 4 =
      12 * ((n : ℝ) - 1) ^ 3 /
        (((n : ℝ) - 4) * ((n : ℝ) - 3) * ((n : ℝ) - 2) * (n : ℝ) *
         ((n : ℝ) + 1) * ((n : ℝ) + 3) * ((n : ℝ) + 5)) *
        (4 * ((n : ℝ) ^ 2 - (n : ℝ) + 2) *
           centeredSpectralMoment lam 4 * centeredSpectralMoment μ 4 +
         ((n : ℝ) ^ 4 + (n : ℝ) ^ 3 - 15 * (n : ℝ) ^ 2 - 13 * (n : ℝ) + 98) *
           centeredSpectralMoment lam 2 ^ 2 * centeredSpectralMoment μ 2 ^ 2 -
         4 * (2 * (n : ℝ) ^ 2 - (n : ℝ) - 7) *
           (centeredSpectralMoment lam 4 * centeredSpectralMoment μ 2 ^ 2 +
            centeredSpectralMoment lam 2 ^ 2 * centeredSpectralMoment μ 4))) := by
  have hjoint : Vᵀ * U * Uᵀ * V = 1 := joint_orthogonality hU.1 hV.2.1 hV.2.2
  refine ⟨cvMoment_one (by omega) hjoint lam μ,
    cvCenteredMoment_two (by omega) hjoint lam μ,
    cvCenteredMoment_three (by omega) hjoint lam μ,
    cvCenteredMoment_four hn hU.1 hU.2.1 hU.2.2 hV.1 hV.2.1 hV.2.2 lam μ⟩

/-- Theorem 1 (`CVtheo`) stated directly for any two standard kernels `KX, KY` on a weighted
configuration `(f, KX)` and `(f, KY)` with `IsWeightVector f` and `5 ≤ n`. -/
theorem theorem1_cvMoments_of_standardKernels {n : ℕ} (hn : 5 ≤ n) {f : Fin n → ℝ}
    (hf : IsWeightVector f) {KX KY : Matrix (Fin n) (Fin n) ℝ}
    (hKX : IsStandardKernel f KX) (hKY : IsStandardKernel f KY) :
    ∃ (U V : Matrix (Fin n) (Fin (n - 1)) ℝ) (lam μ : Fin (n - 1) → ℝ),
      IsReducedFrame f U ∧ IsReducedFrame f V ∧
      (∀ α, 0 ≤ lam α) ∧ Antitone lam ∧ KX = U * Matrix.diagonal lam * Uᵀ ∧
      (∀ β, 0 ≤ μ β) ∧ Antitone μ ∧ KY = V * Matrix.diagonal μ * Vᵀ ∧
      (cvMoment U V lam μ 1 = ((n : ℝ) - 1) * spectralMoment lam 1 * spectralMoment μ 1) ∧
      (cvCenteredMoment U V lam μ 2 =
        2 * ((n : ℝ) - 1) ^ 2 / (((n : ℝ) - 2) * ((n : ℝ) + 1)) *
          centeredSpectralMoment lam 2 * centeredSpectralMoment μ 2) ∧
      (cvCenteredMoment U V lam μ 3 =
        8 * ((n : ℝ) - 1) ^ 3 /
          (((n : ℝ) - 3) * ((n : ℝ) - 2) * ((n : ℝ) + 1) * ((n : ℝ) + 3)) *
          centeredSpectralMoment lam 3 * centeredSpectralMoment μ 3) ∧
      (cvCenteredMoment U V lam μ 4 =
        12 * ((n : ℝ) - 1) ^ 3 /
          (((n : ℝ) - 4) * ((n : ℝ) - 3) * ((n : ℝ) - 2) * (n : ℝ) *
           ((n : ℝ) + 1) * ((n : ℝ) + 3) * ((n : ℝ) + 5)) *
          (4 * ((n : ℝ) ^ 2 - (n : ℝ) + 2) *
             centeredSpectralMoment lam 4 * centeredSpectralMoment μ 4 +
           ((n : ℝ) ^ 4 + (n : ℝ) ^ 3 - 15 * (n : ℝ) ^ 2 - 13 * (n : ℝ) + 98) *
             centeredSpectralMoment lam 2 ^ 2 * centeredSpectralMoment μ 2 ^ 2 -
           4 * (2 * (n : ℝ) ^ 2 - (n : ℝ) - 7) *
             (centeredSpectralMoment lam 4 * centeredSpectralMoment μ 2 ^ 2 +
              centeredSpectralMoment lam 2 ^ 2 * centeredSpectralMoment μ 4))) := by
  obtain ⟨U, lam, hU, hlam_nn, hlam_anti, hKX_eq⟩ :=
    exists_reduced_spectral_decomp (by omega) hf hKX
  obtain ⟨V, μ, hV, hμ_nn, hμ_anti, hKY_eq⟩ :=
    exists_reduced_spectral_decomp (by omega) hf hKY
  obtain ⟨h1, h2, h3, h4⟩ := theorem1_cvMoments hn hU hV lam μ
  exact ⟨U, V, lam, μ, hU, hV, hlam_nn, hlam_anti, hKX_eq, hμ_nn, hμ_anti, hKY_eq,
    h1, h2, h3, h4⟩

/-! ### 2. Corollary 1 (`RVcol`, Equations (11)--(15)) and Significance Test (Equation (16)) -/

/-- Corollary 1 part 4 (Equation (14) /  of `arXiv:2210.00639v1`): excess
kurtosis of the rotated RV coefficient expressed as the scale-free ratio
$\mathbb{\Gamma}({\tt RV}) = \mathbb{E}({\tt CV}_c^4) / \mathbb{E}({\tt CV}_c^2)^2 - 3$. -/
theorem rvExcessKurtosis_eq_cv {n : ℕ} (hn : 2 ≤ n)
    (U V : Matrix (Fin n) (Fin (n - 1)) ℝ) {lam μ : Fin (n - 1) → ℝ}
    (hlam2 : 0 < spectralMoment lam 2) (hμ2 : 0 < spectralMoment μ 2) :
    rvExcessKurtosis U V lam μ =
      cvCenteredMoment U V lam μ 4 / cvCenteredMoment U V lam μ 2 ^ 2 - 3 := by
  have hn1_pos : 0 < (n : ℝ) - 1 := by have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  have hm_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    simpa only [Nat.cast_one] using Nat.cast_sub (by omega : 1 ≤ n)
  set D := Real.sqrt ((((n - 1 : ℕ) : ℝ) * spectralMoment lam 2) *
    (((n - 1 : ℕ) : ℝ) * spectralMoment μ 2))
  have hD_pos : 0 < D :=
    Real.sqrt_pos.mpr
      (mul_pos (mul_pos (hm_cast ▸ hn1_pos) hlam2) (mul_pos (hm_cast ▸ hn1_pos) hμ2))
  have hD4 : D ^ 4 ≠ 0 := pow_ne_zero 4 hD_pos.ne'
  rw [rvExcessKurtosis_def, rvCenteredMoment_def]
  change cvCenteredMoment U V lam μ 4 / D ^ 4 /
      (cvCenteredMoment U V lam μ 2 / D ^ 2) ^ 2 - 3 =
    cvCenteredMoment U V lam μ 4 / cvCenteredMoment U V lam μ 2 ^ 2 - 3
  have hrew : (cvCenteredMoment U V lam μ 2 / D ^ 2) ^ 2 =
      cvCenteredMoment U V lam μ 2 ^ 2 / D ^ 4 := by ring
  rw [hrew, div_div_div_cancel_right₀ hD4]

/-- Explicit closed-form excess kurtosis $\mathbb{\Gamma}({\tt RV})$ in terms of $n$ and the
second and fourth centered spectral moments. -/
theorem rvExcessKurtosis_eq {n : ℕ} (hn : 5 ≤ n) {f : Fin n → ℝ}
    {U V : Matrix (Fin n) (Fin (n - 1)) ℝ}
    (hU : IsReducedFrame f U) (hV : IsReducedFrame f V)
    {lam μ : Fin (n - 1) → ℝ}
    (hlam2 : 0 < spectralMoment lam 2) (hμ2 : 0 < spectralMoment μ 2)
    (hlam_c2 : centeredSpectralMoment lam 2 ≠ 0) (hμ_c2 : centeredSpectralMoment μ 2 ≠ 0) :
    rvExcessKurtosis U V lam μ =
      3 * ((n : ℝ) - 2) * ((n : ℝ) + 1) /
        (((n : ℝ) - 4) * ((n : ℝ) - 3) * ((n : ℝ) - 1) * (n : ℝ) *
         ((n : ℝ) + 3) * ((n : ℝ) + 5)) *
        (4 * ((n : ℝ) ^ 2 - (n : ℝ) + 2) *
           (centeredSpectralMoment lam 4 / centeredSpectralMoment lam 2 ^ 2) *
           (centeredSpectralMoment μ 4 / centeredSpectralMoment μ 2 ^ 2) +
         ((n : ℝ) ^ 4 + (n : ℝ) ^ 3 - 15 * (n : ℝ) ^ 2 - 13 * (n : ℝ) + 98) -
         4 * (2 * (n : ℝ) ^ 2 - (n : ℝ) - 7) *
           (centeredSpectralMoment lam 4 / centeredSpectralMoment lam 2 ^ 2 +
            centeredSpectralMoment μ 4 / centeredSpectralMoment μ 2 ^ 2)) - 3 := by
  have hn0 : (n : ℝ) ≠ 0 := by have : (5 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by have : (5 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  have hn2 : (n : ℝ) - 2 ≠ 0 := by have : (5 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  have hn3 : (n : ℝ) - 3 ≠ 0 := by have : (5 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  have hn4 : (n : ℝ) - 4 ≠ 0 := by have : (5 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  have hnp1 : (n : ℝ) + 1 ≠ 0 := by have : (5 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  have hnp3 : (n : ℝ) + 3 ≠ 0 := by have : (5 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  have hnp5 : (n : ℝ) + 5 ≠ 0 := by have : (5 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  have hjoint : Vᵀ * U * Uᵀ * V = 1 := joint_orthogonality hU.1 hV.2.1 hV.2.2
  rw [rvExcessKurtosis_eq_cv (by omega) U V hlam2 hμ2,
    cvCenteredMoment_four hn hU.1 hU.2.1 hU.2.2 hV.1 hV.2.1 hV.2.2 lam μ,
    cvCenteredMoment_two (by omega) hjoint lam μ]
  field_simp
  ring

/-- Corollary 1 (, Equations (11)--(14) of `arXiv:2210.00639v1`): expectation,
variance, skewness, and excess kurtosis of the rotated RV coefficient under invariant orthogonal
integration. -/
theorem corollary1_rvCumulants {n : ℕ} (hn : 5 ≤ n) {f : Fin n → ℝ}
    {U V : Matrix (Fin n) (Fin (n - 1)) ℝ}
    (hU : IsReducedFrame f U) (hV : IsReducedFrame f V)
    {lam μ : Fin (n - 1) → ℝ}
    (hlam1 : 0 ≤ spectralMoment lam 1) (hμ1 : 0 ≤ spectralMoment μ 1)
    (hlam2 : 0 < spectralMoment lam 2) (hμ2 : 0 < spectralMoment μ 2)
    (hlam_c2 : 0 < centeredSpectralMoment lam 2) (hμ_c2 : 0 < centeredSpectralMoment μ 2) :
    (rvMoment U V lam μ 1 =
      spectralMoment lam 1 * spectralMoment μ 1 /
        Real.sqrt (spectralMoment lam 2 * spectralMoment μ 2)) ∧
    (rvMoment U V lam μ 1 =
      Real.sqrt (effectiveDim lam * effectiveDim μ) / ((n : ℝ) - 1)) ∧
    (rvVar U V lam μ =
      2 * ((n : ℝ) - 1 - effectiveDim lam) * ((n : ℝ) - 1 - effectiveDim μ) /
        (((n : ℝ) - 2) * ((n : ℝ) - 1) ^ 2 * ((n : ℝ) + 1))) ∧
    (rvSkewness U V lam μ =
      Real.sqrt (8 * ((n : ℝ) - 2) * ((n : ℝ) + 1)) / (((n : ℝ) - 3) * ((n : ℝ) + 3)) *
        spectralSkewness lam * spectralSkewness μ) ∧
    (rvExcessKurtosis U V lam μ =
      cvCenteredMoment U V lam μ 4 / cvCenteredMoment U V lam μ 2 ^ 2 - 3) := by
  have hjoint : Vᵀ * U * Uᵀ * V = 1 := joint_orthogonality hU.1 hV.2.1 hV.2.2
  obtain ⟨hm1, hm2⟩ := rvMoment_one (by omega) hjoint hlam1 hμ1 hlam2.le hμ2.le
  refine ⟨hm1, hm2,
    rvVar_eq (by omega) hjoint hlam2 hμ2,
    rvSkewness_eq (by omega) hjoint hlam2 hμ2 hlam_c2 hμ_c2,
    rvExcessKurtosis_eq_cv (by omega) U V hlam2 hμ2⟩

/-- Standard-kernel trace form of the first equality in Equation (11):
$\mathbb{E}({\tt RV}) =
\frac{1}{n - 1}\frac{\mathrm{Tr}(\mathbf{K}_X)\mathrm{Tr}(\mathbf{K}_Y)}
{\sqrt{\mathrm{Tr}(\mathbf{K}_X^2)\mathrm{Tr}(\mathbf{K}_Y^2)}}$. -/
theorem rvMoment_one_eq_trace {n : ℕ} (hn : 2 ≤ n)
    {KX KY : Matrix (Fin n) (Fin n) ℝ}
    {U V : Matrix (Fin n) (Fin (n - 1)) ℝ} {lam μ : Fin (n - 1) → ℝ}
    (hjoint : Vᵀ * U * Uᵀ * V = 1)
    (hKX : KX = U * Matrix.diagonal lam * Uᵀ) (hU : Uᵀ * U = 1)
    (hKY : KY = V * Matrix.diagonal μ * Vᵀ) (hV : Vᵀ * V = 1) :
    rvMoment U V lam μ 1 =
      ((n : ℝ) - 1)⁻¹ * (Matrix.trace KX * Matrix.trace KY) /
        Real.sqrt (Matrix.trace (KX ^ 2) * Matrix.trace (KY ^ 2)) := by
  have hm0 : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htrX : (((n - 1 : ℕ) : ℝ) * spectralMoment lam 2) = Matrix.trace (KX ^ 2) := by
    rw [spectralMoment_eq_trace_pow (by decide) hKX hU]
    field_simp
  have htrY : (((n - 1 : ℕ) : ℝ) * spectralMoment μ 2) = Matrix.trace (KY ^ 2) := by
    rw [spectralMoment_eq_trace_pow (by decide) hKY hV]
    field_simp
  rw [rvMoment_def, pow_one, standardKernel_cvMoment_one hn hjoint hKX hU hKY hV, htrX, htrY]
  ring

/-- Constant-spectrum concentration remark following Equation (15): when
`lam = fun _ ↦ c` with `0 < c` (so $\nu(\bm{\lambda}) = n - 1$), ${\tt RV}(\mathbf{T})$ equals
$\sqrt{\nu(\bm{\mu}) / (n - 1)}$ identically for every $\mathbf{T} \in \mathbb{O}_{n-1}$. -/
theorem rvCoeffRot_eq_const_of_const {n : ℕ} (hn : 2 ≤ n)
    {U V : Matrix (Fin n) (Fin (n - 1)) ℝ} (hjoint : Vᵀ * U * Uᵀ * V = 1)
    {c : ℝ} (hc : 0 < c) (μ : Fin (n - 1) → ℝ)
    (hμ_sum : 0 ≤ ∑ β : Fin (n - 1), μ β)
    (T : Matrix.orthogonalGroup (Fin (n - 1)) ℝ) :
    rvCoeffRot U V (fun _ ↦ c) μ T =
      Real.sqrt (effectiveDim μ / ((n : ℝ) - 1)) := by
  have hm_pos : 0 < n - 1 := by omega
  have hm_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hm0 : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hdiag : Matrix.diagonal (fun _ : Fin (n - 1) ↦ c) = c • (1 : Matrix _ _ ℝ) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
  have hTT : T.1 * T.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin (n - 1)) ℝ).mp T.2
  have hcv : cvCoeffRot U V (fun _ ↦ c) μ T = c * ∑ β : Fin (n - 1), μ β := by
    rw [cvCoeffRot_eq_trace, hdiag, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hTT,
      Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
    have hcyc : Matrix.trace (Uᵀ * V * Matrix.diagonal μ * Vᵀ * U) =
        ∑ β : Fin (n - 1), μ β := by
      calc Matrix.trace (Uᵀ * V * Matrix.diagonal μ * Vᵀ * U)
          = Matrix.trace ((Uᵀ * V * Matrix.diagonal μ * Vᵀ) * U) := rfl
        _ = Matrix.trace (U * (Uᵀ * V * Matrix.diagonal μ * Vᵀ)) := Matrix.trace_mul_comm _ U
        _ = Matrix.trace ((U * Uᵀ * V * Matrix.diagonal μ) * Vᵀ) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.trace (Vᵀ * (U * Uᵀ * V * Matrix.diagonal μ)) := Matrix.trace_mul_comm _ Vᵀ
        _ = Matrix.trace ((Vᵀ * U * Uᵀ * V) * Matrix.diagonal μ) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.trace (Matrix.diagonal μ) := by rw [hjoint, Matrix.one_mul]
        _ = ∑ β : Fin (n - 1), μ β := Matrix.trace_diagonal μ
    rw [hcyc]
  have hslam : ((n - 1 : ℕ) : ℝ) * spectralMoment (fun _ : Fin (n - 1) ↦ c) 2 =
      ((n : ℝ) - 1) * c ^ 2 := by
    rw [spectralMoment_def, mul_inv_cancel_left₀ hm0, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hm_cast]
  have hsmu : ((n - 1 : ℕ) : ℝ) * spectralMoment μ 2 = ∑ β : Fin (n - 1), μ β ^ 2 := by
    rw [spectralMoment_def, mul_inv_cancel_left₀ hm0]
  rw [rvCoeffRot_def, hcv, hslam, hsmu, effectiveDim_def]
  have hrew : ((n : ℝ) - 1) * c ^ 2 * ∑ β : Fin (n - 1), μ β ^ 2 =
      c ^ 2 * (((n : ℝ) - 1) * ∑ β : Fin (n - 1), μ β ^ 2) := by ring
  rw [hrew, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le, mul_div_mul_left _ _ hc.ne']
  rw [div_div, mul_comm (∑ α : Fin (n - 1), μ α ^ 2), Real.sqrt_div (sq_nonneg _),
    Real.sqrt_sq hμ_sum]

/-- Standardized $z$-score
$({\tt RV} - \mathbb{E}({\tt RV})) / \sqrt{\mathbb{V}\mathrm{ar}({\tt RV})}$
appearing on the left-hand side of Equation (16). -/
noncomputable def rvZScore {n m : ℕ} (U V : Matrix (Fin n) (Fin m) ℝ)
    (lam μ : Fin m → ℝ) (rvObs : ℝ) : ℝ :=
  (rvObs - rvMoment U V lam μ 1) / Real.sqrt (rvVar U V lam μ)

/-- Second-order Cornish--Fisher quantile threshold
$u_{1-\alpha} + \frac{\mathbb{A}}{6}(u_{1-\alpha}^2 - 1) +
\frac{\mathbb{\Gamma}}{24}(u_{1-\alpha}^3 - 3u_{1-\alpha}) -
\frac{\mathbb{A}^2}{36}(2u_{1-\alpha}^3 - 5u_{1-\alpha})$
on the right-hand side of Equation (16). -/
noncomputable def cornishFisherThreshold (skew kurt u : ℝ) : ℝ :=
  u + skew / 6 * (u ^ 2 - 1) + kurt / 24 * (u ^ 3 - 3 * u) -
    skew ^ 2 / 36 * (2 * u ^ 3 - 5 * u)

/-- One-tailed second-order Cornish--Fisher significance predicate for an observed RV value
`rvObs` at normal quantile `u = u_{1-α}` (Equation (16) /  of
`arXiv:2210.00639v1`). -/
def isSignificantRV {n m : ℕ} (U V : Matrix (Fin n) (Fin m) ℝ)
    (lam μ : Fin m → ℝ) (rvObs u : ℝ) : Prop :=
  cornishFisherThreshold (rvSkewness U V lam μ) (rvExcessKurtosis U V lam μ) u <
    rvZScore U V lam μ rvObs

/-- Unfolding equivalence for `isSignificantRV` matching Equation (16). -/
theorem isSignificantRV_iff {n m : ℕ} (U V : Matrix (Fin n) (Fin m) ℝ)
    (lam μ : Fin m → ℝ) (rvObs u : ℝ) :
    isSignificantRV U V lam μ rvObs u ↔
      u + rvSkewness U V lam μ / 6 * (u ^ 2 - 1) +
          rvExcessKurtosis U V lam μ / 24 * (u ^ 3 - 3 * u) -
          rvSkewness U V lam μ ^ 2 / 36 * (2 * u ^ 3 - 5 * u) <
        (rvObs - rvMoment U V lam μ 1) / Real.sqrt (rvVar U V lam μ) :=
  Iff.rfl

/-- Under zero skewness and zero excess kurtosis, `cornishFisherThreshold 0 0 u` reduces to the
standard normal quantile `u`. -/
@[simp]
theorem cornishFisherThreshold_zero (u : ℝ) :
    cornishFisherThreshold 0 0 u = u := by
  simp [cornishFisherThreshold]

/-! ### 3. Moment Generating Function Cyclic Trace Identity (Equation (22)) -/

/-- Moment generating function trace formula (Equation (22) /  of
`arXiv:2210.00639v1`):
$\mathbb{E}(\exp(t\,{\tt CV})) =
\int_{\mathbb{O}_m} \exp\bigl(t\,\mathrm{Tr}(\mathbf{T}\bm{\Lambda}\mathbf{T}^\top\mathbf{A})\bigr)
\, d\mu(\mathbf{T})$ with
$\mathbf{A} = \mathbf{U}^\top \mathbf{V}\mathbf{M}\mathbf{V}^\top\mathbf{U}$. -/
theorem cvMGF_eq_integral_exp_trace {n m : ℕ} (U V : Matrix (Fin n) (Fin m) ℝ)
    (lam μ : Fin m → ℝ) (t : ℝ) :
    cvMGF U V lam μ t =
      ∫ T : Matrix.orthogonalGroup (Fin m) ℝ,
        Real.exp (t * Matrix.trace
          (T.1 * Matrix.diagonal lam * T.1ᵀ * (Uᵀ * V * Matrix.diagonal μ * Vᵀ * U)))
        ∂MeasureTheory.orthogonalHaarProbMeasure m :=
  cvMGF_eq_trace U V lam μ t

/-! ### 4. Counterexample Witness for the Equation (40) Typographical Erratum -/

/-- Explicit four-point counterexample demonstrating the missing closing parenthesis in Equation
(40) (, lines 583--590 of `arXiv:2210.00639v1`): for $n = 4$, uniform weights
$f_i = 1/4$, standard reduced frame $\mathbf{U} = \mathbf{V}$ of the neutral kernel $\mathbf{K}_0$,
and uniform unit eigenvalues $\lambda_\alpha = \mu_\beta = 1$ ($\alpha, \beta \in \{1, 2, 3\}$),
the true normalized third moment $\mathbb{E}({\tt CV}^3)/((n-1)^4\hat{\kappa})$ equals $70$,
whereas the literal unparenthesized expression printed on line 588 of the preprint evaluates
to $1180$. -/
theorem erratum_thirdmoment_counterexample :
    ∃ (U : Matrix (Fin 4) (Fin 3) ℝ),
      IsReducedFrame (fun _ : Fin 4 ↦ (1 : ℝ) / 4) U ∧
      let lam : Fin 3 → ℝ := fun _ ↦ 1
      let lo := spectralMoment lam 1
      let ld := spectralMoment lam 2
      let lt := spectralMoment lam 3
      let printedUnparenthesized : ℝ :=
        ((4 : ℝ) ^ 2 + (4 : ℝ) - 4) * ((4 : ℝ) - 1) ^ 2 * lo ^ 3 * lo ^ 3 -
        6 * ((4 : ℝ) + 1) * ((4 : ℝ) - 1) * (lo * ld * lo ^ 3 + lo ^ 3 * lo * ld) +
        16 * (lt * lo ^ 3 + lo ^ 3 * lt + 6 * ((4 : ℝ) ^ 2 + 3) * lo * ld * lo * ld -
          24 * (lo * ld * lt + lt * lo * ld) + 8 * lt * lt)
      cvMoment U U lam lam 3 / (((4 : ℝ) - 1) ^ 4 * kappa3 4) = 70 ∧
      printedUnparenthesized = 1180 ∧
      cvMoment U U lam lam 3 / (((4 : ℝ) - 1) ^ 4 * kappa3 4) ≠ printedUnparenthesized := by
  let f : Fin 4 → ℝ := fun _ ↦ (1 : ℝ) / 4
  have hf : IsWeightVector f := ⟨fun _ ↦ by norm_num [f], by simp [f]⟩
  obtain ⟨U, _, hU, _, _, _⟩ :=
    exists_reduced_spectral_decomp (by decide) hf (isStandardKernel_neutralKernel hf)
  have hjoint : Uᵀ * U * Uᵀ * U = 1 := joint_orthogonality hU.1 hU.2.1 hU.2.2
  refine ⟨U, hU, ?_⟩
  dsimp only
  let lam : Fin 3 → ℝ := fun _ ↦ 1
  have hlo : spectralMoment lam 1 = 1 := by simp [lam, spectralMoment_def]
  have hld : spectralMoment lam 2 = 1 := by simp [lam, spectralMoment_def]
  have hlt : spectralMoment lam 3 = 1 := by simp [lam, spectralMoment_def]
  have hk3 : kappa3 4 ≠ 0 := by rw [kappa3_def]; norm_num
  have hcv3 : cvMoment U U lam lam 3 / (((4 : ℝ) - 1) ^ 4 * kappa3 4) = 70 := by
    rw [cvMoment_three (by decide) hjoint lam lam, hlo, hld, hlt]
    field_simp
    norm_num
  have hprint :
      ((4 : ℝ) ^ 2 + (4 : ℝ) - 4) * ((4 : ℝ) - 1) ^ 2 * spectralMoment lam 1 ^ 3 *
        spectralMoment lam 1 ^ 3 -
      6 * ((4 : ℝ) + 1) * ((4 : ℝ) - 1) *
        (spectralMoment lam 1 * spectralMoment lam 2 * spectralMoment lam 1 ^ 3 +
         spectralMoment lam 1 ^ 3 * spectralMoment lam 1 * spectralMoment lam 2) +
      16 * (spectralMoment lam 3 * spectralMoment lam 1 ^ 3 +
        spectralMoment lam 1 ^ 3 * spectralMoment lam 3 +
        6 * ((4 : ℝ) ^ 2 + 3) * spectralMoment lam 1 * spectralMoment lam 2 *
          spectralMoment lam 1 * spectralMoment lam 2 -
        24 * (spectralMoment lam 1 * spectralMoment lam 2 * spectralMoment lam 3 +
          spectralMoment lam 3 * spectralMoment lam 1 * spectralMoment lam 2) +
        8 * spectralMoment lam 3 * spectralMoment lam 3) = 1180 := by
    rw [hlo, hld, hlt]
    norm_num
  exact ⟨hcv3, hprint, by rw [hcv3, hprint]; norm_num⟩

/-! ### 5. Joint Non-Vacuity Witness for Theorem 1 and Corollary 1 -/

private lemma trace_configKernel {n : ℕ} {f : Fin n → ℝ} (hf : IsWeightVector f)
    (D : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.trace (configKernel f D) = ∑ i : Fin n, f i * doubleCenteredMatrix f D i i := by
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, configKernel_apply f D (hf.nonneg i), Real.sqrt_mul_self (hf.nonneg i)]

private lemma trace_configKernel_sq {n : ℕ} {f : Fin n → ℝ} (hf : IsWeightVector f)
    (D : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.trace (configKernel f D ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n,
        f i * f j * (doubleCenteredMatrix f D i j * doubleCenteredMatrix f D j i) := by
  rw [sq, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [configKernel_apply f D (hf.nonneg i), configKernel_apply f D (hf.nonneg j)]
  have hsq : Real.sqrt (f i * f j) * Real.sqrt (f j * f i) = f i * f j := by
    rw [mul_comm (f j) (f i), Real.mul_self_sqrt (mul_nonneg (hf.nonneg i) (hf.nonneg j))]
  calc Real.sqrt (f i * f j) * doubleCenteredMatrix f D i j *
        (Real.sqrt (f j * f i) * doubleCenteredMatrix f D j i)
      = (Real.sqrt (f i * f j) * Real.sqrt (f j * f i)) *
          (doubleCenteredMatrix f D i j * doubleCenteredMatrix f D j i) := by ring
    _ = f i * f j * (doubleCenteredMatrix f D i j * doubleCenteredMatrix f D j i) := by rw [hsq]

private lemma spectral_pos_of_trace {K : Matrix (Fin 5) (Fin 5) ℝ}
    {U : Matrix (Fin 5) (Fin 4) ℝ} {lam : Fin 4 → ℝ}
    (hK : K = U * Matrix.diagonal lam * Uᵀ) (hU : Uᵀ * U = 1)
    (hlam_nn : ∀ α, 0 ≤ lam α)
    (htr2 : 0 < Matrix.trace (K ^ 2))
    (hc2 : Matrix.trace K ^ 2 < 4 * Matrix.trace (K ^ 2)) :
    0 ≤ spectralMoment lam 1 ∧ 0 < spectralMoment lam 2 ∧ 0 < centeredSpectralMoment lam 2 := by
  have hm1 : spectralMoment lam 1 = (4 : ℝ)⁻¹ * Matrix.trace K := by
    simpa [pow_one] using spectralMoment_eq_trace_pow le_rfl hK hU
  have hm2 : spectralMoment lam 2 = (4 : ℝ)⁻¹ * Matrix.trace (K ^ 2) := by
    simpa using spectralMoment_eq_trace_pow (by decide : 1 ≤ 2) hK hU
  have h1 : 0 ≤ spectralMoment lam 1 := by
    rw [spectralMoment_def]
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun α _ ↦ ?_)
    simpa using hlam_nn α
  have h2 : 0 < spectralMoment lam 2 := by
    rw [hm2]
    linarith
  have h3 : 0 < centeredSpectralMoment lam 2 := by
    rw [centeredSpectralMoment_two (by decide : 0 < 4), hm1, hm2]
    linarith
  exact ⟨h1, h2, h3⟩

/-- Joint non-vacuity theorem for `theorem1_cvMoments`, `theorem1_cvMoments_of_standardKernels`,
`corollary1_rvCumulants`, and `rvExcessKurtosis_eq`: at $n = 5$ with non-uniform weights
$\mathbf{f} = (1/8, 1/8, 1/4, 1/4, 1/4)$ and two non-degenerate Euclidean configurations
(1D and 2D), all standing and spectral positivity/variance hypotheses hold jointly. -/
theorem nonvacuity_weighted_configs_five :
    ∃ (f : Fin 5 → ℝ) (KX KY : Matrix (Fin 5) (Fin 5) ℝ)
      (U V : Matrix (Fin 5) (Fin 4) ℝ) (lam μ : Fin 4 → ℝ),
      IsWeightVector f ∧
      (∃ i j : Fin 5, f i ≠ f j) ∧
      IsStandardKernel f KX ∧ IsStandardKernel f KY ∧
      IsReducedFrame f U ∧ IsReducedFrame f V ∧
      (∀ α, 0 ≤ lam α) ∧ Antitone lam ∧ KX = U * Matrix.diagonal lam * Uᵀ ∧
      (∀ β, 0 ≤ μ β) ∧ Antitone μ ∧ KY = V * Matrix.diagonal μ * Vᵀ ∧
      0 ≤ spectralMoment lam 1 ∧ 0 ≤ spectralMoment μ 1 ∧
      0 < spectralMoment lam 2 ∧ 0 < spectralMoment μ 2 ∧
      0 < centeredSpectralMoment lam 2 ∧ 0 < centeredSpectralMoment μ 2 := by
  let f : Fin 5 → ℝ := ![1 / 8, 1 / 8, 1 / 4, 1 / 4, 1 / 4]
  have hf : IsWeightVector f := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num [f]
    · simp only [Fin.sum_univ_five, Fin.isValue, Matrix.cons_val_zero, f]
      norm_num
  have hf_ne : ∃ i j : Fin 5, f i ≠ f j := ⟨0, 2, by norm_num [f]⟩
  let X : Matrix (Fin 5) (Fin 1) ℝ := Matrix.of fun i _ ↦ (i : ℝ)
  let Y : Matrix (Fin 5) (Fin 2) ℝ := Matrix.of fun i k ↦ if k = 0 then (i : ℝ) else (i : ℝ) ^ 2
  let DX : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun i j ↦ ∑ k : Fin 1, (X i k - X j k) ^ 2
  let DY : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun i j ↦ ∑ k : Fin 2, (Y i k - Y j k) ^ 2
  let KX := configKernel f DX
  let KY := configKernel f DY
  have hKX : IsStandardKernel f KX := isStandardKernel_configKernel hf ⟨X, fun _ _ ↦ rfl⟩
  have hKY : IsStandardKernel f KY := isStandardKernel_configKernel hf ⟨Y, fun _ _ ↦ rfl⟩
  obtain ⟨U, lam, hU, hlam_nn, hlam_anti, hKX_eq⟩ :=
    exists_reduced_spectral_decomp (by decide) hf hKX
  obtain ⟨V, μ, hV, hμ_nn, hμ_anti, hKY_eq⟩ :=
    exists_reduced_spectral_decomp (by decide) hf hKY
  have hBX : doubleCenteredMatrix f DX =
      (centeringMatrix f * X) * (centeringMatrix f * X)ᵀ :=
    doubleCenteredMatrix_eq_centered_mul_transpose (fun _ _ ↦ rfl) hf.2
  have hBY : doubleCenteredMatrix f DY =
      (centeringMatrix f * Y) * (centeringMatrix f * Y)ᵀ :=
    doubleCenteredMatrix_eq_centered_mul_transpose (fun _ _ ↦ rfl) hf.2
  have htrX_pos : 0 < Matrix.trace (KX ^ 2) ∧ Matrix.trace KX ^ 2 < 4 * Matrix.trace (KX ^ 2) := by
    rw [trace_configKernel hf, trace_configKernel_sq hf, hBX]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, centeringMatrix_apply,
      Fin.sum_univ_five, Fin.sum_univ_one, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val_zero, f, X]
    norm_num
  have htrY_pos : 0 < Matrix.trace (KY ^ 2) ∧ Matrix.trace KY ^ 2 < 4 * Matrix.trace (KY ^ 2) := by
    rw [trace_configKernel hf, trace_configKernel_sq hf, hBY]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, centeringMatrix_apply,
      Fin.sum_univ_five, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val_zero, f, Y]
    norm_num
  obtain ⟨hlam1, hlam2, hlam_c2⟩ :=
    spectral_pos_of_trace hKX_eq hU.2.1 hlam_nn htrX_pos.1 htrX_pos.2
  obtain ⟨hμ1, hμ2, hμ_c2⟩ :=
    spectral_pos_of_trace hKY_eq hV.2.1 hμ_nn htrY_pos.1 htrY_pos.2
  exact ⟨f, KX, KY, U, V, lam, μ, hf, hf_ne, hKX, hKY, hU, hV,
    hlam_nn, hlam_anti, hKX_eq, hμ_nn, hμ_anti, hKY_eq,
    hlam1, hμ1, hlam2, hμ2, hlam_c2, hμ_c2⟩

end MainTheorems

end Papers.arxiv_2210_00639
