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

public import Papers.arxiv_2210_00639.ThirdOrderMoments

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Standard-Kernel Traces, Effective Dimensionality, and RV Cumulants up to Order Three

This module translates the first three CV moments into standard-kernel normalized-trace
expressions (`standardKernel_cvMoment_one`, `standardKernel_cvCenteredMoment_two`,
`standardKernel_cvCenteredMoment_three`), defines effective dimensionality $\nu(\bm{\lambda})$
(`effectiveDim`) and spectral skewness $a(\bm{\lambda})$ (`spectralSkewness`), and proves parts
1--3 of Corollary 1: expectation (`rvMoment_one`), variance (`rvVar_eq`), and
skewness (`rvSkewness_eq`) of the rotated RV coefficient under invariant orthogonal integration.

## Main declarations

- `Papers.arxiv_2210_00639.standardKernel_cvMoment_one`,
  `Papers.arxiv_2210_00639.standardKernel_cvCenteredMoment_two`,
  `Papers.arxiv_2210_00639.standardKernel_cvCenteredMoment_three`:
  standard-kernel trace formulations for moments of order $1, 2, 3$.
- `Papers.arxiv_2210_00639.effectiveDim`, `Papers.arxiv_2210_00639.spectralSkewness`:
  effective dimensionality $\nu(\bm{\lambda})$ (Equation (15) / ) and spectral
  skewness $a(\bm{\lambda})$.
- `Papers.arxiv_2210_00639.rvCoeffRot`, `Papers.arxiv_2210_00639.rvMoment`,
  `Papers.arxiv_2210_00639.rvMoment_eq_integral`,
  `Papers.arxiv_2210_00639.rvCenteredMoment`,
  `Papers.arxiv_2210_00639.rvCenteredMoment_eq_integral`,
  `Papers.arxiv_2210_00639.rvVar`, `Papers.arxiv_2210_00639.rvSkewness`,
  `Papers.arxiv_2210_00639.rvExcessKurtosis`:
  rotated RV coefficient and its Haar moments and cumulants.
- `Papers.arxiv_2210_00639.rvMoment_one`, `Papers.arxiv_2210_00639.rvVar_eq`,
  `Papers.arxiv_2210_00639.rvVar_eq_zero_of_effectiveDim_eq`,
  `Papers.arxiv_2210_00639.rvSkewness_eq`: Corollary 1 parts 1--3 (Equations (11)--(13)).

## Source correspondence

- `ArXivVersionFirstRvMomentsFB.tex`:
  - Section 3.1 (, lines 253--305):
    - Theorem 1 trace forms (--, Eqs. (6)--(8)) and
       (Eq. (10)): `standardKernel_cvMoment_one`,
      `standardKernel_cvCenteredMoment_two`, `standardKernel_cvCenteredMoment_three`.
    - Effective dimensionality  (Eq. (15)) and spectral skewness: `effectiveDim`,
      `effectiveDim_eq_spectralMoment`, `effectiveDim_eq_trace`, `effectiveDim_nonneg`,
      `effectiveDim_le`, `one_le_effectiveDim`, `effectiveDim_eq_one_of_single_nonzero`,
      `effectiveDim_eq_max_of_const`, `centeredSpectralMoment_two_eq_effectiveDim`,
      `spectralSkewness`.
    - Corollary 1 parts 1--3 (, Eqs. (11)--(13) / ,
      , ): `rvMoment_eq_integral`,
      `rvCenteredMoment_eq_integral`, `rvMoment_one`, `rvVar_eq`,
      `rvVar_eq_zero_of_effectiveDim_eq`, `rvSkewness_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Matrix
open scoped Matrix

namespace Papers.arxiv_2210_00639

/-! ### 1. Standard-Kernel Traces, Effective Dimensionality, and RV Cumulants (Orders 1--3) -/

section StandardKernelAndRV

private lemma cast_sub_one_rv {n : ℕ} (hn : 1 ≤ n) : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
  rw [Nat.cast_sub hn, Nat.cast_one]

private lemma four_le_denom_ne_zero_rv {n : ℕ} (hn : 4 ≤ n) :
    (n : ℝ) - 1 ≠ 0 ∧ (n : ℝ) - 2 ≠ 0 ∧ (n : ℝ) - 3 ≠ 0 ∧
      (n : ℝ) + 1 ≠ 0 ∧ (n : ℝ) + 3 ≠ 0 := by
  have hn' : (4 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Standard-kernel trace formulation of the first CV moment (Theorem 1 part 1 / Eq. (6) with
Eq. (10) ):
$\mathbb{E}({\tt CV}) = \frac{1}{n - 1} \mathrm{Tr}(\mathbf{K}_X) \mathrm{Tr}(\mathbf{K}_Y)$. -/
theorem standardKernel_cvMoment_one {n : ℕ} (hn : 2 ≤ n)
    {KX KY : Matrix (Fin n) (Fin n) ℝ}
    {U V : Matrix (Fin n) (Fin (n - 1)) ℝ} {lam μ : Fin (n - 1) → ℝ}
    (hjoint : Vᵀ * U * Uᵀ * V = 1)
    (hKX : KX = U * Matrix.diagonal lam * Uᵀ) (hU : Uᵀ * U = 1)
    (hKY : KY = V * Matrix.diagonal μ * Vᵀ) (hV : Vᵀ * V = 1) :
    cvMoment U V lam μ 1 = ((n : ℝ) - 1)⁻¹ * Matrix.trace KX * Matrix.trace KY := by
  have hm_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := cast_sub_one_rv (by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  rw [cvMoment_one hn hjoint, spectralMoment_eq_trace_pow le_rfl hKX hU,
    spectralMoment_eq_trace_pow le_rfl hKY hV, hm_cast]
  simp only [pow_one]
  field_simp

/-- Standard-kernel trace formulation of the second centered CV moment (Theorem 1 part 2 / Eq. (7)
with Eq. (10) ). -/
theorem standardKernel_cvCenteredMoment_two {n : ℕ} (hn : 3 ≤ n)
    {KX KY : Matrix (Fin n) (Fin n) ℝ}
    {U V : Matrix (Fin n) (Fin (n - 1)) ℝ} {lam μ : Fin (n - 1) → ℝ}
    (hjoint : Vᵀ * U * Uᵀ * V = 1)
    (hKX : KX = U * Matrix.diagonal lam * Uᵀ) (hU : Uᵀ * U = 1)
    (hKY : KY = V * Matrix.diagonal μ * Vᵀ) (hV : Vᵀ * V = 1) :
    cvCenteredMoment U V lam μ 2 =
      2 / (((n : ℝ) - 2) * ((n : ℝ) + 1)) *
        (Matrix.trace (KX ^ 2) - ((n : ℝ) - 1)⁻¹ * Matrix.trace KX ^ 2) *
        (Matrix.trace (KY ^ 2) - ((n : ℝ) - 1)⁻¹ * Matrix.trace KY ^ 2) := by
  have hd : 0 < n - 1 := by omega
  have hm_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := cast_sub_one_rv (by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by have : (3 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  have hn2 : (n : ℝ) - 2 ≠ 0 := by have : (3 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  have hnp1 : (n : ℝ) + 1 ≠ 0 := by have : (3 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  rw [cvCenteredMoment_two hn hjoint, centeredSpectralMoment_two hd lam,
    centeredSpectralMoment_two hd μ,
    spectralMoment_eq_trace_pow (by decide : 1 ≤ 2) hKX hU,
    spectralMoment_eq_trace_pow le_rfl hKX hU,
    spectralMoment_eq_trace_pow (by decide : 1 ≤ 2) hKY hV,
    spectralMoment_eq_trace_pow le_rfl hKY hV, hm_cast]
  simp only [pow_one]
  field_simp

/-- Standard-kernel trace formulation of the third centered CV moment (Theorem 1 part 3 / Eq. (8)
with Eq. (10) ). -/
theorem standardKernel_cvCenteredMoment_three {n : ℕ} (hn : 4 ≤ n)
    {KX KY : Matrix (Fin n) (Fin n) ℝ}
    {U V : Matrix (Fin n) (Fin (n - 1)) ℝ} {lam μ : Fin (n - 1) → ℝ}
    (hjoint : Vᵀ * U * Uᵀ * V = 1)
    (hKX : KX = U * Matrix.diagonal lam * Uᵀ) (hU : Uᵀ * U = 1)
    (hKY : KY = V * Matrix.diagonal μ * Vᵀ) (hV : Vᵀ * V = 1) :
    cvCenteredMoment U V lam μ 3 =
      8 * ((n : ℝ) - 1) / (((n : ℝ) - 3) * ((n : ℝ) - 2) * ((n : ℝ) + 1) * ((n : ℝ) + 3)) *
        (Matrix.trace (KX ^ 3) - 3 * ((n : ℝ) - 1)⁻¹ * Matrix.trace (KX ^ 2) * Matrix.trace KX +
          2 * ((n : ℝ) - 1)⁻¹ ^ 2 * Matrix.trace KX ^ 3) *
        (Matrix.trace (KY ^ 3) - 3 * ((n : ℝ) - 1)⁻¹ * Matrix.trace (KY ^ 2) * Matrix.trace KY +
          2 * ((n : ℝ) - 1)⁻¹ ^ 2 * Matrix.trace KY ^ 3) := by
  have hd : 0 < n - 1 := by omega
  have hm_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := cast_sub_one_rv (by omega)
  obtain ⟨hn1, hn2, hn3, hnp1, hnp3⟩ := four_le_denom_ne_zero_rv hn
  rw [cvCenteredMoment_three hn hjoint, centeredSpectralMoment_three hd lam,
    centeredSpectralMoment_three hd μ,
    spectralMoment_eq_trace_pow (by decide : 1 ≤ 3) hKX hU,
    spectralMoment_eq_trace_pow (by decide : 1 ≤ 2) hKX hU,
    spectralMoment_eq_trace_pow le_rfl hKX hU,
    spectralMoment_eq_trace_pow (by decide : 1 ≤ 3) hKY hV,
    spectralMoment_eq_trace_pow (by decide : 1 ≤ 2) hKY hV,
    spectralMoment_eq_trace_pow le_rfl hKY hV, hm_cast]
  simp only [pow_one]
  field_simp

/-- Effective dimensionality (sphericity) of a spectrum $\bm{\lambda}$
(Equation (15) / ):
$\nu(\bm{\lambda}) = (\sum_\alpha \lambda_\alpha)^2 / \sum_\alpha \lambda_\alpha^2$. -/
noncomputable def effectiveDim {m : ℕ} (lam : Fin m → ℝ) : ℝ :=
  (∑ α : Fin m, lam α) ^ 2 / ∑ α : Fin m, lam α ^ 2

/-- Definitional unfolding for `effectiveDim`. -/
theorem effectiveDim_def {m : ℕ} (lam : Fin m → ℝ) :
    effectiveDim lam = (∑ α : Fin m, lam α) ^ 2 / ∑ α : Fin m, lam α ^ 2 := rfl

/-- Expression of `effectiveDim` in terms of spectral moments (Equation (15) / ):
$\nu(\bm{\lambda}) = m \, \overline{\bm{\lambda}}^2 / \overline{\bm{\lambda}^2}$. -/
theorem effectiveDim_eq_spectralMoment {m : ℕ} (hm : 0 < m) (lam : Fin m → ℝ) :
    effectiveDim lam = (m : ℝ) * spectralMoment lam 1 ^ 2 / spectralMoment lam 2 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [effectiveDim_def, spectralMoment_def, spectralMoment_def]
  simp only [pow_one]
  field_simp

/-- Expression of `effectiveDim` as $\mathrm{Tr}(\mathbf{K})^2 / \mathrm{Tr}(\mathbf{K}^2)$
(Equation (15) / ). -/
theorem effectiveDim_eq_trace {n m : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    {U : Matrix (Fin n) (Fin m) ℝ} {lam : Fin m → ℝ}
    (hK : K = U * Matrix.diagonal lam * Uᵀ) (hU : Uᵀ * U = 1) :
    effectiveDim lam = Matrix.trace K ^ 2 / Matrix.trace (K ^ 2) := by
  have h1 : Matrix.trace K = ∑ α : Fin m, lam α := by
    have h := spectralMoment_eq_trace_pow le_rfl hK hU
    simp only [spectralMoment_def, pow_one] at h
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [hK]
    · have hm0 : (m : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hm.ne')
      exact mul_left_cancel₀ hm0 h.symm
  have h2 : Matrix.trace (K ^ 2) = ∑ α : Fin m, lam α ^ 2 := by
    have h := spectralMoment_eq_trace_pow (by decide : 1 ≤ 2) hK hU
    simp only [spectralMoment_def] at h
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [hK]
    · have hm0 : (m : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hm.ne')
      exact mul_left_cancel₀ hm0 h.symm
  rw [effectiveDim_def, h1, h2]

/-- Effective dimensionality is always nonnegative. -/
theorem effectiveDim_nonneg {m : ℕ} (lam : Fin m → ℝ) : 0 ≤ effectiveDim lam :=
  div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Upper bound $\nu(\bm{\lambda}) \le m$ by Cauchy--Schwarz. -/
theorem effectiveDim_le {m : ℕ} (lam : Fin m → ℝ) : effectiveDim lam ≤ (m : ℝ) := by
  rw [effectiveDim_def]
  have hden : 0 ≤ ∑ α : Fin m, lam α ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hden with h0 | hpos
  · rw [← h0, div_zero]
    exact Nat.cast_nonneg m
  · rw [div_le_iff₀ hpos]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
      (fun _ : Fin m ↦ (1 : ℝ)) lam
    simpa [mul_comm] using hcs

/-- Lower bound $1 \le \nu(\bm{\lambda})$ for nonnegative eigenvalues not all zero. -/
theorem one_le_effectiveDim {m : ℕ} {lam : Fin m → ℝ}
    (hnonneg : ∀ α : Fin m, 0 ≤ lam α) (hpos : ∃ α : Fin m, 0 < lam α) :
    1 ≤ effectiveDim lam := by
  rw [effectiveDim_def]
  obtain ⟨α₀, hα₀⟩ := hpos
  have hden_pos : 0 < ∑ α : Fin m, lam α ^ 2 :=
    Finset.sum_pos' (fun α _ ↦ sq_nonneg (lam α)) ⟨α₀, Finset.mem_univ α₀, sq_pos_of_pos hα₀⟩
  rw [one_le_div hden_pos]
  calc ∑ α : Fin m, lam α ^ 2
      ≤ (∑ α : Fin m, lam α) ^ 2 := by
        rw [sq, Finset.sum_mul_sum]
        have hdiag : (∑ α : Fin m, lam α ^ 2) =
            ∑ α : Fin m, ∑ β : Fin m, if β = α then lam α * lam β else 0 := by
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, sq]
        rw [hdiag]
        refine Finset.sum_le_sum fun α _ ↦ Finset.sum_le_sum fun β _ ↦ ?_
        by_cases hβα : β = α
        · subst hβα; simp
        · simp [hβα, mul_nonneg (hnonneg α) (hnonneg β)]

/-- Univariate extremum: if all eigenvalues except at most one vanish (with `lam α₀ ≠ 0`), then
$\nu(\bm{\lambda}) = 1$ (Section 3.1 following Eq. (15) / ). -/
theorem effectiveDim_eq_one_of_single_nonzero {m : ℕ} {lam : Fin m → ℝ} {α₀ : Fin m}
    (hne : lam α₀ ≠ 0) (hzero : ∀ α : Fin m, α ≠ α₀ → lam α = 0) :
    effectiveDim lam = 1 := by
  rw [effectiveDim_def]
  have hs1 : (∑ α : Fin m, lam α) = lam α₀ :=
    Finset.sum_eq_single α₀ (fun α _ hα ↦ hzero α hα) (fun h ↦ (h (Finset.mem_univ α₀)).elim)
  have hs2 : (∑ α : Fin m, lam α ^ 2) = lam α₀ ^ 2 :=
    Finset.sum_eq_single α₀ (fun α _ hα ↦ by rw [hzero α hα, zero_pow two_ne_zero])
      (fun h ↦ (h (Finset.mem_univ α₀)).elim)
  rw [hs1, hs2, div_self (pow_ne_zero 2 hne)]

/-- Uniform dilatation extremum: for constant nonzero spectrum `lam = fun _ ↦ c` (corresponding
to a uniform dilatation $c \mathbf{D}_X^0$ of the discrete distances), $\nu(\bm{\lambda}) = m$
(Section 3.1 following Eq. (15) / ). -/
theorem effectiveDim_eq_max_of_const {m : ℕ} (hm : 0 < m) {c : ℝ} (hc : c ≠ 0) :
    effectiveDim (fun _ : Fin m ↦ c) = (m : ℝ) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [effectiveDim_def]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- Relation between `centeredSpectralMoment lam 2` and `effectiveDim lam`:
$\overline{\bm{\lambda}_c^2} = \overline{\bm{\lambda}^2} (1 - \nu(\bm{\lambda}) / m)$. -/
theorem centeredSpectralMoment_two_eq_effectiveDim {m : ℕ} (hm : 0 < m) (lam : Fin m → ℝ)
    (hlam2 : spectralMoment lam 2 ≠ 0) :
    centeredSpectralMoment lam 2 =
      spectralMoment lam 2 * (1 - effectiveDim lam / (m : ℝ)) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [centeredSpectralMoment_two hm, effectiveDim_eq_spectralMoment hm]
  field_simp

/-- Spectral skewness $a(\bm{\lambda}) = \overline{\bm{\lambda}_c^3} /
(\overline{\bm{\lambda}_c^2})^{3/2}$ (Section 3.1 following Corollary 1). -/
noncomputable def spectralSkewness {m : ℕ} (lam : Fin m → ℝ) : ℝ :=
  centeredSpectralMoment lam 3 / centeredSpectralMoment lam 2 ^ ((3 : ℝ) / 2)

/-- Definitional unfolding for `spectralSkewness`. -/
theorem spectralSkewness_def {m : ℕ} (lam : Fin m → ℝ) :
    spectralSkewness lam =
      centeredSpectralMoment lam 3 / centeredSpectralMoment lam 2 ^ ((3 : ℝ) / 2) := rfl

/-- Rotated weighted RV coefficient ${\tt RV}(\mathbf{T}) =
{\tt CV}(\mathbf{T}) / \sqrt{(m \overline{\bm{\lambda}^2})(m \overline{\bm{\mu}^2})}$. -/
noncomputable def rvCoeffRot {n m : ℕ} (U V : Matrix (Fin n) (Fin m) ℝ)
    (lam μ : Fin m → ℝ) (T : Matrix.orthogonalGroup (Fin m) ℝ) : ℝ :=
  cvCoeffRot U V lam μ T /
    Real.sqrt (((m : ℝ) * spectralMoment lam 2) * ((m : ℝ) * spectralMoment μ 2))

/-- Definitional unfolding for `rvCoeffRot`. -/
theorem rvCoeffRot_def {n m : ℕ} (U V : Matrix (Fin n) (Fin m) ℝ)
    (lam μ : Fin m → ℝ) (T : Matrix.orthogonalGroup (Fin m) ℝ) :
    rvCoeffRot U V lam μ T =
      cvCoeffRot U V lam μ T /
        Real.sqrt (((m : ℝ) * spectralMoment lam 2) * ((m : ℝ) * spectralMoment μ 2)) := rfl

/-- `rvCoeffRot U V lam μ T` equals `rvCoeff` applied to the rotated standard kernel
$\mathbf{U}\mathbf{T}\bm{\Lambda}\mathbf{T}^\top\mathbf{U}^\top$ and
$\mathbf{V}\mathbf{M}\mathbf{V}^\top$. -/
theorem rvCoeffRot_eq_rvCoeff {n m : ℕ} (hm : 0 < m)
    {U V : Matrix (Fin n) (Fin m) ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (lam μ : Fin m → ℝ) (T : Matrix.orthogonalGroup (Fin m) ℝ) :
    rvCoeffRot U V lam μ T =
      rvCoeff ((U * T.1) * Matrix.diagonal lam * (U * T.1)ᵀ)
        (V * Matrix.diagonal μ * Vᵀ) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hUT : (U * T.1)ᵀ * (U * T.1) = 1 := by
    have hTT : T.1ᵀ * T.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp T.2
    calc (U * T.1)ᵀ * (U * T.1)
        = T.1ᵀ * (Uᵀ * U) * T.1 := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hU, Matrix.mul_one, hTT]
  have hnum : cvCoeffRot U V lam μ T =
      Matrix.trace (((U * T.1) * Matrix.diagonal lam * (U * T.1)ᵀ) *
        (V * Matrix.diagonal μ * Vᵀ)) := by
    rw [cvCoeffRot_def, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  have htrX : Matrix.trace (((U * T.1) * Matrix.diagonal lam * (U * T.1)ᵀ) ^ 2) =
      (m : ℝ) * spectralMoment lam 2 := by
    have h := spectralMoment_eq_trace_pow (lam := lam) (by decide : 1 ≤ 2) rfl hUT
    rw [h]
    field_simp
  have htrY : Matrix.trace ((V * Matrix.diagonal μ * Vᵀ) ^ 2) =
      (m : ℝ) * spectralMoment μ 2 := by
    have h := spectralMoment_eq_trace_pow (lam := μ) (by decide : 1 ≤ 2) rfl hV
    rw [h]
    field_simp
  rw [rvCoeffRot_def, rvCoeff_def, hnum, htrX, htrY]

/-- `q`-th uncentered Haar moment of the rotated RV coefficient. -/
noncomputable def rvMoment {n m : ℕ} (U V : Matrix (Fin n) (Fin m) ℝ)
    (lam μ : Fin m → ℝ) (q : ℕ) : ℝ :=
  cvMoment U V lam μ q /
    Real.sqrt (((m : ℝ) * spectralMoment lam 2) * ((m : ℝ) * spectralMoment μ 2)) ^ q

/-- Definitional unfolding for `rvMoment`. -/
theorem rvMoment_def {n m : ℕ} (U V : Matrix (Fin n) (Fin m) ℝ) (lam μ : Fin m → ℝ) (q : ℕ) :
    rvMoment U V lam μ q = cvMoment U V lam μ q /
      Real.sqrt (((m : ℝ) * spectralMoment lam 2) * ((m : ℝ) * spectralMoment μ 2)) ^ q := rfl

/-- `q`-th centered Haar moment of the rotated RV coefficient. -/
noncomputable def rvCenteredMoment {n m : ℕ} (U V : Matrix (Fin n) (Fin m) ℝ)
    (lam μ : Fin m → ℝ) (q : ℕ) : ℝ :=
  cvCenteredMoment U V lam μ q /
    Real.sqrt (((m : ℝ) * spectralMoment lam 2) * ((m : ℝ) * spectralMoment μ 2)) ^ q

/-- Definitional unfolding for `rvCenteredMoment`. -/
theorem rvCenteredMoment_def {n m : ℕ} (U V : Matrix (Fin n) (Fin m) ℝ)
    (lam μ : Fin m → ℝ) (q : ℕ) : rvCenteredMoment U V lam μ q = cvCenteredMoment U V lam μ q /
      Real.sqrt (((m : ℝ) * spectralMoment lam 2) * ((m : ℝ) * spectralMoment μ 2)) ^ q := rfl

/-- Integral representation of `rvMoment`: $\mathbb{E}({\tt RV}^q) =
\int_{\mathbb{O}_m} {\tt RV}(\mathbf{T})^q \, d\mu(\mathbf{T})$. -/
theorem rvMoment_eq_integral {n m : ℕ} (U V : Matrix (Fin n) (Fin m) ℝ)
    (lam μ : Fin m → ℝ) (q : ℕ) :
    rvMoment U V lam μ q =
      ∫ T : Matrix.orthogonalGroup (Fin m) ℝ,
        rvCoeffRot U V lam μ T ^ q ∂MeasureTheory.orthogonalHaarProbMeasure m := by
  rw [rvMoment_def, cvMoment_def, div_eq_mul_inv, ← MeasureTheory.integral_mul_const]
  refine MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun T ↦ ?_)
  dsimp only
  rw [← div_eq_mul_inv, rvCoeffRot_def, div_pow]

/-- Integral representation of `rvCenteredMoment`: $\mathbb{E}({\tt RV}_c^q) =
\int_{\mathbb{O}_m} ({\tt RV}(\mathbf{T}) - \mathbb{E}({\tt RV}))^q \, d\mu(\mathbf{T})$. -/
theorem rvCenteredMoment_eq_integral {n m : ℕ} (U V : Matrix (Fin n) (Fin m) ℝ)
    (lam μ : Fin m → ℝ) (q : ℕ) :
    rvCenteredMoment U V lam μ q =
      ∫ T : Matrix.orthogonalGroup (Fin m) ℝ,
        (rvCoeffRot U V lam μ T - rvMoment U V lam μ 1) ^ q
        ∂MeasureTheory.orthogonalHaarProbMeasure m := by
  rw [rvCenteredMoment_def, cvCenteredMoment_def, div_eq_mul_inv,
    ← MeasureTheory.integral_mul_const]
  refine MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun T ↦ ?_)
  dsimp only
  rw [← div_eq_mul_inv, cvCoeffRotCentered_def, rvCoeffRot_def, rvMoment_def, pow_one,
    ← sub_div, div_pow]

/-- Variance $\mathbb{V}\mathrm{ar}({\tt RV}) = \mathbb{E}({\tt RV}_c^2)$. -/
noncomputable def rvVar {n m : ℕ} (U V : Matrix (Fin n) (Fin m) ℝ)
    (lam μ : Fin m → ℝ) : ℝ :=
  rvCenteredMoment U V lam μ 2

/-- Definitional unfolding for `rvVar`. -/
theorem rvVar_def {n m : ℕ} (U V : Matrix (Fin n) (Fin m) ℝ) (lam μ : Fin m → ℝ) :
    rvVar U V lam μ = rvCenteredMoment U V lam μ 2 := rfl

/-- Skewness $\mathbb{A}({\tt RV}) = \mathbb{E}({\tt RV}_c^3) / \mathbb{E}({\tt RV}_c^2)^{3/2}$. -/
noncomputable def rvSkewness {n m : ℕ} (U V : Matrix (Fin n) (Fin m) ℝ)
    (lam μ : Fin m → ℝ) : ℝ :=
  rvCenteredMoment U V lam μ 3 / rvCenteredMoment U V lam μ 2 ^ ((3 : ℝ) / 2)

/-- Definitional unfolding for `rvSkewness`. -/
theorem rvSkewness_def {n m : ℕ} (U V : Matrix (Fin n) (Fin m) ℝ) (lam μ : Fin m → ℝ) :
    rvSkewness U V lam μ =
      rvCenteredMoment U V lam μ 3 / rvCenteredMoment U V lam μ 2 ^ ((3 : ℝ) / 2) := rfl

/-- Excess kurtosis $\mathbb{\Gamma}({\tt RV}) =
\mathbb{E}({\tt RV}_c^4) / \mathbb{E}({\tt RV}_c^2)^2 - 3$. -/
noncomputable def rvExcessKurtosis {n m : ℕ} (U V : Matrix (Fin n) (Fin m) ℝ)
    (lam μ : Fin m → ℝ) : ℝ :=
  rvCenteredMoment U V lam μ 4 / rvCenteredMoment U V lam μ 2 ^ 2 - 3

/-- Definitional unfolding for `rvExcessKurtosis`. -/
theorem rvExcessKurtosis_def {n m : ℕ} (U V : Matrix (Fin n) (Fin m) ℝ) (lam μ : Fin m → ℝ) :
    rvExcessKurtosis U V lam μ =
      rvCenteredMoment U V lam μ 4 / rvCenteredMoment U V lam μ 2 ^ 2 - 3 := rfl

/-- Corollary 1 part 1 (Equation (11) /  of `arXiv:2210.00639`):
expectation of the rotated RV coefficient:
$\mathbb{E}({\tt RV}) =
\frac{\overline{\bm{\lambda}}\overline{\bm{\mu}}}
  {\sqrt{\overline{\bm{\lambda}^2}\overline{\bm{\mu}^2}}} =
\frac{\sqrt{\nu(\bm{\lambda})\nu(\bm{\mu})}}{n - 1}$. -/
theorem rvMoment_one {n : ℕ} (hn : 2 ≤ n)
    {U V : Matrix (Fin n) (Fin (n - 1)) ℝ} (hjoint : Vᵀ * U * Uᵀ * V = 1)
    {lam μ : Fin (n - 1) → ℝ}
    (hlam1 : 0 ≤ spectralMoment lam 1) (hμ1 : 0 ≤ spectralMoment μ 1)
    (hlam2 : 0 ≤ spectralMoment lam 2) (hμ2 : 0 ≤ spectralMoment μ 2) :
    rvMoment U V lam μ 1 =
      spectralMoment lam 1 * spectralMoment μ 1 /
        Real.sqrt (spectralMoment lam 2 * spectralMoment μ 2) ∧
    rvMoment U V lam μ 1 =
      Real.sqrt (effectiveDim lam * effectiveDim μ) / ((n : ℝ) - 1) := by
  have hd : 0 < n - 1 := by omega
  have hm_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := cast_sub_one_rv (by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  have hn1_nonneg : 0 ≤ (n : ℝ) - 1 := by linarith
  have hden : Real.sqrt ((((n - 1 : ℕ) : ℝ) * spectralMoment lam 2) *
        (((n - 1 : ℕ) : ℝ) * spectralMoment μ 2)) =
      ((n : ℝ) - 1) * Real.sqrt (spectralMoment lam 2 * spectralMoment μ 2) := by
    rw [hm_cast]
    have hrew : (((n : ℝ) - 1) * spectralMoment lam 2) * (((n : ℝ) - 1) * spectralMoment μ 2) =
        ((n : ℝ) - 1) ^ 2 * (spectralMoment lam 2 * spectralMoment μ 2) := by ring
    rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn1_nonneg]
  have hpart1 : rvMoment U V lam μ 1 =
      spectralMoment lam 1 * spectralMoment μ 1 /
        Real.sqrt (spectralMoment lam 2 * spectralMoment μ 2) := by
    rw [rvMoment_def, pow_one, cvMoment_one hn hjoint, hden]
    field_simp
  refine ⟨hpart1, ?_⟩
  rw [hpart1, effectiveDim_eq_spectralMoment hd lam, effectiveDim_eq_spectralMoment hd μ, hm_cast]
  rcases eq_or_lt_of_le hlam2 with h0 | hlam2_pos
  · simp [← h0]
  · rcases eq_or_lt_of_le hμ2 with h0 | hμ2_pos
    · simp [← h0]
    · have hsq_prod : Real.sqrt (((n : ℝ) - 1) * spectralMoment lam 1 ^ 2 / spectralMoment lam 2 *
          (((n : ℝ) - 1) * spectralMoment μ 1 ^ 2 / spectralMoment μ 2)) =
          ((n : ℝ) - 1) * (spectralMoment lam 1 * spectralMoment μ 1) /
            Real.sqrt (spectralMoment lam 2 * spectralMoment μ 2) := by
        have hrew : ((n : ℝ) - 1) * spectralMoment lam 1 ^ 2 / spectralMoment lam 2 *
            (((n : ℝ) - 1) * spectralMoment μ 1 ^ 2 / spectralMoment μ 2) =
            (((n : ℝ) - 1) * (spectralMoment lam 1 * spectralMoment μ 1)) ^ 2 /
              (spectralMoment lam 2 * spectralMoment μ 2) := by ring
        rw [hrew, Real.sqrt_div (sq_nonneg _),
          Real.sqrt_sq (mul_nonneg hn1_nonneg (mul_nonneg hlam1 hμ1))]
      rw [hsq_prod]
      field_simp

/-- Corollary 1 part 2 (Equation (12) /  of `arXiv:2210.00639`):
variance of the rotated RV coefficient:
$\mathbb{V}\mathrm{ar}({\tt RV}) =
\frac{2(n - 1 - \nu(\bm{\lambda}))(n - 1 - \nu(\bm{\mu}))}{(n - 2)(n - 1)^2(n + 1)}$. -/
theorem rvVar_eq {n : ℕ} (hn : 3 ≤ n)
    {U V : Matrix (Fin n) (Fin (n - 1)) ℝ} (hjoint : Vᵀ * U * Uᵀ * V = 1)
    {lam μ : Fin (n - 1) → ℝ}
    (hlam2 : 0 < spectralMoment lam 2) (hμ2 : 0 < spectralMoment μ 2) :
    rvVar U V lam μ =
      2 * ((n : ℝ) - 1 - effectiveDim lam) * ((n : ℝ) - 1 - effectiveDim μ) /
        (((n : ℝ) - 2) * ((n : ℝ) - 1) ^ 2 * ((n : ℝ) + 1)) := by
  have hd : 0 < n - 1 := by omega
  have hm_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := cast_sub_one_rv (by omega)
  have hn' : (3 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hn2 : (n : ℝ) - 2 ≠ 0 := by linarith
  have hnp1 : (n : ℝ) + 1 ≠ 0 := by linarith
  have hn1_pos : 0 < (n : ℝ) - 1 := by linarith
  have hsq : Real.sqrt ((((n - 1 : ℕ) : ℝ) * spectralMoment lam 2) *
        (((n - 1 : ℕ) : ℝ) * spectralMoment μ 2)) ^ 2 =
      ((n : ℝ) - 1) ^ 2 * (spectralMoment lam 2 * spectralMoment μ 2) := by
    rw [hm_cast, Real.sq_sqrt (mul_nonneg (mul_nonneg hn1_pos.le hlam2.le)
      (mul_nonneg hn1_pos.le hμ2.le))]
    ring
  rw [rvVar_def, rvCenteredMoment_def, cvCenteredMoment_two hn hjoint, hsq,
    centeredSpectralMoment_two_eq_effectiveDim hd lam hlam2.ne',
    centeredSpectralMoment_two_eq_effectiveDim hd μ hμ2.ne', hm_cast]
  field_simp

/-- When $\nu(\bm{\lambda}) = n - 1$ (uniform dilatation of discrete distances, Section 3.1
following Eq. (15) / ), the variance of ${\tt RV}$ vanishes. -/
theorem rvVar_eq_zero_of_effectiveDim_eq {n : ℕ} (hn : 3 ≤ n)
    {U V : Matrix (Fin n) (Fin (n - 1)) ℝ} (hjoint : Vᵀ * U * Uᵀ * V = 1)
    {lam μ : Fin (n - 1) → ℝ}
    (hlam2 : 0 < spectralMoment lam 2) (hμ2 : 0 < spectralMoment μ 2)
    (hdim : effectiveDim lam = (n : ℝ) - 1) :
    rvVar U V lam μ = 0 := by
  rw [rvVar_eq hn hjoint hlam2 hμ2, hdim, sub_self, mul_zero, zero_mul, zero_div]

/-- Corollary 1 part 3 (Equation (13) /  of `arXiv:2210.00639`):
skewness of the rotated RV coefficient:
$\mathbb{A}({\tt RV}) =
\frac{\sqrt{8(n - 2)(n + 1)}}{(n - 3)(n + 3)} a(\bm{\lambda}) a(\bm{\mu})$. -/
theorem rvSkewness_eq {n : ℕ} (hn : 4 ≤ n)
    {U V : Matrix (Fin n) (Fin (n - 1)) ℝ} (hjoint : Vᵀ * U * Uᵀ * V = 1)
    {lam μ : Fin (n - 1) → ℝ}
    (hlam2 : 0 < spectralMoment lam 2) (hμ2 : 0 < spectralMoment μ 2)
    (hlam_c2 : 0 < centeredSpectralMoment lam 2) (hμ_c2 : 0 < centeredSpectralMoment μ 2) :
    rvSkewness U V lam μ =
      Real.sqrt (8 * ((n : ℝ) - 2) * ((n : ℝ) + 1)) / (((n : ℝ) - 3) * ((n : ℝ) + 3)) *
        spectralSkewness lam * spectralSkewness μ := by
  have hd : 0 < n - 1 := by omega
  have hm_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := cast_sub_one_rv (by omega)
  have hn' : (4 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  obtain ⟨hn1, hn2, hn3, hnp1, hnp3⟩ := four_le_denom_ne_zero_rv hn
  have hn1_pos : 0 < (n : ℝ) - 1 := by linarith
  have hn2_pos : 0 < (n : ℝ) - 2 := by linarith
  have hnp1_pos : 0 < (n : ℝ) + 1 := by linarith
  set D := Real.sqrt ((((n - 1 : ℕ) : ℝ) * spectralMoment lam 2) *
    (((n - 1 : ℕ) : ℝ) * spectralMoment μ 2))
  have hD_pos : 0 < D := Real.sqrt_pos.mpr
    (mul_pos (mul_pos (hm_cast ▸ hn1_pos) hlam2) (mul_pos (hm_cast ▸ hn1_pos) hμ2))
  have hD_sq : D ^ 2 = ((n : ℝ) - 1) ^ 2 * (spectralMoment lam 2 * spectralMoment μ 2) := by
    dsimp only [D]
    rw [hm_cast, Real.sq_sqrt (mul_nonneg (mul_nonneg hn1_pos.le hlam2.le)
      (mul_nonneg hn1_pos.le hμ2.le))]
    ring
  have hD_rpow : (D ^ 2) ^ ((3 : ℝ) / 2) = D ^ 3 := by
    rw [← Real.rpow_natCast D 2, ← Real.rpow_mul hD_pos.le,
      show ((2 : ℕ) : ℝ) * ((3 : ℝ) / 2) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hnum_c2 : 0 ≤ 2 * ((n : ℝ) - 1) ^ 2 / (((n : ℝ) - 2) * ((n : ℝ) + 1)) *
      centeredSpectralMoment lam 2 * centeredSpectralMoment μ 2 :=
    mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (mul_nonneg hn2_pos.le hnp1_pos.le)) hlam_c2.le) hμ_c2.le
  rw [rvSkewness_def, rvCenteredMoment_def, rvCenteredMoment_def,
    cvCenteredMoment_three hn hjoint, cvCenteredMoment_two (by omega) hjoint,
    Real.div_rpow hnum_c2 (sq_nonneg D), hD_rpow,
    div_div_div_eq, show Real.sqrt ((((n - 1 : ℕ) : ℝ) * spectralMoment lam 2) *
      (((n - 1 : ℕ) : ℝ) * spectralMoment μ 2)) = D from rfl,
    mul_comm _ (D ^ 3), mul_div_mul_left _ _ (pow_ne_zero 3 hD_pos.ne'),
    spectralSkewness_def, spectralSkewness_def]
  have hsplit : (2 * ((n : ℝ) - 1) ^ 2 / (((n : ℝ) - 2) * ((n : ℝ) + 1)) *
      centeredSpectralMoment lam 2 * centeredSpectralMoment μ 2) ^ ((3 : ℝ) / 2) =
      (2 * ((n : ℝ) - 1) ^ 2 / (((n : ℝ) - 2) * ((n : ℝ) + 1))) ^ ((3 : ℝ) / 2) *
        centeredSpectralMoment lam 2 ^ ((3 : ℝ) / 2) *
        centeredSpectralMoment μ 2 ^ ((3 : ℝ) / 2) := by
    rw [Real.mul_rpow (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
          (mul_nonneg hn2_pos.le hnp1_pos.le)) hlam_c2.le) hμ_c2.le,
      Real.mul_rpow (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
        (mul_nonneg hn2_pos.le hnp1_pos.le)) hlam_c2.le]
  have hconst : (2 * ((n : ℝ) - 1) ^ 2 / (((n : ℝ) - 2) * ((n : ℝ) + 1))) ^ ((3 : ℝ) / 2) =
      2 * Real.sqrt 2 * ((n : ℝ) - 1) ^ 3 /
        ((((n : ℝ) - 2) * ((n : ℝ) + 1)) * Real.sqrt (((n : ℝ) - 2) * ((n : ℝ) + 1))) := by
    have hpow3 : ∀ x : ℝ, 0 ≤ x → x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := fun x hx ↦ by
      rw [show (3 : ℝ) / 2 = (1 : ℝ) / 2 + 1 by norm_num, Real.rpow_add_one' hx (by norm_num),
        Real.sqrt_eq_rpow]
      ring
    rw [hpow3 _ (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (mul_nonneg hn2_pos.le hnp1_pos.le)),
      Real.sqrt_div (mul_nonneg (by norm_num) (sq_nonneg _)),
      Real.sqrt_mul (by norm_num), Real.sqrt_sq hn1_pos.le, div_mul_div_comm]
    ring
  have hsqrt_prod : Real.sqrt (8 * ((n : ℝ) - 2) * ((n : ℝ) + 1)) =
      2 * Real.sqrt 2 * Real.sqrt (((n : ℝ) - 2) * ((n : ℝ) + 1)) := by
    have hrew : 8 * ((n : ℝ) - 2) * ((n : ℝ) + 1) =
        2 ^ 2 * (2 * (((n : ℝ) - 2) * ((n : ℝ) + 1))) := by ring
    rw [hrew, Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq (by norm_num), Real.sqrt_mul (by norm_num)]
    ring
  rw [hsplit, hconst, hsqrt_prod]
  have hs1 : Real.sqrt (((n : ℝ) - 2) * ((n : ℝ) + 1)) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos hn2_pos hnp1_pos)).ne'
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hc_lam : centeredSpectralMoment lam 2 ^ ((3 : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos hlam_c2 _).ne'
  have hc_mu : centeredSpectralMoment μ 2 ^ ((3 : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos hμ_c2 _).ne'
  field_simp
  simp only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

end StandardKernelAndRV

end Papers.arxiv_2210_00639
