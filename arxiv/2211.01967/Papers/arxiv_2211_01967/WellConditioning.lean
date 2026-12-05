module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viviana Giunzioni, John E. Ortiz G., Adrien
   Merlini, Simon B. Adrian, Francesco P. Andriulli, "On a Calder\'on preconditioner for the
   symmetric formulation of the electroencephalography forward problem without barycentric
   refinements", arXiv:2211.01967 (v1), https://arxiv.org/abs/2211.01967, DOI:
   https://doi.org/10.1016/j.jcp.2023.112374. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Perturbation
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# Well-Conditioning Analysis of the Calderón-Preconditioned EEG Symmetric Formulation

Formalization of Section 3 (`\label{sec:condH}`, Eqs. 522–555) and
Section 4.4 (`\label{sec:well_cond}`, Eqs. 845–1042) of Giunzioni, Ortiz G., Merlini, Adrian, and
Andriulli, *On a Calderón preconditioner for the symmetric formulation of the
electroencephalography forward problem without barycentric refinements* (`arXiv:2211.01967v1`):

1. **Dense-discretization and high-contrast breakdown (Sections 3.1–3.2, Eqs. 522–555)**:
   `singleLayerSphereEig`, `hypersingularSphereEig`,
   `abs_hypersingularSphereEig_div_singleLayerSphereEig`,
   `tendsto_abs_hypersingularSphereEig_div_singleLayerSphereEig`, `contrastRatio`,
   `contrastRatio_le_sq_max_sum_inv_sum`, `tendsto_max_sum_inv_sum_atTop`.
2. **Euclidean condition number and high-contrast bound (Eqs. 845–856, via `Matrix.l2CondNumber`)**:
   `euclideanCondNum_preconditioned_le`, `euclideanCondNum_preconditioned_uniform_of_le`,
   `tendsto_euclideanCondNum_preconditioned_le`.
3. **One-compartment block expansion and spherical-harmonic symbol limits (Eqs. 867–928)**:
   `qVCoeff`, `qCCoeff`, `alphaCoeff`, `betaCoeff`, `epsilonCoeff`, `deltaCoeff`, `gammaCoeff`,
   `etaCoeff`, `oneCompartment_Zp_eq_add`, `dsDeltaDEig`, `tendsto_dsDeltaDEig`, `dsDeltaSEig`,
   `tendsto_dsDeltaSEig`, `tendsto_mul_dsDeltaSEig`, `not_tendsto_mul_dsDeltaSEig_eighth`.
4. **One- and $N$-compartment principal-part spectrum and high-contrast limits (Eqs. 950–1042)**:
   `rectId`, `principalPartOne`, `eigLambda2`, `eigLambda3`, `eigLambda1Ge`, `eigLambda1Lt`,
   `betaCoeff_mul_deltaCoeff_eq_etaCoeff_sq`, `posDef_principalPartOne_of_det_pos`,
   `posDef_principalPartOne_coeff`, `charpoly_principalPartOne_of_le`,
   `charpoly_principalPartOne_of_lt`, `mem_spectrum_principalPartOne_iff`,
   `spectralCondOne_mesh_independent`, `sSup_div_sInf_spectrum_principalPartOne`,
   `scalingCoeffs_eq_contrast`, `spectralCondOne_sub_one_le`,
   `spectralCondOne_brainSkull_sub_one_le`, `tendsto_spectralCondOne_atTop`, `principalPartN`,
   `posDef_principalPartN_of_det_pos`, `posDef_principalPartN_coeff`,
   `posDef_principalPartN_threeSphere`, `mem_spectrum_principalPartN_iff`,
   `alternatingConductivity`, `principalPartNAlternating`, `spectralCondNAlternating_sub_one_le`,
   `tendsto_spectralCondNAlternating_atTop`, `literalEtaCoeff`,
   `not_posDef_principalPartN_literal_line1016`.

## Formalization Notes

- **Section 4.4, line 928**: The source writes $R_1 \lambda_n(\mathcal{D}^* \Delta_\Gamma
  \mathcal{S}) \to +1/8$ as $n \to \infty$, whereas Eq. (925) gives $\lambda_n(\mathcal{D}^*
  \Delta_\Gamma \mathcal{S}) = -\frac{1}{R_1}\frac{n(n+1)}{2(2n+1)^2} \to -\frac{1}{8 R_1}$, so
  $R_1 \lambda_n(\mathcal{D}^* \Delta_\Gamma \mathcal{S}) \to -1/8$ (`tendsto_mul_dsDeltaSEig`,
  `not_tendsto_mul_dsDeltaSEig_eighth`).
- **Section 4.4.2, line 1016**: The $(2,2)$ diagonal block of $\tilde{\mathbf{Z}}$ prints
  $\sigma_n^{-1} + \sigma_n^{-1}$, a typographical slip for $\sigma_n^{-1} + \sigma_{n+1}^{-1}$
  matching Eqs. (1004)–(1007) (refuted in `not_posDef_principalPartN_literal_line1016`).
-/

public section

noncomputable section

namespace Papers.arxiv_2211_01967

open Filter Matrix Polynomial Topology
open scoped Matrix.Norms.L2Operator

/-! ### Sections 3.1–3.2: Dense-Discretization and High-Contrast Breakdown -/

section BreakdownAnalysis

/-- Spherical-harmonic eigenvalue $\lambda_{l,\mathcal{S}_{ii}} = \frac{R_i}{2l + 1}$ of the
single-layer operator on a sphere of radius $R_i$ (Section 3.1, Eq. 522). -/
def singleLayerSphereEig (R : ℝ) (l : ℕ) : ℝ := R / (2 * (l : ℝ) + 1)
@[simp, grind =] theorem singleLayerSphereEig_apply (R : ℝ) (l : ℕ) :
    singleLayerSphereEig R l = R / (2 * (l : ℝ) + 1) := by rw [singleLayerSphereEig]

/-- Spherical-harmonic eigenvalue $\lambda_{l,\mathcal{N}_{ii}} = -\frac{l(l+1)}{R_i(2l+1)}$ of the
hypersingular operator on a sphere of radius $R_i$ (Section 3.1, Eq. 523). -/
def hypersingularSphereEig (R : ℝ) (l : ℕ) : ℝ :=
  -((l : ℝ) * ((l : ℝ) + 1)) / (R * (2 * (l : ℝ) + 1))
@[simp, grind =] theorem hypersingularSphereEig_apply (R : ℝ) (l : ℕ) :
    hypersingularSphereEig R l = -((l : ℝ) * ((l : ℝ) + 1)) / (R * (2 * (l : ℝ) + 1)) := by
  rw [hypersingularSphereEig]

theorem singleLayerSphereEig_pos {R : ℝ} (hR : 0 < R) (l : ℕ) :
    0 < singleLayerSphereEig R l := by rw [singleLayerSphereEig_apply]; positivity

theorem hypersingularSphereEig_nonpos {R : ℝ} (hR : 0 < R) (l : ℕ) :
    hypersingularSphereEig R l ≤ 0 := by
  rw [hypersingularSphereEig_apply]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)

/-- Singular-value ratio $|\lambda_{l,\mathcal{N}_{ii}}| / \lambda_{l,\mathcal{S}_{ii}} =
\frac{l(l+1)}{R_i^2}$ on a sphere of radius $R_i > 0$ (Section 3.1, Eqs. 522–523, 543–546). -/
theorem abs_hypersingularSphereEig_div_singleLayerSphereEig {R : ℝ} (hR : 0 < R) (l : ℕ) :
    |hypersingularSphereEig R l| / singleLayerSphereEig R l = (l : ℝ) * ((l : ℝ) + 1) / R ^ 2 := by
  rw [abs_of_nonpos (hypersingularSphereEig_nonpos hR l), hypersingularSphereEig_apply,
    singleLayerSphereEig_apply]
  field_simp [hR.ne']

/-- Unbounded growth $|\lambda_{l,\mathcal{N}_{ii}}| / \lambda_{l,\mathcal{S}_{ii}} \to \infty$ as
$l \to \infty$, demonstrating dense-discretization ill-conditioning (Section 3.1, Eqs. 543–546). -/
theorem tendsto_abs_hypersingularSphereEig_div_singleLayerSphereEig {R : ℝ} (hR : 0 < R) :
    Tendsto (fun l : ℕ ↦ |hypersingularSphereEig R l| / singleLayerSphereEig R l) atTop atTop := by
  simp_rw [abs_hypersingularSphereEig_div_singleLayerSphereEig hR]
  have hlin : Tendsto (fun l : ℕ ↦ (l : ℝ) * (1 / R ^ 2)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [eventually_ge_atTop 1] with l hl
  have hl1 : (1 : ℝ) ≤ (l : ℝ) + 1 := by linarith [(Nat.cast_nonneg (α := ℝ) l)]
  have hmul : (l : ℝ) * 1 ≤ (l : ℝ) * ((l : ℝ) + 1) :=
    mul_le_mul_of_nonneg_left hl1 (Nat.cast_nonneg l)
  calc (l : ℝ) * (1 / R ^ 2) = ((l : ℝ) * 1) / R ^ 2 := by ring
    _ ≤ ((l : ℝ) * ((l : ℝ) + 1)) / R ^ 2 := div_le_div_of_nonneg_right hmul (sq_nonneg R)

/-- Conductivity contrast ratio $\mathrm{CR}_i := \max(\sigma_i, \sigma_{i+1}) /
\min(\sigma_i, \sigma_{i+1})$ between adjacent compartments (Section 3.2, Eq. 555). -/
def contrastRatio (σ₁ σ₂ : ℝ) : ℝ := max σ₁ σ₂ / min σ₁ σ₂
@[simp, grind =] theorem contrastRatio_apply (σ₁ σ₂ : ℝ) :
    contrastRatio σ₁ σ₂ = max σ₁ σ₂ / min σ₁ σ₂ := by rw [contrastRatio]

theorem contrastRatio_le_mul_add_inv {σ₁ σ₂ : ℝ} (h1 : 0 < σ₁) (h2 : 0 < σ₂) :
    contrastRatio σ₁ σ₂ ≤ (σ₁ + σ₂) * (σ₁⁻¹ + σ₂⁻¹) := by
  rw [contrastRatio_apply, div_eq_mul_inv]
  have hmax : max σ₁ σ₂ ≤ σ₁ + σ₂ := max_le (by linarith) (by linarith)
  have hmin_pos : 0 < min σ₁ σ₂ := lt_min h1 h2
  have hinv_le : (min σ₁ σ₂)⁻¹ ≤ σ₁⁻¹ + σ₂⁻¹ := by
    rcases le_total σ₁ σ₂ with h | h
    · rw [min_eq_left h]; linarith [inv_pos.mpr h2]
    · rw [min_eq_right h]; linarith [inv_pos.mpr h1]
  exact mul_le_mul hmax hinv_le (inv_nonneg.mpr hmin_pos.le) (by positivity)

/-- Unpreconditioned diagonal-block coefficient spread bound: $\mathrm{CR} \le
\max(\sigma_1 + \sigma_2, \sigma_1^{-1} + \sigma_2^{-1})^2$ for $\sigma_1, \sigma_2 > 0$
(Section 3.2, Eq. 555). -/
theorem contrastRatio_le_sq_max_sum_inv_sum {σ₁ σ₂ : ℝ} (h1 : 0 < σ₁) (h2 : 0 < σ₂) :
    contrastRatio σ₁ σ₂ ≤ (max (σ₁ + σ₂) (σ₁⁻¹ + σ₂⁻¹)) ^ 2 := by
  calc contrastRatio σ₁ σ₂
      ≤ (σ₁ + σ₂) * (σ₁⁻¹ + σ₂⁻¹) := contrastRatio_le_mul_add_inv h1 h2
    _ ≤ max (σ₁ + σ₂) (σ₁⁻¹ + σ₂⁻¹) * max (σ₁ + σ₂) (σ₁⁻¹ + σ₂⁻¹) :=
        mul_le_mul (le_max_left _ _) (le_max_right _ _) (by positivity)
          (le_trans (by positivity) (le_max_left _ _))
    _ = (max (σ₁ + σ₂) (σ₁⁻¹ + σ₂⁻¹)) ^ 2 := by ring

/-- High-contrast breakdown: $\mathrm{CR}(t) \to \infty$ forces
$\max(\sigma_1(t) + \sigma_2(t), \sigma_1(t)^{-1} + \sigma_2(t)^{-1}) \to \infty$
(Section 3.2, Eq. 555). -/
theorem tendsto_max_sum_inv_sum_atTop (σ₁ σ₂ : ℝ → ℝ)
    (h1 : ∀ t, 0 < σ₁ t) (h2 : ∀ t, 0 < σ₂ t)
    (hCR : Tendsto (fun t ↦ contrastRatio (σ₁ t) (σ₂ t)) atTop atTop) :
    Tendsto (fun t ↦ max (σ₁ t + σ₂ t) ((σ₁ t)⁻¹ + (σ₂ t)⁻¹)) atTop atTop := by
  rw [tendsto_atTop] at hCR ⊢; intro B; let M : ℝ := max B 0
  filter_upwards [hCR (M ^ 2 + 1)] with t ht
  have hle := contrastRatio_le_sq_max_sum_inv_sum (h1 t) (h2 t)
  have hM_nonneg : 0 ≤ M := le_max_right B 0
  have hmax_nonneg : 0 ≤ max (σ₁ t + σ₂ t) ((σ₁ t)⁻¹ + (σ₂ t)⁻¹) :=
    le_trans (by positivity [h1 t, h2 t]) (le_max_left _ _)
  have hsq : M ^ 2 < (max (σ₁ t + σ₂ t) ((σ₁ t)⁻¹ + (σ₂ t)⁻¹)) ^ 2 := by linarith
  have hlt : M < max (σ₁ t + σ₂ t) ((σ₁ t)⁻¹ + (σ₂ t)⁻¹) := by nlinarith
  exact le_trans (le_max_left B 0) hlt.le

end BreakdownAnalysis

/-! ### Section 3 & Section 4.4: Euclidean Operator Condition Number & High-Contrast Bound -/

section ConditionNumber

private theorem l2CondNumber_mul3_le {n : Type*} [Fintype n] [DecidableEq n]
    (A B C : Matrix n n ℝ) :
    (A * B * C).l2CondNumber ≤ A.l2CondNumber * B.l2CondNumber * C.l2CondNumber :=
  (Matrix.l2CondNumber_mul_le (A * B) C).trans
    (mul_le_mul_of_nonneg_right (Matrix.l2CondNumber_mul_le A B) (Matrix.l2CondNumber_nonneg C))

/-- High-contrast condition-number bound (Section 4.4, Eq. 845). -/
theorem euclideanCondNum_preconditioned_le {n : Type*} [Fintype n] [DecidableEq n]
    {M Q Z_hat G P : Matrix n n ℝ} (hM_symm : M.IsSymm) (hM_unit : IsUnit M) (hQ_unit : IsUnit Q)
    (hZ_unit : IsUnit Z_hat) (hG_unit : IsUnit G) (hP_unit : IsUnit P) :
    IsUnit (M * Q * Z_hat * Q * G * P * Gᵀ * Q * Z_hat * Q * M) ∧
    (M * Q * Z_hat * Q * G * P * Gᵀ * Q * Z_hat * Q * M).l2CondNumber ≤
      M.l2CondNumber ^ 2 * (Q * Z_hat * Q).l2CondNumber ^ 2 * (G * P * Gᵀ).l2CondNumber := by
  set QZQ := Q * Z_hat * Q; set GPG := G * P * Gᵀ
  have hprod : M * Q * Z_hat * Q * G * P * Gᵀ * Q * Z_hat * Q * M =
      (M * QZQ * GPG) * (QZQ * Mᵀ) := by
    dsimp only [QZQ, GPG]; rw [hM_symm.eq]; simp only [Matrix.mul_assoc]
  have hGt : IsUnit Gᵀ := by rwa [isUnit_iff_isUnit_det, det_transpose, ← isUnit_iff_isUnit_det]
  have hQZQ : IsUnit QZQ := (hQ_unit.mul hZ_unit).mul hQ_unit
  rw [hprod]
  refine ⟨((hM_unit.mul hQZQ).mul ((hG_unit.mul hP_unit).mul hGt)).mul
    (hQZQ.mul (hM_symm.eq.symm ▸ hM_unit)), ?_⟩
  have h2 : (QZQ * Mᵀ).l2CondNumber ≤ QZQ.l2CondNumber * M.l2CondNumber := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (l2CondNumber_mul_le QZQ Mᴴ).trans_eq (by rw [l2CondNumber_conjTranspose])
  exact ((l2CondNumber_mul_le _ _).trans (mul_le_mul (l2CondNumber_mul3_le M QZQ GPG) h2
    (l2CondNumber_nonneg _) (mul_nonneg (mul_nonneg (l2CondNumber_nonneg _)
      (l2CondNumber_nonneg _)) (l2CondNumber_nonneg _)))).trans_eq (by ring)

/-- Uniform high-contrast bound (Eqs. 849–856) when `cond(Q(CR) Z_hat(CR) Q(CR)) ≤ C_Q`
uniformly for `CR ≥ 1`. -/
theorem euclideanCondNum_preconditioned_uniform_of_le {n : Type*} [Fintype n] [DecidableEq n]
    {M G P : Matrix n n ℝ} {Q_fun Z_hat_fun : ℝ → Matrix n n ℝ} {C_Q : ℝ}
    (hM_symm : M.IsSymm) (hM_unit : IsUnit M) (hG_unit : IsUnit G) (hP_unit : IsUnit P)
    (hQ_unit : ∀ CR : ℝ, 1 ≤ CR → IsUnit (Q_fun CR))
    (hZ_unit : ∀ CR : ℝ, 1 ≤ CR → IsUnit (Z_hat_fun CR))
    (h_unif : ∀ CR : ℝ, 1 ≤ CR → (Q_fun CR * Z_hat_fun CR * Q_fun CR).l2CondNumber ≤ C_Q) :
    ∀ CR : ℝ, 1 ≤ CR →
      IsUnit (M * Q_fun CR * Z_hat_fun CR * Q_fun CR * G * P * Gᵀ *
        Q_fun CR * Z_hat_fun CR * Q_fun CR * M) ∧
      (M * Q_fun CR * Z_hat_fun CR * Q_fun CR * G * P * Gᵀ *
        Q_fun CR * Z_hat_fun CR * Q_fun CR * M).l2CondNumber ≤
        M.l2CondNumber ^ 2 * C_Q ^ 2 * (G * P * Gᵀ).l2CondNumber := by
  intro CR hCR
  obtain ⟨hu, hle⟩ := euclideanCondNum_preconditioned_le hM_symm hM_unit
    (hQ_unit CR hCR) (hZ_unit CR hCR) hG_unit hP_unit
  exact ⟨hu, hle.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (l2CondNumber_nonneg _) (h_unif CR hCR) 2) (sq_nonneg M.l2CondNumber))
    (l2CondNumber_nonneg (G * P * Gᵀ)))⟩

/-- Limit of the Eq. (845) upper bound as $\mathrm{CR} \to \infty$ (Eqs. 849–856). -/
theorem tendsto_euclideanCondNum_preconditioned_le {n : Type*} [Fintype n] [DecidableEq n]
    (M G P : Matrix n n ℝ) (Q_fun Z_hat_fun : ℝ → Matrix n n ℝ) (L_Q : ℝ)
    (h_lim : Tendsto (fun CR ↦ (Q_fun CR * Z_hat_fun CR * Q_fun CR).l2CondNumber) atTop (𝓝 L_Q)) :
    Tendsto (fun CR ↦ M.l2CondNumber ^ 2 *
      (Q_fun CR * Z_hat_fun CR * Q_fun CR).l2CondNumber ^ 2 * (G * P * Gᵀ).l2CondNumber)
      atTop (𝓝 (M.l2CondNumber ^ 2 * L_Q ^ 2 * (G * P * Gᵀ).l2CondNumber)) :=
  (tendsto_const_nhds.mul (h_lim.pow 2)).mul tendsto_const_nhds

end ConditionNumber

/-! ### Section 4.4.1: One-Compartment Block Expansion & Spherical-Harmonic Symbol Limits -/

section OneCompartmentBlock

/-- Vertex contrast scaling factor $q_{V,1} = \max(\sigma_1, \sigma_2)^{-1/2}$ (Eq. 712). -/
def qVCoeff (σ₁ σ₂ : ℝ) : ℝ := (max σ₁ σ₂) ^ (-(1 / 2 : ℝ))

/-- Cell contrast scaling factor $q_{C,1} = \min(\sigma_1, \sigma_2)^{1/2}$ (Eq. 712). -/
def qCCoeff (σ₁ σ₂ : ℝ) : ℝ := (min σ₁ σ₂) ^ (1 / 2 : ℝ)

/-- Top-left hypersingular scaling coefficient $\alpha_1 = q_{V,1}^4 (\sigma_1 + \sigma_2)^2$
(Eq. 884). -/
def alphaCoeff (σ₁ σ₂ : ℝ) : ℝ := (qVCoeff σ₁ σ₂) ^ 4 * (σ₁ + σ₂) ^ 2

/-- Top-left double-layer scaling coefficient $\beta_1 = 4 R^2 (q_{V,1} q_{C,1})^2$ (Eq. 886). -/
def betaCoeff (R σ₁ σ₂ : ℝ) : ℝ := 4 * R ^ 2 * (qVCoeff σ₁ σ₂ * qCCoeff σ₁ σ₂) ^ 2

/-- Off-diagonal hypersingular/double-layer scaling coefficient $\epsilon_1$ (Eq. 887). -/
def epsilonCoeff (R σ₁ σ₂ : ℝ) : ℝ :=
  -(2 / R) * (qVCoeff σ₁ σ₂) ^ 2 * (qVCoeff σ₁ σ₂ * qCCoeff σ₁ σ₂) * (σ₁ + σ₂)

/-- Bottom-right single-layer scaling coefficient $\delta_1 = q_{C,1}^4 (\sigma_1^{-1} +
\sigma_2^{-1})^2$ (Eq. 885). -/
def deltaCoeff (σ₁ σ₂ : ℝ) : ℝ := (qCCoeff σ₁ σ₂) ^ 4 * (σ₁⁻¹ + σ₂⁻¹) ^ 2

/-- Bottom-right double-layer scaling coefficient $\gamma_1 = (4 / R^2) (q_{V,1} q_{C,1})^2$
(Eq. 888). -/
def gammaCoeff (R σ₁ σ₂ : ℝ) : ℝ := (4 / R ^ 2) * (qVCoeff σ₁ σ₂ * qCCoeff σ₁ σ₂) ^ 2

/-- Off-diagonal single-layer/double-layer scaling coefficient $\eta_1$ (Eq. 889). -/
def etaCoeff (R σ₁ σ₂ : ℝ) : ℝ :=
  -2 * R * (qCCoeff σ₁ σ₂) ^ 2 * (qVCoeff σ₁ σ₂ * qCCoeff σ₁ σ₂) * (σ₁⁻¹ + σ₂⁻¹)

@[simp, grind =] theorem qVCoeff_apply (σ₁ σ₂ : ℝ) :
    qVCoeff σ₁ σ₂ = (max σ₁ σ₂) ^ (-(1 / 2 : ℝ)) := by rw [qVCoeff]
@[simp, grind =] theorem qCCoeff_apply (σ₁ σ₂ : ℝ) :
    qCCoeff σ₁ σ₂ = (min σ₁ σ₂) ^ (1 / 2 : ℝ) := by rw [qCCoeff]
@[simp, grind =] theorem alphaCoeff_apply (σ₁ σ₂ : ℝ) :
    alphaCoeff σ₁ σ₂ = (qVCoeff σ₁ σ₂) ^ 4 * (σ₁ + σ₂) ^ 2 := by rw [alphaCoeff]
@[simp, grind =] theorem betaCoeff_apply (R σ₁ σ₂ : ℝ) :
    betaCoeff R σ₁ σ₂ = 4 * R ^ 2 * (qVCoeff σ₁ σ₂ * qCCoeff σ₁ σ₂) ^ 2 := by rw [betaCoeff]
@[simp, grind =] theorem epsilonCoeff_apply (R σ₁ σ₂ : ℝ) :
    epsilonCoeff R σ₁ σ₂ =
      -(2 / R) * (qVCoeff σ₁ σ₂) ^ 2 * (qVCoeff σ₁ σ₂ * qCCoeff σ₁ σ₂) * (σ₁ + σ₂) := by
  rw [epsilonCoeff]
@[simp, grind =] theorem deltaCoeff_apply (σ₁ σ₂ : ℝ) :
    deltaCoeff σ₁ σ₂ = (qCCoeff σ₁ σ₂) ^ 4 * (σ₁⁻¹ + σ₂⁻¹) ^ 2 := by rw [deltaCoeff]
@[simp, grind =] theorem gammaCoeff_apply (R σ₁ σ₂ : ℝ) :
    gammaCoeff R σ₁ σ₂ = (4 / R ^ 2) * (qVCoeff σ₁ σ₂ * qCCoeff σ₁ σ₂) ^ 2 := by rw [gammaCoeff]
@[simp, grind =] theorem etaCoeff_apply (R σ₁ σ₂ : ℝ) :
    etaCoeff R σ₁ σ₂ =
      -2 * R * (qCCoeff σ₁ σ₂) ^ 2 * (qVCoeff σ₁ σ₂ * qCCoeff σ₁ σ₂) * (σ₁⁻¹ + σ₂⁻¹) := by
  rw [etaCoeff]

/-- Exact determinant identity $\beta_1 \delta_1 = \eta_1^2$ (Eqs. 884–889). -/
theorem betaCoeff_mul_deltaCoeff_eq_etaCoeff_sq (R σ₁ σ₂ : ℝ) :
    betaCoeff R σ₁ σ₂ * deltaCoeff σ₁ σ₂ = (etaCoeff R σ₁ σ₂) ^ 2 := by
  simp only [betaCoeff_apply, deltaCoeff_apply, etaCoeff_apply]; ring

/-- Exact $2 \times 2$ block expansion of $\mathbf{Z}_{\mathrm{p}}$ (Eqs. 867–880). -/
theorem oneCompartment_Zp_eq_add {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (R σ₁ σ₂ : ℝ) (hR : 0 < R)
    (G_ll_inv_sqrt : Matrix m m ℝ) (G_pp_inv_sqrt : Matrix n n ℝ)
    (G_tlam_pi : Matrix n n ℝ) (G_pi_tlam : Matrix n n ℝ)
    (hG_adj : G_pi_tlam = G_tlam_piᵀ)
    (N_hat : Matrix m m ℝ) (D_star : Matrix m n ℝ)
    (D_op : Matrix n m ℝ) (S_op : Matrix n n ℝ)
    (Delta_inv : Matrix m m ℝ) (Delta_tilde : Matrix n n ℝ) :
    let M : Matrix (m ⊕ n) (m ⊕ n) ℝ := fromBlocks G_ll_inv_sqrt 0 0 G_pp_inv_sqrt
    let Q : Matrix (m ⊕ n) (m ⊕ n) ℝ :=
      fromBlocks ((qVCoeff σ₁ σ₂ * Real.sqrt R) • 1) 0 0 ((qCCoeff σ₁ σ₂ / Real.sqrt R) • 1)
    let Z_hat : Matrix (m ⊕ n) (m ⊕ n) ℝ :=
      fromBlocks ((σ₁ + σ₂) • N_hat) ((-2 : ℝ) • D_star)
        ((-2 : ℝ) • D_op) ((σ₁⁻¹ + σ₂⁻¹) • S_op)
    let G : Matrix (m ⊕ n) (m ⊕ n) ℝ := fromBlocks 1 0 0 G_tlam_pi⁻¹
    let P : Matrix (m ⊕ n) (m ⊕ n) ℝ :=
      fromBlocks ((1 / R ^ 2) • Delta_inv) 0 0 (R ^ 2 • Delta_tilde)
    M * Q * Z_hat * Q * G * P * Gᵀ * Q * Z_hat * Q * M =
      fromBlocks
        (alphaCoeff σ₁ σ₂ • (G_ll_inv_sqrt * N_hat * Delta_inv * N_hat * G_ll_inv_sqrt))
        (epsilonCoeff R σ₁ σ₂ • (G_ll_inv_sqrt * N_hat * Delta_inv * D_star * G_pp_inv_sqrt))
        (epsilonCoeff R σ₁ σ₂ • (G_pp_inv_sqrt * D_op * Delta_inv * N_hat * G_ll_inv_sqrt))
        (gammaCoeff R σ₁ σ₂ • (G_pp_inv_sqrt * D_op * Delta_inv * D_star * G_pp_inv_sqrt)) +
      fromBlocks
        (betaCoeff R σ₁ σ₂ •
          (G_ll_inv_sqrt * D_star * G_tlam_pi⁻¹ * Delta_tilde * G_pi_tlam⁻¹ * D_op * G_ll_inv_sqrt))
        (etaCoeff R σ₁ σ₂ •
          (G_ll_inv_sqrt * D_star * G_tlam_pi⁻¹ * Delta_tilde * G_pi_tlam⁻¹ * S_op * G_pp_inv_sqrt))
        (etaCoeff R σ₁ σ₂ •
          (G_pp_inv_sqrt * S_op * G_tlam_pi⁻¹ * Delta_tilde * G_pi_tlam⁻¹ * D_op * G_ll_inv_sqrt))
        (deltaCoeff σ₁ σ₂ •
          (G_pp_inv_sqrt * S_op * G_tlam_pi⁻¹ * Delta_tilde * G_pi_tlam⁻¹ * S_op *
            G_pp_inv_sqrt)) := by
  intro M Q Z_hat G P
  have hGt : Gᵀ = fromBlocks 1 0 0 G_pi_tlam⁻¹ := by
    simp [G, fromBlocks_transpose, hG_adj, Matrix.transpose_nonsing_inv]
  have hR_ne : R ≠ 0 := hR.ne'
  have hsqrt_ne : Real.sqrt R ≠ 0 := (Real.sqrt_pos.mpr hR).ne'
  have hsqrt_sq : Real.sqrt R ^ 2 = R := Real.sq_sqrt hR.le
  have hQZQ : Q * Z_hat * Q =
      fromBlocks ((qVCoeff σ₁ σ₂ ^ 2 * R * (σ₁ + σ₂)) • N_hat)
        ((-2 * (qVCoeff σ₁ σ₂ * qCCoeff σ₁ σ₂)) • D_star)
        ((-2 * (qVCoeff σ₁ σ₂ * qCCoeff σ₁ σ₂)) • D_op)
        ((qCCoeff σ₁ σ₂ ^ 2 / R * (σ₁⁻¹ + σ₂⁻¹)) • S_op) := by
    simp only [Q, Z_hat, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      _root_.add_zero, _root_.zero_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, smul_smul, smul_zero]
    congr 1
    · congr 1; field_simp [hR_ne, hsqrt_ne]; rw [hsqrt_sq]; ring
    · congr 1; field_simp [hR_ne, hsqrt_ne]
    · congr 1; field_simp [hR_ne, hsqrt_ne]
    · congr 1; field_simp [hR_ne, hsqrt_ne]; rw [hsqrt_sq]; ring
  have hGPG : G * P * Gᵀ =
      fromBlocks ((1 / R ^ 2) • Delta_inv) 0 0
        (R ^ 2 • (G_tlam_pi⁻¹ * Delta_tilde * G_pi_tlam⁻¹)) := by
    rw [hGt]
    simp only [G, P, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      _root_.add_zero, _root_.zero_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_zero, Matrix.mul_assoc]
  have h_assoc : M * Q * Z_hat * Q * G * P * Gᵀ * Q * Z_hat * Q * M =
      M * ((Q * Z_hat * Q) * (G * P * Gᵀ) * (Q * Z_hat * Q)) * M := by
    simp only [Matrix.mul_assoc]
  rw [h_assoc, hQZQ, hGPG]
  simp only [M, fromBlocks_multiply, fromBlocks_add, Matrix.mul_zero, Matrix.zero_mul,
    _root_.add_zero, _root_.zero_add, Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, smul_zero, Matrix.mul_assoc]
  congr 1
  · simp only [alphaCoeff_apply, betaCoeff_apply]; congr 2
    · field_simp [hR_ne]
    · field_simp [hR_ne]; ring
  · simp only [epsilonCoeff_apply, etaCoeff_apply]
    congr 2 <;> field_simp [hR_ne]
  · simp only [epsilonCoeff_apply, etaCoeff_apply]
    congr 2 <;> field_simp [hR_ne]
  · simp only [gammaCoeff_apply, deltaCoeff_apply]; congr 2
    · field_simp [hR_ne]; ring
    · field_simp [hR_ne]

/-- Spherical-harmonic eigenvalue of $\mathcal{D}^* \Delta_\Gamma \mathcal{D}$ (Eq. 916). -/
def dsDeltaDEig (R : ℝ) (n : ℕ) : ℝ :=
  (1 / R ^ 2) * (1 / (2 * (2 * (n : ℝ) + 1))) * ((n : ℝ) * ((n : ℝ) + 1)) *
    (1 / (2 * (2 * (n : ℝ) + 1)))

@[simp, grind =] theorem dsDeltaDEig_apply (R : ℝ) (n : ℕ) :
    dsDeltaDEig R n =
      (1 / R ^ 2) * (1 / (2 * (2 * (n : ℝ) + 1))) * ((n : ℝ) * ((n : ℝ) + 1)) *
        (1 / (2 * (2 * (n : ℝ) + 1))) := by rw [dsDeltaDEig]

theorem dsDeltaDEig_eq_rational (R : ℝ) (n : ℕ) :
    dsDeltaDEig R n =
      (1 / R ^ 2) * (((n : ℝ) ^ 2 + (n : ℝ)) / (16 * (n : ℝ) ^ 2 + 16 * (n : ℝ) + 4)) := by
  have hden : 16 * (n : ℝ) ^ 2 + 16 * (n : ℝ) + 4 = (2 * (2 * (n : ℝ) + 1)) ^ 2 := by ring
  rw [dsDeltaDEig_apply, hden]
  field_simp

private theorem tendsto_quad_ratio (a b c : ℝ) (ha : a ≠ 0) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ 2 + (n : ℝ)) / (a * (n : ℝ) ^ 2 + b * (n : ℝ) + c))
      atTop (𝓝 (1 / a)) := by
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (n : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
  have h2 : Tendsto (fun n : ℕ ↦ a + b * (n : ℝ)⁻¹ + c * ((n : ℝ)⁻¹) ^ 2) atTop (𝓝 a) := by
    have hlin : Tendsto (fun n : ℕ ↦ a + b * (n : ℝ)⁻¹) atTop (𝓝 a) := by
      simpa using (tendsto_const_nhds (x := a)).add ((tendsto_const_nhds (x := b)).mul hinv)
    simpa using hlin.add ((tendsto_const_nhds (x := c)).mul (hinv.pow 2))
  refine (h1.div h2 ha).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Pi.div_apply]
  field_simp [hn0]

/-- Limit $\lim_{n \to \infty} \lambda_n(\mathcal{D}^* \Delta_\Gamma \mathcal{D})
= \frac{1}{16 R^2}$ (Eq. 916). -/
theorem tendsto_dsDeltaDEig (R : ℝ) :
    Tendsto (dsDeltaDEig R) atTop (𝓝 (1 / (16 * R ^ 2))) := by
  rw [show dsDeltaDEig R = fun n : ℕ ↦
      (1 / R ^ 2) * (((n : ℝ) ^ 2 + (n : ℝ)) / (16 * (n : ℝ) ^ 2 + 16 * (n : ℝ) + 4)) from
    funext (dsDeltaDEig_eq_rational R)]
  convert tendsto_const_nhds.mul (tendsto_quad_ratio 16 16 4 (by norm_num)) using 2; ring

/-- Normalized limit $R^2 \lambda_n(\mathcal{D}^* \Delta_\Gamma \mathcal{D}) \to \frac{1}{16}$
for $R \ne 0$ (line 920). -/
theorem tendsto_mul_sq_dsDeltaDEig {R : ℝ} (hR : R ≠ 0) :
    Tendsto (fun n ↦ R ^ 2 * dsDeltaDEig R n) atTop (𝓝 (1 / 16)) := by
  convert tendsto_const_nhds.mul (tendsto_dsDeltaDEig R) using 2; field_simp [hR]

/-- Spherical-harmonic eigenvalue of $\mathcal{D}^* \Delta_\Gamma \mathcal{S}$ (Eq. 925). -/
def dsDeltaSEig (R : ℝ) (n : ℕ) : ℝ :=
  -(1 / R) * (1 / (2 * (2 * (n : ℝ) + 1))) * ((n : ℝ) * ((n : ℝ) + 1)) * (1 / (2 * (n : ℝ) + 1))

@[simp, grind =] theorem dsDeltaSEig_apply (R : ℝ) (n : ℕ) :
    dsDeltaSEig R n =
      -(1 / R) * (1 / (2 * (2 * (n : ℝ) + 1))) * ((n : ℝ) * ((n : ℝ) + 1)) *
        (1 / (2 * (n : ℝ) + 1)) := by rw [dsDeltaSEig]

theorem dsDeltaSEig_eq_rational (R : ℝ) (n : ℕ) :
    dsDeltaSEig R n =
      -(1 / R) * (((n : ℝ) ^ 2 + (n : ℝ)) / (8 * (n : ℝ) ^ 2 + 8 * (n : ℝ) + 2)) := by
  have hden : 8 * (n : ℝ) ^ 2 + 8 * (n : ℝ) + 2 = 2 * (2 * (n : ℝ) + 1) ^ 2 := by ring
  rw [dsDeltaSEig_apply, hden]; field_simp

/-- Limit $\lim_{n \to \infty} \lambda_n(\mathcal{D}^* \Delta_\Gamma \mathcal{S})
= -\frac{1}{8 R}$ (Eq. 925). -/
theorem tendsto_dsDeltaSEig (R : ℝ) :
    Tendsto (dsDeltaSEig R) atTop (𝓝 (-1 / (8 * R))) := by
  rw [show dsDeltaSEig R = fun n : ℕ ↦
      -(1 / R) * (((n : ℝ) ^ 2 + (n : ℝ)) / (8 * (n : ℝ) ^ 2 + 8 * (n : ℝ) + 2)) from
    funext (dsDeltaSEig_eq_rational R)]
  convert tendsto_const_nhds.mul (tendsto_quad_ratio 8 8 2 (by norm_num)) using 2; ring

/-- Normalized limit $(-R)\lambda_n(\mathcal{D}^* \Delta_\Gamma \mathcal{S}) \to \frac{1}{8}$
for $R \ne 0$ (line 928). -/
theorem tendsto_neg_mul_dsDeltaSEig {R : ℝ} (hR : R ≠ 0) :
    Tendsto (fun n ↦ (-R) * dsDeltaSEig R n) atTop (𝓝 (1 / 8)) := by
  convert tendsto_const_nhds.mul (tendsto_dsDeltaSEig R) using 2; field_simp [hR]

/-- Corrected normalized limit $R \lambda_n(\mathcal{D}^* \Delta_\Gamma \mathcal{S}) \to
-\frac{1}{8}$ for $R \ne 0$ (cf. Eq. 925 vs. line 928). -/
theorem tendsto_mul_dsDeltaSEig {R : ℝ} (hR : R ≠ 0) :
    Tendsto (fun n ↦ R * dsDeltaSEig R n) atTop (𝓝 (-1 / 8)) := by
  convert tendsto_const_nhds.mul (tendsto_dsDeltaSEig R) using 2; field_simp [hR]

/-- Sign-discrepancy witness for Section 4.4 line 928: since Eq. (925) gives
$R \lambda_n(\mathcal{D}^* \Delta_\Gamma \mathcal{S}) \to -1/8$, the sequence cannot converge
to $+1/8$ for any $R > 0$. -/
theorem not_tendsto_mul_dsDeltaSEig_eighth {R : ℝ} (hR : 0 < R) :
    ¬ Tendsto (fun n ↦ R * dsDeltaSEig R n) atTop (𝓝 (1 / 8)) := by
  intro hlim; have heq := tendsto_nhds_unique (tendsto_mul_dsDeltaSEig hR.ne') hlim; norm_num at heq

end OneCompartmentBlock

/-! ### Section 4.4.1: One-Compartment Principal-Part Spectrum & High-Contrast Asymptotics -/

section PrincipalPartOne

/-- Rectangular generalized identity matrix $(\mathbf{I}_{m,n})_{ij} = \delta_{ij}$ (Eq. 739). -/
def rectId (m n : ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0

@[simp, grind =] theorem rectId_apply (m n : ℕ) (i : Fin m) (j : Fin n) :
    rectId m n i j = if (i : ℕ) = (j : ℕ) then 1 else 0 := by rw [rectId]

@[simp] theorem rectId_transpose (m n : ℕ) : (rectId m n)ᵀ = rectId n m := by
  ext i j; simp [rectId_apply, eq_comm]

/-- One-compartment principal-part matrix (Eqs. 950–953). -/
def principalPartOne (m n : ℕ) (α β δ η : ℝ) : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  fromBlocks
    (((α + β / 4) / 4) • (1 : Matrix (Fin m) (Fin m) ℝ)) ((η / 8) • rectId m n)
    ((η / 8) • rectId n m) ((δ / 4) • (1 : Matrix (Fin n) (Fin n) ℝ))

theorem isSymm_principalPartOne (m n : ℕ) (α β δ η : ℝ) :
    (principalPartOne m n α β δ η).IsSymm := by
  rw [Matrix.IsSymm, principalPartOne, fromBlocks_transpose]; simp

/-- Smaller coupled principal-part eigenvalue $\lambda_2$ (Eqs. 968, 976). -/
def eigLambda2 (α β δ η : ℝ) : ℝ :=
  (1 / 32) * (4 * α + β + 4 * δ - Real.sqrt ((4 * α + β - 4 * δ) ^ 2 + 16 * η ^ 2))

/-- Larger coupled principal-part eigenvalue $\lambda_3$ (Eqs. 970, 978). -/
def eigLambda3 (α β δ η : ℝ) : ℝ :=
  (1 / 32) * (4 * α + β + 4 * δ + Real.sqrt ((4 * α + β - 4 * δ) ^ 2 + 16 * η ^ 2))

/-- Uncoupled cell-excess eigenvalue $\lambda_1 = \delta / 4$ when $N_{C,1} \ge N_{V,1}$
(Eq. 967). -/
def eigLambda1Ge (δ : ℝ) : ℝ := δ / 4

/-- Uncoupled vertex-excess eigenvalue $\lambda_1 = (4 \alpha + \beta) / 16$ when $N_{C,1} <
N_{V,1}$ (Eq. 975). -/
def eigLambda1Lt (α β : ℝ) : ℝ := (4 * α + β) / 16

@[simp, grind =] theorem eigLambda2_apply (α β δ η : ℝ) : eigLambda2 α β δ η =
    (1 / 32) * (4 * α + β + 4 * δ - Real.sqrt ((4 * α + β - 4 * δ) ^ 2 + 16 * η ^ 2)) := by
  rw [eigLambda2]
@[simp, grind =] theorem eigLambda3_apply (α β δ η : ℝ) : eigLambda3 α β δ η =
    (1 / 32) * (4 * α + β + 4 * δ + Real.sqrt ((4 * α + β - 4 * δ) ^ 2 + 16 * η ^ 2)) := by
  rw [eigLambda3]
@[simp, grind =] theorem eigLambda1Ge_apply (δ : ℝ) : eigLambda1Ge δ = δ / 4 := by rw [eigLambda1Ge]
@[simp, grind =] theorem eigLambda1Lt_apply (α β : ℝ) :
    eigLambda1Lt α β = (4 * α + β) / 16 := by rw [eigLambda1Lt]

theorem eigLambda2_le_eigLambda3 (α β δ η : ℝ) : eigLambda2 α β δ η ≤ eigLambda3 α β δ η := by
  have hsq : 0 ≤ Real.sqrt ((4 * α + β - 4 * δ) ^ 2 + 16 * η ^ 2) := Real.sqrt_nonneg _
  simp only [eigLambda2_apply, eigLambda3_apply]; linarith

private theorem abs_diff_le_eigDiscriminant (α β δ η : ℝ) :
    |4 * α + β - 4 * δ| ≤ Real.sqrt ((4 * α + β - 4 * δ) ^ 2 + 16 * η ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg η])

theorem eigLambda2_le_eigLambda1Ge_le_eigLambda3 (α β δ η : ℝ) :
    eigLambda2 α β δ η ≤ eigLambda1Ge δ ∧ eigLambda1Ge δ ≤ eigLambda3 α β δ η := by
  have habs := abs_diff_le_eigDiscriminant α β δ η
  have hlo := (neg_le_abs _).trans habs; have hhi := (le_abs_self _).trans habs
  simp only [eigLambda2_apply, eigLambda1Ge_apply, eigLambda3_apply]; constructor <;> linarith

theorem eigLambda2_le_eigLambda1Lt_le_eigLambda3 (α β δ η : ℝ) :
    eigLambda2 α β δ η ≤ eigLambda1Lt α β ∧ eigLambda1Lt α β ≤ eigLambda3 α β δ η := by
  have habs := abs_diff_le_eigDiscriminant α β δ η
  have hlo := (neg_le_abs _).trans habs; have hhi := (le_abs_self _).trans habs
  simp only [eigLambda2_apply, eigLambda1Lt_apply, eigLambda3_apply]; constructor <;> linarith

theorem eigLambda2_pos_of_det_pos {α β δ η : ℝ}
    (h1 : 0 < 4 * α + β) (h2 : 0 < δ) (hdet : η ^ 2 < (4 * α + β) * δ) :
    0 < eigLambda2 α β δ η := by
  have hsum : 0 < 4 * α + β + 4 * δ := by linarith
  have hsq_lt : (4 * α + β - 4 * δ) ^ 2 + 16 * η ^ 2 < (4 * α + β + 4 * δ) ^ 2 := by nlinarith
  have hsqrt_lt : Real.sqrt ((4 * α + β - 4 * δ) ^ 2 + 16 * η ^ 2) < 4 * α + β + 4 * δ := by
    rw [← Real.sqrt_sq hsum.le]; exact Real.sqrt_lt_sqrt (by positivity) hsq_lt
  simp only [eigLambda2_apply]; linarith

private noncomputable def twoByTwoCos2 (a b d : ℝ) : ℝ :=
  if b = 0 then (if a ≤ d then 1 else 0)
  else -(d - a + Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2)) /
    Real.sqrt ((2 * b) ^ 2 + (d - a + Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2)) ^ 2)

private noncomputable def twoByTwoSin2 (a b d : ℝ) : ℝ :=
  if b = 0 then (if a ≤ d then 0 else 1)
  else (2 * b) / Real.sqrt ((2 * b) ^ 2 + (d - a + Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2)) ^ 2)

private noncomputable def twoByTwoCos3 (a b d : ℝ) : ℝ :=
  if b = 0 then (if a ≤ d then 0 else 1)
  else (2 * b) / Real.sqrt ((2 * b) ^ 2 + (d - a + Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2)) ^ 2)

private noncomputable def twoByTwoSin3 (a b d : ℝ) : ℝ :=
  if b = 0 then (if a ≤ d then 1 else 0)
  else (d - a + Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2)) /
    Real.sqrt ((2 * b) ^ 2 + (d - a + Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2)) ^ 2)

private theorem twoByTwoOrtho_props (a b d : ℝ) :
    let c2 := twoByTwoCos2 a b d; let s2 := twoByTwoSin2 a b d
    let c3 := twoByTwoCos3 a b d; let s3 := twoByTwoSin3 a b d
    let l2 := (a + d - Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2)) / 2
    let l3 := (a + d + Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2)) / 2
    c2 ^ 2 + s2 ^ 2 = 1 ∧ c3 ^ 2 + s3 ^ 2 = 1 ∧ c2 * c3 + s2 * s3 = 0 ∧
      a * c2 + b * s2 = l2 * c2 ∧ b * c2 + d * s2 = l2 * s2 ∧
      a * c3 + b * s3 = l3 * c3 ∧ b * c3 + d * s3 = l3 * s3 := by
  by_cases hb : b = 0
  · subst hb
    have hsqrt : Real.sqrt ((a - d) ^ 2 + 4 * 0 ^ 2) = |a - d| := by
      simpa using Real.sqrt_sq_eq_abs (a - d)
    by_cases had : a ≤ d
    · have habs : |a - d| = d - a := by rw [abs_of_nonpos (sub_nonpos.mpr had)]; ring
      simp only [twoByTwoCos2, twoByTwoSin2, twoByTwoCos3, twoByTwoSin3, ↓reduceIte, had, hsqrt,
        habs]
      refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩ <;> ring
    · have habs : |a - d| = a - d := abs_of_pos (sub_pos.mpr (lt_of_not_ge had))
      simp only [twoByTwoCos2, twoByTwoSin2, twoByTwoCos3, twoByTwoSin3, ↓reduceIte, had, hsqrt,
        habs]
      refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩ <;> ring
  · dsimp only; simp only [twoByTwoCos2, twoByTwoSin2, twoByTwoCos3, twoByTwoSin3, hb, ↓reduceIte]
    have hr_sq : Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2) ^ 2 = (a - d) ^ 2 + 4 * b ^ 2 :=
      Real.sq_sqrt (by positivity)
    generalize Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2) = r at hr_sq ⊢
    have hL_pos : 0 < Real.sqrt ((2 * b) ^ 2 + (d - a + r) ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hL_sq : Real.sqrt ((2 * b) ^ 2 + (d - a + r) ^ 2) ^ 2 = (2 * b) ^ 2 + (d - a + r) ^ 2 :=
      Real.sq_sqrt (by positivity)
    generalize Real.sqrt ((2 * b) ^ 2 + (d - a + r) ^ 2) = L at hL_pos hL_sq ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp [hL_pos.ne'] <;>
      [linear_combination -hL_sq; linear_combination -hL_sq; ring; linear_combination -hr_sq; ring;
        ring; linear_combination -hr_sq]

private def modeVec2D (m n k : ℕ) (c s : ℝ) : Fin m ⊕ Fin n → ℝ
  | Sum.inl i => if (i : ℕ) = k then c else 0
  | Sum.inr j => if (j : ℕ) = k then s else 0

private theorem sum_ite_nat_eq (m k k' : ℕ) (c c' : ℝ) :
    (∑ i : Fin m, (if (i : ℕ) = k then c else 0) * (if (i : ℕ) = k' then c' else 0)) =
      if k = k' then (if k < m then c * c' else 0) else 0 := by
  by_cases hkk : k = k'
  · subst hkk; by_cases hkm : k < m
    · rw [Finset.sum_eq_single ⟨k, hkm⟩]
      · simp [hkm]
      · intro i _ hi; simp [Fin.ext_iff] at hi; simp [hi]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · simp [show ∀ i : Fin m, (i : ℕ) ≠ k from fun i h ↦ hkm (h ▸ i.isLt), hkm]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkk), Finset.sum_eq_zero]
    exact fun i _ ↦ by split_ifs <;> simp_all

private theorem dotProduct_modeVec2D (m n k k' : ℕ) (c s c' s' : ℝ) :
    modeVec2D m n k c s ⬝ᵥ modeVec2D m n k' c' s' =
      if k = k' then (if k < m then c * c' else 0) + (if k < n then s * s' else 0) else 0 := by
  simp only [modeVec2D, dotProduct, Fintype.sum_sum_type, sum_ite_nat_eq]; split_ifs <;> ring

private theorem principalPartOne_mulVec_modeVec2D (m n k : ℕ) (α β δ η c s : ℝ) :
    principalPartOne m n α β δ η *ᵥ modeVec2D m n k c s =
      modeVec2D m n k
        (((4 * α + β) / 16) * c + if k < n then (η / 8) * s else 0)
        ((if k < m then (η / 8) * c else 0) + (δ / 4) * s) := by
  ext (i | j)
  · simp only [principalPartOne, modeVec2D, mulVec, dotProduct, Fintype.sum_sum_type,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, Matrix.smul_apply, Matrix.one_apply, rectId_apply,
      smul_eq_mul]
    have hL : (∑ x : Fin m, ((α + β / 4) / 4 * if i = x then 1 else 0) *
        if (x : ℕ) = k then c else 0) = if (i : ℕ) = k then ((4 * α + β) / 16) * c else 0 := by
      simp only [mul_ite, mul_one, mul_zero]; rw [Finset.sum_eq_single i]
      · by_cases hik : (i : ℕ) = k
        · simp only [hik, ↓reduceIte]; ring
        · simp [hik]
      · intro x _ hx; simp [Ne.symm hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hR : (∑ x : Fin n, ((η / 8) * if (i : ℕ) = (x : ℕ) then 1 else 0) *
        if (x : ℕ) = k then s else 0) =
        if (i : ℕ) = k then (if k < n then (η / 8) * s else 0) else 0 := by
      simp only [mul_ite, mul_one, mul_zero]; by_cases hik : (i : ℕ) = k
      · subst hik; simp only [↓reduceIte]
        have heq := sum_ite_nat_eq n (i : ℕ) (i : ℕ) (η / 8) s; simp only [↓reduceIte] at heq
        refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans heq
        by_cases hx : (i : ℕ) = (x : ℕ)
        · rw [hx]; simp
        · simp [Ne.symm hx]
      · simp only [hik, ↓reduceIte]; exact Finset.sum_eq_zero fun x _ ↦ by split_ifs <;> simp_all
    rw [hL, hR]; split_ifs <;> ring
  · simp only [principalPartOne, modeVec2D, mulVec, dotProduct, Fintype.sum_sum_type,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply, rectId_apply,
      smul_eq_mul]
    have hL : (∑ x : Fin m, ((η / 8) * if (j : ℕ) = (x : ℕ) then 1 else 0) *
        if (x : ℕ) = k then c else 0) =
        if (j : ℕ) = k then (if k < m then (η / 8) * c else 0) else 0 := by
      simp only [mul_ite, mul_one, mul_zero]; by_cases hjk : (j : ℕ) = k
      · subst hjk; simp only [↓reduceIte]
        have heq := sum_ite_nat_eq m (j : ℕ) (j : ℕ) (η / 8) c; simp only [↓reduceIte] at heq
        refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans heq
        by_cases hx : (j : ℕ) = (x : ℕ)
        · rw [hx]; simp
        · simp [Ne.symm hx]
      · simp only [hjk, ↓reduceIte]; exact Finset.sum_eq_zero fun x _ ↦ by split_ifs <;> simp_all
    have hR : (∑ x : Fin n, ((δ / 4) * if j = x then 1 else 0) *
        if (x : ℕ) = k then s else 0) = if (j : ℕ) = k then (δ / 4) * s else 0 := by
      simp only [mul_ite, mul_one, mul_zero]; rw [Finset.sum_eq_single j]
      · by_cases hjk : (j : ℕ) = k <;> simp [hjk]
      · exact fun x _ hx ↦ by simp [Ne.symm hx]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    rw [hL, hR]; split_ifs <;> ring

private noncomputable def principalPartOneEigVec (m n : ℕ) (α β δ η : ℝ)
    (x : Fin m ⊕ Fin n) : Fin m ⊕ Fin n → ℝ :=
  let a := (4 * α + β) / 16; let b := η / 8; let d := δ / 4
  match x with
  | Sum.inl i =>
    if (i : ℕ) < n then modeVec2D m n i (twoByTwoCos2 a b d) (twoByTwoSin2 a b d)
    else modeVec2D m n i 1 0
  | Sum.inr j =>
    if (j : ℕ) < m then modeVec2D m n j (twoByTwoCos3 a b d) (twoByTwoSin3 a b d)
    else modeVec2D m n j 0 1

private noncomputable def principalPartOneEigVal (m n : ℕ) (α β δ η : ℝ)
    (x : Fin m ⊕ Fin n) : ℝ :=
  match x with
  | Sum.inl i => if (i : ℕ) < n then eigLambda2 α β δ η else eigLambda1Lt α β
  | Sum.inr j => if (j : ℕ) < m then eigLambda3 α β δ η else eigLambda1Ge δ

private theorem principalPartOne_mulVec_eigVec (m n : ℕ) (α β δ η : ℝ) (x : Fin m ⊕ Fin n) :
    principalPartOne m n α β δ η *ᵥ principalPartOneEigVec m n α β δ η x =
      principalPartOneEigVal m n α β δ η x • principalPartOneEigVec m n α β δ η x := by
  set a := (4 * α + β) / 16; set b := η / 8; set d := δ / 4
  have h22 := twoByTwoOrtho_props a b d
  have h256 : Real.sqrt 256 = 16 := by
    rw [show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hl2 : (a + d - Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2)) / 2 = eigLambda2 α β δ η := by
    have hsq : (a - d) ^ 2 + 4 * b ^ 2 = ((4 * α + β - 4 * δ) ^ 2 + 16 * η ^ 2) / 256 := by
      simp only [a, b, d]; ring
    rw [hsq, Real.sqrt_div (by positivity), h256]; simp only [a, d, eigLambda2_apply]; ring
  have hl3 : (a + d + Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2)) / 2 = eigLambda3 α β δ η := by
    have hsq : (a - d) ^ 2 + 4 * b ^ 2 = ((4 * α + β - 4 * δ) ^ 2 + 16 * η ^ 2) / 256 := by
      simp only [a, b, d]; ring
    rw [hsq, Real.sqrt_div (by positivity), h256]; simp only [a, d, eigLambda3_apply]; ring
  cases x with
  | inl i =>
    simp only [principalPartOneEigVec, principalPartOneEigVal]; split_ifs with h
    · rw [principalPartOne_mulVec_modeVec2D]
      have hc2 := h22.2.2.2.1; have hs2 := h22.2.2.2.2.1; rw [hl2] at hc2 hs2
      ext (i' | j') <;> simp [modeVec2D, h, i.isLt, hc2, hs2, a, b, d]
    · rw [principalPartOne_mulVec_modeVec2D]
      ext (i' | j') <;> simp [modeVec2D, h, eigLambda1Lt_apply]; omega
  | inr j =>
    simp only [principalPartOneEigVec, principalPartOneEigVal]; split_ifs with h
    · rw [principalPartOne_mulVec_modeVec2D]
      have hc3 := h22.2.2.2.2.2.1; have hs3 := h22.2.2.2.2.2.2; rw [hl3] at hc3 hs3
      ext (i' | j') <;> simp [modeVec2D, h, j.isLt, hc3, hs3, a, b, d]
    · rw [principalPartOne_mulVec_modeVec2D]
      ext (i' | j') <;> simp [modeVec2D, h, eigLambda1Ge_apply]; omega

private theorem orthonormal_principalPartOneEigVec (m n : ℕ) (α β δ η : ℝ) :
    Orthonormal ℝ (fun x ↦ WithLp.toLp 2 (principalPartOneEigVec m n α β δ η x)) := by
  let a := (4 * α + β) / 16; let b := η / 8; let d := δ / 4
  have h22 := twoByTwoOrtho_props a b d
  have h1 : twoByTwoCos2 a b d * twoByTwoCos2 a b d +
      twoByTwoSin2 a b d * twoByTwoSin2 a b d = 1 := by linear_combination h22.1
  have h2 : twoByTwoCos3 a b d * twoByTwoCos3 a b d +
      twoByTwoSin3 a b d * twoByTwoSin3 a b d = 1 := by linear_combination h22.2.1
  have h3 : twoByTwoCos2 a b d * twoByTwoCos3 a b d +
      twoByTwoSin2 a b d * twoByTwoSin3 a b d = 0 := h22.2.2.1
  have h3' : twoByTwoCos3 a b d * twoByTwoCos2 a b d +
      twoByTwoSin3 a b d * twoByTwoSin2 a b d = 0 := by linear_combination h22.2.2.1
  rw [orthonormal_iff_ite]; intro x y
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [show ∀ u v : Fin m ⊕ Fin n → ℝ,
      (∑ z, (WithLp.toLp 2 v).ofLp z * (WithLp.toLp 2 u).ofLp z) = u ⬝ᵥ v from
    fun u v ↦ by simp [dotProduct, mul_comm]]
  rcases x with ⟨i, hi⟩ | ⟨j, hj⟩ <;> rcases y with ⟨i', hi'⟩ | ⟨j', hj'⟩
  · by_cases hii' : i = i'
    · subst hii'; simp only [principalPartOneEigVec, ↓reduceIte]; by_cases hin : i < n
      · simpa [hin, dotProduct_modeVec2D, hi, a, b, d] using h1
      · simp [hin, dotProduct_modeVec2D, hi]
    · simp only [principalPartOneEigVec, Sum.inl.injEq, Fin.mk.injEq, hii', ↓reduceIte]
      split_ifs <;> simp [dotProduct_modeVec2D, hii']
  · by_cases hij' : i = j'
    · subst hij'; simp only [principalPartOneEigVec, reduceCtorEq, ↓reduceIte, hi, hj']
      simpa [dotProduct_modeVec2D, hi, hj', a, b, d] using h3
    · simp only [principalPartOneEigVec, reduceCtorEq, ↓reduceIte]
      split_ifs <;> simp [dotProduct_modeVec2D, hij']
  · by_cases hji' : j = i'
    · subst hji'; simp only [principalPartOneEigVec, reduceCtorEq, ↓reduceIte, hj, hi']
      simpa [dotProduct_modeVec2D, hj, hi', a, b, d] using h3'
    · simp only [principalPartOneEigVec, reduceCtorEq, ↓reduceIte]
      split_ifs <;> simp [dotProduct_modeVec2D, hji']
  · by_cases hjj' : j = j'
    · subst hjj'; simp only [principalPartOneEigVec, ↓reduceIte]; by_cases hjm : j < m
      · simpa [hjm, dotProduct_modeVec2D, hj, a, b, d] using h2
      · simp [hjm, dotProduct_modeVec2D, hj]
    · simp only [principalPartOneEigVec, Sum.inr.injEq, Fin.mk.injEq, hjj', ↓reduceIte]
      split_ifs <;> simp [dotProduct_modeVec2D, hjj']

private noncomputable def principalPartOneBasis (m n : ℕ) (α β δ η : ℝ) :
    Module.Basis (Fin m ⊕ Fin n) ℝ (Fin m ⊕ Fin n → ℝ) :=
  let hli := (orthonormal_principalPartOneEigVec m n α β δ η).linearIndependent
  (Module.Basis.mk hli (by
    rw [top_le_iff]
    exact Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card hli).trans (by simp)))).map
    (WithLp.linearEquiv 2 ℝ (Fin m ⊕ Fin n → ℝ))

private theorem toMatrix_principalPartOne_eq_diagonal (m n : ℕ) (α β δ η : ℝ) :
    LinearMap.toMatrix (principalPartOneBasis m n α β δ η) (principalPartOneBasis m n α β δ η)
        (Matrix.mulVecLin (principalPartOne m n α β δ η)) =
      diagonal (principalPartOneEigVal m n α β δ η) := by
  have hb : ∀ x, principalPartOneBasis m n α β δ η x = principalPartOneEigVec m n α β δ η x :=
    fun x ↦ by simp [principalPartOneBasis]
  ext x y
  rw [LinearMap.toMatrix_apply, Matrix.mulVecLin_apply, hb, principalPartOne_mulVec_eigVec,
    map_smul, ← hb, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_apply, diagonal_apply]
  by_cases h : x = y
  · subst h; simp
  · simp [h, Ne.symm h]

private theorem card_fin_lt_of_le {m n : ℕ} (hmn : m ≤ n) :
    (Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < m)).card = m := by
  have himg : Finset.univ.image (Fin.castLE hmn) =
      Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < m) := by
    ext j; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ i.isLt, fun hj ↦ ⟨⟨j, hj⟩, Fin.ext rfl⟩⟩
  rw [← himg, Finset.card_image_of_injective _ (Fin.castLE_injective hmn), Finset.card_fin]

private theorem card_fin_not_lt_of_le {m n : ℕ} (hmn : m ≤ n) :
    (Finset.univ.filter (fun j : Fin n ↦ ¬ (j : ℕ) < m)).card = n - m := by
  have himg : Finset.univ.image (fun k : Fin (n - m) ↦ (⟨m + k, by omega⟩ : Fin n)) =
      Finset.univ.filter (fun j : Fin n ↦ ¬ (j : ℕ) < m) := by
    ext j; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, Fin.ext_iff]
    exact ⟨fun ⟨k, hk⟩ ↦ by omega, fun hj ↦ ⟨⟨(j : ℕ) - m, by omega⟩, by dsimp; omega⟩⟩
  rw [← himg, Finset.card_image_of_injective _ (fun a b h ↦ by
    simp only [Fin.mk.injEq] at h; ext; omega), Finset.card_fin]

private theorem prod_sub_const_of_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ) (c : ℝ)
    (hf : ∀ x ∈ s, f x = c) : (∏ x ∈ s, (X - C (f x))) = (X - C c) ^ s.card := by
  calc (∏ x ∈ s, (X - C (f x))) = ∏ _x ∈ s, (X - C c) :=
        Finset.prod_congr rfl fun x hx ↦ by rw [hf x hx]
    _ = (X - C c) ^ s.card := Finset.prod_const _

/-- Exact characteristic polynomial of `principalPartOne` when $m \le n$ (Eqs. 967–971). -/
theorem charpoly_principalPartOne_of_le {m n : ℕ} (hmn : m ≤ n) (α β δ η : ℝ) :
    (principalPartOne m n α β δ η).charpoly =
      (X - C (eigLambda1Ge δ)) ^ (n - m) *
        (X - C (eigLambda2 α β δ η)) ^ m * (X - C (eigLambda3 α β δ η)) ^ m := by
  have hcp : (principalPartOne m n α β δ η).charpoly =
      (diagonal (principalPartOneEigVal m n α β δ η)).charpoly := by
    rw [← toMatrix_principalPartOne_eq_diagonal m n α β δ η, LinearMap.charpoly_toMatrix,
      Matrix.charpoly_mulVecLin]
  rw [hcp, charpoly_diagonal, Fintype.prod_sum_type]
  have hleft : ∏ i : Fin m, (X - C (principalPartOneEigVal m n α β δ η (Sum.inl i))) =
      (X - C (eigLambda2 α β δ η)) ^ m := by
    rw [prod_sub_const_of_eq Finset.univ _ (eigLambda2 α β δ η) (fun i _ ↦ by
      simp [principalPartOneEigVal, lt_of_lt_of_le i.isLt hmn]), Finset.card_fin]
  have hright : ∏ j : Fin n, (X - C (principalPartOneEigVal m n α β δ η (Sum.inr j))) =
      (X - C (eigLambda3 α β δ η)) ^ m * (X - C (eigLambda1Ge δ)) ^ (n - m) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin n ↦ (j : ℕ) < m),
      prod_sub_const_of_eq _ _ (eigLambda3 α β δ η) (fun j hj ↦ by
        simp [principalPartOneEigVal, (Finset.mem_filter.mp hj).2]), card_fin_lt_of_le hmn,
      prod_sub_const_of_eq _ _ (eigLambda1Ge δ) (fun j hj ↦ by
        simp [principalPartOneEigVal, (Finset.mem_filter.mp hj).2]), card_fin_not_lt_of_le hmn]
  rw [hleft, hright]; ring

/-- Exact characteristic polynomial of `principalPartOne` when $n < m$ (Eqs. 975–979). -/
theorem charpoly_principalPartOne_of_lt {m n : ℕ} (hnm : n < m) (α β δ η : ℝ) :
    (principalPartOne m n α β δ η).charpoly =
      (X - C (eigLambda1Lt α β)) ^ (m - n) *
        (X - C (eigLambda2 α β δ η)) ^ n * (X - C (eigLambda3 α β δ η)) ^ n := by
  have hcp : (principalPartOne m n α β δ η).charpoly =
      (diagonal (principalPartOneEigVal m n α β δ η)).charpoly := by
    rw [← toMatrix_principalPartOne_eq_diagonal m n α β δ η, LinearMap.charpoly_toMatrix,
      Matrix.charpoly_mulVecLin]
  rw [hcp, charpoly_diagonal, Fintype.prod_sum_type]
  have hright : ∏ j : Fin n, (X - C (principalPartOneEigVal m n α β δ η (Sum.inr j))) =
      (X - C (eigLambda3 α β δ η)) ^ n := by
    rw [prod_sub_const_of_eq Finset.univ _ (eigLambda3 α β δ η) (fun j _ ↦ by
      simp [principalPartOneEigVal, lt_trans j.isLt hnm]), Finset.card_fin]
  have hleft : ∏ i : Fin m, (X - C (principalPartOneEigVal m n α β δ η (Sum.inl i))) =
      (X - C (eigLambda2 α β δ η)) ^ n * (X - C (eigLambda1Lt α β)) ^ (m - n) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin m ↦ (i : ℕ) < n),
      prod_sub_const_of_eq _ _ (eigLambda2 α β δ η) (fun i hi ↦ by
        simp [principalPartOneEigVal, (Finset.mem_filter.mp hi).2]), card_fin_lt_of_le hnm.le,
      prod_sub_const_of_eq _ _ (eigLambda1Lt α β) (fun i hi ↦ by
        simp [principalPartOneEigVal, (Finset.mem_filter.mp hi).2]), card_fin_not_lt_of_le hnm.le]
  rw [hleft, hright]; ring

/-- Exact spectrum characterization of `principalPartOne` (Eqs. 967–979). -/
theorem mem_spectrum_principalPartOne_iff (m n : ℕ) (α β δ η μ : ℝ) :
    μ ∈ spectrum ℝ (principalPartOne m n α β δ η) ↔
      (m < n ∧ μ = eigLambda1Ge δ) ∨ (n < m ∧ μ = eigLambda1Lt α β) ∨
        (0 < min m n ∧ (μ = eigLambda2 α β δ η ∨ μ = eigLambda3 α β δ η)) := by
  have hA : (principalPartOne m n α β δ η).IsHermitian := isSymm_principalPartOne m n α β δ η
  have hD : (diagonal (principalPartOneEigVal m n α β δ η)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, diagonal_transpose]
  have hcp : (principalPartOne m n α β δ η).charpoly =
      (diagonal (principalPartOneEigVal m n α β δ η)).charpoly := by
    rw [← toMatrix_principalPartOne_eq_diagonal m n α β δ η, LinearMap.charpoly_toMatrix,
      Matrix.charpoly_mulVecLin]
  rw [hA.spectrum_real_eq_range_eigenvalues, (hA.eigenvalues_eq_eigenvalues_iff hD).mpr hcp,
    ← hD.spectrum_real_eq_range_eigenvalues, spectrum_diagonal, Set.mem_range]
  constructor
  · rintro ⟨x | y, rfl⟩ <;> simp only [principalPartOneEigVal] <;> split_ifs with h
    · exact Or.inr (Or.inr ⟨lt_min (Nat.zero_lt_of_lt x.isLt) (Nat.zero_lt_of_lt h), Or.inl rfl⟩)
    · exact Or.inr (Or.inl ⟨lt_of_le_of_lt (not_lt.mp h) x.isLt, rfl⟩)
    · exact Or.inr (Or.inr ⟨lt_min (Nat.zero_lt_of_lt h) (Nat.zero_lt_of_lt y.isLt), Or.inr rfl⟩)
    · exact Or.inl ⟨lt_of_le_of_lt (not_lt.mp h) y.isLt, rfl⟩
  · rintro (⟨hmn, rfl⟩ | ⟨hnm, rfl⟩ | ⟨hpos, rfl | rfl⟩)
    · exact ⟨Sum.inr ⟨m, hmn⟩, by simp [principalPartOneEigVal]⟩
    · exact ⟨Sum.inl ⟨n, hnm⟩, by simp [principalPartOneEigVal]⟩
    · exact ⟨Sum.inl ⟨0, lt_of_lt_of_le hpos (min_le_left m n)⟩,
        by simp [principalPartOneEigVal, lt_of_lt_of_le hpos (min_le_right m n)]⟩
    · exact ⟨Sum.inr ⟨0, lt_of_lt_of_le hpos (min_le_right m n)⟩,
        by simp [principalPartOneEigVal, lt_of_lt_of_le hpos (min_le_left m n)]⟩

theorem posDef_principalPartOne_of_det_pos (m n : ℕ) {α β δ η : ℝ}
    (h1 : 0 < 4 * α + β) (h2 : 0 < δ) (hdet : η ^ 2 < (4 * α + β) * δ) :
    (principalPartOne m n α β δ η).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]; refine ⟨isSymm_principalPartOne m n α β δ η, fun x hx ↦ ?_⟩
  let b := principalPartOneBasis m n α β δ η
  have hb : ∀ i, b i = principalPartOneEigVec m n α β δ η i :=
    fun i ↦ by simp [b, principalPartOneBasis]
  have hx_exp : x = ∑ i : Fin m ⊕ Fin n, b.repr x i • b i := (b.sum_repr x).symm
  have hmul_exp : principalPartOne m n α β δ η *ᵥ x =
      ∑ i : Fin m ⊕ Fin n, (b.repr x i * principalPartOneEigVal m n α β δ η i) • b i := by
    conv_lhs => rw [hx_exp]
    rw [Matrix.mulVec_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mulVec_smul, hb, principalPartOne_mulVec_eigVec, smul_smul, mul_comm]
  have hortho := orthonormal_principalPartOneEigVec m n α β δ η
  have hdot_b : ∀ i j : Fin m ⊕ Fin n, b i ⬝ᵥ b j = if i = j then 1 else 0 := fun i j ↦ by
    rw [hb, hb]; have h := (orthonormal_iff_ite.mp hortho) i j
    simpa [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm] using h
  have hquad : star x ⬝ᵥ (principalPartOne m n α β δ η *ᵥ x) =
      ∑ i : Fin m ⊕ Fin n, (b.repr x i) ^ 2 * principalPartOneEigVal m n α β δ η i := by
    rw [star_trivial, hmul_exp]; conv_lhs => arg 1; rw [hx_exp]
    simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hdot_b, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hquad]; have hl2 := eigLambda2_pos_of_det_pos h1 h2 hdet
  have heig_pos : ∀ i, 0 < principalPartOneEigVal m n α β δ η i := fun i ↦ by
    rcases i with i | j <;> simp only [principalPartOneEigVal] <;> split_ifs
    · exact hl2
    · simp only [eigLambda1Lt_apply]; linarith
    · exact lt_of_lt_of_le hl2 (eigLambda2_le_eigLambda3 α β δ η)
    · simp only [eigLambda1Ge_apply]; linarith
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, b.repr x i₀ ≠ 0 := by
    by_contra hall; push Not at hall; apply hx; rw [hx_exp]; simp [hall]
  exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (sq_nonneg _) (heig_pos i).le)
    ⟨i₀, Finset.mem_univ _, mul_pos (sq_pos_of_ne_zero hi₀) (heig_pos i₀)⟩

theorem posDef_principalPartOne_coeff (m n : ℕ) (R : ℝ) {σ₁ σ₂ : ℝ}
    (h1 : 0 < σ₁) (h2 : 0 < σ₂) :
    (principalPartOne m n (alphaCoeff σ₁ σ₂) (betaCoeff R σ₁ σ₂)
      (deltaCoeff σ₁ σ₂) (etaCoeff R σ₁ σ₂)).PosDef := by
  have hM_pos : 0 < max σ₁ σ₂ := lt_of_lt_of_le (lt_min h1 h2) min_le_max
  have hs_pos : 0 < min σ₁ σ₂ := lt_min h1 h2
  have hqV : 0 < qVCoeff σ₁ σ₂ := Real.rpow_pos_of_pos hM_pos _
  have hqC : 0 < qCCoeff σ₁ σ₂ := Real.rpow_pos_of_pos hs_pos _
  have hα : 0 < alphaCoeff σ₁ σ₂ := by simp only [alphaCoeff_apply]; positivity
  have hβ : 0 ≤ betaCoeff R σ₁ σ₂ := by simp only [betaCoeff_apply]; positivity
  have hδ : 0 < deltaCoeff σ₁ σ₂ := by simp only [deltaCoeff_apply]; positivity
  have hdet : (etaCoeff R σ₁ σ₂) ^ 2 <
      (4 * alphaCoeff σ₁ σ₂ + betaCoeff R σ₁ σ₂) * deltaCoeff σ₁ σ₂ := by
    rw [← betaCoeff_mul_deltaCoeff_eq_etaCoeff_sq]; nlinarith
  exact posDef_principalPartOne_of_det_pos m n (by linarith) hδ hdet

/-- Mesh-independence of the extremal eigenvalue ratio of `principalPartOne` (Eqs. 981–985). -/
theorem spectralCondOne_mesh_independent (m n : ℕ) (α β δ η : ℝ) :
    (let lam₁ := if m ≤ n then eigLambda1Ge δ else eigLambda1Lt α β
     max lam₁ (max (eigLambda2 α β δ η) (eigLambda3 α β δ η)) /
       min lam₁ (min (eigLambda2 α β δ η) (eigLambda3 α β δ η))) =
      eigLambda3 α β δ η / eigLambda2 α β δ η := by
  dsimp only
  set lam₁ := if m ≤ n then eigLambda1Ge δ else eigLambda1Lt α β
  have h23 := eigLambda2_le_eigLambda3 α β δ η
  have h1_bounds : eigLambda2 α β δ η ≤ lam₁ ∧ lam₁ ≤ eigLambda3 α β δ η := by
    dsimp [lam₁]; split_ifs
    · exact eigLambda2_le_eigLambda1Ge_le_eigLambda3 α β δ η
    · exact eigLambda2_le_eigLambda1Lt_le_eigLambda3 α β δ η
  rw [max_eq_right h23, max_eq_right h1_bounds.2, min_eq_left h23, min_eq_right h1_bounds.1]

/-- Mesh-independence of the extremal spectrum ratio `sSup / sInf` of `principalPartOne`
for all `m, n ≥ 1` (Eqs. 981–985). -/
theorem sSup_div_sInf_spectrum_principalPartOne {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (α β δ η : ℝ) :
    sSup (spectrum ℝ (principalPartOne m n α β δ η)) /
        sInf (spectrum ℝ (principalPartOne m n α β δ η)) =
      eigLambda3 α β δ η / eigLambda2 α β δ η := by
  have hpos : 0 < min m n := Nat.lt_min.mpr ⟨hm, hn⟩
  have hmem2 : eigLambda2 α β δ η ∈ spectrum ℝ (principalPartOne m n α β δ η) :=
    (mem_spectrum_principalPartOne_iff m n α β δ η _).mpr (Or.inr (Or.inr ⟨hpos, Or.inl rfl⟩))
  have hmem3 : eigLambda3 α β δ η ∈ spectrum ℝ (principalPartOne m n α β δ η) :=
    (mem_spectrum_principalPartOne_iff m n α β δ η _).mpr (Or.inr (Or.inr ⟨hpos, Or.inr rfl⟩))
  have hbounds : ∀ μ ∈ spectrum ℝ (principalPartOne m n α β δ η),
      eigLambda2 α β δ η ≤ μ ∧ μ ≤ eigLambda3 α β δ η := by
    intro μ hμ
    rcases (mem_spectrum_principalPartOne_iff m n α β δ η μ).mp hμ with
      ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl | rfl⟩
    · exact eigLambda2_le_eigLambda1Ge_le_eigLambda3 α β δ η
    · exact eigLambda2_le_eigLambda1Lt_le_eigLambda3 α β δ η
    · exact ⟨le_rfl, eigLambda2_le_eigLambda3 α β δ η⟩
    · exact ⟨eigLambda2_le_eigLambda3 α β δ η, le_rfl⟩
  have hsup : sSup (spectrum ℝ (principalPartOne m n α β δ η)) = eigLambda3 α β δ η :=
    le_antisymm (csSup_le ⟨_, hmem3⟩ fun μ hμ ↦ (hbounds μ hμ).2)
      (le_csSup ⟨_, fun μ hμ ↦ (hbounds μ hμ).2⟩ hmem3)
  have hinf : sInf (spectrum ℝ (principalPartOne m n α β δ η)) = eigLambda2 α β δ η :=
    le_antisymm (csInf_le ⟨_, fun μ hμ ↦ (hbounds μ hμ).1⟩ hmem2)
      (le_csInf ⟨_, hmem2⟩ fun μ hμ ↦ (hbounds μ hμ).1)
  rw [hsup, hinf]

/-- Exact high-contrast scaling formulas in terms of $\mathrm{CR} := \max(\sigma_1, \sigma_2) /
\min(\sigma_1, \sigma_2)$ (Eqs. 989–996). -/
theorem scalingCoeffs_eq_contrast {R σ₁ σ₂ : ℝ} (h1 : 0 < σ₁) (h2 : 0 < σ₂) :
    let CR := max σ₁ σ₂ / min σ₁ σ₂
    alphaCoeff σ₁ σ₂ = (1 + CR⁻¹) ^ 2 ∧ deltaCoeff σ₁ σ₂ = (1 + CR⁻¹) ^ 2 ∧
      betaCoeff R σ₁ σ₂ = 4 * R ^ 2 * CR⁻¹ ∧ gammaCoeff R σ₁ σ₂ = (4 / R ^ 2) * CR⁻¹ ∧
      |epsilonCoeff R σ₁ σ₂| = (2 / |R|) * CR ^ (-(1 / 2 : ℝ)) * (1 + CR⁻¹) ∧
      |etaCoeff R σ₁ σ₂| = 2 * |R| * CR ^ (-(1 / 2 : ℝ)) * (1 + CR⁻¹) := by
  intro CR; set M := max σ₁ σ₂; set s := min σ₁ σ₂
  have hs_pos : 0 < s := lt_min h1 h2
  have hM_pos : 0 < M := lt_of_lt_of_le hs_pos min_le_max
  have hCR_pos : 0 < CR := div_pos hM_pos hs_pos
  have hCR_inv : CR⁻¹ = s / M := inv_div M s
  have hneg1 : ∀ x : ℝ, 0 ≤ x → x ^ (-1 : ℝ) = x⁻¹ := fun x hx ↦ by
    simpa using Real.rpow_neg hx 1
  have hsum : σ₁⁻¹ + σ₂⁻¹ = s⁻¹ + M⁻¹ := by
    rcases le_total σ₁ σ₂ with h | h <;> simp [M, s, h, add_comm]
  have hqV : qVCoeff σ₁ σ₂ = M ^ (-(1 / 2 : ℝ)) := qVCoeff_apply σ₁ σ₂
  have hqC : qCCoeff σ₁ σ₂ = s ^ (1 / 2 : ℝ) := qCCoeff_apply σ₁ σ₂
  have hq_prod : qVCoeff σ₁ σ₂ * qCCoeff σ₁ σ₂ = CR ^ (-(1 / 2 : ℝ)) := by
    rw [hqV, hqC, show CR = M / s from rfl, Real.div_rpow hM_pos.le hs_pos.le,
      Real.rpow_neg hM_pos.le, Real.rpow_neg hs_pos.le, div_inv_eq_mul]
  have hq_prod_sq : (qVCoeff σ₁ σ₂ * qCCoeff σ₁ σ₂) ^ 2 = CR⁻¹ := by
    rw [hq_prod, ← Real.rpow_natCast, ← Real.rpow_mul hCR_pos.le]; norm_num
    exact hneg1 CR hCR_pos.le
  have hα : alphaCoeff σ₁ σ₂ = (1 + CR⁻¹) ^ 2 := by
    have hsum_sq : (σ₁ + σ₂) ^ 2 = (M + s) ^ 2 := by
      congr 1; exact (max_add_min σ₁ σ₂).symm
    rw [alphaCoeff_apply, hsum_sq, hqV, ← Real.rpow_natCast,
      ← Real.rpow_mul hM_pos.le, hCR_inv]
    norm_num; field_simp [hM_pos.ne']
  have hδ : deltaCoeff σ₁ σ₂ = (1 + CR⁻¹) ^ 2 := by
    rw [deltaCoeff_apply, hsum, hqC, ← Real.rpow_natCast, ← Real.rpow_mul hs_pos.le, hCR_inv]
    norm_num; field_simp [hs_pos.ne', hM_pos.ne']
  refine ⟨hα, hδ, by rw [betaCoeff_apply, hq_prod_sq], by rw [gammaCoeff_apply, hq_prod_sq], ?_, ?_⟩
  · have hqV2 : (qVCoeff σ₁ σ₂) ^ 2 = M⁻¹ := by
      rw [hqV, ← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le]; norm_num
      exact hneg1 M hM_pos.le
    rw [epsilonCoeff_apply, ← max_add_min σ₁ σ₂, hqV2, hq_prod, abs_mul, abs_mul, abs_mul, abs_neg,
      abs_div, Nat.abs_ofNat, abs_of_pos (inv_pos.mpr hM_pos),
      abs_of_pos (Real.rpow_pos_of_pos hCR_pos _), abs_of_pos (by positivity : 0 < M + s), hCR_inv]
    have hfac : M⁻¹ * (M + s) = 1 + s / M := by field_simp [hM_pos.ne']
    rw [← hfac]; ring
  · have hqC2 : (qCCoeff σ₁ σ₂) ^ 2 = s := by
      rw [hqC, ← Real.rpow_natCast, ← Real.rpow_mul hs_pos.le]; norm_num
    rw [etaCoeff_apply, hsum, hqC2, hq_prod, abs_mul, abs_mul, abs_mul, abs_mul, abs_neg,
      Nat.abs_ofNat, abs_of_pos hs_pos, abs_of_pos (Real.rpow_pos_of_pos hCR_pos _),
      abs_of_pos (by positivity : 0 < s⁻¹ + M⁻¹), hCR_inv]
    have hfac : s * (s⁻¹ + M⁻¹) = 1 + s / M := by field_simp [hs_pos.ne', hM_pos.ne']
    rw [← hfac]; ring

private theorem eigLambda_contrast_bounds {R CR : ℝ} (hCR1 : 1 ≤ CR)
    (hCR2 : (R ^ 2 + 4 * |R|) ^ 2 ≤ CR) :
    let α := (1 + CR⁻¹) ^ 2; let β := 4 * R ^ 2 * CR⁻¹
    let δ := (1 + CR⁻¹) ^ 2; let η := 2 * |R| * CR ^ (-(1 / 2 : ℝ)) * (1 + CR⁻¹)
    1 / 4 - (R ^ 2 + 4 * |R|) * CR ^ (-(1 / 2 : ℝ)) / 8 ≤ eigLambda2 α β δ η ∧
      eigLambda3 α β δ η ≤ 1 / 4 + (3 + (R ^ 2 + 4 * |R|)) * CR ^ (-(1 / 2 : ℝ)) / 4 ∧
      eigLambda3 α β δ η - eigLambda2 α β δ η ≤ (R ^ 2 + 4 * |R|) * CR ^ (-(1 / 2 : ℝ)) / 4 := by
  intro α β δ η
  have hCR_pos : 0 < CR := lt_of_lt_of_le zero_lt_one hCR1
  set u := CR ^ (-(1 / 2 : ℝ))
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hCR_pos _
  have hu_le_one : u ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hCR1 (by norm_num)
  have hu_sq : u ^ 2 = CR⁻¹ := by
    rw [show u = CR ^ (-(1 / 2 : ℝ)) from rfl, ← Real.rpow_natCast,
      ← Real.rpow_mul hCR_pos.le]; norm_num
    simpa using Real.rpow_neg hCR_pos.le 1
  have hCRinv_nonneg : 0 ≤ CR⁻¹ := inv_nonneg.mpr hCR_pos.le
  have hCRinv_le_one : CR⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hCR1
  have hCRinv_le_u : CR⁻¹ ≤ u := by rw [← hu_sq]; nlinarith
  set C₀ := R ^ 2 + 4 * |R|
  have hC₀_nonneg : 0 ≤ C₀ := by positivity
  have hC₀u_le_one : C₀ * u ≤ 1 := by
    have hsq : (C₀ * u) ^ 2 ≤ 1 := by
      calc (C₀ * u) ^ 2 = C₀ ^ 2 * u ^ 2 := by ring
        _ = C₀ ^ 2 * CR⁻¹ := by rw [hu_sq]
        _ ≤ CR * CR⁻¹ := mul_le_mul_of_nonneg_right hCR2 hCRinv_nonneg
        _ = 1 := mul_inv_cancel₀ hCR_pos.ne'
    nlinarith
  have hdisc_le : (4 * α + β - 4 * δ) ^ 2 + 16 * η ^ 2 ≤ (4 * C₀ * u) ^ 2 := by
    rw [show 4 * α + β - 4 * δ = β by simp only [α, δ]; ring]
    have hη_sq : η ^ 2 = 4 * R ^ 2 * u ^ 2 * (1 + CR⁻¹) ^ 2 := by
      dsimp [η, u]; rw [mul_pow, mul_pow, mul_pow, sq_abs]; norm_num
    have hβ_sq : β ^ 2 = 16 * R ^ 4 * (u ^ 2) ^ 2 := by dsimp [β]; rw [← hu_sq]; ring
    have hu4 : (u ^ 2) ^ 2 ≤ u ^ 2 := by nlinarith [sq_nonneg u]
    have h1cr : (1 + CR⁻¹) ^ 2 ≤ 4 := by nlinarith
    have hC₀_sq : 16 * R ^ 4 + 256 * R ^ 2 ≤ (4 * C₀) ^ 2 := by
      have hC₀_exp : (4 * C₀) ^ 2 = 16 * R ^ 4 + 128 * R ^ 2 * |R| + 256 * |R| ^ 2 := by
        dsimp [C₀]; ring
      rw [sq_abs] at hC₀_exp; nlinarith [sq_nonneg R, abs_nonneg R]
    rw [hβ_sq, hη_sq]
    have hterm1 : 16 * R ^ 4 * (u ^ 2) ^ 2 ≤ 16 * R ^ 4 * u ^ 2 :=
      mul_le_mul_of_nonneg_left hu4 (by positivity)
    have hterm2 : 16 * (4 * R ^ 2 * u ^ 2 * (1 + CR⁻¹) ^ 2) ≤ 64 * R ^ 2 * u ^ 2 * 4 := by
      have hmul := mul_le_mul_of_nonneg_left h1cr (by positivity : 0 ≤ 64 * R ^ 2 * u ^ 2); linarith
    calc 16 * R ^ 4 * (u ^ 2) ^ 2 + 16 * (4 * R ^ 2 * u ^ 2 * (1 + CR⁻¹) ^ 2)
        ≤ 16 * R ^ 4 * u ^ 2 + 64 * R ^ 2 * u ^ 2 * 4 := add_le_add hterm1 hterm2
      _ = (16 * R ^ 4 + 256 * R ^ 2) * u ^ 2 := by ring
      _ ≤ (4 * C₀) ^ 2 * u ^ 2 := mul_le_mul_of_nonneg_right hC₀_sq (sq_nonneg u)
      _ = (4 * C₀ * u) ^ 2 := by ring
  have hsqrt_le : Real.sqrt ((4 * α + β - 4 * δ) ^ 2 + 16 * η ^ 2) ≤ 4 * C₀ * u := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * C₀ * u)]; exact Real.sqrt_le_sqrt hdisc_le
  have hα_ge : 1 ≤ α := by dsimp [α]; nlinarith
  have hβ_nonneg : 0 ≤ β := by dsimp [β]; positivity
  refine ⟨by simp only [eigLambda2_apply, show δ = α from rfl]; linarith, ?_,
    by simp only [eigLambda3_apply, eigLambda2_apply]; linarith⟩
  simp only [eigLambda3_apply, show δ = α from rfl]
  have hα_le : α ≤ 1 + 3 * u := by dsimp [α]; nlinarith
  have hβ_le : β ≤ 4 * C₀ * u := by
    dsimp [β, C₀]; have hR2 : R ^ 2 ≤ R ^ 2 + 4 * |R| := by linarith [abs_nonneg R]
    nlinarith [sq_nonneg R]
  linarith

private theorem rpow_neg_half_sq {x : ℝ} (hx : 0 < x) : (x ^ (-(1 / 2 : ℝ))) ^ 2 = x⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num
  simpa using Real.rpow_neg hx.le 1

/-- Quantitative high-contrast bound $\lambda_3 / \lambda_2 - 1 \le C \mathrm{CR}^{-1/2}$
(Eq. 997). -/
theorem spectralCondOne_sub_one_le {R σ₁ σ₂ : ℝ} (h1 : 0 < σ₁) (h2 : 0 < σ₂)
    (hCR : (R ^ 2 + 4 * |R|) ^ 2 ≤ max σ₁ σ₂ / min σ₁ σ₂) :
    let α := alphaCoeff σ₁ σ₂; let β := betaCoeff R σ₁ σ₂
    let δ := deltaCoeff σ₁ σ₂; let η := etaCoeff R σ₁ σ₂
    0 < eigLambda2 α β δ η ∧
      eigLambda3 α β δ η / eigLambda2 α β δ η - 1 ≤
        2 * (R ^ 2 + 4 * |R|) * (max σ₁ σ₂ / min σ₁ σ₂) ^ (-(1 / 2 : ℝ)) := by
  intro α β δ η; set CR := max σ₁ σ₂ / min σ₁ σ₂
  have hCR1 : 1 ≤ CR := (one_le_div (lt_min h1 h2)).mpr min_le_max
  obtain ⟨hα, hδ, hβ, _, _, hη⟩ := scalingCoeffs_eq_contrast (R := R) h1 h2
  have hη_sq : η ^ 2 = (2 * |R| * CR ^ (-(1 / 2 : ℝ)) * (1 + CR⁻¹)) ^ 2 := by
    rw [← sq_abs η]; exact congr_arg (· ^ 2) hη
  have hsame2 : eigLambda2 α β δ η = eigLambda2 ((1 + CR⁻¹) ^ 2) (4 * R ^ 2 * CR⁻¹)
      ((1 + CR⁻¹) ^ 2) (2 * |R| * CR ^ (-(1 / 2 : ℝ)) * (1 + CR⁻¹)) := by
    simp only [eigLambda2_apply, α, β, δ, η, hα, hβ, hδ, hη_sq, CR]
  have hsame3 : eigLambda3 α β δ η = eigLambda3 ((1 + CR⁻¹) ^ 2) (4 * R ^ 2 * CR⁻¹)
      ((1 + CR⁻¹) ^ 2) (2 * |R| * CR ^ (-(1 / 2 : ℝ)) * (1 + CR⁻¹)) := by
    simp only [eigLambda3_apply, α, β, δ, η, hα, hβ, hδ, hη_sq, CR]
  obtain ⟨hl2_ge, _, hdiff⟩ := eigLambda_contrast_bounds hCR1 hCR
  rw [← hsame2] at hl2_ge; rw [← hsame2, ← hsame3] at hdiff
  have hCR_pos : 0 < CR := lt_of_lt_of_le zero_lt_one hCR1
  have hCu_le : (R ^ 2 + 4 * |R|) * CR ^ (-(1 / 2 : ℝ)) ≤ 1 := by
    have hsq : ((R ^ 2 + 4 * |R|) * CR ^ (-(1 / 2 : ℝ))) ^ 2 ≤ 1 := by
      calc ((R ^ 2 + 4 * |R|) * CR ^ (-(1 / 2 : ℝ))) ^ 2
          = (R ^ 2 + 4 * |R|) ^ 2 * (CR ^ (-(1 / 2 : ℝ))) ^ 2 := by ring
        _ = (R ^ 2 + 4 * |R|) ^ 2 * CR⁻¹ := by rw [rpow_neg_half_sq hCR_pos]
        _ ≤ CR * CR⁻¹ := mul_le_mul_of_nonneg_right hCR (inv_nonneg.mpr hCR_pos.le)
        _ = 1 := mul_inv_cancel₀ hCR_pos.ne'
    nlinarith [show 0 ≤ (R ^ 2 + 4 * |R|) * CR ^ (-(1 / 2 : ℝ)) by positivity]
  have hl2_ge8 : (1 / 8 : ℝ) ≤ eigLambda2 α β δ η := by linarith
  have hl2_pos : 0 < eigLambda2 α β δ η := by linarith
  refine ⟨hl2_pos, ?_⟩; rw [div_sub_one hl2_pos.ne']
  calc (eigLambda3 α β δ η - eigLambda2 α β δ η) / eigLambda2 α β δ η
      ≤ ((R ^ 2 + 4 * |R|) * CR ^ (-(1 / 2 : ℝ)) / 4) / (1 / 8) :=
        div_le_div₀ (by positivity) hdiff (by norm_num) hl2_ge8
    _ = 2 * (R ^ 2 + 4 * |R|) * CR ^ (-(1 / 2 : ℝ)) := by ring

/-- Canonical brain/skull high-contrast instantiation (`R = 0.087`, `\sigma_1 = 1/3`,
`\sigma_2 = 1/240`, `\mathrm{CR} = 80`) of `spectralCondOne_sub_one_le`. -/
theorem spectralCondOne_brainSkull_sub_one_le :
    let R : ℝ := 87 / 1000
    let α := alphaCoeff (1 / 3) (1 / 240)
    let β := betaCoeff R (1 / 3) (1 / 240)
    let δ := deltaCoeff (1 / 3) (1 / 240)
    let η := etaCoeff R (1 / 3) (1 / 240)
    0 < eigLambda2 α β δ η ∧
      eigLambda3 α β δ η / eigLambda2 α β δ η - 1 ≤
        2 * (R ^ 2 + 4 * |R|) * (80 : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hCR : ((87 / 1000 : ℝ) ^ 2 + 4 * |(87 / 1000 : ℝ)|) ^ 2 ≤
      max (1 / 3 : ℝ) (1 / 240) / min (1 / 3 : ℝ) (1 / 240) := by norm_num
  have hmax : max (1 / 3 : ℝ) (1 / 240) / min (1 / 3 : ℝ) (1 / 240) = 80 := by norm_num
  simpa only [hmax] using
    spectralCondOne_sub_one_le (R := 87 / 1000) (by norm_num) (by norm_num) hCR

private theorem tendsto_rpow_neg_half_atTop :
    Tendsto (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
  refine (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).inv_tendsto_atTop.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx; simp [Real.rpow_neg hx]

/-- High-contrast spectral condition number convergence $\lambda_3 / \lambda_2 \to 1$ as
$\mathrm{CR} \to \infty$ (Eq. 997). -/
theorem tendsto_spectralCondOne_atTop (R : ℝ) (σ₁ σ₂ : ℝ → ℝ) (h1 : ∀ t, 0 < σ₁ t)
    (h2 : ∀ t, 0 < σ₂ t)
    (hCR : Tendsto (fun t ↦ max (σ₁ t) (σ₂ t) / min (σ₁ t) (σ₂ t)) atTop atTop) :
    Tendsto (fun t ↦
      eigLambda3 (alphaCoeff (σ₁ t) (σ₂ t)) (betaCoeff R (σ₁ t) (σ₂ t))
        (deltaCoeff (σ₁ t) (σ₂ t)) (etaCoeff R (σ₁ t) (σ₂ t)) /
      eigLambda2 (alphaCoeff (σ₁ t) (σ₂ t)) (betaCoeff R (σ₁ t) (σ₂ t))
        (deltaCoeff (σ₁ t) (σ₂ t)) (etaCoeff R (σ₁ t) (σ₂ t))) atTop (𝓝 1) := by
  have hlim0 : Tendsto (fun t ↦ 1 + 2 * (R ^ 2 + 4 * |R|) *
      (max (σ₁ t) (σ₂ t) / min (σ₁ t) (σ₂ t)) ^ (-(1 / 2 : ℝ))) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add
      (tendsto_const_nhds.mul (tendsto_rpow_neg_half_atTop.comp hCR))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim0 ?_ ?_
  · filter_upwards [hCR.eventually_ge_atTop ((R ^ 2 + 4 * |R|) ^ 2)] with t ht
    exact (one_le_div (spectralCondOne_sub_one_le (R := R) (h1 t) (h2 t) ht).1).mpr
      (eigLambda2_le_eigLambda3 _ _ _ _)
  · filter_upwards [hCR.eventually_ge_atTop ((R ^ 2 + 4 * |R|) ^ 2)] with t ht
    linarith [(spectralCondOne_sub_one_le (R := R) (h1 t) (h2 t) ht).2]

end PrincipalPartOne

/-! ### Section 4.4.2: $N$-Compartment Principal-Part Matrix & Alternating-Contrast Limit -/

section PrincipalPartN

/-- The $N$-compartment principal-part matrix of Section 4.4.2 (Eqs. 1003–1012). -/
def principalPartN (N : ℕ) (m n : Fin N → ℕ) (α β δ η : Fin N → ℝ) :
    Matrix ((Σ k : Fin N, Fin (m k)) ⊕ (Σ k : Fin N, Fin (n k)))
      ((Σ k : Fin N, Fin (m k)) ⊕ (Σ k : Fin N, Fin (n k))) ℝ :=
  fromBlocks
    (blockDiagonal' fun k ↦ ((α k + β k / 4) / 4) • (1 : Matrix (Fin (m k)) (Fin (m k)) ℝ))
    (blockDiagonal' fun k ↦ (η k / 8) • rectId (m k) (n k))
    (blockDiagonal' fun k ↦ (η k / 8) • rectId (n k) (m k))
    (blockDiagonal' fun k ↦ (δ k / 4) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℝ))

/-- Canonical block-diagonal equivalence for `principalPartN`. -/
theorem principalPartN_submatrix_sigmaSumDistrib (N : ℕ) (m n : Fin N → ℕ) (α β δ η : Fin N → ℝ) :
    (principalPartN N m n α β δ η).submatrix
        (Equiv.sigmaSumDistrib (fun k ↦ Fin (m k)) (fun k ↦ Fin (n k)))
        (Equiv.sigmaSumDistrib (fun k ↦ Fin (m k)) (fun k ↦ Fin (n k))) =
      blockDiagonal' fun k ↦ principalPartOne (m k) (n k) (α k) (β k) (δ k) (η k) := by
  ext ⟨k, i | j⟩ ⟨k', i' | j'⟩
  all_goals
    simp only [submatrix_apply, Equiv.sigmaSumDistrib_apply, principalPartN, principalPartOne,
      blockDiagonal'_apply]
    by_cases hk : k = k'
    · subst hk; simp
    · simp [blockDiagonal'_apply, hk]

theorem isSymm_principalPartN (N : ℕ) (m n : Fin N → ℕ) (α β δ η : Fin N → ℝ) :
    (principalPartN N m n α β δ η).IsSymm := by
  rw [Matrix.IsSymm, principalPartN, fromBlocks_transpose]; simp [blockDiagonal'_transpose]

private theorem posDef_blockDiagonal' {ι : Type*} [DecidableEq ι] [Finite ι]
    {κ : ι → Type*} [∀ i, Finite (κ i)]
    {M : ∀ i, Matrix (κ i) (κ i) ℝ} (hM : ∀ i, (M i).PosDef) :
    (blockDiagonal' M).PosDef := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have : ∀ i, Fintype (κ i) := fun i ↦ Fintype.ofFinite (κ i)
  rw [posDef_iff_dotProduct_mulVec]; refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, blockDiagonal'_transpose]
    congr 1; funext i
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (hM i).isHermitian
  · obtain ⟨⟨k₀, u₀⟩, hu₀⟩ := Function.ne_iff.mp hx
    have hsum : star x ⬝ᵥ (blockDiagonal' M) *ᵥ x =
        ∑ k : ι, (fun u ↦ x ⟨k, u⟩) ⬝ᵥ (M k *ᵥ fun u ↦ x ⟨k, u⟩) := by
      simp only [dotProduct, mulVec, star_trivial, Fintype.sum_sigma, blockDiagonal'_apply]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_eq_single k]
      · simp
      · exact fun k' _ hk' ↦ Finset.sum_eq_zero fun u' _ ↦ by simp [Ne.symm hk']
      · exact fun hm ↦ absurd (Finset.mem_univ _) hm
    rw [hsum]; refine Finset.sum_pos' (fun k _ ↦ (hM k).posSemidef.dotProduct_mulVec_nonneg _)
      ⟨k₀, Finset.mem_univ _, (hM k₀).dotProduct_mulVec_pos (fun h0 ↦ hu₀ (congr_fun h0 u₀))⟩

private theorem posDef_principalPartN_of_blocks (N : ℕ) (m n : Fin N → ℕ) {α β δ η : Fin N → ℝ}
    (h : ∀ k, (principalPartOne (m k) (n k) (α k) (β k) (δ k) (η k)).PosDef) :
    (principalPartN N m n α β δ η).PosDef := by
  let e := Equiv.sigmaSumDistrib (fun k ↦ Fin (m k)) (fun k ↦ Fin (n k))
  convert (posDef_blockDiagonal' h).submatrix e.symm.injective using 1
  rw [← principalPartN_submatrix_sigmaSumDistrib]
  ext i j; simp only [Matrix.submatrix_apply, e, Equiv.apply_symm_apply]

theorem posDef_principalPartN_of_det_pos (N : ℕ) (m n : Fin N → ℕ) {α β δ η : Fin N → ℝ}
    (h1 : ∀ k, 0 < 4 * α k + β k) (h2 : ∀ k, 0 < δ k)
    (hdet : ∀ k, η k ^ 2 < (4 * α k + β k) * δ k) :
    (principalPartN N m n α β δ η).PosDef :=
  posDef_principalPartN_of_blocks N m n fun k ↦
    posDef_principalPartOne_of_det_pos (m k) (n k) (h1 k) (h2 k) (hdet k)

theorem posDef_principalPartN_coeff (N : ℕ) (m n : Fin N → ℕ) (R : Fin N → ℝ)
    {σ : Fin (N + 1) → ℝ} (hσ : ∀ i, 0 < σ i) :
    (principalPartN N m n
      (fun k ↦ alphaCoeff (σ k.castSucc) (σ k.succ))
      (fun k ↦ betaCoeff (R k) (σ k.castSucc) (σ k.succ))
      (fun k ↦ deltaCoeff (σ k.castSucc) (σ k.succ))
      (fun k ↦ etaCoeff (R k) (σ k.castSucc) (σ k.succ))).PosDef :=
  posDef_principalPartN_of_blocks N m n fun k ↦
    posDef_principalPartOne_coeff (m k) (n k) (R k) (hσ k.castSucc) (hσ k.succ)

/-- Canonical three-sphere positive-definiteness instantiation (`R = [0.087, 0.092, 0.100]`,
`\sigma = [1/3, 1/240, 1/3, 1/1000]`). -/
theorem posDef_principalPartN_threeSphere (m n : Fin 3 → ℕ) :
    let R : Fin 3 → ℝ := ![87 / 1000, 92 / 1000, 1 / 10]
    let σ : Fin 4 → ℝ := ![1 / 3, 1 / 240, 1 / 3, 1 / 1000]
    (principalPartN 3 m n
      (fun k ↦ alphaCoeff (σ k.castSucc) (σ k.succ))
      (fun k ↦ betaCoeff (R k) (σ k.castSucc) (σ k.succ))
      (fun k ↦ deltaCoeff (σ k.castSucc) (σ k.succ))
      (fun k ↦ etaCoeff (R k) (σ k.castSucc) (σ k.succ))).PosDef :=
  posDef_principalPartN_coeff 3 m n _ fun i ↦ by fin_cases i <;> norm_num

/-- Exact spectrum decomposition of `principalPartN` across the $N$ interfaces (Eqs. 1031–1032). -/
theorem mem_spectrum_principalPartN_iff (N : ℕ) (m n : Fin N → ℕ) (α β δ η : Fin N → ℝ) (μ : ℝ) :
    μ ∈ spectrum ℝ (principalPartN N m n α β δ η) ↔
      ∃ k : Fin N, μ ∈ spectrum ℝ (principalPartOne (m k) (n k) (α k) (β k) (δ k) (η k)) := by
  let e := Equiv.sigmaSumDistrib (fun k ↦ Fin (m k)) (fun k ↦ Fin (n k))
  let A : ∀ k : Fin N, Matrix (Fin (m k) ⊕ Fin (n k)) (Fin (m k) ⊕ Fin (n k)) ℝ :=
    fun k ↦ principalPartOne (m k) (n k) (α k) (β k) (δ k) (η k)
  let B := blockDiagonal' A
  have hB_eq : ∀ lam : ℝ, algebraMap ℝ _ lam - B =
      blockDiagonal' fun k' ↦ algebraMap ℝ _ lam - A k' := by
    intro lam; ext ⟨k₁, u₁⟩ ⟨k₂, u₂⟩
    simp only [B, Matrix.sub_apply, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply,
      Matrix.one_apply, blockDiagonal'_apply]
    by_cases hk : k₁ = k₂
    · subst hk; simp
    · simp [hk]
  have hsub_eq : (algebraMap ℝ _ μ - principalPartN N m n α β δ η).submatrix e e =
      algebraMap ℝ _ μ - B := by
    ext i j
    have hP := congr_fun (congr_fun (principalPartN_submatrix_sigmaSumDistrib N m n α β δ η) i) j
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_apply, Matrix.one_apply, e.injective.eq_iff] at hP ⊢
    rw [hP]
  simp only [spectrum.mem_iff]; rw [← not_iff_not, not_exists]; push Not
  rw [show IsUnit (algebraMap ℝ _ μ - principalPartN N m n α β δ η) ↔ IsUnit (algebraMap ℝ _ μ - B)
    from by rw [← hsub_eq, Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det,
      Matrix.det_submatrix_equiv_self]]
  constructor
  · intro hunit k; obtain ⟨invB, hinvL⟩ := isUnit_iff_exists_inv.mp hunit
    refine isUnit_iff_exists_inv.mpr ⟨Matrix.of fun u₁ u₂ ↦ invB ⟨k, u₁⟩ ⟨k, u₂⟩, ?_⟩
    apply Matrix.ext; intro u₁ u₂
    have h1 := congr_fun (congr_fun hinvL ⟨k, u₁⟩) ⟨k, u₂⟩
    simp only [A, hB_eq, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_sigma,
      Fintype.sum_sum_type, blockDiagonal'_apply, Matrix.one_apply] at h1 ⊢
    rw [Finset.sum_eq_single k] at h1
    · simpa using h1
    · intro k' _ hk'; simp [Ne.symm hk']
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro hk; choose invA hinvL using fun k : Fin N ↦ isUnit_iff_exists_inv.mp (hk k)
    refine isUnit_iff_exists_inv.mpr ⟨blockDiagonal' invA, ?_⟩
    rw [hB_eq]; apply Matrix.ext; rintro ⟨k₁, u₁⟩ ⟨k₂, u₂⟩
    simp only [Matrix.mul_apply, Fintype.sum_sigma, blockDiagonal'_apply, Matrix.one_apply]
    by_cases h12 : k₁ = k₂
    · subst h12; rw [Finset.sum_eq_single k₁]
      · simpa [Matrix.mul_apply, Matrix.one_apply] using congr_fun (congr_fun (hinvL k₁) u₁) u₂
      · exact fun k' _ hk' ↦ Finset.sum_eq_zero fun u' _ ↦ by simp [Ne.symm hk']
      · exact fun hm ↦ absurd (Finset.mem_univ _) hm
    · rw [Finset.sum_eq_zero]
      · simp [h12]
      · intro k' _; by_cases h1' : k₁ = k'
        · subst h1'; exact Finset.sum_eq_zero fun u' _ ↦ by simp [h12]
        · exact Finset.sum_eq_zero fun u' _ ↦ by simp [h1']

/-- Alternating high/low conductivity sequence ($\sigma_{\mathrm{high}}$ at even indices,
$\sigma_{\mathrm{low}}$ at odd indices) of Section 4.4.2 (line 1034). -/
def alternatingConductivity (σ_high σ_low : ℝ) (i : ℕ) : ℝ :=
  if Even i then σ_high else σ_low

/-- $N$-compartment principal-part matrix evaluated at the alternating high/low conductivity
sequence (Section 4.4.2, Eq. 1034). -/
def principalPartNAlternating (N : ℕ) (m n : Fin N → ℕ) (R : Fin N → ℝ)
    (σ_high σ_low : ℝ) :
    Matrix ((Σ k : Fin N, Fin (m k)) ⊕ (Σ k : Fin N, Fin (n k)))
      ((Σ k : Fin N, Fin (m k)) ⊕ (Σ k : Fin N, Fin (n k))) ℝ :=
  let σ := fun i : Fin (N + 1) ↦ alternatingConductivity σ_high σ_low i
  principalPartN N m n
    (fun k ↦ alphaCoeff (σ k.castSucc) (σ k.succ))
    (fun k ↦ betaCoeff (R k) (σ k.castSucc) (σ k.succ))
    (fun k ↦ deltaCoeff (σ k.castSucc) (σ k.succ))
    (fun k ↦ etaCoeff (R k) (σ k.castSucc) (σ k.succ))

private theorem alternatingConductivity_pair {σ_high σ_low : ℝ} (hle : σ_low ≤ σ_high) (k : ℕ) :
    max (alternatingConductivity σ_high σ_low k) (alternatingConductivity σ_high σ_low (k + 1)) =
      σ_high ∧
    min (alternatingConductivity σ_high σ_low k) (alternatingConductivity σ_high σ_low (k + 1)) =
      σ_low := by
  simp only [alternatingConductivity, Nat.even_add_one]
  by_cases hk : Even k <;> simp [hk, hle]

/-- Quantitative alternating-contrast bound $\mu_{\max} / \mu_{\min} - 1 =
\mathcal{O}(\mathrm{CR}^{-1/2})$ (Section 4.4.2, Eq. 1042). -/
theorem spectralCondNAlternating_sub_one_le (N : ℕ) [Nonempty (Fin N)] (m n : Fin N → ℕ)
    (R : Fin N → ℝ) {σ_high σ_low : ℝ} (hlow : 0 < σ_low) (hle : σ_low ≤ σ_high)
    (hCR : (Finset.univ.sup' Finset.univ_nonempty (fun k : Fin N ↦ |R k|) ^ 2 +
      4 * Finset.univ.sup' Finset.univ_nonempty (fun k : Fin N ↦ |R k|)) ^ 2 ≤ σ_high / σ_low)
    {μ_min μ_max : ℝ}
    (hmin_mem : μ_min ∈ spectrum ℝ (principalPartNAlternating N m n R σ_high σ_low))
    (hmax_mem : μ_max ∈ spectrum ℝ (principalPartNAlternating N m n R σ_high σ_low)) :
    let R_max := Finset.univ.sup' Finset.univ_nonempty (fun k : Fin N ↦ |R k|)
    let C_N := R_max ^ 2 + 4 * R_max
    1 / 8 ≤ μ_min ∧
      μ_max / μ_min - 1 ≤ (6 + 3 * C_N) * (σ_high / σ_low) ^ (-(1 / 2 : ℝ)) := by
  intro R_max C_N
  have hR_le : ∀ k : Fin N, |R k| ≤ R_max :=
    fun k ↦ Finset.le_sup' (fun k : Fin N ↦ |R k|) (Finset.mem_univ k)
  have hCN_nonneg : 0 ≤ C_N := by
    have : 0 ≤ R_max := le_trans (abs_nonneg _) (hR_le (Classical.arbitrary _))
    dsimp [C_N]; positivity
  have hCR1 : 1 ≤ σ_high / σ_low := (one_le_div hlow).mpr hle
  set u := (σ_high / σ_low) ^ (-(1 / 2 : ℝ))
  have hu_nonneg : 0 ≤ u := by positivity
  have h_eig : ∀ μ ∈ spectrum ℝ (principalPartNAlternating N m n R σ_high σ_low),
      1 / 4 - C_N * u / 8 ≤ μ ∧ μ ≤ 1 / 4 + (3 + C_N) * u / 4 := by
    intro μ hμ; rw [principalPartNAlternating, mem_spectrum_principalPartN_iff] at hμ
    obtain ⟨k, hk⟩ := hμ; have hpair := alternatingConductivity_pair hle k
    set σ₁ := alternatingConductivity σ_high σ_low k
    set σ₂ := alternatingConductivity σ_high σ_low (k + 1)
    have hCR_k : max σ₁ σ₂ / min σ₁ σ₂ = σ_high / σ_low := by simp [hpair.1, hpair.2]
    have hRk_le : (R k) ^ 2 + 4 * |R k| ≤ C_N := by
      rw [← sq_abs (R k)]; dsimp [C_N]; nlinarith [hR_le k, abs_nonneg (R k)]
    have hRk_bound : ((R k) ^ 2 + 4 * |R k|) ^ 2 ≤ σ_high / σ_low :=
      (pow_le_pow_left₀ (by positivity) hRk_le 2).trans hCR
    have hσ₁ : 0 < σ₁ := by dsimp [σ₁, alternatingConductivity]; split_ifs <;> linarith
    have hσ₂ : 0 < σ₂ := by dsimp [σ₂, alternatingConductivity]; split_ifs <;> linarith
    obtain ⟨hα, hδ, hβ, _, _, hη⟩ := scalingCoeffs_eq_contrast (R := R k) hσ₁ hσ₂
    rw [hCR_k] at hα hδ hβ hη
    have hη_sq : (etaCoeff (R k) σ₁ σ₂) ^ 2 = (2 * |R k| * u * (1 + (σ_high / σ_low)⁻¹)) ^ 2 := by
      rw [← sq_abs (etaCoeff _ _ _)]; exact congr_arg (· ^ 2) hη
    obtain ⟨hl2_ge, hl3_le, _⟩ := eigLambda_contrast_bounds (R := R k) hCR1 hRk_bound
    have hCu_k : ((R k) ^ 2 + 4 * |R k|) * u / 4 ≤ C_N * u / 4 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hRk_le hu_nonneg) (by norm_num)
    have hl3' : eigLambda3 (alphaCoeff σ₁ σ₂) (betaCoeff (R k) σ₁ σ₂)
        (deltaCoeff σ₁ σ₂) (etaCoeff (R k) σ₁ σ₂) ≤ 1 / 4 + (3 + C_N) * u / 4 := by
      simp only [eigLambda3_apply, hα, hβ, hδ, hη_sq] at hl3_le ⊢; linarith
    have hl2' : 1 / 4 - C_N * u / 8 ≤ eigLambda2 (alphaCoeff σ₁ σ₂) (betaCoeff (R k) σ₁ σ₂)
        (deltaCoeff σ₁ σ₂) (etaCoeff (R k) σ₁ σ₂) := by
      simp only [eigLambda2_apply, hα, hβ, hδ, hη_sq] at hl2_ge ⊢; linarith
    rw [mem_spectrum_principalPartOne_iff] at hk
    rcases hk with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl | rfl⟩
    · exact ⟨le_trans hl2' (eigLambda2_le_eigLambda1Ge_le_eigLambda3 _ _ _ _).1,
        le_trans (eigLambda2_le_eigLambda1Ge_le_eigLambda3 _ _ _ _).2 hl3'⟩
    · exact ⟨le_trans hl2' (eigLambda2_le_eigLambda1Lt_le_eigLambda3 _ _ _ _).1,
        le_trans (eigLambda2_le_eigLambda1Lt_le_eigLambda3 _ _ _ _).2 hl3'⟩
    · exact ⟨hl2', le_trans (eigLambda2_le_eigLambda3 _ _ _ _) hl3'⟩
    · exact ⟨le_trans hl2' (eigLambda2_le_eigLambda3 _ _ _ _), hl3'⟩
  obtain ⟨hmin_ge, _⟩ := h_eig μ_min hmin_mem; obtain ⟨_, hmax_le⟩ := h_eig μ_max hmax_mem
  have hCu_le : C_N * u ≤ 1 := by
    have hCR_pos : 0 < σ_high / σ_low := lt_of_lt_of_le zero_lt_one hCR1
    have hsq : (C_N * u) ^ 2 ≤ 1 := by
      calc (C_N * u) ^ 2 = C_N ^ 2 * u ^ 2 := by ring
        _ = C_N ^ 2 * (σ_high / σ_low)⁻¹ := by rw [show u = _ from rfl, rpow_neg_half_sq hCR_pos]
        _ ≤ (σ_high / σ_low) * (σ_high / σ_low)⁻¹ :=
            mul_le_mul_of_nonneg_right hCR (inv_nonneg.mpr hCR_pos.le)
        _ = 1 := mul_inv_cancel₀ hCR_pos.ne'
    nlinarith
  have hmin_ge8 : (1 / 8 : ℝ) ≤ μ_min := by linarith
  refine ⟨hmin_ge8, ?_⟩; rw [div_sub_one (by linarith), div_le_iff₀ (by linarith)]
  have hmul : (6 + 3 * C_N) * u * (1 / 8) ≤ (6 + 3 * C_N) * u * μ_min :=
    mul_le_mul_of_nonneg_left hmin_ge8 (mul_nonneg (by linarith) hu_nonneg)
  linarith

/-- Alternating-contrast asymptotic convergence $\mu_{\max} / \mu_{\min} \to 1$ as
$\mathrm{CR} = \sigma_{\mathrm{high}} / \sigma_{\mathrm{low}} \to \infty$ (Eq. 1042). -/
theorem tendsto_spectralCondNAlternating_atTop (N : ℕ) [Nonempty (Fin N)] (m n : Fin N → ℕ)
    (R : Fin N → ℝ) (σ_high σ_low : ℝ → ℝ) (hlow : ∀ t, 0 < σ_low t)
    (hle : ∀ t, σ_low t ≤ σ_high t) (hCR : Tendsto (fun t ↦ σ_high t / σ_low t) atTop atTop)
    (μ_min μ_max : ℝ → ℝ)
    (hmin_mem : ∀ t, μ_min t ∈ spectrum ℝ (principalPartNAlternating N m n R (σ_high t) (σ_low t)))
    (hmax_mem : ∀ t, μ_max t ∈ spectrum ℝ (principalPartNAlternating N m n R (σ_high t) (σ_low t)))
    (hmin_le_max : ∀ t, μ_min t ≤ μ_max t) :
    Tendsto (fun t ↦ μ_max t / μ_min t) atTop (𝓝 1) := by
  set R_max := Finset.univ.sup' Finset.univ_nonempty (fun k : Fin N ↦ |R k|)
  set C_N := R_max ^ 2 + 4 * R_max
  have hlim0 : Tendsto (fun t ↦ 1 + (6 + 3 * C_N) * (σ_high t / σ_low t) ^ (-(1 / 2 : ℝ)))
      atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add
      (tendsto_const_nhds.mul (tendsto_rpow_neg_half_atTop.comp hCR))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim0 ?_ ?_
  · filter_upwards [hCR.eventually_ge_atTop (C_N ^ 2)] with t ht
    exact (one_le_div (by linarith [(spectralCondNAlternating_sub_one_le N m n R (hlow t) (hle t) ht
      (hmin_mem t) (hmax_mem t)).1])).mpr (hmin_le_max t)
  · filter_upwards [hCR.eventually_ge_atTop (C_N ^ 2)] with t ht
    linarith [(spectralCondNAlternating_sub_one_le N m n R (hlow t) (hle t) ht
      (hmin_mem t) (hmax_mem t)).2]

/-- Literal `eta` coefficient from `jcomp-template.tex:1016` ($\sigma_n^{-1} + \sigma_n^{-1}$). -/
def literalEtaCoeff (R σ₁ σ₂ : ℝ) : ℝ :=
  -2 * R * (qCCoeff σ₁ σ₂) ^ 2 * (qVCoeff σ₁ σ₂ * qCCoeff σ₁ σ₂) * (σ₁⁻¹ + σ₁⁻¹)
/-- **Refutation of literal Eq. (1016) (`jcomp-template.tex:1016`, `arXiv:2211.01967v1`)**:
replacing $\sigma_n^{-1}+\sigma_{n+1}^{-1}$ by $\sigma_n^{-1}+\sigma_n^{-1}$ violates `PosDef`
of `principalPartN` (`σ = ![1, 4], R = 3`, whereas `posDef_principalPartN_coeff` guarantees
`PosDef` for all $R, \sigma > 0$ under corrected `etaCoeff`): on $v = (1, 1)$,
$v^{\mathsf{T}} A v = -10 / 64 < 0$. -/
theorem not_posDef_principalPartN_literal_line1016 :
    let σ : Fin 2 → ℝ := ![1, 4]
    ¬ (principalPartN 1 (fun _ ↦ 1) (fun _ ↦ 1)
        (fun k ↦ alphaCoeff (σ k.castSucc) (σ k.succ))
        (fun k ↦ betaCoeff 3 (σ k.castSucc) (σ k.succ))
        (fun k ↦ deltaCoeff (σ k.castSucc) (σ k.succ))
        (fun k ↦ literalEtaCoeff 3 (σ k.castSucc) (σ k.succ))).PosDef := by
  intro σ hpd
  let v : (Σ _ : Fin 1, Fin 1) ⊕ (Σ _ : Fin 1, Fin 1) → ℝ := fun _ ↦ 1
  have hv0 : v ≠ 0 := fun h ↦ by simpa [v] using congr_fun h (Sum.inl ⟨0, 0⟩)
  have hpos := hpd.dotProduct_mulVec_pos hv0
  have hqv : qVCoeff 1 4 = 1 / 2 := by
    rw [qVCoeff_apply, show max (1 : ℝ) 4 = 2 ^ 2 by norm_num, Real.rpow_neg (by norm_num),
      ← Real.sqrt_eq_rpow, Real.sqrt_sq (by norm_num)]; norm_num
  have hqc : qCCoeff 1 4 = 1 := by
    rw [qCCoeff_apply, show min (1 : ℝ) 4 = 1 by norm_num, Real.one_rpow]
  have hσ0 : σ (0 : Fin 1).castSucc = 1 := rfl
  have hσ1 : σ (0 : Fin 1).succ = 4 := rfl
  have hquad : star v ⬝ᵥ (principalPartN 1 (fun _ ↦ 1) (fun _ ↦ 1)
      (fun k ↦ alphaCoeff (σ k.castSucc) (σ k.succ))
      (fun k ↦ betaCoeff 3 (σ k.castSucc) (σ k.succ))
      (fun k ↦ deltaCoeff (σ k.castSucc) (σ k.succ))
      (fun k ↦ literalEtaCoeff 3 (σ k.castSucc) (σ k.succ))) *ᵥ v = -(10 / 64 : ℝ) := by
    simp only [dotProduct, mulVec, star_trivial, Fintype.sum_sum_type, Fintype.sum_sigma,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, v, mul_one, one_mul,
      principalPartN, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, blockDiagonal'_apply, Matrix.smul_apply, Matrix.one_apply, rectId_apply,
      smul_eq_mul, hσ0, hσ1, alphaCoeff_apply, betaCoeff_apply, deltaCoeff_apply, literalEtaCoeff,
      hqv, hqc]
    norm_num
  linarith
end PrincipalPartN
end Papers.arxiv_2211_01967
