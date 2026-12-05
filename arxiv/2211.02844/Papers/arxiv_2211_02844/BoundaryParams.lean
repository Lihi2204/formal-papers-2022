module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gunter M. Schütz, "A reverse duality for
   the ASEP with open boundaries", arXiv:2211.02844 (v1), https://arxiv.org/abs/2211.02844, DOI:
   https://doi.org/10.1088/1751-8121/acda6a. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Open ASEP Boundary Parametrization, Shock Manifolds, and Spectral Parameters

Boundary-rate parametrizations, fugacity transformations, Sandow functions $\kappa_\pm$,
shock parameter manifolds $\mathcal{B}_N$ and $\mathcal{B}^M_N$, and the hyperbolic
Nepomechie boundary parametrization for the one-dimensional open ASEP (`arXiv:2211.02844v1`,
Section 2.3.3, Section 3.2, Appendix A, and Appendix B).

## Main declarations (in `Papers.arxiv_2211_02844`)

- **Asymmetry, time scale, boundary rates**: `asepQ`, `asepW`, `alphaParam`, `gammaParam`,
  `betaParam`, `deltaParam`.
- **Fugacity, density, shock density**: `fugacity`, `densityOfFugacity`, `shockDensity1`,
  `strictMonoOn_fugacity`, `strictMonoOn_densityOfFugacity`.
- **Sandow functions and inverse parametrization**: `kappaPlus`, `kappaMinus`,
  `kappaPlus_quadratic`, `kappaMinus_quadratic`, `kappaPlus_mul_kappaMinus`,
  `neg_one_lt_kappaMinus_iff`, `kappaMinus_lt_neg_one_iff`, `leftDensity`, `leftBarrier`,
  `rightDensity`, `rightBarrier`, `existsUnique_leftBoundaryParam`,
  `existsUnique_rightBoundaryParam`.
- **Shock manifolds and Appendix B**: `InManifoldB`, `InManifoldBM`,
  `kappaPlus_alphaParam_gammaParam`, `kappaMinus_alphaParam_gammaParam`,
  `kappaPlus_betaParam_deltaParam`, `kappaMinus_betaParam_deltaParam`,
  `kappaPlus_eq_inv_fugacity_iff`, `kappaPlus_eq_fugacity_iff`, `inManifoldB_param_iff`,
  `inManifoldBM_param_iff`, `barrier_pos_of_inManifoldBM_one`,
  `alpha_mul_beta_div_gamma_mul_delta_of_inManifoldBM`, `shockDensity1_lt_between_of_lt`,
  `shockDensity1_lt_between_of_gt`, `shockDensity1_between_of_inManifoldBM_one_lt`,
  `shockDensity1_between_of_inManifoldBM_one_gt`.
- **Hyperbolic Nepomechie parametrization (Appendix A)**: `asepTheta`, `alphaHyp`, `gammaHyp`,
  `betaHyp`, `deltaHyp`, `thetaM`, `thetaP`, `kappaPlus_hyp_left`, `kappaMinus_hyp_left`,
  `kappaPlus_hyp_right`, `kappaMinus_hyp_right`, `inManifoldB_hyp_iff`,
  `alphaHyp_mul_betaHyp_div_gammaHyp_mul_deltaHyp`, `hyp_rateRatio_eq_exp_iff`,
  `inManifoldBM_hyp_iff`.
- **Errata and non-vacuity witnesses**: `erratum_bNshockcond5_counterexample`,
  `erratum_shockDensity_between_lt_counterexample`,
  `erratum_shockDensity_between_gt_counterexample`, `erratum_hyp_typo_counterexample`,
  `inManifoldBM_one_one_witness_lt`, `inManifoldBM_one_one_witness_gt`.

## Source correspondence

`main.tex`:
- `\label{qdef}` (l. 884): `asepQ`, `asepW`.
- `\label{lbr}`, `\label{rbr}` (ll. 889–892): `alphaParam`, `gammaParam`, `betaParam`,
  `deltaParam`, `leftDensity`, `leftBarrier`, `rightDensity`, `rightBarrier`.
- `\label{fugadef}` (l. 899): `fugacity`, `densityOfFugacity`.
- `\label{kappadef}`, `\label{kpm}` (ll. 910–922): `kappaPlus`, `kappaMinus`,
  `kappaPlus_quadratic`, `kappaMinus_quadratic`, `kappaPlus_mul_kappaMinus`.
- `\label{bNshockcond}`, `\label{bNshockcond2}` (ll. 928, 938): `InManifoldB`, `InManifoldBM`.
- `\label{rstar1}` (l. 1313): `shockDensity1`.
- `\label{thetadef}`, `\label{apar}`–`\label{thetapdef}` (ll. 2520, 2531–2545) & ll. 2629–2650:
  `asepTheta`, `alphaHyp`, `gammaHyp`, `betaHyp`, `deltaHyp`, `thetaM`, `thetaP`,
  `kappaPlus_hyp_left`, `kappaPlus_hyp_right`, `inManifoldB_hyp_iff`,
  `alphaHyp_mul_betaHyp_div_gammaHyp_mul_deltaHyp`, `hyp_rateRatio_eq_exp_iff`,
  `inManifoldBM_hyp_iff`.
- `\label{kag}`–`\label{bNshockcond4}` (ll. 2865–2915): `kappaPlus_alphaParam_gammaParam`,
  `kappaMinus_alphaParam_gammaParam`, `kappaPlus_betaParam_deltaParam`,
  `kappaMinus_betaParam_deltaParam`, `kappaPlus_eq_inv_fugacity_iff`,
  `kappaPlus_eq_fugacity_iff`, `inManifoldB_param_iff`, `inManifoldBM_param_iff`,
  `alpha_mul_beta_div_gamma_mul_delta_of_inManifoldBM`.

## Formalization notes

1. **Sign error in `\label{bNshockcond5}` (line 2900)**: Source writes
   $\alpha\beta / (\gamma\delta) = q^{2(N-M)}$ on $\mathcal{B}^M_N$, missing the minus sign;
   the true identity is $\alpha\beta / (\gamma\delta) = q^{-2(N-M)}$
   (`erratum_bNshockcond5_counterexample`, `alpha_mul_beta_div_gamma_mul_delta_of_inManifoldBM`).
2. **Missing barrier-positivity hypothesis in shock-density ordering (lines 2890–2896)**:
   $\rho_\pm \in (0, 1)$, $\alpha,\beta,\gamma,\delta > 0$, $\omega_\pm > -\ell$, and
   $z_1 = q^2 z_0$ ($\mathcal{B}_1$) do not force $\rho_1^\star < \rho_1$ ($q > 1$) or
   $\rho_1 < \rho_1^\star$ ($q < 1$); $\omega_- = 0$ gives $\rho_1^\star = \rho_1$
   (`erratum_shockDensity_between_lt_counterexample`,
   `erratum_shockDensity_between_gt_counterexample`). Repaired under $0 < \omega_-$
   (`shockDensity1_lt_between_of_lt`, `shockDensity1_lt_between_of_gt`) or on $\mathcal{B}^1_1$
   (`barrier_pos_of_inManifoldBM_one`, `shockDensity1_between_of_inManifoldBM_one_lt`,
   `shockDensity1_between_of_inManifoldBM_one_gt`).
3. **Typo in Appendix A exponent (line 2645)**: Source writes
   $\exp(2(\phi_- + \phi_+ - \psi_- - \psi_-))$ instead of
   $\exp(2(\phi_- + \phi_+ - \psi_- - \psi_+))$ (`erratum_hyp_typo_counterexample`,
   `alphaHyp_mul_betaHyp_div_gammaHyp_mul_deltaHyp`).
-/

@[expose] public section

namespace Papers.arxiv_2211_02844

private lemma sinh_pos_iff_real {x : ℝ} : 0 < Real.sinh x ↔ 0 < x := by
  rw [Real.sinh_eq]
  have htwo : (0 : ℝ) < 2 := by positivity
  rw [div_pos_iff_of_pos_right htwo, sub_pos, Real.exp_lt_exp]
  constructor <;> intro h <;> linarith

/-! ### 1. Asymmetry, time scale, and boundary rate parametrizations -/

section BulkAndBoundaryRates

/-- Jump asymmetry parameter `q = √(r / ℓ)` of the open ASEP. -/
noncomputable def asepQ (r ℓ : ℝ) : ℝ := Real.sqrt (r / ℓ)

/-- Definitional expansion of `Papers.arxiv_2211_02844.asepQ`. -/
lemma asepQ_def (r ℓ : ℝ) : asepQ r ℓ = Real.sqrt (r / ℓ) := rfl

/-- Time-scale parameter `w = √(r * ℓ)` of the open ASEP. -/
noncomputable def asepW (r ℓ : ℝ) : ℝ := Real.sqrt (r * ℓ)

/-- Definitional expansion of `Papers.arxiv_2211_02844.asepW`. -/
lemma asepW_def (r ℓ : ℝ) : asepW r ℓ = Real.sqrt (r * ℓ) := rfl

/-- Nonnegativity of `Papers.arxiv_2211_02844.asepQ`. -/
theorem asepQ_nonneg (r ℓ : ℝ) : 0 ≤ asepQ r ℓ := Real.sqrt_nonneg _

/-- Nonnegativity of `Papers.arxiv_2211_02844.asepW`. -/
theorem asepW_nonneg (r ℓ : ℝ) : 0 ≤ asepW r ℓ := Real.sqrt_nonneg _

/-- Strict positivity of `Papers.arxiv_2211_02844.asepQ` for `0 < r` and `0 < ℓ`. -/
theorem asepQ_pos {r ℓ : ℝ} (hr : 0 < r) (hℓ : 0 < ℓ) : 0 < asepQ r ℓ :=
  Real.sqrt_pos.mpr (div_pos hr hℓ)

/-- `Papers.arxiv_2211_02844.asepQ` is nonzero for `0 < r` and `0 < ℓ`. -/
theorem asepQ_ne_zero {r ℓ : ℝ} (hr : 0 < r) (hℓ : 0 < ℓ) : asepQ r ℓ ≠ 0 :=
  (asepQ_pos hr hℓ).ne'

/-- Strict positivity of `Papers.arxiv_2211_02844.asepW` for `0 < r` and `0 < ℓ`. -/
theorem asepW_pos {r ℓ : ℝ} (hr : 0 < r) (hℓ : 0 < ℓ) : 0 < asepW r ℓ :=
  Real.sqrt_pos.mpr (mul_pos hr hℓ)

/-- `Papers.arxiv_2211_02844.asepW` is nonzero for `0 < r` and `0 < ℓ`. -/
theorem asepW_ne_zero {r ℓ : ℝ} (hr : 0 < r) (hℓ : 0 < ℓ) : asepW r ℓ ≠ 0 :=
  (asepW_pos hr hℓ).ne'

/-- Square identity `(asepQ r ℓ) ^ 2 = r / ℓ` for nonnegative bulk jump rates. -/
theorem asepQ_sq {r ℓ : ℝ} (hr : 0 ≤ r) (hℓ : 0 ≤ ℓ) : asepQ r ℓ ^ 2 = r / ℓ :=
  Real.sq_sqrt (div_nonneg hr hℓ)

/-- Square identity `(asepW r ℓ) ^ 2 = r * ℓ` for nonnegative bulk jump rates. -/
theorem asepW_sq {r ℓ : ℝ} (hr : 0 ≤ r) (hℓ : 0 ≤ ℓ) : asepW r ℓ ^ 2 = r * ℓ :=
  Real.sq_sqrt (mul_nonneg hr hℓ)

/-- Characterization `1 < asepQ r ℓ ↔ ℓ < r` for `0 < ℓ`. -/
theorem one_lt_asepQ_iff {r ℓ : ℝ} (hℓ : 0 < ℓ) : 1 < asepQ r ℓ ↔ ℓ < r := by
  rw [asepQ_def, Real.lt_sqrt (by positivity), one_pow, one_lt_div hℓ]

/-- Characterization `asepQ r ℓ < 1 ↔ r < ℓ` for `0 < ℓ`. -/
theorem asepQ_lt_one_iff {r ℓ : ℝ} (hℓ : 0 < ℓ) : asepQ r ℓ < 1 ↔ r < ℓ := by
  rw [asepQ_def, Real.sqrt_lt' (by positivity), one_pow, div_lt_one hℓ]

/-- Characterization `asepQ r ℓ = 1 ↔ r = ℓ` for `0 ≤ r` and `0 < ℓ`. -/
theorem asepQ_eq_one_iff {r ℓ : ℝ} (hr : 0 ≤ r) (hℓ : 0 < ℓ) : asepQ r ℓ = 1 ↔ r = ℓ := by
  rw [asepQ_def, Real.sqrt_eq_iff_eq_sq (div_nonneg hr hℓ.le) (by positivity), one_pow,
    div_eq_one_iff_eq hℓ.ne']

/-- Asymmetric rates `r ≠ ℓ` yield `asepQ r ℓ ≠ 1` for `0 ≤ r` and `0 < ℓ`. -/
theorem asepQ_ne_one {r ℓ : ℝ} (hr : 0 ≤ r) (hℓ : 0 < ℓ) (hne : r ≠ ℓ) : asepQ r ℓ ≠ 1 :=
  (asepQ_eq_one_iff hr hℓ).not.mpr hne

/-- Identity `asepQ r ℓ * asepW r ℓ = r` for `0 ≤ r` and `0 < ℓ`. -/
theorem asepQ_mul_asepW {r ℓ : ℝ} (hr : 0 ≤ r) (hℓ : 0 < ℓ) : asepQ r ℓ * asepW r ℓ = r := by
  have hsq : (asepQ r ℓ * asepW r ℓ) ^ 2 = r ^ 2 := by
    rw [mul_pow, asepQ_sq hr hℓ.le, asepW_sq hr hℓ.le]
    field_simp
  exact (sq_eq_sq₀ (mul_nonneg (asepQ_nonneg r ℓ) (asepW_nonneg r ℓ)) hr).mp hsq

/-- Identity `asepW r ℓ / asepQ r ℓ = ℓ` for `0 < r` and `0 ≤ ℓ`. -/
theorem asepW_div_asepQ {r ℓ : ℝ} (hr : 0 < r) (hℓ : 0 ≤ ℓ) : asepW r ℓ / asepQ r ℓ = ℓ := by
  rcases hℓ.eq_or_lt with rfl | hℓpos
  · simp [asepW_def, asepQ_def]
  · rw [div_eq_iff (asepQ_ne_zero hr hℓpos)]
    have hsq : (ℓ * asepQ r ℓ) ^ 2 = asepW r ℓ ^ 2 := by
      rw [mul_pow, asepQ_sq hr.le hℓpos.le, asepW_sq hr.le hℓpos.le]
      field_simp
    exact ((sq_eq_sq₀ (mul_nonneg hℓpos.le (asepQ_nonneg r ℓ)) (asepW_nonneg r ℓ)).mp hsq).symm

/-- Difference identity `asepW r ℓ * (asepQ r ℓ - (asepQ r ℓ)⁻¹) = r - ℓ` for `0 < r, 0 < ℓ`. -/
theorem asepW_mul_asepQ_sub_inv {r ℓ : ℝ} (hr : 0 < r) (hℓ : 0 < ℓ) :
    asepW r ℓ * (asepQ r ℓ - (asepQ r ℓ)⁻¹) = r - ℓ := by
  rw [mul_sub, mul_comm (asepW r ℓ) (asepQ r ℓ), asepQ_mul_asepW hr.le hℓ, ← div_eq_mul_inv,
    asepW_div_asepQ hr hℓ.le]

/-- Left creation rate `α = (r + ω_-) * ρ_-`. -/
noncomputable def alphaParam (r ωm ρm : ℝ) : ℝ := (r + ωm) * ρm

/-- Definitional expansion of `Papers.arxiv_2211_02844.alphaParam`. -/
lemma alphaParam_def (r ωm ρm : ℝ) : alphaParam r ωm ρm = (r + ωm) * ρm := rfl

/-- Left annihilation rate `γ = (ℓ + ω_-) * (1 - ρ_-)`. -/
noncomputable def gammaParam (ℓ ωm ρm : ℝ) : ℝ := (ℓ + ωm) * (1 - ρm)

/-- Definitional expansion of `Papers.arxiv_2211_02844.gammaParam`. -/
lemma gammaParam_def (ℓ ωm ρm : ℝ) : gammaParam ℓ ωm ρm = (ℓ + ωm) * (1 - ρm) := rfl

/-- Right annihilation rate `β = (r + ω_+) * (1 - ρ_+)`. -/
noncomputable def betaParam (r ωp ρp : ℝ) : ℝ := (r + ωp) * (1 - ρp)

/-- Definitional expansion of `Papers.arxiv_2211_02844.betaParam`. -/
lemma betaParam_def (r ωp ρp : ℝ) : betaParam r ωp ρp = (r + ωp) * (1 - ρp) := rfl

/-- Right creation rate `δ = (ℓ + ω_+) * ρ_+`. -/
noncomputable def deltaParam (ℓ ωp ρp : ℝ) : ℝ := (ℓ + ωp) * ρp

/-- Definitional expansion of `Papers.arxiv_2211_02844.deltaParam`. -/
lemma deltaParam_def (ℓ ωp ρp : ℝ) : deltaParam ℓ ωp ρp = (ℓ + ωp) * ρp := rfl

/-- Strict positivity of `Papers.arxiv_2211_02844.alphaParam` when `0 < r + ωm` and `0 < ρm`. -/
theorem alphaParam_pos {r ωm ρm : ℝ} (hω : 0 < r + ωm) (hρ : 0 < ρm) :
    0 < alphaParam r ωm ρm := mul_pos hω hρ

/-- Strict positivity of `Papers.arxiv_2211_02844.gammaParam` when `0 < ℓ + ωm` and `ρm < 1`. -/
theorem gammaParam_pos {ℓ ωm ρm : ℝ} (hω : 0 < ℓ + ωm) (hρ : ρm < 1) :
    0 < gammaParam ℓ ωm ρm := mul_pos hω (sub_pos.mpr hρ)

/-- Strict positivity of `Papers.arxiv_2211_02844.betaParam` when `0 < r + ωp` and `ρp < 1`. -/
theorem betaParam_pos {r ωp ρp : ℝ} (hω : 0 < r + ωp) (hρ : ρp < 1) :
    0 < betaParam r ωp ρp := mul_pos hω (sub_pos.mpr hρ)

/-- Strict positivity of `Papers.arxiv_2211_02844.deltaParam` when `0 < ℓ + ωp` and `0 < ρp`. -/
theorem deltaParam_pos {ℓ ωp ρp : ℝ} (hω : 0 < ℓ + ωp) (hρ : 0 < ρp) :
    0 < deltaParam ℓ ωp ρp := mul_pos hω hρ

end BulkAndBoundaryRates

/-! ### 2. Fugacity, density inversion, and single-shock density -/

section FugacityAndDensity

/-- Fugacity `z(ρ) = ρ / (1 - ρ)` associated with a density `ρ`. -/
noncomputable def fugacity (ρ : ℝ) : ℝ := ρ / (1 - ρ)

/-- Definitional expansion of `Papers.arxiv_2211_02844.fugacity`. -/
lemma fugacity_def (ρ : ℝ) : fugacity ρ = ρ / (1 - ρ) := rfl

/-- Density `ρ(z) = z / (1 + z)` associated with a fugacity `z`. -/
noncomputable def densityOfFugacity (z : ℝ) : ℝ := z / (1 + z)

/-- Definitional expansion of `Papers.arxiv_2211_02844.densityOfFugacity`. -/
lemma densityOfFugacity_def (z : ℝ) : densityOfFugacity z = z / (1 + z) := rfl

/-- Fugacity vanishes at density `0`. -/
@[simp] theorem fugacity_zero : fugacity 0 = 0 := by simp [fugacity_def]

/-- Density vanishes at fugacity `0`. -/
@[simp] theorem densityOfFugacity_zero : densityOfFugacity 0 = 0 := by simp [densityOfFugacity_def]

/-- Nonnegativity of `Papers.arxiv_2211_02844.fugacity` on `[0, 1)`. -/
theorem fugacity_nonneg {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) : 0 ≤ fugacity ρ :=
  div_nonneg h0 (sub_nonneg.mpr h1.le)

/-- Strict positivity of `Papers.arxiv_2211_02844.fugacity` on `(0, 1)`. -/
theorem fugacity_pos {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) : 0 < fugacity ρ :=
  div_pos h0 (sub_pos.mpr h1)

/-- Nonnegativity of `Papers.arxiv_2211_02844.densityOfFugacity` on `[0, ∞)`. -/
theorem densityOfFugacity_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ densityOfFugacity z :=
  div_nonneg hz (by linarith)

/-- Strict positivity of `Papers.arxiv_2211_02844.densityOfFugacity` on `(0, ∞)`. -/
theorem densityOfFugacity_pos {z : ℝ} (hz : 0 < z) : 0 < densityOfFugacity z :=
  div_pos hz (by linarith)

/-- Upper bound `densityOfFugacity z < 1` for `-1 < z`. -/
theorem densityOfFugacity_lt_one {z : ℝ} (hz : -1 < z) : densityOfFugacity z < 1 :=
  (div_lt_one (by linarith)).mpr (by linarith)

/-- Left inverse `densityOfFugacity (fugacity ρ) = ρ` for `ρ ≠ 1`. -/
theorem densityOfFugacity_fugacity {ρ : ℝ} (h1 : ρ ≠ 1) :
    densityOfFugacity (fugacity ρ) = ρ := by
  rw [densityOfFugacity_def, fugacity_def]
  have hsub : 1 - ρ ≠ 0 := sub_ne_zero.mpr h1.symm
  field_simp
  ring

/-- Right inverse `fugacity (densityOfFugacity z) = z` for `z ≠ -1`. -/
theorem fugacity_densityOfFugacity {z : ℝ} (hz : z ≠ -1) :
    fugacity (densityOfFugacity z) = z := by
  rw [fugacity_def, densityOfFugacity_def]
  have hadd : 1 + z ≠ 0 := by intro h; apply hz; linarith
  field_simp
  ring

/-- Guarded inverse equivalence `fugacity ρ = z ↔ ρ = densityOfFugacity z`. -/
theorem fugacity_eq_iff {ρ z : ℝ} (hρ : ρ ≠ 1) (hz : z ≠ -1) :
    fugacity ρ = z ↔ ρ = densityOfFugacity z :=
  ⟨fun h ↦ by rw [← h, densityOfFugacity_fugacity hρ],
   fun h ↦ by rw [h, fugacity_densityOfFugacity hz]⟩

/-- Order equivalence `fugacity ρ₁ < fugacity ρ₂ ↔ ρ₁ < ρ₂` for `ρ₁, ρ₂ < 1`. -/
theorem fugacity_lt_fugacity_iff {ρ₁ ρ₂ : ℝ} (h₁ : ρ₁ < 1) (h₂ : ρ₂ < 1) :
    fugacity ρ₁ < fugacity ρ₂ ↔ ρ₁ < ρ₂ := by
  rw [fugacity_def, fugacity_def, div_lt_div_iff₀ (sub_pos.mpr h₁) (sub_pos.mpr h₂)]
  constructor <;> intro h <;> nlinarith

/-- Order equivalence `densityOfFugacity z₁ < densityOfFugacity z₂ ↔ z₁ < z₂` for `-1 < z₁, z₂`. -/
theorem densityOfFugacity_lt_densityOfFugacity_iff {z₁ z₂ : ℝ} (h₁ : -1 < z₁) (h₂ : -1 < z₂) :
    densityOfFugacity z₁ < densityOfFugacity z₂ ↔ z₁ < z₂ := by
  rw [densityOfFugacity_def, densityOfFugacity_def,
    div_lt_div_iff₀ (by linarith) (by linarith)]
  constructor <;> intro h <;> nlinarith

/-- Strict monotonicity of `Papers.arxiv_2211_02844.fugacity` on `[0, 1)`. -/
theorem strictMonoOn_fugacity : StrictMonoOn fugacity (Set.Ico 0 1) :=
  fun _ h₁ _ h₂ hlt ↦ (fugacity_lt_fugacity_iff h₁.2 h₂.2).mpr hlt

/-- Strict monotonicity of `Papers.arxiv_2211_02844.densityOfFugacity` on `[0, ∞)`. -/
theorem strictMonoOn_densityOfFugacity : StrictMonoOn densityOfFugacity (Set.Ici 0) :=
  fun _ h₁ _ h₂ hlt ↦
    (densityOfFugacity_lt_densityOfFugacity_iff (by linarith [h₁.out])
      (by linarith [h₂.out])).mpr hlt

/-- Single-shock density `ρ₁⋆ = α / (α + γ)`. -/
noncomputable def shockDensity1 (α γ : ℝ) : ℝ := α / (α + γ)

/-- Definitional expansion of `Papers.arxiv_2211_02844.shockDensity1`. -/
lemma shockDensity1_def (α γ : ℝ) : shockDensity1 α γ = α / (α + γ) := rfl

/-- Strict positivity of `Papers.arxiv_2211_02844.shockDensity1` when `0 < α` and `0 ≤ γ`. -/
theorem shockDensity1_pos {α γ : ℝ} (hα : 0 < α) (hγ : 0 ≤ γ) : 0 < shockDensity1 α γ :=
  div_pos hα (by linarith)

/-- Upper bound `shockDensity1 α γ < 1` when `0 ≤ α` and `0 < γ`. -/
theorem shockDensity1_lt_one {α γ : ℝ} (hα : 0 ≤ α) (hγ : 0 < γ) : shockDensity1 α γ < 1 :=
  (div_lt_one (by linarith)).mpr (by linarith)

/-- Fugacity `fugacity (shockDensity1 α γ) = α / γ` when `γ ≠ 0` and `α + γ ≠ 0`. -/
theorem fugacity_shockDensity1 {α γ : ℝ} (hγ : γ ≠ 0) (hsum : α + γ ≠ 0) :
    fugacity (shockDensity1 α γ) = α / γ := by
  rw [fugacity_def, shockDensity1_def]
  have hsub : 1 - α / (α + γ) = γ / (α + γ) := by field_simp; ring
  rw [hsub]
  field_simp

end FugacityAndDensity

/-! ### 3. Sandow functions `κ_±` and quadratic/Vieta relations -/

section SandowFunctions

/-- Plus-branch Sandow boundary function
`κ_+(x, y) = (y - x + r - ℓ + √((y - x + r - ℓ)^2 + 4 x y)) / (2 x)`. -/
noncomputable def kappaPlus (r ℓ x y : ℝ) : ℝ :=
  (y - x + r - ℓ + Real.sqrt ((y - x + r - ℓ) ^ 2 + 4 * x * y)) / (2 * x)

/-- Definitional expansion of `Papers.arxiv_2211_02844.kappaPlus`. -/
lemma kappaPlus_def (r ℓ x y : ℝ) :
    kappaPlus r ℓ x y =
      (y - x + r - ℓ + Real.sqrt ((y - x + r - ℓ) ^ 2 + 4 * x * y)) / (2 * x) := rfl

/-- Minus-branch Sandow boundary function
`κ_-(x, y) = (y - x + r - ℓ - √((y - x + r - ℓ)^2 + 4 x y)) / (2 x)`. -/
noncomputable def kappaMinus (r ℓ x y : ℝ) : ℝ :=
  (y - x + r - ℓ - Real.sqrt ((y - x + r - ℓ) ^ 2 + 4 * x * y)) / (2 * x)

/-- Definitional expansion of `Papers.arxiv_2211_02844.kappaMinus`. -/
lemma kappaMinus_def (r ℓ x y : ℝ) :
    kappaMinus r ℓ x y =
      (y - x + r - ℓ - Real.sqrt ((y - x + r - ℓ) ^ 2 + 4 * x * y)) / (2 * x) := rfl

private lemma kappa_quadratic_core {r ℓ x y s : ℝ} (hx : x ≠ 0)
    (hs : s ^ 2 = (y - x + r - ℓ) ^ 2 + 4 * x * y) :
    x * ((y - x + r - ℓ + s) / (2 * x)) ^ 2 -
      (y - x + r - ℓ) * ((y - x + r - ℓ + s) / (2 * x)) - y = 0 := by
  field_simp
  linear_combination hs

/-- `Papers.arxiv_2211_02844.kappaPlus` solves `x * κ^2 - (y - x + r - ℓ) * κ - y = 0`. -/
theorem kappaPlus_quadratic {r ℓ x y : ℝ} (hx : x ≠ 0)
    (hd : 0 ≤ (y - x + r - ℓ) ^ 2 + 4 * x * y) :
    x * kappaPlus r ℓ x y ^ 2 - (y - x + r - ℓ) * kappaPlus r ℓ x y - y = 0 :=
  kappa_quadratic_core hx (Real.sq_sqrt hd)

/-- `Papers.arxiv_2211_02844.kappaMinus` solves `x * κ^2 - (y - x + r - ℓ) * κ - y = 0`. -/
theorem kappaMinus_quadratic {r ℓ x y : ℝ} (hx : x ≠ 0)
    (hd : 0 ≤ (y - x + r - ℓ) ^ 2 + 4 * x * y) :
    x * kappaMinus r ℓ x y ^ 2 - (y - x + r - ℓ) * kappaMinus r ℓ x y - y = 0 := by
  rw [kappaMinus_def, ← sub_eq_add_neg (y - x + r - ℓ) _ |>.symm]
  exact kappa_quadratic_core hx (by rw [neg_sq, Real.sq_sqrt hd])

/-- Vieta product identity `kappaPlus r ℓ x y * kappaMinus r ℓ x y = -y / x`. -/
theorem kappaPlus_mul_kappaMinus {r ℓ x y : ℝ} (hx : x ≠ 0)
    (hd : 0 ≤ (y - x + r - ℓ) ^ 2 + 4 * x * y) :
    kappaPlus r ℓ x y * kappaMinus r ℓ x y = -y / x := by
  rw [kappaPlus_def, kappaMinus_def]
  set s := Real.sqrt ((y - x + r - ℓ) ^ 2 + 4 * x * y)
  have hsq : s ^ 2 = (y - x + r - ℓ) ^ 2 + 4 * x * y := Real.sq_sqrt hd
  field_simp
  linear_combination -hsq

/-- Vieta sum identity `kappaPlus r ℓ x y + kappaMinus r ℓ x y = (y - x + r - ℓ) / x`. -/
theorem kappaPlus_add_kappaMinus {r ℓ x y : ℝ} (hx : x ≠ 0) :
    kappaPlus r ℓ x y + kappaMinus r ℓ x y = (y - x + r - ℓ) / x := by
  rw [kappaPlus_def, kappaMinus_def]
  field_simp
  ring

/-- Strict positivity of `Papers.arxiv_2211_02844.kappaPlus` for `0 < x` and `0 < y`. -/
theorem kappaPlus_pos {r ℓ x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < kappaPlus r ℓ x y := by
  rw [kappaPlus_def]
  refine div_pos ?_ (by linarith)
  have hlt : (y - x + r - ℓ) ^ 2 < (y - x + r - ℓ) ^ 2 + 4 * x * y := by nlinarith
  have hsq : |y - x + r - ℓ| < Real.sqrt ((y - x + r - ℓ) ^ 2 + 4 * x * y) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt
  linarith [neg_le_abs (y - x + r - ℓ)]

/-- Strict negativity of `Papers.arxiv_2211_02844.kappaMinus` for `0 < x` and `0 < y`. -/
theorem kappaMinus_neg {r ℓ x y : ℝ} (hx : 0 < x) (hy : 0 < y) : kappaMinus r ℓ x y < 0 := by
  rw [kappaMinus_def]
  refine div_neg_of_neg_of_pos ?_ (by linarith)
  have hlt : (y - x + r - ℓ) ^ 2 < (y - x + r - ℓ) ^ 2 + 4 * x * y := by nlinarith
  have hsq : |y - x + r - ℓ| < Real.sqrt ((y - x + r - ℓ) ^ 2 + 4 * x * y) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt
  linarith [le_abs_self (y - x + r - ℓ)]

/-- Uniqueness of the positive root of `x * κ^2 - (y - x + r - ℓ) * κ - y = 0` for
`0 < x, 0 < y`. -/
theorem eq_kappaPlus_of_quadratic_of_pos {r ℓ x y κ : ℝ} (hx : 0 < x) (hy : 0 < y) (hκ : 0 < κ)
    (heq : x * κ ^ 2 - (y - x + r - ℓ) * κ - y = 0) : κ = kappaPlus r ℓ x y := by
  have hd : 0 ≤ (y - x + r - ℓ) ^ 2 + 4 * x * y := by positivity
  have hsum := kappaPlus_add_kappaMinus (r := r) (ℓ := ℓ) (x := x) (y := y) hx.ne'
  have hprod := kappaPlus_mul_kappaMinus (r := r) (ℓ := ℓ) (x := x) (y := y) hx.ne' hd
  have hfact : x * (κ - kappaPlus r ℓ x y) * (κ - kappaMinus r ℓ x y) = 0 := by
    have hsum' : x * (kappaPlus r ℓ x y + kappaMinus r ℓ x y) = y - x + r - ℓ := by
      rw [hsum, mul_div_cancel₀ _ hx.ne']
    have hprod' : x * (kappaPlus r ℓ x y * kappaMinus r ℓ x y) = -y := by
      rw [hprod, mul_div_cancel₀ _ hx.ne']
    linear_combination heq - κ * hsum' + hprod'
  have hkm : 0 < κ - kappaMinus r ℓ x y := by linarith [kappaMinus_neg (r := r) (ℓ := ℓ) hx hy]
  rcases mul_eq_zero.mp hfact with hxsub | hkm0
  · rcases mul_eq_zero.mp hxsub with hx0 | hkp0
    · exact absurd hx0 hx.ne'
    · exact sub_eq_zero.mp hkp0
  · exact absurd hkm0 hkm.ne'

/-- Characterization `-1 < kappaMinus r ℓ x y ↔ ℓ < r` for `0 < x` and `0 < y`. -/
theorem neg_one_lt_kappaMinus_iff {r ℓ x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    -1 < kappaMinus r ℓ x y ↔ ℓ < r := by
  rw [kappaMinus_def, lt_div_iff₀ (by linarith)]
  have hdisc : Real.sqrt ((y - x + r - ℓ) ^ 2 + 4 * x * y) ^ 2 =
      (y - x + r - ℓ) ^ 2 + 4 * x * y := Real.sq_sqrt (by positivity)
  constructor
  · intro h
    have hlt : Real.sqrt ((y - x + r - ℓ) ^ 2 + 4 * x * y) < y + x + r - ℓ := by linarith
    have hsq : Real.sqrt ((y - x + r - ℓ) ^ 2 + 4 * x * y) ^ 2 < (y + x + r - ℓ) ^ 2 :=
      sq_lt_sq' (by linarith [Real.sqrt_nonneg ((y - x + r - ℓ) ^ 2 + 4 * x * y)]) hlt
    rw [hdisc] at hsq
    nlinarith
  · intro hℓr
    have hpos : 0 < y + x + r - ℓ := by linarith
    have hsq : (y - x + r - ℓ) ^ 2 + 4 * x * y < (y + x + r - ℓ) ^ 2 := by nlinarith
    linarith [Real.sqrt_lt' hpos |>.mpr hsq]

/-- Characterization `kappaMinus r ℓ x y < -1 ↔ r < ℓ` for `0 < x` and `0 < y`. -/
theorem kappaMinus_lt_neg_one_iff {r ℓ x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    kappaMinus r ℓ x y < -1 ↔ r < ℓ := by
  rw [kappaMinus_def, div_lt_iff₀ (by linarith)]
  have hdisc : Real.sqrt ((y - x + r - ℓ) ^ 2 + 4 * x * y) ^ 2 =
      (y - x + r - ℓ) ^ 2 + 4 * x * y := Real.sq_sqrt (by positivity)
  constructor
  · intro h
    have hlt : y + x + r - ℓ < Real.sqrt ((y - x + r - ℓ) ^ 2 + 4 * x * y) := by linarith
    by_cases hnonneg : 0 ≤ y + x + r - ℓ
    · have hsq : (y + x + r - ℓ) ^ 2 < Real.sqrt ((y - x + r - ℓ) ^ 2 + 4 * x * y) ^ 2 :=
        sq_lt_sq' (by linarith) hlt
      rw [hdisc] at hsq
      nlinarith
    · linarith
  · intro hrℓ
    have hsq : (y + x + r - ℓ) ^ 2 < (y - x + r - ℓ) ^ 2 + 4 * x * y := by nlinarith
    linarith [Real.lt_sqrt_of_sq_lt hsq]

/-- Characterization `kappaMinus r ℓ x y = -1 ↔ r = ℓ` for `0 < x` and `0 < y`. -/
theorem kappaMinus_eq_neg_one_iff {r ℓ x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    kappaMinus r ℓ x y = -1 ↔ r = ℓ := by
  rcases lt_trichotomy r ℓ with hrℓ | rfl | hℓr
  · exact ⟨fun h ↦ absurd h (kappaMinus_lt_neg_one_iff hx hy |>.mpr hrℓ).ne,
      fun h ↦ absurd h hrℓ.ne⟩
  · have hlt := (kappaMinus_lt_neg_one_iff (r := r) (ℓ := r) hx hy).not.mpr (lt_irrefl r)
    have hgt := (neg_one_lt_kappaMinus_iff (r := r) (ℓ := r) hx hy).not.mpr (lt_irrefl r)
    exact ⟨fun _ ↦ rfl, fun _ ↦ le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)⟩
  · exact ⟨fun h ↦ absurd h (neg_one_lt_kappaMinus_iff hx hy |>.mpr hℓr).ne',
      fun h ↦ absurd h hℓr.ne'⟩

/-- Expression `fugacity (shockDensity1 α γ) = -(kappaPlus r ℓ α γ * kappaMinus r ℓ α γ)⁻¹`. -/
theorem fugacity_shockDensity1_eq_neg_inv_kappa_prod {r ℓ α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) :
    fugacity (shockDensity1 α γ) = -(kappaPlus r ℓ α γ * kappaMinus r ℓ α γ)⁻¹ := by
  rw [fugacity_shockDensity1 hγ.ne' (by linarith),
    kappaPlus_mul_kappaMinus hα.ne' (by positivity)]
  field_simp

end SandowFunctions

/-! ### 4. Inverse boundary parametrization -/

section InverseBoundaryParam

/-- Reconstructed left boundary density `ρ_- = 1 / (1 + κ_+(α, γ))`. -/
noncomputable def leftDensity (r ℓ α γ : ℝ) : ℝ := 1 / (1 + kappaPlus r ℓ α γ)

/-- Definitional expansion of `Papers.arxiv_2211_02844.leftDensity`. -/
lemma leftDensity_def (r ℓ α γ : ℝ) : leftDensity r ℓ α γ = 1 / (1 + kappaPlus r ℓ α γ) := rfl

/-- Reconstructed left boundary barrier `ω_- = α * (1 + κ_+(α, γ)) - r`. -/
noncomputable def leftBarrier (r ℓ α γ : ℝ) : ℝ := α * (1 + kappaPlus r ℓ α γ) - r

/-- Definitional expansion of `Papers.arxiv_2211_02844.leftBarrier`. -/
lemma leftBarrier_def (r ℓ α γ : ℝ) :
    leftBarrier r ℓ α γ = α * (1 + kappaPlus r ℓ α γ) - r := rfl

/-- Reconstructed right boundary density `ρ_+ = κ_+(β, δ) / (1 + κ_+(β, δ))`. -/
noncomputable def rightDensity (r ℓ β δ : ℝ) : ℝ := kappaPlus r ℓ β δ / (1 + kappaPlus r ℓ β δ)

/-- Definitional expansion of `Papers.arxiv_2211_02844.rightDensity`. -/
lemma rightDensity_def (r ℓ β δ : ℝ) :
    rightDensity r ℓ β δ = kappaPlus r ℓ β δ / (1 + kappaPlus r ℓ β δ) := rfl

/-- Reconstructed right boundary barrier `ω_+ = β * (1 + κ_+(β, δ)) - r`. -/
noncomputable def rightBarrier (r ℓ β δ : ℝ) : ℝ := β * (1 + kappaPlus r ℓ β δ) - r

/-- Definitional expansion of `Papers.arxiv_2211_02844.rightBarrier`. -/
lemma rightBarrier_def (r ℓ β δ : ℝ) :
    rightBarrier r ℓ β δ = β * (1 + kappaPlus r ℓ β δ) - r := rfl

/-- Strict positivity of `Papers.arxiv_2211_02844.leftDensity` for `0 < α` and `0 < γ`. -/
theorem leftDensity_pos {r ℓ α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) :
    0 < leftDensity r ℓ α γ :=
  div_pos one_pos (by linarith [kappaPlus_pos (r := r) (ℓ := ℓ) hα hγ])

/-- Upper bound `leftDensity r ℓ α γ < 1` for `0 < α` and `0 < γ`. -/
theorem leftDensity_lt_one {r ℓ α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) :
    leftDensity r ℓ α γ < 1 :=
  (div_lt_one (by linarith [kappaPlus_pos (r := r) (ℓ := ℓ) hα hγ])).mpr
    (by linarith [kappaPlus_pos (r := r) (ℓ := ℓ) hα hγ])

/-- Strict positivity of `Papers.arxiv_2211_02844.rightDensity` for `0 < β` and `0 < δ`. -/
theorem rightDensity_pos {r ℓ β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) :
    0 < rightDensity r ℓ β δ :=
  div_pos (kappaPlus_pos hβ hδ) (by linarith [kappaPlus_pos (r := r) (ℓ := ℓ) hβ hδ])

/-- Upper bound `rightDensity r ℓ β δ < 1` for `0 < β` and `0 < δ`. -/
theorem rightDensity_lt_one {r ℓ β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) :
    rightDensity r ℓ β δ < 1 :=
  (div_lt_one (by linarith [kappaPlus_pos (r := r) (ℓ := ℓ) hβ hδ])).mpr (by linarith)

/-- Left reconstructed fugacity satisfies `fugacity (leftDensity r ℓ α γ) = (κ_+(α, γ))⁻¹`. -/
theorem fugacity_leftDensity {r ℓ α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) :
    fugacity (leftDensity r ℓ α γ) = (kappaPlus r ℓ α γ)⁻¹ := by
  rw [fugacity_def, leftDensity_def]
  have hkp : 0 < kappaPlus r ℓ α γ := kappaPlus_pos hα hγ
  have hsub : 1 - 1 / (1 + kappaPlus r ℓ α γ) = kappaPlus r ℓ α γ / (1 + kappaPlus r ℓ α γ) := by
    field_simp; ring
  rw [hsub]
  field_simp

/-- Right reconstructed fugacity satisfies `fugacity (rightDensity r ℓ β δ) = kappaPlus r ℓ β δ`. -/
theorem fugacity_rightDensity {r ℓ β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) :
    fugacity (rightDensity r ℓ β δ) = kappaPlus r ℓ β δ := by
  rw [fugacity_def, rightDensity_def]
  have hkp : 0 < kappaPlus r ℓ β δ := kappaPlus_pos hβ hδ
  have hsub : 1 - kappaPlus r ℓ β δ / (1 + kappaPlus r ℓ β δ) = 1 / (1 + kappaPlus r ℓ β δ) := by
    field_simp; ring
  rw [hsub]
  field_simp

/-- Reconstruction of `α` from `(leftBarrier, leftDensity)`. -/
theorem alphaParam_leftBarrier_leftDensity {r ℓ α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) :
    alphaParam r (leftBarrier r ℓ α γ) (leftDensity r ℓ α γ) = α := by
  rw [alphaParam_def, leftBarrier_def, leftDensity_def]
  have hkp : 0 < kappaPlus r ℓ α γ := kappaPlus_pos hα hγ
  field_simp
  ring

/-- Reconstruction of `γ` from `(leftBarrier, leftDensity)`. -/
theorem gammaParam_leftBarrier_leftDensity {r ℓ α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) :
    gammaParam ℓ (leftBarrier r ℓ α γ) (leftDensity r ℓ α γ) = γ := by
  rw [gammaParam_def, leftBarrier_def, leftDensity_def]
  have hkp : 0 < kappaPlus r ℓ α γ := kappaPlus_pos hα hγ
  have hquad := kappaPlus_quadratic (r := r) (ℓ := ℓ) hα.ne' (by positivity) (y := γ)
  field_simp
  linear_combination hquad

/-- Reconstruction of `β` from `(rightBarrier, rightDensity)`. -/
theorem betaParam_rightBarrier_rightDensity {r ℓ β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) :
    betaParam r (rightBarrier r ℓ β δ) (rightDensity r ℓ β δ) = β := by
  rw [betaParam_def, rightBarrier_def, rightDensity_def]
  have hkp : 0 < kappaPlus r ℓ β δ := kappaPlus_pos hβ hδ
  field_simp
  ring

/-- Reconstruction of `δ` from `(rightBarrier, rightDensity)`. -/
theorem deltaParam_rightBarrier_rightDensity {r ℓ β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) :
    deltaParam ℓ (rightBarrier r ℓ β δ) (rightDensity r ℓ β δ) = δ := by
  rw [deltaParam_def, rightBarrier_def, rightDensity_def]
  have hkp : 0 < kappaPlus r ℓ β δ := kappaPlus_pos hβ hδ
  have hquad := kappaPlus_quadratic (r := r) (ℓ := ℓ) hβ.ne' (by positivity) (y := δ)
  field_simp
  linear_combination hquad

/-- Positivity `0 < r + leftBarrier r ℓ α γ` for `0 < α` and `0 < γ`. -/
theorem add_leftBarrier_pos_left {r ℓ α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) :
    0 < r + leftBarrier r ℓ α γ := by
  rw [leftBarrier_def]; nlinarith [kappaPlus_pos (r := r) (ℓ := ℓ) hα hγ]

/-- Positivity `0 < ℓ + leftBarrier r ℓ α γ` for `0 < α` and `0 < γ`. -/
theorem add_leftBarrier_pos_right {r ℓ α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) :
    0 < ℓ + leftBarrier r ℓ α γ := by
  have hγeq := gammaParam_leftBarrier_leftDensity (r := r) (ℓ := ℓ) hα hγ
  rw [gammaParam_def] at hγeq
  have hsub : 0 < 1 - leftDensity r ℓ α γ := sub_pos.mpr (leftDensity_lt_one hα hγ)
  nlinarith

/-- Positivity `0 < r + rightBarrier r ℓ β δ` for `0 < β` and `0 < δ`. -/
theorem add_rightBarrier_pos_left {r ℓ β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) :
    0 < r + rightBarrier r ℓ β δ := by
  rw [rightBarrier_def]; nlinarith [kappaPlus_pos (r := r) (ℓ := ℓ) hβ hδ]

/-- Positivity `0 < ℓ + rightBarrier r ℓ β δ` for `0 < β` and `0 < δ`. -/
theorem add_rightBarrier_pos_right {r ℓ β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) :
    0 < ℓ + rightBarrier r ℓ β δ := by
  have hδeq := deltaParam_rightBarrier_rightDensity (r := r) (ℓ := ℓ) hβ hδ
  rw [deltaParam_def] at hδeq
  have hpos : 0 < rightDensity r ℓ β δ := rightDensity_pos hβ hδ
  nlinarith

/-- Uniqueness of `(ρ_-, ω_-)` reconstructing `(α, γ)` with `0 < ρ_- < 1`. -/
theorem leftBoundaryParam_eq {r ℓ α γ ωm ρm : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hρ0 : 0 < ρm) (hρ1 : ρm < 1) (ha : alphaParam r ωm ρm = α)
    (hg : gammaParam ℓ ωm ρm = γ) :
    ρm = leftDensity r ℓ α γ ∧ ωm = leftBarrier r ℓ α γ := by
  rw [alphaParam_def] at ha; rw [gammaParam_def] at hg
  have hkpos : 0 < (1 - ρm) / ρm := div_pos (sub_pos.mpr hρ1) hρ0
  have hquad : α * ((1 - ρm) / ρm) ^ 2 - (γ - α + r - ℓ) * ((1 - ρm) / ρm) - γ = 0 := by
    rw [← ha, ← hg]; field_simp; ring
  have hkp := eq_kappaPlus_of_quadratic_of_pos hα hγ hkpos hquad
  refine ⟨?_, ?_⟩
  · rw [leftDensity_def, ← hkp]; field_simp; ring
  · rw [leftBarrier_def, ← hkp, ← ha]; field_simp; ring

/-- Uniqueness of `(ρ_+, ω_+)` reconstructing `(β, δ)` with `0 < ρ_+ < 1`. -/
theorem rightBoundaryParam_eq {r ℓ β δ ωp ρp : ℝ} (hβ : 0 < β) (hδ : 0 < δ)
    (hρ0 : 0 < ρp) (hρ1 : ρp < 1) (hb : betaParam r ωp ρp = β)
    (hd : deltaParam ℓ ωp ρp = δ) :
    ρp = rightDensity r ℓ β δ ∧ ωp = rightBarrier r ℓ β δ := by
  rw [betaParam_def] at hb; rw [deltaParam_def] at hd
  have hzpos : 0 < ρp / (1 - ρp) := div_pos hρ0 (sub_pos.mpr hρ1)
  have hquad : β * (ρp / (1 - ρp)) ^ 2 - (δ - β + r - ℓ) * (ρp / (1 - ρp)) - δ = 0 := by
    rw [← hb, ← hd]; field_simp; ring
  have hkp := eq_kappaPlus_of_quadratic_of_pos hβ hδ hzpos hquad
  refine ⟨?_, ?_⟩
  · rw [rightDensity_def, ← hkp]; field_simp; ring
  · rw [rightBarrier_def, ← hkp, ← hb]; field_simp; ring

/-- Existence and uniqueness of `(ρ_-, ω_-)` with `ρ_- ∈ (0, 1)` for any `0 < α, 0 < γ`. -/
theorem existsUnique_leftBoundaryParam {r ℓ α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) :
    ∃! p : ℝ × ℝ, (0 < p.1 ∧ p.1 < 1) ∧ alphaParam r p.2 p.1 = α ∧
      gammaParam ℓ p.2 p.1 = γ := by
  refine ⟨(leftDensity r ℓ α γ, leftBarrier r ℓ α γ),
    ⟨⟨leftDensity_pos hα hγ, leftDensity_lt_one hα hγ⟩,
      alphaParam_leftBarrier_leftDensity hα hγ, gammaParam_leftBarrier_leftDensity hα hγ⟩, ?_⟩
  rintro ⟨ρm, ωm⟩ ⟨⟨hρ0, hρ1⟩, ha, hg⟩
  obtain ⟨hρ, hω⟩ := leftBoundaryParam_eq hα hγ hρ0 hρ1 ha hg
  exact Prod.ext hρ hω

/-- Existence and uniqueness of `(ρ_+, ω_+)` with `ρ_+ ∈ (0, 1)` for any `0 < β, 0 < δ`. -/
theorem existsUnique_rightBoundaryParam {r ℓ β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) :
    ∃! p : ℝ × ℝ, (0 < p.1 ∧ p.1 < 1) ∧ betaParam r p.2 p.1 = β ∧
      deltaParam ℓ p.2 p.1 = δ := by
  refine ⟨(rightDensity r ℓ β δ, rightBarrier r ℓ β δ),
    ⟨⟨rightDensity_pos hβ hδ, rightDensity_lt_one hβ hδ⟩,
      betaParam_rightBarrier_rightDensity hβ hδ, deltaParam_rightBarrier_rightDensity hβ hδ⟩, ?_⟩
  rintro ⟨ρp, ωp⟩ ⟨⟨hρ0, hρ1⟩, hb, hd⟩
  obtain ⟨hρ, hω⟩ := rightBoundaryParam_eq hβ hδ hρ0 hρ1 hb hd
  exact Prod.ext hρ hω

end InverseBoundaryParam

/-! ### 5. Shock manifolds `ℬ_N`, `ℬ^M_N`, Appendix B identities, and errata -/

section ShockManifoldsAndAppendixB

/-- Boundary shock-stability manifold `ℬ_N` defined by `κ_+(α, γ) * κ_+(β, δ) = q ^ (2 * N)`. -/
def InManifoldB (N : ℕ) (r ℓ α β γ δ : ℝ) : Prop :=
  kappaPlus r ℓ α γ * kappaPlus r ℓ β δ = asepQ r ℓ ^ (2 * N)

/-- Unfolding equivalence for `Papers.arxiv_2211_02844.InManifoldB`. -/
@[simp, grind =]
lemma inManifoldB_iff (N : ℕ) (r ℓ α β γ δ : ℝ) :
    InManifoldB N r ℓ α β γ δ ↔ kappaPlus r ℓ α γ * kappaPlus r ℓ β δ = asepQ r ℓ ^ (2 * N) :=
  Iff.rfl

/-- Submanifold `ℬ^M_N ⊂ ℬ_N` defined by `κ_+(α, γ) * κ_+(β, δ) = q ^ (2 * N)` and
`κ_-(α, γ) * κ_-(β, δ) = q ^ (-(2 * M))`. -/
def InManifoldBM (M N : ℕ) (r ℓ α β γ δ : ℝ) : Prop :=
  InManifoldB N r ℓ α β γ δ ∧
    kappaMinus r ℓ α γ * kappaMinus r ℓ β δ = asepQ r ℓ ^ (-(2 * (M : ℤ)))

/-- Unfolding equivalence for `Papers.arxiv_2211_02844.InManifoldBM`. -/
@[simp, grind =]
lemma inManifoldBM_iff (M N : ℕ) (r ℓ α β γ δ : ℝ) :
    InManifoldBM M N r ℓ α β γ δ ↔
      InManifoldB N r ℓ α β γ δ ∧
        kappaMinus r ℓ α γ * kappaMinus r ℓ β δ = asepQ r ℓ ^ (-(2 * (M : ℤ))) :=
  Iff.rfl

/-- Inclusion `ℬ^M_N ⊂ ℬ_N`. -/
theorem inManifoldBM_to_inManifoldB {M N : ℕ} {r ℓ α β γ δ : ℝ}
    (h : InManifoldBM M N r ℓ α β γ δ) : InManifoldB N r ℓ α β γ δ :=
  h.1

/-- Closed form `κ_+(α, γ) = z_-⁻¹` in the left boundary parametrization. -/
theorem kappaPlus_alphaParam_gammaParam {r ℓ ωm ρm : ℝ}
    (hωr : 0 < r + ωm) (hωℓ : 0 < ℓ + ωm) (hρ0 : 0 < ρm) (hρ1 : ρm < 1) :
    kappaPlus r ℓ (alphaParam r ωm ρm) (gammaParam ℓ ωm ρm) = (fugacity ρm)⁻¹ := by
  have hα := alphaParam_pos hωr hρ0
  have hγ := gammaParam_pos hωℓ hρ1
  have hz : 0 < (fugacity ρm)⁻¹ := inv_pos.mpr (fugacity_pos hρ0 hρ1)
  refine (eq_kappaPlus_of_quadratic_of_pos hα hγ hz ?_).symm
  rw [alphaParam_def, gammaParam_def, fugacity_def]
  field_simp; ring

/-- Closed form `κ_-(α, γ) = -(ℓ + ω_-) / (r + ω_-)` in the left boundary parametrization. -/
theorem kappaMinus_alphaParam_gammaParam {r ℓ ωm ρm : ℝ}
    (hωr : 0 < r + ωm) (hωℓ : 0 < ℓ + ωm) (hρ0 : 0 < ρm) (hρ1 : ρm < 1) :
    kappaMinus r ℓ (alphaParam r ωm ρm) (gammaParam ℓ ωm ρm) = -((ℓ + ωm) / (r + ωm)) := by
  have hα := alphaParam_pos hωr hρ0
  have hγ := gammaParam_pos hωℓ hρ1
  have hprod := kappaPlus_mul_kappaMinus (r := r) (ℓ := ℓ) hα.ne' (by positivity)
    (y := gammaParam ℓ ωm ρm)
  rw [kappaPlus_alphaParam_gammaParam hωr hωℓ hρ0 hρ1] at hprod
  have hz : fugacity ρm ≠ 0 := (fugacity_pos hρ0 hρ1).ne'
  have hkm : kappaMinus r ℓ (alphaParam r ωm ρm) (gammaParam ℓ ωm ρm) =
      -(gammaParam ℓ ωm ρm / alphaParam r ωm ρm) * fugacity ρm := by
    calc
      kappaMinus r ℓ (alphaParam r ωm ρm) (gammaParam ℓ ωm ρm)
          = (fugacity ρm)⁻¹ * kappaMinus r ℓ (alphaParam r ωm ρm) (gammaParam ℓ ωm ρm) *
              fugacity ρm := by field_simp
      _ = -(gammaParam ℓ ωm ρm / alphaParam r ωm ρm) * fugacity ρm := by rw [hprod]; ring
  rw [hkm, alphaParam_def, gammaParam_def, fugacity_def]
  field_simp

/-- Closed form `κ_+(β, δ) = z_+` in the right boundary parametrization. -/
theorem kappaPlus_betaParam_deltaParam {r ℓ ωp ρp : ℝ}
    (hωr : 0 < r + ωp) (hωℓ : 0 < ℓ + ωp) (hρ0 : 0 < ρp) (hρ1 : ρp < 1) :
    kappaPlus r ℓ (betaParam r ωp ρp) (deltaParam ℓ ωp ρp) = fugacity ρp := by
  have hβ := betaParam_pos hωr hρ1
  have hδ := deltaParam_pos hωℓ hρ0
  have hz : 0 < fugacity ρp := fugacity_pos hρ0 hρ1
  refine (eq_kappaPlus_of_quadratic_of_pos hβ hδ hz ?_).symm
  rw [betaParam_def, deltaParam_def, fugacity_def]
  field_simp; ring

/-- Closed form `κ_-(β, δ) = -(ℓ + ω_+) / (r + ω_+)` in the right boundary parametrization. -/
theorem kappaMinus_betaParam_deltaParam {r ℓ ωp ρp : ℝ}
    (hωr : 0 < r + ωp) (hωℓ : 0 < ℓ + ωp) (hρ0 : 0 < ρp) (hρ1 : ρp < 1) :
    kappaMinus r ℓ (betaParam r ωp ρp) (deltaParam ℓ ωp ρp) = -((ℓ + ωp) / (r + ωp)) := by
  have hβ := betaParam_pos hωr hρ1
  have hδ := deltaParam_pos hωℓ hρ0
  have hprod := kappaPlus_mul_kappaMinus (r := r) (ℓ := ℓ) hβ.ne' (by positivity)
    (y := deltaParam ℓ ωp ρp)
  rw [kappaPlus_betaParam_deltaParam hωr hωℓ hρ0 hρ1] at hprod
  have hz : fugacity ρp ≠ 0 := (fugacity_pos hρ0 hρ1).ne'
  have hkm : kappaMinus r ℓ (betaParam r ωp ρp) (deltaParam ℓ ωp ρp) =
      -(deltaParam ℓ ωp ρp / betaParam r ωp ρp) * (fugacity ρp)⁻¹ := by
    calc
      kappaMinus r ℓ (betaParam r ωp ρp) (deltaParam ℓ ωp ρp)
          = (fugacity ρp * kappaMinus r ℓ (betaParam r ωp ρp) (deltaParam ℓ ωp ρp)) *
              (fugacity ρp)⁻¹ := by field_simp
      _ = -(deltaParam ℓ ωp ρp / betaParam r ωp ρp) * (fugacity ρp)⁻¹ := by rw [hprod]; ring
  rw [hkm, betaParam_def, deltaParam_def, fugacity_def]
  field_simp

/-- Left boundary stationarity equivalence
`κ_+(α, γ) = z_-⁻¹ ↔ (r - ℓ)ρ_-(1 - ρ_-) = α(1 - ρ_-) - γρ_-`. -/
theorem kappaPlus_eq_inv_fugacity_iff {r ℓ α γ ρm : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hρ0 : 0 < ρm) (hρ1 : ρm < 1) :
    kappaPlus r ℓ α γ = (fugacity ρm)⁻¹ ↔
      (r - ℓ) * ρm * (1 - ρm) = α * (1 - ρm) - γ * ρm := by
  have hkpos : 0 < (fugacity ρm)⁻¹ := inv_pos.mpr (fugacity_pos hρ0 hρ1)
  have hsub : 1 - ρm ≠ 0 := sub_ne_zero.mpr hρ1.ne'
  constructor
  · intro heq
    have hquad := kappaPlus_quadratic (r := r) (ℓ := ℓ) hα.ne' (by positivity) (y := γ)
    rw [heq, fugacity_def] at hquad
    have hclear : α * (1 - ρm) ^ 2 - (γ - α + r - ℓ) * ρm * (1 - ρm) - γ * ρm ^ 2 = 0 := by
      calc
        α * (1 - ρm) ^ 2 - (γ - α + r - ℓ) * ρm * (1 - ρm) - γ * ρm ^ 2
            = ρm ^ 2 * (α * (ρm / (1 - ρm))⁻¹ ^ 2 -
                (γ - α + r - ℓ) * (ρm / (1 - ρm))⁻¹ - γ) := by field_simp
        _ = 0 := by rw [hquad, mul_zero]
    linarith
  · intro heq
    refine (eq_kappaPlus_of_quadratic_of_pos hα hγ hkpos ?_).symm
    rw [fugacity_def]; field_simp; linear_combination -heq

/-- Right boundary stationarity equivalence
`κ_+(β, δ) = z_+ ↔ (r - ℓ)ρ_+(1 - ρ_+) = βρ_+ - δ(1 - ρ_+)`. -/
theorem kappaPlus_eq_fugacity_iff {r ℓ β δ ρp : ℝ}
    (hβ : 0 < β) (hδ : 0 < δ) (hρ0 : 0 < ρp) (hρ1 : ρp < 1) :
    kappaPlus r ℓ β δ = fugacity ρp ↔
      (r - ℓ) * ρp * (1 - ρp) = β * ρp - δ * (1 - ρp) := by
  have hzpos : 0 < fugacity ρp := fugacity_pos hρ0 hρ1
  have hsub : 1 - ρp ≠ 0 := sub_ne_zero.mpr hρ1.ne'
  constructor
  · intro heq
    have hquad := kappaPlus_quadratic (r := r) (ℓ := ℓ) hβ.ne' (by positivity) (y := δ)
    rw [heq, fugacity_def] at hquad
    have hclear : β * ρp ^ 2 - (δ - β + r - ℓ) * ρp * (1 - ρp) - δ * (1 - ρp) ^ 2 = 0 := by
      calc
        β * ρp ^ 2 - (δ - β + r - ℓ) * ρp * (1 - ρp) - δ * (1 - ρp) ^ 2
            = (1 - ρp) ^ 2 * (β * (ρp / (1 - ρp)) ^ 2 -
                (δ - β + r - ℓ) * (ρp / (1 - ρp)) - δ) := by field_simp
        _ = 0 := by rw [hquad, mul_zero]
    linarith
  · intro heq
    refine (eq_kappaPlus_of_quadratic_of_pos hβ hδ hzpos ?_).symm
    rw [fugacity_def]; field_simp; linear_combination -heq

/-- Manifold `ℬ_N` equivalence `z_+ / z_- = q ^ (2 * N)` in the `(ω_±, ρ_±)` parametrization. -/
theorem inManifoldB_param_iff {N : ℕ} {r ℓ ωm ωp ρm ρp : ℝ}
    (hωmr : 0 < r + ωm) (hωmℓ : 0 < ℓ + ωm) (hωpr : 0 < r + ωp) (hωpℓ : 0 < ℓ + ωp)
    (hρm0 : 0 < ρm) (hρm1 : ρm < 1) (hρp0 : 0 < ρp) (hρp1 : ρp < 1) :
    InManifoldB N r ℓ (alphaParam r ωm ρm) (betaParam r ωp ρp)
        (gammaParam ℓ ωm ρm) (deltaParam ℓ ωp ρp) ↔
      fugacity ρp / fugacity ρm = asepQ r ℓ ^ (2 * N) := by
  rw [inManifoldB_iff, kappaPlus_alphaParam_gammaParam hωmr hωmℓ hρm0 hρm1,
    kappaPlus_betaParam_deltaParam hωpr hωpℓ hρp0 hρp1, div_eq_inv_mul]

/-- Manifold `ℬ_N` equivalence via reconstructed densities for any `0 < α, β, γ, δ`. -/
theorem inManifoldB_iff_fugacity_div {N : ℕ} {r ℓ α β γ δ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) :
    InManifoldB N r ℓ α β γ δ ↔
      fugacity (rightDensity r ℓ β δ) / fugacity (leftDensity r ℓ α γ) = asepQ r ℓ ^ (2 * N) := by
  rw [inManifoldB_iff, fugacity_leftDensity hα hγ, fugacity_rightDensity hβ hδ,
    div_eq_mul_inv, inv_inv, mul_comm]

/-- Constraint `κ_-(α, γ) * κ_-(β, δ) = q ^ (-(2 * M))` recast in `(ω_±)` for `0 < r, 0 < ℓ`. -/
theorem kappaMinus_prod_param_iff {M : ℕ} {r ℓ ωm ωp ρm ρp : ℝ}
    (hr : 0 < r) (hℓ : 0 < ℓ)
    (hωmr : 0 < r + ωm) (hωmℓ : 0 < ℓ + ωm) (hωpr : 0 < r + ωp) (hωpℓ : 0 < ℓ + ωp)
    (hρm0 : 0 < ρm) (hρm1 : ρm < 1) (hρp0 : 0 < ρp) (hρp1 : ρp < 1) :
    kappaMinus r ℓ (alphaParam r ωm ρm) (gammaParam ℓ ωm ρm) *
        kappaMinus r ℓ (betaParam r ωp ρp) (deltaParam ℓ ωp ρp) =
      asepQ r ℓ ^ (-(2 * (M : ℤ))) ↔
        (r + ωm) * (r + ωp) / ((ℓ + ωm) * (ℓ + ωp)) = asepQ r ℓ ^ (2 * M) := by
  rw [kappaMinus_alphaParam_gammaParam hωmr hωmℓ hρm0 hρm1,
    kappaMinus_betaParam_deltaParam hωpr hωpℓ hρp0 hρp1]
  have hq : 0 < asepQ r ℓ := asepQ_pos hr hℓ
  have hpow : asepQ r ℓ ^ (-(2 * (M : ℤ))) = (asepQ r ℓ ^ (2 * M))⁻¹ := by
    rw [zpow_neg, inv_inj]; norm_cast
  rw [hpow, neg_mul_neg, div_mul_div_comm, ← inv_eq_iff_eq_inv, inv_div]

/-- Combined equivalence characterizing `InManifoldBM` in the `(ω_±, ρ_±)` parametrization. -/
theorem inManifoldBM_param_iff {M N : ℕ} {r ℓ ωm ωp ρm ρp : ℝ}
    (hr : 0 < r) (hℓ : 0 < ℓ)
    (hωmr : 0 < r + ωm) (hωmℓ : 0 < ℓ + ωm) (hωpr : 0 < r + ωp) (hωpℓ : 0 < ℓ + ωp)
    (hρm0 : 0 < ρm) (hρm1 : ρm < 1) (hρp0 : 0 < ρp) (hρp1 : ρp < 1) :
    InManifoldBM M N r ℓ (alphaParam r ωm ρm) (betaParam r ωp ρp)
        (gammaParam ℓ ωm ρm) (deltaParam ℓ ωp ρp) ↔
      fugacity ρp / fugacity ρm = asepQ r ℓ ^ (2 * N) ∧
        (r + ωm) * (r + ωp) / ((ℓ + ωm) * (ℓ + ωp)) = asepQ r ℓ ^ (2 * M) := by
  rw [inManifoldBM_iff, inManifoldB_param_iff hωmr hωmℓ hωpr hωpℓ hρm0 hρm1 hρp0 hρp1,
    kappaMinus_prod_param_iff hr hℓ hωmr hωmℓ hωpr hωpℓ hρm0 hρm1 hρp0 hρp1]

/-- Key structural property of `ℬ^1_N`: for `0 < r, 0 < ℓ` with `r ≠ ℓ` and positive boundary
rates, membership in `ℬ^1_N` forces `0 < ω_-` and `0 < ω_+`. -/
theorem barrier_pos_of_inManifoldBM_one_param {N : ℕ} {r ℓ ωm ωp ρm ρp : ℝ}
    (hr : 0 < r) (hℓ : 0 < ℓ) (hne : r ≠ ℓ)
    (hωmr : 0 < r + ωm) (hωmℓ : 0 < ℓ + ωm) (hωpr : 0 < r + ωp) (hωpℓ : 0 < ℓ + ωp)
    (hρm0 : 0 < ρm) (hρm1 : ρm < 1) (hρp0 : 0 < ρp) (hρp1 : ρp < 1)
    (hBM : InManifoldBM 1 N r ℓ (alphaParam r ωm ρm) (betaParam r ωp ρp)
      (gammaParam ℓ ωm ρm) (deltaParam ℓ ωp ρp)) :
    0 < ωm ∧ 0 < ωp := by
  have hcond := (inManifoldBM_param_iff hr hℓ hωmr hωmℓ hωpr hωpℓ hρm0 hρm1 hρp0 hρp1).mp hBM |>.2
  rw [mul_one, asepQ_sq hr.le hℓ.le] at hcond
  have hprod : ((r + ωm) / (ℓ + ωm)) * ((r + ωp) / (ℓ + ωp)) = r / ℓ := by
    rw [div_mul_div_comm, hcond]
  have hfm0 : 0 < (r + ωm) / (ℓ + ωm) := div_pos hωmr hωmℓ
  have hfp0 : 0 < (r + ωp) / (ℓ + ωp) := div_pos hωpr hωpℓ
  rcases hne.lt_or_gt with hrℓ | hℓr
  · have hfm1 : (r + ωm) / (ℓ + ωm) < 1 := (div_lt_one hωmℓ).mpr (by linarith)
    have hfp1 : (r + ωp) / (ℓ + ωp) < 1 := (div_lt_one hωpℓ).mpr (by linarith)
    have hfm_gt : r / ℓ < (r + ωm) / (ℓ + ωm) := by nlinarith
    have hfp_gt : r / ℓ < (r + ωp) / (ℓ + ωp) := by nlinarith
    rw [div_lt_div_iff₀ hℓ hωmℓ] at hfm_gt
    rw [div_lt_div_iff₀ hℓ hωpℓ] at hfp_gt
    exact ⟨by nlinarith, by nlinarith⟩
  · have hfm1 : 1 < (r + ωm) / (ℓ + ωm) := (one_lt_div hωmℓ).mpr (by linarith)
    have hfp1 : 1 < (r + ωp) / (ℓ + ωp) := (one_lt_div hωpℓ).mpr (by linarith)
    have hfm_lt : (r + ωm) / (ℓ + ωm) < r / ℓ := by nlinarith
    have hfp_lt : (r + ωp) / (ℓ + ωp) < r / ℓ := by nlinarith
    rw [div_lt_div_iff₀ hωmℓ hℓ] at hfm_lt
    rw [div_lt_div_iff₀ hωpℓ hℓ] at hfp_lt
    exact ⟨by nlinarith, by nlinarith⟩

/-- Reconstructed-barrier form of `barrier_pos_of_inManifoldBM_one_param`: `InManifoldBM 1 N`
forces `0 < leftBarrier` and `0 < rightBarrier`. -/
theorem barrier_pos_of_inManifoldBM_one {N : ℕ} {r ℓ α β γ δ : ℝ}
    (hr : 0 < r) (hℓ : 0 < ℓ) (hne : r ≠ ℓ)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hBM : InManifoldBM 1 N r ℓ α β γ δ) :
    0 < leftBarrier r ℓ α γ ∧ 0 < rightBarrier r ℓ β δ := by
  have ha := alphaParam_leftBarrier_leftDensity (r := r) (ℓ := ℓ) hα hγ
  have hg := gammaParam_leftBarrier_leftDensity (r := r) (ℓ := ℓ) hα hγ
  have hb := betaParam_rightBarrier_rightDensity (r := r) (ℓ := ℓ) hβ hδ
  have hd := deltaParam_rightBarrier_rightDensity (r := r) (ℓ := ℓ) hβ hδ
  have hBM' : InManifoldBM 1 N r ℓ
      (alphaParam r (leftBarrier r ℓ α γ) (leftDensity r ℓ α γ))
      (betaParam r (rightBarrier r ℓ β δ) (rightDensity r ℓ β δ))
      (gammaParam ℓ (leftBarrier r ℓ α γ) (leftDensity r ℓ α γ))
      (deltaParam ℓ (rightBarrier r ℓ β δ) (rightDensity r ℓ β δ)) := by
    rw [ha, hg, hb, hd]; exact hBM
  exact barrier_pos_of_inManifoldBM_one_param hr hℓ hne
    (add_leftBarrier_pos_left hα hγ) (add_leftBarrier_pos_right hα hγ)
    (add_rightBarrier_pos_left hβ hδ) (add_rightBarrier_pos_right hβ hδ)
    (leftDensity_pos hα hγ) (leftDensity_lt_one hα hγ)
    (rightDensity_pos hβ hδ) (rightDensity_lt_one hβ hδ) hBM'

/-- Erratum 1 counterexample refuting `\label{bNshockcond5}` (`α * β / (γ * δ) = q ^ (2 * (N - M))`)
at `M = 1, N = 2, r = 4, ℓ = 1`. -/
theorem erratum_bNshockcond5_counterexample :
    ∃ (M N : ℕ) (r ℓ α β γ δ : ℝ),
      1 ≤ M ∧ M ≤ N ∧ 0 < r ∧ 0 < ℓ ∧ r ≠ ℓ ∧
        0 < α ∧ 0 < β ∧ 0 < γ ∧ 0 < δ ∧
        InManifoldBM M N r ℓ α β γ δ ∧
        α * β / (γ * δ) ≠ asepQ r ℓ ^ (2 * ((N : ℤ) - M)) := by
  have hq : asepQ 4 1 = 2 := by
    rw [asepQ_def, show (4 : ℝ) / 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq : Real.sqrt ((12 / 5 - 6 / 5 + 4 - 1 : ℝ) ^ 2 + 4 * (6 / 5) * (12 / 5)) = 27 / 5 := by
    rw [show (12 / 5 - 6 / 5 + 4 - 1 : ℝ) ^ 2 + 4 * (6 / 5) * (12 / 5) = (27 / 5) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  refine ⟨1, 2, 4, 1, 6 / 5, 6 / 5, 12 / 5, 12 / 5,
    le_rfl, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · have hkpl : kappaPlus 4 1 (6 / 5) (12 / 5) = 4 := by rw [kappaPlus_def, hsq]; norm_num
    have hkmn : kappaMinus 4 1 (6 / 5) (12 / 5) = -1 / 2 := by rw [kappaMinus_def, hsq]; norm_num
    rw [inManifoldBM_iff, inManifoldB_iff, hkpl, hkmn, hq]; norm_num
  · rw [hq]; norm_num

private lemma rateRatio_inv_eq_kappa_prod {r ℓ α β γ δ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) :
    (γ * δ) / (α * β) =
      (kappaPlus r ℓ α γ * kappaPlus r ℓ β δ) * (kappaMinus r ℓ α γ * kappaMinus r ℓ β δ) := by
  have h1 := kappaPlus_mul_kappaMinus (r := r) (ℓ := ℓ) hα.ne' (by positivity) (y := γ)
  have h2 := kappaPlus_mul_kappaMinus (r := r) (ℓ := ℓ) hβ.ne' (by positivity) (y := δ)
  calc
    (γ * δ) / (α * β) = (-γ / α) * (-δ / β) := by ring
    _ = (kappaPlus r ℓ α γ * kappaMinus r ℓ α γ) *
          (kappaPlus r ℓ β δ * kappaMinus r ℓ β δ) := by rw [h1, h2]
    _ = _ := by ring

/-- Repaired `\label{bNshockcond5}`: on `ℬ^M_N` with positive rates,
`α * β / (γ * δ) = q ^ (-(2 * (N - M)))`. -/
theorem alpha_mul_beta_div_gamma_mul_delta_of_inManifoldBM {M N : ℕ} {r ℓ α β γ δ : ℝ}
    (hr : 0 < r) (hℓ : 0 < ℓ) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hBM : InManifoldBM M N r ℓ α β γ δ) :
    α * β / (γ * δ) = asepQ r ℓ ^ (-(2 * ((N : ℤ) - M))) := by
  have hprod := rateRatio_inv_eq_kappa_prod (r := r) (ℓ := ℓ) hα hβ hγ hδ
  rw [hBM.1, hBM.2, ← zpow_natCast (asepQ r ℓ) (2 * N), ← zpow_add₀ (asepQ_ne_zero hr hℓ)] at hprod
  have hexp : ((2 * N : ℕ) : ℤ) + -(2 * (M : ℤ)) = 2 * ((N : ℤ) - M) := by push_cast; ring
  rw [hexp] at hprod
  rw [← inv_div, hprod, zpow_neg]

/-- Equivalence characterizing `InManifoldBM` via `InManifoldB` and the repaired ratio
`α * β / (γ * δ) = q ^ (-(2 * (N - M)))`. -/
theorem inManifoldBM_iff_inManifoldB_and_rateRatio {M N : ℕ} {r ℓ α β γ δ : ℝ}
    (hr : 0 < r) (hℓ : 0 < ℓ) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) :
    InManifoldBM M N r ℓ α β γ δ ↔
      InManifoldB N r ℓ α β γ δ ∧ α * β / (γ * δ) = asepQ r ℓ ^ (-(2 * ((N : ℤ) - M))) := by
  refine ⟨fun hBM ↦
    ⟨hBM.1, alpha_mul_beta_div_gamma_mul_delta_of_inManifoldBM hr hℓ hα hβ hγ hδ hBM⟩, ?_⟩
  rintro ⟨hB, hrat⟩
  refine ⟨hB, ?_⟩
  have hq := asepQ_ne_zero hr hℓ
  have hprod := (rateRatio_inv_eq_kappa_prod (r := r) (ℓ := ℓ) hα hβ hγ hδ).symm
  rw [show (γ * δ) / (α * β) = (α * β / (γ * δ))⁻¹ by field_simp, hrat, zpow_neg, inv_inv,
    (inManifoldB_iff N r ℓ α β γ δ).mp hB, ← zpow_natCast (asepQ r ℓ) (2 * N)] at hprod
  apply mul_left_cancel₀ (zpow_ne_zero ((2 * N : ℕ) : ℤ) hq)
  rw [hprod, ← zpow_add₀ hq]
  congr 1; push_cast; ring

/-- Joint non-vacuity witness for `InManifoldBM 1 1` with `q > 1` (`r = 4, ℓ = 1`, `α=β=γ=δ=2`). -/
theorem inManifoldBM_one_one_witness_lt :
    InManifoldBM 1 1 4 1 2 2 2 2 ∧
      leftDensity 4 1 2 2 < shockDensity1 2 2 ∧ shockDensity1 2 2 < rightDensity 4 1 2 2 := by
  have hq : asepQ 4 1 = 2 := by
    rw [asepQ_def, show (4 : ℝ) / 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq : Real.sqrt ((2 - 2 + 4 - 1 : ℝ) ^ 2 + 4 * 2 * 2) = 5 := by
    rw [show (2 - 2 + 4 - 1 : ℝ) ^ 2 + 4 * 2 * 2 = 5 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hkp : kappaPlus 4 1 2 2 = 2 := by rw [kappaPlus_def, hsq]; norm_num
  have hkm : kappaMinus 4 1 2 2 = -1 / 2 := by rw [kappaMinus_def, hsq]; norm_num
  have hBM : InManifoldBM 1 1 4 1 2 2 2 2 := by
    rw [inManifoldBM_iff, inManifoldB_iff, hkp, hkm, hq]; norm_num
  exact ⟨hBM, by norm_num [leftDensity_def, rightDensity_def, shockDensity1_def, hkp]⟩

/-- Joint non-vacuity witness for `InManifoldBM 1 1` with `q < 1` (`r = 1, ℓ = 4`, `α=β=γ=δ=2`). -/
theorem inManifoldBM_one_one_witness_gt :
    InManifoldBM 1 1 1 4 2 2 2 2 ∧
      rightDensity 1 4 2 2 < shockDensity1 2 2 ∧ shockDensity1 2 2 < leftDensity 1 4 2 2 := by
  have hq : asepQ 1 4 = 1 / 2 := by
    rw [asepQ_def, show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq : Real.sqrt ((2 - 2 + 1 - 4 : ℝ) ^ 2 + 4 * 2 * 2) = 5 := by
    rw [show (2 - 2 + 1 - 4 : ℝ) ^ 2 + 4 * 2 * 2 = 5 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hkp : kappaPlus 1 4 2 2 = 1 / 2 := by rw [kappaPlus_def, hsq]; norm_num
  have hkm : kappaMinus 1 4 2 2 = -2 := by rw [kappaMinus_def, hsq]; norm_num
  have hBM : InManifoldBM 1 1 1 4 2 2 2 2 := by
    rw [inManifoldBM_iff, inManifoldB_iff, hkp, hkm, hq]; norm_num
  exact ⟨hBM, by norm_num [leftDensity_def, rightDensity_def, shockDensity1_def, hkp]⟩

/-- Erratum 2 counterexample (`q > 1`): without `0 < ω_-` or `ℬ^1_1`, `q > 1`, `ρ_± ∈ (0, 1)`,
`α, β, γ, δ > 0`, `ω_± > -ℓ`, `ℬ_1`, and `z_1 = q^2 z_0` fail to imply `ρ_0 < ρ_1⋆ < ρ_1`. -/
theorem erratum_shockDensity_between_lt_counterexample :
    ∃ (r ℓ ωm ωp ρ0 ρ1 : ℝ),
      0 < r ∧ 0 < ℓ ∧ 1 < asepQ r ℓ ∧
        0 < ρ0 ∧ ρ0 < 1 ∧ 0 < ρ1 ∧ ρ1 < 1 ∧ -ℓ < ωm ∧ -ℓ < ωp ∧
        0 < alphaParam r ωm ρ0 ∧ 0 < gammaParam ℓ ωm ρ0 ∧
        0 < betaParam r ωp ρ1 ∧ 0 < deltaParam ℓ ωp ρ1 ∧
        InManifoldB 1 r ℓ (alphaParam r ωm ρ0) (betaParam r ωp ρ1)
          (gammaParam ℓ ωm ρ0) (deltaParam ℓ ωp ρ1) ∧
        fugacity ρ1 = asepQ r ℓ ^ 2 * fugacity ρ0 ∧
        ¬ (ρ0 < shockDensity1 (alphaParam r ωm ρ0) (gammaParam ℓ ωm ρ0) ∧
            shockDensity1 (alphaParam r ωm ρ0) (gammaParam ℓ ωm ρ0) < ρ1) := by
  refine ⟨4, 1, 0, 0, 1 / 5, 1 / 2, by norm_num, by norm_num,
    (one_lt_asepQ_iff (by norm_num)).mpr (by norm_num),
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num [alphaParam_def], by norm_num [gammaParam_def],
    by norm_num [betaParam_def], by norm_num [deltaParam_def], ?_, ?_, ?_⟩
  · rw [inManifoldB_param_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num), asepQ_sq (by norm_num) (by norm_num)]
    norm_num [fugacity_def]
  · rw [asepQ_sq (by norm_num) (by norm_num)]; norm_num [fugacity_def]
  · norm_num [shockDensity1_def, alphaParam_def, gammaParam_def]

/-- Erratum 2 counterexample (`q < 1`): without `0 < ω_-` or `ℬ^1_1`, `q < 1`, `ρ_± ∈ (0, 1)`,
`α, β, γ, δ > 0`, `ω_± > -r`, `ℬ_1`, and `z_1 = q^2 z_0` fail to imply `ρ_1 < ρ_1⋆ < ρ_0`. -/
theorem erratum_shockDensity_between_gt_counterexample :
    ∃ (r ℓ ωm ωp ρ0 ρ1 : ℝ),
      0 < r ∧ 0 < ℓ ∧ asepQ r ℓ < 1 ∧
        0 < ρ0 ∧ ρ0 < 1 ∧ 0 < ρ1 ∧ ρ1 < 1 ∧ -r < ωm ∧ -r < ωp ∧
        0 < alphaParam r ωm ρ0 ∧ 0 < gammaParam ℓ ωm ρ0 ∧
        0 < betaParam r ωp ρ1 ∧ 0 < deltaParam ℓ ωp ρ1 ∧
        InManifoldB 1 r ℓ (alphaParam r ωm ρ0) (betaParam r ωp ρ1)
          (gammaParam ℓ ωm ρ0) (deltaParam ℓ ωp ρ1) ∧
        fugacity ρ1 = asepQ r ℓ ^ 2 * fugacity ρ0 ∧
        ¬ (ρ1 < shockDensity1 (alphaParam r ωm ρ0) (gammaParam ℓ ωm ρ0) ∧
            shockDensity1 (alphaParam r ωm ρ0) (gammaParam ℓ ωm ρ0) < ρ0) := by
  refine ⟨1, 4, 0, 0, 4 / 5, 1 / 2, by norm_num, by norm_num,
    (asepQ_lt_one_iff (by norm_num)).mpr (by norm_num),
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num [alphaParam_def], by norm_num [gammaParam_def],
    by norm_num [betaParam_def], by norm_num [deltaParam_def], ?_, ?_, ?_⟩
  · rw [inManifoldB_param_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num), asepQ_sq (by norm_num) (by norm_num)]
    norm_num [fugacity_def]
  · rw [asepQ_sq (by norm_num) (by norm_num)]; norm_num [fugacity_def]
  · norm_num [shockDensity1_def, alphaParam_def, gammaParam_def]

private lemma fugacity_shockDensity1_param {r ℓ ωm ρ0 : ℝ}
    (hωℓ : 0 < ℓ + ωm) (hα : 0 < alphaParam r ωm ρ0) (hρ0 : 0 < ρ0) (hρ0' : ρ0 < 1) :
    fugacity (shockDensity1 (alphaParam r ωm ρ0) (gammaParam ℓ ωm ρ0)) =
      ((r + ωm) / (ℓ + ωm)) * fugacity ρ0 := by
  have hγ : 0 < gammaParam ℓ ωm ρ0 := gammaParam_pos hωℓ hρ0'
  rw [fugacity_shockDensity1 hγ.ne' (by linarith), alphaParam_def, gammaParam_def, fugacity_def]
  field_simp

/-- Repaired shock-density ordering (a) for `q > 1` (`0 < ℓ < r`) under `0 < ω_-`:
`ρ_0 < ρ_1⋆ < ρ_1`. -/
theorem shockDensity1_lt_between_of_lt {r ℓ ωm ρ0 ρ1 : ℝ}
    (hℓ : 0 < ℓ) (hℓr : ℓ < r) (hωm : 0 < ωm)
    (hρ0 : 0 < ρ0) (hρ0' : ρ0 < 1) (hρ1' : ρ1 < 1)
    (hz : fugacity ρ1 = asepQ r ℓ ^ 2 * fugacity ρ0) :
    ρ0 < shockDensity1 (alphaParam r ωm ρ0) (gammaParam ℓ ωm ρ0) ∧
      shockDensity1 (alphaParam r ωm ρ0) (gammaParam ℓ ωm ρ0) < ρ1 := by
  have hr : 0 < r := hℓ.trans hℓr
  have hωℓ : 0 < ℓ + ωm := by linarith
  have hα : 0 < alphaParam r ωm ρ0 := alphaParam_pos (by linarith) hρ0
  have hγ : 0 < gammaParam ℓ ωm ρ0 := gammaParam_pos hωℓ hρ0'
  have hs1 : shockDensity1 (alphaParam r ωm ρ0) (gammaParam ℓ ωm ρ0) < 1 :=
    shockDensity1_lt_one hα.le hγ
  have hz0 : 0 < fugacity ρ0 := fugacity_pos hρ0 hρ0'
  have hzs := fugacity_shockDensity1_param hωℓ hα hρ0 hρ0'
  have hz1 : fugacity ρ1 = (r / ℓ) * fugacity ρ0 := by rw [hz, asepQ_sq hr.le hℓ.le]
  have hratio1 : 1 < (r + ωm) / (ℓ + ωm) := (one_lt_div hωℓ).mpr (by linarith)
  have hratio2 : (r + ωm) / (ℓ + ωm) < r / ℓ := by rw [div_lt_div_iff₀ hωℓ hℓ]; nlinarith
  exact ⟨(fugacity_lt_fugacity_iff hρ0' hs1).mp (by rw [hzs]; nlinarith),
    (fugacity_lt_fugacity_iff hs1 hρ1').mp (by rw [hzs, hz1]; nlinarith)⟩

/-- Repaired shock-density ordering (a) for `q < 1` (`0 < r < ℓ`) under `0 < ω_-`:
`ρ_1 < ρ_1⋆ < ρ_0`. -/
theorem shockDensity1_lt_between_of_gt {r ℓ ωm ρ0 ρ1 : ℝ}
    (hr : 0 < r) (hrℓ : r < ℓ) (hωm : 0 < ωm)
    (hρ0 : 0 < ρ0) (hρ0' : ρ0 < 1) (hρ1' : ρ1 < 1)
    (hz : fugacity ρ1 = asepQ r ℓ ^ 2 * fugacity ρ0) :
    ρ1 < shockDensity1 (alphaParam r ωm ρ0) (gammaParam ℓ ωm ρ0) ∧
      shockDensity1 (alphaParam r ωm ρ0) (gammaParam ℓ ωm ρ0) < ρ0 := by
  have hℓ : 0 < ℓ := hr.trans hrℓ
  have hωℓ : 0 < ℓ + ωm := by linarith
  have hα : 0 < alphaParam r ωm ρ0 := alphaParam_pos (by linarith) hρ0
  have hγ : 0 < gammaParam ℓ ωm ρ0 := gammaParam_pos hωℓ hρ0'
  have hs1 : shockDensity1 (alphaParam r ωm ρ0) (gammaParam ℓ ωm ρ0) < 1 :=
    shockDensity1_lt_one hα.le hγ
  have hz0 : 0 < fugacity ρ0 := fugacity_pos hρ0 hρ0'
  have hzs := fugacity_shockDensity1_param hωℓ hα hρ0 hρ0'
  have hz1 : fugacity ρ1 = (r / ℓ) * fugacity ρ0 := by rw [hz, asepQ_sq hr.le hℓ.le]
  have hratio1 : r / ℓ < (r + ωm) / (ℓ + ωm) := by rw [div_lt_div_iff₀ hℓ hωℓ]; nlinarith
  have hratio2 : (r + ωm) / (ℓ + ωm) < 1 := (div_lt_one hωℓ).mpr (by linarith)
  exact ⟨(fugacity_lt_fugacity_iff hρ1' hs1).mp (by rw [hzs, hz1]; nlinarith),
    (fugacity_lt_fugacity_iff hs1 hρ0').mp (by rw [hzs]; nlinarith)⟩

private lemma fugacity_rightDensity_of_inManifoldB_one {r ℓ α β γ δ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hB : InManifoldB 1 r ℓ α β γ δ) :
    fugacity (rightDensity r ℓ β δ) = asepQ r ℓ ^ 2 * fugacity (leftDensity r ℓ α γ) := by
  have hdiv := (inManifoldB_iff_fugacity_div (N := 1) hα hβ hγ hδ).mp hB
  have hfz0 : fugacity (leftDensity r ℓ α γ) ≠ 0 :=
    (fugacity_pos (leftDensity_pos hα hγ) (leftDensity_lt_one hα hγ)).ne'
  rw [mul_one] at hdiv
  rw [← hdiv]
  field_simp

/-- Repaired shock-density ordering (b) for `q > 1` (`0 < ℓ < r`), unconditionally on `ℬ^1_1`:
`ρ_0 < ρ_1⋆ < ρ_1`. -/
theorem shockDensity1_between_of_inManifoldBM_one_lt {r ℓ α β γ δ : ℝ}
    (hℓ : 0 < ℓ) (hℓr : ℓ < r) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hBM : InManifoldBM 1 1 r ℓ α β γ δ) :
    leftDensity r ℓ α γ < shockDensity1 α γ ∧ shockDensity1 α γ < rightDensity r ℓ β δ := by
  have hωm := (barrier_pos_of_inManifoldBM_one (hℓ.trans hℓr) hℓ hℓr.ne' hα hβ hγ hδ hBM).1
  have hz := fugacity_rightDensity_of_inManifoldB_one hα hβ hγ hδ hBM.1
  have hord := shockDensity1_lt_between_of_lt hℓ hℓr hωm
    (leftDensity_pos hα hγ) (leftDensity_lt_one hα hγ) (rightDensity_lt_one hβ hδ) hz
  rw [alphaParam_leftBarrier_leftDensity hα hγ,
    gammaParam_leftBarrier_leftDensity hα hγ] at hord
  exact hord

/-- Repaired shock-density ordering (b) for `q < 1` (`0 < r < ℓ`), unconditionally on `ℬ^1_1`:
`ρ_1 < ρ_1⋆ < ρ_0`. -/
theorem shockDensity1_between_of_inManifoldBM_one_gt {r ℓ α β γ δ : ℝ}
    (hr : 0 < r) (hrℓ : r < ℓ) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hBM : InManifoldBM 1 1 r ℓ α β γ δ) :
    rightDensity r ℓ β δ < shockDensity1 α γ ∧ shockDensity1 α γ < leftDensity r ℓ α γ := by
  have hωm := (barrier_pos_of_inManifoldBM_one hr (hr.trans hrℓ) hrℓ.ne hα hβ hγ hδ hBM).1
  have hz := fugacity_rightDensity_of_inManifoldB_one hα hβ hγ hδ hBM.1
  have hord := shockDensity1_lt_between_of_gt hr hrℓ hωm
    (leftDensity_pos hα hγ) (leftDensity_lt_one hα hγ) (rightDensity_lt_one hβ hδ) hz
  rw [alphaParam_leftBarrier_leftDensity hα hγ,
    gammaParam_leftBarrier_leftDensity hα hγ] at hord
  exact hord

end ShockManifoldsAndAppendixB

/-! ### 6. Hyperbolic Nepomechie parametrization (Appendix A) -/

section HyperbolicParametrization

/-- Hyperbolic anisotropy parameter `θ = ln q`. -/
noncomputable def asepTheta (r ℓ : ℝ) : ℝ := Real.log (asepQ r ℓ)

/-- Definitional expansion of `Papers.arxiv_2211_02844.asepTheta`. -/
lemma asepTheta_def (r ℓ : ℝ) : asepTheta r ℓ = Real.log (asepQ r ℓ) := rfl

/-- Left creation rate in the hyperbolic Nepomechie parametrization. -/
noncomputable def alphaHyp (w θ φm ψm : ℝ) : ℝ :=
  (w / 2) * Real.sinh θ * Real.exp (φm - ψm) / (Real.sinh φm * Real.cosh ψm)

/-- Definitional expansion of `Papers.arxiv_2211_02844.alphaHyp`. -/
lemma alphaHyp_def (w θ φm ψm : ℝ) :
    alphaHyp w θ φm ψm =
      (w / 2) * Real.sinh θ * Real.exp (φm - ψm) / (Real.sinh φm * Real.cosh ψm) := rfl

/-- Left annihilation rate in the hyperbolic Nepomechie parametrization. -/
noncomputable def gammaHyp (w θ φm ψm : ℝ) : ℝ :=
  (w / 2) * Real.sinh θ * Real.exp (ψm - φm) / (Real.sinh φm * Real.cosh ψm)

/-- Definitional expansion of `Papers.arxiv_2211_02844.gammaHyp`. -/
lemma gammaHyp_def (w θ φm ψm : ℝ) :
    gammaHyp w θ φm ψm =
      (w / 2) * Real.sinh θ * Real.exp (ψm - φm) / (Real.sinh φm * Real.cosh ψm) := rfl

/-- Right annihilation rate in the hyperbolic Nepomechie parametrization. -/
noncomputable def betaHyp (w θ φp ψp : ℝ) : ℝ :=
  (w / 2) * Real.sinh θ * Real.exp (φp - ψp) / (Real.sinh φp * Real.cosh ψp)

/-- Definitional expansion of `Papers.arxiv_2211_02844.betaHyp`. -/
lemma betaHyp_def (w θ φp ψp : ℝ) :
    betaHyp w θ φp ψp =
      (w / 2) * Real.sinh θ * Real.exp (φp - ψp) / (Real.sinh φp * Real.cosh ψp) := rfl

/-- Right creation rate in the hyperbolic Nepomechie parametrization. -/
noncomputable def deltaHyp (w θ φp ψp : ℝ) : ℝ :=
  (w / 2) * Real.sinh θ * Real.exp (-φp + ψp) / (Real.sinh φp * Real.cosh ψp)

/-- Definitional expansion of `Papers.arxiv_2211_02844.deltaHyp`. -/
lemma deltaHyp_def (w θ φp ψp : ℝ) :
    deltaHyp w θ φp ψp =
      (w / 2) * Real.sinh θ * Real.exp (-φp + ψp) / (Real.sinh φp * Real.cosh ψp) := rfl

/-- Left boundary phase parameter `θ_- = ψ_- - φ_- + θ * L_-`. -/
noncomputable def thetaM (θ φm ψm : ℝ) (Lm : ℤ) : ℝ := ψm - φm + θ * Lm

/-- Definitional expansion of `Papers.arxiv_2211_02844.thetaM`. -/
lemma thetaM_def (θ φm ψm : ℝ) (Lm : ℤ) : thetaM θ φm ψm Lm = ψm - φm + θ * Lm := rfl

/-- Right boundary phase parameter `θ_+ = φ_+ - ψ_+ + θ * L_+`. -/
noncomputable def thetaP (θ φp ψp : ℝ) (Lp : ℤ) : ℝ := φp - ψp + θ * Lp

/-- Definitional expansion of `Papers.arxiv_2211_02844.thetaP`. -/
lemma thetaP_def (θ φp ψp : ℝ) (Lp : ℤ) : thetaP θ φp ψp Lp = φp - ψp + θ * Lp := rfl

/-- Exponential identity `exp (asepTheta r ℓ) = asepQ r ℓ` for `0 < r, 0 < ℓ`. -/
theorem exp_asepTheta {r ℓ : ℝ} (hr : 0 < r) (hℓ : 0 < ℓ) :
    Real.exp (asepTheta r ℓ) = asepQ r ℓ := Real.exp_log (asepQ_pos hr hℓ)

/-- Bulk rate difference `2 * asepW r ℓ * sinh (asepTheta r ℓ) = r - ℓ` for `0 < r, 0 < ℓ`. -/
theorem two_mul_asepW_mul_sinh_asepTheta {r ℓ : ℝ} (hr : 0 < r) (hℓ : 0 < ℓ) :
    2 * asepW r ℓ * Real.sinh (asepTheta r ℓ) = r - ℓ := by
  rw [asepTheta_def, Real.sinh_log (asepQ_pos hr hℓ)]
  have hmul : 2 * asepW r ℓ * ((asepQ r ℓ - (asepQ r ℓ)⁻¹) / 2) =
      asepW r ℓ * (asepQ r ℓ - (asepQ r ℓ)⁻¹) := by ring
  rw [hmul, asepW_mul_asepQ_sub_inv hr hℓ]

/-- Positivity characterization `0 < alphaHyp w θ φ ψ ↔ 0 < sinh θ / sinh φ` for `0 < w`. -/
theorem alphaHyp_pos_iff {w θ φ ψ : ℝ} (hw : 0 < w) :
    0 < alphaHyp w θ φ ψ ↔ 0 < Real.sinh θ / Real.sinh φ := by
  rw [alphaHyp_def,
    show (w / 2) * Real.sinh θ * Real.exp (φ - ψ) / (Real.sinh φ * Real.cosh ψ) =
      (Real.sinh θ / Real.sinh φ) * ((w / 2) * Real.exp (φ - ψ) / Real.cosh ψ) by ring]
  exact mul_pos_iff_of_pos_right
    (div_pos (mul_pos (by positivity) (Real.exp_pos _)) (Real.cosh_pos _))

/-- Gamma positivity matches alpha positivity in the hyperbolic parametrization. -/
theorem gammaHyp_pos_iff_alphaHyp_pos {w θ φ ψ : ℝ} :
    0 < gammaHyp w θ φ ψ ↔ 0 < alphaHyp w θ φ ψ := by
  rw [gammaHyp_def, alphaHyp_def,
    show (w / 2) * Real.sinh θ * Real.exp (ψ - φ) / (Real.sinh φ * Real.cosh ψ) =
      ((w / 2) * Real.sinh θ / (Real.sinh φ * Real.cosh ψ)) * Real.exp (ψ - φ) by ring,
    show (w / 2) * Real.sinh θ * Real.exp (φ - ψ) / (Real.sinh φ * Real.cosh ψ) =
      ((w / 2) * Real.sinh θ / (Real.sinh φ * Real.cosh ψ)) * Real.exp (φ - ψ) by ring,
    mul_pos_iff_of_pos_right (Real.exp_pos _), mul_pos_iff_of_pos_right (Real.exp_pos _)]

/-- Identification `betaHyp w θ φ ψ = alphaHyp w θ φ ψ`. -/
theorem betaHyp_eq_alphaHyp (w θ φ ψ : ℝ) : betaHyp w θ φ ψ = alphaHyp w θ φ ψ := rfl

/-- Identification `deltaHyp w θ φ ψ = gammaHyp w θ φ ψ`. -/
theorem deltaHyp_eq_gammaHyp (w θ φ ψ : ℝ) : deltaHyp w θ φ ψ = gammaHyp w θ φ ψ := by
  rw [deltaHyp_def, gammaHyp_def, neg_add_eq_sub]

private lemma kappaPlus_hyp_core {r ℓ φ ψ : ℝ} (hr : 0 < r) (hℓ : 0 < ℓ)
    (hα : 0 < alphaHyp (asepW r ℓ) (asepTheta r ℓ) φ ψ) :
    kappaPlus r ℓ (alphaHyp (asepW r ℓ) (asepTheta r ℓ) φ ψ)
        (gammaHyp (asepW r ℓ) (asepTheta r ℓ) φ ψ) = Real.exp (2 * ψ) := by
  have hw := asepW_pos hr hℓ
  have hγ := gammaHyp_pos_iff_alphaHyp_pos.mpr hα
  have hdiv : Real.sinh (asepTheta r ℓ) / Real.sinh φ ≠ 0 := ((alphaHyp_pos_iff hw).mp hα).ne'
  have hshφ : Real.sinh φ ≠ 0 := fun h0 ↦ hdiv (by simp [h0])
  have hcosh : Real.cosh ψ ≠ 0 := (Real.cosh_pos ψ).ne'
  have hdiff := two_mul_asepW_mul_sinh_asepTheta hr hℓ
  set w := asepW r ℓ
  set θ := asepTheta r ℓ
  refine (eq_kappaPlus_of_quadratic_of_pos hα hγ (Real.exp_pos _) ?_).symm
  rw [alphaHyp_def, gammaHyp_def]
  have hsh_sub : Real.sinh (ψ - φ) = (Real.exp (ψ - φ) - Real.exp (φ - ψ)) / 2 := by
    rw [Real.sinh_eq, neg_sub]
  have hsh_add : Real.sinh (φ + ψ) = (Real.exp (φ + ψ) - Real.exp (-(φ + ψ))) / 2 :=
    Real.sinh_eq _
  have hsinh_id : Real.sinh (ψ - φ) + 2 * Real.sinh φ * Real.cosh ψ = Real.sinh (φ + ψ) := by
    rw [Real.sinh_sub, Real.sinh_add]; ring
  field_simp
  have h1 : Real.exp (φ - ψ) * Real.exp (2 * ψ) ^ 2 = Real.exp (2 * ψ) * Real.exp (φ + ψ) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have h4 : Real.exp (ψ - φ) = Real.exp (2 * ψ) * Real.exp (-(φ + ψ)) := by
    rw [← Real.exp_add]; congr 1; ring
  linear_combination
    w * Real.sinh θ * h1 - w * Real.sinh θ * h4 +
    2 * Real.exp (2 * ψ) * Real.sinh φ * Real.cosh ψ * hdiff -
    2 * w * Real.sinh θ * Real.exp (2 * ψ) * (hsh_add - hsh_sub + hsinh_id)

private lemma kappaMinus_hyp_core {r ℓ φ ψ : ℝ} (hr : 0 < r) (hℓ : 0 < ℓ)
    (hα : 0 < alphaHyp (asepW r ℓ) (asepTheta r ℓ) φ ψ) :
    kappaMinus r ℓ (alphaHyp (asepW r ℓ) (asepTheta r ℓ) φ ψ)
        (gammaHyp (asepW r ℓ) (asepTheta r ℓ) φ ψ) = -Real.exp (-2 * φ) := by
  have hw := asepW_pos hr hℓ
  have hγ := gammaHyp_pos_iff_alphaHyp_pos.mpr hα
  have hd : 0 ≤ (gammaHyp (asepW r ℓ) (asepTheta r ℓ) φ ψ -
        alphaHyp (asepW r ℓ) (asepTheta r ℓ) φ ψ + r - ℓ) ^ 2 +
      4 * alphaHyp (asepW r ℓ) (asepTheta r ℓ) φ ψ *
        gammaHyp (asepW r ℓ) (asepTheta r ℓ) φ ψ :=
    add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hα.le) hγ.le)
  have hprod := kappaPlus_mul_kappaMinus (r := r) (ℓ := ℓ) hα.ne' hd
    (y := gammaHyp (asepW r ℓ) (asepTheta r ℓ) φ ψ)
  rw [kappaPlus_hyp_core hr hℓ hα] at hprod
  have hdiv : Real.sinh (asepTheta r ℓ) / Real.sinh φ ≠ 0 := ((alphaHyp_pos_iff hw).mp hα).ne'
  have hshφ : Real.sinh φ ≠ 0 := fun h0 ↦ hdiv (by simp [h0])
  have hshθ : Real.sinh (asepTheta r ℓ) ≠ 0 := fun h0 ↦ hdiv (by simp [h0])
  have hcosh : Real.cosh ψ ≠ 0 := (Real.cosh_pos ψ).ne'
  have hrat : gammaHyp (asepW r ℓ) (asepTheta r ℓ) φ ψ /
      alphaHyp (asepW r ℓ) (asepTheta r ℓ) φ ψ = Real.exp (2 * (ψ - φ)) := by
    rw [gammaHyp_def, alphaHyp_def]; field_simp; rw [← Real.exp_add]; congr 1; ring
  have hexp : Real.exp (2 * ψ) ≠ 0 := (Real.exp_pos _).ne'
  have hkm : kappaMinus r ℓ (alphaHyp (asepW r ℓ) (asepTheta r ℓ) φ ψ)
      (gammaHyp (asepW r ℓ) (asepTheta r ℓ) φ ψ) =
      -(gammaHyp (asepW r ℓ) (asepTheta r ℓ) φ ψ /
        alphaHyp (asepW r ℓ) (asepTheta r ℓ) φ ψ) * Real.exp (-2 * ψ) := by
    calc
      _ = (Real.exp (2 * ψ) * kappaMinus r ℓ (alphaHyp (asepW r ℓ) (asepTheta r ℓ) φ ψ)
              (gammaHyp (asepW r ℓ) (asepTheta r ℓ) φ ψ)) * Real.exp (-2 * ψ) := by
            rw [mul_assoc, mul_comm (kappaMinus _ _ _ _), ← mul_assoc, ← Real.exp_add]; simp
      _ = -(gammaHyp (asepW r ℓ) (asepTheta r ℓ) φ ψ /
            alphaHyp (asepW r ℓ) (asepTheta r ℓ) φ ψ) * Real.exp (-2 * ψ) := by rw [hprod]; ring
  rw [hkm, hrat, neg_mul, ← Real.exp_add]
  congr 2; ring

/-- Left boundary `κ_+` formula in the hyperbolic Nepomechie parametrization. -/
theorem kappaPlus_hyp_left {r ℓ φm ψm : ℝ} {Lm : ℤ} (hr : 0 < r) (hℓ : 0 < ℓ)
    (hα : 0 < alphaHyp (asepW r ℓ) (asepTheta r ℓ) φm ψm) :
    kappaPlus r ℓ (alphaHyp (asepW r ℓ) (asepTheta r ℓ) φm ψm)
        (gammaHyp (asepW r ℓ) (asepTheta r ℓ) φm ψm) =
      Real.exp (φm + ψm - asepTheta r ℓ * Lm + thetaM (asepTheta r ℓ) φm ψm Lm) := by
  rw [kappaPlus_hyp_core hr hℓ hα, thetaM_def]; congr 1; ring

/-- Left boundary `κ_-` formula `-exp (-2 * φ_-)` in the hyperbolic parametrization. -/
theorem kappaMinus_hyp_left {r ℓ φm ψm : ℝ} (hr : 0 < r) (hℓ : 0 < ℓ)
    (hα : 0 < alphaHyp (asepW r ℓ) (asepTheta r ℓ) φm ψm) :
    kappaMinus r ℓ (alphaHyp (asepW r ℓ) (asepTheta r ℓ) φm ψm)
        (gammaHyp (asepW r ℓ) (asepTheta r ℓ) φm ψm) = -Real.exp (-2 * φm) :=
  kappaMinus_hyp_core hr hℓ hα

/-- Right boundary `κ_+` formula in the hyperbolic Nepomechie parametrization. -/
theorem kappaPlus_hyp_right {r ℓ φp ψp : ℝ} {Lp : ℤ} (hr : 0 < r) (hℓ : 0 < ℓ)
    (hβ : 0 < betaHyp (asepW r ℓ) (asepTheta r ℓ) φp ψp) :
    kappaPlus r ℓ (betaHyp (asepW r ℓ) (asepTheta r ℓ) φp ψp)
        (deltaHyp (asepW r ℓ) (asepTheta r ℓ) φp ψp) =
      Real.exp (φp + ψp - thetaP (asepTheta r ℓ) φp ψp Lp + asepTheta r ℓ * Lp) := by
  rw [betaHyp_eq_alphaHyp] at hβ ⊢
  rw [deltaHyp_eq_gammaHyp, kappaPlus_hyp_core hr hℓ hβ, thetaP_def]; congr 1; ring

/-- Right boundary `κ_-` formula `-exp (-2 * φ_+)` in the hyperbolic parametrization. -/
theorem kappaMinus_hyp_right {r ℓ φp ψp : ℝ} (hr : 0 < r) (hℓ : 0 < ℓ)
    (hβ : 0 < betaHyp (asepW r ℓ) (asepTheta r ℓ) φp ψp) :
    kappaMinus r ℓ (betaHyp (asepW r ℓ) (asepTheta r ℓ) φp ψp)
        (deltaHyp (asepW r ℓ) (asepTheta r ℓ) φp ψp) = -Real.exp (-2 * φp) := by
  rw [betaHyp_eq_alphaHyp] at hβ ⊢
  rw [deltaHyp_eq_gammaHyp]
  exact kappaMinus_hyp_core hr hℓ hβ

/-- Nepomechie integrability equivalence for `ℬ_N`:
`InManifoldB N ↔ φ_- + ψ_- + φ_+ + ψ_+ = θ_+ - θ_- + (2 * N - L + 1) * θ`
for `L = L_+ - L_- + 1`. -/
theorem inManifoldB_hyp_iff {N : ℕ} {Lm Lp L : ℤ} {r ℓ φm ψm φp ψp : ℝ}
    (hr : 0 < r) (hℓ : 0 < ℓ) (hL : L = Lp - Lm + 1)
    (hα : 0 < alphaHyp (asepW r ℓ) (asepTheta r ℓ) φm ψm)
    (hβ : 0 < betaHyp (asepW r ℓ) (asepTheta r ℓ) φp ψp) :
    InManifoldB N r ℓ (alphaHyp (asepW r ℓ) (asepTheta r ℓ) φm ψm)
        (betaHyp (asepW r ℓ) (asepTheta r ℓ) φp ψp)
        (gammaHyp (asepW r ℓ) (asepTheta r ℓ) φm ψm)
        (deltaHyp (asepW r ℓ) (asepTheta r ℓ) φp ψp) ↔
      φm + ψm + φp + ψp =
        thetaP (asepTheta r ℓ) φp ψp Lp - thetaM (asepTheta r ℓ) φm ψm Lm +
          (2 * (N : ℝ) - L + 1) * asepTheta r ℓ := by
  rw [inManifoldB_iff, kappaPlus_hyp_left (Lm := Lm) hr hℓ hα,
    kappaPlus_hyp_right (Lp := Lp) hr hℓ hβ, ← exp_asepTheta hr hℓ, ← Real.exp_add,
    ← Real.exp_nat_mul, Real.exp_eq_exp, thetaM_def, thetaP_def]
  have hL' : (L : ℝ) = Lp - Lm + 1 := by exact_mod_cast hL
  rw [hL']
  push_cast
  constructor <;> intro h <;> linarith

/-- Boundary rate ratio `α * β / (γ * δ) = exp (2 * (φ_- + φ_+ - ψ_- - ψ_+))` in the hyperbolic
parametrization (correcting the `\psi_- - \psi_-` typo in the source). -/
theorem alphaHyp_mul_betaHyp_div_gammaHyp_mul_deltaHyp {r ℓ φm ψm φp ψp : ℝ}
    (hr : 0 < r) (hℓ : 0 < ℓ)
    (hα : 0 < alphaHyp (asepW r ℓ) (asepTheta r ℓ) φm ψm)
    (hβ : 0 < betaHyp (asepW r ℓ) (asepTheta r ℓ) φp ψp) :
    alphaHyp (asepW r ℓ) (asepTheta r ℓ) φm ψm *
        betaHyp (asepW r ℓ) (asepTheta r ℓ) φp ψp /
        (gammaHyp (asepW r ℓ) (asepTheta r ℓ) φm ψm *
          deltaHyp (asepW r ℓ) (asepTheta r ℓ) φp ψp) =
      Real.exp (2 * (φm + φp - ψm - ψp)) := by
  have hw := (asepW_pos hr hℓ).ne'
  have hdiv1 := ((alphaHyp_pos_iff (asepW_pos hr hℓ)).mp hα).ne'
  have hdiv2 := ((alphaHyp_pos_iff (asepW_pos hr hℓ)).mp hβ).ne'
  have hshθ : Real.sinh (asepTheta r ℓ) ≠ 0 := fun h0 ↦ hdiv1 (by simp [h0])
  have hshφm : Real.sinh φm ≠ 0 := fun h0 ↦ hdiv1 (by simp [h0])
  have hshφp : Real.sinh φp ≠ 0 := fun h0 ↦ hdiv2 (by simp [h0])
  have hcm := (Real.cosh_pos ψm).ne'
  have hcp := (Real.cosh_pos ψp).ne'
  rw [alphaHyp_def, betaHyp_def, gammaHyp_def, deltaHyp_def]
  field_simp
  simp only [← Real.exp_add]
  congr 1; ring

/-- Erratum 3 witness: literal typo `\exp (2 * (φ_- + φ_+ - ψ_- - ψ_-))` in Appendix A fails
whenever `ψ_- ≠ ψ_+`. -/
theorem erratum_hyp_typo_counterexample :
    ∃ (r ℓ φm ψm φp ψp : ℝ),
      0 < r ∧ 0 < ℓ ∧
        0 < alphaHyp (asepW r ℓ) (asepTheta r ℓ) φm ψm ∧
        0 < betaHyp (asepW r ℓ) (asepTheta r ℓ) φp ψp ∧
        alphaHyp (asepW r ℓ) (asepTheta r ℓ) φm ψm *
            betaHyp (asepW r ℓ) (asepTheta r ℓ) φp ψp /
            (gammaHyp (asepW r ℓ) (asepTheta r ℓ) φm ψm *
              deltaHyp (asepW r ℓ) (asepTheta r ℓ) φp ψp) ≠
          Real.exp (2 * (φm + φp - ψm - ψm)) := by
  have hθ : 0 < asepTheta 4 1 := by
    rw [asepTheta_def]
    exact Real.log_pos ((one_lt_asepQ_iff (by norm_num)).mpr (by norm_num))
  have hα : 0 < alphaHyp (asepW 4 1) (asepTheta 4 1) 1 0 := by
    rw [alphaHyp_pos_iff (asepW_pos (by norm_num) (by norm_num))]
    exact div_pos (sinh_pos_iff_real.mpr hθ) (sinh_pos_iff_real.mpr one_pos)
  have hβ : 0 < betaHyp (asepW 4 1) (asepTheta 4 1) 1 1 := by
    rw [betaHyp_eq_alphaHyp, alphaHyp_pos_iff (asepW_pos (by norm_num) (by norm_num))]
    exact div_pos (sinh_pos_iff_real.mpr hθ) (sinh_pos_iff_real.mpr one_pos)
  refine ⟨4, 1, 1, 0, 1, 1, by norm_num, by norm_num, hα, hβ, ?_⟩
  rw [alphaHyp_mul_betaHyp_div_gammaHyp_mul_deltaHyp (by norm_num) (by norm_num) hα hβ]
  intro heq
  rw [Real.exp_eq_exp] at heq
  linarith

/-- Equivalence between the hyperbolic rate-ratio equation and the linear phase relation
`θ_+ - θ_- + θ * (N - M - L + 1) = 0`. -/
theorem hyp_rateRatio_eq_exp_iff {M N : ℕ} {Lm Lp L : ℤ} {r ℓ φm ψm φp ψp : ℝ}
    (hr : 0 < r) (hℓ : 0 < ℓ) (hL : L = Lp - Lm + 1)
    (hα : 0 < alphaHyp (asepW r ℓ) (asepTheta r ℓ) φm ψm)
    (hβ : 0 < betaHyp (asepW r ℓ) (asepTheta r ℓ) φp ψp) :
    alphaHyp (asepW r ℓ) (asepTheta r ℓ) φm ψm *
        betaHyp (asepW r ℓ) (asepTheta r ℓ) φp ψp /
        (gammaHyp (asepW r ℓ) (asepTheta r ℓ) φm ψm *
          deltaHyp (asepW r ℓ) (asepTheta r ℓ) φp ψp) =
        Real.exp (-2 * asepTheta r ℓ * ((N : ℝ) - M)) ↔
      thetaP (asepTheta r ℓ) φp ψp Lp - thetaM (asepTheta r ℓ) φm ψm Lm +
        asepTheta r ℓ * ((N : ℝ) - M - L + 1) = 0 := by
  rw [alphaHyp_mul_betaHyp_div_gammaHyp_mul_deltaHyp hr hℓ hα hβ, Real.exp_eq_exp,
    thetaM_def, thetaP_def]
  have hL' : (L : ℝ) = Lp - Lm + 1 := by exact_mod_cast hL
  rw [hL']
  constructor <;> intro h <;> linarith

/-- Complete hyperbolic characterization of `InManifoldBM M N` via the Nepomechie integrability
condition and the linear phase relation `θ_+ - θ_- + θ * (N - M - L + 1) = 0`. -/
theorem inManifoldBM_hyp_iff {M N : ℕ} {Lm Lp L : ℤ} {r ℓ φm ψm φp ψp : ℝ}
    (hr : 0 < r) (hℓ : 0 < ℓ) (hL : L = Lp - Lm + 1)
    (hα : 0 < alphaHyp (asepW r ℓ) (asepTheta r ℓ) φm ψm)
    (hβ : 0 < betaHyp (asepW r ℓ) (asepTheta r ℓ) φp ψp) :
    InManifoldBM M N r ℓ (alphaHyp (asepW r ℓ) (asepTheta r ℓ) φm ψm)
        (betaHyp (asepW r ℓ) (asepTheta r ℓ) φp ψp)
        (gammaHyp (asepW r ℓ) (asepTheta r ℓ) φm ψm)
        (deltaHyp (asepW r ℓ) (asepTheta r ℓ) φp ψp) ↔
      φm + ψm + φp + ψp =
          thetaP (asepTheta r ℓ) φp ψp Lp - thetaM (asepTheta r ℓ) φm ψm Lm +
            (2 * (N : ℝ) - L + 1) * asepTheta r ℓ ∧
        thetaP (asepTheta r ℓ) φp ψp Lp - thetaM (asepTheta r ℓ) φm ψm Lm +
          asepTheta r ℓ * ((N : ℝ) - M - L + 1) = 0 := by
  have hγ := gammaHyp_pos_iff_alphaHyp_pos.mpr hα
  have hδ : 0 < deltaHyp (asepW r ℓ) (asepTheta r ℓ) φp ψp := by
    rw [deltaHyp_eq_gammaHyp, gammaHyp_pos_iff_alphaHyp_pos, ← betaHyp_eq_alphaHyp]; exact hβ
  rw [inManifoldBM_iff_inManifoldB_and_rateRatio hr hℓ hα hβ hγ hδ,
    inManifoldB_hyp_iff hr hℓ hL hα hβ, ← hyp_rateRatio_eq_exp_iff hr hℓ hL hα hβ]
  have hexp_zpow : ∀ (x : ℝ) (k : ℤ), Real.exp x ^ k = Real.exp (k * x) := by
    intro x k
    cases k with
    | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, ← Real.exp_nat_mul]; simp
    | negSucc n =>
      rw [zpow_negSucc, ← Real.exp_nat_mul, ← Real.exp_neg]
      congr 1; push_cast; ring
  have hpow : asepQ r ℓ ^ (-(2 * ((N : ℤ) - M))) =
      Real.exp (-2 * asepTheta r ℓ * ((N : ℝ) - M)) := by
    rw [← exp_asepTheta hr hℓ, hexp_zpow]
    congr 1; push_cast; ring
  rw [hpow]

end HyperbolicParametrization

end Papers.arxiv_2211_02844
