module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Ariel Caticha, "Entropic Dynamics and Quantum \"Measurement\"", arXiv:2208.02156 (v1),
   https://arxiv.org/abs/2208.02156. Original paper copyright (c) 2022 Ariel Caticha, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Papers.arxiv_2208_02156.MadelungSchrodinger
public import Papers.arxiv_2208_02156.VonNeumannMeasurement

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Bayesian Measurement Inference and Strong-Measurement Limit (`arXiv:2208.02156`, Appendix)

This module formalizes the Appendix of Ariel Caticha, *Entropic Dynamics and Quantum "Measurement"*
(`arXiv:2208.02156v1`, `main.tex:707–785`), deriving the quantum Born rule and Bayesian eigenvalue
inference from the Entropic Dynamics factorization $p(k \mid \mathcal{M}, \mathcal{P}) =
p(k \mid \mathcal{M}, \psi, \pi)$:

1. **Direct measurement of position (`Eqs. (32)–(33)`)**:
   `directMeasurementJointDensity` ($|\psi(x_i)|^2 |\langle s_k \mid \psi \rangle|^2$) and
   `integral_directMeasurementJointDensity` showing that marginalizing over $x_i \in \mathcal{X}$
   recovers $|\langle s_k \mid \psi \rangle|^2$.
2. **Indirect (von Neumann) measurement marginalization (`Eqs. (34)–(37)`)**:
   `indirectMeasurementJointDensity`
   ($\int d^{3N}x_i\,d^dX_i\,|\psi(x_i)\pi(X_i)|^2 |\langle s_k \mid \psi \rangle|^2 N_X^2
   e^{-\|X_f - \alpha_k \hat{u}\|^2/(2\sigma_\pi^2)}$), its exact evaluation
   `indirectMeasurementJointDensity_eq`, and pointer marginalization
   `integral_indirectMeasurementJointDensity` recovering $|\langle s_k \mid \psi \rangle|^2$.
3. **Bayesian posterior inference for eigenvalues (`Eqs. (35)–(36)` [manual tags])**:
   `bayesEigenvaluePosterior` ($p(\alpha_k \mid \mathcal{M}, \mathcal{P}, X_f)$),
   normalization-factor cancellation `bayesEigenvaluePosterior_eq_ratio_of_pos`, upper bound
   `bayesEigenvaluePosterior_le_one`, and unit sum normalization
   `tsum_bayesEigenvaluePosterior_eq_one`.
4. **Strong-measurement Bayesian concentration limit (`Eq. (37)` [manual tag])**:
   Explicit tail bound `one_add_tail_inv_le_bayesEigenvaluePosterior` and sharp limit
   `tendsto_bayesEigenvaluePosterior_nhdsGT_zero` proving
   $$\lim_{\sigma_\pi \to 0^+} p(\alpha_k \mid \mathcal{M}, \mathcal{P}, X_f) = 1$$
   whenever eigenvalues have spectral gap $\Delta > 0$ around $\alpha_k$, $\hat{u}$ is a unit
   pointer direction, and $X_f$ lies within $\Delta / 4$ of $\alpha_k \hat{u}$.

## Source correspondence

Corresponds to `main.tex`, Appendix (lines 707–785):
- Equations (32)–(33) (lines 716–725): `directMeasurementJointDensity`,
  `integral_directMeasurementJointDensity`.
- Equations (34)–(37) (lines 733–757): `indirectMeasurementJointDensity`,
  `indirectMeasurementJointDensity_eq`, `integral_indirectMeasurementJointDensity`.
- Equations (35)–(36) (manual tags, lines 766–775): `bayesEigenvaluePosterior`,
  `bayesEigenvaluePosterior_nonneg`, `bayesEigenvaluePosterior_eq_ratio_of_pos`,
  `bayesEigenvaluePosterior_le_one`, `tsum_bayesEigenvaluePosterior_eq_one`.
- Equation (37) (manual tag, lines 777–785): `one_add_tail_inv_le_bayesEigenvaluePosterior`,
  `tendsto_bayesEigenvaluePosterior_nhdsGT_zero`.

## Formalization notes

Equations `(34)`–`(37)` in the Appendix inherit the $d$-dimensional Gaussian normalization and
unit-vector shift conventions established in Section 4 (`VonNeumannMeasurement.lean`).
-/

public section

open MeasureTheory Filter Topology
open scoped InnerProductSpace Real

namespace Papers.arxiv_2208_02156

section DirectAndIndirectMarginalization

/-- Squared $L^2(\mathcal{X})$ norm identity for `ConfigL2Space N`. -/
private lemma norm_sq_configL2_eq_integral {N : ℕ} (ψ : ConfigL2Space N) :
    ‖ψ‖ ^ 2 = ∫ x, ‖ψ x‖ ^ 2 := by
  have h1 : (‖ψ‖ ^ 2 : ℂ) = ⟪ψ, ψ⟫_ℂ := by rw [inner_self_eq_norm_sq_to_K]; simp
  rw [L2.inner_def] at h1
  have hae : (fun x ↦ ⟪ψ x, ψ x⟫_ℂ) = fun x ↦ ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
    ext x; rw [inner_self_eq_norm_sq_to_K]; simp
  have hint_c : ∫ x, ((‖ψ x‖ ^ 2 : ℝ) : ℂ) = ((∫ x, ‖ψ x‖ ^ 2 : ℝ) : ℂ) := integral_ofReal
  rw [hae, hint_c, ← Complex.ofReal_pow] at h1
  exact Complex.ofReal_injective h1

/-- Joint ontic–outcome probability density for a direct position measurement (`Eq. (32)`,
`main.tex:717–719`):
$$p(\lambda_i \mid \mathcal{M}, \mathcal{P})\, p(k \mid \mathcal{M}, \mathcal{P}, \lambda_i) =
|\psi(x_i)|^2 |\langle s_k \mid \psi \rangle|^2.$$ -/
@[expose]
noncomputable def directMeasurementJointDensity {N : ℕ} (ψ s_k : ConfigL2Space N)
    (x_i : ConfigSpace N) : ℝ :=
  ‖ψ x_i‖ ^ 2 * ‖⟪s_k, ψ⟫_ℂ‖ ^ 2

/-- Definitional expansion of `directMeasurementJointDensity`. -/
lemma directMeasurementJointDensity_def {N : ℕ} (ψ s_k : ConfigL2Space N)
    (x_i : ConfigSpace N) :
    directMeasurementJointDensity ψ s_k x_i = ‖ψ x_i‖ ^ 2 * ‖⟪s_k, ψ⟫_ℂ‖ ^ 2 :=
  rfl

/-- Marginalization of direct position measurement over initial configuration $x_i \in \mathcal{X}$
recovers the Born probability $|\langle s_k \mid \psi \rangle|^2$ (`Eq. (33)`,
`main.tex:723–724`). -/
theorem integral_directMeasurementJointDensity {N : ℕ} {ψ : ConfigL2Space N}
    (hψ : QuantumInformation.IsNormalizedState ψ) (s_k : ConfigL2Space N) :
    ∫ x_i : ConfigSpace N, directMeasurementJointDensity ψ s_k x_i = ‖⟪s_k, ψ⟫_ℂ‖ ^ 2 := by
  rw [QuantumInformation.isNormalizedState_iff] at hψ
  simp_rw [directMeasurementJointDensity_def, integral_mul_const, ← norm_sq_configL2_eq_integral ψ]
  rw [hψ, one_pow, one_mul]

/-- Joint ontic–outcome probability density for an indirect (von Neumann) measurement (`Eq. (36)`,
`main.tex:746–748`):
$$p(\alpha_k, X_f \mid \mathcal{M}, \mathcal{P}) = \int d^{3N}x_i\,d^d X_i\,
|\psi(x_i)|^2 |\pi(X_i)|^2 |\langle s_k \mid \psi \rangle|^2 N_X^2
e^{-\|X_f - \alpha_k \hat{u}\|^2 / (2\sigma_\pi^2)}.$$ -/
@[expose]
noncomputable def indirectMeasurementJointDensity {N d : ℕ} (ψ : ConfigL2Space N)
    (phi : PointerL2 d) (c_k : ℂ) (α_k : ℝ) (u : PointerSpace d) (σ : ℝ)
    (X_f : PointerSpace d) : ℝ :=
  ∫ p : ConfigSpace N × PointerSpace d,
    ‖ψ p.1‖ ^ 2 * ‖phi p.2‖ ^ 2 *
      (‖c_k‖ ^ 2 * ((2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) *
        Real.exp (-(‖X_f - α_k • u‖ ^ 2 / (2 * σ ^ 2)))))

/-- Definitional expansion of `indirectMeasurementJointDensity`. -/
lemma indirectMeasurementJointDensity_def {N d : ℕ} (ψ : ConfigL2Space N)
    (phi : PointerL2 d) (c_k : ℂ) (α_k : ℝ) (u : PointerSpace d) (σ : ℝ)
    (X_f : PointerSpace d) :
    indirectMeasurementJointDensity ψ phi c_k α_k u σ X_f =
      ∫ p : ConfigSpace N × PointerSpace d,
        ‖ψ p.1‖ ^ 2 * ‖phi p.2‖ ^ 2 *
          (‖c_k‖ ^ 2 * ((2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) *
            Real.exp (-(‖X_f - α_k • u‖ ^ 2 / (2 * σ ^ 2))))) :=
  rfl

/-- Evaluation of `indirectMeasurementJointDensity` for normalized system and pointer states
(`Eq. (36)`, `main.tex:750–751`):
$$p(\alpha_k, X_f \mid \mathcal{M}, \mathcal{P}) =
|\langle s_k \mid \psi \rangle|^2 N_X^2 e^{-\|X_f - \alpha_k \hat{u}\|^2 / (2\sigma_\pi^2)}.$$ -/
theorem indirectMeasurementJointDensity_eq {N d : ℕ} {ψ : ConfigL2Space N}
    (hψ : QuantumInformation.IsNormalizedState ψ) {phi : PointerL2 d}
    (hphi : QuantumInformation.IsNormalizedState phi) (c_k : ℂ) (α_k : ℝ)
    (u : PointerSpace d) (σ : ℝ) (X_f : PointerSpace d) :
    indirectMeasurementJointDensity ψ phi c_k α_k u σ X_f =
      ‖c_k‖ ^ 2 * ((2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) *
        Real.exp (-(‖X_f - α_k • u‖ ^ 2 / (2 * σ ^ 2)))) := by
  rw [QuantumInformation.isNormalizedState_iff] at hψ hphi
  rw [indirectMeasurementJointDensity_def, integral_mul_const, Measure.volume_eq_prod,
    MeasureTheory.integral_prod_mul (f := fun x : ConfigSpace N ↦ ‖ψ x‖ ^ 2)
      (g := fun X : PointerSpace d ↦ ‖phi X‖ ^ 2),
    ← norm_sq_configL2_eq_integral ψ, ← norm_sq_pointerL2_eq_integral phi,
    hψ, hphi, one_pow, one_mul, one_mul]

/-- Marginalizing `indirectMeasurementJointDensity` over the final pointer position
$X_f \in \mathbb{R}^d$ recovers the quantum Born probability $|\langle s_k \mid \psi \rangle|^2$
(`Eq. (37)`, `main.tex:755`). -/
theorem integral_indirectMeasurementJointDensity {N d : ℕ} {ψ : ConfigL2Space N}
    (hψ : QuantumInformation.IsNormalizedState ψ) {phi : PointerL2 d}
    (hphi : QuantumInformation.IsNormalizedState phi) (c_k : ℂ) (α_k : ℝ)
    (u : PointerSpace d) {σ : ℝ} (hσ : 0 < σ) :
    ∫ X_f : PointerSpace d, indirectMeasurementJointDensity ψ phi c_k α_k u σ X_f =
      ‖c_k‖ ^ 2 := by
  simp_rw [indirectMeasurementJointDensity_eq hψ hphi]
  rw [integral_const_mul, integral_shiftedGaussianDensity_eq_one d hσ (α_k • u), mul_one]

end DirectAndIndirectMarginalization

section BayesianEigenvalueInference

/-- Bayesian posterior probability $p(\alpha_k \mid \mathcal{M}, \mathcal{P}, X_f)$ of inferring
eigenvalue $\alpha_k$ given observed final pointer position $X_f$ (`Eqs. (35)–(36)` [manual tags],
`main.tex:766–775`):
$$p(\alpha_k \mid \mathcal{M}, \mathcal{P}, X_f) =
\frac{|c_k|^2 N_X^2 e^{-\|X_f - \alpha_k \hat{u}\|^2 / (2\sigma_\pi^2)}}{
\sum_{k'} |c_{k'}|^2 N_X^2 e^{-\|X_f - \alpha_{k'} \hat{u}\|^2 / (2\sigma_\pi^2)}}.$$ -/
@[expose]
noncomputable def bayesEigenvaluePosterior {κ : Type*} (c : κ → ℂ) (α : κ → ℝ)
    {d : ℕ} (u : PointerSpace d) (σ : ℝ) (X_f : PointerSpace d) (k : κ) : ℝ :=
  (‖c k‖ ^ 2 * ((2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) *
      Real.exp (-(‖X_f - α k • u‖ ^ 2 / (2 * σ ^ 2))))) /
    vonNeumannPointerDensity c α u σ X_f

/-- Definitional expansion of `bayesEigenvaluePosterior`. -/
lemma bayesEigenvaluePosterior_def {κ : Type*} (c : κ → ℂ) (α : κ → ℝ)
    {d : ℕ} (u : PointerSpace d) (σ : ℝ) (X_f : PointerSpace d) (k : κ) :
    bayesEigenvaluePosterior c α u σ X_f k =
      (‖c k‖ ^ 2 * ((2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) *
          Real.exp (-(‖X_f - α k • u‖ ^ 2 / (2 * σ ^ 2))))) /
        vonNeumannPointerDensity c α u σ X_f :=
  rfl

/-- Nonnegativity of `bayesEigenvaluePosterior`. -/
lemma bayesEigenvaluePosterior_nonneg {κ : Type*} (c : κ → ℂ) (α : κ → ℝ)
    {d : ℕ} (u : PointerSpace d) (σ : ℝ) (X_f : PointerSpace d) (k : κ) :
    0 ≤ bayesEigenvaluePosterior c α u σ X_f k := by
  rw [bayesEigenvaluePosterior_def]
  exact div_nonneg (by positivity) (vonNeumannPointerDensity_nonneg c α u σ X_f)

/-- Cancellation of the common Gaussian prefactor $N_X^2 = (2\pi\sigma_\pi^2)^{-d/2} > 0$ in
`bayesEigenvaluePosterior` (`Eq. (36)` [manual tag], `main.tex:771–774`). -/
theorem bayesEigenvaluePosterior_eq_ratio_of_pos {κ : Type*} (c : κ → ℂ) (α : κ → ℝ)
    {d : ℕ} (u : PointerSpace d) {σ : ℝ} (hσ : 0 < σ) (X_f : PointerSpace d) (k : κ) :
    bayesEigenvaluePosterior c α u σ X_f k =
      (‖c k‖ ^ 2 * Real.exp (-(‖X_f - α k • u‖ ^ 2 / (2 * σ ^ 2)))) /
        ∑' j, ‖c j‖ ^ 2 * Real.exp (-(‖X_f - α j • u‖ ^ 2 / (2 * σ ^ 2))) := by
  let Nsq : ℝ := (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2)
  have hNsq : Nsq ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  rw [bayesEigenvaluePosterior_def, vonNeumannPointerDensity_def]
  have hnum : ‖c k‖ ^ 2 * (Nsq * Real.exp (-(‖X_f - α k • u‖ ^ 2 / (2 * σ ^ 2)))) =
      Nsq * (‖c k‖ ^ 2 * Real.exp (-(‖X_f - α k • u‖ ^ 2 / (2 * σ ^ 2)))) := by
    ring
  have hden : (∑' j, ‖c j‖ ^ 2 * (Nsq * Real.exp (-(‖X_f - α j • u‖ ^ 2 / (2 * σ ^ 2))))) =
      Nsq * ∑' j, ‖c j‖ ^ 2 * Real.exp (-(‖X_f - α j • u‖ ^ 2 / (2 * σ ^ 2))) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    ring
  rw [hnum, hden, mul_div_mul_left _ _ hNsq]

/-- Summability of the unnormalized Gaussian branch weights whenever $\sum_j |c_j|^2 < \infty$. -/
private lemma summable_branchWeight {κ : Type*} (c : κ → ℂ)
    (hc : Summable (fun j ↦ ‖c j‖ ^ 2)) (α : κ → ℝ) {d : ℕ} (u : PointerSpace d)
    (σ : ℝ) (X_f : PointerSpace d) :
    Summable (fun j ↦ ‖c j‖ ^ 2 * Real.exp (-(‖X_f - α j • u‖ ^ 2 / (2 * σ ^ 2)))) := by
  refine hc.of_nonneg_of_le (fun _ ↦ by positivity) fun j ↦ ?_
  calc ‖c j‖ ^ 2 * Real.exp (-(‖X_f - α j • u‖ ^ 2 / (2 * σ ^ 2)))
      ≤ ‖c j‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))) (sq_nonneg _)
    _ = ‖c j‖ ^ 2 := mul_one _

/-- Upper bound `bayesEigenvaluePosterior ≤ 1` whenever $\sum_j |c_j|^2 < \infty$. -/
theorem bayesEigenvaluePosterior_le_one {κ : Type*} (c : κ → ℂ)
    (hc : Summable (fun j ↦ ‖c j‖ ^ 2)) (α : κ → ℝ) {d : ℕ} (u : PointerSpace d)
    (σ : ℝ) (X_f : PointerSpace d) (k : κ) :
    bayesEigenvaluePosterior c α u σ X_f k ≤ 1 := by
  rw [bayesEigenvaluePosterior_def, vonNeumannPointerDensity_def]
  have hsum : Summable (fun j ↦ ‖c j‖ ^ 2 *
      ((2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) *
        Real.exp (-(‖X_f - α j • u‖ ^ 2 / (2 * σ ^ 2))))) := by
    have heq : (fun j ↦ ‖c j‖ ^ 2 * ((2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) *
          Real.exp (-(‖X_f - α j • u‖ ^ 2 / (2 * σ ^ 2))))) =
        fun j ↦ (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) *
          (‖c j‖ ^ 2 * Real.exp (-(‖X_f - α j • u‖ ^ 2 / (2 * σ ^ 2)))) := by
      ext j; ring
    rw [heq]
    exact (summable_branchWeight c hc α u σ X_f).mul_left _
  exact div_le_one_of_le₀
    (hsum.le_tsum k (fun _ _ ↦ by positivity))
    (tsum_nonneg fun _ ↦ by positivity)

/-- Normalization of the Bayesian eigenvalue posterior (`Eq. (36)` [manual tag]):
$$\sum_k p(\alpha_k \mid \mathcal{M}, \mathcal{P}, X_f) = 1$$
whenever the marginal pointer density at $X_f$ is nonzero. -/
theorem tsum_bayesEigenvaluePosterior_eq_one {κ : Type*} (c : κ → ℂ) (α : κ → ℝ)
    {d : ℕ} (u : PointerSpace d) (σ : ℝ) (X_f : PointerSpace d)
    (hden : vonNeumannPointerDensity c α u σ X_f ≠ 0) :
    ∑' k, bayesEigenvaluePosterior c α u σ X_f k = 1 := by
  simp_rw [bayesEigenvaluePosterior_def, tsum_div_const, ← vonNeumannPointerDensity_def,
    div_self hden]

/-- Quantitative strong-measurement lower bound (`Eq. (37)` [manual tag], `main.tex:777–785`):
if $|c_k| > 0$, $\hat{u}$ is a unit vector (`‖u‖ = 1`), all distinct eigenvalues $\alpha_j$
($j \ne k$) satisfy $|\alpha_j - \alpha_k| \ge \Delta > 0$, and $X_f$ lies within $\Delta / 4$ of
$\alpha_k \hat{u}$, then for every $\sigma > 0$,
$$\left(1 + \frac{\sum_j |c_j|^2}{|c_k|^2} e^{-\Delta^2 / (4\sigma^2)}\right)^{-1} \le
p(\alpha_k \mid \mathcal{M}, \mathcal{P}, X_f).$$ -/
theorem one_add_tail_inv_le_bayesEigenvaluePosterior {κ : Type*} (c : κ → ℂ)
    (hc : Summable (fun j ↦ ‖c j‖ ^ 2)) (α : κ → ℝ) (k : κ) (hk : c k ≠ 0)
    {d : ℕ} (u : PointerSpace d) (hu : ‖u‖ = 1) {Δ : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ j, j ≠ k → Δ ≤ |α j - α k|) (X_f : PointerSpace d)
    (hclose : ‖X_f - α k • u‖ ≤ Δ / 4) {σ : ℝ} (hσ : 0 < σ) :
    (1 + ((∑' j, ‖c j‖ ^ 2) / ‖c k‖ ^ 2) * Real.exp (-(Δ ^ 2 / (4 * σ ^ 2))))⁻¹ ≤
      bayesEigenvaluePosterior c α u σ X_f k := by
  classical
  have hck_pos : 0 < ‖c k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hk)
  let wk : ℝ := ‖c k‖ ^ 2 * Real.exp (-(‖X_f - α k • u‖ ^ 2 / (2 * σ ^ 2)))
  have hwk_pos : 0 < wk := mul_pos hck_pos (Real.exp_pos _)
  let ratio : κ → ℝ := fun j ↦ if j = k then 0 else
    (‖c j‖ ^ 2 / ‖c k‖ ^ 2) *
      Real.exp (-((‖X_f - α j • u‖ ^ 2 - ‖X_f - α k • u‖ ^ 2) / (2 * σ ^ 2)))
  have hratio_nonneg : ∀ j, 0 ≤ ratio j := fun j ↦ by
    by_cases hj : j = k
    · simp [ratio, hj]
    · simp only [ratio, hj, ↓reduceIte]; positivity
  have hratio_le : ∀ j, ratio j ≤
      (‖c j‖ ^ 2 / ‖c k‖ ^ 2) * Real.exp (-(Δ ^ 2 / (4 * σ ^ 2))) := fun j ↦ by
    by_cases hj : j = k
    · simp only [ratio, hj, ↓reduceIte]; positivity
    · simp only [ratio, hj, ↓reduceIte]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hdist_diff : 3 * Δ / 4 ≤ ‖X_f - α j • u‖ := by
        have htri : ‖(α j - α k) • u‖ ≤ ‖X_f - α j • u‖ + ‖X_f - α k • u‖ := by
          have heq : (α j - α k) • u = (X_f - α k • u) - (X_f - α j • u) := by
            rw [sub_smul]; abel
          rw [heq]
          exact (norm_sub_le _ _).trans (by rw [add_comm])
        have hnorm_diff : ‖(α j - α k) • u‖ = |α j - α k| := by
          rw [norm_smul, Real.norm_eq_abs, hu, mul_one]
        linarith [hgap j hj]
      have hsq_diff : Δ ^ 2 / 2 ≤ ‖X_f - α j • u‖ ^ 2 - ‖X_f - α k • u‖ ^ 2 := by
        nlinarith [norm_nonneg (X_f - α j • u), norm_nonneg (X_f - α k • u)]
      have hdiv_le : Δ ^ 2 / (4 * σ ^ 2) ≤
          (‖X_f - α j • u‖ ^ 2 - ‖X_f - α k • u‖ ^ 2) / (2 * σ ^ 2) := by
        have heq : Δ ^ 2 / (4 * σ ^ 2) = (Δ ^ 2 / 2) / (2 * σ ^ 2) := by ring
        rw [heq]
        exact div_le_div_of_nonneg_right hsq_diff (by positivity)
      linarith
  have hsum_ratio : Summable ratio :=
    ((hc.div_const (‖c k‖ ^ 2)).mul_right _).of_nonneg_of_le hratio_nonneg hratio_le
  have hsum_bound : ∑' j, ratio j ≤
      ((∑' j, ‖c j‖ ^ 2) / ‖c k‖ ^ 2) * Real.exp (-(Δ ^ 2 / (4 * σ ^ 2))) := by
    have h1 := hsum_ratio.tsum_le_tsum hratio_le ((hc.div_const (‖c k‖ ^ 2)).mul_right _)
    rwa [tsum_mul_right, tsum_div_const] at h1
  have hpost_eq : bayesEigenvaluePosterior c α u σ X_f k = (1 + ∑' j, ratio j)⁻¹ := by
    rw [bayesEigenvaluePosterior_eq_ratio_of_pos c α u hσ X_f k]
    have hsplit : (∑' j, ‖c j‖ ^ 2 * Real.exp (-(‖X_f - α j • u‖ ^ 2 / (2 * σ ^ 2)))) =
        wk * (1 + ∑' j, ratio j) := by
      have hkronecker := hasSum_ite_eq k (1 : ℝ)
      have hadd := hkronecker.summable.tsum_add hsum_ratio
      rw [hkronecker.tsum_eq] at hadd
      rw [← hadd, ← tsum_mul_left]
      refine tsum_congr fun j ↦ ?_
      by_cases hj : j = k
      · subst hj; simp [ratio, wk]
      · simp only [ratio, hj, ↓reduceIte, zero_add, wk]
        have hexp_sub : Real.exp (-(‖X_f - α j • u‖ ^ 2 / (2 * σ ^ 2))) =
            Real.exp (-(‖X_f - α k • u‖ ^ 2 / (2 * σ ^ 2))) *
              Real.exp (-((‖X_f - α j • u‖ ^ 2 - ‖X_f - α k • u‖ ^ 2) / (2 * σ ^ 2))) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [hexp_sub]
        field_simp [hk]
    change wk / (∑' j, ‖c j‖ ^ 2 * Real.exp (-(‖X_f - α j • u‖ ^ 2 / (2 * σ ^ 2)))) = _
    rw [hsplit, div_mul_cancel_left₀ hwk_pos.ne']
  rw [hpost_eq]
  have hratio_sum_nonneg : 0 ≤ ∑' j, ratio j := tsum_nonneg hratio_nonneg
  have hden_pos : 0 < 1 + ∑' j, ratio j := by linarith
  exact inv_anti₀ hden_pos (add_le_add_right hsum_bound 1)

/-- Strong-measurement Bayesian limit (`Eq. (37)` [manual tag], `main.tex:777–785`):
as the pointer resolution width $\sigma_\pi \to 0^+$, whenever $|c_k| > 0$, $\hat{u}$ is a unit
pointer vector, eigenvalues have positive spectral gap $\Delta > 0$ around $\alpha_k$, and
$X_f$ lies within $\Delta / 4$ of $\alpha_k \hat{u}$,
$$\lim_{\sigma_\pi \to 0^+} p(\alpha_k \mid \mathcal{M}, \mathcal{P}, X_f) = 1.$$ -/
theorem tendsto_bayesEigenvaluePosterior_nhdsGT_zero {κ : Type*} (c : κ → ℂ)
    (hc : Summable (fun j ↦ ‖c j‖ ^ 2)) (α : κ → ℝ) (k : κ) (hk : c k ≠ 0)
    {d : ℕ} (u : PointerSpace d) (hu : ‖u‖ = 1) {Δ : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ j, j ≠ k → Δ ≤ |α j - α k|) (X_f : PointerSpace d)
    (hclose : ‖X_f - α k • u‖ ≤ Δ / 4) :
    Tendsto (fun σ ↦ bayesEigenvaluePosterior c α u σ X_f k) (𝓝[>] 0) (𝓝 1) := by
  let C : ℝ := (∑' j, ‖c j‖ ^ 2) / ‖c k‖ ^ 2
  have hsq : Tendsto (fun σ : ℝ ↦ 4 * σ ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have ht : Tendsto (fun σ : ℝ ↦ 4 * σ ^ 2) (𝓝[>] 0) (𝓝 (4 * 0 ^ 2)) :=
        (continuous_const.mul (continuous_pow 2)).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
      simpa using ht
    · filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
      exact mul_pos (by norm_num) (sq_pos_of_pos hσ)
  have harg : Tendsto (fun σ : ℝ ↦ -(Δ ^ 2 / (4 * σ ^ 2))) (𝓝[>] 0) atBot := by
    have hmul : Tendsto (fun σ : ℝ ↦ Δ ^ 2 * (4 * σ ^ 2)⁻¹) (𝓝[>] 0) atTop :=
      (tendsto_inv_nhdsGT_zero.comp hsq).const_mul_atTop (sq_pos_of_pos hΔ)
    exact tendsto_neg_atTop_atBot.comp hmul
  have hexp : Tendsto (fun σ : ℝ ↦ Real.exp (-(Δ ^ 2 / (4 * σ ^ 2)))) (𝓝[>] 0) (𝓝 0) :=
    Real.tendsto_exp_atBot.comp harg
  have hlower : Tendsto (fun σ : ℝ ↦ (1 + C * Real.exp (-(Δ ^ 2 / (4 * σ ^ 2))))⁻¹)
      (𝓝[>] 0) (𝓝 1) := by
    have hden : Tendsto (fun σ : ℝ ↦ 1 + C * Real.exp (-(Δ ^ 2 / (4 * σ ^ 2))))
        (𝓝[>] 0) (𝓝 (1 + C * 0)) :=
      tendsto_const_nhds.add (hexp.const_mul C)
    have hinv := hden.inv₀ (by norm_num)
    simpa using hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
    exact one_add_tail_inv_le_bayesEigenvaluePosterior c hc α k hk u hu hΔ hgap X_f hclose hσ
  · exact Filter.Eventually.of_forall fun σ ↦
      bayesEigenvaluePosterior_le_one c hc α u σ X_f k

end BayesianEigenvalueInference

end Papers.arxiv_2208_02156
