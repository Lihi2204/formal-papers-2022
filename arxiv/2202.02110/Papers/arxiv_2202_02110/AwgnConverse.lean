module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Mross, Pin-Hsun Lin, Eduard A.
   Jorswieck, "New Inner and Outer Bounds for Gaussian Broadcast Channels with Heterogeneous
   Blocklength Constraints", arXiv:2202.02110 (v1), https://arxiv.org/abs/2202.02110. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_02110.InformationSpectrum

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Single-User AWGN Information Density Moments and Finite-Blocklength Converse (`\eqref{eq:m1_ub}`)

This module establishes the single-letter and $n$-block AWGN channel densities, the exact mean and
variance and uniform third centered moment bound of the base-2 AWGN modified information density,
orthogonal amplitude equalization on $\mathbb{R}^n$, the Berry–Esseen outage tail bound for
codewords under a sum power constraint (`spcSet n P`), and the single-user AWGN finite-blocklength
converse (`\eqref{eq:m1_ub}`) used in Theorem 1 of Marcel Mross, Pin-Hsun Lin, and Eduard A.
Jorswieck, *New Inner and Outer Bounds for Gaussian Broadcast Channels with Heterogeneous
Blocklength Constraints* (`arXiv:2202.02110v1`).

## Main declarations

- **Orthogonal amplitude equalization**: `exists_linearIsometryEquiv_const_coord`.
- **Single-letter AWGN densities & moments**: `awgnDensity`, `awgnRefDensity`,
  `awgnSingleInfoDensity`, `awgnSingleInfoDensity_eq`, `awgnSingleInfoDensity_mean`,
  `awgnSingleInfoDensity_variance`, `awgnSingleInfoDensity_third_moment_le`.
- **Block AWGN densities & outage/converse bounds**: `blockVolume`, `blockAwgnDensity`,
  `blockAwgnRefDensity`, `blockAwgnRefMeasure`, `p2pChannelKernel_awgn_eq_withDensity`,
  `blockAwgnRefMeasure_eq_withDensity`, `blockAwgn_infoDensity_eq_sum`,
  `awgn_spc_outage_lower_bound`, `singleUser_awgn_converse`.

## Source correspondence

`main.tex` (`arXiv:2202.02110v1`):
- Section 3.2 (`\eqref{eq:m1_ub}`, line 183) and Appendix B (,
  line 389): `singleUser_awgn_converse`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2202_02110

/-! ### Standard Gaussian moments via integration by parts -/

private lemma integrable_pow_stdGaussian (k : ℕ) :
    Integrable (fun z : ℝ ↦ z ^ k) (gaussianReal 0 1) := by
  by_cases hk : k = 0
  · subst hk; exact integrable_const 1
  · have hlp := (memLp_id_gaussianReal (μ := 0) (v := 1) (k : ℝ≥0)).integrable_norm_rpow
      (Nat.cast_ne_zero.mpr hk) (by simp)
    refine hlp.mono' (by fun_prop) (Eventually.of_forall fun z ↦ ?_)
    simp [Real.norm_eq_abs]

private lemma integrable_pow_mul_gaussianPDFReal (k : ℕ) :
    Integrable (fun z : ℝ ↦ z ^ k * gaussianPDFReal 0 1 z) volume := by
  have hint := integrable_pow_stdGaussian k
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff (measurable_gaussianPDF 0 1)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hint
  refine hint.congr (Eventually.of_forall fun z ↦ ?_)
  simp [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 z)]

private lemma hasDerivAt_gaussianPDFReal_std (z : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-z * gaussianPDFReal 0 1 z) z := by
  have hfun : gaussianPDFReal 0 1 =
      fun t : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) := by
    ext t; simp [gaussianPDFReal_def]
  rw [hfun]
  have hd1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-z) z := by
    have hp := ((hasDerivAt_pow 2 z).neg).div_const (2 : ℝ)
    convert hp using 1; ring
  have hd2 : HasDerivAt (fun t : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2))
      ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-z ^ 2 / 2) * -z)) z :=
    (Real.hasDerivAt_exp (-z ^ 2 / 2) |>.comp z hd1).const_mul ((Real.sqrt (2 * Real.pi))⁻¹)
  convert hd2 using 1; ring

private lemma integral_pow_succ_succ_stdGaussian (k : ℕ) :
    ∫ z : ℝ, z ^ (k + 2) ∂gaussianReal 0 1 =
      ((k + 1 : ℕ) : ℝ) * ∫ z : ℝ, z ^ k ∂gaussianReal 0 1 := by
  let f : ℝ → ℝ := fun z ↦ z ^ (k + 1) * gaussianPDFReal 0 1 z
  let f' : ℝ → ℝ := fun z ↦
    (((k + 1 : ℕ) : ℝ) * z ^ k - z ^ (k + 2)) * gaussianPDFReal 0 1 z
  have hderiv : ∀ z : ℝ, HasDerivAt f (f' z) z := by
    intro z
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * z ^ k) z := by
      simpa using hasDerivAt_pow (k + 1) z
    have h2 := h1.mul (hasDerivAt_gaussianPDFReal_std z)
    convert h2 using 1
    dsimp only [f']
    ring
  have hf : Integrable f volume := integrable_pow_mul_gaussianPDFReal (k + 1)
  have hf' : Integrable f' volume := by
    have heq : f' = fun z ↦ ((k + 1 : ℕ) : ℝ) * (z ^ k * gaussianPDFReal 0 1 z) -
        z ^ (k + 2) * gaussianPDFReal 0 1 z := by
      ext z; dsimp only [f']; ring
    rw [heq]
    exact ((integrable_pow_mul_gaussianPDFReal k).const_mul _).sub
      (integrable_pow_mul_gaussianPDFReal (k + 2))
  have hzero : ∫ z : ℝ, f' z = 0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable hderiv hf' hf
  have hvol_eq : ∀ m : ℕ, ∫ z : ℝ, z ^ m ∂gaussianReal 0 1 =
      ∫ z : ℝ, z ^ m * gaussianPDFReal 0 1 z := by
    intro m
    rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
      integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 1)
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    simp [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 z), smul_eq_mul,
      mul_comm]
  rw [hvol_eq (k + 2), hvol_eq k]
  have hsplit : ∫ z : ℝ, f' z =
      ((k + 1 : ℕ) : ℝ) * (∫ z : ℝ, z ^ k * gaussianPDFReal 0 1 z) -
        ∫ z : ℝ, z ^ (k + 2) * gaussianPDFReal 0 1 z := by
    have heq : f' = fun z ↦ ((k + 1 : ℕ) : ℝ) * (z ^ k * gaussianPDFReal 0 1 z) -
        z ^ (k + 2) * gaussianPDFReal 0 1 z := by
      ext z; dsimp only [f']; ring
    rw [heq, integral_sub ((integrable_pow_mul_gaussianPDFReal k).const_mul _)
      (integrable_pow_mul_gaussianPDFReal (k + 2)), integral_const_mul]
  linarith

private lemma integral_sq_stdGaussian : ∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1 = 1 := by
  have h := integral_pow_succ_succ_stdGaussian 0
  have huniv : (gaussianReal 0 1).real univ = 1 := by simp [measureReal_def]
  simp only [pow_zero, integral_const, huniv, one_smul, mul_one] at h
  simpa using h

private lemma integral_pow_four_stdGaussian : ∫ z : ℝ, z ^ 4 ∂gaussianReal 0 1 = 3 := by
  have h := integral_pow_succ_succ_stdGaussian 2
  rw [integral_sq_stdGaussian] at h
  norm_num at h
  exact h

private lemma integral_pow_six_stdGaussian : ∫ z : ℝ, z ^ 6 ∂gaussianReal 0 1 = 15 := by
  have h := integral_pow_succ_succ_stdGaussian 4
  rw [integral_pow_four_stdGaussian] at h
  norm_num at h
  exact h

private lemma integral_odd_pow_stdGaussian (k : ℕ) :
    ∫ z : ℝ, z ^ (2 * k + 1) ∂gaussianReal 0 1 = 0 := by
  have hmap : (gaussianReal 0 1).map (fun z : ℝ ↦ -z) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  have h1 : ∫ z : ℝ, (-z) ^ (2 * k + 1) ∂gaussianReal 0 1 =
      ∫ z : ℝ, z ^ (2 * k + 1) ∂gaussianReal 0 1 := by
    calc ∫ z : ℝ, (-z) ^ (2 * k + 1) ∂gaussianReal 0 1
        = ∫ z : ℝ, z ^ (2 * k + 1) ∂((gaussianReal 0 1).map (fun z : ℝ ↦ -z)) :=
          (integral_map measurable_neg.aemeasurable
            (measurable_id.pow_const _).aestronglyMeasurable).symm
      _ = ∫ z : ℝ, z ^ (2 * k + 1) ∂gaussianReal 0 1 := by rw [hmap]
  have h2 : ∫ z : ℝ, (-z) ^ (2 * k + 1) ∂gaussianReal 0 1 =
      -(∫ z : ℝ, z ^ (2 * k + 1) ∂gaussianReal 0 1) := by
    simp_rw [Odd.neg_pow ⟨k, rfl⟩, integral_neg]
  linarith

/-! ### Orthogonal amplitude equalization on `EuclideanSpace ℝ (Fin n)` -/

/-- Orthogonal amplitude equalization on `EuclideanSpace ℝ (Fin n)`: for `0 < n` and any
`x : EuclideanSpace ℝ (Fin n)`, there exists a linear isometry equivalence `O` mapping `x` to the
constant-amplitude vector `(‖x‖ / √n) • 1`, whose coordinates all have square `‖x‖ ^ 2 / n`. -/
theorem exists_linearIsometryEquiv_const_coord {n : ℕ} (hn : 0 < n)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∃ (O : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
      (u : EuclideanSpace ℝ (Fin n)),
      O x = u ∧ ∀ i : Fin n, u i ^ 2 = ‖x‖ ^ 2 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let ones : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))
  let u : EuclideanSpace ℝ (Fin n) := (‖x‖ / Real.sqrt n) • ones
  have hu_coord : ∀ i : Fin n, u i ^ 2 = ‖x‖ ^ 2 / (n : ℝ) := fun i ↦ by
    change ((‖x‖ / Real.sqrt n) * (1 : ℝ)) ^ 2 = ‖x‖ ^ 2 / (n : ℝ)
    rw [mul_one, div_pow, Real.sq_sqrt hn_pos.le]
  have hu_norm : ‖u‖ = ‖x‖ := by
    have hsq : ‖u‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp_rw [hu_coord]
      simp [mul_div_cancel₀ _ hn_pos.ne']
    nlinarith [norm_nonneg u, norm_nonneg x]
  by_cases hx0 : x = 0
  · subst hx0
    exact ⟨LinearIsometryEquiv.refl ℝ _, 0, rfl, fun i ↦ by simp⟩
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hu_pos : 0 < ‖u‖ := hu_norm ▸ hx_pos
    let e₁ : EuclideanSpace ℝ (Fin n) := (‖x‖⁻¹) • x
    let e₂ : EuclideanSpace ℝ (Fin n) := (‖u‖⁻¹) • u
    have he₁_norm : ‖e₁‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
    have he₂_norm : ‖e₂‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
    let i₀ : Fin n := ⟨0, hn⟩
    have horth₁ : Orthonormal ℝ (({i₀} : Set (Fin n)).domRestrict (fun _ : Fin n ↦ e₁)) := by
      rw [orthonormal_iff_ite]
      intro a b
      have ha : a.1 = i₀ := Set.mem_singleton_iff.mp a.2
      have hb : b.1 = i₀ := Set.mem_singleton_iff.mp b.2
      have hab : a = b := Subtype.ext (ha.trans hb.symm)
      subst hab
      simp [he₁_norm]
    have horth₂ : Orthonormal ℝ (({i₀} : Set (Fin n)).domRestrict (fun _ : Fin n ↦ e₂)) := by
      rw [orthonormal_iff_ite]
      intro a b
      have ha : a.1 = i₀ := Set.mem_singleton_iff.mp a.2
      have hb : b.1 = i₀ := Set.mem_singleton_iff.mp b.2
      have hab : a = b := Subtype.ext (ha.trans hb.symm)
      subst hab
      simp [he₂_norm]
    have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) := by
      simp
    rcases horth₁.exists_orthonormalBasis_extension_of_card_eq hcard with ⟨b₁, hb₁⟩
    rcases horth₂.exists_orthonormalBasis_extension_of_card_eq hcard with ⟨b₂, hb₂⟩
    let O : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
      b₁.repr.trans b₂.repr.symm
    have hO_e : O e₁ = e₂ := by
      have h1 : b₁ i₀ = e₁ := hb₁ i₀ (Set.mem_singleton i₀)
      have h2 : b₂ i₀ = e₂ := hb₂ i₀ (Set.mem_singleton i₀)
      dsimp only [O, LinearIsometryEquiv.trans_apply]
      rw [← h1, b₁.repr_self, b₂.repr_symm_single, h2]
    have hO_x : O x = u := by
      have hx_eq : x = ‖x‖ • e₁ := by
        simp [e₁, smul_smul, mul_inv_cancel₀ hx_pos.ne']
      have hu_eq : u = ‖x‖ • e₂ := by
        rw [← hu_norm]
        simp [e₂, smul_smul, mul_inv_cancel₀ hu_pos.ne']
      rw [hx_eq, map_smul, hO_e, ← hu_eq]
    exact ⟨O, u, hO_x, hu_coord⟩

/-! ### Single-letter AWGN densities and quadratic information density expansion -/

/-- Single-letter real AWGN output density $p(x, y) = \phi_1(y - \sqrt{g}\,x)$ with respect to
Lebesgue measure on $\mathbb{R}$. -/
@[expose] def awgnDensity (g x y : ℝ) : ℝ :=
  gaussianPDFReal (Real.sqrt g * x) 1 y

/-- Defining formula for `awgnDensity`. -/
theorem awgnDensity_def (g x y : ℝ) :
    awgnDensity g x y = gaussianPDFReal (Real.sqrt g * x) 1 y := rfl

/-- Single-letter Gaussian reference output density
$q(y) = \phi_{1 + g \mathsf{P}_{\mathrm{ref}}}(y)$ for $g, \mathsf{P}_{\mathrm{ref}} \ge 0$. -/
@[expose] def awgnRefDensity (g P_ref y : ℝ) : ℝ :=
  gaussianPDFReal 0 (Real.toNNReal (1 + g * P_ref)) y

/-- Defining formula for `awgnRefDensity`. -/
theorem awgnRefDensity_def (g P_ref y : ℝ) :
    awgnRefDensity g P_ref y = gaussianPDFReal 0 (Real.toNNReal (1 + g * P_ref)) y := rfl

/-- Single-letter base-2 AWGN modified information density
$\tilde{i}_1(g, \mathsf{P}_{\mathrm{ref}}; x, y) =
\log_2 \frac{\phi_1(y - \sqrt{g}\,x)}{\phi_{1 + g\mathsf{P}_{\mathrm{ref}}}(y)}$. -/
@[expose] def awgnSingleInfoDensity (g P_ref x y : ℝ) : ℝ :=
  infoDensityBase2 (awgnDensity g) (awgnRefDensity g P_ref) x y

/-- Defining formula for `awgnSingleInfoDensity`. -/
theorem awgnSingleInfoDensity_def (g P_ref x y : ℝ) :
    awgnSingleInfoDensity g P_ref x y =
      infoDensityBase2 (awgnDensity g) (awgnRefDensity g P_ref) x y := rfl

/-- Measurability of `awgnSingleInfoDensity g P_ref x` in `y`. -/
theorem measurable_awgnSingleInfoDensity (g P_ref x : ℝ) :
    Measurable (awgnSingleInfoDensity g P_ref x) :=
  (Real.measurable_log.comp
    ((measurable_gaussianPDFReal _ _).div (measurable_gaussianPDFReal _ _))).div_const
    (Real.log 2)

/-- **Quadratic Expansion of Single-Letter AWGN Information Density**: for $0 \le g$ and
$0 \le \mathsf{P}_{\mathrm{ref}}$,
$$\tilde{i}_1(g, \mathsf{P}_{\mathrm{ref}}; x, \sqrt{g}\,x + z) =
\mathsf{C}(g\mathsf{P}_{\mathrm{ref}}) +
\frac{\log_2 e}{2(1 + g\mathsf{P}_{\mathrm{ref}})}
\left(g x^2 + 2\sqrt{g}\,x z - g\mathsf{P}_{\mathrm{ref}} z^2\right).$$ -/
theorem awgnSingleInfoDensity_eq {g P_ref : ℝ} (hg : 0 ≤ g) (hP : 0 ≤ P_ref) (x z : ℝ) :
    awgnSingleInfoDensity g P_ref x (Real.sqrt g * x + z) =
      gaussianCap (g * P_ref) +
        (Real.logb 2 (Real.exp 1) / (2 * (1 + g * P_ref))) *
          (g * x ^ 2 + 2 * Real.sqrt g * x * z - g * P_ref * z ^ 2) := by
  have h1gP : 0 < 1 + g * P_ref := by positivity
  rw [awgnSingleInfoDensity, infoDensityBase2_def, awgnDensity, awgnRefDensity]
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, add_sub_cancel_left,
    Real.coe_toNNReal _ h1gP.le]
  have hdiv : (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2) /
      ((Real.sqrt (2 * Real.pi * (1 + g * P_ref)))⁻¹ *
        Real.exp (-(Real.sqrt g * x + z - 0) ^ 2 / (2 * (1 + g * P_ref)))) =
      Real.sqrt (1 + g * P_ref) *
        Real.exp ((g * x ^ 2 + 2 * Real.sqrt g * x * z - g * P_ref * z ^ 2) /
          (2 * (1 + g * P_ref))) := by
    have hsqrt_split : Real.sqrt (2 * Real.pi * (1 + g * P_ref)) =
        Real.sqrt (2 * Real.pi) * Real.sqrt (1 + g * P_ref) :=
      Real.sqrt_mul (by positivity) (1 + g * P_ref)
    have hexp_inv : (Real.exp (-(Real.sqrt g * x + z - 0) ^ 2 / (2 * (1 + g * P_ref))))⁻¹ =
        Real.exp ((Real.sqrt g * x + z - 0) ^ 2 / (2 * (1 + g * P_ref))) := by
      rw [← Real.exp_neg, neg_div, neg_neg]
    rw [div_eq_mul_inv, mul_inv, inv_inv, hsqrt_split, hexp_inv]
    have hring : (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2) *
        ((Real.sqrt (2 * Real.pi) * Real.sqrt (1 + g * P_ref)) *
          Real.exp ((Real.sqrt g * x + z - 0) ^ 2 / (2 * (1 + g * P_ref)))) =
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (2 * Real.pi)) *
          Real.sqrt (1 + g * P_ref) *
          (Real.exp (-z ^ 2 / 2) *
            Real.exp ((Real.sqrt g * x + z - 0) ^ 2 / (2 * (1 + g * P_ref)))) := by ring
    rw [hring, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', one_mul, ← Real.exp_add]
    congr 2
    have hsq : Real.sqrt g ^ 2 = g := Real.sq_sqrt hg
    field_simp [h1gP.ne']
    calc -(z ^ 2 * (1 + g * P_ref)) + (Real.sqrt g * x + z - 0) ^ 2
        = Real.sqrt g ^ 2 * x ^ 2 + 2 * Real.sqrt g * x * z - g * P_ref * z ^ 2 := by ring
      _ = _ := by rw [hsq]; ring
  rw [hdiv, Real.logb_mul (Real.sqrt_pos.mpr h1gP).ne' (Real.exp_pos _).ne',
    Real.sqrt_eq_rpow]
  simp only [Real.logb, Real.log_rpow h1gP, Real.log_exp, gaussianCap_def]
  ring

/-- Expectation of `awgnSingleInfoDensity g P_ref x (√g * x + Z)` under `Z ~ N(0, 1)`. -/
theorem awgnSingleInfoDensity_mean {g P_ref : ℝ} (hg : 0 ≤ g) (hP : 0 ≤ P_ref) (x : ℝ) :
    (∫ z : ℝ, awgnSingleInfoDensity g P_ref x (Real.sqrt g * x + z) ∂gaussianReal 0 1) =
      gaussianCap (g * P_ref) +
        (Real.logb 2 (Real.exp 1) / (2 * (1 + g * P_ref))) * g * (x ^ 2 - P_ref) := by
  simp_rw [awgnSingleInfoDensity_eq hg hP x]
  let A : ℝ := Real.logb 2 (Real.exp 1) / (2 * (1 + g * P_ref))
  have h1 : Integrable (fun _ : ℝ ↦ gaussianCap (g * P_ref) + A * g * x ^ 2)
      (gaussianReal 0 1) := integrable_const _
  have h2 : Integrable (fun z : ℝ ↦ A * (2 * Real.sqrt g * x) * z) (gaussianReal 0 1) := by
    have hp := (integrable_pow_stdGaussian 1).const_mul (A * (2 * Real.sqrt g * x))
    simpa [pow_one] using hp
  have h3 : Integrable (fun z : ℝ ↦ A * (g * P_ref) * z ^ 2) (gaussianReal 0 1) :=
    (integrable_pow_stdGaussian 2).const_mul _
  have h12 : Integrable (fun z : ℝ ↦
      (gaussianCap (g * P_ref) + A * g * x ^ 2) + A * (2 * Real.sqrt g * x) * z)
      (gaussianReal 0 1) := h1.add h2
  have hrew : (fun z : ℝ ↦ gaussianCap (g * P_ref) +
      A * (g * x ^ 2 + 2 * Real.sqrt g * x * z - g * P_ref * z ^ 2)) =
      fun z : ℝ ↦ (gaussianCap (g * P_ref) + A * g * x ^ 2) +
        A * (2 * Real.sqrt g * x) * z - A * (g * P_ref) * z ^ 2 := by
    ext z; ring
  rw [hrew, integral_sub h12 h3, integral_add h1 h2, integral_const,
    integral_const_mul, integral_const_mul, integral_id_gaussianReal, integral_sq_stdGaussian]
  have huniv : (gaussianReal 0 1).real univ = 1 := by simp [measureReal_def]
  rw [huniv, one_smul]
  dsimp only [A]
  ring

/-- Variance of `awgnSingleInfoDensity g P_ref x (√g * x + Z)` under `Z ~ N(0, 1)`. -/
theorem awgnSingleInfoDensity_variance {g P_ref : ℝ} (hg : 0 ≤ g) (hP : 0 ≤ P_ref) (x : ℝ) :
    (∫ z : ℝ,
      (awgnSingleInfoDensity g P_ref x (Real.sqrt g * x + z) -
        (∫ z' : ℝ, awgnSingleInfoDensity g P_ref x (Real.sqrt g * x + z') ∂gaussianReal 0 1)) ^ 2
      ∂gaussianReal 0 1) =
      ((Real.logb 2 (Real.exp 1)) ^ 2 / (4 * (1 + g * P_ref) ^ 2)) *
        (4 * g * x ^ 2 + 2 * g ^ 2 * P_ref ^ 2) := by
  let A : ℝ := Real.logb 2 (Real.exp 1) / (2 * (1 + g * P_ref))
  have hdiff : ∀ z : ℝ,
      (awgnSingleInfoDensity g P_ref x (Real.sqrt g * x + z) -
        (∫ z' : ℝ, awgnSingleInfoDensity g P_ref x (Real.sqrt g * x + z') ∂gaussianReal 0 1)) ^ 2 =
      A ^ 2 * (g ^ 2 * P_ref ^ 2) * z ^ 4 -
        4 * A ^ 2 * Real.sqrt g * x * g * P_ref * z ^ 3 +
        (4 * A ^ 2 * g * x ^ 2 - 2 * A ^ 2 * g ^ 2 * P_ref ^ 2) * z ^ 2 +
        4 * A ^ 2 * Real.sqrt g * x * g * P_ref * z +
        A ^ 2 * g ^ 2 * P_ref ^ 2 := by
    intro z
    rw [awgnSingleInfoDensity_eq hg hP x z, awgnSingleInfoDensity_mean hg hP x]
    dsimp only [A]
    have hsq : Real.sqrt g ^ 2 = g := Real.sq_sqrt hg
    calc (gaussianCap (g * P_ref) +
            Real.logb 2 (Real.exp 1) / (2 * (1 + g * P_ref)) *
              (g * x ^ 2 + 2 * Real.sqrt g * x * z - g * P_ref * z ^ 2) -
          (gaussianCap (g * P_ref) +
            Real.logb 2 (Real.exp 1) / (2 * (1 + g * P_ref)) * g * (x ^ 2 - P_ref))) ^ 2
        = (Real.logb 2 (Real.exp 1) / (2 * (1 + g * P_ref))) ^ 2 *
            (4 * Real.sqrt g ^ 2 * x ^ 2 * z ^ 2 -
             4 * Real.sqrt g * x * g * P_ref * z ^ 3 +
             4 * Real.sqrt g * x * g * P_ref * z +
             g ^ 2 * P_ref ^ 2 * z ^ 4 - 2 * g ^ 2 * P_ref ^ 2 * z ^ 2 + g ^ 2 * P_ref ^ 2) := by
          ring
      _ = _ := by rw [hsq]; ring
  simp_rw [hdiff]
  have hi4 : Integrable (fun z : ℝ ↦ A ^ 2 * (g ^ 2 * P_ref ^ 2) * z ^ 4) (gaussianReal 0 1) :=
    (integrable_pow_stdGaussian 4).const_mul _
  have hi3 : Integrable (fun z : ℝ ↦ 4 * A ^ 2 * Real.sqrt g * x * g * P_ref * z ^ 3)
      (gaussianReal 0 1) := (integrable_pow_stdGaussian 3).const_mul _
  have hi2 : Integrable
      (fun z : ℝ ↦ (4 * A ^ 2 * g * x ^ 2 - 2 * A ^ 2 * g ^ 2 * P_ref ^ 2) * z ^ 2)
      (gaussianReal 0 1) := (integrable_pow_stdGaussian 2).const_mul _
  have hi1 : Integrable (fun z : ℝ ↦ 4 * A ^ 2 * Real.sqrt g * x * g * P_ref * z)
      (gaussianReal 0 1) := by
    have hp := (integrable_pow_stdGaussian 1).const_mul (4 * A ^ 2 * Real.sqrt g * x * g * P_ref)
    simpa [pow_one] using hp
  have hi0 : Integrable (fun _ : ℝ ↦ A ^ 2 * g ^ 2 * P_ref ^ 2) (gaussianReal 0 1) :=
    integrable_const _
  have hi43 : Integrable (fun z : ℝ ↦ A ^ 2 * (g ^ 2 * P_ref ^ 2) * z ^ 4 -
      4 * A ^ 2 * Real.sqrt g * x * g * P_ref * z ^ 3) (gaussianReal 0 1) := hi4.sub hi3
  have hi432 : Integrable (fun z : ℝ ↦ A ^ 2 * (g ^ 2 * P_ref ^ 2) * z ^ 4 -
      4 * A ^ 2 * Real.sqrt g * x * g * P_ref * z ^ 3 +
      (4 * A ^ 2 * g * x ^ 2 - 2 * A ^ 2 * g ^ 2 * P_ref ^ 2) * z ^ 2) (gaussianReal 0 1) :=
    hi43.add hi2
  have hi4321 : Integrable (fun z : ℝ ↦ A ^ 2 * (g ^ 2 * P_ref ^ 2) * z ^ 4 -
      4 * A ^ 2 * Real.sqrt g * x * g * P_ref * z ^ 3 +
      (4 * A ^ 2 * g * x ^ 2 - 2 * A ^ 2 * g ^ 2 * P_ref ^ 2) * z ^ 2 +
      4 * A ^ 2 * Real.sqrt g * x * g * P_ref * z) (gaussianReal 0 1) :=
    hi432.add hi1
  rw [integral_add hi4321 hi0,
    integral_add hi432 hi1,
    integral_add hi43 hi2,
    integral_sub hi4 hi3,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const, integral_pow_four_stdGaussian,
    show ∫ z : ℝ, z ^ 3 ∂gaussianReal 0 1 = 0 from integral_odd_pow_stdGaussian 1,
    integral_sq_stdGaussian, integral_id_gaussianReal]
  have huniv : (gaussianReal 0 1).real univ = 1 := by simp [measureReal_def]
  rw [huniv, one_smul]
  dsimp only [A]
  have hd : 4 * (1 + g * P_ref) ^ 2 ≠ 0 := by positivity
  field_simp
  ring

private lemma awgnSingleInfoDensity_centered_cube_le {g P_ref B_x : ℝ}
    (hg : 0 ≤ g) (hP : 0 ≤ P_ref) (hBx : 0 ≤ B_x) {x : ℝ} (hx : x ^ 2 ≤ B_x) (z : ℝ) :
    |awgnSingleInfoDensity g P_ref x (Real.sqrt g * x + z) -
      (∫ z' : ℝ, awgnSingleInfoDensity g P_ref x (Real.sqrt g * x + z') ∂gaussianReal 0 1)| ^ 3 ≤
      4 * (Real.logb 2 (Real.exp 1) / (2 * (1 + g * P_ref))) ^ 3 *
        (8 * (g * B_x) ^ ((3 : ℝ) / 2) * (1 + z ^ 4) +
          g ^ 3 * P_ref ^ 3 * (1 + z ^ 6)) := by
  have h1gP : 0 < 1 + g * P_ref := by positivity
  have hlog : 0 ≤ Real.logb 2 (Real.exp 1) :=
    (Real.logb_pos one_lt_two (Real.one_lt_exp_iff.mpr zero_lt_one)).le
  let A : ℝ := Real.logb 2 (Real.exp 1) / (2 * (1 + g * P_ref))
  have hA_nonneg : 0 ≤ A := by positivity
  rw [awgnSingleInfoDensity_eq hg hP x z, awgnSingleInfoDensity_mean hg hP x]
  have hcent : gaussianCap (g * P_ref) +
      A * (g * x ^ 2 + 2 * Real.sqrt g * x * z - g * P_ref * z ^ 2) -
      (gaussianCap (g * P_ref) + A * g * (x ^ 2 - P_ref)) =
      A * (2 * Real.sqrt g * x * z - g * P_ref * (z ^ 2 - 1)) := by ring
  change |gaussianCap (g * P_ref) +
      A * (g * x ^ 2 + 2 * Real.sqrt g * x * z - g * P_ref * z ^ 2) -
      (gaussianCap (g * P_ref) + A * g * (x ^ 2 - P_ref))| ^ 3 ≤ _
  rw [hcent, abs_mul, abs_of_nonneg hA_nonneg, mul_pow]
  have hA_eq : 4 * (Real.logb 2 (Real.exp 1) / (2 * (1 + g * P_ref))) ^ 3 *
      (8 * (g * B_x) ^ ((3 : ℝ) / 2) * (1 + z ^ 4) + g ^ 3 * P_ref ^ 3 * (1 + z ^ 6)) =
      A ^ 3 * (4 * (8 * (g * B_x) ^ ((3 : ℝ) / 2) * (1 + z ^ 4) +
        g ^ 3 * P_ref ^ 3 * (1 + z ^ 6))) := by
    dsimp only [A]; ring
  rw [hA_eq]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hA_nonneg 3)
  let u : ℝ := 2 * Real.sqrt g * x * z
  let v : ℝ := -(g * P_ref * (z ^ 2 - 1))
  have huv_tri : |u + v| ^ 3 ≤ 4 * (|u| ^ 3 + |v| ^ 3) := by
    have habs : |u + v| ≤ |u| + |v| := abs_add_le u v
    have h0 : 0 ≤ |u| + |v| := by positivity
    calc |u + v| ^ 3 ≤ (|u| + |v|) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) habs 3
      _ ≤ 4 * (|u| ^ 3 + |v| ^ 3) := by
          nlinarith [sq_nonneg (|u| - |v|), abs_nonneg u, abs_nonneg v]
  have hu_bound : |u| ^ 3 ≤ 8 * (g * B_x) ^ ((3 : ℝ) / 2) * (1 + z ^ 4) := by
    have habs_x : |x| ≤ Real.sqrt B_x := by
      rw [← Real.sqrt_sq (abs_nonneg x), sq_abs]
      exact Real.sqrt_le_sqrt hx
    have hgx : Real.sqrt g * |x| ≤ Real.sqrt (g * B_x) := by
      rw [Real.sqrt_mul hg]
      exact mul_le_mul_of_nonneg_left habs_x (Real.sqrt_nonneg g)
    have hpow3 : (Real.sqrt (g * B_x)) ^ 3 = (g * B_x) ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg hg hBx)]
      norm_num
    have hz3 : |z| ^ 3 ≤ 1 + z ^ 4 := by
      by_cases hz1 : |z| ≤ 1
      · linarith [pow_le_one₀ (n := 3) (abs_nonneg z) hz1, sq_nonneg (z ^ 2)]
      · push Not at hz1
        have habs4 : |z| ^ 4 = z ^ 4 := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
        nlinarith [sq_nonneg (|z| - 1), abs_nonneg z]
    calc |u| ^ 3 = 8 * (Real.sqrt g * |x|) ^ 3 * |z| ^ 3 := by
          dsimp only [u]
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two,
            abs_of_nonneg (Real.sqrt_nonneg g)]
          ring
      _ ≤ 8 * (Real.sqrt (g * B_x)) ^ 3 * (1 + z ^ 4) := by gcongr
      _ = 8 * (g * B_x) ^ ((3 : ℝ) / 2) * (1 + z ^ 4) := by rw [hpow3]
  have hv_bound : |v| ^ 3 ≤ g ^ 3 * P_ref ^ 3 * (1 + z ^ 6) := by
    have hz2 : |z ^ 2 - 1| ^ 3 ≤ 1 + z ^ 6 := by
      by_cases hz1 : z ^ 2 ≤ 2
      · have habs : |z ^ 2 - 1| ≤ 1 := abs_le.mpr ⟨by linarith [sq_nonneg z], by linarith⟩
        linarith [pow_le_one₀ (n := 3) (abs_nonneg _) habs, show 0 ≤ z ^ 6 by positivity]
      · push Not at hz1
        rw [abs_of_pos (by linarith)]
        nlinarith [sq_nonneg z, sq_nonneg (z ^ 2 - 2)]
    calc |v| ^ 3 = (g * P_ref) ^ 3 * |z ^ 2 - 1| ^ 3 := by
          dsimp only [v]
          rw [abs_neg, abs_mul, abs_of_nonneg (mul_nonneg hg hP), mul_pow]
      _ ≤ g ^ 3 * P_ref ^ 3 * (1 + z ^ 6) := by rw [mul_pow]; gcongr
  have hadd_eq : u + v = 2 * Real.sqrt g * x * z - g * P_ref * (z ^ 2 - 1) := by
    dsimp only [u, v]; ring
  rw [← hadd_eq]
  linarith

/-- Integrability of the centered third power of `awgnSingleInfoDensity` under `Z ~ N(0, 1)`. -/
theorem integrable_awgnSingleInfoDensity_centered_cube {g P_ref B_x : ℝ}
    (hg : 0 ≤ g) (hP : 0 ≤ P_ref) (hBx : 0 ≤ B_x) {x : ℝ} (hx : x ^ 2 ≤ B_x) :
    Integrable (fun z : ℝ ↦
      |awgnSingleInfoDensity g P_ref x (Real.sqrt g * x + z) -
        (∫ z' : ℝ, awgnSingleInfoDensity g P_ref x (Real.sqrt g * x + z') ∂gaussianReal 0 1)| ^ 3)
      (gaussianReal 0 1) := by
  have h1gP : 0 < 1 + g * P_ref := by positivity
  let A : ℝ := Real.logb 2 (Real.exp 1) / (2 * (1 + g * P_ref))
  have hmeas : Measurable (fun z : ℝ ↦
      |awgnSingleInfoDensity g P_ref x (Real.sqrt g * x + z) -
        (∫ z' : ℝ, awgnSingleInfoDensity g P_ref x (Real.sqrt g * x + z')
          ∂gaussianReal 0 1)| ^ 3) :=
    (((measurable_awgnSingleInfoDensity g P_ref x).comp
      (measurable_const_add _)).sub_const _).norm.pow_const 3
  refine Integrable.mono' ((integrable_const (4 * A ^ 3 *
    (8 * (g * B_x) ^ ((3 : ℝ) / 2) + g ^ 3 * P_ref ^ 3))).add
    (((integrable_pow_stdGaussian 4).const_mul (4 * A ^ 3 * (8 * (g * B_x) ^ ((3 : ℝ) / 2)))).add
     ((integrable_pow_stdGaussian 6).const_mul (4 * A ^ 3 * (g ^ 3 * P_ref ^ 3)))))
    hmeas.aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 := awgnSingleInfoDensity_centered_cube_le hg hP hBx hx z
  dsimp only [Pi.add_apply, A]
  linarith

/-- Uniform third absolute centered moment bound for `awgnSingleInfoDensity` when `x ^ 2 ≤ B_x`. -/
theorem awgnSingleInfoDensity_third_moment_le {g P_ref B_x : ℝ}
    (hg : 0 ≤ g) (hP : 0 ≤ P_ref) (hBx : 0 ≤ B_x) {x : ℝ} (hx : x ^ 2 ≤ B_x) :
    (∫ z : ℝ,
      |awgnSingleInfoDensity g P_ref x (Real.sqrt g * x + z) -
        (∫ z' : ℝ, awgnSingleInfoDensity g P_ref x (Real.sqrt g * x + z') ∂gaussianReal 0 1)| ^ 3
      ∂gaussianReal 0 1) ≤
      4 * (Real.logb 2 (Real.exp 1) / (2 * (1 + g * P_ref))) ^ 3 *
        (32 * (g * B_x) ^ ((3 : ℝ) / 2) + 16 * g ^ 3 * P_ref ^ 3) := by
  let A : ℝ := Real.logb 2 (Real.exp 1) / (2 * (1 + g * P_ref))
  have hint_lhs := integrable_awgnSingleInfoDensity_centered_cube hg hP hBx hx
  have hint_rhs : Integrable (fun z : ℝ ↦
      4 * A ^ 3 * (8 * (g * B_x) ^ ((3 : ℝ) / 2) * (1 + z ^ 4) +
        g ^ 3 * P_ref ^ 3 * (1 + z ^ 6))) (gaussianReal 0 1) :=
    ((integrable_const 1).add (integrable_pow_stdGaussian 4)
      |>.const_mul (8 * (g * B_x) ^ ((3 : ℝ) / 2))
      |>.add ((integrable_const 1).add (integrable_pow_stdGaussian 6)
        |>.const_mul (g ^ 3 * P_ref ^ 3))).const_mul (4 * A ^ 3)
  calc ∫ z : ℝ, _ ∂gaussianReal 0 1
      ≤ ∫ z : ℝ, 4 * A ^ 3 * (8 * (g * B_x) ^ ((3 : ℝ) / 2) * (1 + z ^ 4) +
          g ^ 3 * P_ref ^ 3 * (1 + z ^ 6)) ∂gaussianReal 0 1 :=
        integral_mono hint_lhs hint_rhs (awgnSingleInfoDensity_centered_cube_le hg hP hBx hx)
    _ = 4 * A ^ 3 * (8 * (g * B_x) ^ ((3 : ℝ) / 2) * (1 + 3) +
          g ^ 3 * P_ref ^ 3 * (1 + 15)) := by
        rw [integral_const_mul]
        congr 1
        have hs1 : Integrable (fun z : ℝ ↦ 8 * (g * B_x) ^ ((3 : ℝ) / 2) * (1 + z ^ 4))
            (gaussianReal 0 1) :=
          ((integrable_const 1).add (integrable_pow_stdGaussian 4)).const_mul _
        have hs2 : Integrable (fun z : ℝ ↦ g ^ 3 * P_ref ^ 3 * (1 + z ^ 6))
            (gaussianReal 0 1) :=
          ((integrable_const 1).add (integrable_pow_stdGaussian 6)).const_mul _
        rw [integral_add hs1 hs2,
          integral_const_mul, integral_const_mul,
          integral_add (integrable_const 1) (integrable_pow_stdGaussian 4),
          integral_add (integrable_const 1) (integrable_pow_stdGaussian 6),
          integral_const, integral_pow_four_stdGaussian, integral_pow_six_stdGaussian]
        have huniv : (gaussianReal 0 1).real univ = 1 := by simp [measureReal_def]
        rw [huniv, one_smul]
    _ = 4 * (Real.logb 2 (Real.exp 1) / (2 * (1 + g * P_ref))) ^ 3 *
          (32 * (g * B_x) ^ ((3 : ℝ) / 2) + 16 * g ^ 3 * P_ref ^ 3) := by
        dsimp only [A]; ring

/-! ### Block AWGN density factorization and outage lower bound -/

/-- Product Lebesgue reference measure on `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def blockVolume (n : ℕ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  (Measure.pi (fun _ : Fin n ↦ (volume : Measure ℝ))).map (WithLp.toLp 2)

/-- Defining formula for `blockVolume`. -/
theorem blockVolume_def (n : ℕ) :
    blockVolume n =
      (Measure.pi (fun _ : Fin n ↦ (volume : Measure ℝ))).map (WithLp.toLp 2) := rfl

/-- `blockVolume n` is sigma-finite. -/
instance instSigmaFiniteBlockVolume (n : ℕ) : SigmaFinite (blockVolume n) := by
  rw [blockVolume]
  exact (MeasurableEquiv.toLp 2 (Fin n → ℝ)).sigmaFinite_map

/-- Product density of `n`-use real AWGN channel with gain `g`. -/
@[expose] def blockAwgnDensity (n : ℕ) (g : ℝ) (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∏ i : Fin n, awgnDensity g (x i) (y i)

/-- Defining formula for `blockAwgnDensity`. -/
theorem blockAwgnDensity_def (n : ℕ) (g : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    blockAwgnDensity n g x y = ∏ i : Fin n, awgnDensity g (x i) (y i) := rfl

/-- Product Gaussian reference density of variance `1 + g * P_ref` on `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def blockAwgnRefDensity (n : ℕ) (g P_ref : ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∏ i : Fin n, awgnRefDensity g P_ref (y i)

/-- Defining formula for `blockAwgnRefDensity`. -/
theorem blockAwgnRefDensity_def (n : ℕ) (g P_ref : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    blockAwgnRefDensity n g P_ref y = ∏ i : Fin n, awgnRefDensity g P_ref (y i) := rfl

/-- Product Gaussian reference probability measure of variance `1 + g * P_ref`. -/
@[expose] def blockAwgnRefMeasure (n : ℕ) (g P_ref : ℝ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  (Measure.pi (fun _ : Fin n ↦ gaussianReal 0 (Real.toNNReal (1 + g * P_ref)))).map
    (WithLp.toLp 2)

/-- Defining formula for `blockAwgnRefMeasure`. -/
theorem blockAwgnRefMeasure_def (n : ℕ) (g P_ref : ℝ) :
    blockAwgnRefMeasure n g P_ref =
      (Measure.pi (fun _ : Fin n ↦ gaussianReal 0 (Real.toNNReal (1 + g * P_ref)))).map
        (WithLp.toLp 2) := rfl

/-- `blockAwgnRefMeasure n g P_ref` is a probability measure. -/
instance instIsProbabilityMeasureBlockAwgnRefMeasure (n : ℕ) (g P_ref : ℝ) :
    IsProbabilityMeasure (blockAwgnRefMeasure n g P_ref) := by
  rw [blockAwgnRefMeasure]
  have : AEMeasurable (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n))
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 (Real.toNNReal (1 + g * P_ref))) :=
    (WithLp.measurable_toLp 2 _).aemeasurable
  infer_instance

private lemma measurePi_withDensity_fin :
    ∀ (n : ℕ) (f : Fin n → ℝ → ℝ≥0∞), (∀ i, Measurable (f i)) →
      (∀ i, SigmaFinite ((volume : Measure ℝ).withDensity (f i))) →
      Measure.pi (fun i : Fin n ↦ (volume : Measure ℝ).withDensity (f i)) =
        (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)).withDensity
          fun w : Fin n → ℝ ↦ ∏ i : Fin n, f i (w i)
  | 0, f, _, _ => by
      refine Measure.pi_eq fun s _ ↦ ?_
      simp
  | n + 1, f, hf, hσ => by
      refine Measure.pi_eq fun s hs ↦ ?_
      have hrect : MeasurableSet (Set.pi Set.univ s) := MeasurableSet.univ_pi hs
      rw [withDensity_apply _ hrect]
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
      have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ (volume : Measure ℝ)) 0
      have hprod_lint : ∫⁻ p in s 0 ×ˢ Set.pi Set.univ (fun i : Fin n ↦ s (Fin.succ i)),
          f 0 p.1 * ∏ i : Fin n, f (Fin.succ i) (p.2 i)
          ∂((volume : Measure ℝ).prod (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ))) =
          (∫⁻ y₀ in s 0, f 0 y₀) *
            ∫⁻ w in Set.pi Set.univ (fun i : Fin n ↦ s (Fin.succ i)),
              ∏ i : Fin n, f (Fin.succ i) (w i)
              ∂(Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)) := by
        rw [← Measure.prod_restrict]
        exact lintegral_prod_mul (hf 0).aemeasurable
          (Finset.measurable_fun_prod Finset.univ fun i _ ↦
            (hf (Fin.succ i)).comp (measurable_pi_apply i)).aemeasurable
      have hpre : e.symm ⁻¹' Set.pi Set.univ s =
          s 0 ×ˢ Set.pi Set.univ (fun i : Fin n ↦ s (Fin.succ i)) := by
        ext ⟨y₀, w⟩
        simp only [e, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod,
          MeasurableEquiv.piFinSuccAbove_symm_apply]
        refine ⟨fun h ↦ ⟨by simpa using h 0, fun i ↦ by simpa using h (Fin.succ i)⟩,
          fun ⟨h0, hw⟩ i ↦ Fin.cases (by simpa using h0) (fun j ↦ by simpa using hw j) i⟩
      have hih := measurePi_withDensity_fin n (fun i ↦ f (Fin.succ i))
        (fun i ↦ hf (Fin.succ i)) (fun i ↦ hσ (Fin.succ i))
      have hih_eval := congrFun (congrArg DFunLike.coe hih)
        (Set.pi Set.univ (fun i : Fin n ↦ s (Fin.succ i)))
      rw [withDensity_apply _ (MeasurableSet.univ_pi fun i ↦ hs (Fin.succ i)),
        Measure.pi_pi (fun i : Fin n ↦ (volume : Measure ℝ).withDensity (f (Fin.succ i)))
          (fun i : Fin n ↦ s (Fin.succ i))] at hih_eval
      have heq_fn : (fun p : ℝ × (Fin n → ℝ) ↦ ∏ i : Fin (n + 1), f i (e.symm p i)) =
          fun p : ℝ × (Fin n → ℝ) ↦ f 0 p.1 * ∏ i : Fin n, f (Fin.succ i) (p.2 i) := by
        ext ⟨y₀, w⟩
        rw [Fin.prod_univ_succ]
        simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      rw [← hpre] at hprod_lint
      symm
      calc ∏ i : Fin (n + 1), (volume.withDensity (f i)) (s i)
          = (volume.withDensity (f 0)) (s 0) *
              ∏ i : Fin n, (volume.withDensity (f (Fin.succ i))) (s (Fin.succ i)) :=
            Fin.prod_univ_succ _
        _ = (∫⁻ y₀ in s 0, f 0 y₀) *
              ∫⁻ w in Set.pi Set.univ (fun i : Fin n ↦ s (Fin.succ i)),
                ∏ i : Fin n, f (Fin.succ i) (w i)
                ∂(Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)) := by
            rw [withDensity_apply _ (hs 0), hih_eval]
        _ = ∫⁻ p in e.symm ⁻¹' Set.pi Set.univ s,
              ∏ i : Fin (n + 1), f i (e.symm p i)
              ∂((volume : Measure ℝ).prod
                (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ))) := by
            rw [← hprod_lint, heq_fn]
        _ = ∫⁻ w in Set.pi Set.univ s, ∏ i : Fin (n + 1), f i (w i)
              ∂(Measure.pi fun _ : Fin (n + 1) ↦ (volume : Measure ℝ)) := by
            have hmp_s : (Measure.pi fun _ : Fin (n + 1) ↦ (volume : Measure ℝ)) =
                ((volume : Measure ℝ).prod
                  (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ))).map e.symm :=
              (hmp.symm e).map_eq.symm
            rw [hmp_s, Measure.restrict_map e.symm.measurable hrect,
              lintegral_map (f := fun w : Fin (n + 1) → ℝ ↦ ∏ i : Fin (n + 1), f i (w i))
                (Finset.measurable_fun_prod Finset.univ fun i _ ↦
                  (hf i).comp (measurable_pi_apply i))
                e.symm.measurable]

/-- Density representation of `p2pChannelKernel (awgnSingleKernel g) id x`
with respect to `blockVolume n`. -/
theorem p2pChannelKernel_awgn_eq_withDensity (n : ℕ) (g : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    p2pChannelKernel (awgnSingleKernel g) id x =
      (blockVolume n).withDensity fun y ↦ ENNReal.ofReal (blockAwgnDensity n g x y) := by
  have h_each : ∀ i : Fin n,
      (awgnSingleKernel g).comap (fun x' : EuclideanSpace ℝ (Fin n) ↦ x' i)
        ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)) x =
      (volume : Measure ℝ).withDensity
        fun yᵢ ↦ ENNReal.ofReal (awgnDensity g (x i) yᵢ) := fun i ↦ by
    rw [Kernel.comap_apply, awgnSingleKernel_apply,
      gaussianReal_of_var_ne_zero _ one_ne_zero]
    refine withDensity_congr_ae (Eventually.of_forall fun yᵢ ↦ ?_)
    simp [gaussianPDF_def, awgnDensity]
  have hσ_each : ∀ i : Fin n,
      SigmaFinite ((volume : Measure ℝ).withDensity fun yᵢ ↦
        ENNReal.ofReal (gaussianPDFReal (Real.sqrt g * x i) 1 yᵢ)) := fun i ↦ by
    have heq : ((volume : Measure ℝ).withDensity fun yᵢ ↦
        ENNReal.ofReal (gaussianPDFReal (Real.sqrt g * x i) 1 yᵢ)) =
        gaussianReal (Real.sqrt g * x i) 1 := by
      rw [gaussianReal_of_var_ne_zero _ one_ne_zero]
      refine withDensity_congr_ae (Eventually.of_forall fun yᵢ ↦ ?_)
      simp [gaussianPDF_def]
    rw [heq]; infer_instance
  have hpi : (Measure.pi fun i : Fin n ↦
      (awgnSingleKernel g).comap (fun x' : EuclideanSpace ℝ (Fin n) ↦ x' i)
        ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)) x) =
      (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)).withDensity
        fun w : Fin n → ℝ ↦ ENNReal.ofReal (∏ i : Fin n, awgnDensity g (x i) (w i)) := by
    simp_rw [h_each, awgnDensity]
    rw [measurePi_withDensity_fin n
      (fun i yᵢ ↦ ENNReal.ofReal (gaussianPDFReal (Real.sqrt g * x i) 1 yᵢ))
      (fun i ↦ ENNReal.measurable_ofReal.comp (measurable_gaussianPDFReal _ _))
      hσ_each]
    refine withDensity_congr_ae (Eventually.of_forall fun w ↦ ?_)
    simp_rw [ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ gaussianPDFReal_nonneg _ _ _)]
  rw [p2pChannelKernel_def, Kernel.map_apply _ (WithLp.measurable_toLp 2 _), kernelPi_apply]
  have hcongr : (Measure.pi fun i : Fin n ↦
      (awgnSingleKernel g).comap (fun x' : EuclideanSpace ℝ (Fin n) ↦ x' (id i))
        ((measurable_pi_apply (id i)).comp (WithLp.measurable_ofLp 2 _)) x) =
      (Measure.pi fun i : Fin n ↦
        (awgnSingleKernel g).comap (fun x' : EuclideanSpace ℝ (Fin n) ↦ x' i)
          ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)) x) := rfl
  rw [hcongr, hpi]
  ext s hs
  rw [Measure.map_apply (WithLp.measurable_toLp 2 _) hs,
    withDensity_apply _ ((WithLp.measurable_toLp 2 _) hs),
    withDensity_apply _ hs, blockVolume,
    Measure.restrict_map (WithLp.measurable_toLp 2 _) hs,
    lintegral_map
      (f := fun y : EuclideanSpace ℝ (Fin n) ↦ ENNReal.ofReal (blockAwgnDensity n g x y))
      (ENNReal.measurable_ofReal.comp
        (Finset.measurable_fun_prod Finset.univ fun i _ ↦
          (measurable_gaussianPDFReal _ _).comp
            ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _))))
      (WithLp.measurable_toLp 2 _)]
  rfl

/-- Density representation of `blockAwgnRefMeasure n g P_ref` w.r.t. `blockVolume n`. -/
theorem blockAwgnRefMeasure_eq_withDensity (n : ℕ) {g P_ref : ℝ} (hg : 0 ≤ g) (hP : 0 ≤ P_ref) :
    blockAwgnRefMeasure n g P_ref =
      (blockVolume n).withDensity fun y ↦ ENNReal.ofReal (blockAwgnRefDensity n g P_ref y) := by
  have h1gP : 0 < 1 + g * P_ref := by positivity
  have hv_ne : Real.toNNReal (1 + g * P_ref) ≠ 0 :=
    (Real.toNNReal_pos.mpr h1gP).ne'
  have h_each : (gaussianReal 0 (Real.toNNReal (1 + g * P_ref))) =
      (volume : Measure ℝ).withDensity fun yᵢ ↦ ENNReal.ofReal (awgnRefDensity g P_ref yᵢ) := by
    rw [gaussianReal_of_var_ne_zero _ hv_ne]
    refine withDensity_congr_ae (Eventually.of_forall fun yᵢ ↦ ?_)
    simp [gaussianPDF_def, awgnRefDensity]
  have hσ_each : ∀ _i : Fin n,
      SigmaFinite ((volume : Measure ℝ).withDensity fun yᵢ ↦
        ENNReal.ofReal (gaussianPDFReal 0 (Real.toNNReal (1 + g * P_ref)) yᵢ)) := fun _ ↦ by
    have heq : ((volume : Measure ℝ).withDensity fun yᵢ ↦
        ENNReal.ofReal (gaussianPDFReal 0 (Real.toNNReal (1 + g * P_ref)) yᵢ)) =
        gaussianReal 0 (Real.toNNReal (1 + g * P_ref)) := by
      rw [gaussianReal_of_var_ne_zero _ hv_ne]
      refine withDensity_congr_ae (Eventually.of_forall fun yᵢ ↦ ?_)
      simp [gaussianPDF_def]
    rw [heq]; infer_instance
  have hpi : (Measure.pi fun _ : Fin n ↦ gaussianReal 0 (Real.toNNReal (1 + g * P_ref))) =
      (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)).withDensity
        fun w : Fin n → ℝ ↦ ENNReal.ofReal (∏ i : Fin n, awgnRefDensity g P_ref (w i)) := by
    simp_rw [h_each, awgnRefDensity]
    rw [measurePi_withDensity_fin n
      (fun _ yᵢ ↦ ENNReal.ofReal (gaussianPDFReal 0 (Real.toNNReal (1 + g * P_ref)) yᵢ))
      (fun _ ↦ ENNReal.measurable_ofReal.comp (measurable_gaussianPDFReal _ _))
      hσ_each]
    refine withDensity_congr_ae (Eventually.of_forall fun w ↦ ?_)
    simp_rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ gaussianPDFReal_nonneg _ _ _)]
  rw [blockAwgnRefMeasure, hpi]
  ext s hs
  rw [Measure.map_apply (WithLp.measurable_toLp 2 _) hs,
    withDensity_apply _ ((WithLp.measurable_toLp 2 _) hs),
    withDensity_apply _ hs, blockVolume,
    Measure.restrict_map (WithLp.measurable_toLp 2 _) hs,
    lintegral_map
      (f := fun y : EuclideanSpace ℝ (Fin n) ↦ ENNReal.ofReal (blockAwgnRefDensity n g P_ref y))
      (ENNReal.measurable_ofReal.comp
        (Finset.measurable_fun_prod Finset.univ fun i _ ↦
          (measurable_gaussianPDFReal _ _).comp
            ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _))))
      (WithLp.measurable_toLp 2 _)]
  rfl

/-- Additive factorization of the `n`-block AWGN base-2 modified information density. -/
theorem blockAwgn_infoDensity_eq_sum (n : ℕ) {g P_ref : ℝ} (hg : 0 ≤ g) (hP : 0 ≤ P_ref)
    (x y : EuclideanSpace ℝ (Fin n)) :
    infoDensityBase2 (blockAwgnDensity n g) (blockAwgnRefDensity n g P_ref) x y =
      ∑ i : Fin n, awgnSingleInfoDensity g P_ref (x i) (y i) := by
  have h1gP : 0 < 1 + g * P_ref := by positivity
  have hv_ne : Real.toNNReal (1 + g * P_ref) ≠ 0 := (Real.toNNReal_pos.mpr h1gP).ne'
  rw [infoDensityBase2_def, blockAwgnDensity, blockAwgnRefDensity, ← Finset.prod_div_distrib]
  have hpos : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      awgnDensity g (x i) (y i) / awgnRefDensity g P_ref (y i) ≠ 0 := fun i _ ↦
    (div_pos (gaussianPDFReal_pos _ _ _ one_ne_zero)
      (gaussianPDFReal_pos _ _ _ hv_ne)).ne'
  rw [Real.logb_prod Finset.univ _ hpos]
  rfl

/-- Explicit Berry–Esseen constant for single-user AWGN outage lower bounds. -/
@[expose] def awgnOutageConst (h P : ℝ) : ℝ :=
  27 * (4 * (Real.logb 2 (Real.exp 1) / (2 * (1 + h * P))) ^ 3 *
    (32 * (h * P) ^ ((3 : ℝ) / 2) + 16 * h ^ 3 * P ^ 3)) /
    (Real.sqrt (((Real.logb 2 (Real.exp 1)) ^ 2 / (4 * (1 + h * P) ^ 2)) *
      (2 * h ^ 2 * P ^ 2))) ^ 3

/-- Nonnegativity of `awgnOutageConst h P`. -/
theorem awgnOutageConst_nonneg {h P : ℝ} (hh : 0 ≤ h) (hP : 0 ≤ P) :
    0 ≤ awgnOutageConst h P := by
  have hlog : 0 ≤ Real.logb 2 (Real.exp 1) :=
    (Real.logb_pos one_lt_two (Real.one_lt_exp_iff.mpr zero_lt_one)).le
  dsimp only [awgnOutageConst]
  positivity

/-- Outage tail lower bound for a single-user AWGN codeword $x \in \mathrm{spcSet}\;n\;P$ (`n ≥ 1`)
in terms of its power shortfall $\Delta = \mathsf{P} - \|x\|^2 / n \in [0, \mathsf{P}]$. -/
theorem awgn_spc_outage_lower_bound {n : ℕ} (hn : 0 < n) {h P : ℝ}
    (hh : 0 < h) (hP : 0 < P) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ spcSet n P)
    (γ : ℝ) :
    let Δ : ℝ := P - ‖x‖ ^ 2 / (n : ℝ)
    let μ_x : ℝ := (n : ℝ) * gaussianCap (h * P) -
      (n : ℝ) * (Real.logb 2 (Real.exp 1) / (2 * (1 + h * P))) * h * Δ
    let V_x : ℝ := (n : ℝ) * shellDisp (h * P) -
      (n : ℝ) * (((Real.logb 2 (Real.exp 1)) ^ 2 / (4 * (1 + h * P) ^ 2)) * (4 * h)) * Δ
    0 < V_x ∧
      (p2pChannelKernel (awgnSingleKernel h) id x).real
        {y | infoDensityBase2 (blockAwgnDensity n h) (blockAwgnRefDensity n h P) x y ≤
          Real.logb 2 γ} ≥
        gaussianQ ((μ_x - Real.logb 2 γ) / Real.sqrt V_x) - awgnOutageConst h P / Real.sqrt n := by
  dsimp only
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog : 0 < Real.logb 2 (Real.exp 1) :=
    Real.logb_pos one_lt_two (Real.one_lt_exp_iff.mpr zero_lt_one)
  have h1hP : 0 < 1 + h * P := by positivity
  let C₃ : ℝ := 4 * (Real.logb 2 (Real.exp 1) / (2 * (1 + h * P))) ^ 3 *
    (32 * (h * P) ^ ((3 : ℝ) / 2) + 16 * h ^ 3 * P ^ 3)
  let V₀ : ℝ := ((Real.logb 2 (Real.exp 1)) ^ 2 / (4 * (1 + h * P) ^ 2)) * (2 * h ^ 2 * P ^ 2)
  have hV₀_pos : 0 < V₀ := by dsimp only [V₀]; positivity
  rcases exists_linearIsometryEquiv_const_coord hn x with ⟨O, u, hOx, hu_coord⟩
  have hx_norm : ‖x‖ ^ 2 ≤ (n : ℝ) * P := mem_spcSet_iff.mp hx
  have hu_le : ∀ i : Fin n, u i ^ 2 ≤ P := fun i ↦ by
    rw [hu_coord i, div_le_iff₀ hn_pos]
    linarith
  have hlaw_x : p2pChannelKernel (awgnSingleKernel h) id x =
      (stdGaussian (EuclideanSpace ℝ (Fin n))).map
        (fun z : EuclideanSpace ℝ (Fin n) ↦
          WithLp.toLp 2 fun i : Fin n ↦ Real.sqrt h * x i + z i) := by
    rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (WithLp.measurable_toLp 2 _)]
    have hprod_map : (Measure.pi fun i : Fin n ↦
        (awgnSingleKernel h).comap (fun x' : EuclideanSpace ℝ (Fin n) ↦ x' (id i))
          ((measurable_pi_apply (id i)).comp (WithLp.measurable_ofLp 2 _)) x) =
        (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map
          (fun w : Fin n → ℝ ↦ fun i : Fin n ↦ Real.sqrt h * x i + w i) := by
      refine Measure.pi_eq fun t ht ↦ ?_
      have hmeas_shift : Measurable (fun w : Fin n → ℝ ↦ fun i : Fin n ↦ Real.sqrt h * x i + w i) :=
        by fun_prop
      rw [Measure.map_apply hmeas_shift (MeasurableSet.univ_pi ht)]
      have hpre_pi : (fun w : Fin n → ℝ ↦ fun i : Fin n ↦ Real.sqrt h * x i + w i) ⁻¹'
          Set.pi Set.univ t =
          Set.pi Set.univ (fun i : Fin n ↦ (fun z ↦ Real.sqrt h * x i + z) ⁻¹' t i) := by
        ext w; simp [Set.mem_pi]
      rw [hpre_pi, Measure.pi_pi]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Kernel.comap_apply, awgnSingleKernel_apply,
        ← Measure.map_apply (measurable_const_add _) (ht i),
        gaussianReal_map_const_add, zero_add]
      rfl
    rw [p2pChannelKernel_def, Kernel.map_apply _ (WithLp.measurable_toLp 2 _),
      kernelPi_apply, hprod_map,
      Measure.map_map (WithLp.measurable_toLp 2 _) (by fun_prop)]
    rfl
  have hsum_inv : ∀ z : EuclideanSpace ℝ (Fin n),
      (∑ i : Fin n, awgnSingleInfoDensity h P (x i) (Real.sqrt h * x i + z i)) =
      ∑ i : Fin n, awgnSingleInfoDensity h P (u i) (Real.sqrt h * u i + (O z) i) := by
    intro z
    simp_rw [awgnSingleInfoDensity_eq hh.le hP.le]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    congr 1
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hnorm_u : ∑ i : Fin n, u i ^ 2 = ∑ i : Fin n, x i ^ 2 := by
      rw [← EuclideanSpace.real_norm_sq_eq, ← EuclideanSpace.real_norm_sq_eq, ← hOx,
        LinearIsometryEquiv.norm_map]
    have hnorm_z : ∑ i : Fin n, (O z i) ^ 2 = ∑ i : Fin n, z i ^ 2 := by
      rw [← EuclideanSpace.real_norm_sq_eq, ← EuclideanSpace.real_norm_sq_eq,
        LinearIsometryEquiv.norm_map]
    have hinner : ∑ i : Fin n, u i * (O z i) = ∑ i : Fin n, x i * z i := by
      have hi := O.inner_map_map x z
      rw [hOx, PiLp.inner_apply, PiLp.inner_apply] at hi
      simpa [mul_comm] using hi
    have h1 : ∑ i : Fin n, h * u i ^ 2 = ∑ i : Fin n, h * x i ^ 2 := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, hnorm_u]
    have h2 : ∑ i : Fin n, 2 * Real.sqrt h * u i * O z i =
        ∑ i : Fin n, 2 * Real.sqrt h * x i * z i := by
      have : ∀ (y w : EuclideanSpace ℝ (Fin n)),
          ∑ i : Fin n, 2 * Real.sqrt h * y i * w i =
            (2 * Real.sqrt h) * ∑ i : Fin n, y i * w i :=
        fun y w ↦ by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [this u (O z), this x z, hinner]
    have h3 : ∑ i : Fin n, h * P * (O z i) ^ 2 = ∑ i : Fin n, h * P * z i ^ 2 := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, hnorm_z]
    rw [h1, h2, h3]
  have hmeas_sum_u : Measurable (fun z : EuclideanSpace ℝ (Fin n) ↦
      ∑ i : Fin n, awgnSingleInfoDensity h P (u i) (Real.sqrt h * u i + z i)) :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_awgnSingleInfoDensity h P (u i)).comp
        ((measurable_const_add _).comp
          ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)))
  have hmeas_block : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦
      infoDensityBase2 (blockAwgnDensity n h) (blockAwgnRefDensity n h P) x y) := by
    have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦
        infoDensityBase2 (blockAwgnDensity n h) (blockAwgnRefDensity n h P) x y) =
        fun y ↦ ∑ i : Fin n, awgnSingleInfoDensity h P (x i) (y i) := by
      ext y; exact blockAwgn_infoDensity_eq_sum n hh.le hP.le x y
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_awgnSingleInfoDensity h P (x i)).comp
        ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _))
  have hprob_eq : (p2pChannelKernel (awgnSingleKernel h) id x).real
      {y | infoDensityBase2 (blockAwgnDensity n h) (blockAwgnRefDensity n h P) x y ≤
        Real.logb 2 γ} =
      (stdGaussian (EuclideanSpace ℝ (Fin n))).real
        {z | (∑ i : Fin n, awgnSingleInfoDensity h P (u i) (Real.sqrt h * u i + z i)) ≤
          Real.logb 2 γ} := by
    rw [hlaw_x, measureReal_def,
      Measure.map_apply (by fun_prop) (measurableSet_le hmeas_block measurable_const)]
    have hpre : (fun z : EuclideanSpace ℝ (Fin n) ↦
        WithLp.toLp 2 fun i : Fin n ↦ Real.sqrt h * x i + z i) ⁻¹'
        {y | infoDensityBase2 (blockAwgnDensity n h) (blockAwgnRefDensity n h P) x y ≤
          Real.logb 2 γ} =
        O ⁻¹' {z | (∑ i : Fin n, awgnSingleInfoDensity h P (u i) (Real.sqrt h * u i + z i)) ≤
          Real.logb 2 γ} := by
      ext z
      simp only [Set.mem_preimage, Set.mem_ofPred_eq,
        blockAwgn_infoDensity_eq_sum n hh.le hP.le, hsum_inv z]
    rw [hpre, ← Measure.map_apply O.continuous.measurable
      (measurableSet_le hmeas_sum_u measurable_const), stdGaussian_map O, measureReal_def]
  let μ_Pi : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)
  let Z : ℕ → (Fin n → ℝ) → ℝ := fun j w ↦
    if hj : j < n then
      awgnSingleInfoDensity h P (u ⟨j, hj⟩) (Real.sqrt h * u ⟨j, hj⟩ + w ⟨j, hj⟩)
    else 0
  have hmeas_Z : ∀ j, Measurable (Z j) := fun j ↦ by
    dsimp only [Z]
    split_ifs with hj
    · exact (measurable_awgnSingleInfoDensity h P _).comp
        ((measurable_const_add _).comp (measurable_pi_apply (⟨j, hj⟩ : Fin n)))
    · exact measurable_const
  have hpi_eq : (stdGaussian (EuclideanSpace ℝ (Fin n))).real
      {z | (∑ i : Fin n, awgnSingleInfoDensity h P (u i) (Real.sqrt h * u i + z i)) ≤
        Real.logb 2 γ} =
      μ_Pi.real {w : Fin n → ℝ | (∑ j ∈ Finset.range n, Z j w) ≤ Real.logb 2 γ} := by
    rw [← map_pi_eq_stdGaussian, measureReal_def,
      Measure.map_apply (WithLp.measurable_toLp 2 _)
        (measurableSet_le hmeas_sum_u measurable_const), measureReal_def]
    congr 2
    refine Set.ext fun w ↦ ?_
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have hsum_eq : (∑ i : Fin n,
        awgnSingleInfoDensity h P (u i) (Real.sqrt h * u i + w i)) =
        ∑ j ∈ Finset.range n, Z j w := by
      rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ Z j w) n]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Z, i.isLt]
    rw [hsum_eq]
  have hindZ : iIndepFun ((Finset.range n).restrict Z) μ_Pi := by
    have hcoord : iIndepFun (fun i : Fin n ↦ fun w : Fin n → ℝ ↦ w i) μ_Pi :=
      iIndepFun_pi fun _ ↦ aemeasurable_id
    let emb : Finset.range n ↪ Fin n :=
      ⟨fun j ↦ ⟨j.1, Finset.mem_range.mp j.2⟩, fun a b h ↦ Subtype.ext (Fin.mk.inj h)⟩
    have hsub := hcoord.precomp emb.injective
    have heq : (Finset.range n).restrict Z =
        fun j : Finset.range n ↦
          (fun z : ℝ ↦ awgnSingleInfoDensity h P (u (emb j)) (Real.sqrt h * u (emb j) + z)) ∘
            (fun w : Fin n → ℝ ↦ w (emb j)) := by
      ext j w
      have hj : j.1 < n := Finset.mem_range.mp j.2
      have hemb : emb j = ⟨j.1, hj⟩ := rfl
      change Z j.1 w = awgnSingleInfoDensity h P (u (emb j)) (Real.sqrt h * u (emb j) + w (emb j))
      rw [hemb]
      simp [Z, hj]
    rw [heq]
    exact hsub.comp _ fun j ↦ (measurable_awgnSingleInfoDensity h P _).comp (measurable_const_add _)
  have hmean_j : ∀ j (hj : j < n), ∫ w, Z j w ∂μ_Pi =
      gaussianCap (h * P) +
        (Real.logb 2 (Real.exp 1) / (2 * (1 + h * P))) * h * (u ⟨j, hj⟩ ^ 2 - P) := by
    intro j hj
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) ⟨j, hj⟩
    let f₁ : ℝ → ℝ := fun z ↦
      awgnSingleInfoDensity h P (u ⟨j, hj⟩) (Real.sqrt h * u ⟨j, hj⟩ + z)
    have hcomp_eq : Z j = f₁ ∘ Function.eval ⟨j, hj⟩ := by
      ext w; simp [Z, hj, f₁]
    have hmap_int : ∫ z, f₁ z ∂(μ_Pi.map (Function.eval ⟨j, hj⟩)) =
        ∫ w, (f₁ ∘ Function.eval ⟨j, hj⟩) w ∂μ_Pi :=
      integral_map hmp.measurable.aemeasurable
        (by rw [hmp.map_eq]; exact ((measurable_awgnSingleInfoDensity h P _).comp
          (measurable_const_add _)).aestronglyMeasurable)
    rw [hcomp_eq, ← hmap_int, hmp.map_eq]
    exact awgnSingleInfoDensity_mean hh.le hP.le _
  have hvar_j : ∀ j (hj : j < n), ∫ w, (Z j w - ∫ w', Z j w' ∂μ_Pi) ^ 2 ∂μ_Pi =
      ((Real.logb 2 (Real.exp 1)) ^ 2 / (4 * (1 + h * P) ^ 2)) *
        (4 * h * u ⟨j, hj⟩ ^ 2 + 2 * h ^ 2 * P ^ 2) := by
    intro j hj
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) ⟨j, hj⟩
    rw [hmean_j j hj]
    let f₂ : ℝ → ℝ := fun z ↦
      (awgnSingleInfoDensity h P (u ⟨j, hj⟩) (Real.sqrt h * u ⟨j, hj⟩ + z) -
        (∫ z', awgnSingleInfoDensity h P (u ⟨j, hj⟩) (Real.sqrt h * u ⟨j, hj⟩ + z')
          ∂gaussianReal 0 1)) ^ 2
    have hcomp_eq : (fun w : Fin n → ℝ ↦
        (Z j w - (gaussianCap (h * P) +
          (Real.logb 2 (Real.exp 1) / (2 * (1 + h * P))) * h * (u ⟨j, hj⟩ ^ 2 - P))) ^ 2) =
        f₂ ∘ Function.eval ⟨j, hj⟩ := by
      ext w
      simp only [f₂, Z, hj, ↓reduceDIte, Function.comp_apply, Function.eval,
        awgnSingleInfoDensity_mean hh.le hP.le]
    have hmap_int : ∫ x, f₂ x ∂(μ_Pi.map (Function.eval ⟨j, hj⟩)) =
        ∫ w, (f₂ ∘ Function.eval ⟨j, hj⟩) w ∂μ_Pi :=
      integral_map hmp.measurable.aemeasurable
        (by
          rw [hmp.map_eq]
          exact (((measurable_awgnSingleInfoDensity h P _).comp
            (measurable_const_add _)).sub_const _).pow_const 2 |>.aestronglyMeasurable)
    rw [hcomp_eq, ← hmap_int, hmp.map_eq]
    exact awgnSingleInfoDensity_variance hh.le hP.le _
  have h3_j : ∀ j < n, Integrable (fun w ↦ |Z j w - ∫ w', Z j w' ∂μ_Pi| ^ 3) μ_Pi ∧
      (∫ w, |Z j w - ∫ w', Z j w' ∂μ_Pi| ^ 3 ∂μ_Pi) ≤ C₃ := by
    intro j hj
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) ⟨j, hj⟩
    rw [hmean_j j hj]
    let g₁ : ℝ → ℝ := fun z ↦
      |awgnSingleInfoDensity h P (u ⟨j, hj⟩) (Real.sqrt h * u ⟨j, hj⟩ + z) -
        (∫ z', awgnSingleInfoDensity h P (u ⟨j, hj⟩) (Real.sqrt h * u ⟨j, hj⟩ + z')
          ∂gaussianReal 0 1)| ^ 3
    have hg₁_int : Integrable g₁ (gaussianReal 0 1) :=
      integrable_awgnSingleInfoDensity_centered_cube hh.le hP.le hP.le (hu_le ⟨j, hj⟩)
    have hcomp_eq : (fun w : Fin n → ℝ ↦
        |Z j w - (gaussianCap (h * P) +
          (Real.logb 2 (Real.exp 1) / (2 * (1 + h * P))) * h * (u ⟨j, hj⟩ ^ 2 - P))| ^ 3) =
        g₁ ∘ Function.eval ⟨j, hj⟩ := by
      ext w
      simp only [g₁, Z, hj, ↓reduceDIte, Function.comp_apply, Function.eval,
        awgnSingleInfoDensity_mean hh.le hP.le]
    have hmap_int : ∫ x, g₁ x ∂(μ_Pi.map (Function.eval ⟨j, hj⟩)) =
        ∫ w, (g₁ ∘ Function.eval ⟨j, hj⟩) w ∂μ_Pi :=
      integral_map hmp.measurable.aemeasurable
        (by rw [hmp.map_eq]; exact hg₁_int.aestronglyMeasurable)
    refine ⟨?_, ?_⟩
    · rw [hcomp_eq]; exact hmp.integrable_comp_of_integrable hg₁_int
    · rw [hcomp_eq, ← hmap_int, hmp.map_eq]
      exact awgnSingleInfoDensity_third_moment_le hh.le hP.le hP.le (hu_le ⟨j, hj⟩)
  have hsum_u_eq : (∑ i : Fin n, u i ^ 2) = ‖x‖ ^ 2 := by
    simp_rw [hu_coord]
    simp [mul_div_cancel₀ _ hn_pos.ne']
  have hμ_eq : (∑ j ∈ Finset.range n, ∫ w, Z j w ∂μ_Pi) =
      (n : ℝ) * gaussianCap (h * P) -
        (n : ℝ) * (Real.logb 2 (Real.exp 1) / (2 * (1 + h * P))) * h *
          (P - ‖x‖ ^ 2 / (n : ℝ)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp_rw [fun i : Fin n ↦ hmean_j i.1 i.2]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hsum_u_eq]
    field_simp [hn_pos.ne']
    ring
  have hV_eq : (∑ j ∈ Finset.range n, ∫ w, (Z j w - ∫ w', Z j w' ∂μ_Pi) ^ 2 ∂μ_Pi) =
      (n : ℝ) * shellDisp (h * P) -
        (n : ℝ) * (((Real.logb 2 (Real.exp 1)) ^ 2 / (4 * (1 + h * P) ^ 2)) * (4 * h)) *
          (P - ‖x‖ ^ 2 / (n : ℝ)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp_rw [fun i : Fin n ↦ hvar_j i.1 i.2]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, hsum_u_eq]
    rw [shellDisp_def]
    field_simp [hn_pos.ne', h1hP.ne']
    ring
  have hV_ge_V₀ : (n : ℝ) * V₀ ≤
      (n : ℝ) * shellDisp (h * P) -
        (n : ℝ) * (((Real.logb 2 (Real.exp 1)) ^ 2 / (4 * (1 + h * P) ^ 2)) * (4 * h)) *
          (P - ‖x‖ ^ 2 / (n : ℝ)) := by
    rw [← hV_eq]
    rw [← Fin.sum_univ_eq_sum_range]
    simp_rw [fun i : Fin n ↦ hvar_j i.1 i.2]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, hsum_u_eq]
    have hv₀ : (n : ℝ) * V₀ = ((Real.logb 2 (Real.exp 1)) ^ 2 / (4 * (1 + h * P) ^ 2)) *
        ((n : ℝ) * (2 * h ^ 2 * P ^ 2)) := by dsimp only [V₀]; ring
    rw [hv₀]
    have hcoeff : 0 ≤ (Real.logb 2 (Real.exp 1)) ^ 2 / (4 * (1 + h * P) ^ 2) := by positivity
    have hnorm_nn : 0 ≤ ‖x‖ ^ 2 := sq_nonneg ‖x‖
    exact mul_le_mul_of_nonneg_left (by nlinarith) hcoeff
  have hV_pos : 0 < (n : ℝ) * shellDisp (h * P) -
      (n : ℝ) * (((Real.logb 2 (Real.exp 1)) ^ 2 / (4 * (1 + h * P) ^ 2)) * (4 * h)) *
        (P - ‖x‖ ^ 2 / (n : ℝ)) :=
    lt_of_lt_of_le (mul_pos hn_pos hV₀_pos) hV_ge_V₀
  refine ⟨hV_pos, ?_⟩
  rw [hprob_eq, hpi_eq]
  have hV_pos' : 0 < ∑ j ∈ Finset.range n, ∫ w, (Z j w - ∫ w', Z j w' ∂μ_Pi) ^ 2 ∂μ_Pi := by
    rw [hV_eq]; exact hV_pos
  have hBE := berryEsseen_sum_le_bounds Z (fun j _ ↦ hmeas_Z j)
    hindZ (fun j hj ↦ (h3_j j hj).1) hV_pos' (Real.logb 2 γ)
  have hBE_rhs : 27 * (∑ j ∈ Finset.range n, ∫ w, |Z j w - ∫ w', Z j w' ∂μ_Pi| ^ 3 ∂μ_Pi) /
      (Real.sqrt (∑ j ∈ Finset.range n, ∫ w, (Z j w - ∫ w', Z j w' ∂μ_Pi) ^ 2 ∂μ_Pi)) ^ 3 ≤
      awgnOutageConst h P / Real.sqrt n := by
    have hsum3 : (∑ j ∈ Finset.range n, ∫ w, |Z j w - ∫ w', Z j w' ∂μ_Pi| ^ 3 ∂μ_Pi) ≤
        (n : ℝ) * C₃ := by
      calc ∑ j ∈ Finset.range n, ∫ w, |Z j w - ∫ w', Z j w' ∂μ_Pi| ^ 3 ∂μ_Pi
          ≤ ∑ _j ∈ Finset.range n, C₃ := Finset.sum_le_sum fun j hj ↦
            (h3_j j (Finset.mem_range.mp hj)).2
        _ = (n : ℝ) * C₃ := by simp
    have hden : (Real.sqrt ((n : ℝ) * V₀)) ^ 3 ≤
        (Real.sqrt (∑ j ∈ Finset.range n, ∫ w, (Z j w - ∫ w', Z j w' ∂μ_Pi) ^ 2 ∂μ_Pi)) ^ 3 := by
      refine pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt ?_) 3
      rw [hV_eq]; exact hV_ge_V₀
    have hden_eq : (Real.sqrt ((n : ℝ) * V₀)) ^ 3 =
        ((n : ℝ) * Real.sqrt n) * (Real.sqrt V₀) ^ 3 := by
      rw [Real.sqrt_mul hn_pos.le, mul_pow,
        show (Real.sqrt n) ^ 3 = (n : ℝ) * Real.sqrt n by
          rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, Real.sq_sqrt hn_pos.le]]
    calc 27 * (∑ j ∈ Finset.range n, ∫ w, |Z j w - ∫ w', Z j w' ∂μ_Pi| ^ 3 ∂μ_Pi) /
          (Real.sqrt (∑ j ∈ Finset.range n, ∫ w, (Z j w - ∫ w', Z j w' ∂μ_Pi) ^ 2 ∂μ_Pi)) ^ 3
        ≤ 27 * ((n : ℝ) * C₃) / (Real.sqrt ((n : ℝ) * V₀)) ^ 3 := by gcongr
      _ = awgnOutageConst h P / Real.sqrt n := by
          rw [hden_eq]; dsimp only [awgnOutageConst, C₃, V₀]
          field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne',
            (Real.sqrt_pos.mpr hV₀_pos).ne']
  rw [hμ_eq, hV_eq] at hBE
  rw [hV_eq] at hBE_rhs
  have hlow := (abs_sub_le_iff.mp hBE).2
  linarith

/-! ### Single-user AWGN finite-blocklength converse (`\eqref{eq:m1_ub}`) -/

private lemma awgn_codeword_outage_gt_of_rate_exceeded {n : ℕ} (hn : 0 < n) {h P : ℝ}
    (hh : 0 < h) (hP : 0 < P) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ spcSet n P)
    {ε' γ : ℝ} (hε'₀ : 0 < ε') (hε'₁ : ε' < 1 / 2)
    (hR : (((Real.logb 2 (Real.exp 1)) ^ 2 / (4 * (1 + h * P) ^ 2)) * (4 * h)) *
        gaussianQInv ε' ≤
      Real.sqrt n * ((Real.logb 2 (Real.exp 1) / (2 * (1 + h * P))) * h *
        Real.sqrt (shellDisp (h * P))))
    (hgt : (n : ℝ) * gaussianCap (h * P) -
        Real.sqrt ((n : ℝ) * shellDisp (h * P)) * gaussianQInv ε' < Real.logb 2 γ) :
    ε' - awgnOutageConst h P / Real.sqrt n <
      (p2pChannelKernel (awgnSingleKernel h) id x).real
        {y | infoDensityBase2 (blockAwgnDensity n h) (blockAwgnRefDensity n h P) x y ≤
          Real.logb 2 γ} := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hV_pos : 0 < shellDisp (h * P) := shellDisp_pos (mul_pos hh hP)
  have hQ_pos : 0 < gaussianQInv ε' := gaussianQInv_pos hε'₀ hε'₁
  have hbe := awgn_spc_outage_lower_bound hn hh hP hx γ
  dsimp only at hbe
  rcases hbe with ⟨hVx_pos, hbe_prob⟩
  set Δ : ℝ := P - ‖x‖ ^ 2 / (n : ℝ)
  set A_h : ℝ := (Real.logb 2 (Real.exp 1) / (2 * (1 + h * P))) * h
  set B_v : ℝ := ((Real.logb 2 (Real.exp 1)) ^ 2 / (4 * (1 + h * P) ^ 2)) * (4 * h)
  set μ_x : ℝ := (n : ℝ) * gaussianCap (h * P) - (n : ℝ) * A_h * Δ
  set V_x : ℝ := (n : ℝ) * shellDisp (h * P) - (n : ℝ) * B_v * Δ
  have hΔ_nn : 0 ≤ Δ := by
    have hxm : ‖x‖ ^ 2 ≤ (n : ℝ) * P := mem_spcSet_iff.mp hx
    dsimp only [Δ]; rw [sub_nonneg, div_le_iff₀ hn_pos]; linarith
  have hBv_nn : 0 ≤ B_v := by dsimp only [B_v]; positivity
  have hVx_le : V_x ≤ (n : ℝ) * shellDisp (h * P) := by
    dsimp only [V_x]; nlinarith [mul_nonneg hn_pos.le hBv_nn]
  have hden_pos : 0 < Real.sqrt ((n : ℝ) * shellDisp (h * P)) :=
    Real.sqrt_pos.mpr (mul_pos hn_pos hV_pos)
  have hsq_id : (Real.sqrt ((n : ℝ) * shellDisp (h * P)) - Real.sqrt V_x) *
      (Real.sqrt ((n : ℝ) * shellDisp (h * P)) + Real.sqrt V_x) =
      (n : ℝ) * B_v * Δ := by
    have h1 := Real.sq_sqrt (mul_pos hn_pos hV_pos).le
    have h2 := Real.sq_sqrt hVx_pos.le
    dsimp only [V_x] at h2 ⊢
    nlinarith
  have hdiff_le : Real.sqrt ((n : ℝ) * shellDisp (h * P)) - Real.sqrt V_x ≤
      ((n : ℝ) * B_v * Δ) / Real.sqrt ((n : ℝ) * shellDisp (h * P)) := by
    rw [le_div_iff₀ hden_pos]
    calc (Real.sqrt ((n : ℝ) * shellDisp (h * P)) - Real.sqrt V_x) *
          Real.sqrt ((n : ℝ) * shellDisp (h * P))
        ≤ (Real.sqrt ((n : ℝ) * shellDisp (h * P)) - Real.sqrt V_x) *
            (Real.sqrt ((n : ℝ) * shellDisp (h * P)) + Real.sqrt V_x) :=
          mul_le_mul_of_nonneg_left
            (by linarith [Real.sqrt_nonneg V_x])
            (sub_nonneg.mpr (Real.sqrt_le_sqrt hVx_le))
      _ = (n : ℝ) * B_v * Δ := hsq_id
  have hsqrt_diff :
      (Real.sqrt ((n : ℝ) * shellDisp (h * P)) - Real.sqrt V_x) * gaussianQInv ε' ≤
        (n : ℝ) * A_h * Δ := by
    calc (Real.sqrt ((n : ℝ) * shellDisp (h * P)) - Real.sqrt V_x) * gaussianQInv ε'
        ≤ (((n : ℝ) * B_v * Δ) / Real.sqrt ((n : ℝ) * shellDisp (h * P))) * gaussianQInv ε' :=
          mul_le_mul_of_nonneg_right hdiff_le hQ_pos.le
      _ ≤ (n : ℝ) * A_h * Δ := by
          rw [Real.sqrt_mul hn_pos.le, div_mul_eq_mul_div, div_le_iff₀
            (mul_pos (Real.sqrt_pos.mpr hn_pos) (Real.sqrt_pos.mpr hV_pos))]
          have hsq_n : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
          calc (n : ℝ) * B_v * Δ * gaussianQInv ε'
              = (n : ℝ) * Δ * (B_v * gaussianQInv ε') := by ring
            _ ≤ (n : ℝ) * Δ * (Real.sqrt n * (A_h * Real.sqrt (shellDisp (h * P)))) :=
                mul_le_mul_of_nonneg_left hR (mul_nonneg hn_pos.le hΔ_nn)
            _ = (Real.sqrt n * Real.sqrt n) * A_h * Δ *
                  (Real.sqrt n * Real.sqrt (shellDisp (h * P))) := by rw [hsq_n]; ring
            _ = (n : ℝ) * A_h * Δ * (Real.sqrt n * Real.sqrt (shellDisp (h * P))) := by
                rw [hsq_n]
  have harg_lt : (μ_x - Real.logb 2 γ) / Real.sqrt V_x < gaussianQInv ε' := by
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr hVx_pos)]
    dsimp only [μ_x]
    linarith
  have hq_gt : ε' < gaussianQ ((μ_x - Real.logb 2 γ) / Real.sqrt V_x) := by
    rw [← gaussianQ_gaussianQInv hε'₀ (by linarith)]
    exact strictAnti_gaussianQ harg_lt
  have hμ_eq : (n : ℝ) * gaussianCap (h * P) -
      (n : ℝ) * (Real.logb 2 (Real.exp 1) / (2 * (1 + h * P))) * h * Δ = μ_x := by
    dsimp only [μ_x, A_h]; ring
  rw [hμ_eq] at hbe_prob
  linarith

/-- **Single-User AWGN Finite-Blocklength Converse (`\eqref{eq:m1_ub}`, `main.tex:183, 389`)**:
for any $h > 0$, $\mathsf{P} > 0$, and $\varepsilon \in (0, 1/2)$, there exist constants
$C_0 \ge 0$ and $N_0 \ge 1$ depending only on $(h, \mathsf{P}, \varepsilon)$ such that every
$(n, \mathsf{M}, \mathcal{F}_{\mathrm{max}}^n(\mathsf{P}))$-code with $n \ge N_0$ and average
error probability at most $\varepsilon$ satisfies
$$\log_2 \mathsf{M} \le n \mathsf{C}(h\mathsf{P}) - \sqrt{n \mathsf{V}(h\mathsf{P})}
Q^{-1}(\varepsilon) + \frac{1}{2}\log_2 n + C_0.$$ -/
theorem singleUser_awgn_converse {h P ε : ℝ} (hh : 0 < h) (hP : 0 < P)
    (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) :
    ∃ (C₀ : ℝ) (N₀ : ℕ), 0 ≤ C₀ ∧ 1 ≤ N₀ ∧
      ∀ {n M : ℕ}, N₀ ≤ n →
        ∀ (code : P2PCode n M (spcSet n P)),
          p2pErrProb (p2pChannelKernel (awgnSingleKernel h) id) code ≤ ε →
            Real.logb 2 M ≤ (n : ℝ) * gaussianCap (h * P) -
              Real.sqrt ((n : ℝ) * shellDisp (h * P)) * gaussianQInv ε +
              (1 / 2) * Real.logb 2 n + C₀ := by
  let B_bar : ℝ := awgnOutageConst h P + 1
  have hB_pos : 0 < B_bar := by
    have := awgnOutageConst_nonneg hh.le hP.le
    dsimp only [B_bar]; linarith
  let a : ℝ := ε / 2
  let b : ℝ := (ε + 1 / 2) / 2
  have ha : 0 < a := by dsimp only [a]; linarith
  have hab : a ≤ b := by dsimp only [a, b]; linarith
  have hb : b < 1 := by dsimp only [b]; linarith
  rcases exists_lipschitz_gaussianQInv ha hab hb with ⟨L, hL_pos, hLip⟩
  let δ_margin : ℝ := min (ε / 2) ((1 / 2 - ε) / 2)
  have hδ_pos : 0 < δ_margin := lt_min (by linarith) (by linarith)
  let A_h : ℝ := (Real.logb 2 (Real.exp 1) / (2 * (1 + h * P))) * h
  let B_v : ℝ := ((Real.logb 2 (Real.exp 1)) ^ 2 / (4 * (1 + h * P) ^ 2)) * (4 * h)
  have hAh_pos : 0 < A_h := by
    have hlog := Real.logb_pos one_lt_two (Real.one_lt_exp_iff.mpr zero_lt_one)
    dsimp only [A_h]; positivity
  have hBv_pos : 0 < B_v := by
    have hlog := Real.logb_pos one_lt_two (Real.one_lt_exp_iff.mpr zero_lt_one)
    dsimp only [B_v]; positivity
  have hV_pos : 0 < shellDisp (h * P) := shellDisp_pos (mul_pos hh hP)
  have hQa_pos : 0 < gaussianQInv a := gaussianQInv_pos ha (by dsimp only [a]; linarith)
  let R_pow : ℝ := (B_v * gaussianQInv a) / (A_h * Real.sqrt (shellDisp (h * P)))
  have hR_nn : 0 ≤ R_pow := by dsimp only [R_pow]; positivity
  let N₀ : ℕ := max 1 (max (Nat.ceil ((B_bar / δ_margin) ^ 2) + 1) (Nat.ceil (R_pow ^ 2) + 1))
  refine ⟨L * B_bar * Real.sqrt (shellDisp (h * P)), N₀, by positivity, le_max_left _ _, ?_⟩
  intro n M hn code hcode
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr ((le_max_left 1 _).trans hn)
  have hM : 0 < M := (Nat.zero_le _).trans_lt (code.dec 0).isLt
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hB_sqrt_le : B_bar / Real.sqrt n ≤ δ_margin := by
    have hn_ge : (B_bar / δ_margin) ^ 2 < n := by
      have hceil : (B_bar / δ_margin) ^ 2 ≤ Nat.ceil ((B_bar / δ_margin) ^ 2) := Nat.le_ceil _
      have hnat : Nat.ceil ((B_bar / δ_margin) ^ 2) + 1 ≤ n :=
        (le_max_left _ _).trans ((le_max_right _ _).trans hn)
      have hnat_r : (Nat.ceil ((B_bar / δ_margin) ^ 2) : ℝ) + 1 ≤ n := by exact_mod_cast hnat
      linarith
    have hsqrt_gt : B_bar / δ_margin < Real.sqrt n := by
      rw [← Real.sqrt_sq (div_nonneg hB_pos.le hδ_pos.le)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hn_ge
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hn_pos)]
    rw [div_lt_iff₀ hδ_pos] at hsqrt_gt
    linarith
  have hR_sqrt_le : R_pow ≤ Real.sqrt n := by
    have hn_ge : R_pow ^ 2 < n := by
      have hceil : R_pow ^ 2 ≤ Nat.ceil (R_pow ^ 2) := Nat.le_ceil _
      have hnat : Nat.ceil (R_pow ^ 2) + 1 ≤ n :=
        (le_max_right _ _).trans ((le_max_right _ _).trans hn)
      have hnat_r : (Nat.ceil (R_pow ^ 2) : ℝ) + 1 ≤ n := by exact_mod_cast hnat
      linarith
    rw [← Real.sqrt_sq hR_nn]
    exact (Real.sqrt_lt_sqrt (sq_nonneg _) hn_ge).le
  let γ : ℝ := (M : ℝ) / Real.sqrt n
  have hγ_pos : 0 < γ := div_pos hM_pos (Real.sqrt_pos.mpr hn_pos)
  have h1hP : 0 < 1 + h * P := by positivity
  have hv_ne : Real.toNNReal (1 + h * P) ≠ 0 := (Real.toNNReal_pos.mpr h1hP).ne'
  have hHayashi := hayashi_info_spectrum_converse
    (μ := blockVolume n)
    (p := blockAwgnDensity n h) (q := blockAwgnRefDensity n h P)
    (fun x ↦ Finset.measurable_prod Finset.univ fun i _ ↦
      (measurable_gaussianPDFReal _ _).comp
        ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)))
    (Finset.measurable_prod Finset.univ fun i _ ↦
      (measurable_gaussianPDFReal _ _).comp
        ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)))
    (fun x y ↦ Finset.prod_nonneg fun i _ ↦ gaussianPDFReal_nonneg _ _ _)
    (fun y ↦ Finset.prod_pos fun i _ ↦ gaussianPDFReal_pos _ _ _ hv_ne)
    (p2pChannelKernel_awgn_eq_withDensity n h)
    (blockAwgnRefMeasure_eq_withDensity n hh.le hP.le)
    hM code.enc code.dec_measurable hγ_pos
  rw [← p2pErrProb_def] at hHayashi
  have hγ_div : γ / (M : ℝ) = 1 / Real.sqrt n := by
    dsimp only [γ]; field_simp [hM_pos.ne']
  have hOut_avg : ((∑ m : Fin M, (p2pChannelKernel (awgnSingleKernel h) id (code.enc m)).real
      {y | infoDensityBase2 (blockAwgnDensity n h) (blockAwgnRefDensity n h P)
        (code.enc m) y ≤ Real.logb 2 γ}) / (M : ℝ)) ≤
      ε + 1 / Real.sqrt n := by
    linarith [hcode, hHayashi, hγ_div]
  let ε' : ℝ := ε + B_bar / Real.sqrt n
  have hε'_mem : ε' ∈ Set.Icc a b := by
    refine ⟨?_, ?_⟩
    · have : 0 ≤ B_bar / Real.sqrt n := by positivity
      dsimp only [ε', a]; linarith
    · have : B_bar / Real.sqrt n ≤ (1 / 2 - ε) / 2 := hB_sqrt_le.trans (min_le_right _ _)
      dsimp only [ε', b]; linarith
  have hε_mem : ε ∈ Set.Icc a b := ⟨by dsimp only [a]; linarith, by dsimp only [b]; linarith⟩
  have hε'_pos : 0 < ε' := ha.trans_le hε'_mem.1
  have hε'_lt_half : ε' < 1 / 2 := hε'_mem.2.trans_lt (by dsimp only [b]; linarith)
  have hQε'_le_Qa : gaussianQInv ε' ≤ gaussianQInv a :=
    antitoneOn_gaussianQInv ⟨ha, by dsimp only [a]; linarith⟩
      ⟨hε'_pos, by linarith⟩ hε'_mem.1
  have hR_cond : B_v * gaussianQInv ε' ≤ Real.sqrt n * (A_h * Real.sqrt (shellDisp (h * P))) := by
    have hR_mul : B_v * gaussianQInv a ≤
        Real.sqrt n * (A_h * Real.sqrt (shellDisp (h * P))) := by
      have := (div_le_iff₀ (mul_pos hAh_pos (Real.sqrt_pos.mpr hV_pos))).mp hR_sqrt_le
      linarith
    exact (mul_le_mul_of_nonneg_left hQε'_le_Qa hBv_pos.le).trans hR_mul
  have hγ_bound : Real.logb 2 γ ≤
      (n : ℝ) * gaussianCap (h * P) -
        Real.sqrt ((n : ℝ) * shellDisp (h * P)) * gaussianQInv ε' := by
    by_contra hgt
    push Not at hgt
    have hsum_gt : (M : ℝ) * (ε' - awgnOutageConst h P / Real.sqrt n) <
        ∑ m : Fin M, (p2pChannelKernel (awgnSingleKernel h) id (code.enc m)).real
          {y | infoDensityBase2 (blockAwgnDensity n h) (blockAwgnRefDensity n h P)
            (code.enc m) y ≤ Real.logb 2 γ} := by
      have hnonempty : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
      calc (M : ℝ) * (ε' - awgnOutageConst h P / Real.sqrt n)
          = ∑ _m : Fin M, (ε' - awgnOutageConst h P / Real.sqrt n) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ < _ := Finset.sum_lt_sum_of_nonempty hnonempty fun m _ ↦
              awgn_codeword_outage_gt_of_rate_exceeded ((le_max_left 1 _).trans hn) hh hP
                (code.enc_mem m) hε'_pos hε'_lt_half hR_cond hgt
    have havg_gt := (lt_div_iff₀' hM_pos).mpr hsum_gt
    dsimp only [ε', B_bar] at havg_gt
    linarith [add_div (awgnOutageConst h P) 1 (Real.sqrt n)]
  have hlip_bound := hLip ε' hε'_mem ε hε_mem
  have habs_ε : |ε' - ε| = B_bar / Real.sqrt n := by
    have : ε' - ε = B_bar / Real.sqrt n := by dsimp only [ε']; ring
    rw [this, abs_of_nonneg (by positivity)]
  have hqinv_sub : gaussianQInv ε - L * (B_bar / Real.sqrt n) ≤ gaussianQInv ε' := by
    have := (abs_sub_le_iff.mp hlip_bound).2
    rw [habs_ε] at this
    linarith
  have hden_pos : 0 < Real.sqrt ((n : ℝ) * shellDisp (h * P)) :=
    Real.sqrt_pos.mpr (mul_pos hn_pos hV_pos)
  have hmul : (gaussianQInv ε - L * (B_bar / Real.sqrt n)) *
      Real.sqrt ((n : ℝ) * shellDisp (h * P)) ≤
      gaussianQInv ε' * Real.sqrt ((n : ℝ) * shellDisp (h * P)) :=
    mul_le_mul_of_nonneg_right hqinv_sub hden_pos.le
  have hsqrt_cancel : (L * (B_bar / Real.sqrt n)) * Real.sqrt ((n : ℝ) * shellDisp (h * P)) =
      L * B_bar * Real.sqrt (shellDisp (h * P)) := by
    rw [Real.sqrt_mul hn_pos.le]
    field_simp [(Real.sqrt_pos.mpr hn_pos).ne']
  have hlog_γ : Real.logb 2 γ = Real.logb 2 M - (1 / 2) * Real.logb 2 n := by
    dsimp only [γ]
    rw [Real.logb_div hM_pos.ne' (Real.sqrt_pos.mpr hn_pos).ne', Real.sqrt_eq_rpow]
    simp only [Real.logb, Real.log_rpow hn_pos]
    ring
  linarith

end Papers.arxiv_2202_02110
