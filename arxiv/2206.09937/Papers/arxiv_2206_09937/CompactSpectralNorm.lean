module

/- Source paper attribution (adapted work):
Author: Thomas Ransford.
Title: "The norm of the resolvent of the Volterra operator",
arXiv:2206.09937 (v2, 25 July 2022), https://arxiv.org/abs/2206.09937
Copyright (c) 2022 Thomas Ransford. Licensed under Creative Commons Attribution 4.0
International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Provided without warranties (CC BY 4.0, Section 5 disclaimer of warranties).
Adaptation notice: This Lean 4 formalization is an AI-generated adaptation of the
source preprint; Thomas Ransford does not endorse this adaptation (no endorsement). -/

public import PaperLib.Analysis.IntegralEquation.ClassicalVolterra

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.Schmidt
import TauCeti.Analysis.InnerProductSpace.Spectral.CompactNormal

/-!
# Unitary Symmetries and Compact Spectral Reduction for the Volterra Resolvent Norm

Let $V \colon L^2([0, 1]; \mathbb{C}) \to L^2([0, 1]; \mathbb{C})$ denote the classical Volterra
operator $(Vf)(x) = \int_0^x f(t)\,dt$ (`MeasureTheory.volterraL2CLM ℂ`). This module establishes
the operator-theoretic and spectral foundations for computing the exact operator norm
$\|(V - \mu I)^{-1}\|$ for $\mu \in \mathbb{C} \setminus \{0\}$:

1. **Resolvent norm bridge**: for every $\mu \in \mathbb{C}$, the norm of the algebra resolvent
   $(\mu I - V)^{-1}$ coincides with $\|(V - \mu I)^{-1}\|$.
2. **Time-reversal conjugation symmetry**: conjugating by the time-reversal unitary involution
   $(Uf)(x) = f(1 - x)$ identifies $(V - \mu I)^{-1}$ with
   $U^{-1} ((V - \overline{\mu} I)^{-1})^* U$ for $\mu \ne 0$, yielding
   $\|(V - \overline{\mu} I)^{-1}\| = \|(V - \mu I)^{-1}\|$ for all $\mu \in \mathbb{C}$.
3. **Pedersen's exponential modulation identity**: conjugating by the multiplication unitary
   $(W_\tau f)(x) = e^{i\tau x} f(x)$ for $\tau \in \mathbb{R}$ intertwines $V$ via
   $V W_\tau (I + i\tau V) = W_\tau V$, yielding
   $(I - i\tau V)^{-1} = W_\tau (I + i\tau V) W_\tau^{-1}$ and
   $\|(I - i\tau V)^{-1}\| = \|I + i\tau V\|$.
4. **Compact self-adjoint spectral reduction**: for $\mu \in \mathbb{C} \setminus \{0\}$,
   $(V - \mu I)^* (V - \mu I) = |\mu|^2 I + K_\mu$ where
   $K_\mu = V^* V - \mu V^* - \overline{\mu} V$ is compact and self-adjoint on the
   infinite-dimensional Hilbert space $L^2([0, 1]; \mathbb{C})$. Expanding in an orthonormal
   Hilbert basis of eigenvectors of $K_\mu$ shows that $\|(V - \mu I)^{-1}\| = 1 / \sqrt{\lambda}$
   whenever $(V - \mu I)^* (V - \mu I)$ admits a minimum eigenvalue $\lambda \in (0, |\mu|^2)$,
   and $\|(V - \mu I)^{-1}\| = 1 / |\mu|$ when no eigenvalue lies in $(0, |\mu|^2)$.

## Main declarations

* `Papers.arxiv_2206_09937.norm_resolvent_volterraL2CLM_eq`:
  $\|(\mu I - V)^{-1}\| = \|(V - \mu I)^{-1}\|$ for all $\mu \in \mathbb{C}$.
* `Papers.arxiv_2206_09937.volterraL2CLM_sub_inv_eq_unitIccRev_conj`,
  `Papers.arxiv_2206_09937.norm_volterraL2CLM_sub_inv_conj`: time-reversal unitary conjugation
  of $(V - \mu I)^{-1}$ and reflection symmetry $\mu \mapsto \overline{\mu}$ of its operator norm.
* `Papers.arxiv_2206_09937.memLp_expMod_unitIcc`,
  `Papers.arxiv_2206_09937.unitIccExpModLIE`,
  `Papers.arxiv_2206_09937.unitIccExpModLIE_def`,
  `Papers.arxiv_2206_09937.coeFn_unitIccExpModLIE`,
  `Papers.arxiv_2206_09937.unitIccExpModLIE_symm`,
  `Papers.arxiv_2206_09937.unitIccExpModLIE_zero`,
  `Papers.arxiv_2206_09937.unitIccExpModLIE_apply_apply`,
  `Papers.arxiv_2206_09937.volterraL2CLM_comp_unitIccExpModLIE_comp_one_add`,
  `Papers.arxiv_2206_09937.one_sub_imag_smul_volterraL2CLM_inv_eq_conj`,
  `Papers.arxiv_2206_09937.norm_one_sub_imag_smul_volterraL2CLM_inv_eq`: exponential modulation
  unitary $W_\tau$, Volterra intertwining relation, and Pedersen's conjugation and norm
  identities.
* `Papers.arxiv_2206_09937.norm_volterraL2CLM_sub_inv_of_min_eigenvalue`,
  `Papers.arxiv_2206_09937.norm_volterraL2CLM_sub_inv_of_no_eigenvalue_lt`: exact reduction of
  $\|(V - \mu I)^{-1}\|$ to the eigenvalues of $(V - \mu I)^* (V - \mu I)$ in $(0, |\mu|^2)$.

## Source correspondence

* `manuscript.tex` (`arXiv:2206.09937v2`):
  - Section 1:
    `Papers.arxiv_2206_09937.norm_resolvent_volterraL2CLM_eq`.
  - Section 3, Remark (1), lines 184–192:
    `Papers.arxiv_2206_09937.volterraL2CLM_sub_inv_eq_unitIccRev_conj`,
    `Papers.arxiv_2206_09937.norm_volterraL2CLM_sub_inv_conj`.
  - Section 3, Remark (3), lines 230–239:
    `Papers.arxiv_2206_09937.unitIccExpModLIE`,
    `Papers.arxiv_2206_09937.volterraL2CLM_comp_unitIccExpModLIE_comp_one_add`,
    `Papers.arxiv_2206_09937.one_sub_imag_smul_volterraL2CLM_inv_eq_conj`,
    `Papers.arxiv_2206_09937.norm_one_sub_imag_smul_volterraL2CLM_inv_eq`.
  - Section 4, spectral reduction lines 277–286:
    `Papers.arxiv_2206_09937.norm_volterraL2CLM_sub_inv_of_min_eigenvalue`,
    `Papers.arxiv_2206_09937.norm_volterraL2CLM_sub_inv_of_no_eigenvalue_lt`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_09937

open Filter Set intervalIntegral MeasureTheory
open scoped ENNReal Ring Topology InnerProductSpace ComplexConjugate

/-! ### 1. Resolvent norm bridge and isometric conjugation helper -/

section ResolventBridge

private lemma inverse_neg_eq {R : Type*} [Ring R] (x : R) : (-x)⁻¹ʳ = -x⁻¹ʳ := by
  by_cases hx : IsUnit x
  · have hmul : -x⁻¹ʳ = 1 * (-x)⁻¹ʳ :=
      (Ring.eq_mul_inverse_iff_mul_eq (-x⁻¹ʳ) 1 (-x) hx.neg).2
        (by rw [neg_mul_neg, Ring.inverse_mul_cancel x hx])
    rw [one_mul] at hmul
    exact hmul.symm
  · rw [Ring.inverse_non_unit (-x) (fun h ↦ hx (neg_neg x ▸ h.neg)), Ring.inverse_non_unit x hx,
      neg_zero]

private lemma norm_linearIsometryEquiv_conj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (e₁ e₂ : E ≃ₗᵢ[ℂ] E) (A : E →L[ℂ] E) :
    ‖e₁.toContinuousLinearEquiv.toContinuousLinearMap ∘L A ∘L
      e₂.toContinuousLinearEquiv.toContinuousLinearMap‖ = ‖A‖ := by
  have hle : ∀ (u₁ u₂ : E ≃ₗᵢ[ℂ] E) (B : E →L[ℂ] E),
      ‖u₁.toContinuousLinearEquiv.toContinuousLinearMap ∘L B ∘L
        u₂.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ ‖B‖ := fun u₁ u₂ B ↦
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun x ↦ by
      simpa only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.norm_map] using B.le_opNorm (u₂ x)
  refine le_antisymm (hle e₁ e₂ A) ?_
  have hback := hle e₁.symm e₂.symm
    (e₁.toContinuousLinearEquiv.toContinuousLinearMap ∘L A ∘L
      e₂.toContinuousLinearEquiv.toContinuousLinearMap)
  have heq : e₁.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
      (e₁.toContinuousLinearEquiv.toContinuousLinearMap ∘L A ∘L
        e₂.toContinuousLinearEquiv.toContinuousLinearMap) ∘L
      e₂.symm.toContinuousLinearEquiv.toContinuousLinearMap = A := by
    ext x
    simp
  rwa [heq] at hback

/-- For every $\mu \in \mathbb{C}$, the operator norm of the algebra resolvent $(\mu I - V)^{-1}$
of the classical Volterra operator equals $\|(V - \mu I)^{-1}\|$. -/
theorem norm_resolvent_volterraL2CLM_eq (μ : ℂ) :
    ‖resolvent (volterraL2CLM ℂ) μ‖ =
      ‖(volterraL2CLM ℂ -
        μ • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure))⁻¹ʳ‖ := by
  change ‖(algebraMap ℂ _ μ - volterraL2CLM ℂ)⁻¹ʳ‖ = _
  rw [Algebra.algebraMap_eq_smul_one, ← neg_sub (volterraL2CLM ℂ), inverse_neg_eq, norm_neg]

end ResolventBridge

/-! ### 2. Time-reversal unitary conjugation of Volterra resolvents -/

section TimeReversalResolvent

/-- For every $\mu \in \mathbb{C} \setminus \{0\}$, the inverse $(V - \mu I)^{-1}$ equals the
time-reversal unitary conjugate $U^{-1} ((V - \overline{\mu} I)^{-1})^* U$. -/
theorem volterraL2CLM_sub_inv_eq_unitIccRev_conj {μ : ℂ} (hμ : μ ≠ 0) :
    (volterraL2CLM ℂ -
        μ • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure))⁻¹ʳ =
      (unitIccRevLIE ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        ((volterraL2CLM ℂ -
          star μ • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure))⁻¹ʳ).adjoint ∘L
        (unitIccRevLIE ℂ).toContinuousLinearEquiv.toContinuousLinearMap := by
  set I₁ : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure := 1
  set U : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure :=
    (unitIccRevLIE ℂ).toContinuousLinearEquiv.toContinuousLinearMap
  set U_inv : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure :=
    (unitIccRevLIE ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap
  set S : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure := volterraL2CLM ℂ - star μ • I₁
  have hU_mul : U * U_inv = 1 := by ext f; simp [U, U_inv]
  have hU_inv_mul : U_inv * U = 1 := by ext f; simp [U, U_inv]
  have hT_unit : IsUnit (volterraL2CLM ℂ - μ • I₁) := isUnit_volterraL2CLM_sub_smul hμ
  have hS_unit : IsUnit S := isUnit_volterraL2CLM_sub_smul (star_ne_zero.2 hμ)
  have hS_star : star S * star (S⁻¹ʳ) = 1 := by
    rw [← star_mul, Ring.inverse_mul_cancel S hS_unit, star_one]
  have hV_conj : volterraL2CLM ℂ - μ • I₁ = U_inv * star S * U := by
    have hV : volterraL2CLM ℂ = U_inv * star (volterraL2CLM ℂ) * U := by
      simpa only [U, U_inv, ContinuousLinearMap.mul_def, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.comp_assoc] using volterraL2CLM_eq_unitIccRev_adjoint ℂ
    have hstarS : star S = star (volterraL2CLM ℂ) - μ • I₁ := by
      simp [S, I₁, star_sub, star_smul]
    rw [hstarS, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, hU_inv_mul, ← hV]
  set R : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure := U_inv * star (S⁻¹ʳ) * U
  have hmul : (volterraL2CLM ℂ - μ • I₁) * R = 1 := by
    calc (volterraL2CLM ℂ - μ • I₁) * R
        = (U_inv * star S * U) * (U_inv * star (S⁻¹ʳ) * U) := by rw [hV_conj]
      _ = U_inv * (star S * ((U * U_inv) * star (S⁻¹ʳ))) * U := by noncomm_ring
      _ = 1 := by rw [hU_mul, one_mul, hS_star, mul_one, hU_inv_mul]
  have hinv : R = (volterraL2CLM ℂ - μ • I₁)⁻¹ʳ := by
    calc R = (volterraL2CLM ℂ - μ • I₁)⁻¹ʳ * ((volterraL2CLM ℂ - μ • I₁) * R) :=
          (Ring.inverse_mul_cancel_left _ R hT_unit).symm
      _ = (volterraL2CLM ℂ - μ • I₁)⁻¹ʳ := by rw [hmul, mul_one]
  simpa only [R, U, U_inv, S, I₁, ContinuousLinearMap.mul_def, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.comp_assoc] using hinv.symm

/-- Conjugation symmetry of the Volterra resolvent norm:
$\|(V - \overline{\mu} I)^{-1}\| = \|(V - \mu I)^{-1}\|$ for every $\mu \in \mathbb{C}$. -/
theorem norm_volterraL2CLM_sub_inv_conj (μ : ℂ) :
    ‖(volterraL2CLM ℂ -
        star μ • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure))⁻¹ʳ‖ =
      ‖(volterraL2CLM ℂ -
        μ • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure))⁻¹ʳ‖ := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · rw [star_zero]
  · rw [volterraL2CLM_sub_inv_eq_unitIccRev_conj hμ, norm_linearIsometryEquiv_conj,
      LinearIsometryEquiv.norm_map]

end TimeReversalResolvent

/-! ### 3. Pedersen's exponential unitary conjugation -/

section ExponentialModulation

private lemma norm_exp_I_mul_ofReal_mul_ofReal (τ x : ℝ) :
    ‖Complex.exp (Complex.I * (τ : ℂ) * (x : ℂ))‖ = 1 := by
  rw [show Complex.I * (τ : ℂ) * (x : ℂ) = ((τ * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- Pointwise exponential modulation $x \mapsto e^{i \tau x} f(x)$ preserves
$L^2([0, 1]; \mathbb{C})$ for every $\tau \in \mathbb{R}$. -/
theorem memLp_expMod_unitIcc (τ : ℝ) (f : Lp ℂ 2 unitIccMeasure) :
    MemLp (fun x : ℝ ↦ Complex.exp (Complex.I * (τ : ℂ) * (x : ℂ)) * f x) 2 unitIccMeasure := by
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ Complex.exp (Complex.I * (τ : ℂ) * (x : ℂ)) * f x) unitIccMeasure :=
    ((by fun_prop : Continuous fun x : ℝ ↦
      Complex.exp (Complex.I * (τ : ℂ) * (x : ℂ))).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable f)
  have hnorm : ∀ x : ℝ, ‖Complex.exp (Complex.I * (τ : ℂ) * (x : ℂ)) * f x‖ = ‖f x‖ := fun x ↦ by
    rw [norm_mul, norm_exp_I_mul_ofReal_mul_ofReal, one_mul]
  rw [MemLp, eLpNorm_congr_norm_ae hmeas (Lp.aestronglyMeasurable f) (.of_forall hnorm)]
  exact Lp.eLpNorm_lt_top f

private lemma expMod_toLp_left_inv (τ₁ τ₂ : ℝ) (hτ : τ₁ + τ₂ = 0)
    (f : Lp ℂ 2 unitIccMeasure) :
    (memLp_expMod_unitIcc τ₁
      ((memLp_expMod_unitIcc τ₂ f).toLp
        (fun x : ℝ ↦ Complex.exp (Complex.I * (τ₂ : ℂ) * (x : ℂ)) * f x))).toLp
      (fun x : ℝ ↦ Complex.exp (Complex.I * (τ₁ : ℂ) * (x : ℂ)) *
        (memLp_expMod_unitIcc τ₂ f).toLp
          (fun y : ℝ ↦ Complex.exp (Complex.I * (τ₂ : ℂ) * (y : ℂ)) * f y) x) = f := by
  refine Lp.ext ?_
  filter_upwards [(memLp_expMod_unitIcc τ₁ _).coeFn_toLp,
    (memLp_expMod_unitIcc τ₂ f).coeFn_toLp] with x h1 h2
  rw [h1, h2, ← mul_assoc, ← Complex.exp_add]
  have hsum : Complex.I * (τ₁ : ℂ) * (x : ℂ) + Complex.I * (τ₂ : ℂ) * (x : ℂ) = 0 := by
    calc Complex.I * (τ₁ : ℂ) * (x : ℂ) + Complex.I * (τ₂ : ℂ) * (x : ℂ)
        = Complex.I * ((τ₁ + τ₂ : ℝ) : ℂ) * (x : ℂ) := by push_cast; ring
      _ = 0 := by rw [hτ, Complex.ofReal_zero, mul_zero, zero_mul]
  rw [hsum, Complex.exp_zero, one_mul]

/-- **Exponential modulation linear isometric equivalence**
$W_\tau \colon L^2([0, 1]; \mathbb{C}) \simeqₗᵢ L^2([0, 1]; \mathbb{C})$ sending $f$ to
$x \mapsto e^{i \tau x} f(x)$ almost everywhere. -/
def unitIccExpModLIE (τ : ℝ) : Lp ℂ 2 unitIccMeasure ≃ₗᵢ[ℂ] Lp ℂ 2 unitIccMeasure where
  toFun f := (memLp_expMod_unitIcc τ f).toLp
    (fun x : ℝ ↦ Complex.exp (Complex.I * (τ : ℂ) * (x : ℂ)) * f x)
  map_add' f g := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [Lp.coeFn_add f g] with x hx
    rw [Pi.add_apply, hx, Pi.add_apply, mul_add]
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [Lp.coeFn_smul c f] with x hx
    rw [Pi.smul_apply, hx, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]
  invFun f := (memLp_expMod_unitIcc (-τ) f).toLp
    (fun x : ℝ ↦ Complex.exp (Complex.I * ((-τ : ℝ) : ℂ) * (x : ℂ)) * f x)
  left_inv f := expMod_toLp_left_inv (-τ) τ (neg_add_cancel τ) f
  right_inv f := expMod_toLp_left_inv τ (-τ) (add_neg_cancel τ) f
  norm_map' f := by
    rw [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, Lp.norm_def,
      eLpNorm_congr_norm_ae (memLp_expMod_unitIcc τ f).aestronglyMeasurable
        (Lp.aestronglyMeasurable f) (.of_forall fun x ↦ by
          rw [norm_mul, norm_exp_I_mul_ofReal_mul_ofReal, one_mul])]

theorem unitIccExpModLIE_def (τ : ℝ) (f : Lp ℂ 2 unitIccMeasure) :
    unitIccExpModLIE τ f =
      (memLp_expMod_unitIcc τ f).toLp
        (fun x : ℝ ↦ Complex.exp (Complex.I * (τ : ℂ) * (x : ℂ)) * f x) := by
  rw [unitIccExpModLIE]
  rfl

/-- `unitIccExpModLIE τ f` agrees almost everywhere on $[0, 1]$ with
$x \mapsto e^{i \tau x} f(x)$. -/
theorem coeFn_unitIccExpModLIE (τ : ℝ) (f : Lp ℂ 2 unitIccMeasure) :
    (unitIccExpModLIE τ f : ℝ → ℂ) =ᵐ[unitIccMeasure]
      fun x : ℝ ↦ Complex.exp (Complex.I * (τ : ℂ) * (x : ℂ)) * f x := by
  rw [unitIccExpModLIE_def]
  exact (memLp_expMod_unitIcc τ f).coeFn_toLp

/-- The inverse of exponential modulation by $\tau$ is exponential modulation by $-\tau$. -/
@[simp, grind =]
theorem unitIccExpModLIE_symm (τ : ℝ) :
    (unitIccExpModLIE τ).symm = unitIccExpModLIE (-τ) := by
  ext f
  rfl

/-- Exponential modulation at $\tau = 0$ is the identity linear isometry on
$L^2([0, 1]; \mathbb{C})$. -/
@[simp, grind =]
theorem unitIccExpModLIE_zero :
    unitIccExpModLIE 0 = LinearIsometryEquiv.refl ℂ (Lp ℂ 2 unitIccMeasure) := by
  refine LinearIsometryEquiv.ext fun f ↦ Lp.ext ?_
  filter_upwards [coeFn_unitIccExpModLIE 0 f] with x hx
  rw [hx, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul]
  rfl

/-- Composing exponential modulations adds their frequencies:
$W_{\tau_1} (W_{\tau_2} f) = W_{\tau_1 + \tau_2} f$. -/
@[simp, grind =]
theorem unitIccExpModLIE_apply_apply (τ₁ τ₂ : ℝ) (f : Lp ℂ 2 unitIccMeasure) :
    unitIccExpModLIE τ₁ (unitIccExpModLIE τ₂ f) = unitIccExpModLIE (τ₁ + τ₂) f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_unitIccExpModLIE τ₁ (unitIccExpModLIE τ₂ f),
    coeFn_unitIccExpModLIE τ₂ f, coeFn_unitIccExpModLIE (τ₁ + τ₂) f] with x h1 h2 h12
  rw [h1, h2, h12, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

private lemma ae_mem_unitIcc_prod' :
    ∀ᵐ p : ℝ × ℝ ∂(unitIccMeasure.prod unitIccMeasure),
      p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (0 : ℝ) 1 :=
  ((Measure.quasiMeasurePreserving_fst (μ := unitIccMeasure)
    (ν := unitIccMeasure)).tendsto_ae.eventually (ae_restrict_mem measurableSet_Icc)).and
    ((Measure.quasiMeasurePreserving_snd (μ := unitIccMeasure)
      (ν := unitIccMeasure)).tendsto_ae.eventually (ae_restrict_mem measurableSet_Icc))

private lemma intervalIntegral_imag_mul_exp (τ s x : ℝ) :
    (Complex.I * (τ : ℂ)) * ∫ t in s..x, Complex.exp (Complex.I * (τ : ℂ) * (t : ℂ)) =
      Complex.exp (Complex.I * (τ : ℂ) * (x : ℂ)) -
        Complex.exp (Complex.I * (τ : ℂ) * (s : ℂ)) := by
  rw [← intervalIntegral.integral_const_mul]
  have hderiv : ∀ t ∈ uIcc s x,
      HasDerivAt (fun u : ℝ ↦ Complex.exp (Complex.I * (τ : ℂ) * (u : ℂ)))
        ((Complex.I * (τ : ℂ)) * Complex.exp (Complex.I * (τ : ℂ) * (t : ℂ))) t := fun t _ ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ Complex.I * (τ : ℂ) * (u : ℂ))
        (Complex.I * (τ : ℂ)) t := by
      simpa only [id_eq, Complex.ofReal_one, mul_one] using
        ((hasDerivAt_id t).ofReal_comp).const_mul (Complex.I * (τ : ℂ))
    simpa only [mul_comm] using hlin.cexp
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ (Complex.I * (τ : ℂ)) * Complex.exp (Complex.I * (τ : ℂ) * (t : ℂ)))
      volume s x :=
    (by fun_prop : Continuous fun t : ℝ ↦
      (Complex.I * (τ : ℂ)) * Complex.exp (Complex.I * (τ : ℂ) * (t : ℂ))).intervalIntegrable s x
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

/-- **Exponential modulation intertwining identity for the Volterra operator**:
$V W_\tau (I + i\tau V) = W_\tau V$ for every $\tau \in \mathbb{R}$. -/
theorem volterraL2CLM_comp_unitIccExpModLIE_comp_one_add (τ : ℝ) :
    volterraL2CLM ℂ ∘L (unitIccExpModLIE τ).toContinuousLinearEquiv.toContinuousLinearMap ∘L
      ((1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) +
        (Complex.I * (τ : ℂ)) • volterraL2CLM ℂ) =
      (unitIccExpModLIE τ).toContinuousLinearEquiv.toContinuousLinearMap ∘L volterraL2CLM ℂ := by
  set μ₂ := unitIccMeasure.prod unitIccMeasure
  set W : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure :=
    (unitIccExpModLIE τ).toContinuousLinearEquiv.toContinuousLinearMap
  set c : ℂ := Complex.I * (τ : ℂ)
  set kL : ℝ × ℝ → ℂ := fun p ↦
    if p.2 ≤ p.1 then Complex.exp (Complex.I * (τ : ℂ) * (p.1 : ℂ)) else 0
  set kR : ℝ × ℝ → ℂ := fun p ↦
    if p.2 ≤ p.1 then Complex.exp (Complex.I * (τ : ℂ) * (p.2 : ℂ)) else 0
  have hkL : MemLp kL 2 μ₂ := by
    have hm : Measurable kL := Measurable.ite (measurableSet_le measurable_snd measurable_fst)
      (by fun_prop) measurable_const
    refine MemLp.of_bound hm.aestronglyMeasurable 1 (.of_forall fun p ↦ ?_)
    dsimp only [kL]; split_ifs <;> simp [norm_exp_I_mul_ofReal_mul_ofReal]
  have hkR : MemLp kR 2 μ₂ := by
    have hm : Measurable kR := Measurable.ite (measurableSet_le measurable_snd measurable_fst)
      (by fun_prop) measurable_const
    refine MemLp.of_bound hm.aestronglyMeasurable 1 (.of_forall fun p ↦ ?_)
    dsimp only [kR]; split_ifs <;> simp [norm_exp_I_mul_ofReal_mul_ofReal]
  have hWV : W ∘L volterraL2CLM ℂ = hilbertSchmidtIntegralCLM (hkL.toLp kL) := by
    refine eq_hilbertSchmidtIntegralCLM_of_ae_eq_integral hkL fun u ↦ ?_
    filter_upwards [coeFn_unitIccExpModLIE τ (volterraL2CLM ℂ u),
      (volterraL2CLM_def ℂ) ▸ coeFn_hilbertSchmidtIntegralCLM (volterraKernelL2 ℂ) u,
      Measure.ae_ae_of_ae_prod (coeFn_volterraKernelL2 ℂ)] with x hWx hVx hKx
    change (unitIccExpModLIE τ (volterraL2CLM ℂ u) : ℝ → ℂ) x = _
    rw [hWx, hVx, ← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (hKx.mono fun y hy ↦ ?_)
    dsimp only [kL] at hy ⊢
    rw [hy]
    split_ifs <;> simp
  have hVW : volterraL2CLM ℂ ∘L W = hilbertSchmidtIntegralCLM (hkR.toLp kR) := by
    refine eq_hilbertSchmidtIntegralCLM_of_ae_eq_integral hkR fun u ↦ ?_
    filter_upwards [(volterraL2CLM_def ℂ) ▸ coeFn_hilbertSchmidtIntegralCLM (volterraKernelL2 ℂ)
        (W u),
      Measure.ae_ae_of_ae_prod (coeFn_volterraKernelL2 ℂ)] with x hVx hKx
    change (volterraL2CLM ℂ (W u) : ℝ → ℂ) x = _
    rw [hVx]
    refine integral_congr_ae ((hKx.and (coeFn_unitIccExpModLIE τ u)).mono fun y ⟨hyK, hyW⟩ ↦ ?_)
    have hyW' : (W u : ℝ → ℂ) y = Complex.exp (Complex.I * (τ : ℂ) * (y : ℂ)) * u y := hyW
    dsimp only [kR] at hyK ⊢
    rw [hyK, hyW']
    split_ifs <;> simp
  have hlhs : volterraL2CLM ℂ ∘L W ∘L
      ((1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) + c • volterraL2CLM ℂ) =
      hilbertSchmidtIntegralCLM
        (hkR.toLp kR + c • compKernelL2 (hkR.toLp kR) (volterraKernelL2 ℂ)) := by
    have hdist : volterraL2CLM ℂ ∘L W ∘L
        ((1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) + c • volterraL2CLM ℂ) =
        (volterraL2CLM ℂ ∘L W) + c • ((volterraL2CLM ℂ ∘L W) ∘L volterraL2CLM ℂ) := by
      ext f; simp
    rw [hdist, hVW, volterraL2CLM_def, ← hilbertSchmidtIntegralCLM_compKernelL2, map_add, map_smul]
  rw [hlhs, hWV]
  congr 1
  refine Lp.ext ?_
  have hf : ∀ᵐ p : ℝ × ℝ ∂μ₂, ∀ᵐ t ∂unitIccMeasure, (hkR.toLp kR) (p.1, t) = kR (p.1, t) :=
    (Measure.quasiMeasurePreserving_fst (μ := unitIccMeasure)
      (ν := unitIccMeasure)).tendsto_ae.eventually (Measure.ae_ae_of_ae_prod hkR.coeFn_toLp)
  have hs : ∀ᵐ p : ℝ × ℝ ∂μ₂, ∀ᵐ t ∂unitIccMeasure,
      volterraKernelL2 ℂ (t, p.2) = if p.2 ≤ t then (1 : ℂ) else 0 :=
    (Measure.quasiMeasurePreserving_snd (μ := unitIccMeasure)
      (ν := unitIccMeasure)).tendsto_ae.eventually
      (Measure.ae_ae_of_ae_prod <|
        (Measure.measurePreserving_swap (μ := unitIccMeasure)
          (ν := unitIccMeasure)).quasiMeasurePreserving.ae_eq_comp (coeFn_volterraKernelL2 ℂ))
  filter_upwards [Lp.coeFn_add (hkR.toLp kR) (c • compKernelL2 (hkR.toLp kR) (volterraKernelL2 ℂ)),
    Lp.coeFn_smul c (compKernelL2 (hkR.toLp kR) (volterraKernelL2 ℂ)),
    hkR.coeFn_toLp, hkL.coeFn_toLp,
    coeFn_compKernelL2 (hkR.toLp kR) (volterraKernelL2 ℂ),
    hf, hs, ae_mem_unitIcc_prod']
    with p hadd hsmul hpR hpL hcomp hp1 hp2 ⟨hx, hy⟩
  rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hpR, hpL, hcomp]
  have hint : ∫ t, (hkR.toLp kR) (p.1, t) * volterraKernelL2 ℂ (t, p.2) ∂unitIccMeasure =
      ∫ t, (if p.2 ≤ t ∧ t ≤ p.1 then Complex.exp (Complex.I * (τ : ℂ) * (t : ℂ)) else 0)
        ∂unitIccMeasure := by
    refine integral_congr_ae ((hp1.and hp2).mono fun t ⟨ht1, ht2⟩ ↦ ?_)
    dsimp only [kR] at ht1 ht2 ⊢
    rw [ht1, ht2]
    by_cases h1 : p.2 ≤ t <;> by_cases h2 : t ≤ p.1 <;> simp [h1, h2]
  rw [hint]
  dsimp only [kR, kL, c]
  split_ifs with hle
  · have hfun : (fun t : ℝ ↦
        if p.2 ≤ t ∧ t ≤ p.1 then Complex.exp (Complex.I * (τ : ℂ) * (t : ℂ)) else 0) =
        (Icc p.2 p.1).indicator (fun t ↦ Complex.exp (Complex.I * (τ : ℂ) * (t : ℂ))) := by
      ext t; simp [Set.indicator, mem_Icc]
    have hset : Icc (0 : ℝ) 1 ∩ Icc p.2 p.1 = Icc p.2 p.1 :=
      inter_eq_right.2 (Icc_subset_Icc hy.1 hx.2)
    have hunit : unitIccMeasure = volume.restrict (Icc (0 : ℝ) 1) := rfl
    rw [hfun, hunit, setIntegral_indicator measurableSet_Icc, hset,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
      intervalIntegral_imag_mul_exp, add_sub_cancel]
  · have hzero : (fun t : ℝ ↦
        if p.2 ≤ t ∧ t ≤ p.1 then Complex.exp (Complex.I * (τ : ℂ) * (t : ℂ)) else 0) =
        fun _ ↦ 0 := by
      ext t; simp only [ite_eq_right_iff]; rintro ⟨h1, h2⟩
      exact absurd (h1.trans h2) hle
    rw [hzero, MeasureTheory.integral_zero, mul_zero, add_zero]

/-- **Pedersen's conjugation identity**: for every $\tau \in \mathbb{R}$,
$(I - i\tau V)^{-1} = W_\tau (I + i\tau V) W_\tau^{-1}$. -/
theorem one_sub_imag_smul_volterraL2CLM_inv_eq_conj (τ : ℝ) :
    ((1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) -
        (Complex.I * (τ : ℂ)) • volterraL2CLM ℂ)⁻¹ʳ =
      (unitIccExpModLIE τ).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        ((1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) +
          (Complex.I * (τ : ℂ)) • volterraL2CLM ℂ) ∘L
        (unitIccExpModLIE τ).symm.toContinuousLinearEquiv.toContinuousLinearMap := by
  set I₁ : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure := 1
  set c : ℂ := Complex.I * (τ : ℂ)
  set V : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure := volterraL2CLM ℂ
  set W : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure :=
    (unitIccExpModLIE τ).toContinuousLinearEquiv.toContinuousLinearMap
  set W_inv : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure :=
    (unitIccExpModLIE τ).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hW_mul : W * W_inv = 1 :=
    ContinuousLinearMap.ext fun f ↦ (unitIccExpModLIE τ).apply_symm_apply f
  have hint : V * W * (I₁ + c • V) = W * V := by
    simpa only [V, W, I₁, c, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc] using
      volterraL2CLM_comp_unitIccExpModLIE_comp_one_add τ
  have hu : IsUnit (I₁ - c • V) := isUnit_one_sub_smul_volterraL2CLM c
  set R : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure := W * (I₁ + c • V) * W_inv
  have hmul : (I₁ - c • V) * R = 1 := by
    calc (I₁ - c • V) * R
        = W * (I₁ + c • V) * W_inv - c • ((V * W * (I₁ + c • V)) * W_inv) := by
          simp only [R, I₁, sub_mul, one_mul, smul_mul_assoc, mul_assoc]
      _ = W * (I₁ + c • V) * W_inv - c • ((W * V) * W_inv) := by rw [hint]
      _ = W * ((I₁ + c • V) - c • V) * W_inv := by
          rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
      _ = 1 := by rw [add_sub_cancel_right, show I₁ = 1 from rfl, mul_one, hW_mul]
  have hinv : R = (I₁ - c • V)⁻¹ʳ := by
    calc R = (I₁ - c • V)⁻¹ʳ * ((I₁ - c • V) * R) :=
          (Ring.inverse_mul_cancel_left _ R hu).symm
      _ = (I₁ - c • V)⁻¹ʳ := by rw [hmul, mul_one]
  simpa only [R, W, W_inv, I₁, c, V, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_assoc] using hinv.symm

/-- **Pedersen's imaginary-axis resolvent norm identity**:
$\|(I - i\tau V)^{-1}\| = \|I + i\tau V\|$ for every $\tau \in \mathbb{R}$. -/
theorem norm_one_sub_imag_smul_volterraL2CLM_inv_eq (τ : ℝ) :
    ‖((1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) -
        (Complex.I * (τ : ℂ)) • volterraL2CLM ℂ)⁻¹ʳ‖ =
      ‖(1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) +
        (Complex.I * (τ : ℂ)) • volterraL2CLM ℂ‖ := by
  rw [one_sub_imag_smul_volterraL2CLM_inv_eq_conj, norm_linearIsometryEquiv_conj]

end ExponentialModulation

/-! ### 4. Compact self-adjoint spectral reduction of $\|(V - \mu I)^{-1}\|$ -/

section SpectralReduction

private def volterraPerturbCLM (μ : ℂ) :
    Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure :=
  (volterraL2CLM ℂ).adjoint ∘L volterraL2CLM ℂ -
    μ • (volterraL2CLM ℂ).adjoint - star μ • volterraL2CLM ℂ

private lemma adjoint_comp_self_volterraL2CLM_sub (μ : ℂ) :
    (volterraL2CLM ℂ -
        μ • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)).adjoint ∘L
      (volterraL2CLM ℂ -
        μ • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)) =
      ((‖μ‖ ^ 2 : ℝ) : ℂ) • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) +
        volterraPerturbCLM μ := by
  have hconj : μ * star μ = ((‖μ‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, RCLike.star_def, RCLike.conj_mul]
    simp
  rw [volterraPerturbCLM]
  simp only [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.star_eq_adjoint,
    star_sub, star_smul, star_one, sub_mul, mul_sub, mul_one, one_mul, smul_mul_assoc,
    mul_smul_comm, smul_sub, smul_smul, hconj]
  abel

private lemma isSelfAdjoint_volterraPerturbCLM (μ : ℂ) :
    IsSelfAdjoint (volterraPerturbCLM μ) := by
  rw [IsSelfAdjoint, volterraPerturbCLM]
  simp only [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.star_eq_adjoint,
    star_sub, star_mul, star_smul, star_star]
  exact sub_right_comm _ _ _

private lemma isCompactOperator_volterraPerturbCLM (μ : ℂ) :
    IsCompactOperator (volterraPerturbCLM μ) := by
  have hV : IsCompactOperator (volterraL2CLM ℂ) := isCompactOperator_volterraL2CLM ℂ
  have hV_adj : IsCompactOperator (volterraL2CLM ℂ).adjoint := by
    rw [volterraL2CLM_def, adjoint_hilbertSchmidtIntegralCLM]
    exact isCompactOperator_hilbertSchmidtIntegralCLM (adjointKernelL2 (volterraKernelL2 ℂ))
  exact ((hV_adj.comp_clm (volterraL2CLM ℂ)).sub (hV_adj.smul μ)).sub (hV.smul (star μ))

private lemma norm_sq_apply_of_adjoint_comp_self_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (T : E →L[ℂ] E) {f : E} {q : ℝ}
    (hf : (T.adjoint ∘L T) f = (q : ℂ) • f) :
    ‖T f‖ ^ 2 = q * ‖f‖ ^ 2 := by
  calc ‖T f‖ ^ 2 = RCLike.re ⟪T f, T f⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) (T f)).symm
    _ = RCLike.re ⟪f, (T.adjoint ∘L T) f⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.comp_apply]
    _ = q * RCLike.re ⟪f, f⟫_ℂ := by
        rw [hf, inner_smul_right]
        simp
    _ = q * ‖f‖ ^ 2 := by rw [inner_self_eq_norm_sq (𝕜 := ℂ) f]

private lemma exists_hilbertBasis_volterraPerturbCLM {μ : ℂ} (hμ : μ ≠ 0) :
    let T := volterraL2CLM ℂ -
      μ • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)
    ∃ (s : Set (Lp ℂ 2 unitIccMeasure)) (b : HilbertBasis s ℂ (Lp ℂ 2 unitIccMeasure))
      (r : s → ℝ),
      Infinite s ∧
      (∀ i : s, volterraPerturbCLM μ (b i) = (r i : ℂ) • b i) ∧
      (∀ i : s, (T.adjoint ∘L T) (b i) = ((‖μ‖ ^ 2 + r i : ℝ) : ℂ) • b i) ∧
      (∀ i : s, 0 < ‖μ‖ ^ 2 + r i) ∧
      (∀ i : s, ‖T (b i)‖ ^ 2 = ‖μ‖ ^ 2 + r i) ∧
      Pairwise (fun i j : s ↦ ⟪T (b i), T (b j)⟫_ℂ = 0) := by
  intro T
  obtain ⟨s, b, nu, hb, hev⟩ :=
    (isSelfAdjoint_volterraPerturbCLM μ).isStarNormal.exists_hilbertBasis_forall_hasEigenvector
      (isCompactOperator_volterraPerturbCLM μ)
  have hs_inf : Infinite s := by
    rw [← not_finite_iff_infinite]
    intro hfin
    cases nonempty_fintype s
    exact not_finiteDimensional_Lp_unitIccMeasure ℂ
      (Module.Finite.of_basis b.toOrthonormalBasis.toBasis)
  have hsymm : (volterraPerturbCLM μ : Lp ℂ 2 unitIccMeasure →ₗ[ℂ]
      Lp ℂ 2 unitIccMeasure).IsSymmetric :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).1 (isSelfAdjoint_volterraPerturbCLM μ)
  set r : s → ℝ := fun i ↦ (nu i).re
  have hKb : ∀ i : s, volterraPerturbCLM μ (b i) = (r i : ℂ) • b i := fun i ↦ by
    have h1 : volterraPerturbCLM μ (b i) = nu i • b i := by
      rw [hb]
      exact Module.End.mem_eigenspace_iff.mp (hev i).1
    have hconj : starRingEnd ℂ (nu i) = nu i :=
      hsymm.conj_eigenvalue_eq_self (Module.End.hasEigenvalue_of_hasEigenvector (hev i))
    have hreal : (r i : ℂ) = nu i := Complex.conj_eq_iff_re.mp hconj
    rwa [hreal]
  have hTb_eig : ∀ i : s, (T.adjoint ∘L T) (b i) = ((‖μ‖ ^ 2 + r i : ℝ) : ℂ) • b i := fun i ↦ by
    rw [adjoint_comp_self_volterraL2CLM_sub, add_apply, smul_apply, one_apply_eq_self, hKb i,
      ← add_smul, Complex.ofReal_add]
  have hTb_norm : ∀ i : s, ‖T (b i)‖ ^ 2 = ‖μ‖ ^ 2 + r i := fun i ↦ by
    have hsq := norm_sq_apply_of_adjoint_comp_self_eq T (hTb_eig i)
    rw [b.orthonormal.1 i, one_pow, mul_one] at hsq
    exact hsq
  have hT_unit : IsUnit T := isUnit_volterraL2CLM_sub_smul hμ
  have hpos : ∀ i : s, 0 < ‖μ‖ ^ 2 + r i := fun i ↦ by
    rw [← hTb_norm i]
    refine sq_pos_of_pos (norm_pos_iff.2 fun h0 ↦ ?_)
    have hbi0 : b i = 0 := by
      calc b i = (T⁻¹ʳ * T) (b i) := by rw [Ring.inverse_mul_cancel T hT_unit]; rfl
        _ = T⁻¹ʳ (T (b i)) := rfl
        _ = 0 := by rw [h0, map_zero]
    have h1 : ‖b i‖ = 1 := b.orthonormal.1 i
    rw [hbi0, norm_zero] at h1
    exact zero_ne_one h1
  have horth : Pairwise (fun i j : s ↦ ⟪T (b i), T (b j)⟫_ℂ = 0) := fun i j hij ↦ by
    dsimp only
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply,
      hTb_eig j, inner_smul_right, b.orthonormal.2 hij, mul_zero]
  exact ⟨s, b, r, hs_inf, hKb, hTb_eig, hpos, hTb_norm, horth⟩

private lemma norm_inv_le_of_forall_eigenbasis_bound {μ : ℂ} (hμ : μ ≠ 0) {ι : Type*}
    (b : HilbertBasis ι ℂ (Lp ℂ 2 unitIccMeasure))
    (horth : Pairwise fun i j : ι ↦
      ⟪(volterraL2CLM ℂ -
          μ • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)) (b i),
        (volterraL2CLM ℂ -
          μ • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)) (b j)⟫_ℂ = 0)
    {c : ℝ} (hc_pos : 0 < c)
    (hc : ∀ i : ι, c ^ 2 ≤
      ‖(volterraL2CLM ℂ -
        μ • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)) (b i)‖ ^ 2) :
    ‖(volterraL2CLM ℂ -
      μ • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure))⁻¹ʳ‖ ≤ 1 / c := by
  set T := volterraL2CLM ℂ - μ • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)
  have hT_unit : IsUnit T := isUnit_volterraL2CLM_sub_smul hμ
  have hbi : ∀ i ∈ (Set.univ : Set ι), c ≤ ‖T (b i)‖ := fun i _ ↦
    (pow_le_pow_iff_left₀ hc_pos.le (norm_nonneg _) two_ne_zero).1 (hc i)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
  have hlow : c * ‖T⁻¹ʳ y‖ ≤ ‖T (T⁻¹ʳ y)‖ :=
    b.mul_norm_le_norm_apply_of_forall_inner_eq_zero horth hbi
      (fun _ hnot ↦ (hnot (Set.mem_univ _)).elim)
  have hTTinv : T (T⁻¹ʳ y) = y := by
    change (T * T⁻¹ʳ) y = y
    rw [Ring.mul_inverse_cancel T hT_unit, one_apply_eq_self]
  rw [hTTinv] at hlow
  exact ((le_div_iff₀' hc_pos).2 hlow).trans_eq (by ring)

/-- **Spectral norm reduction (minimum-eigenvalue case)**: for $\mu \in \mathbb{C} \setminus \{0\}$,
if $\lambda \in (0, |\mu|^2)$ is the smallest eigenvalue in $(0, |\mu|^2)$ of
$(V - \mu I)^* (V - \mu I)$, then $\|(V - \mu I)^{-1}\| = 1 / \sqrt{\lambda}$. -/
theorem norm_volterraL2CLM_sub_inv_of_min_eigenvalue {μ : ℂ} (hμ : μ ≠ 0) {lam : ℝ}
    (hlam_pos : 0 < lam) (hlam_lt : lam < ‖μ‖ ^ 2)
    (heig : ∃ f : Lp ℂ 2 unitIccMeasure, f ≠ 0 ∧
      ((volterraL2CLM ℂ -
          μ • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)).adjoint ∘L
        (volterraL2CLM ℂ -
          μ • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure))) f =
        (lam : ℂ) • f)
    (hmin : ∀ r : ℝ, r ∈ Set.Ioo 0 (‖μ‖ ^ 2) →
      (∃ f : Lp ℂ 2 unitIccMeasure, f ≠ 0 ∧
        ((volterraL2CLM ℂ -
            μ • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)).adjoint ∘L
          (volterraL2CLM ℂ -
            μ • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure))) f =
          (r : ℂ) • f) → lam ≤ r) :
    ‖(volterraL2CLM ℂ -
        μ • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure))⁻¹ʳ‖ = 1 / √lam := by
  set T := volterraL2CLM ℂ - μ • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)
  obtain ⟨s, b, r, -, -, hTb_eig, hpos, hTb_norm, horth⟩ :=
    exists_hilbertBasis_volterraPerturbCLM hμ
  have hsqrt_pos : 0 < √lam := Real.sqrt_pos.2 hlam_pos
  have hle : ‖T⁻¹ʳ‖ ≤ 1 / √lam := by
    refine norm_inv_le_of_forall_eigenbasis_bound hμ b horth hsqrt_pos fun i ↦ ?_
    rw [Real.sq_sqrt hlam_pos.le, hTb_norm i]
    rcases lt_or_ge (‖μ‖ ^ 2 + r i) (‖μ‖ ^ 2) with hlt | hge
    · refine hmin (‖μ‖ ^ 2 + r i) ⟨hpos i, hlt⟩ ⟨b i, ?_, hTb_eig i⟩
      intro h0
      have h1 : ‖b i‖ = 1 := b.orthonormal.1 i
      rw [h0, norm_zero] at h1
      exact zero_ne_one h1
    · exact hlam_lt.le.trans hge
  have hge : 1 / √lam ≤ ‖T⁻¹ʳ‖ := by
    obtain ⟨f, hf0, hf_eig⟩ := heig
    have hf_pos : 0 < ‖f‖ := norm_pos_iff.2 hf0
    have hTf_norm : ‖T f‖ = √lam * ‖f‖ := by
      have hsq : ‖T f‖ ^ 2 = (√lam * ‖f‖) ^ 2 := by
        rw [norm_sq_apply_of_adjoint_comp_self_eq T hf_eig, mul_pow, Real.sq_sqrt hlam_pos.le]
      exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq
    have hTinvTf : T⁻¹ʳ (T f) = f := by
      change (T⁻¹ʳ * T) f = f
      rw [Ring.inverse_mul_cancel T (isUnit_volterraL2CLM_sub_smul hμ), one_apply_eq_self]
    have hbound : ‖f‖ ≤ ‖T⁻¹ʳ‖ * (√lam * ‖f‖) := by
      simpa only [hTinvTf, hTf_norm] using T⁻¹ʳ.le_opNorm (T f)
    have hmul : 1 ≤ ‖T⁻¹ʳ‖ * √lam :=
      le_of_mul_le_mul_right (by simpa only [one_mul, mul_assoc] using hbound) hf_pos
    exact (div_le_iff₀ hsqrt_pos).2 hmul
  exact le_antisymm hle hge

/-- **Spectral norm reduction (no-subthreshold-eigenvalue case)**: for
$\mu \in \mathbb{C} \setminus \{0\}$, if $(V - \mu I)^* (V - \mu I)$ has no eigenvalues in
$(0, |\mu|^2)$, then $\|(V - \mu I)^{-1}\| = 1 / |\mu|$. -/
theorem norm_volterraL2CLM_sub_inv_of_no_eigenvalue_lt {μ : ℂ} (hμ : μ ≠ 0)
    (hno : ∀ r : ℝ, r ∈ Set.Ioo 0 (‖μ‖ ^ 2) →
      ¬ ∃ f : Lp ℂ 2 unitIccMeasure, f ≠ 0 ∧
        ((volterraL2CLM ℂ -
            μ • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)).adjoint ∘L
          (volterraL2CLM ℂ -
            μ • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure))) f =
          (r : ℂ) • f) :
    ‖(volterraL2CLM ℂ -
        μ • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure))⁻¹ʳ‖ = 1 / ‖μ‖ := by
  set T := volterraL2CLM ℂ - μ • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)
  obtain ⟨s, b, r, hs_inf, hKb, hTb_eig, hpos, hTb_norm, horth⟩ :=
    exists_hilbertBasis_volterraPerturbCLM hμ
  have hμ_pos : 0 < ‖μ‖ := norm_pos_iff.2 hμ
  have hle : ‖T⁻¹ʳ‖ ≤ 1 / ‖μ‖ := by
    refine norm_inv_le_of_forall_eigenbasis_bound hμ b horth hμ_pos fun i ↦ ?_
    rw [hTb_norm i]
    by_contra! hlt
    refine hno (‖μ‖ ^ 2 + r i) ⟨hpos i, hlt⟩ ⟨b i, ?_, hTb_eig i⟩
    intro h0
    have h1 : ‖b i‖ = 1 := b.orthonormal.1 i
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  have hge : 1 / ‖μ‖ ≤ ‖T⁻¹ʳ‖ := by
    have hex_small : ∀ {ε : ℝ}, 0 < ε → 1 ≤ ‖T⁻¹ʳ‖ ^ 2 * (‖μ‖ ^ 2 + ε) := fun {ε} hε ↦ by
      have hfin : {i : s | ε ≤ ‖volterraPerturbCLM μ (b i)‖}.Finite :=
        b.orthonormal.finite_setOf_le_norm_apply (isCompactOperator_volterraPerturbCLM μ) hε
      obtain ⟨i, hi⟩ := (Set.infinite_univ.sdiff hfin).nonempty
      have hlt : ‖volterraPerturbCLM μ (b i)‖ < ε := not_le.mp hi.2
      have hri_lt : r i < ε := by
        rw [hKb i, norm_smul, Complex.norm_real, Real.norm_eq_abs, b.orthonormal.1 i,
          mul_one] at hlt
        exact (le_abs_self (r i)).trans_lt hlt
      have hTinv_bi : T⁻¹ʳ (T (b i)) = b i := by
        change (T⁻¹ʳ * T) (b i) = b i
        rw [Ring.inverse_mul_cancel T (isUnit_volterraL2CLM_sub_smul hμ), one_apply_eq_self]
      have h1 : 1 ≤ ‖T⁻¹ʳ‖ * ‖T (b i)‖ := by
        simpa only [hTinv_bi, b.orthonormal.1 i] using T⁻¹ʳ.le_opNorm (T (b i))
      calc (1 : ℝ) = 1 ^ 2 := by norm_num
        _ ≤ (‖T⁻¹ʳ‖ * ‖T (b i)‖) ^ 2 := pow_le_pow_left₀ zero_le_one h1 2
        _ = ‖T⁻¹ʳ‖ ^ 2 * (‖μ‖ ^ 2 + r i) := by rw [mul_pow, hTb_norm i]
        _ ≤ ‖T⁻¹ʳ‖ ^ 2 * (‖μ‖ ^ 2 + ε) :=
            mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    by_contra! hlt
    have hprod_lt : ‖T⁻¹ʳ‖ ^ 2 * ‖μ‖ ^ 2 < 1 := by
      have hm : ‖T⁻¹ʳ‖ * ‖μ‖ < 1 := (lt_div_iff₀ hμ_pos).1 hlt
      calc ‖T⁻¹ʳ‖ ^ 2 * ‖μ‖ ^ 2 = (‖T⁻¹ʳ‖ * ‖μ‖) ^ 2 := (mul_pow _ _ 2).symm
        _ < 1 ^ 2 := pow_lt_pow_left₀ hm (by positivity) two_ne_zero
        _ = 1 := one_pow 2
    rcases eq_or_lt_of_le (norm_nonneg T⁻¹ʳ) with h0 | hpos_inv
    · have h1 := hex_small zero_lt_one
      rw [← h0] at h1
      norm_num at h1
    · set ε : ℝ := (1 - ‖T⁻¹ʳ‖ ^ 2 * ‖μ‖ ^ 2) / (2 * ‖T⁻¹ʳ‖ ^ 2)
      have hε : 0 < ε := div_pos (sub_pos.2 hprod_lt) (by positivity)
      have h1 := hex_small hε
      have hcalc : ‖T⁻¹ʳ‖ ^ 2 * (‖μ‖ ^ 2 + ε) = (1 + ‖T⁻¹ʳ‖ ^ 2 * ‖μ‖ ^ 2) / 2 := by
        dsimp only [ε]
        have hne : ‖T⁻¹ʳ‖ ^ 2 ≠ 0 := pow_ne_zero 2 hpos_inv.ne'
        field_simp
        ring
      linarith
  exact le_antisymm hle hge

end SpectralReduction

end Papers.arxiv_2206_09937
