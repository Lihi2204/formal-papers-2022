module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvia Pappalardi, Laura Foini, Jorge
   Kurchan, "Eigenstate Thermalization Hypothesis and Free Probability", arXiv:2204.11679 (v2),
   https://arxiv.org/abs/2204.11679, DOI: https://doi.org/10.1103/PhysRevLett.129.170603.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_11679.ThermalCorrelators
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Tactic.Ring

/-!
# Generalized KMS Relations, Regularized Loop Cumulants, and Fourier Inversion

This module formalizes the continuum on-shell thermal free cumulants, regularized loop cumulants,
complex-time ladder shifts, rigorous Fourier inversion, and the $q = 2$ KMS
fluctuation-dissipation relation from Pappalardi, Foini, and Kurchan (*Eigenstate Thermalization
Hypothesis and Free Probability*, `arXiv:2204.11679v2`):

1. **On-Shell Thermal and Regularized Free Cumulants**: Integrals
   $k_q^\beta(\vec{t}) = \int d\vec{\omega}\, F(\vec{\omega}) e^{i \vec{\omega}\cdot\vec{t} -
   \beta \vec{\omega}\cdot\vec{\ell}_q}$ and
   $\bar{k}_q^\beta(\vec{t}) = \int d\vec{\omega}\, F(\vec{\omega})
   e^{i \vec{\omega}\cdot\vec{t}}$, along with the complex-time analytic continuation satisfying
   $\bar{k}_q^\beta(\vec{t}) = k_q^\beta(\vec{t} - i \beta \vec{\ell}_q)$.
2. **Rigorous Fourier Inversion**: Bridging `Fin (q - 1) → ℝ` with
   `EuclideanSpace ℝ (Fin (q - 1))` via `WithLp` volume preservation, accounting for the
   $(2\pi)^{q-1}$ physics normalization to establish
   $k_q^\beta(\vec{\omega}) = F(\vec{\omega}) e^{-\beta \vec{\omega}\cdot\vec{\ell}_q}$ and
   $\bar{k}_q^\beta(\vec{\omega}) = F(\vec{\omega})$.
3. **$q = 2$ KMS Relation**: Specialization to $q = 2$ ($\vec{\ell}_2 = (1/2)$), yielding
   $k_2^\beta(-\omega) = e^{\beta\omega} k_2^\beta(\omega)$ for even $F$.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2204_11679

open MeasureTheory
open scoped BigOperators FourierTransform RealInnerProductSpace

/-! ### 1. On-Shell Thermal and Regularized Free Cumulants -/

/-- The Boltzmann-weighted on-shell spectrum
$F(\vec{\omega}) e^{-\beta \vec{\omega}\cdot\vec{\ell}_q}$. -/
noncomputable def thermalSpectrum (q : ℕ) (F : (Fin (q - 1) → ℝ) → ℂ) (β : ℝ)
    (ω : Fin (q - 1) → ℝ) : ℂ :=
  F ω * (Real.exp (-β * ∑ m, ω m * ladderShift q m) : ℂ)

theorem thermalSpectrum_def (q : ℕ) (F : (Fin (q - 1) → ℝ) → ℂ) (β : ℝ) :
    thermalSpectrum q F β = fun ω =>
      F ω * (Real.exp (-β * ∑ m, ω m * ladderShift q m) : ℂ) := by
  rfl

@[simp]
theorem thermalSpectrum_apply (q : ℕ) (F : (Fin (q - 1) → ℝ) → ℂ) (β : ℝ)
    (ω : Fin (q - 1) → ℝ) :
    thermalSpectrum q F β ω =
      F ω * (Real.exp (-β * ∑ m, ω m * ladderShift q m) : ℂ) := by
  rfl

/-- The on-shell thermal free cumulant
$k_q^\beta(\vec{t}) = \int d\vec{\omega}\, F(\vec{\omega})
\exp(i \vec{\omega}\cdot\vec{t} - \beta \vec{\omega}\cdot\vec{\ell}_q)$. -/
noncomputable def onShellThermalCumulant (q : ℕ) (F : (Fin (q - 1) → ℝ) → ℂ) (β : ℝ)
    (t : Fin (q - 1) → ℝ) : ℂ :=
  ∫ ω : Fin (q - 1) → ℝ,
    F ω * Complex.exp (Complex.I * ((∑ m, ω m * t m : ℝ) : ℂ) -
      ((β * ∑ m, ω m * ladderShift q m : ℝ) : ℂ))

theorem onShellThermalCumulant_def (q : ℕ) (F : (Fin (q - 1) → ℝ) → ℂ) (β : ℝ) :
    onShellThermalCumulant q F β = fun t =>
      ∫ ω : Fin (q - 1) → ℝ,
        F ω * Complex.exp (Complex.I * ((∑ m, ω m * t m : ℝ) : ℂ) -
          ((β * ∑ m, ω m * ladderShift q m : ℝ) : ℂ)) := by
  rfl

@[simp]
theorem onShellThermalCumulant_apply (q : ℕ) (F : (Fin (q - 1) → ℝ) → ℂ) (β : ℝ)
    (t : Fin (q - 1) → ℝ) :
    onShellThermalCumulant q F β t =
      ∫ ω : Fin (q - 1) → ℝ,
        F ω * Complex.exp (Complex.I * ((∑ m, ω m * t m : ℝ) : ℂ) -
          ((β * ∑ m, ω m * ladderShift q m : ℝ) : ℂ)) := by
  rfl

/-- The regularized on-shell free cumulant
$\bar{k}_q^\beta(\vec{t}) = \int d\vec{\omega}\, F(\vec{\omega})
\exp(i \vec{\omega}\cdot\vec{t})$. -/
noncomputable def onShellRegCumulant (q : ℕ) (F : (Fin (q - 1) → ℝ) → ℂ)
    (t : Fin (q - 1) → ℝ) : ℂ :=
  ∫ ω : Fin (q - 1) → ℝ,
    F ω * Complex.exp (Complex.I * ((∑ m, ω m * t m : ℝ) : ℂ))

theorem onShellRegCumulant_def (q : ℕ) (F : (Fin (q - 1) → ℝ) → ℂ) :
    onShellRegCumulant q F = fun t =>
      ∫ ω : Fin (q - 1) → ℝ,
        F ω * Complex.exp (Complex.I * ((∑ m, ω m * t m : ℝ) : ℂ)) := by
  rfl

@[simp]
theorem onShellRegCumulant_apply (q : ℕ) (F : (Fin (q - 1) → ℝ) → ℂ)
    (t : Fin (q - 1) → ℝ) :
    onShellRegCumulant q F t =
      ∫ ω : Fin (q - 1) → ℝ,
        F ω * Complex.exp (Complex.I * ((∑ m, ω m * t m : ℝ) : ℂ)) := by
  rfl

theorem onShellThermalCumulant_eq_onShellRegCumulant (q : ℕ) (F : (Fin (q - 1) → ℝ) → ℂ)
    (β : ℝ) (t : Fin (q - 1) → ℝ) :
    onShellThermalCumulant q F β t =
      onShellRegCumulant q (thermalSpectrum q F β) t := by
  rw [onShellThermalCumulant_apply, onShellRegCumulant_apply]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  dsimp only
  rw [thermalSpectrum_apply, mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem onShellThermalCumulant_zero_time_real (q : ℕ) (F : (Fin (q - 1) → ℝ) → ℝ) (β : ℝ) :
    onShellThermalCumulant q (fun ω => (F ω : ℂ)) β 0 =
      ((∫ ω : Fin (q - 1) → ℝ,
        F ω * Real.exp (-β * ∑ m, ω m * ladderShift q m) : ℝ) : ℂ) := by
  rw [onShellThermalCumulant_apply]
  have hreal :
      (∫ ω : Fin (q - 1) → ℝ,
        (F ω : ℂ) * Complex.exp (Complex.I * ((∑ m, ω m * (0 : Fin (q - 1) → ℝ) m : ℝ) : ℂ) -
          ((β * ∑ m, ω m * ladderShift q m : ℝ) : ℂ))) =
      ∫ ω : Fin (q - 1) → ℝ,
        ((F ω * Real.exp (-β * ∑ m, ω m * ladderShift q m) : ℝ) : ℂ) := by
    refine integral_congr_ae (.of_forall fun ω => ?_)
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, Complex.ofReal_zero, zero_sub,
      Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_sum]
    congr 2
    ring
  rw [hreal, integral_complex_ofReal]

/-- Complex-time analytic continuation of the on-shell thermal free cumulant. -/
noncomputable def complexOnShellCumulant (q : ℕ) (F : (Fin (q - 1) → ℝ) → ℂ) (β : ℝ)
    (z : Fin (q - 1) → ℂ) : ℂ :=
  ∫ ω : Fin (q - 1) → ℝ,
    F ω * Complex.exp (Complex.I * (∑ m, (ω m : ℂ) * z m) -
      ((β * ∑ m, ω m * ladderShift q m : ℝ) : ℂ))

theorem complexOnShellCumulant_def (q : ℕ) (F : (Fin (q - 1) → ℝ) → ℂ) (β : ℝ) :
    complexOnShellCumulant q F β = fun z =>
      ∫ ω : Fin (q - 1) → ℝ,
        F ω * Complex.exp (Complex.I * (∑ m, (ω m : ℂ) * z m) -
          ((β * ∑ m, ω m * ladderShift q m : ℝ) : ℂ)) := by
  rfl

@[simp]
theorem complexOnShellCumulant_apply (q : ℕ) (F : (Fin (q - 1) → ℝ) → ℂ) (β : ℝ)
    (z : Fin (q - 1) → ℂ) :
    complexOnShellCumulant q F β z =
      ∫ ω : Fin (q - 1) → ℝ,
        F ω * Complex.exp (Complex.I * (∑ m, (ω m : ℂ) * z m) -
          ((β * ∑ m, ω m * ladderShift q m : ℝ) : ℂ)) := by
  rfl

theorem complexOnShellCumulant_ofReal (q : ℕ) (F : (Fin (q - 1) → ℝ) → ℂ) (β : ℝ)
    (t : Fin (q - 1) → ℝ) :
    complexOnShellCumulant q F β (fun m => (t m : ℂ)) =
      onShellThermalCumulant q F β t := by
  rw [complexOnShellCumulant_apply, onShellThermalCumulant_apply]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  push_cast
  rfl

/-- Continuum complex-time shift identity matching `regLoopCumulant_eq_complex_shift`:
evaluating the complex-time on-shell thermal cumulant at $\vec{t} - i \beta \vec{\ell}_q$ yields
the regularized cumulant $\bar{k}_q^\beta(\vec{t})$. -/
theorem onShellRegCumulant_eq_complex_shift (q : ℕ) (F : (Fin (q - 1) → ℝ) → ℂ) (β : ℝ)
    (t : Fin (q - 1) → ℝ) :
    onShellRegCumulant q F t =
      complexOnShellCumulant q F β
        (fun m => (t m : ℂ) - Complex.I * ((β * ladderShift q m : ℝ) : ℂ)) := by
  rw [onShellRegCumulant_apply, complexOnShellCumulant_apply]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  have hexp : ∀ m : Fin (q - 1),
      (ω m : ℂ) * ((t m : ℂ) - Complex.I * ((β * ladderShift q m : ℝ) : ℂ)) =
        ((ω m * t m : ℝ) : ℂ) - Complex.I * ((β * (ω m * ladderShift q m) : ℝ) : ℂ) := by
    intro m
    push_cast
    ring
  simp_rw [hexp, Finset.sum_sub_distrib, mul_sub, ← Finset.mul_sum, ← mul_assoc,
    Complex.I_mul_I]
  simp only [Complex.ofReal_mul, Complex.ofReal_sum]
  have hβ : (β : ℂ) * ∑ m : Fin (q - 1), (ω m : ℂ) * (ladderShift q m : ℂ) =
      ∑ m : Fin (q - 1), (β : ℂ) * ((ω m : ℂ) * (ladderShift q m : ℂ)) :=
    Finset.mul_sum _ _ _
  rw [hβ]
  simp_rw [mul_assoc]
  ring

theorem complexOnShellCumulant_zero_ofReal (q : ℕ) (F : (Fin (q - 1) → ℝ) → ℂ)
    (t : Fin (q - 1) → ℝ) :
    complexOnShellCumulant q F 0 (fun m => (t m : ℂ)) = onShellRegCumulant q F t := by
  rw [complexOnShellCumulant_ofReal, onShellThermalCumulant_apply, onShellRegCumulant_apply]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  simp

theorem onShellThermalCumulant_eq_complex_zero_shift (q : ℕ) (F : (Fin (q - 1) → ℝ) → ℂ)
    (β : ℝ) (t : Fin (q - 1) → ℝ) :
    onShellThermalCumulant q F β t =
      complexOnShellCumulant q F 0
        (fun m => (t m : ℂ) + Complex.I * ((β * ladderShift q m : ℝ) : ℂ)) := by
  rw [onShellThermalCumulant_apply, complexOnShellCumulant_apply]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  have hexp : ∀ m : Fin (q - 1),
      (ω m : ℂ) * ((t m : ℂ) + Complex.I * ((β * ladderShift q m : ℝ) : ℂ)) =
        ((ω m * t m : ℝ) : ℂ) + Complex.I * ((β * (ω m * ladderShift q m) : ℝ) : ℂ) := by
    intro m
    push_cast
    ring
  simp_rw [hexp, Finset.sum_add_distrib, mul_add, ← Finset.mul_sum, ← mul_assoc,
    Complex.I_mul_I]
  simp only [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_zero, zero_mul, sub_zero]
  have hβ : (β : ℂ) * ∑ m : Fin (q - 1), (ω m : ℂ) * (ladderShift q m : ℂ) =
      ∑ m : Fin (q - 1), (β : ℂ) * ((ω m : ℂ) * (ladderShift q m : ℂ)) :=
    Finset.mul_sum _ _ _
  rw [hβ]
  simp_rw [mul_assoc]
  ring

/-! ### 2. Physics-Normalized Fourier Transform and Inversion -/

/-- The physics-normalized inverse time-to-frequency Fourier transform
$\frac{1}{(2\pi)^{q-1}} \int d\vec{t}\, k(\vec{t}) e^{-i \vec{\omega}\cdot\vec{t}}$. -/
noncomputable def freqFourierTransform (q : ℕ) (k : (Fin (q - 1) → ℝ) → ℂ)
    (ω : Fin (q - 1) → ℝ) : ℂ :=
  ((1 / (2 * Real.pi) ^ (q - 1) : ℝ) : ℂ) *
    ∫ t : Fin (q - 1) → ℝ,
      k t * Complex.exp (-Complex.I * ((∑ m, ω m * t m : ℝ) : ℂ))

theorem freqFourierTransform_def (q : ℕ) (k : (Fin (q - 1) → ℝ) → ℂ) :
    freqFourierTransform q k = fun ω =>
      ((1 / (2 * Real.pi) ^ (q - 1) : ℝ) : ℂ) *
        ∫ t : Fin (q - 1) → ℝ,
          k t * Complex.exp (-Complex.I * ((∑ m, ω m * t m : ℝ) : ℂ)) := by
  rfl

@[simp]
theorem freqFourierTransform_apply (q : ℕ) (k : (Fin (q - 1) → ℝ) → ℂ)
    (ω : Fin (q - 1) → ℝ) :
    freqFourierTransform q k ω =
      ((1 / (2 * Real.pi) ^ (q - 1) : ℝ) : ℂ) *
        ∫ t : Fin (q - 1) → ℝ,
          k t * Complex.exp (-Complex.I * ((∑ m, ω m * t m : ℝ) : ℂ)) := by
  rfl

private lemma inner_toLp_sum (q : ℕ) (u v : Fin (q - 1) → ℝ) :
    ⟪WithLp.toLp 2 u, WithLp.toLp 2 v⟫ = ∑ m : Fin (q - 1), u m * v m := by
  rw [EuclideanSpace.inner_toLp_toLp, dotProduct]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [mul_comm]

theorem onShellRegCumulant_eq_fourierInv (q : ℕ) (g : (Fin (q - 1) → ℝ) → ℂ)
    (t : Fin (q - 1) → ℝ) :
    onShellRegCumulant q g t =
      𝓕⁻ (fun v : EuclideanSpace ℝ (Fin (q - 1)) => g (WithLp.ofLp v))
        (WithLp.toLp 2 ((1 / (2 * Real.pi)) • t)) := by
  rw [Real.fourierInv_eq']
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (q - 1))).symm
  rw [← hmp.integral_comp' (g := fun v : EuclideanSpace ℝ (Fin (q - 1)) =>
      Complex.exp ((↑(2 * Real.pi * ⟪v, WithLp.toLp 2 ((1 / (2 * Real.pi)) • t)⟫) *
        Complex.I)) • g (WithLp.ofLp v))]
  rw [onShellRegCumulant_apply]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  change _ = Complex.exp ((↑(2 * Real.pi *
      ⟪WithLp.toLp 2 ω, WithLp.toLp 2 ((1 / (2 * Real.pi)) • t)⟫) * Complex.I)) • g ω
  rw [smul_eq_mul, mul_comm, inner_toLp_sum]
  have h2pi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
  have hsum : 2 * Real.pi * ∑ m : Fin (q - 1), ω m * ((1 / (2 * Real.pi)) • t) m =
      ∑ m : Fin (q - 1), ω m * t m := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, one_div]
    field_simp [h2pi]
  rw [hsum]
  push_cast
  ring

theorem fourier_fourierInv_toLp_eq (q : ℕ) (g : (Fin (q - 1) → ℝ) → ℂ)
    (ω : Fin (q - 1) → ℝ) :
    𝓕 (𝓕⁻ (fun v : EuclideanSpace ℝ (Fin (q - 1)) => g (WithLp.ofLp v)))
        (WithLp.toLp 2 ω) =
      freqFourierTransform q (onShellRegCumulant q g) ω := by
  rw [Real.fourier_eq', freqFourierTransform_apply]
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (q - 1))).symm
  rw [← hmp.integral_comp' (g := fun s : EuclideanSpace ℝ (Fin (q - 1)) =>
      Complex.exp ((↑(-2 * Real.pi * ⟪s, WithLp.toLp 2 ω⟫) * Complex.I)) •
        𝓕⁻ (fun v : EuclideanSpace ℝ (Fin (q - 1)) => g (WithLp.ofLp v)) s)]
  let H : (Fin (q - 1) → ℝ) → ℂ := fun u =>
    Complex.exp ((↑(-2 * Real.pi * ⟪WithLp.toLp 2 u, WithLp.toLp 2 ω⟫) * Complex.I)) •
      𝓕⁻ (fun v : EuclideanSpace ℝ (Fin (q - 1)) => g (WithLp.ofLp v)) (WithLp.toLp 2 u)
  have hscale := MeasureTheory.Measure.integral_comp_smul
    (μ := (volume : Measure (Fin (q - 1) → ℝ))) H (1 / (2 * Real.pi))
  have hfin : Module.finrank ℝ (Fin (q - 1) → ℝ) = q - 1 := by
    simp
  have hdet : |(((1 / (2 * Real.pi)) ^ Module.finrank ℝ (Fin (q - 1) → ℝ))⁻¹)| =
      (2 * Real.pi) ^ (q - 1) := by
    rw [hfin, one_div, inv_pow, inv_inv, abs_of_nonneg (pow_nonneg Real.two_pi_pos.le _)]
  rw [hdet] at hscale
  have h2pi_pow : (2 * Real.pi) ^ (q - 1) ≠ 0 := pow_ne_zero _ Real.two_pi_pos.ne'
  have hint_eq : ∫ u : Fin (q - 1) → ℝ, H u =
      ((1 / (2 * Real.pi) ^ (q - 1) : ℝ) : ℂ) *
        ∫ t : Fin (q - 1) → ℝ, H ((1 / (2 * Real.pi)) • t) := by
    rw [hscale, ← Complex.real_smul, smul_smul]
    have hinv : (1 / (2 * Real.pi) ^ (q - 1)) * (2 * Real.pi) ^ (q - 1) = 1 := by
      field_simp [h2pi_pow]
    rw [hinv, one_smul]
  change ∫ u : Fin (q - 1) → ℝ, H u = _
  rw [hint_eq]
  congr 1
  refine integral_congr_ae (.of_forall fun t => ?_)
  dsimp only [H]
  rw [← onShellRegCumulant_eq_fourierInv, smul_eq_mul, mul_comm, inner_toLp_sum]
  congr 2
  have h2pi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
  have hsum : -2 * Real.pi * ∑ m : Fin (q - 1), ((1 / (2 * Real.pi)) • t) m * ω m =
      -∑ m : Fin (q - 1), ω m * t m := by
    rw [show (-2 * Real.pi : ℝ) = -(2 * Real.pi) by ring, neg_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, one_div]
    field_simp [h2pi]
  rw [hsum]
  push_cast
  ring

theorem integrable_comp_ofLp_iff (q : ℕ) (g : (Fin (q - 1) → ℝ) → ℂ) :
    Integrable (fun v : EuclideanSpace ℝ (Fin (q - 1)) => g (WithLp.ofLp v)) ↔
      Integrable g :=
  (PiLp.volume_preserving_ofLp (Fin (q - 1))).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin (q - 1) → ℝ)).symm.measurableEmbedding

theorem integrable_fourier_comp_ofLp_iff (q : ℕ) (g : (Fin (q - 1) → ℝ) → ℂ) :
    Integrable (𝓕 (fun v : EuclideanSpace ℝ (Fin (q - 1)) => g (WithLp.ofLp v))) ↔
      Integrable (onShellRegCumulant q g) := by
  have hneg : Integrable (𝓕 (fun v : EuclideanSpace ℝ (Fin (q - 1)) => g (WithLp.ofLp v))) ↔
      Integrable (𝓕⁻ (fun v : EuclideanSpace ℝ (Fin (q - 1)) => g (WithLp.ofLp v))) := by
    have hfun : 𝓕⁻ (fun v : EuclideanSpace ℝ (Fin (q - 1)) => g (WithLp.ofLp v)) =
        (𝓕 (fun v : EuclideanSpace ℝ (Fin (q - 1)) => g (WithLp.ofLp v))) ∘
          (fun v : EuclideanSpace ℝ (Fin (q - 1)) => -v) := by
      ext v
      exact Real.fourierInv_eq_fourier_neg _ v
    rw [hfun]
    exact ((LinearIsometryEquiv.neg ℝ).measurePreserving.integrable_comp_emb
      (Homeomorph.neg _).measurableEmbedding).symm
  have htoLp :
      Integrable (𝓕⁻ (fun v : EuclideanSpace ℝ (Fin (q - 1)) => g (WithLp.ofLp v))) ↔
        Integrable (fun u : Fin (q - 1) → ℝ =>
          𝓕⁻ (fun v : EuclideanSpace ℝ (Fin (q - 1)) => g (WithLp.ofLp v))
            (WithLp.toLp 2 u)) :=
    ((PiLp.volume_preserving_toLp (Fin (q - 1))).integrable_comp_emb
      (MeasurableEquiv.toLp 2 (Fin (q - 1) → ℝ)).measurableEmbedding).symm
  have hscale :
      Integrable (fun u : Fin (q - 1) → ℝ =>
        𝓕⁻ (fun v : EuclideanSpace ℝ (Fin (q - 1)) => g (WithLp.ofLp v))
          (WithLp.toLp 2 u)) ↔
      Integrable (fun t : Fin (q - 1) → ℝ =>
        𝓕⁻ (fun v : EuclideanSpace ℝ (Fin (q - 1)) => g (WithLp.ofLp v))
          (WithLp.toLp 2 ((1 / (2 * Real.pi)) • t))) := by
    have hc : (1 / (2 * Real.pi) : ℝ) ≠ 0 := one_div_ne_zero Real.two_pi_pos.ne'
    exact (MeasureTheory.integrable_comp_smul_iff (volume : Measure (Fin (q - 1) → ℝ)) _ hc).symm
  have hcongr :
      Integrable (fun t : Fin (q - 1) → ℝ =>
        𝓕⁻ (fun v : EuclideanSpace ℝ (Fin (q - 1)) => g (WithLp.ofLp v))
          (WithLp.toLp 2 ((1 / (2 * Real.pi)) • t))) ↔
      Integrable (onShellRegCumulant q g) := by
    refine integrable_congr (.of_forall fun t => ?_)
    exact (onShellRegCumulant_eq_fourierInv q g t).symm
  exact hneg.trans (htoLp.trans (hscale.trans hcongr))

/-- **Fourier inversion for regularized on-shell cumulants**: inverting
$\bar{k}_q^\beta(\vec{t})$ recovers $F(\vec{\omega})$. -/
theorem onShellRegCumulant_fourier_inversion {q : ℕ} {F : (Fin (q - 1) → ℝ) → ℂ}
    {ω : Fin (q - 1) → ℝ} (hF : Integrable F) (hk : Integrable (onShellRegCumulant q F))
    (hcont : ContinuousAt F ω) :
    freqFourierTransform q (onShellRegCumulant q F) ω = F ω := by
  rw [← fourier_fourierInv_toLp_eq]
  have h1 : Integrable (fun v : EuclideanSpace ℝ (Fin (q - 1)) => F (WithLp.ofLp v)) :=
    (integrable_comp_ofLp_iff q F).mpr hF
  have h2 : Integrable (𝓕 (fun v : EuclideanSpace ℝ (Fin (q - 1)) => F (WithLp.ofLp v))) :=
    (integrable_fourier_comp_ofLp_iff q F).mpr hk
  have h3 : ContinuousAt (fun v : EuclideanSpace ℝ (Fin (q - 1)) => F (WithLp.ofLp v))
      (WithLp.toLp 2 ω) :=
    hcont.comp (PiLp.continuous_ofLp 2 (fun _ : Fin (q - 1) => ℝ)).continuousAt
  exact h1.fourier_fourierInv_eq h2 h3

/-- **Generalized KMS relation**: Fourier inversion of the on-shell thermal free cumulant
$k_q^\beta(\vec{t})$ recovers $F(\vec{\omega}) e^{-\beta \vec{\omega}\cdot\vec{\ell}_q}$. -/
theorem onShellThermalCumulant_fourier_inversion {q : ℕ} {F : (Fin (q - 1) → ℝ) → ℂ}
    {β : ℝ} {ω : Fin (q - 1) → ℝ} (hF : Integrable (thermalSpectrum q F β))
    (hk : Integrable (onShellThermalCumulant q F β)) (hcont : ContinuousAt F ω) :
    freqFourierTransform q (onShellThermalCumulant q F β) ω =
      F ω * (Real.exp (-β * ∑ m, ω m * ladderShift q m) : ℂ) := by
  have hk' : Integrable (onShellRegCumulant q (thermalSpectrum q F β)) := by
    refine hk.congr (.of_forall fun t => ?_)
    exact onShellThermalCumulant_eq_onShellRegCumulant q F β t
  have hcont_exp : Continuous (fun ω' : Fin (q - 1) → ℝ =>
      (Real.exp (-β * ∑ m, ω' m * ladderShift q m) : ℂ)) := by
    fun_prop
  have hcont' : ContinuousAt (thermalSpectrum q F β) ω :=
    hcont.mul hcont_exp.continuousAt
  have hinv := onShellRegCumulant_fourier_inversion hF hk' hcont'
  rw [thermalSpectrum_apply] at hinv
  rw [← hinv]
  simp only [freqFourierTransform_apply]
  congr 2
  ext t
  rw [onShellThermalCumulant_eq_onShellRegCumulant q F β t]

theorem onShellRegCumulant_continuous (q : ℕ) {g : (Fin (q - 1) → ℝ) → ℂ}
    (hg : Integrable g) : Continuous (onShellRegCumulant q g) := by
  have hfun : onShellRegCumulant q g = fun t =>
      𝓕⁻ (fun v : EuclideanSpace ℝ (Fin (q - 1)) => g (WithLp.ofLp v))
        (WithLp.toLp 2 ((1 / (2 * Real.pi)) • t)) := by
    ext t
    exact onShellRegCumulant_eq_fourierInv q g t
  rw [hfun]
  have hFcont :
      Continuous (𝓕⁻ (fun v : EuclideanSpace ℝ (Fin (q - 1)) => g (WithLp.ofLp v))) := by
    have hcomp : 𝓕⁻ (fun v : EuclideanSpace ℝ (Fin (q - 1)) => g (WithLp.ofLp v)) =
        fun w => 𝓕 (fun v : EuclideanSpace ℝ (Fin (q - 1)) => g (WithLp.ofLp v)) (-w) := by
      ext w
      exact Real.fourierInv_eq_fourier_neg _ w
    rw [hcomp]
    refine (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ ((integrable_comp_ofLp_iff q g).mpr hg)).comp continuous_neg
  have ht : Continuous (fun t : Fin (q - 1) → ℝ =>
      WithLp.toLp 2 ((1 / (2 * Real.pi)) • t)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin (q - 1) => ℝ)).comp
      (continuous_const_smul (1 / (2 * Real.pi)))
  exact hFcont.comp ht

theorem onShellThermalCumulant_continuous (q : ℕ) {F : (Fin (q - 1) → ℝ) → ℂ} {β : ℝ}
    (hF : Integrable (thermalSpectrum q F β)) :
    Continuous (onShellThermalCumulant q F β) := by
  have hfun : onShellThermalCumulant q F β = onShellRegCumulant q (thermalSpectrum q F β) := by
    ext t
    exact onShellThermalCumulant_eq_onShellRegCumulant q F β t
  rw [hfun]
  exact onShellRegCumulant_continuous q hF

/-! ### 3. The $q = 2$ KMS / Fluctuation-Dissipation Relation -/

theorem ladderShift_two : ladderShift 2 0 = 1 / 2 := by
  norm_num [ladderShift_apply]

theorem thermalSpectrum_two_apply (F : (Fin 1 → ℝ) → ℂ) (β : ℝ) (ω : Fin 1 → ℝ) :
    thermalSpectrum 2 F β ω = F ω * (Real.exp (-β * ω 0 / 2) : ℂ) := by
  rw [thermalSpectrum_apply, Fin.sum_univ_one, ladderShift_two]
  congr 2
  ring

theorem thermalSpectrum_two_kms {F : (Fin 1 → ℝ) → ℂ} (heven : ∀ ω, F (-ω) = F ω)
    (β : ℝ) (ω : Fin 1 → ℝ) :
    thermalSpectrum 2 F β (-ω) =
      (Real.exp (β * ω 0) : ℂ) * thermalSpectrum 2 F β ω := by
  rw [thermalSpectrum_two_apply, thermalSpectrum_two_apply, heven ω, Pi.neg_apply]
  have hexp : Real.exp (-β * -ω 0 / 2) = Real.exp (β * ω 0) * Real.exp (-β * ω 0 / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp, Complex.ofReal_mul]
  ring

/-- **$q = 2$ KMS / fluctuation-dissipation detailed balance relation**:
for even $F$, the Fourier transform $k_2^\beta(\omega)$ satisfies
$k_2^\beta(-\omega) = e^{\beta\omega} k_2^\beta(\omega)$. -/
theorem onShellThermalCumulant_two_kms {F : (Fin 1 → ℝ) → ℂ} {β : ℝ} {ω : Fin 1 → ℝ}
    (hF : Integrable (thermalSpectrum 2 F β))
    (hk : Integrable (onShellThermalCumulant 2 F β))
    (heven : ∀ ω', F (-ω') = F ω') (hcont : ContinuousAt F ω) :
    freqFourierTransform 2 (onShellThermalCumulant 2 F β) (-ω) =
      (Real.exp (β * ω 0) : ℂ) *
        freqFourierTransform 2 (onShellThermalCumulant 2 F β) ω := by
  have hcont_neg : ContinuousAt F (-ω) := by
    have hcont' : ContinuousAt F (-(-ω)) := by simpa only [neg_neg] using hcont
    have hcomp : ContinuousAt (fun ω' : Fin 1 → ℝ => F (-ω')) (-ω) :=
      hcont'.comp continuous_neg.continuousAt
    simpa only [heven] using hcomp
  have h1 := onShellThermalCumulant_fourier_inversion hF hk hcont_neg
  have h2 := onShellThermalCumulant_fourier_inversion hF hk hcont
  rw [← thermalSpectrum_apply 2 F β (-ω)] at h1
  rw [← thermalSpectrum_apply 2 F β ω] at h2
  rw [h1, h2, thermalSpectrum_two_kms heven]

end Papers.arxiv_2204_11679

end
