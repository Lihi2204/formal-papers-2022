module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nitish Deshpande, Miguel R. Castellanos,
   Saeed R. Khosravirad, Jinfeng Du, Harish Viswanathan, Robert W. Heath, "A wideband
   generalization of the near-field region for extremely large phased-arrays", arXiv:2206.14323
   (v1), https://arxiv.org/abs/2206.14323. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_14323.SystemModel

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Normalized Beamforming Gains and Fresnel Summation Approximation

This module formalizes Section III up to Lemma 1 (`lem: mu r theta f`) of Deshpande et al.,
*A wideband generalization of the near-field region for extremely large phased-arrays*
(`arXiv:2206.14323v1`), including the Table II normalized beamforming gains, Cauchy–Schwarz unit
upper bounds, the Dirichlet-kernel closed form of the far-field wideband gain, the Fresnel phase
decomposition into wideband ($\phi_{\mathrm{wb}}$) and near-field ($\phi_{\mathrm{nf}}$) terms,
and the explicit $\mathcal{O}(1/r^2)$ approximation error bound between $\mu_{\mathrm{nf,wb}}(f)$
and $\mu_{\mathrm{nf,wb}}^{\mathrm{approx}}(\bar{f})$.

## Main declarations

* `gainNfWb`, `gainFfWb`, `gainNfNb`, `gainNfWb_le_one`, `gainFfWb_le_one`, `gainNfNb_le_one`:
  normalized beamforming gains and Cauchy–Schwarz upper bounds $\le 1$.
* `gainFfWb_eq_one_of_mem_int`, `gainFfWb_eq_abs_sin_div`: Dirichlet-kernel closed form for the
  far-field wideband gain.
* `phaseWb`, `phaseNf`, `gainNfWbApprox`, `gainNfWbFresnel_eq_gainNfWbApprox`,
  `abs_gainNfWb_sub_gainNfWbApprox_le`, `gainNfWb_sub_gainNfWbApprox_isBigO`:
  Fresnel-region phase decomposition into wideband and near-field terms, exact algebraic identity
  on the Fresnel channel model, and rigorous $\mathcal{O}(1/r^2)$ approximation bound.
* `gainNfWbApprox_carrier_invariant`, `gainNfWbApprox_eq_gainFfWb_of_phaseNf_zero`,
  `gainNfWbApprox_narrowband_eq`: carrier-frequency invariance and far-field / narrowband
  specializations.

## Source correspondence

* `main_Nitish_ieee_wcl_v10_sc.tex` (`arXiv:2206.14323v1`):
  - Section III Table II (`\label{tab: norm array gain}`, `L588-612`): `gainNfWb`, `gainFfWb`,
    `gainNfNb`, `gainNfWb_le_one`, `gainFfWb_le_one`, `gainNfNb_le_one`,
    `gainFfWb_eq_one_of_mem_int`, `gainFfWb_eq_abs_sin_div`.
  - Section III Lemma 1 (`\label{lem: mu r theta f}`, Equations (4)–(5), `L626-655`): `phaseWb`,
    `phaseNf`, `gainNfWbApprox`, `gainNfWbFresnel_eq_gainNfWbApprox`,
    `abs_gainNfWb_sub_gainNfWbApprox_le`, `gainNfWb_sub_gainNfWbApprox_isBigO`,
    `gainNfWbApprox_carrier_invariant`, `gainNfWbApprox_eq_gainFfWb_of_phaseNf_zero`,
    `gainNfWbApprox_narrowband_eq`.

## Formalization Notes

None for Lemma 1.
-/

public section

namespace Papers.arxiv_2206_14323

open Complex Filter Real
open scoped ComplexInnerProductSpace

/-! ### 1. Normalized Beamforming Gains and Cauchy–Schwarz Bounds -/

/-- Normalized near-field wideband beamforming gain
$\mu_{\mathrm{nf,wb}}(f) = \frac{1}{\sqrt{G N}} |\mathbf{h}_{\mathrm{nf,wb}}^*(f)
\mathbf{f}_{\mathrm{ff,nb}}|$. -/
noncomputable def gainNfWb (N : ℕ) (d r θ f fc c G : ℝ) : ℝ :=
  ‖⟪channelNfWb N d r θ f fc c G, beamformerFfNb N d r θ fc c G⟫‖ /
    Real.sqrt (G * (N : ℝ))

theorem gainNfWb_def (N : ℕ) (d r θ f fc c G : ℝ) :
    gainNfWb N d r θ f fc c G =
      ‖⟪channelNfWb N d r θ f fc c G, beamformerFfNb N d r θ fc c G⟫‖ /
        Real.sqrt (G * (N : ℝ)) := by rfl

/-- Normalized far-field wideband beamforming gain
$\mu_{\mathrm{ff,wb}}(f) = \frac{1}{\sqrt{G N}} |\mathbf{h}_{\mathrm{ff,wb}}^*(f)
\mathbf{f}_{\mathrm{ff,nb}}|$. -/
noncomputable def gainFfWb (N : ℕ) (d r θ f fc c G : ℝ) : ℝ :=
  ‖⟪channelFfWb N d r θ f fc c G, beamformerFfNb N d r θ fc c G⟫‖ /
    Real.sqrt (G * (N : ℝ))

theorem gainFfWb_def (N : ℕ) (d r θ f fc c G : ℝ) :
    gainFfWb N d r θ f fc c G =
      ‖⟪channelFfWb N d r θ f fc c G, beamformerFfNb N d r θ fc c G⟫‖ /
        Real.sqrt (G * (N : ℝ)) := by rfl

/-- Normalized near-field narrowband beamforming gain
$\mu_{\mathrm{nf,nb}} = \frac{1}{\sqrt{G N}} |\mathbf{h}_{\mathrm{nf,nb}}^*
\mathbf{f}_{\mathrm{ff,nb}}|$. -/
noncomputable def gainNfNb (N : ℕ) (d r θ fc c G : ℝ) : ℝ :=
  ‖⟪channelNfNb N d r θ fc c G, beamformerFfNb N d r θ fc c G⟫‖ /
    Real.sqrt (G * (N : ℝ))

theorem gainNfNb_def (N : ℕ) (d r θ fc c G : ℝ) :
    gainNfNb N d r θ fc c G =
      ‖⟪channelNfNb N d r θ fc c G, beamformerFfNb N d r θ fc c G⟫‖ /
        Real.sqrt (G * (N : ℝ)) := by rfl

/-- Normalized beamforming gain evaluated on the Fresnel channel model `channelNfWbFresnel`. -/
noncomputable def gainNfWbFresnel (N : ℕ) (d r θ f fc c G : ℝ) : ℝ :=
  ‖⟪channelNfWbFresnel N d r θ f fc c G, beamformerFfNb N d r θ fc c G⟫‖ /
    Real.sqrt (G * (N : ℝ))

theorem gainNfWbFresnel_def (N : ℕ) (d r θ f fc c G : ℝ) :
    gainNfWbFresnel N d r θ f fc c G =
      ‖⟪channelNfWbFresnel N d r θ f fc c G, beamformerFfNb N d r θ fc c G⟫‖ /
        Real.sqrt (G * (N : ℝ)) := by rfl

private lemma gain_le_one_aux {N : ℕ} (hN : 0 < N) {G : ℝ} (hG : 0 < G)
    {h f : EuclideanSpace ℂ (Fin N)} (hh : ‖h‖ = Real.sqrt ((N : ℝ) * G))
    (hf : ‖f‖ = 1) :
    ‖⟪h, f⟫‖ / Real.sqrt (G * (N : ℝ)) ≤ 1 := by
  have hGN : 0 < G * (N : ℝ) := mul_pos hG (Nat.cast_pos.mpr hN)
  have hsq : 0 < Real.sqrt (G * (N : ℝ)) := Real.sqrt_pos.mpr hGN
  refine (div_le_one hsq).mpr ?_
  calc ‖⟪h, f⟫‖ ≤ ‖h‖ * ‖f‖ := norm_inner_le_norm h f
    _ = Real.sqrt ((N : ℝ) * G) * 1 := by rw [hh, hf]
    _ = Real.sqrt (G * (N : ℝ)) := by rw [mul_one, mul_comm]

theorem gainNfWb_nonneg (N : ℕ) (d r θ f fc c G : ℝ) : 0 ≤ gainNfWb N d r θ f fc c G := by
  rw [gainNfWb_def]; positivity

theorem gainFfWb_nonneg (N : ℕ) (d r θ f fc c G : ℝ) : 0 ≤ gainFfWb N d r θ f fc c G := by
  rw [gainFfWb_def]; positivity

theorem gainNfNb_nonneg (N : ℕ) (d r θ fc c G : ℝ) : 0 ≤ gainNfNb N d r θ fc c G := by
  rw [gainNfNb_def]; positivity

/-- Cauchy–Schwarz upper bound $\mu_{\mathrm{nf,wb}}(f) \le 1$ (0 dB maximum). -/
theorem gainNfWb_le_one {N : ℕ} (hN : 0 < N) {G : ℝ} (hG : 0 < G) (d r θ f fc c : ℝ) :
    gainNfWb N d r θ f fc c G ≤ 1 := by
  rw [gainNfWb_def]
  exact gain_le_one_aux hN hG (norm_channelNfWb hG.le d r θ f fc c)
    (norm_beamformerFfNb_eq_one hN hG d r θ fc c)

/-- Cauchy–Schwarz upper bound $\mu_{\mathrm{ff,wb}}(f) \le 1$. -/
theorem gainFfWb_le_one {N : ℕ} (hN : 0 < N) {G : ℝ} (hG : 0 < G) (d r θ f fc c : ℝ) :
    gainFfWb N d r θ f fc c G ≤ 1 := by
  rw [gainFfWb_def]
  exact gain_le_one_aux hN hG (norm_channelFfWb hG.le d r θ f fc c)
    (norm_beamformerFfNb_eq_one hN hG d r θ fc c)

/-- Cauchy–Schwarz upper bound $\mu_{\mathrm{nf,nb}} \le 1$. -/
theorem gainNfNb_le_one {N : ℕ} (hN : 0 < N) {G : ℝ} (hG : 0 < G) (d r θ fc c : ℝ) :
    gainNfNb N d r θ fc c G ≤ 1 := by
  rw [gainNfNb_def]
  exact gain_le_one_aux hN hG (norm_channelNfNb hG.le d r θ fc c)
    (norm_beamformerFfNb_eq_one hN hG d r θ fc c)

private lemma star_cexp_neg_two_pi_I_mul (x : ℝ) :
    star (Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

private lemma gain_inner_phase_sum {N : ℕ} (hN : 0 < N) {G : ℝ} (hG : 0 < G)
    (α β : Fin N → ℝ) :
    ‖⟪WithLp.toLp 2 fun n ↦
        (Real.sqrt G : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (α n : ℂ)),
      ((Real.sqrt ((N : ℝ) * G))⁻¹ : ℂ) • WithLp.toLp 2 fun n ↦
        (Real.sqrt G : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (β n : ℂ))⟫‖ /
      Real.sqrt (G * (N : ℝ)) =
      ‖((N : ℂ)⁻¹) * ∑ n : Fin N,
        Complex.exp (2 * Real.pi * Complex.I * ((α n - β n : ℝ) : ℂ))‖ := by
  have hGN : 0 < G * (N : ℝ) := mul_pos hG (Nat.cast_pos.mpr hN)
  have hsqG : (Real.sqrt G : ℂ) * (Real.sqrt G : ℂ) = (G : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hG.le
  have hinner :
      ⟪WithLp.toLp 2 fun n : Fin N ↦
          (Real.sqrt G : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (α n : ℂ)),
        ((Real.sqrt ((N : ℝ) * G))⁻¹ : ℂ) • WithLp.toLp 2 fun n : Fin N ↦
          (Real.sqrt G : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (β n : ℂ))⟫ =
        ((Real.sqrt ((N : ℝ) * G))⁻¹ : ℂ) * (G : ℂ) *
          ∑ n : Fin N, Complex.exp (2 * Real.pi * Complex.I * ((α n - β n : ℝ) : ℂ)) := by
    rw [inner_smul_right, PiLp.inner_apply]
    have hterm : ∀ n : Fin N,
        ⟪(Real.sqrt G : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (α n : ℂ)),
          (Real.sqrt G : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (β n : ℂ))⟫ =
          (G : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((α n - β n : ℝ) : ℂ)) := by
      intro n
      rw [RCLike.inner_apply, map_mul, Complex.conj_ofReal, ← Complex.star_def,
        star_cexp_neg_two_pi_I_mul]
      have hexp :
          Complex.exp (-2 * Real.pi * Complex.I * (β n : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * (α n : ℂ)) =
            Complex.exp (2 * Real.pi * Complex.I * ((α n - β n : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      calc (Real.sqrt G : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (β n : ℂ)) *
            ((Real.sqrt G : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (α n : ℂ)))
          = ((Real.sqrt G : ℂ) * (Real.sqrt G : ℂ)) *
              (Complex.exp (-2 * Real.pi * Complex.I * (β n : ℂ)) *
                Complex.exp (2 * Real.pi * Complex.I * (α n : ℂ))) := by ring
        _ = (G : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((α n - β n : ℝ) : ℂ)) := by
            rw [hsqG, hexp]
    simp_rw [hterm, ← Finset.mul_sum]
    ring
  rw [hinner, norm_mul, norm_mul, ← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_inv, abs_of_pos (Real.sqrt_pos.mpr (by linarith)),
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hG]
  have hNG_pos : 0 < (N : ℝ) * G := by linarith
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [norm_mul, norm_inv, Complex.norm_natCast, div_eq_mul_inv, mul_comm G (N : ℝ)]
  have hscalar :
      (Real.sqrt ((N : ℝ) * G))⁻¹ * G * (Real.sqrt ((N : ℝ) * G))⁻¹ = (N : ℝ)⁻¹ := by
    field_simp [hG.ne', hN_ne, (Real.sqrt_pos.mpr hNG_pos).ne']
    exact (Real.sq_sqrt hNG_pos.le).symm
  calc (Real.sqrt ((N : ℝ) * G))⁻¹ * G *
        ‖∑ n : Fin N, Complex.exp (2 * Real.pi * Complex.I * ((α n - β n : ℝ) : ℂ))‖ *
        (Real.sqrt ((N : ℝ) * G))⁻¹
      = ((Real.sqrt ((N : ℝ) * G))⁻¹ * G * (Real.sqrt ((N : ℝ) * G))⁻¹) *
          ‖∑ n : Fin N, Complex.exp (2 * Real.pi * Complex.I * ((α n - β n : ℝ) : ℂ))‖ := by ring
    _ = (N : ℝ)⁻¹ *
          ‖∑ n : Fin N, Complex.exp (2 * Real.pi * Complex.I * ((α n - β n : ℝ) : ℂ))‖ := by
        rw [hscalar]

/-- Exact complex exponential sum representation of $\mu_{\mathrm{nf,wb}}(f)$. -/
theorem gainNfWb_eq_norm_sum {N : ℕ} (hN : 0 < N) {G : ℝ} (hG : 0 < G)
    (d r θ f fc c : ℝ) :
    gainNfWb N d r θ f fc c G =
      ‖((N : ℂ)⁻¹) * ∑ n : Fin N,
        Complex.exp (2 * Real.pi * Complex.I *
          (((antennaDist r θ (antennaCoord N d n) / c * (fc + f) -
            (r - antennaCoord N d n * Real.sin θ) / c * fc : ℝ) : ℂ)))‖ := by
  rw [gainNfWb_def, channelNfWb_def, beamformerFfNb_def, channelFfNb_def, channelFfWb_def]
  simp only [add_zero]
  exact gain_inner_phase_sum hN hG _ _

/-- Exact complex exponential sum representation of $\mu_{\mathrm{ff,wb}}(f)$. -/
theorem gainFfWb_eq_norm_sum {N : ℕ} (hN : 0 < N) {G : ℝ} (hG : 0 < G)
    {fc c : ℝ} (hfc : fc ≠ 0) (hc : c ≠ 0) (d r θ f : ℝ) :
    gainFfWb N d r θ f fc c G =
      ‖((N : ℂ)⁻¹) * ∑ n : Fin N,
        Complex.exp (-2 * Real.pi * Complex.I *
          (((n : ℝ) * normSpacing d c fc * Real.sin θ * normFreq f fc : ℝ) : ℂ))‖ := by
  rw [gainFfWb_def, channelFfWb_def, beamformerFfNb_def, channelFfNb_def, channelFfWb_def]
  simp only [add_zero]
  have h := gain_inner_phase_sum hN hG
    (fun n : Fin N ↦ (r - antennaCoord N d n * Real.sin θ) / c * (fc + f))
    (fun n : Fin N ↦ (r - antennaCoord N d n * Real.sin θ) / c * fc)
  rw [h]
  set C₀ : ℝ := r / c * f + ((N : ℝ) - 1) / 2 * normSpacing d c fc * Real.sin θ * normFreq f fc
  have hfactor :
      (∑ n : Fin N, Complex.exp (2 * Real.pi * Complex.I *
        (((r - antennaCoord N d n * Real.sin θ) / c * (fc + f) -
          (r - antennaCoord N d n * Real.sin θ) / c * fc : ℝ) : ℂ))) =
        Complex.exp (2 * Real.pi * Complex.I * (C₀ : ℂ)) *
          ∑ n : Fin N, Complex.exp (-2 * Real.pi * Complex.I *
            (((n : ℝ) * normSpacing d c fc * Real.sin θ * normFreq f fc : ℝ) : ℂ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← Complex.exp_add]
    congr 1
    have hph :
        (r - antennaCoord N d n * Real.sin θ) / c * (fc + f) -
          (r - antennaCoord N d n * Real.sin θ) / c * fc =
          C₀ - (n : ℝ) * normSpacing d c fc * Real.sin θ * normFreq f fc := by
      dsimp only [C₀]
      rw [antennaCoord_apply, normSpacing_apply, wavelength_apply, normFreq_apply]
      field_simp [hc, hfc]
      ring
    rw [hph]
    push_cast
    ring
  set S : ℂ := ∑ n : Fin N, Complex.exp (-2 * Real.pi * Complex.I *
    (((n : ℝ) * normSpacing d c fc * Real.sin θ * normFreq f fc : ℝ) : ℂ))
  have harg : 2 * Real.pi * Complex.I * (C₀ : ℂ) = (((2 * Real.pi * C₀ : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  have hmul :
      (N : ℂ)⁻¹ * (Complex.exp (2 * Real.pi * Complex.I * (C₀ : ℂ)) * S) =
        Complex.exp (((2 * Real.pi * C₀ : ℝ) : ℂ) * Complex.I) * ((N : ℂ)⁻¹ * S) := by
    rw [harg]; ring
  rw [hfactor, hmul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- When $\bar{d} \sin \theta \bar{f} = k \in \mathbb{Z}$, all terms in the far-field wideband
phase sum align coherently and $\mu_{\mathrm{ff,wb}}(f) = 1$. -/
theorem gainFfWb_eq_one_of_mem_int {N : ℕ} (hN : 0 < N) {G : ℝ} (hG : 0 < G)
    {fc c : ℝ} (hfc : fc ≠ 0) (hc : c ≠ 0) (d r θ f : ℝ) {k : ℤ}
    (hk : normSpacing d c fc * Real.sin θ * normFreq f fc = (k : ℝ)) :
    gainFfWb N d r θ f fc c G = 1 := by
  rw [gainFfWb_eq_norm_sum hN hG hfc hc d r θ f]
  have hterm : ∀ n : Fin N,
      Complex.exp (-2 * Real.pi * Complex.I *
        (((n : ℝ) * normSpacing d c fc * Real.sin θ * normFreq f fc : ℝ) : ℂ)) = 1 := by
    intro n
    have h1 : (n : ℝ) * normSpacing d c fc * Real.sin θ * normFreq f fc =
        (((n : ℤ) * k : ℤ) : ℝ) := by
      calc (n : ℝ) * normSpacing d c fc * Real.sin θ * normFreq f fc
          = (n : ℝ) * (normSpacing d c fc * Real.sin θ * normFreq f fc) := by ring
        _ = (n : ℝ) * (k : ℝ) := by rw [hk]
        _ = (((n : ℤ) * k : ℤ) : ℝ) := by push_cast; ring
    have heq :
        (((n : ℝ) * normSpacing d c fc * Real.sin θ * normFreq f fc : ℝ) : ℂ) =
          (((n : ℤ) * k : ℤ) : ℂ) := by
      rw [h1]; norm_cast
    rw [heq, show -2 * Real.pi * Complex.I * (((n : ℤ) * k : ℤ) : ℂ) =
        (-((n : ℤ) * k) : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I _
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), norm_one]

/-- Dirichlet-kernel closed form for the far-field wideband beamforming gain
$\mu_{\mathrm{ff,wb}}(f)$: when $\bar{d} \sin \theta \bar{f} \notin \mathbb{Z}$,
$\mu_{\mathrm{ff,wb}}(f) = \left|\frac{\sin(\pi N \bar{d} \sin \theta \bar{f})}{N
\sin(\pi \bar{d} \sin \theta \bar{f})}\right|$. -/
theorem gainFfWb_eq_abs_sin_div {N : ℕ} (hN : 0 < N) {G : ℝ} (hG : 0 < G)
    {fc c : ℝ} (hfc : fc ≠ 0) (hc : c ≠ 0) (d r θ f : ℝ)
    (hnot : ∀ k : ℤ, normSpacing d c fc * Real.sin θ * normFreq f fc ≠ (k : ℝ)) :
    gainFfWb N d r θ f fc c G =
      |Real.sin (Real.pi * (N : ℝ) * (normSpacing d c fc * Real.sin θ * normFreq f fc))| /
        ((N : ℝ) * |Real.sin (Real.pi * (normSpacing d c fc * Real.sin θ * normFreq f fc))|) := by
  rw [gainFfWb_eq_norm_sum hN hG hfc hc d r θ f]
  set u : ℝ := normSpacing d c fc * Real.sin θ * normFreq f fc
  have hu_mul : ∀ n : Fin N,
      (n : ℝ) * normSpacing d c fc * Real.sin θ * normFreq f fc = (n : ℝ) * u :=
    fun n ↦ by dsimp only [u]; ring
  simp_rw [hu_mul]
  let z : ℂ := Complex.exp (-2 * Real.pi * Complex.I * (u : ℂ))
  have hsum_pow :
      (∑ n : Fin N, Complex.exp (-2 * Real.pi * Complex.I *
        (((n : ℝ) * u : ℝ) : ℂ))) = ∑ n ∈ Finset.range N, z ^ n := by
    rw [Fin.sum_univ_eq_sum_range
      (fun n : ℕ ↦ Complex.exp (-2 * Real.pi * Complex.I * (((n : ℝ) * u : ℝ) : ℂ))) N]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    change Complex.exp (-2 * Real.pi * Complex.I * (((n : ℝ) * u : ℝ) : ℂ)) =
      (Complex.exp (-2 * Real.pi * Complex.I * (u : ℂ))) ^ n
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hsum_pow]
  have hsin_ne : Real.sin (Real.pi * u) ≠ 0 := by
    intro h0
    rcases Real.sin_eq_zero_iff.mp h0 with ⟨k, hk_eq⟩
    exact hnot k (mul_left_cancel₀ Real.pi_ne_zero (by linarith))
  have hz_ne : z ≠ 1 := by
    intro hz1
    apply hsin_ne
    have h2 := congrArg Complex.re hz1
    have harg : -2 * Real.pi * Complex.I * (u : ℂ) =
        (((-2 * Real.pi * u : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    change (Complex.exp (-2 * Real.pi * Complex.I * (u : ℂ))).re = (1 : ℂ).re at h2
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at h2
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
      Complex.one_re] at h2
    have hcos_sq : Real.cos (Real.pi * u) ^ 2 = 1 := by
      have hdbl : Real.cos (-2 * Real.pi * u) = 2 * Real.cos (Real.pi * u) ^ 2 - 1 := by
        rw [show -2 * Real.pi * u = -(2 * (Real.pi * u)) by ring, Real.cos_neg, Real.cos_two_mul]
      linarith
    have hss := Real.sin_sq_add_cos_sq (Real.pi * u)
    exact sq_eq_zero_iff.mp (by linarith)
  rw [geom_sum_eq hz_ne N]
  have hnorm_sub : ∀ w : ℝ,
      ‖Complex.exp (((-2 * w : ℝ) : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin w| := by
    intro w
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hnorm_sq : ‖(Real.cos (-2 * w) : ℂ) + (Real.sin (-2 * w) : ℂ) * Complex.I - 1‖ ^ 2 =
        (2 * |Real.sin w|) ^ 2 := by
      have hre : ((Real.cos (-2 * w) : ℂ) + (Real.sin (-2 * w) : ℂ) * Complex.I - 1).re =
          Real.cos (2 * w) - 1 := by
        simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, Complex.one_re]
        rw [show -2 * w = -(2 * w) by ring, Real.cos_neg]; ring
      have him : ((Real.cos (-2 * w) : ℂ) + (Real.sin (-2 * w) : ℂ) * Complex.I - 1).im =
          -Real.sin (2 * w) := by
        simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
          Complex.I_re, mul_zero, Complex.ofReal_re, Complex.I_im, mul_one, zero_add,
          Complex.one_im, sub_zero]
        rw [show -2 * w = -(2 * w) by ring, Real.sin_neg]; ring
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him, Real.cos_two_mul', Real.sin_two_mul]
      nlinarith [Real.sin_sq_add_cos_sq w, sq_abs (Real.sin w)]
    have hlhs : 0 ≤ ‖(Real.cos (-2 * w) : ℂ) + (Real.sin (-2 * w) : ℂ) * Complex.I - 1‖ :=
      norm_nonneg _
    have hrhs : 0 ≤ 2 * |Real.sin w| := by positivity
    exact (sq_eq_sq₀ hlhs hrhs).mp (by simpa using hnorm_sq)
  have hnorm_num : ‖z ^ N - 1‖ = 2 * |Real.sin (Real.pi * (N : ℝ) * u)| := by
    have hzN : z ^ N = Complex.exp (((-2 * (Real.pi * (N : ℝ) * u) : ℝ) : ℂ) * Complex.I) := by
      change (Complex.exp (-2 * Real.pi * Complex.I * (u : ℂ))) ^ N = _
      rw [← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    rw [hzN]
    exact hnorm_sub _
  have hnorm_den : ‖z - 1‖ = 2 * |Real.sin (Real.pi * u)| := by
    have hz1 : z = Complex.exp (((-2 * (Real.pi * u) : ℝ) : ℂ) * Complex.I) := by
      change Complex.exp (-2 * Real.pi * Complex.I * (u : ℂ)) = _
      congr 1; push_cast; ring
    rw [hz1]
    exact hnorm_sub _
  rw [norm_mul, norm_inv, Complex.norm_natCast, norm_div, hnorm_num, hnorm_den]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hsn0 : |Real.sin (Real.pi * u)| ≠ 0 := abs_ne_zero.mpr hsin_ne
  field_simp [hN0, hsn0]

/-! ### 2. Fresnel Phase Decomposition and Lemma 1 (`lem: mu r theta f`) -/

/-- Wideband phase contribution $\phi_{\mathrm{wb}}(n) = -n \bar{d} \sin(\theta) \bar{f}$ at the
$n$-th antenna. -/
noncomputable def phaseWb (dbar θ fbar : ℝ) (n : ℕ) : ℝ :=
  -(n : ℝ) * dbar * Real.sin θ * fbar

theorem phaseWb_def (dbar θ fbar : ℝ) (n : ℕ) :
    phaseWb dbar θ fbar n = -(n : ℝ) * dbar * Real.sin θ * fbar := by rfl

@[simp]
theorem phaseWb_apply (dbar θ fbar : ℝ) (n : ℕ) :
    phaseWb dbar θ fbar n = -(n : ℝ) * dbar * Real.sin θ * fbar := by rfl

/-- Near-field quadratic phase contribution
$\phi_{\mathrm{nf}}(n) = (\bar{f} + 1) \frac{\bar{d}^2}{2 \bar{r}} \cos^2(\theta)
\left(n - \frac{N - 1}{2}\right)^2$ at the $n$-th antenna. -/
noncomputable def phaseNf (N : ℕ) (dbar rbar θ fbar : ℝ) (n : ℕ) : ℝ :=
  (fbar + 1) * (dbar ^ 2 / (2 * rbar)) * Real.cos θ ^ 2 *
    ((n : ℝ) - ((N : ℝ) - 1) / 2) ^ 2

theorem phaseNf_def (N : ℕ) (dbar rbar θ fbar : ℝ) (n : ℕ) :
    phaseNf N dbar rbar θ fbar n =
      (fbar + 1) * (dbar ^ 2 / (2 * rbar)) * Real.cos θ ^ 2 *
        ((n : ℝ) - ((N : ℝ) - 1) / 2) ^ 2 := by rfl

@[simp]
theorem phaseNf_apply (N : ℕ) (dbar rbar θ fbar : ℝ) (n : ℕ) :
    phaseNf N dbar rbar θ fbar n =
      (fbar + 1) * (dbar ^ 2 / (2 * rbar)) * Real.cos θ ^ 2 *
        ((n : ℝ) - ((N : ℝ) - 1) / 2) ^ 2 := by rfl

/-- Fresnel-approximated near-field wideband beamforming gain
$\mu_{\mathrm{nf,wb}}^{\mathrm{approx}}(\bar{f}) =
\left|\frac{1}{N} \sum_{n=0}^{N-1}
e^{j 2\pi (\phi_{\mathrm{wb}}(n) + \phi_{\mathrm{nf}}(n))}\right|$. -/
noncomputable def gainNfWbApprox (N : ℕ) (dbar rbar θ fbar : ℝ) : ℝ :=
  ‖((N : ℂ)⁻¹) * ∑ n : Fin N,
    Complex.exp (2 * Real.pi * Complex.I *
      ((phaseWb dbar θ fbar n + phaseNf N dbar rbar θ fbar n : ℝ) : ℂ))‖

theorem gainNfWbApprox_def (N : ℕ) (dbar rbar θ fbar : ℝ) :
    gainNfWbApprox N dbar rbar θ fbar =
      ‖((N : ℂ)⁻¹) * ∑ n : Fin N,
        Complex.exp (2 * Real.pi * Complex.I *
          ((phaseWb dbar θ fbar n + phaseNf N dbar rbar θ fbar n : ℝ) : ℂ))‖ := by rfl

@[simp]
theorem gainNfWbApprox_apply (N : ℕ) (dbar rbar θ fbar : ℝ) :
    gainNfWbApprox N dbar rbar θ fbar =
      ‖((N : ℂ)⁻¹) * ∑ n : Fin N,
        Complex.exp (2 * Real.pi * Complex.I *
          ((phaseWb dbar θ fbar n + phaseNf N dbar rbar θ fbar n : ℝ) : ℂ))‖ := by rfl

theorem gainNfWbApprox_nonneg (N : ℕ) (dbar rbar θ fbar : ℝ) :
    0 ≤ gainNfWbApprox N dbar rbar θ fbar := by
  rw [gainNfWbApprox_def]; exact norm_nonneg _

theorem gainNfWbApprox_le_one {N : ℕ} (hN : 0 < N) (dbar rbar θ fbar : ℝ) :
    gainNfWbApprox N dbar rbar θ fbar ≤ 1 := by
  rw [gainNfWbApprox_def, norm_mul, norm_inv, Complex.norm_natCast]
  have hsum : ‖∑ n : Fin N, Complex.exp (2 * Real.pi * Complex.I *
      ((phaseWb dbar θ fbar n + phaseNf N dbar rbar θ fbar n : ℝ) : ℂ))‖ ≤ (N : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    have hunit : ∀ n : Fin N, ‖Complex.exp (2 * Real.pi * Complex.I *
        ((phaseWb dbar θ fbar n + phaseNf N dbar rbar θ fbar n : ℝ) : ℂ))‖ = 1 := fun n ↦ by
      rw [show 2 * Real.pi * Complex.I *
          ((phaseWb dbar θ fbar n + phaseNf N dbar rbar θ fbar n : ℝ) : ℂ) =
          (((2 * Real.pi * (phaseWb dbar θ fbar n + phaseNf N dbar rbar θ fbar n) : ℝ) : ℂ) *
            Complex.I) by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    simp_rw [hunit]
    simp
  calc (N : ℝ)⁻¹ * ‖∑ n : Fin N, _‖ ≤ (N : ℝ)⁻¹ * (N : ℝ) := by gcongr
    _ = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')

/-- Carrier-frequency invariance of $\mu_{\mathrm{nf,wb}}^{\mathrm{approx}}$: the gain depends
only on the dimensionless parameters $(N, \bar{d}, \bar{r}, \theta, \bar{f})$. -/
theorem gainNfWbApprox_carrier_invariant {N : ℕ}
    {d₁ r₁ f₁ fc₁ c₁ d₂ r₂ f₂ fc₂ c₂ θ : ℝ}
    (hd : normSpacing d₁ c₁ fc₁ = normSpacing d₂ c₂ fc₂)
    (hr : normDist r₁ c₁ fc₁ = normDist r₂ c₂ fc₂)
    (hf : normFreq f₁ fc₁ = normFreq f₂ fc₂) :
    gainNfWbApprox N (normSpacing d₁ c₁ fc₁) (normDist r₁ c₁ fc₁) θ (normFreq f₁ fc₁) =
      gainNfWbApprox N (normSpacing d₂ c₂ fc₂) (normDist r₂ c₂ fc₂) θ (normFreq f₂ fc₂) := by
  rw [hd, hr, hf]

/-- Substituting the second-order Fresnel distance $r_n^{\mathrm{Fres}}$ for $r_n$ in the inner
product $\mathbf{h}_{\mathrm{nf,wb}}^*(f) \mathbf{f}_{\mathrm{ff,nb}}$ yields
$\mu_{\mathrm{nf,wb}}^{\mathrm{approx}}(\bar{f})$ exactly after factoring out the $n$-independent
phase term. -/
theorem gainNfWbFresnel_eq_gainNfWbApprox {N : ℕ} (hN : 0 < N) {G : ℝ} (hG : 0 < G)
    {r fc c : ℝ} (hr : r ≠ 0) (hfc : fc ≠ 0) (hc : c ≠ 0) (d θ f : ℝ) :
    gainNfWbFresnel N d r θ f fc c G =
      gainNfWbApprox N (normSpacing d c fc) (normDist r c fc) θ (normFreq f fc) := by
  rw [gainNfWbFresnel_def, channelNfWbFresnel_def, beamformerFfNb_def, channelFfNb_def,
    channelFfWb_def]
  simp only [add_zero]
  rw [gain_inner_phase_sum hN hG]
  rw [gainNfWbApprox_def]
  set C₀ : ℝ := normDist r c fc * normFreq f fc +
    ((N : ℝ) - 1) / 2 * normSpacing d c fc * Real.sin θ * normFreq f fc
  set S₂ : ℂ := ∑ n : Fin N, Complex.exp (2 * Real.pi * Complex.I *
    ((phaseWb (normSpacing d c fc) θ (normFreq f fc) n +
      phaseNf N (normSpacing d c fc) (normDist r c fc) θ (normFreq f fc) n : ℝ) : ℂ))
  have hfactor :
      (∑ n : Fin N, Complex.exp (2 * Real.pi * Complex.I *
        (((fresnelDist r θ (antennaCoord N d n) / c * (fc + f) -
          (r - antennaCoord N d n * Real.sin θ) / c * fc : ℝ) : ℂ)))) =
        Complex.exp (2 * Real.pi * Complex.I * (C₀ : ℂ)) * S₂ := by
    dsimp only [S₂]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← Complex.exp_add]
    congr 1
    have hph :
        fresnelDist r θ (antennaCoord N d n) / c * (fc + f) -
          (r - antennaCoord N d n * Real.sin θ) / c * fc =
          C₀ + (phaseWb (normSpacing d c fc) θ (normFreq f fc) n +
            phaseNf N (normSpacing d c fc) (normDist r c fc) θ (normFreq f fc) n) := by
      dsimp only [C₀]
      rw [fresnelDist_apply, antennaCoord_apply, phaseWb_apply, phaseNf_apply,
        normSpacing_apply, normDist_apply, wavelength_apply, normFreq_apply]
      field_simp [hr, hfc, hc]
      ring
    rw [hph]
    push_cast
    ring
  rw [hfactor]
  change ‖(N : ℂ)⁻¹ * (Complex.exp (2 * Real.pi * Complex.I * (C₀ : ℂ)) * S₂)‖ = ‖(N : ℂ)⁻¹ * S₂‖
  rw [show (N : ℂ)⁻¹ * (Complex.exp (2 * Real.pi * Complex.I * (C₀ : ℂ)) * S₂) =
      Complex.exp (2 * Real.pi * Complex.I * (C₀ : ℂ)) * ((N : ℂ)⁻¹ * S₂) by ring,
    norm_mul, show 2 * Real.pi * Complex.I * (C₀ : ℂ) = (((2 * Real.pi * C₀ : ℝ) : ℂ) * Complex.I)
      by push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma norm_exp_I_mul_sub_exp_I_mul_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| := by
  have hfact :
      Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I) =
        Complex.exp ((b : ℂ) * Complex.I) * (Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast; ring
  rw [hfact, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hnorm_eq :
      ‖(Real.cos (a - b) : ℂ) + (Real.sin (a - b) : ℂ) * Complex.I - 1‖ =
        2 * |Real.sin ((a - b) / 2)| := by
    have hsq :
        ‖(Real.cos (a - b) : ℂ) + (Real.sin (a - b) : ℂ) * Complex.I - 1‖ ^ 2 =
          (2 * |Real.sin ((a - b) / 2)|) ^ 2 := by
      have hre : ((Real.cos (a - b) : ℂ) + (Real.sin (a - b) : ℂ) * Complex.I - 1).re =
          Real.cos (2 * ((a - b) / 2)) - 1 := by
        simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, Complex.one_re]
        rw [show 2 * ((a - b) / 2) = a - b by ring]; ring
      have him : ((Real.cos (a - b) : ℂ) + (Real.sin (a - b) : ℂ) * Complex.I - 1).im =
          Real.sin (2 * ((a - b) / 2)) := by
        simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
          Complex.I_re, mul_zero, Complex.ofReal_re, Complex.I_im, mul_one, zero_add,
          Complex.one_im, sub_zero]
        rw [show 2 * ((a - b) / 2) = a - b by ring]; ring
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him, Real.cos_two_mul', Real.sin_two_mul]
      nlinarith [Real.sin_sq_add_cos_sq ((a - b) / 2), sq_abs (Real.sin ((a - b) / 2))]
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp (by simpa using hsq)
  rw [hnorm_eq]
  have hsin := Real.abs_sin_le_abs (x := (a - b) / 2)
  have hdiv : |(a - b) / 2| = |a - b| / 2 := by
    rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
  linarith

/-- Explicit Fresnel approximation error bound: for $N \ge 1$, $G > 0$, $d > 0$, $r \ge N d$,
$f_{\mathrm{c}} > 0$, and $c > 0$, the exact beamforming gain $\mu_{\mathrm{nf,wb}}(f)$ and the
Fresnel summation approximation $\mu_{\mathrm{nf,wb}}^{\mathrm{approx}}(\bar{f})$ satisfy
$|\mu_{\mathrm{nf,wb}}(f) - \mu_{\mathrm{nf,wb}}^{\mathrm{approx}}(\bar{f})| \le
\frac{9 \pi |f_{\mathrm{c}} + f| (N d)^3}{32 c r^2}$. -/
theorem abs_gainNfWb_sub_gainNfWbApprox_le {N : ℕ} (hN : 0 < N) {G : ℝ} (hG : 0 < G)
    {d r fc c : ℝ} (hd : 0 < d) (hr : 0 < r) (hfc : 0 < fc) (hc : 0 < c)
    (hdom : (N : ℝ) * d ≤ r) (θ f : ℝ) :
    |gainNfWb N d r θ f fc c G -
        gainNfWbApprox N (normSpacing d c fc) (normDist r c fc) θ (normFreq f fc)| ≤
      9 * Real.pi * |fc + f| * ((N : ℝ) * d) ^ 3 / (32 * c * r ^ 2) := by
  rw [← gainNfWbFresnel_eq_gainNfWbApprox hN hG hr.ne' hfc.ne' hc.ne' d θ f]
  rw [gainNfWb_eq_norm_sum hN hG d r θ f fc c]
  have hfr :
      gainNfWbFresnel N d r θ f fc c G =
        ‖((N : ℂ)⁻¹) * ∑ n : Fin N, Complex.exp (2 * Real.pi * Complex.I *
          (((fresnelDist r θ (antennaCoord N d n) / c * (fc + f) -
            (r - antennaCoord N d n * Real.sin θ) / c * fc : ℝ) : ℂ)))‖ := by
    rw [gainNfWbFresnel_def, channelNfWbFresnel_def, beamformerFfNb_def, channelFfNb_def,
      channelFfWb_def]
    simp only [add_zero]
    exact gain_inner_phase_sum hN hG _ _
  rw [hfr]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [← mul_sub, norm_mul, norm_inv, Complex.norm_natCast, ← Finset.sum_sub_distrib]
  set E : ℝ := 9 * Real.pi * |fc + f| * ((N : ℝ) * d) ^ 3 / (32 * c * r ^ 2)
  set F : Fin N → ℂ := fun n ↦
    Complex.exp (2 * Real.pi * Complex.I *
        (((antennaDist r θ (antennaCoord N d n) / c * (fc + f) -
          (r - antennaCoord N d n * Real.sin θ) / c * fc : ℝ) : ℂ))) -
      Complex.exp (2 * Real.pi * Complex.I *
        (((fresnelDist r θ (antennaCoord N d n) / c * (fc + f) -
          (r - antennaCoord N d n * Real.sin θ) / c * fc : ℝ) : ℂ)))
  have hterm : ∀ n : Fin N, ‖F n‖ ≤ E := by
    intro n
    dsimp only [F, E]
    set a : ℝ := 2 * Real.pi *
      (antennaDist r θ (antennaCoord N d n) / c * (fc + f) -
        (r - antennaCoord N d n * Real.sin θ) / c * fc)
    set b : ℝ := 2 * Real.pi *
      (fresnelDist r θ (antennaCoord N d n) / c * (fc + f) -
        (r - antennaCoord N d n * Real.sin θ) / c * fc)
    have ha : 2 * Real.pi * Complex.I *
        (((antennaDist r θ (antennaCoord N d n) / c * (fc + f) -
          (r - antennaCoord N d n * Real.sin θ) / c * fc : ℝ) : ℂ)) =
        (a : ℂ) * Complex.I := by dsimp only [a]; push_cast; ring
    have hb : 2 * Real.pi * Complex.I *
        (((fresnelDist r θ (antennaCoord N d n) / c * (fc + f) -
          (r - antennaCoord N d n * Real.sin θ) / c * fc : ℝ) : ℂ)) =
        (b : ℂ) * Complex.I := by dsimp only [b]; push_cast; ring
    rw [ha, hb]
    refine (norm_exp_I_mul_sub_exp_I_mul_le a b).trans ?_
    have hab : a - b =
        2 * Real.pi * ((fc + f) / c) *
          (antennaDist r θ (antennaCoord N d n) - fresnelDist r θ (antennaCoord N d n)) := by
      dsimp only [a, b]; ring
    rw [hab, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi), abs_div,
      abs_of_pos hc]
    have hdn_dom : 2 * |antennaCoord N d n| ≤ r := by
      have h1 := abs_antennaCoord_le_half_aperture hd.le n
      linarith
    have hrem := abs_antennaDist_sub_fresnelDist_le (θ := θ) hr hdn_dom
    have hdn_cube : |antennaCoord N d n| ^ 3 ≤ ((N : ℝ) * d / 2) ^ 3 := by
      gcongr
      exact abs_antennaCoord_le_half_aperture hd.le n
    calc 2 * Real.pi * (|fc + f| / c) *
          |antennaDist r θ (antennaCoord N d n) - fresnelDist r θ (antennaCoord N d n)|
        ≤ 2 * Real.pi * (|fc + f| / c) * ((9 / 8 : ℝ) * |antennaCoord N d n| ^ 3 / r ^ 2) := by
          gcongr
      _ ≤ 2 * Real.pi * (|fc + f| / c) * ((9 / 8 : ℝ) * ((N : ℝ) * d / 2) ^ 3 / r ^ 2) := by
          gcongr
      _ = 9 * Real.pi * |fc + f| * ((N : ℝ) * d) ^ 3 / (32 * c * r ^ 2) := by ring
  have hsum : ‖∑ n : Fin N, F n‖ ≤ (N : ℝ) * E := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ n : Fin N, ‖F n‖ ≤ ∑ _n : Fin N, E := Finset.sum_le_sum fun n _ ↦ hterm n
      _ = (N : ℝ) * E := by simp
  calc (N : ℝ)⁻¹ * ‖∑ n : Fin N, F n‖ ≤ (N : ℝ)⁻¹ * ((N : ℝ) * E) := by gcongr
    _ = E := by rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), one_mul]

/-- Asymptotic $\mathcal{O}(1/r^2)$ convergence of the Fresnel beamforming gain approximation as
$r \to \infty$ for fixed array parameters. -/
theorem gainNfWb_sub_gainNfWbApprox_isBigO {N : ℕ} (hN : 0 < N) {G : ℝ} (hG : 0 < G)
    {d fc c : ℝ} (hd : 0 < d) (hfc : 0 < fc) (hc : 0 < c) (θ f : ℝ) :
    (fun r : ℝ ↦
        gainNfWb N d r θ f fc c G -
          gainNfWbApprox N (normSpacing d c fc) (normDist r c fc) θ (normFreq f fc)) =O[atTop]
      (fun r : ℝ ↦ 1 / r ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨9 * Real.pi * |fc + f| * ((N : ℝ) * d) ^ 3 / (32 * c) + 1, ?_⟩
  rw [eventually_atTop]
  refine ⟨max 1 ((N : ℝ) * d), fun r hr ↦ ?_⟩
  have hr_pos : 0 < r := lt_of_lt_of_le one_pos (le_trans (le_max_left _ _) hr)
  have hdom : (N : ℝ) * d ≤ r := le_trans (le_max_right _ _) hr
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / r ^ 2)]
  have hle := abs_gainNfWb_sub_gainNfWbApprox_le hN hG hd hr_pos hfc hc hdom θ f
  calc |gainNfWb N d r θ f fc c G -
          gainNfWbApprox N (normSpacing d c fc) (normDist r c fc) θ (normFreq f fc)|
      ≤ (9 * Real.pi * |fc + f| * ((N : ℝ) * d) ^ 3 / (32 * c)) * (1 / r ^ 2) := by
        linarith [show 9 * Real.pi * |fc + f| * ((N : ℝ) * d) ^ 3 / (32 * c * r ^ 2) =
          (9 * Real.pi * |fc + f| * ((N : ℝ) * d) ^ 3 / (32 * c)) * (1 / r ^ 2) by ring]
    _ ≤ (9 * Real.pi * |fc + f| * ((N : ℝ) * d) ^ 3 / (32 * c) + 1) * (1 / r ^ 2) := by
        gcongr; linarith

/-- Dropping the near-field quadratic phase ($\phi_{\mathrm{nf}} = 0$) in
$\mu_{\mathrm{nf,wb}}^{\mathrm{approx}}(\bar{f})$ recovers the far-field wideband beamforming
gain $\mu_{\mathrm{ff,wb}}(f)$. -/
theorem gainNfWbApprox_eq_gainFfWb_of_phaseNf_zero {N : ℕ} (hN : 0 < N) {G : ℝ} (hG : 0 < G)
    {fc c : ℝ} (hfc : fc ≠ 0) (hc : c ≠ 0) (d r θ f : ℝ) :
    ‖((N : ℂ)⁻¹) * ∑ n : Fin N,
        Complex.exp (2 * Real.pi * Complex.I *
          ((phaseWb (normSpacing d c fc) θ (normFreq f fc) n : ℝ) : ℂ))‖ =
      gainFfWb N d r θ f fc c G := by
  rw [gainFfWb_eq_norm_sum hN hG hfc hc d r θ f]
  congr 2
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  congr 1
  rw [phaseWb_apply]
  push_cast
  ring

/-- Setting $\bar{f} = 0$ (hence $\phi_{\mathrm{wb}} = 0$) in
$\mu_{\mathrm{nf,wb}}^{\mathrm{approx}}(\bar{f})$ recovers the Fresnel approximation to the
near-field narrowband gain $\mu_{\mathrm{nf,nb}}$. -/
theorem gainNfWbApprox_narrowband_eq {N : ℕ} (hN : 0 < N) {G : ℝ} (hG : 0 < G)
    {r fc c : ℝ} (hr : r ≠ 0) (hfc : fc ≠ 0) (hc : c ≠ 0) (d θ : ℝ) :
    gainNfWbApprox N (normSpacing d c fc) (normDist r c fc) θ 0 =
      gainNfWbFresnel N d r θ 0 fc c G := by
  have h := (gainNfWbFresnel_eq_gainNfWbApprox hN hG hr hfc hc d θ 0).symm
  simpa [normFreq_apply] using h

end Papers.arxiv_2206_14323
