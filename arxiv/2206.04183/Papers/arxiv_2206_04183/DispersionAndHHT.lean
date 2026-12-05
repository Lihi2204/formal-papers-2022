module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongmin Song, Xiaoran Zhang, Sascha
   Eisenträger, Ankit Ankit, "High-order implicit time integration scheme with controllable
   numerical dissipation based on mixed-order Padé expansions", arXiv:2206.04183,
   https://arxiv.org/abs/2206.04183, DOI: https://doi.org/10.1016/j.compstruc.2023.107071.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_04183.ModalAnalysis

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Low-Frequency Accuracy, Period/Damping Asymptotics, and HHT-$\alpha$ Limit

Section 5.1–5.5 dispersion, dissipation, and
HHT-$\alpha$ comparison results inside `namespace Papers.arxiv_2206_04183` for Chongmin Song,
Xiaoran Zhang, Sascha Eisenträger, and Ankit Ankit, *"High-order implicit time integration scheme
with controllable numerical dissipation based on mixed-order Padé expansions"* (`arXiv:2206.04183`):

* **Low-frequency amplification and spectral radius asymptotics**:
  `R(2π x i) - exp(2π x i) = O(x^{L+M+1})` (`O(x^{2M+1})` when $\alpha = 1$), exact sharpness of
  the one-order accuracy reduction for $L < M$ and $\alpha \in [0, 1)$, and $1 - \rho = O(x^{2M})$.
* **Phase angle, period error, damping ratio, and amplitude ratio (`\label{subsec:Period-error}`–
  `\label{subsec:Discussion-on-selection}`)**:
  eventual positivity and coincidence `padePosPhaseAngle = padePhaseAngle` as $x \to 0^+$,
  phase error $O(x^{L+M+1})$ (`O(x^{2M+1})` at $\alpha = 1$), relative period error
  $O(x^{L+M})$ (`O(x^{2M})` at $\alpha = 1$), numerical damping ratio $\bar{\zeta} = O(x^{2M-1})
  \to 0$, and $N_p$-period amplitude ratio $\rho^{N_p/x} \to 1$ as $x \to 0^+$ (and $< 1$ for
  $x, N_p > 0$, $L < M$, $\alpha < 1$).
* **HHT-$\alpha$ scheme and high-frequency cubic limit**:
  $\rho_\infty(\alpha) = (1 + \alpha)/(1 - \alpha) \in [1/2, 1]$ on $\alpha \in [-1/3, 0]$,
  characteristic cubic polynomial coefficients `(hhtA1, hhtA2, hhtA3)` and high-frequency
  convergence as $x \to +\infty$ to
  $(t - \alpha/(1 + \alpha))(t + \rho_\infty(\alpha))^2$, proving $|t| \le \rho_\infty(\alpha)$
  for every asymptotic root when $\alpha \in [-1/3, 0]$.
* **Concrete benchmarks and coupled 2-DOF witness**: explicit $\alpha \in \{0, -0.05, -0.1, -0.3,
  -1/3\}$ HHT-$\alpha$ witnesses and low-frequency modal accuracy/damping bounds on
  `(coupledMassTwo, coupledStiffTwo)`.

## Main declarations

* `padeModeAmplification_sub_exp_isBigO`, `padeModeAmplification_sub_exp_isBigO_one`,
  `not_isBigO_padeModeAmplification_sub_exp_succ`, `one_sub_padeSpectralRadius_isBigO`.
* `eventually_padePosPhaseAngle_eq_padePhaseAngle`, `padePosPhaseAngle_sub_isBigO`,
  `padePosPhaseAngle_sub_isBigO_one`, `padeRelativePeriodError_isBigO`,
  `padeRelativePeriodError_isBigO_one`, `padeDampingRatio_isBigO`, `tendsto_padeAmplitudeRatio`.
* `hhtRhoInfty`, `hhtBeta`, `hhtGamma`, `hhtD`, `hhtA1`, `hhtA2`, `hhtA3`, `hhtCharPoly`,
  `hhtLimitCharPoly`, `hhtRhoInfty_mem_Icc`, `tendsto_hhtCoeffs_atTop`,
  `tendsto_eval_hhtCharPoly_atTop`, `hhtLimitCharPoly_eq_factor`,
  `hhtLimitRoot_abs_le_hhtRhoInfty`.
* `hht_alpha_concrete_witness`, `coupledTwo_lowFrequency_witness`.

## Source correspondence

`HighOrderTimeIntgNumDamping.tex` (`arXiv:2206.04183`),
Section `\label{sec:Analysis-of-time-stepping}`:
* `\label{eq:alpha2RhoInfty}`, `\label{fig:MathematicaCode-HHT}` (lines 844–893):
  `hhtRhoInfty`, `hhtBeta`, `hhtGamma`, `hhtD`, `hhtA1`, `hhtA2`, `hhtA3`, `hhtCharPoly`,
  `hhtLimitCharPoly`, `tendsto_eval_hhtCharPoly_atTop`, `hhtLimitCharPoly_eq_factor`,
  `hhtLimitRoot_abs_le_hhtRhoInfty`.
* `\label{subsec:Spectral-radius}`–`\label{subsec:High-order-timeStep}` (lines 990–1224):
  amplification, spectral-radius, phase, relative period-error, damping-ratio, and amplitude-ratio
  asymptotics together with order-drop sharpness.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Polynomial
open scoped Matrix Nat Real Topology

namespace Papers.arxiv_2206_04183

/-! ### Low-Frequency Accuracy, Sharpness, Phase Error, and Damping Asymptotics -/

section AsymptoticAccuracy

private lemma tendsto_const_mul_ofReal_zero (z : ℂ) :
    Tendsto (fun x : ℝ ↦ z * (x : ℂ)) (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) := by
  have hcont : Continuous fun x : ℝ ↦ z * (x : ℂ) :=
    continuous_const.mul Complex.continuous_ofReal
  simpa only [Complex.ofReal_zero, mul_zero] using hcont.continuousAt (x := (0 : ℝ)).tendsto

private lemma tendsto_two_pi_mul_I :
    Tendsto (fun x : ℝ ↦ (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)) (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) := by
  have h : (fun x : ℝ ↦ (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)) =
      fun x : ℝ ↦ (((2 * Real.pi : ℝ) : ℂ) * Complex.I) * (x : ℂ) := by
    ext x; push_cast; ring
  rw [h]
  exact tendsto_const_mul_ofReal_zero _

private lemma tendsto_const_mul_pow_zero (c : ℝ) {k : ℕ} (hk : k ≠ 0) :
    Tendsto (fun x : ℝ ↦ c * x ^ k) (𝓝 (0 : ℝ)) (𝓝 0) := by
  have hcont : Continuous fun x : ℝ ↦ c * x ^ k := continuous_const.mul (continuous_pow k)
  simpa only [zero_pow hk, mul_zero] using hcont.continuousAt (x := (0 : ℝ)).tendsto

private lemma isBigO_imag_pow (k : ℕ) :
    (fun x : ℝ ↦ ((((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) ^ k)) =O[𝓝 (0 : ℝ)]
      (fun x : ℝ ↦ x ^ k) := by
  refine Asymptotics.IsBigO.of_bound ((2 * Real.pi) ^ k) (Eventually.of_forall fun x ↦ ?_)
  have hpi : 0 ≤ 2 * Real.pi := by positivity
  rw [norm_pow, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg hpi, mul_pow, Real.norm_eq_abs, abs_pow]

private lemma isBigO_imag_of_isExpRationalOrder {P Q : ℝ[X]} {p : ℕ}
    (hQ0 : Q.eval 0 ≠ 0) (hord : IsExpRationalOrder P Q p) :
    (fun x : ℝ ↦
        aeval (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) P /
          aeval (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) Q -
        Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)) =O[𝓝 (0 : ℝ)]
      (fun x : ℝ ↦ x ^ (p + 1)) := by
  have hc := (isExpRationalOrder_iff_isBigO_complex hQ0 p).mp hord
  exact (hc.comp_tendsto tendsto_two_pi_mul_I).trans (isBigO_imag_pow (p + 1))

/-- Low-frequency amplification accuracy (`eq:Pade-mixed`, Section 5): for $L \le M$ and
$\alpha \in [0, 1]$,
$$R_{L,M;\alpha}(\mathrm{i}2\pi x) - e^{\mathrm{i}2\pi x} = O(x^{L+M+1}) \qquad (x \to 0).$$ -/
theorem padeModeAmplification_sub_exp_isBigO {L M : ℕ} (hML_le : L ≤ M)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (fun x : ℝ ↦
        padeModeAmplification L M α x - Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I))
      =O[𝓝 (0 : ℝ)] (fun x : ℝ ↦ x ^ (L + M + 1)) := by
  have hQ0 := (Polynomial.eval_zero_mixedPadeExpDenom_pos L M hα0 hα1).ne'
  have hord := Polynomial.isExpRationalOrder_mixedPadeExp hML_le hQ0
  simpa only [padeModeAmplification_def, padeAmplification_def] using
    isBigO_imag_of_isExpRationalOrder hQ0 hord

/-- Diagonal / dissipation-free low-frequency amplification accuracy ($\alpha = 1$, order $2M$):
$$R_{L,M;1}(\mathrm{i}2\pi x) - e^{\mathrm{i}2\pi x} = O(x^{2M+1}) \qquad (x \to 0).$$ -/
theorem padeModeAmplification_sub_exp_isBigO_one (L M : ℕ) :
    (fun x : ℝ ↦
        padeModeAmplification L M 1 x - Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I))
      =O[𝓝 (0 : ℝ)] (fun x : ℝ ↦ x ^ (2 * M + 1)) := by
  have hQ0 := (Polynomial.eval_zero_mixedPadeExpDenom_pos L M zero_le_one le_rfl).ne'
  have hord := Polynomial.isExpRationalOrder_mixedPadeExp_one L M
  simpa only [padeModeAmplification_def, padeAmplification_def] using
    isBigO_imag_of_isExpRationalOrder hQ0 hord

private lemma coeff_comp_C_mul_X (p : ℂ[X]) (c : ℂ) (n : ℕ) :
    (p.comp (Polynomial.C c * Polynomial.X)).coeff n = c ^ n * p.coeff n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [add_comp, coeff_add, hp, hq]; ring
  | monomial k a =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← C_pow,
      ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    split_ifs with hkn
    · subst hkn; ring
    · simp

private lemma eq_zero_of_complexPoly_isBigO_pow_real {T : ℂ[X]} {N : ℕ}
    (hdeg : T.natDegree < N)
    (hO : (fun x : ℝ ↦ T.eval (x : ℂ)) =O[𝓝 (0 : ℝ)] (fun x : ℝ ↦ x ^ N)) : T = 0 := by
  by_contra hT0
  let k := T.natTrailingDegree
  have hk_lt : k < N := T.natTrailingDegree_le_natDegree.trans_lt hdeg
  have hdvd : Polynomial.X ^ k ∣ T := Polynomial.X_pow_dvd_iff.mpr fun d hd ↦
    Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  obtain ⟨U, hTU⟩ := hdvd
  have hU0 : U.eval 0 ≠ 0 := by
    have hcoeff : T.coeff k ≠ 0 := Polynomial.trailingCoeff_ne_zero.mpr hT0
    have hUk : T.coeff k = U.coeff 0 := by
      rw [hTU, Polynomial.coeff_X_pow_mul']
      simp
    rwa [← Polynomial.coeff_zero_eq_eval_zero, ← hUk]
  obtain ⟨c, _, hc⟩ := hO.exists_pos
  have hle : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ), ‖U.eval (x : ℂ)‖ ≤ c * |x| ^ (N - k) := by
    filter_upwards [hc.bound.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx hx0
    have hxpow : (0 : ℝ) < |x| ^ k := pow_pos (abs_pos.mpr hx0) k
    have hlhs : ‖T.eval (x : ℂ)‖ = |x| ^ k * ‖U.eval (x : ℂ)‖ := by
      rw [hTU, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, norm_mul, norm_pow,
        Complex.norm_real, Real.norm_eq_abs]
    have hrhs : c * ‖x ^ N‖ = |x| ^ k * (c * |x| ^ (N - k)) := by
      rw [Real.norm_eq_abs, abs_pow, mul_left_comm, ← pow_add, Nat.add_sub_of_le hk_lt.le]
    rw [hlhs, hrhs] at hx
    exact le_of_mul_le_mul_left hx hxpow
  have hU_lim : Tendsto (fun x : ℝ ↦ ‖U.eval (x : ℂ)‖) (𝓝[≠] (0 : ℝ)) (𝓝 ‖U.eval 0‖) := by
    have hcont : Continuous fun x : ℝ ↦ ‖U.eval (x : ℂ)‖ :=
      (U.continuous.comp Complex.continuous_ofReal).norm
    have h0 : Tendsto (fun x : ℝ ↦ ‖U.eval (x : ℂ)‖) (𝓝 (0 : ℝ)) (𝓝 ‖U.eval 0‖) := by
      simpa only [Complex.ofReal_zero] using hcont.continuousAt (x := (0 : ℝ)).tendsto
    exact h0.mono_left nhdsWithin_le_nhds
  have hR_lim : Tendsto (fun x : ℝ ↦ c * |x| ^ (N - k)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hpos : N - k ≠ 0 := by omega
    have hcont : Continuous fun x : ℝ ↦ c * |x| ^ (N - k) :=
      continuous_const.mul (continuous_abs.pow (N - k))
    have h0 : Tendsto (fun x : ℝ ↦ c * |x| ^ (N - k)) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa only [abs_zero, zero_pow hpos, mul_zero] using
        hcont.continuousAt (x := (0 : ℝ)).tendsto
    exact h0.mono_left nhdsWithin_le_nhds
  have hnorm_le : ‖U.eval 0‖ ≤ 0 := le_of_tendsto_of_tendsto hU_lim hR_lim hle
  exact hU0 (norm_eq_zero.mp (le_antisymm hnorm_le (norm_nonneg _)))

/-- Sharpness of the mixed-order accuracy drop (`sec:Mixed-order-Pad=0000E9-expansion`,
`sec:Analysis-of-time-stepping`): whenever $L < M$ and $\alpha \in [0, 1)$, the amplification error
fails to be $O(x^{L+M+2})$ as $x \to 0$. -/
theorem not_isBigO_padeModeAmplification_sub_exp_succ {L M : ℕ} (hLM : L < M)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ¬ ((fun x : ℝ ↦
        padeModeAmplification L M α x - Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I))
      =O[𝓝 (0 : ℝ)] (fun x : ℝ ↦ x ^ (L + M + 2))) := by
  intro hO
  let P := Polynomial.mixedPadeExpNum L M α
  let Q := Polynomial.mixedPadeExpDenom L M α
  have hQ0 : Q.eval 0 ≠ 0 := (Polynomial.eval_zero_mixedPadeExpDenom_pos L M hα0 hα1.le).ne'
  let c : ℂ := ((2 * Real.pi : ℝ) : ℂ) * Complex.I
  have hc0 : c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) Complex.I_ne_zero
  let N : ℕ := L + M + 2
  let Pc : ℂ[X] := (P.map (algebraMap ℝ ℂ)).comp (Polynomial.C c * Polynomial.X)
  let Qc : ℂ[X] := (Q.map (algebraMap ℝ ℂ)).comp (Polynomial.C c * Polynomial.X)
  have hQc0 : Qc.eval 0 ≠ 0 := by
    have hev : Qc.eval 0 = Complex.ofReal (Polynomial.eval 0 Q) := by
      dsimp only [Qc]
      rw [← @Polynomial.coeff_zero_eq_eval_zero ℂ _ ((Q.map (algebraMap ℝ ℂ)).comp
        (Polynomial.C c * Polynomial.X)), coeff_comp_C_mul_X, pow_zero, one_mul,
        Polynomial.coeff_map, Complex.coe_algebraMap, @Polynomial.coeff_zero_eq_eval_zero ℝ _ Q]
    rw [hev]
    exact Complex.ofReal_ne_zero.mpr hQ0
  have hQc_O : (fun x : ℝ ↦ Qc.eval (x : ℂ)) =O[𝓝 (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
    (Qc.continuous.comp Complex.continuous_ofReal).continuousAt.norm.isBoundedUnder_le.isBigO_const
      one_ne_zero
  have hO' : (fun x : ℝ ↦ Pc.eval (x : ℂ) / Qc.eval (x : ℂ) - Complex.exp (c * (x : ℂ)))
      =O[𝓝 (0 : ℝ)] (fun x : ℝ ↦ x ^ N) := by
    refine hO.congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
    dsimp only
    have hmul_c : (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) = c * (x : ℂ) := by
      dsimp only [c]; push_cast; ring
    have hPe : Pc.eval (x : ℂ) = aeval (c * (x : ℂ)) P := by
      simp [Pc, Polynomial.eval_comp, aeval_def, Polynomial.eval_map]
    have hQe : Qc.eval (x : ℂ) = aeval (c * (x : ℂ)) Q := by
      simp [Qc, Polynomial.eval_comp, aeval_def, Polynomial.eval_map]
    rw [padeModeAmplification_def, padeAmplification_def, hmul_c, hPe, hQe]
  have hnum_O : (fun x : ℝ ↦ Pc.eval (x : ℂ) - Qc.eval (x : ℂ) * Complex.exp (c * (x : ℂ)))
      =O[𝓝 (0 : ℝ)] (fun x : ℝ ↦ x ^ N) := by
    have hmul := hQc_O.mul hO'
    simp only [one_mul] at hmul
    refine hmul.congr' ?_ EventuallyEq.rfl
    have hev : ∀ᶠ x : ℝ in 𝓝 (0 : ℝ), Qc.eval (x : ℂ) ≠ 0 :=
      (Qc.continuous.comp Complex.continuous_ofReal).continuousAt.eventually_ne hQc0
    filter_upwards [hev] with x hx
    field_simp [hx]
  let E : ℂ[X] := ∑ j ∈ Finset.range N, Polynomial.C (c ^ j / (j ! : ℂ)) * Polynomial.X ^ j
  have hexp_E : (fun x : ℝ ↦ Complex.exp (c * (x : ℂ)) - E.eval (x : ℂ)) =O[𝓝 (0 : ℝ)]
      (fun x : ℝ ↦ x ^ N) := by
    have hexp_c :=
      (NormedSpace.exp_hasFPowerSeriesAt_zero (𝕂 := ℂ) (𝔸 := ℂ)).isBigO_sub_partialSum_pow N
    have hpart : ∀ z : ℂ, (NormedSpace.expSeries ℂ ℂ).partialSum N z =
        ∑ j ∈ Finset.range N, z ^ j / (j ! : ℂ) := fun z ↦
      Finset.sum_congr rfl fun j _ ↦ NormedSpace.expSeries_apply_eq_div z j
    have hcomp : (fun x : ℝ ↦ Complex.exp (c * (x : ℂ)) - E.eval (x : ℂ)) =O[𝓝 (0 : ℝ)]
        (fun x : ℝ ↦ ‖(c * (x : ℂ)) ^ N‖) := by
      refine (hexp_c.comp_tendsto (tendsto_const_mul_ofReal_zero c)).congr'
        (Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
      · rw [Function.comp_apply, zero_add, hpart, ← Complex.exp_eq_exp_ℂ]
        congr 1
        rw [Polynomial.eval_finsetSum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [mul_pow, mul_div_right_comm]
      · simp [Function.comp_apply, norm_pow]
    refine hcomp.trans (Asymptotics.IsBigO.of_bound (‖c‖ ^ N)
      (Eventually.of_forall fun x ↦ ?_))
    rw [norm_norm, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
      Real.norm_eq_abs, abs_pow]
  have hQtail_O : (fun x : ℝ ↦ Qc.eval (x : ℂ) * (Complex.exp (c * (x : ℂ)) - E.eval (x : ℂ)))
      =O[𝓝 (0 : ℝ)] (fun x : ℝ ↦ x ^ N) := by
    simpa only [one_mul] using hQc_O.mul hexp_E
  let F : ℂ[X] := Qc * E - Pc
  have hF_O : (fun x : ℝ ↦ F.eval (x : ℂ)) =O[𝓝 (0 : ℝ)] (fun x : ℝ ↦ x ^ N) := by
    refine (hnum_O.add hQtail_O).neg_left.congr' (Eventually.of_forall fun x ↦ ?_)
      EventuallyEq.rfl
    dsimp only [F]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul]
    ring
  let T : ℂ[X] := ∑ j ∈ Finset.range N, Polynomial.C (F.coeff j) * Polynomial.X ^ j
  have hdvd : Polynomial.X ^ N ∣ F - T := Polynomial.X_pow_dvd_iff.mpr fun j hj ↦ by
    rw [Polynomial.coeff_sub, Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr hj), sub_self]
  obtain ⟨W, hW⟩ := hdvd
  have hFT_O : (fun x : ℝ ↦ (F - T).eval (x : ℂ)) =O[𝓝 (0 : ℝ)] (fun x : ℝ ↦ x ^ N) := by
    have hW_O : (fun x : ℝ ↦ W.eval (x : ℂ)) =O[𝓝 (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
      (W.continuous.comp Complex.continuous_ofReal).continuousAt.norm.isBoundedUnder_le.isBigO_const
        one_ne_zero
    have hxN : (fun x : ℝ ↦ (x : ℂ) ^ N) =O[𝓝 (0 : ℝ)] (fun x : ℝ ↦ x ^ N) :=
      Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun x ↦ by simp)
    have hmul := hxN.mul hW_O
    simp only [mul_one] at hmul
    refine hmul.congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
    dsimp only
    simp only [hW, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  have hT_O : (fun x : ℝ ↦ T.eval (x : ℂ)) =O[𝓝 (0 : ℝ)] (fun x : ℝ ↦ x ^ N) :=
    (hF_O.sub hFT_O).congr' (Eventually.of_forall fun x ↦ by simp [Polynomial.eval_sub])
      EventuallyEq.rfl
  have hT_deg : T.natDegree < N := by
    refine (Polynomial.natDegree_sum_le (Finset.range N)
      (fun j ↦ Polynomial.C (F.coeff j) * Polynomial.X ^ j)).trans_lt ?_
    rw [Finset.fold_max_lt]
    exact ⟨by omega, fun j hj ↦
      (Polynomial.natDegree_C_mul_X_pow_le _ j).trans_lt (Finset.mem_range.mp hj)⟩
  have hT0 : T = 0 := eq_zero_of_complexPoly_isBigO_pow_real hT_deg hT_O
  have hF_coeff : ∀ n < N, F.coeff n =
      c ^ n * ((∑ j ∈ Finset.range (n + 1), (Q.coeff j : ℂ) / ((n - j)! : ℂ)) -
        (P.coeff n : ℂ)) := fun n hn ↦ by
    dsimp only [F]
    rw [Polynomial.coeff_sub, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ Qc.coeff i * E.coeff j)]
    have hsum_eq : (∑ j ∈ Finset.range (n + 1), Qc.coeff j * E.coeff (n - j)) =
        c ^ n * ∑ j ∈ Finset.range (n + 1), (Q.coeff j : ℂ) / ((n - j)! : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hnj : n - j < N := by omega
      have hQc_j : Qc.coeff j = c ^ j * (Q.coeff j : ℂ) := by
        rw [coeff_comp_C_mul_X, Polynomial.coeff_map, Complex.coe_algebraMap]
      have hE_nj : E.coeff (n - j) = c ^ (n - j) / ((n - j)! : ℂ) := by
        dsimp only [E]
        rw [Polynomial.finsetSum_coeff]
        simp_rw [Polynomial.coeff_C_mul_X_pow]
        rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr hnj)]
      rw [hQc_j, hE_nj, show c ^ j * (Q.coeff j : ℂ) * (c ^ (n - j) / ((n - j)! : ℂ)) =
          c ^ j * c ^ (n - j) * ((Q.coeff j : ℂ) / ((n - j)! : ℂ)) by ring, ← pow_add,
        Nat.add_sub_of_le hj_le]
    have hPc_n : Pc.coeff n = c ^ n * (P.coeff n : ℂ) := by
      rw [coeff_comp_C_mul_X, Polynomial.coeff_map, Complex.coe_algebraMap]
    rw [hsum_eq, hPc_n]; ring
  have hord_succ : IsExpRationalOrder P Q (L + M + 1) := by
    rw [Polynomial.isExpRationalOrder_iff_sum_coeff]
    refine ⟨hQ0, fun n hn ↦ ?_⟩
    have hnN : n < N := by dsimp only [N]; omega
    have hFn : F.coeff n = 0 := by
      have hTn := congrArg (fun R : ℂ[X] ↦ R.coeff n) hT0
      dsimp only [T] at hTn
      rw [Polynomial.finsetSum_coeff] at hTn
      simp_rw [Polynomial.coeff_C_mul_X_pow] at hTn
      rwa [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr hnN), Polynomial.coeff_zero] at hTn
    rw [hF_coeff n hnN, mul_eq_zero] at hFn
    exact Complex.ofReal_injective (by
      simpa only [Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_div,
        Complex.ofReal_natCast] using sub_eq_zero.mp (hFn.resolve_left (pow_ne_zero n hc0)))
  exact Polynomial.not_isExpRationalOrder_mixedPadeExp_succ hLM hα1.ne hord_succ

/-- Continuous limit `padeModeAmplification L M α x → 1` as `x → 0`. -/
theorem tendsto_padeModeAmplification_zero (L M : ℕ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    Tendsto (padeModeAmplification L M α) (𝓝 (0 : ℝ)) (𝓝 (1 : ℂ)) := by
  have hQ0 := (Polynomial.eval_zero_mixedPadeExpDenom_pos L M hα0 hα1).ne'
  have hPQ0 : (Polynomial.mixedPadeExpNum L M α).eval 0 =
      (Polynomial.mixedPadeExpDenom L M α).eval 0 := by
    rw [Polynomial.eval_zero_mixedPadeExpNum, Polynomial.eval_zero_mixedPadeExpDenom]
  have hQc0 : (((Polynomial.mixedPadeExpDenom L M α).eval 0 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hQ0
  have hPeq : aeval (0 : ℂ) (Polynomial.mixedPadeExpNum L M α) =
      (((Polynomial.mixedPadeExpNum L M α).eval 0 : ℝ) : ℂ) := by
    simp [aeval_def, Polynomial.eval₂_at_zero, ← Polynomial.coeff_zero_eq_eval_zero]
  have hQeq : aeval (0 : ℂ) (Polynomial.mixedPadeExpDenom L M α) =
      (((Polynomial.mixedPadeExpDenom L M α).eval 0 : ℝ) : ℂ) := by
    simp [aeval_def, Polynomial.eval₂_at_zero, ← Polynomial.coeff_zero_eq_eval_zero]
  have hc0 : aeval (0 : ℂ) (Polynomial.mixedPadeExpDenom L M α) ≠ 0 := by rw [hQeq]; exact hQc0
  have hval : aeval (0 : ℂ) (Polynomial.mixedPadeExpNum L M α) /
      aeval (0 : ℂ) (Polynomial.mixedPadeExpDenom L M α) = 1 := by
    rw [hPeq, hQeq, hPQ0]
    exact div_self hQc0
  have hcont : Tendsto
      (fun z : ℂ ↦ aeval z (Polynomial.mixedPadeExpNum L M α) /
        aeval z (Polynomial.mixedPadeExpDenom L M α))
      (𝓝 (0 : ℂ)) (𝓝 (1 : ℂ)) := by
    rw [← hval]
    exact ((Polynomial.continuous_aeval _).continuousAt.div
      (Polynomial.continuous_aeval _).continuousAt hc0).tendsto
  have hcomp := hcont.comp tendsto_two_pi_mul_I
  simpa only [Function.comp_def, ← padeAmplification_def, ← padeModeAmplification_def] using hcomp

/-- Continuous limit `padeSpectralRadius L M α x → 1` as `x → 0`. -/
theorem tendsto_padeSpectralRadius_zero (L M : ℕ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    Tendsto (padeSpectralRadius L M α) (𝓝 (0 : ℝ)) (𝓝 (1 : ℝ)) := by
  have hnorm := (tendsto_padeModeAmplification_zero L M hα0 hα1).norm
  rw [norm_one] at hnorm
  simpa only [← padeSpectralRadius_def] using hnorm

/-- Low-frequency dissipation rate: $1 - \rho(x)^2 = O(x^{2M})$ as $x \to 0$. -/
theorem one_sub_sq_padeSpectralRadius_isBigO {L M : ℕ} (hM : 1 ≤ M) (hML : M - 2 ≤ L)
    (hLM : L ≤ M) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (fun x : ℝ ↦ 1 - padeSpectralRadius L M α x ^ 2) =O[𝓝 (0 : ℝ)] (fun x : ℝ ↦ x ^ (2 * M)) := by
  rcases eq_or_lt_of_le hLM with rfl | hlt
  · simp_rw [(padeSpectralRadius_diag L α _).1]
    simp [Asymptotics.isBigO_zero]
  · have hQ0 := (Polynomial.eval_zero_mixedPadeExpDenom_pos L M hα0 hα1).ne'
    have hQc0 : aeval (0 : ℂ) (Polynomial.mixedPadeExpDenom L M α) ≠ 0 := by
      simpa [aeval_def, Polynomial.eval₂_at_zero, ← Polynomial.coeff_zero_eq_eval_zero] using hQ0
    have hcont : Tendsto (fun x : ℝ ↦
        (‖aeval (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
          (Polynomial.mixedPadeExpDenom L M α)‖ ^ 2)⁻¹)
        (𝓝 (0 : ℝ)) (𝓝 ((‖aeval (0 : ℂ) (Polynomial.mixedPadeExpDenom L M α)‖ ^ 2)⁻¹)) := by
      refine (((Polynomial.continuous_aeval _).norm.pow 2).continuousAt.inv₀
        (pow_ne_zero 2 (norm_ne_zero_iff.mpr hQc0))).tendsto.comp tendsto_two_pi_mul_I
    have hinv_O : (fun x : ℝ ↦
        (‖aeval (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
          (Polynomial.mixedPadeExpDenom L M α)‖ ^ 2)⁻¹) =O[𝓝 (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
      hcont.norm.isBoundedUnder_le.isBigO_const one_ne_zero
    have hpow_O : (fun x : ℝ ↦ (1 - α ^ 2) * (2 * Real.pi * x) ^ (2 * M)) =O[𝓝 (0 : ℝ)]
        (fun x : ℝ ↦ x ^ (2 * M)) := by
      refine Asymptotics.IsBigO.of_bound (|1 - α ^ 2| * (2 * Real.pi) ^ (2 * M))
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi), mul_pow, Real.norm_eq_abs, abs_pow]
      ring_nf; rfl
    have hmul := hpow_O.mul hinv_O
    simp only [mul_one] at hmul
    refine hmul.congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
    dsimp only
    rw [one_sub_sq_padeSpectralRadius hM hML hlt hα0 hα1 x, div_eq_mul_inv]

/-- Low-frequency spectral-radius defect $1 - \rho(x) = O(x^{2M})$ as $x \to 0$. -/
theorem one_sub_padeSpectralRadius_isBigO {L M : ℕ} (hM : 1 ≤ M) (hML : M - 2 ≤ L)
    (hLM : L ≤ M) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (fun x : ℝ ↦ 1 - padeSpectralRadius L M α x) =O[𝓝 (0 : ℝ)] (fun x : ℝ ↦ x ^ (2 * M)) := by
  have hinv_O : (fun x : ℝ ↦ (1 + padeSpectralRadius L M α x)⁻¹) =O[𝓝 (0 : ℝ)]
      (fun _ : ℝ ↦ (1 : ℝ)) := by
    have ht : Tendsto (fun x : ℝ ↦ (1 + padeSpectralRadius L M α x)⁻¹) (𝓝 (0 : ℝ))
        (𝓝 ((1 + 1 : ℝ)⁻¹)) :=
      (tendsto_const_nhds.add (tendsto_padeSpectralRadius_zero L M hα0 hα1)).inv₀ (by norm_num)
    exact ht.norm.isBoundedUnder_le.isBigO_const one_ne_zero
  have hmul := (one_sub_sq_padeSpectralRadius_isBigO hM hML hLM hα0 hα1).mul hinv_O
  simp only [mul_one] at hmul
  refine hmul.congr' ?_ EventuallyEq.rfl
  have hev : ∀ᶠ x : ℝ in 𝓝 (0 : ℝ), 1 / 2 < padeSpectralRadius L M α x :=
    (tendsto_order.1 (tendsto_padeSpectralRadius_zero L M hα0 hα1)).1 (1 / 2) (by norm_num)
  filter_upwards [hev] with x hx
  have hne : 1 + padeSpectralRadius L M α x ≠ 0 := by linarith
  field_simp [hne]
  ring

private lemma eventually_lt_nhdsGT {r : ℝ} (hr : 0 < r) : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), x < r :=
  ((tendsto_order.1 (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))).2 r hr).filter_mono
    nhdsWithin_le_nhds

/-- Eventually on `𝓝[>] (0 : ℝ)`, `padeModeAmplification L M α x` lies in the open first quadrant,
`padePosPhaseAngle L M α x = padePhaseAngle L M α x`, and `padePhaseAngle L M α x ∈ (0, π / 2)`. -/
theorem eventually_padePosPhaseAngle_eq_padePhaseAngle {L M : ℕ} (hM : 1 ≤ M) (_hML : M - 2 ≤ L)
    (hLM : L ≤ M) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ),
      0 < (padeModeAmplification L M α x).im ∧
      0 < (padeModeAmplification L M α x).re ∧
      x < 1 ∧
      padePosPhaseAngle L M α x = padePhaseAngle L M α x ∧
      0 < padePhaseAngle L M α x ∧
      padePhaseAngle L M α x < Real.pi / 2 := by
  obtain ⟨C, _, hC⟩ := (padeModeAmplification_sub_exp_isBigO hLM hα0 hα1).exists_pos
  have hre : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), 0 < (padeModeAmplification L M α x).re := by
    have hre_t : Tendsto (fun x : ℝ ↦ (padeModeAmplification L M α x).re) (𝓝 (0 : ℝ)) (𝓝 1) := by
      have hc := Complex.continuous_re.continuousAt.tendsto.comp
        (tendsto_padeModeAmplification_zero L M hα0 hα1)
      simpa only [Function.comp_def, Complex.one_re] using hc
    exact ((tendsto_order.1 hre_t).1 0 zero_lt_one).filter_mono nhdsWithin_le_nhds
  have hC_lt : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), x < 1 / 4 ∧ C * x ^ (L + M) < 4 := by
    have hLM_pos : L + M ≠ 0 := by omega
    have h2 : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), C * x ^ (L + M) < 4 :=
      ((tendsto_order.1 (tendsto_const_mul_pow_zero C hLM_pos)).2 4
        (by norm_num)).filter_mono nhdsWithin_le_nhds
    exact (eventually_lt_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)).and h2
  filter_upwards [hC.bound.filter_mono nhdsWithin_le_nhds, hre, hC_lt, self_mem_nhdsWithin] with
      x hxC hxre ⟨hx14, hxC4⟩ hx0
  have hx0' : 0 < x := hx0
  have hx1 : x < 1 := hx14.trans (by norm_num)
  have hsin_ge : 4 * x ≤ Real.sin (2 * Real.pi * x) := by
    have hle : |2 * Real.pi * x| ≤ Real.pi / 2 := by
      rw [abs_of_pos (by positivity)]
      nlinarith [Real.pi_pos]
    have hbd := Real.mul_abs_le_abs_sin hle
    have hpos_sin : 0 ≤ Real.sin (2 * Real.pi * x) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
    rw [abs_of_pos (by positivity), abs_of_nonneg hpos_sin] at hbd
    rw [show (2 : ℝ) / Real.pi * (2 * Real.pi * x) = 4 * x by
      field_simp [Real.pi_ne_zero]; norm_num] at hbd
    exact hbd
  have him_diff : |((padeModeAmplification L M α x).im - Real.sin (2 * Real.pi * x))| ≤
      C * x ^ (L + M + 1) := by
    have him_eq : (padeModeAmplification L M α x).im - Real.sin (2 * Real.pi * x) =
        (padeModeAmplification L M α x -
          Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)).im := by
      rw [Complex.sub_im, Complex.exp_ofReal_mul_I_im]
    rw [him_eq]
    have h1 := (Complex.abs_im_le_norm _).trans hxC
    rw [Real.norm_eq_abs, abs_pow, abs_of_pos hx0'] at h1
    exact h1
  have him_pos : 0 < (padeModeAmplification L M α x).im := by
    have hsub := (abs_le.mp him_diff).1
    have hCx : C * x ^ (L + M + 1) < 4 * x := by
      rw [pow_succ, ← mul_assoc]
      exact mul_lt_mul_of_pos_right hxC4 hx0'
    linarith
  have hpos_eq : padePosPhaseAngle L M α x = padePhaseAngle L M α x := by
    rw [padePosPhaseAngle_def, ite_eq_right (fun h ↦ by
      rcases h with h1 | h2 <;> linarith), padePhaseAngle_def]
  have harg_pos : 0 < padePhaseAngle L M α x := by
    rw [padePhaseAngle_def]
    refine lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr him_pos.le) fun h0 ↦ ?_
    have hzero := (Complex.arg_eq_zero_iff.mp h0.symm).2
    linarith
  have harg_lt : padePhaseAngle L M α x < Real.pi / 2 := by
    rw [padePhaseAngle_def]
    exact (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hxre))).2
  exact ⟨him_pos, hxre, hx1, hpos_eq, harg_pos, harg_lt⟩

private lemma norm_phase_diff_isBigO {L M k : ℕ} (hM : 1 ≤ M) (hML : M - 2 ≤ L) (hLM : L ≤ M)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hR : (fun x : ℝ ↦
        padeModeAmplification L M α x - Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I))
      =O[𝓝 (0 : ℝ)] (fun x : ℝ ↦ x ^ k))
    (hρ : (fun x : ℝ ↦ 1 - padeSpectralRadius L M α x) =O[𝓝 (0 : ℝ)] (fun x : ℝ ↦ x ^ k)) :
    (fun x : ℝ ↦ padePhaseAngle L M α x - 2 * Real.pi * x) =O[𝓝[>] (0 : ℝ)]
      (fun x : ℝ ↦ x ^ k) := by
  have hρ_lim := tendsto_padeSpectralRadius_zero L M hα0 hα1
  have hρ_inv_O : (fun x : ℝ ↦ ((padeSpectralRadius L M α x : ℝ) : ℂ)⁻¹) =O[𝓝 (0 : ℝ)]
      (fun _ : ℝ ↦ (1 : ℝ)) := by
    have ht : Tendsto (fun x : ℝ ↦ ((padeSpectralRadius L M α x : ℝ) : ℂ)⁻¹) (𝓝 (0 : ℝ))
        (𝓝 (1 : ℂ)) := by
      have h1 : (1 : ℂ)⁻¹ = 1 := inv_one
      rw [← h1]
      exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hρ_lim).inv₀ one_ne_zero
    exact ht.norm.isBoundedUnder_le.isBigO_const one_ne_zero
  have hhexp_O : (fun x : ℝ ↦ Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) *
      ((1 - padeSpectralRadius L M α x : ℝ) : ℂ)) =O[𝓝 (0 : ℝ)] (fun x : ℝ ↦ x ^ k) := by
    obtain ⟨C, _, hC⟩ := hρ.exists_pos
    refine Asymptotics.IsBigO.of_bound C (hC.bound.mono fun x hx ↦ ?_)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
    exact hx
  have hquo_O : (fun x : ℝ ↦ padeModeAmplification L M α x / (padeSpectralRadius L M α x : ℂ) -
      Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)) =O[𝓝 (0 : ℝ)]
      (fun x : ℝ ↦ x ^ k) := by
    have hmul := hρ_inv_O.mul (hR.add hhexp_O)
    simp only [one_mul] at hmul
    refine hmul.congr' ?_ EventuallyEq.rfl
    have hne : ∀ᶠ x : ℝ in 𝓝 (0 : ℝ), padeSpectralRadius L M α x ≠ 0 :=
      ((tendsto_order.1 hρ_lim).1 0 zero_lt_one).mono fun _ hx ↦ hx.ne'
    filter_upwards [hne] with x hx
    have hxc : (padeSpectralRadius L M α x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
    push_cast
    field_simp [hxc]
    ring
  have hpolar_O : (fun x : ℝ ↦ Complex.exp (Complex.I *
      ((padePhaseAngle L M α x - 2 * Real.pi * x : ℝ) : ℂ)) - 1) =O[𝓝[>] (0 : ℝ)]
      (fun x : ℝ ↦ x ^ k) := by
    have hrot : (fun x : ℝ ↦ Complex.exp (-(((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)))
        =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
      Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun x ↦ by
        have heq : -(((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) =
            ((-(2 * Real.pi * x) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [heq, Complex.norm_exp_ofReal_mul_I, norm_one, mul_one])
    have hmul := hrot.mul (hquo_O.mono nhdsWithin_le_nhds)
    simp only [one_mul] at hmul
    refine hmul.congr' ?_ EventuallyEq.rfl
    have hev_ne : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), padeModeAmplification L M α x ≠ 0 :=
      ((eventually_padePosPhaseAngle_eq_padePhaseAngle hM hML hLM hα0 hα1).mono fun x hx ↦ by
        intro h0; rw [h0, Complex.zero_im] at hx; exact lt_irrefl 0 hx.1)
    filter_upwards [hev_ne] with x hx
    rw [(padeModeAmplification_div_spectralRadius hx).1, mul_sub, ← Complex.exp_add,
      ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    congr 2
    push_cast; ring
  have htrig : (fun x : ℝ ↦ padePhaseAngle L M α x - 2 * Real.pi * x) =O[𝓝[>] (0 : ℝ)]
      (fun x : ℝ ↦ Complex.exp (Complex.I *
        ((padePhaseAngle L M α x - 2 * Real.pi * x : ℝ) : ℂ)) - 1) := by
    refine Asymptotics.IsBigO.of_bound (Real.pi / 2) ?_
    filter_upwards [eventually_padePosPhaseAngle_eq_padePhaseAngle hM hML hLM hα0 hα1,
      self_mem_nhdsWithin, eventually_lt_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with
        x ⟨_, _, _, _, hΩ_pos, hΩ_lt⟩ hx_pos hx_lt
    let θ := padePhaseAngle L M α x - 2 * Real.pi * x
    have hθ_bd : |θ / 2| ≤ Real.pi / 2 := by
      have h2px_pos : 0 < 2 * Real.pi * x := mul_pos (mul_pos two_pos Real.pi_pos) hx_pos
      have h2px_lt : 2 * Real.pi * x < Real.pi / 2 := by nlinarith [Real.pi_pos]
      rw [abs_le]
      constructor <;> linarith
    have hsin := Real.mul_abs_le_abs_sin hθ_bd
    have hnorm : ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ = 2 * |Real.sin (θ / 2)| := by
      rw [Complex.norm_exp_I_mul_ofReal_sub_one (x := θ), Real.norm_eq_abs, abs_mul,
        abs_of_pos (two_pos : (0 : ℝ) < 2)]
    rw [hnorm, Real.norm_eq_abs]
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have h2 : |θ| = 2 * |θ / 2| := by rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]; ring
    have hcalc : (Real.pi / 2) * (2 * (2 / Real.pi * |θ / 2|)) = |θ| := by
      rw [h2]; field_simp [hpi_pos.ne']
    nlinarith
  exact htrig.trans hpolar_O

/-- Phase-angle error `padePhaseAngle L M α x - 2π x = O(x^{L+M+1})` as `x → 0⁺`. -/
theorem padePhaseAngle_sub_isBigO {L M : ℕ} (hM : 1 ≤ M) (hML : M - 2 ≤ L) (hLM : L ≤ M)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (fun x : ℝ ↦ padePhaseAngle L M α x - 2 * Real.pi * x) =O[𝓝[>] (0 : ℝ)]
      (fun x : ℝ ↦ x ^ (L + M + 1)) := by
  have hρ_O : (fun x : ℝ ↦ 1 - padeSpectralRadius L M α x) =O[𝓝 (0 : ℝ)]
      (fun x : ℝ ↦ x ^ (L + M + 1)) := by
    rcases eq_or_lt_of_le hLM with rfl | hlt
    · simp_rw [(padeSpectralRadius_diag L α _).1]
      simp [Asymptotics.isBigO_zero]
    · have hle : L + M + 1 ≤ 2 * M := by omega
      refine (one_sub_padeSpectralRadius_isBigO hM hML hLM hα0 hα1).trans
        (Asymptotics.IsBigO.of_bound 1 ?_)
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with x hx
      rw [mem_ball_zero_iff, Real.norm_eq_abs] at hx
      rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow]
      exact pow_le_pow_of_le_one (abs_nonneg x) hx.le hle
  exact norm_phase_diff_isBigO hM hML hLM hα0 hα1
    (padeModeAmplification_sub_exp_isBigO hLM hα0 hα1) hρ_O

/-- Positive-shifted phase-angle error `padePosPhaseAngle L M α x - 2π x = O(x^{L+M+1})` as
`x → 0⁺`. -/
theorem padePosPhaseAngle_sub_isBigO {L M : ℕ} (hM : 1 ≤ M) (hML : M - 2 ≤ L) (hLM : L ≤ M)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (fun x : ℝ ↦ padePosPhaseAngle L M α x - 2 * Real.pi * x) =O[𝓝[>] (0 : ℝ)]
      (fun x : ℝ ↦ x ^ (L + M + 1)) := by
  refine (padePhaseAngle_sub_isBigO hM hML hLM hα0 hα1).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_padePosPhaseAngle_eq_padePhaseAngle hM hML hLM hα0 hα1] with x hx
  rw [hx.2.2.2.1]

/-- Diagonal / $\alpha = 1$ phase-angle error `padePosPhaseAngle L M 1 x - 2π x = O(x^{2M+1})` as
`x → 0⁺`. -/
theorem padePosPhaseAngle_sub_isBigO_one {L M : ℕ} (hM : 1 ≤ M) (hML : M - 2 ≤ L) (hLM : L ≤ M) :
    (fun x : ℝ ↦ padePosPhaseAngle L M 1 x - 2 * Real.pi * x) =O[𝓝[>] (0 : ℝ)]
      (fun x : ℝ ↦ x ^ (2 * M + 1)) := by
  have hρ_O : (fun x : ℝ ↦ 1 - padeSpectralRadius L M 1 x) =O[𝓝 (0 : ℝ)]
      (fun x : ℝ ↦ x ^ (2 * M + 1)) := by
    simp_rw [padeSpectralRadius_one L M _]
    simp [Asymptotics.isBigO_zero]
  have hph := norm_phase_diff_isBigO hM hML hLM zero_le_one le_rfl
    (padeModeAmplification_sub_exp_isBigO_one L M) hρ_O
  refine hph.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_padePosPhaseAngle_eq_padePhaseAngle hM hML hLM zero_le_one le_rfl]
    with x hx
  rw [hx.2.2.2.1]

private lemma eventually_padePosPhaseAngle_ge_pi_mul {L M : ℕ} (hM : 1 ≤ M) (hML : M - 2 ≤ L)
    (hLM : L ≤ M) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), Real.pi * x ≤ padePosPhaseAngle L M α x := by
  obtain ⟨C, _, hC⟩ := (padePosPhaseAngle_sub_isBigO hM hML hLM hα0 hα1).exists_pos
  have hCx : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), C * x ^ (L + M) ≤ Real.pi := by
    have hLM_pos : L + M ≠ 0 := by omega
    exact (((tendsto_order.1 (tendsto_const_mul_pow_zero C hLM_pos)).2 Real.pi
      Real.pi_pos).mono fun _ h ↦ h.le).filter_mono nhdsWithin_le_nhds
  filter_upwards [hC.bound, hCx, self_mem_nhdsWithin] with x hx hxpi hx0
  have hx0' : 0 < x := hx0
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_of_pos hx0'] at hx
  have hsub := (abs_le.mp hx).1
  have hmul : C * x ^ (L + M + 1) ≤ Real.pi * x := by
    rw [pow_succ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hxpi hx0'.le
  linarith

private lemma periodError_of_phase_isBigO {L M k : ℕ} (hM : 1 ≤ M) (hML : M - 2 ≤ L)
    (hLM : L ≤ M) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hΩ : (fun x : ℝ ↦ padePosPhaseAngle L M α x - 2 * Real.pi * x) =O[𝓝[>] (0 : ℝ)]
      (fun x : ℝ ↦ x ^ (k + 1))) :
    (fun x : ℝ ↦ padeRelativePeriodError x (padePosPhaseAngle L M α x)) =O[𝓝[>] (0 : ℝ)]
      (fun x : ℝ ↦ x ^ k) := by
  obtain ⟨C, hCpos, hC⟩ := hΩ.exists_pos
  refine Asymptotics.IsBigO.of_bound (C / Real.pi) ?_
  filter_upwards [hC.bound, eventually_padePosPhaseAngle_ge_pi_mul hM hML hLM hα0 hα1,
    self_mem_nhdsWithin] with x hx hge hx0
  have hx0' : 0 < x := hx0
  have hΩ_pos : 0 < padePosPhaseAngle L M α x := lt_of_lt_of_le (mul_pos Real.pi_pos hx0') hge
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_of_pos hx0'] at hx
  rw [padeRelativePeriodError_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_of_pos hx0']
  have heq : 2 * Real.pi * x / padePosPhaseAngle L M α x - 1 =
      -(padePosPhaseAngle L M α x - 2 * Real.pi * x) / padePosPhaseAngle L M α x := by
    field_simp [hΩ_pos.ne']
    ring
  rw [heq, abs_div, abs_neg, abs_of_pos hΩ_pos]
  calc
    |padePosPhaseAngle L M α x - 2 * Real.pi * x| / padePosPhaseAngle L M α x
        ≤ (C * x ^ (k + 1)) / (Real.pi * x) :=
          div_le_div₀ (mul_nonneg hCpos.le (pow_nonneg hx0'.le _)) hx (mul_pos Real.pi_pos hx0') hge
    _ = C / Real.pi * x ^ k := by
          rw [pow_succ']
          field_simp [Real.pi_ne_zero, hx0'.ne']

/-- Relative period error (`subsec:Period-error`, lines 1080–1083):
$(\bar{T} - T) / T = O(x^{L+M})$ as $x \to 0^+$. -/
theorem padeRelativePeriodError_isBigO {L M : ℕ} (hM : 1 ≤ M) (hML : M - 2 ≤ L) (hLM : L ≤ M)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (fun x : ℝ ↦ padeRelativePeriodError x (padePosPhaseAngle L M α x)) =O[𝓝[>] (0 : ℝ)]
      (fun x : ℝ ↦ x ^ (L + M)) :=
  periodError_of_phase_isBigO hM hML hLM hα0 hα1 (padePosPhaseAngle_sub_isBigO hM hML hLM hα0 hα1)

/-- Diagonal / $\alpha = 1$ relative period error (`subsec:Period-error`, lines 1080–1083):
$(\bar{T} - T) / T = O(x^{2M})$ as $x \to 0^+$. -/
theorem padeRelativePeriodError_isBigO_one {L M : ℕ} (hM : 1 ≤ M) (hML : M - 2 ≤ L)
    (hLM : L ≤ M) :
    (fun x : ℝ ↦ padeRelativePeriodError x (padePosPhaseAngle L M 1 x)) =O[𝓝[>] (0 : ℝ)]
      (fun x : ℝ ↦ x ^ (2 * M)) :=
  periodError_of_phase_isBigO hM hML hLM zero_le_one le_rfl
    (padePosPhaseAngle_sub_isBigO_one hM hML hLM)

private lemma neg_log_padeSpectralRadius_isBigO {L M : ℕ} (hM : 1 ≤ M) (hML : M - 2 ≤ L)
    (hLM : L ≤ M) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (fun x : ℝ ↦ -Real.log (padeSpectralRadius L M α x)) =O[𝓝 (0 : ℝ)]
      (fun x : ℝ ↦ x ^ (2 * M)) := by
  obtain ⟨C, _, hC⟩ := (one_sub_padeSpectralRadius_isBigO hM hML hLM hα0 hα1).exists_pos
  have hrho_half : ∀ᶠ x : ℝ in 𝓝 (0 : ℝ), 1 / 2 ≤ padeSpectralRadius L M α x :=
    ((tendsto_order.1 (tendsto_padeSpectralRadius_zero L M hα0 hα1)).1 (1 / 2)
      (by norm_num)).mono fun _ hx ↦ hx.le
  refine Asymptotics.IsBigO.of_bound (2 * C) ?_
  filter_upwards [hC.bound, hrho_half] with x hx hhalf
  have hle1 : padeSpectralRadius L M α x ≤ 1 := padeSpectralRadius_le_one hM hML hLM hα0 hα1 x
  have hpos : 0 < padeSpectralRadius L M α x := by linarith
  have hlog_nn : 0 ≤ -Real.log (padeSpectralRadius L M α x) :=
    neg_nonneg.mpr (Real.log_nonpos hpos.le hle1)
  have hinv := Real.one_sub_inv_le_log_of_pos hpos
  have hbound : -Real.log (padeSpectralRadius L M α x) ≤
      (1 - padeSpectralRadius L M α x) / padeSpectralRadius L M α x := by
    have h1 : (padeSpectralRadius L M α x)⁻¹ - 1 =
        (1 - padeSpectralRadius L M α x) / padeSpectralRadius L M α x := by
      field_simp [hpos.ne']
    linarith
  have hbd2 : (1 - padeSpectralRadius L M α x) / padeSpectralRadius L M α x ≤
      2 * (1 - padeSpectralRadius L M α x) := by
    have h1ρ : 0 ≤ 1 - padeSpectralRadius L M α x := sub_nonneg.mpr hle1
    rw [div_le_iff₀ hpos]
    nlinarith
  rw [Real.norm_eq_abs, abs_of_nonneg hlog_nn]
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle1)] at hx
  calc
    -Real.log (padeSpectralRadius L M α x) ≤ 2 * (1 - padeSpectralRadius L M α x) :=
      hbound.trans hbd2
    _ ≤ 2 * (C * ‖x ^ (2 * M)‖) := mul_le_mul_of_nonneg_left hx two_pos.le
    _ = 2 * C * ‖x ^ (2 * M)‖ := by ring

/-- Numerical damping ratio (`eq:Analytical-dampingRatio`, Section 5.4 lines 1109–1112):
$\bar{\zeta} = -\ln \rho / \bar{\Omega} = O(x^{2M - 1})$ as $x \to 0^+$, and hence
$\bar{\zeta} \to 0$ as $x \to 0^+$. -/
theorem padeDampingRatio_isBigO {L M : ℕ} (hM : 1 ≤ M) (hML : M - 2 ≤ L) (hLM : L ≤ M)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ((fun x : ℝ ↦ padeDampingRatio (padeSpectralRadius L M α x) (padePosPhaseAngle L M α x))
      =O[𝓝[>] (0 : ℝ)] (fun x : ℝ ↦ x ^ (2 * M - 1))) ∧
    Tendsto (fun x : ℝ ↦ padeDampingRatio (padeSpectralRadius L M α x) (padePosPhaseAngle L M α x))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨C, hCpos, hC⟩ := (neg_log_padeSpectralRadius_isBigO hM hML hLM hα0 hα1).exists_pos
  have hO : (fun x : ℝ ↦ padeDampingRatio (padeSpectralRadius L M α x) (padePosPhaseAngle L M α x))
      =O[𝓝[>] (0 : ℝ)] (fun x : ℝ ↦ x ^ (2 * M - 1)) := by
    refine Asymptotics.IsBigO.of_bound (C / Real.pi) ?_
    filter_upwards [hC.bound.filter_mono nhdsWithin_le_nhds,
      eventually_padePosPhaseAngle_ge_pi_mul hM hML hLM hα0 hα1, self_mem_nhdsWithin] with
        x hx hge hx0
    have hx0' : 0 < x := hx0
    have hΩ_pos : 0 < padePosPhaseAngle L M α x := lt_of_lt_of_le (mul_pos Real.pi_pos hx0') hge
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_of_pos hx0'] at hx
    rw [padeDampingRatio_def, Real.norm_eq_abs, abs_div, abs_of_pos hΩ_pos, Real.norm_eq_abs,
      abs_pow, abs_of_pos hx0']
    have hM2 : 2 * M = (2 * M - 1) + 1 := by omega
    have hxpow : x ^ (2 * M) = x ^ (2 * M - 1) * x := hM2 ▸ pow_succ x (2 * M - 1)
    calc
      |-Real.log (padeSpectralRadius L M α x)| / padePosPhaseAngle L M α x
          ≤ (C * x ^ (2 * M)) / (Real.pi * x) :=
            div_le_div₀ (mul_nonneg hCpos.le (pow_nonneg hx0'.le _)) hx
              (mul_pos Real.pi_pos hx0') hge
      _ = C / Real.pi * x ^ (2 * M - 1) := by
            rw [hxpow]; field_simp [Real.pi_ne_zero, hx0'.ne']
  have hpow0 : Tendsto (fun x : ℝ ↦ x ^ (2 * M - 1)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (tendsto_const_mul_pow_zero 1 (by omega : 2 * M - 1 ≠ 0)).congr (fun _ ↦ one_mul _) |>.mono_left
      nhdsWithin_le_nhds
  exact ⟨hO, hO.trans_tendsto hpow0⟩

/-- $N_p$-period amplitude ratio (`eq:Analytical-amplitudeRatioNp`): $\rho(x)^{N_p / x} \to 1$ as
$x \to 0^+$ for every $N_p \in \mathbb{R}$, and $\rho(x)^{N_p / x} < 1$ whenever $x > 0$,
$N_p > 0$, $L < M$, and $0 \le \alpha < 1$. -/
theorem tendsto_padeAmplitudeRatio {L M : ℕ} (hM : 1 ≤ M) (hML : M - 2 ≤ L) (hLM : L ≤ M)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (Np : ℝ) :
    Tendsto (fun x : ℝ ↦ padeAmplitudeRatio (padeSpectralRadius L M α x) x Np)
      (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
    (L < M → α < 1 → 0 < Np → ∀ x : ℝ, 0 < x →
      padeAmplitudeRatio (padeSpectralRadius L M α x) x Np < 1) := by
  have ht : Tendsto (fun x : ℝ ↦ padeAmplitudeRatio (padeSpectralRadius L M α x) x Np)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    obtain ⟨C, _, hC⟩ := (neg_log_padeSpectralRadius_isBigO hM hML hLM hα0 hα1).exists_pos
    have hexp_arg : Tendsto (fun x : ℝ ↦ Real.log (padeSpectralRadius L M α x) * (Np / x))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hO : (fun x : ℝ ↦ Real.log (padeSpectralRadius L M α x) * (Np / x)) =O[𝓝[>] (0 : ℝ)]
          (fun x : ℝ ↦ x ^ (2 * M - 1)) := by
        refine Asymptotics.IsBigO.of_bound (C * |Np|) ?_
        filter_upwards [hC.bound.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx hx0
        have hx0' : 0 < x := hx0
        rw [Real.norm_eq_abs, abs_neg, Real.norm_eq_abs, abs_pow, abs_of_pos hx0'] at hx
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hx0', Real.norm_eq_abs, abs_pow,
          abs_of_pos hx0']
        have hM2 : 2 * M = (2 * M - 1) + 1 := by omega
        have hxpow : x ^ (2 * M) = x ^ (2 * M - 1) * x := hM2 ▸ pow_succ x (2 * M - 1)
        calc
          |Real.log (padeSpectralRadius L M α x)| * (|Np| / x)
              ≤ (C * x ^ (2 * M)) * (|Np| / x) :=
                mul_le_mul_of_nonneg_right hx (div_nonneg (abs_nonneg Np) hx0'.le)
          _ = C * |Np| * x ^ (2 * M - 1) := by rw [hxpow]; field_simp [hx0'.ne']
      have hpow0 : Tendsto (fun x : ℝ ↦ x ^ (2 * M - 1)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        ((tendsto_const_mul_pow_zero 1 (by omega : 2 * M - 1 ≠ 0)).congr
          (fun _ ↦ one_mul _)).mono_left nhdsWithin_le_nhds
      exact hO.trans_tendsto hpow0
    have hexp := Real.continuous_exp.continuousAt.tendsto.comp hexp_arg
    rw [Real.exp_zero] at hexp
    refine hexp.congr' ?_
    have hpos_r : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), 0 < padeSpectralRadius L M α x :=
      ((tendsto_order.1 (tendsto_padeSpectralRadius_zero L M hα0 hα1)).1 0
        zero_lt_one).filter_mono nhdsWithin_le_nhds
    filter_upwards [hpos_r] with x hρ
    rw [Function.comp_apply, padeAmplitudeRatio_def, Real.rpow_def_of_pos hρ]
  refine ⟨ht, fun hlt hαlt hNp x hx ↦ ?_⟩
  rw [padeAmplitudeRatio_def]
  have hρ_nn : 0 ≤ padeSpectralRadius L M α x := norm_nonneg _
  have hρ_lt : padeSpectralRadius L M α x < 1 :=
    padeSpectralRadius_lt_one_of_lt hM hML hlt hα0 hαlt hx.ne'
  exact Real.rpow_lt_one hρ_nn hρ_lt (div_pos hNp hx)

end AsymptoticAccuracy

/-! ### HHT-$\alpha$ Scheme and High-Frequency Characteristic Cubic Limit -/

section HHTComparison

/-- High-frequency spectral radius limit of the HHT-$\alpha$ scheme
(`eq:alpha2RhoInfty`, line 847): $\rho_\infty(\alpha) = (1 + \alpha) / (1 - \alpha)$. -/
noncomputable def hhtRhoInfty (α : ℝ) : ℝ := (1 + α) / (1 - α)

theorem hhtRhoInfty_def (α : ℝ) : hhtRhoInfty α = (1 + α) / (1 - α) := rfl

/-- Newmark parameter $\beta = (1 - \alpha)^2 / 4$ in the HHT-$\alpha$ scheme (line 849). -/
noncomputable def hhtBeta (α : ℝ) : ℝ := (1 - α) ^ 2 / 4

theorem hhtBeta_def (α : ℝ) : hhtBeta α = (1 - α) ^ 2 / 4 := rfl

/-- Newmark parameter $\gamma = 1/2 - \alpha$ in the HHT-$\alpha$ scheme (line 849). -/
noncomputable def hhtGamma (α : ℝ) : ℝ := 1 / 2 - α

theorem hhtGamma_def (α : ℝ) : hhtGamma α = 1 / 2 - α := rfl

/-- Denominator $d(\alpha, x) = 1 + (1 + \alpha)\beta (2\pi x)^2$ in `fig:MathematicaCode-HHT`
(line 862). -/
noncomputable def hhtD (α x : ℝ) : ℝ := 1 + (1 + α) * hhtBeta α * (2 * Real.pi * x) ^ 2

theorem hhtD_def (α x : ℝ) : hhtD α x = 1 + (1 + α) * hhtBeta α * (2 * Real.pi * x) ^ 2 := rfl

/-- First characteristic coefficient $a_1(\alpha, x)$ in `fig:MathematicaCode-HHT` (line 864). -/
noncomputable def hhtA1 (α x : ℝ) : ℝ :=
  1 - (2 * Real.pi * x) ^ 2 * ((1 + α) * (hhtGamma α + 1 / 2) - α * hhtBeta α) / (2 * hhtD α x)

theorem hhtA1_def (α x : ℝ) :
    hhtA1 α x = 1 - (2 * Real.pi * x) ^ 2 * ((1 + α) * (hhtGamma α + 1 / 2) - α * hhtBeta α) /
      (2 * hhtD α x) := rfl

/-- Second characteristic coefficient $a_2(\alpha, x)$ in `fig:MathematicaCode-HHT` (line 866). -/
noncomputable def hhtA2 (α x : ℝ) : ℝ :=
  1 - (2 * Real.pi * x) ^ 2 * (hhtGamma α - 1 / 2 + 2 * α * (hhtGamma α - hhtBeta α)) /
    hhtD α x

theorem hhtA2_def (α x : ℝ) :
    hhtA2 α x = 1 - (2 * Real.pi * x) ^ 2 *
      (hhtGamma α - 1 / 2 + 2 * α * (hhtGamma α - hhtBeta α)) / hhtD α x := rfl

/-- Third characteristic coefficient $a_3(\alpha, x)$ in `fig:MathematicaCode-HHT` (line 868). -/
noncomputable def hhtA3 (α x : ℝ) : ℝ :=
  α * (2 * Real.pi * x) ^ 2 * (hhtBeta α - hhtGamma α + 1 / 2) / hhtD α x

theorem hhtA3_def (α x : ℝ) :
    hhtA3 α x = α * (2 * Real.pi * x) ^ 2 * (hhtBeta α - hhtGamma α + 1 / 2) / hhtD α x := rfl

/-- Characteristic cubic polynomial $t^3 - 2 a_1 t^2 + a_2 t - a_3$ of the HHT-$\alpha$ scheme
(`fig:MathematicaCode-HHT`, line 870). -/
noncomputable def hhtCharPoly (α x : ℝ) : ℝ[X] :=
  X ^ 3 - C (2 * hhtA1 α x) * X ^ 2 + C (hhtA2 α x) * X - C (hhtA3 α x)

theorem hhtCharPoly_def (α x : ℝ) :
    hhtCharPoly α x = X ^ 3 - C (2 * hhtA1 α x) * X ^ 2 + C (hhtA2 α x) * X - C (hhtA3 α x) := rfl

/-- High-frequency limit coefficient $a_{1,\infty}(\alpha) = \lim_{x \to \infty} a_1(\alpha, x)$.
-/
noncomputable def hhtA1Limit (α : ℝ) : ℝ :=
  1 - ((1 + α) * (hhtGamma α + 1 / 2) - α * hhtBeta α) / (2 * ((1 + α) * hhtBeta α))

theorem hhtA1Limit_def (α : ℝ) :
    hhtA1Limit α =
      1 - ((1 + α) * (hhtGamma α + 1 / 2) - α * hhtBeta α) / (2 * ((1 + α) * hhtBeta α)) := rfl

/-- High-frequency limit coefficient $a_{2,\infty}(\alpha) = \lim_{x \to \infty} a_2(\alpha, x)$.
-/
noncomputable def hhtA2Limit (α : ℝ) : ℝ :=
  1 - (hhtGamma α - 1 / 2 + 2 * α * (hhtGamma α - hhtBeta α)) / ((1 + α) * hhtBeta α)

theorem hhtA2Limit_def (α : ℝ) :
    hhtA2Limit α =
      1 - (hhtGamma α - 1 / 2 + 2 * α * (hhtGamma α - hhtBeta α)) / ((1 + α) * hhtBeta α) := rfl

/-- High-frequency limit coefficient $a_{3,\infty}(\alpha) = \lim_{x \to \infty} a_3(\alpha, x)$.
-/
noncomputable def hhtA3Limit (α : ℝ) : ℝ :=
  α * (hhtBeta α - hhtGamma α + 1 / 2) / ((1 + α) * hhtBeta α)

theorem hhtA3Limit_def (α : ℝ) :
    hhtA3Limit α = α * (hhtBeta α - hhtGamma α + 1 / 2) / ((1 + α) * hhtBeta α) := rfl

/-- High-frequency limit characteristic polynomial
$t^3 - 2 a_{1,\infty}(\alpha) t^2 + a_{2,\infty}(\alpha) t - a_{3,\infty}(\alpha)$ of the
HHT-$\alpha$ scheme. -/
noncomputable def hhtLimitCharPoly (α : ℝ) : ℝ[X] :=
  X ^ 3 - C (2 * hhtA1Limit α) * X ^ 2 + C (hhtA2Limit α) * X - C (hhtA3Limit α)

theorem hhtLimitCharPoly_def (α : ℝ) :
    hhtLimitCharPoly α =
      X ^ 3 - C (2 * hhtA1Limit α) * X ^ 2 + C (hhtA2Limit α) * X - C (hhtA3Limit α) := rfl

/-- In the standard HHT-$\alpha$ parameter range $\alpha \in [-1/3, 0]$ (lines 1154–1155),
$\rho_\infty(\alpha) \in [1/2, 1]$ with $\rho_\infty(-1/3) = 1/2$, $\rho_\infty(0) = 1$, and
strict monotonicity on $[-1/3, 0]$. -/
theorem hhtRhoInfty_mem_Icc {α : ℝ} (hα0 : -(1 / 3 : ℝ) ≤ α) (hα1 : α ≤ 0) :
    hhtRhoInfty α ∈ Set.Icc (1 / 2 : ℝ) 1 := by
  rw [hhtRhoInfty_def, Set.mem_Icc]
  have h1m : 0 < 1 - α := by linarith
  constructor
  · rw [le_div_iff₀ h1m]; linarith
  · rw [div_le_one h1m]; linarith

/-- Strict monotonicity of the HHT-$\alpha$ high-frequency spectral radius
$\rho_\infty(\alpha) = (1 + \alpha)/(1 - \alpha)$ on $[-1, 1)$. -/
theorem strictMonoOn_hhtRhoInfty :
    StrictMonoOn hhtRhoInfty (Set.Ico (-1 : ℝ) 1) := by
  intro a ha b hb hab
  rw [hhtRhoInfty_def, hhtRhoInfty_def]
  have ha1 : 0 < 1 - a := sub_pos.mpr ha.2
  have hb1 : 0 < 1 - b := sub_pos.mpr hb.2
  rw [div_lt_div_iff₀ ha1 hb1]
  nlinarith

private lemma tendsto_sq_div_one_add_mul_sq (c b : ℝ) (hb : b ≠ 0) :
    Tendsto (fun x : ℝ ↦ (2 * Real.pi * x) ^ 2 * c / (1 + b * (2 * Real.pi * x) ^ 2))
      atTop (𝓝 (c / b)) := by
  have hsq : Tendsto (fun x : ℝ ↦ (2 * Real.pi * x) ^ 2) atTop atTop := by
    have hmul : Tendsto (fun x : ℝ ↦ 2 * Real.pi * x) atTop atTop :=
      Tendsto.const_mul_atTop (mul_pos two_pos Real.pi_pos) tendsto_id
    exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hmul
  have hinv : Tendsto (fun x : ℝ ↦ ((2 * Real.pi * x) ^ 2)⁻¹ + b) atTop (𝓝 (0 + b)) :=
    (tendsto_inv_atTop_zero.comp hsq).add tendsto_const_nhds
  rw [zero_add] at hinv
  have hdiv := (tendsto_const_nhds (x := c)).div hinv hb
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hpx : (2 * Real.pi * x) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero (by positivity) hx.ne')
  dsimp only [Pi.div_apply]
  field_simp [hpx, Real.pi_ne_zero, hx.ne']

/-- High-frequency convergence of the HHT-$\alpha$ characteristic coefficients `(hhtA1, hhtA2,
hhtA3)` as $x \to +\infty$ for $\alpha \in (-1, 1)$. -/
theorem tendsto_hhtCoeffs_atTop {α : ℝ} (hα_gt : -1 < α) (hα_lt : α < 1) :
    Tendsto (hhtA1 α) atTop (𝓝 (hhtA1Limit α)) ∧
    Tendsto (hhtA2 α) atTop (𝓝 (hhtA2Limit α)) ∧
    Tendsto (hhtA3 α) atTop (𝓝 (hhtA3Limit α)) := by
  have h1a : 0 < 1 + α := by linarith
  have hβ : 0 < hhtBeta α := by rw [hhtBeta_def]; positivity
  have hb : (1 + α) * hhtBeta α ≠ 0 := (mul_pos h1a hβ).ne'
  refine ⟨?_, ?_, ?_⟩
  · have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_sq_div_one_add_mul_sq
        (((1 + α) * (hhtGamma α + 1 / 2) - α * hhtBeta α) / 2) ((1 + α) * hhtBeta α) hb)
    have hlim : 1 - ((1 + α) * (hhtGamma α + 1 / 2) - α * hhtBeta α) / 2 /
        ((1 + α) * hhtBeta α) = hhtA1Limit α := by
      rw [hhtA1Limit_def]; field_simp [hb]
    rw [hlim] at ht
    refine ht.congr fun x ↦ ?_
    rw [hhtA1_def, hhtD_def]
    have hd : 1 + (1 + α) * hhtBeta α * (2 * Real.pi * x) ^ 2 ≠ 0 := by positivity
    field_simp [hd]
  · have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_sq_div_one_add_mul_sq
        (hhtGamma α - 1 / 2 + 2 * α * (hhtGamma α - hhtBeta α)) ((1 + α) * hhtBeta α) hb)
    have hlim : 1 - (hhtGamma α - 1 / 2 + 2 * α * (hhtGamma α - hhtBeta α)) /
        ((1 + α) * hhtBeta α) = hhtA2Limit α := by
      rw [hhtA2Limit_def]
    rw [hlim] at ht
    refine ht.congr fun x ↦ ?_
    rw [hhtA2_def, hhtD_def]
  · have ht := tendsto_sq_div_one_add_mul_sq
      (α * (hhtBeta α - hhtGamma α + 1 / 2)) ((1 + α) * hhtBeta α) hb
    have hlim : α * (hhtBeta α - hhtGamma α + 1 / 2) / ((1 + α) * hhtBeta α) = hhtA3Limit α := by
      rw [hhtA3Limit_def]
    rw [hlim] at ht
    refine ht.congr fun x ↦ ?_
    rw [hhtA3_def, hhtD_def]; ring

/-- High-frequency convergence of `hhtCharPoly α x` evaluated at any `t : ℂ` to
`hhtLimitCharPoly α` as `x → +∞`. -/
theorem tendsto_eval_hhtCharPoly_atTop {α : ℝ} (hα_gt : -1 < α) (hα_lt : α < 1) (t : ℂ) :
    Tendsto (fun x : ℝ ↦ aeval t (hhtCharPoly α x)) atTop (𝓝 (aeval t (hhtLimitCharPoly α))) := by
  obtain ⟨ha1, ha2, ha3⟩ := tendsto_hhtCoeffs_atTop hα_gt hα_lt
  have h1c : Tendsto (fun x : ℝ ↦ ((2 * hhtA1 α x : ℝ) : ℂ)) atTop
      (𝓝 ((2 * hhtA1Limit α : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.mul ha1)
  have h2c : Tendsto (fun x : ℝ ↦ ((hhtA2 α x : ℝ) : ℂ)) atTop (𝓝 ((hhtA2Limit α : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp ha2
  have h3c : Tendsto (fun x : ℝ ↦ ((hhtA3 α x : ℝ) : ℂ)) atTop (𝓝 ((hhtA3Limit α : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp ha3
  have htend := (((tendsto_const_nhds (x := t ^ 3)).sub
    (h1c.mul (tendsto_const_nhds (x := t ^ 2)))).add
      (h2c.mul (tendsto_const_nhds (x := t)))).sub h3c
  have hlim : aeval t (hhtLimitCharPoly α) =
      t ^ 3 - ((2 * hhtA1Limit α : ℝ) : ℂ) * t ^ 2 + ((hhtA2Limit α : ℝ) : ℂ) * t -
        ((hhtA3Limit α : ℝ) : ℂ) := by
    simp [hhtLimitCharPoly_def]
  rw [hlim]
  refine htend.congr fun x ↦ ?_
  simp [hhtCharPoly_def]

/-- Exact algebraic factorization of the HHT-$\alpha$ high-frequency limit cubic:
$$t^3 - 2a_{1,\infty}(\alpha) t^2 + a_{2,\infty}(\alpha) t - a_{3,\infty}(\alpha)
  = \left(t - \frac{\alpha}{1+\alpha}\right)\left(t + \rho_\infty(\alpha)\right)^2$$
for all $\alpha \notin \{-1, 1\}$. -/
theorem hhtLimitCharPoly_eq_factor {α : ℝ} (h1 : α ≠ -1) (h2 : α ≠ 1) :
    hhtLimitCharPoly α = (X - C (α / (1 + α))) * (X + C (hhtRhoInfty α)) ^ 2 := by
  have hp : 1 + α ≠ 0 := by intro h; apply h1; linarith
  have hm : 1 - α ≠ 0 := by intro h; apply h2; linarith
  have ha1 : 2 * hhtA1Limit α = α / (1 + α) - 2 * hhtRhoInfty α := by
    rw [hhtA1Limit_def, hhtBeta_def, hhtGamma_def, hhtRhoInfty_def]
    field_simp [hp, hm]; ring
  have ha2 : hhtA2Limit α = hhtRhoInfty α ^ 2 - 2 * (α / (1 + α)) * hhtRhoInfty α := by
    rw [hhtA2Limit_def, hhtBeta_def, hhtGamma_def, hhtRhoInfty_def]
    field_simp [hp, hm]; ring
  have ha3 : hhtA3Limit α = α / (1 + α) * hhtRhoInfty α ^ 2 := by
    rw [hhtA3Limit_def, hhtBeta_def, hhtGamma_def, hhtRhoInfty_def]
    field_simp [hp, hm]; ring
  have hC2 : C (2 : ℝ) = (2 : ℝ[X]) := map_ofNat C 2
  rw [hhtLimitCharPoly_def, ha1, ha2, ha3]
  simp only [map_sub, map_mul, map_pow, hC2]
  ring

/-- In the HHT-$\alpha$ parameter range $\alpha \in [-1/3, 0]$, every root of the high-frequency
limit cubic satisfies $|t| \le \rho_\infty(\alpha)$, and $t = -\rho_\infty(\alpha)$ is an exact
root attaining $|t| = \rho_\infty(\alpha)$. -/
theorem hhtLimitRoot_abs_le_hhtRhoInfty {α : ℝ} (hα0 : -(1 / 3 : ℝ) ≤ α) (hα1 : α ≤ 0) :
    (∀ t : ℂ, aeval t (hhtLimitCharPoly α) = 0 → ‖t‖ ≤ hhtRhoInfty α) ∧
    (aeval (-((hhtRhoInfty α : ℝ) : ℂ)) (hhtLimitCharPoly α) = 0 ∧
      ‖(-((hhtRhoInfty α : ℝ) : ℂ))‖ = hhtRhoInfty α) := by
  have hne1 : α ≠ -1 := by linarith
  have hne2 : α ≠ 1 := by linarith
  have hfac := hhtLimitCharPoly_eq_factor hne1 hne2
  have hρ_pos : 0 < hhtRhoInfty α := by
    rw [hhtRhoInfty_def]
    exact div_pos (by linarith) (by linarith)
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · rw [hfac, map_mul, map_sub, map_pow, map_add, aeval_X, aeval_C, aeval_C,
      Complex.coe_algebraMap, mul_eq_zero] at ht
    rcases ht with hlin | hsq
    · have hteq : t = ((α / (1 + α) : ℝ) : ℂ) := sub_eq_zero.mp hlin
      rw [hteq, Complex.norm_real, Real.norm_eq_abs]
      have h1a : 0 < 1 + α := by linarith
      have h1m : 0 < 1 - α := by linarith
      have habs : |α / (1 + α)| = (-α) / (1 + α) := by
        rw [abs_div, abs_of_nonpos hα1, abs_of_pos h1a]
      rw [habs, hhtRhoInfty_def, div_le_div_iff₀ h1a h1m]
      nlinarith
    · have ht0 := (pow_eq_zero_iff two_ne_zero).mp hsq
      have hteq : t = -((hhtRhoInfty α : ℝ) : ℂ) := eq_neg_of_add_eq_zero_left ht0
      rw [hteq, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ_pos]
  · refine ⟨?_, by rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ_pos]⟩
    rw [hfac, map_mul, map_pow, map_add, aeval_X, aeval_C, Complex.coe_algebraMap,
      neg_add_cancel, zero_pow two_ne_zero, mul_zero]

end HHTComparison

/-! ### Concrete HHT-$\alpha$ and Coupled 2-DOF Low-Frequency Witnesses -/

section ConcreteWitnesses

/-- Concrete numerical benchmarks for the HHT-$\alpha$ parameters appearing in Section 5
(`fig:Spectral-radii-HHT`, `fig:HHT-alpha-method`, `subsec:High-order-timeStep`): exact values
at $\alpha \in \{0, -0.05, -0.1, -0.3, -1/3\}$, verification of the $0.90476 / 0.81818 / 0.53846$
figures, and exact root-radius verification for the limit cubic at $\alpha = -0.3$. -/
theorem hht_alpha_concrete_witness :
    hhtRhoInfty 0 = 1 ∧
    hhtRhoInfty (-(1 / 20)) = 19 / 21 ∧
    |hhtRhoInfty (-(1 / 20)) - 90476 / 100000| < 1 / 100000 ∧
    hhtRhoInfty (-(1 / 10)) = 9 / 11 ∧
    |hhtRhoInfty (-(1 / 10)) - 81818 / 100000| < 1 / 100000 ∧
    hhtRhoInfty (-(3 / 10)) = 7 / 13 ∧
    |hhtRhoInfty (-(3 / 10)) - 53846 / 100000| < 1 / 100000 ∧
    hhtRhoInfty (-(1 / 3)) = 1 / 2 ∧
    (∀ t : ℂ, aeval t (hhtLimitCharPoly (-(3 / 10))) = 0 → ‖t‖ ≤ 7 / 13) ∧
    (aeval (-((7 / 13 : ℝ) : ℂ)) (hhtLimitCharPoly (-(3 / 10))) = 0 ∧
      ‖(-((7 / 13 : ℝ) : ℂ))‖ = 7 / 13) := by
  have h0 : hhtRhoInfty 0 = 1 := by rw [hhtRhoInfty_def]; norm_num
  have h05 : hhtRhoInfty (-(1 / 20)) = 19 / 21 := by rw [hhtRhoInfty_def]; norm_num
  have h10 : hhtRhoInfty (-(1 / 10)) = 9 / 11 := by rw [hhtRhoInfty_def]; norm_num
  have h30 : hhtRhoInfty (-(3 / 10)) = 7 / 13 := by rw [hhtRhoInfty_def]; norm_num
  have h33 : hhtRhoInfty (-(1 / 3)) = 1 / 2 := by rw [hhtRhoInfty_def]; norm_num
  obtain ⟨hroot, hex⟩ := hhtLimitRoot_abs_le_hhtRhoInfty
    (by norm_num : -(1 / 3 : ℝ) ≤ -(3 / 10)) (by norm_num : -(3 / 10 : ℝ) ≤ 0)
  rw [h30] at hroot hex
  refine ⟨h0, h05, by rw [h05]; norm_num, h10, by rw [h10]; norm_num,
    h30, by rw [h30]; norm_num, h33, hroot, hex⟩

/-- Low-frequency accuracy, vanishing damping ratio, and high-frequency dissipation witness on the
coupled non-commuting 2-DOF system `(coupledMassTwo, coupledStiffTwo)`. -/
theorem coupledTwo_lowFrequency_witness {L M : ℕ} (hM : 1 ≤ M) (hML : M - 2 ≤ L)
    (hLM : L ≤ M) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ (V : Matrix (Fin 2) (Fin 2) ℝ) (ω : Fin 2 → ℝ),
      Matrix.IsPencilEigenbasis coupledStiffTwo coupledMassTwo V (fun j ↦ ω j ^ 2) ∧
      (∀ j, 0 < ω j) ∧
      (∀ j,
        ((fun dt : ℝ ↦
            padeRelativePeriodError (dt / undampedPeriod (ω j))
              (padePosPhaseAngle L M α (dt / undampedPeriod (ω j))))
          =O[𝓝[>] (0 : ℝ)] (fun dt : ℝ ↦ dt ^ (L + M))) ∧
        Tendsto (fun dt : ℝ ↦
            padeDampingRatio (padeSpectralRadius L M α (dt / undampedPeriod (ω j)))
              (padePosPhaseAngle L M α (dt / undampedPeriod (ω j))))
          (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
        Tendsto (fun dt : ℝ ↦
            padeAmplitudeRatio (padeSpectralRadius L M α (dt / undampedPeriod (ω j)))
              (dt / undampedPeriod (ω j)) 1)
          (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
        (L < M → α < 1 → ∀ dt : ℝ, 0 < dt →
          padeSpectralRadius L M α (dt / undampedPeriod (ω j)) < 1 ∧
          padeAmplitudeRatio (padeSpectralRadius L M α (dt / undampedPeriod (ω j)))
            (dt / undampedPeriod (ω j)) 1 < 1)) := by
  obtain ⟨V, ω, hKM, hω_pos, _⟩ := exists_undampedModalMatrix_of_posDef
    posDef_coupledStiffTwo posDef_coupledMassTwo one_ne_zero
  refine ⟨V, ω, hKM, hω_pos, fun j ↦ ?_⟩
  have hT_pos : 0 < undampedPeriod (ω j) := undampedPeriod_pos (hω_pos j)
  have hmap : Tendsto (fun dt : ℝ ↦ dt / undampedPeriod (ω j)) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h0 : Tendsto (fun dt : ℝ ↦ dt / undampedPeriod (ω j)) (𝓝 (0 : ℝ)) (𝓝 0) := by
        simpa [zero_div] using ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).div_const
          (undampedPeriod (ω j)))
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with dt hdt
      exact div_pos hdt hT_pos
  have hper_base := padeRelativePeriodError_isBigO hM hML hLM hα0 hα1
  have hper_comp := hper_base.comp_tendsto hmap
  have hpow_scale : (fun dt : ℝ ↦ (dt / undampedPeriod (ω j)) ^ (L + M)) =O[𝓝[>] (0 : ℝ)]
      (fun dt : ℝ ↦ dt ^ (L + M)) := by
    refine Asymptotics.IsBigO.of_bound ((undampedPeriod (ω j))⁻¹ ^ (L + M))
      (Eventually.of_forall fun dt ↦ ?_)
    simp only [div_eq_mul_inv, mul_pow, Real.norm_eq_abs, abs_mul, abs_pow,
      abs_of_pos (inv_pos.mpr hT_pos)]
    rw [mul_comm]
  have hdamp := (padeDampingRatio_isBigO hM hML hLM hα0 hα1).2.comp hmap
  have hamp := tendsto_padeAmplitudeRatio hM hML hLM hα0 hα1 1
  have hamp_t := hamp.1.comp hmap
  refine ⟨hper_comp.trans hpow_scale, hdamp, hamp_t, fun hlt hαlt dt hdt ↦ ?_⟩
  have hx_pos : 0 < dt / undampedPeriod (ω j) := div_pos hdt hT_pos
  exact ⟨padeSpectralRadius_lt_one_of_lt hM hML hlt hα0 hαlt hx_pos.ne',
    hamp.2 hlt hαlt zero_lt_one (dt / undampedPeriod (ω j)) hx_pos⟩

end ConcreteWitnesses

end Papers.arxiv_2206_04183
