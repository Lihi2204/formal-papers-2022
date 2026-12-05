module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Manfred Marvin Marchione and Enzo Orsingher, "Pseudoprocesses related to higher-order equations
of vibrations of rods", arXiv:2212.06913 (v1), https://arxiv.org/abs/2212.06913. Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2212_06913.RieszDerivative

import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Schwartz-Space Riesz Fractional Derivative and Fourier Multiplier Operator

Establishes unconditional $L^1(\mathbb{R})$ integrability, continuity, and the exact Fourier
multiplier law $\widehat{\partial^\alpha \varphi / \partial |x|^\alpha}(\gamma) =
-|\gamma|^\alpha \widehat{\varphi}(\gamma)$ for `rieszWeylDeriv` on Schwartz space
$\mathcal{S}(\mathbb{R}, \mathbb{C})$, and defines the Fourier-multiplier Riesz operator
`rieszFourierOp` across all orders $\beta > 0$, proving agreement with `rieszWeylDeriv` for
non-integer orders $m - 1 < \beta < m$, identification at $\beta = 2n$ with the higher-order rod
operator $(-1)^{n+1} \partial^{2n} / \partial x^{2n}$, and a Gaussian non-vacuity witness.

## Main declarations

- `Papers.arxiv_2212_06913.integrable_weylComplexDifferintegral`,
  `Papers.arxiv_2212_06913.integrable_rieszWeylDeriv`,
  `Papers.arxiv_2212_06913.continuous_rieszWeylDeriv`,
  `Papers.arxiv_2212_06913.angularFourierPos_rieszWeylDeriv_schwartz`,
  `Papers.arxiv_2212_06913.angularFourier_rieszWeylDeriv_schwartz`: unconditional Schwartz-space
  integrability, continuity, and Fourier multiplier theorems for $\alpha \in (m - 1, m)$.
- `Papers.arxiv_2212_06913.rieszFourierOp`, `Papers.arxiv_2212_06913.rieszFourierOp_def`,
  `Papers.arxiv_2212_06913.rieszFourierOp_eq_rieszWeylDeriv`,
  `Papers.arxiv_2212_06913.rieszFourierOp_two_mul_natCast`,
  `Papers.arxiv_2212_06913.exists_rieszFourierOp_apply_zero_ne_zero`: Fourier-multiplier Riesz
  operator across all orders $\beta > 0$, agreement with `rieszWeylDeriv` for non-integer orders,
  identification at $\beta = 2n$ with $(-1)^{n+1} \partial^{2n}/\partial x^{2n}$, and Gaussian
  non-vacuity witness.

## Source correspondence

* `MarchioneOrsingherManuscript.tex` (`arXiv:2212.06913v1`,
  compiled text before `\end{document}`):
  - Section 3, Fourier characterization of the Riesz derivative (unnumbered display):
    `angularFourierPos_rieszWeylDeriv_schwartz`, `angularFourier_rieszWeylDeriv_schwartz`,
    `rieszFourierOp`.
  - Section 3, explicit two-sided representation for $m - 1 < \alpha < m$:
    `rieszFourierOp_eq_rieszWeylDeriv`.
  - Section 2, equation `\label{horodseq_main}` (`(-1)^{n+1} \partial^{2n} u / \partial x^{2n}`)
    and Section 3, equation `\label{fractionalcau}`:
    `rieszFourierOp_two_mul_natCast`.

## Formalization Notes

None.
-/

@[expose] public section

open Complex Filter FourierTransform MeasureTheory Set
open scoped ContDiff Convolution Real SchwartzMap Topology

namespace Papers.arxiv_2212_06913

/-! ### Unconditional Schwartz-Space Integrability, Continuity, and Fourier Multiplier -/

private lemma hasDerivAt_ofReal_cpow_const_pos {t : ℝ} (ht : 0 < t) {c : ℂ} (hc : c ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ c) (c * (t : ℂ) ^ (c - 1)) t :=
  hasDerivAt_ofReal_cpow_const ht.ne' hc

private lemma schwartz_tendsto_zero_atBot (ψ : 𝓢(ℝ, ℂ)) :
    Tendsto (fun y : ℝ ↦ ψ y) atBot (𝓝 0) :=
  ψ.tendsto_cocompact.mono_left atBot_le_cocompact

private lemma derivCLM_iterate_apply (n : ℕ) (φ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    (((SchwartzMap.derivCLM ℂ ℂ)^[n] φ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) x =
      iteratedDeriv n (φ : ℝ → ℂ) x := by
  induction n generalizing φ with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih (SchwartzMap.derivCLM ℂ ℂ φ), iteratedDeriv_succ']
    rfl

/-- Unconditional global $L^1(\mathbb{R})$ integrability of the whole-line Weyl fractional
derivative $D_+^\alpha \varphi$ of any Schwartz function $\varphi \in \mathcal{S}(\mathbb{R},
\mathbb{C})$ for $m - 1 < \alpha < m$ ($m \ge 1$). -/
theorem integrable_weylComplexDifferintegral {m : ℕ} {α : ℝ}
    (hm : 1 ≤ m) (hlo : (m : ℝ) - 1 < α) (hhi : α < (m : ℝ)) (φ : 𝓢(ℝ, ℂ)) :
    Integrable (weylComplexDifferintegral (α : ℂ) (φ : ℝ → ℂ)) volume := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hfl : ⌊(α : ℂ).re⌋₊ + 1 = m := by
    have hfl' : ⌊α⌋₊ = m - 1 := by
      rw [Nat.floor_eq_iff (by linarith)]
      constructor
      · rw [Nat.cast_sub hm, Nat.cast_one]; exact hlo.le
      · rw [Nat.cast_sub hm, Nat.cast_one]; linarith
    change ⌊α⌋₊ + 1 = m
    omega
  set p : ℝ := (m : ℝ) - α
  have hp_pos : 0 < p := sub_pos.mpr hhi
  have hp_lt : p < 1 := by dsimp [p]; linarith
  have hp1_ne : (p : ℂ) - 1 ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
    linarith
  let ψm : 𝓢(ℝ, ℂ) := (SchwartzMap.derivCLM ℂ ℂ)^[m] φ
  let ψm1 : 𝓢(ℝ, ℂ) := (SchwartzMap.derivCLM ℂ ℂ)^[m - 1] φ
  have hψm_eq : (ψm : ℝ → ℂ) = iteratedDeriv m (φ : ℝ → ℂ) :=
    funext (derivCLM_iterate_apply m φ)
  have hψm1_eq : (ψm1 : ℝ → ℂ) = iteratedDeriv (m - 1) (φ : ℝ → ℂ) :=
    funext (derivCLM_iterate_apply (m - 1) φ)
  have hderiv_ψ : ∀ y : ℝ, deriv (ψm1 : ℝ → ℂ) y = ψm y := fun y ↦ by
    rw [hψm1_eq, hψm_eq]
    conv_rhs => rw [← Nat.sub_add_cancel hm, iteratedDeriv_succ]
  have hcap : ∀ x : ℝ,
      weylComplexDifferintegral (α : ℂ) (φ : ℝ → ℂ) x =
        (Complex.Gamma (p : ℂ))⁻¹ *
          ((∫ t in Set.Ioc (0 : ℝ) 1, (t : ℂ) ^ ((p : ℂ) - 1) * ψm (x - t)) +
           (∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ ((p : ℂ) - 1) * ψm (x - t))) := fun x ↦ by
    rw [weylComplexDifferintegral_eq_caputo_schwartz, weylComplexCaputoDeriv_def, hfl,
      weylComplexIntegral_def, ← hψm_eq]
    have hnu : -((α : ℂ) - (m : ℂ)) = (p : ℂ) := by dsimp [p]; push_cast; ring
    rw [hnu]
    congr 1
    have hint_oi :
        IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ ((p : ℂ) - 1) * ψm (x - t))
          (Set.Ioi (0 : ℝ)) volume := by
      have hαm : ((α : ℂ) - (m : ℂ)).re < 0 := by simp; linarith
      have hw := (weylComplexIntegrableAt_iff_of_re_lt_zero hαm (ψm : ℝ → ℂ) x).mp
        (ψm.weylComplexIntegrableAt ((α : ℂ) - (m : ℂ)) x)
      simpa [hnu] using hw
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one,
      setIntegral_union (disjoint_left.mpr fun t ht1 ht2 ↦
        not_lt_of_ge (Set.mem_Ioc.mp ht1).2 (Set.mem_Ioi.mp ht2))
        measurableSet_Ioi (hint_oi.mono_set Set.Ioc_subset_Ioi_self)
        (hint_oi.mono_set (Set.Ioi_subset_Ioi zero_le_one))]
  have htail_ibp : ∀ x : ℝ,
      (∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ ((p : ℂ) - 1) * ψm (x - t)) =
        ψm1 (x - 1) + ((p : ℂ) - 1) *
          ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ ((p : ℂ) - 2) * ψm1 (x - t) := fun x ↦ by
    let u : ℝ → ℂ := fun t ↦ (t : ℂ) ^ ((p : ℂ) - 1)
    let u' : ℝ → ℂ := fun t ↦ ((p : ℂ) - 1) * (t : ℂ) ^ ((p : ℂ) - 2)
    let v : ℝ → ℂ := fun t ↦ -ψm1 (x - t)
    let v' : ℝ → ℂ := fun t ↦ ψm (x - t)
    have hu : ∀ t ∈ Set.Ioi (1 : ℝ), HasDerivAt u (u' t) t := fun t (ht : 1 < t) ↦ by
      have h := hasDerivAt_ofReal_cpow_const_pos (zero_lt_one.trans ht) hp1_ne
      simpa only [u, u', show ((p : ℂ) - 1) - 1 = (p : ℂ) - 2 by ring] using h
    have hv : ∀ t ∈ Set.Ioi (1 : ℝ), HasDerivAt v (v' t) t := fun t _ ↦ by
      have hd1 : HasDerivAt (fun s : ℝ ↦ (ψm1 : ℝ → ℂ) (x - s))
          (deriv (ψm1 : ℝ → ℂ) (x - t) * (-1)) t := by
        simpa [Function.comp_def] using
          (ψm1.hasDerivAt (x - t)).scomp t ((hasDerivAt_id t).const_sub x)
      have hd2 := hd1.neg
      refine hd2.congr_deriv ?_
      dsimp only [v']
      rw [← hderiv_ψ (x - t)]
      ring
    have huv' : IntegrableOn (u * v') (Set.Ioi (1 : ℝ)) volume := by
      have hαm : ((α : ℂ) - (m : ℂ)).re < 0 := by simp; linarith
      have hnu : -((α : ℂ) - (m : ℂ)) = (p : ℂ) := by dsimp [p]; push_cast; ring
      have hw := (weylComplexIntegrableAt_iff_of_re_lt_zero hαm (ψm : ℝ → ℂ) x).mp
        (ψm.weylComplexIntegrableAt ((α : ℂ) - (m : ℂ)) x)
      have hw' : IntegrableOn (u * v') (Set.Ioi (0 : ℝ)) volume := by
        refine hw.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
        simp only [Pi.mul_apply, u, v', hnu]
      exact hw'.mono_set (Set.Ioi_subset_Ioi zero_le_one)
    have hu'v : IntegrableOn (u' * v) (Set.Ioi (1 : ℝ)) volume := by
      let S₀ : ℝ := SchwartzMap.seminorm ℝ 0 0 ψm1
      have hpow_int : IntegrableOn (fun t : ℝ ↦ t ^ (p - 2)) (Set.Ioi (1 : ℝ)) volume :=
        (integrableOn_Ioi_rpow_iff zero_lt_one).mpr (by linarith)
      have hmeas : AEStronglyMeasurable (u' * v) (volume.restrict (Set.Ioi (1 : ℝ))) := by
        have hc : ContinuousOn (u' * v) (Set.Ioi (1 : ℝ)) := fun t (ht : 1 < t) ↦
          ((ContinuousAt.mul continuousAt_const
            ((Complex.continuousAt_ofReal_cpow_const _ _
              (Or.inr (zero_lt_one.trans ht).ne')).comp
                continuousAt_id)).mul
            ((ψm1.continuous.comp
              (continuous_const.sub continuous_id)).continuousAt.neg)).continuousWithinAt
        exact hc.aestronglyMeasurable measurableSet_Ioi
      refine (hpow_int.const_mul (‖(p : ℂ) - 1‖ * S₀)).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
      have ht0 : 0 < t := zero_lt_one.trans ht
      simp only [Pi.mul_apply, u', v, norm_mul, norm_neg,
        Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      have hre : ((p : ℂ) - 2).re = p - 2 := by simp
      rw [hre]
      calc ‖(p : ℂ) - 1‖ * t ^ (p - 2) * ‖ψm1 (x - t)‖
          = ‖(p : ℂ) - 1‖ * ‖ψm1 (x - t)‖ * t ^ (p - 2) := by ring
        _ ≤ ‖(p : ℂ) - 1‖ * S₀ * t ^ (p - 2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ ψm1 (x - t))
                (norm_nonneg _))
              (Real.rpow_nonneg ht0.le _)
    have h_one : Tendsto (u * v) (𝓝[>] 1) (𝓝 (-ψm1 (x - 1))) := by
      have hcont : ContinuousAt (u * v) 1 :=
        (Complex.continuousAt_ofReal_cpow_const 1 ((p : ℂ) - 1) (Or.inr one_ne_zero)).mul
          ((ψm1.continuous.comp (continuous_const.sub continuous_id)).continuousAt.neg)
      have hval : (u * v) 1 = -ψm1 (x - 1) := by simp [u, v]
      rw [← hval]
      exact hcont.continuousWithinAt
    have h_top : Tendsto (u * v) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hsub_atBot : Tendsto (fun t : ℝ ↦ x - t) atTop atBot := by
        rw [Filter.tendsto_atBot]
        intro b
        exact Filter.eventually_atTop.mpr ⟨x - b, fun t ht ↦ by linarith⟩
      have hψ_lim : Tendsto (fun t : ℝ ↦ ‖ψm1 (x - t)‖) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mp
          ((schwartz_tendsto_zero_atBot ψm1).comp hsub_atBot)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hψ_lim
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      filter_upwards [Ioi_mem_atTop (1 : ℝ)] with t (ht : 1 < t)
      have ht0 : 0 < t := zero_lt_one.trans ht
      simp only [Pi.mul_apply, u, v, norm_mul, norm_neg,
        Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      have hre : ((p : ℂ) - 1).re = p - 1 := by simp
      rw [hre]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (Real.rpow_le_one_of_one_le_of_nonpos ht.le (by linarith))
    have hibp := integral_Ioi_mul_deriv_eq_deriv_mul hu hv huv' hu'v h_one h_top
    simp only [u, v, v', u', zero_sub, neg_neg] at hibp
    rw [hibp, show (fun t : ℝ ↦ ((p : ℂ) - 1) * (t : ℂ) ^ ((p : ℂ) - 2) * -ψm1 (x - t)) =
        fun t : ℝ ↦ -((p : ℂ) - 1) * ((t : ℂ) ^ ((p : ℂ) - 2) * ψm1 (x - t)) by ext t; ring,
      integral_const_mul]
    ring
  let Kloc : ℝ → ℂ := (Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ ↦ (t : ℂ) ^ ((p : ℂ) - 1))
  let Ktail : ℝ → ℂ := (Set.Ioi (1 : ℝ)).indicator (fun t : ℝ ↦ (t : ℂ) ^ ((p : ℂ) - 2))
  have hKloc_int : Integrable Kloc volume := by
    rw [integrable_indicator_iff measurableSet_Ioc]
    have hpow : IntegrableOn (fun t : ℝ ↦ t ^ (p - 1)) (Set.Ioc (0 : ℝ) 1) volume := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ (t : ℂ) ^ ((p : ℂ) - 1))
        (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
      (Complex.measurable_ofReal.pow_const ((p : ℂ) - 1)).aestronglyMeasurable
    refine hpow.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ht.1]
    simp
  have hKtail_int : Integrable Ktail volume := by
    rw [integrable_indicator_iff measurableSet_Ioi]
    have hpow : IntegrableOn (fun t : ℝ ↦ t ^ (p - 2)) (Set.Ioi (1 : ℝ)) volume :=
      (integrableOn_Ioi_rpow_iff zero_lt_one).mpr (by linarith)
    have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ (t : ℂ) ^ ((p : ℂ) - 2))
        (volume.restrict (Set.Ioi (1 : ℝ))) :=
      (Complex.measurable_ofReal.pow_const ((p : ℂ) - 2)).aestronglyMeasurable
    refine hpow.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht)]
    simp
  have hconv_loc : Integrable (Kloc ⋆[ContinuousLinearMap.mul ℂ ℂ] (ψm : ℝ → ℂ)) volume :=
    hKloc_int.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) ψm.integrable
  have hconv_tail : Integrable (Ktail ⋆[ContinuousLinearMap.mul ℂ ℂ] (ψm1 : ℝ → ℂ)) volume :=
    hKtail_int.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) ψm1.integrable
  have hloc_eq : (fun x : ℝ ↦ ∫ t in Set.Ioc (0 : ℝ) 1, (t : ℂ) ^ ((p : ℂ) - 1) * ψm (x - t)) =
      Kloc ⋆[ContinuousLinearMap.mul ℂ ℂ] (ψm : ℝ → ℂ) := by
    ext x
    simp only [convolution_def, ContinuousLinearMap.mul_apply', Kloc]
    rw [← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ Set.Ioc (0 : ℝ) 1 <;> simp [ht]
  have htail_eq : (fun x : ℝ ↦ ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ ((p : ℂ) - 2) * ψm1 (x - t)) =
      Ktail ⋆[ContinuousLinearMap.mul ℂ ℂ] (ψm1 : ℝ → ℂ) := by
    ext x
    simp only [convolution_def, ContinuousLinearMap.mul_apply', Ktail]
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ Set.Ioi (1 : ℝ) <;> simp [ht]
  have hsum_int :
      Integrable (fun x : ℝ ↦ (Complex.Gamma (p : ℂ))⁻¹ *
        ((Kloc ⋆[ContinuousLinearMap.mul ℂ ℂ] (ψm : ℝ → ℂ)) x +
          (ψm1 (x - 1) + ((p : ℂ) - 1) *
            (Ktail ⋆[ContinuousLinearMap.mul ℂ ℂ] (ψm1 : ℝ → ℂ)) x))) volume :=
    (hconv_loc.add ((ψm1.integrable.comp_sub_right 1).add
      (hconv_tail.const_mul ((p : ℂ) - 1)))).const_mul (Complex.Gamma (p : ℂ))⁻¹
  refine hsum_int.congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [hcap x, htail_ibp x, ← congrFun hloc_eq x, ← congrFun htail_eq x]

/-- Unconditional global $L^1(\mathbb{R})$ integrability of `rieszWeylDeriv` on any Schwartz
function $\varphi \in \mathcal{S}(\mathbb{R}, \mathbb{C})$ for $m - 1 < \alpha < m$
($m \ge 1$). -/
theorem integrable_rieszWeylDeriv {m : ℕ} {α : ℝ}
    (hm : 1 ≤ m) (hlo : (m : ℝ) - 1 < α) (hhi : α < (m : ℝ)) (φ : 𝓢(ℝ, ℂ)) :
    Integrable (rieszWeylDeriv m α (φ : ℝ → ℂ)) volume := by
  let φneg : 𝓢(ℝ, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (LinearIsometryEquiv.neg ℝ (E := ℝ)) φ
  have hφneg : (φneg : ℝ → ℂ) = fun y ↦ φ (-y) := rfl
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hcd_left : ContDiff ℝ m (weylComplexIntegral ((α : ℂ) - (m : ℂ)) (φ : ℝ → ℂ)) :=
    (contDiff_weylComplexIntegral_schwartz (by simp; linarith) φ).of_le
      (mod_cast (le_top : (m : ℕ∞) ≤ ⊤))
  have hcd_right :
      ContDiff ℝ m (weylComplexIntegral ((α : ℂ) - (m : ℂ)) (fun y ↦ φ (-y))) := by
    rw [← hφneg]
    exact (contDiff_weylComplexIntegral_schwartz (by simp; linarith) φneg).of_le
      (mod_cast (le_top : (m : ℕ∞) ≤ ⊤))
  have hint_left : Integrable (weylComplexDifferintegral (α : ℂ) (φ : ℝ → ℂ)) volume :=
    integrable_weylComplexDifferintegral hm hlo hhi φ
  have hint_right :
      Integrable (fun x : ℝ ↦ weylComplexDifferintegral (α : ℂ) (fun y ↦ φ (-y)) (-x))
        volume := by
    rw [← hφneg]
    exact (integrable_weylComplexDifferintegral hm hlo hhi φneg).comp_neg
  have hrepr : rieszWeylDeriv m α (φ : ℝ → ℂ) = fun x : ℝ ↦
      -(2 * Complex.cos (Real.pi * (α : ℂ) / 2))⁻¹ *
        (weylComplexDifferintegral (α : ℂ) (φ : ℝ → ℂ) x +
          weylComplexDifferintegral (α : ℂ) (fun y ↦ φ (-y)) (-x)) := by
    ext x
    exact rieszWeylDeriv_eq_weylComplexDifferintegral hm hlo hhi hcd_left.contDiffAt
      hcd_right.contDiffAt
  rw [hrepr]
  exact (hint_left.add hint_right).const_mul _

/-- Continuity of `rieszWeylDeriv` on any Schwartz function
$\varphi \in \mathcal{S}(\mathbb{R}, \mathbb{C})$ for $m - 1 < \alpha < m$ ($m \ge 1$). -/
theorem continuous_rieszWeylDeriv {m : ℕ} {α : ℝ}
    (hm : 1 ≤ m) (hlo : (m : ℝ) - 1 < α) (hhi : α < (m : ℝ)) (φ : 𝓢(ℝ, ℂ)) :
    Continuous (rieszWeylDeriv m α (φ : ℝ → ℂ)) := by
  let φneg : 𝓢(ℝ, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (LinearIsometryEquiv.neg ℝ (E := ℝ)) φ
  have hφneg : (φneg : ℝ → ℂ) = fun y ↦ φ (-y) := rfl
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hα0 : 0 ≤ (α : ℂ).re := by change 0 ≤ α; linarith
  have hfl : ⌊(α : ℂ).re⌋₊ + 1 = m := by
    have hfl' : ⌊α⌋₊ = m - 1 := by
      rw [Nat.floor_eq_iff (by linarith)]
      constructor
      · rw [Nat.cast_sub hm, Nat.cast_one]; exact hlo.le
      · rw [Nat.cast_sub hm, Nat.cast_one]; linarith
    change ⌊α⌋₊ + 1 = m
    omega
  have hcd_left : ContDiff ℝ (⊤ : ℕ∞) (weylComplexIntegral ((α : ℂ) - (m : ℂ)) (φ : ℝ → ℂ)) :=
    contDiff_weylComplexIntegral_schwartz (by simp; linarith) φ
  have hcd_right :
      ContDiff ℝ (⊤ : ℕ∞) (weylComplexIntegral ((α : ℂ) - (m : ℂ)) (fun y ↦ φ (-y))) := by
    rw [← hφneg]
    exact contDiff_weylComplexIntegral_schwartz (by simp; linarith) φneg
  have hrepr : rieszWeylDeriv m α (φ : ℝ → ℂ) = fun x : ℝ ↦
      -(2 * Complex.cos (Real.pi * (α : ℂ) / 2))⁻¹ *
        (iteratedDeriv m (weylComplexIntegral ((α : ℂ) - (m : ℂ)) (φ : ℝ → ℂ)) x +
          iteratedDeriv m (weylComplexIntegral ((α : ℂ) - (m : ℂ)) (fun y ↦ φ (-y))) (-x)) := by
    ext x
    rw [rieszWeylDeriv_eq_weylComplexDifferintegral hm hlo hhi
        (hcd_left.of_le (mod_cast (le_top : (m : ℕ∞) ≤ ⊤))).contDiffAt
        (hcd_right.of_le (mod_cast (le_top : (m : ℕ∞) ≤ ⊤))).contDiffAt,
      weylComplexDifferintegral_of_re_nonneg hα0,
      weylComplexDifferintegral_of_re_nonneg hα0, hfl]
  rw [hrepr]
  have hc1 : Continuous (iteratedDeriv m (weylComplexIntegral ((α : ℂ) - (m : ℂ)) (φ : ℝ → ℂ))) :=
    hcd_left.continuous_iteratedDeriv m (by simp)
  have hc2 : Continuous
      (iteratedDeriv m (weylComplexIntegral ((α : ℂ) - (m : ℂ)) (fun y ↦ φ (-y)))) :=
    hcd_right.continuous_iteratedDeriv m (by simp)
  exact continuous_const.mul (hc1.add (hc2.comp continuous_neg))

/-- Unconditional forward-phase ($e^{+i\gamma x}$) angular-frequency Fourier multiplier identity for
the two-sided Riesz Weyl derivative on every Schwartz function $\varphi \in \mathcal{S}(\mathbb{R},
\mathbb{C})$ and every $\gamma \in \mathbb{R}$ ($m - 1 < \alpha < m$, $m \ge 1$). -/
theorem angularFourierPos_rieszWeylDeriv_schwartz {m : ℕ} {α : ℝ}
    (hm : 1 ≤ m) (hlo : (m : ℝ) - 1 < α) (hhi : α < (m : ℝ)) (φ : 𝓢(ℝ, ℂ)) (γ : ℝ) :
    angularFourierPos (rieszWeylDeriv m α (φ : ℝ → ℂ)) γ =
      -((|γ| ^ α : ℝ) : ℂ) * angularFourierPos (φ : ℝ → ℂ) γ := by
  let φneg : 𝓢(ℝ, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (LinearIsometryEquiv.neg ℝ (E := ℝ)) φ
  have hφneg : (φneg : ℝ → ℂ) = fun y ↦ φ (-y) := rfl
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hcd_left : ContDiff ℝ m (weylComplexIntegral ((α : ℂ) - (m : ℂ)) (φ : ℝ → ℂ)) :=
    (contDiff_weylComplexIntegral_schwartz (by simp; linarith) φ).of_le
      (mod_cast (le_top : (m : ℕ∞) ≤ ⊤))
  have hcd_right :
      ContDiff ℝ m (weylComplexIntegral ((α : ℂ) - (m : ℂ)) (fun y ↦ φ (-y))) := by
    rw [← hφneg]
    exact (contDiff_weylComplexIntegral_schwartz (by simp; linarith) φneg).of_le
      (mod_cast (le_top : (m : ℕ∞) ≤ ⊤))
  refine angularFourierPos_rieszWeylDeriv_of_integrable hm hlo hhi φ.integrable hcd_left hcd_right
    (integrable_weylComplexDifferintegral hm hlo hhi φ) ?_ γ
  rw [← hφneg]
  exact integrable_weylComplexDifferintegral hm hlo hhi φneg

/-- Unconditional standard ($e^{-i\gamma x}$) angular-frequency Fourier multiplier identity for the
two-sided Riesz Weyl derivative on every Schwartz function $\varphi \in \mathcal{S}(\mathbb{R},
\mathbb{C})$ and every $\gamma \in \mathbb{R}$ ($m - 1 < \alpha < m$, $m \ge 1$). -/
theorem angularFourier_rieszWeylDeriv_schwartz {m : ℕ} {α : ℝ}
    (hm : 1 ≤ m) (hlo : (m : ℝ) - 1 < α) (hhi : α < (m : ℝ)) (φ : 𝓢(ℝ, ℂ)) (γ : ℝ) :
    angularFourier (rieszWeylDeriv m α (φ : ℝ → ℂ)) γ =
      -((|γ| ^ α : ℝ) : ℂ) * angularFourier (φ : ℝ → ℂ) γ := by
  have h := angularFourierPos_rieszWeylDeriv_schwartz hm hlo hhi φ (-γ)
  simpa only [angularFourierPos_eq_angularFourier_neg, neg_neg, abs_neg] using h

/-! ### General Fourier-Multiplier Riesz Operator across All Orders $\beta > 0$ -/

/-- General Fourier-multiplier Riesz derivative operator of real order $\beta$ on Schwartz functions
$\varphi \in \mathcal{S}(\mathbb{R}, \mathbb{C})$:
$$(\mathcal{D}_{|\cdot|}^\beta \varphi)(x) =
-\frac{1}{2\pi} \int_{-\infty}^\infty e^{i\gamma x} |\gamma|^\beta
\widehat{\varphi}(\gamma)\,\mathrm{d}\gamma.$$ -/
noncomputable def rieszFourierOp (β : ℝ) (φ : 𝓢(ℝ, ℂ)) (x : ℝ) : ℂ :=
  -(2 * Real.pi)⁻¹ *
    ∫ γ : ℝ, Complex.exp (Complex.I * (γ : ℂ) * (x : ℂ)) *
      ((|γ| ^ β : ℝ) : ℂ) * angularFourier (φ : ℝ → ℂ) γ

/-- Definitional unfolding of `rieszFourierOp`. -/
theorem rieszFourierOp_def (β : ℝ) (φ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    rieszFourierOp β φ x =
      -(2 * Real.pi)⁻¹ *
        ∫ γ : ℝ, Complex.exp (Complex.I * (γ : ℂ) * (x : ℂ)) *
          ((|γ| ^ β : ℝ) : ℂ) * angularFourier (φ : ℝ → ℂ) γ :=
  rfl

@[simp, grind =]
theorem rieszFourierOp_zero (β : ℝ) (x : ℝ) :
    rieszFourierOp β (0 : 𝓢(ℝ, ℂ)) x = 0 := by
  simp [rieszFourierOp_def, angularFourier_def]

@[simp]
theorem rieszFourierOp_smul (β : ℝ) (c : ℂ) (φ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    rieszFourierOp β (c • φ) x = c * rieszFourierOp β φ x := by
  rw [rieszFourierOp_def, rieszFourierOp_def]
  have hfour : ∀ γ : ℝ, angularFourier (⇑(c • φ)) γ = c * angularFourier (φ : ℝ → ℂ) γ :=
    fun γ ↦ by
      rw [angularFourier_def, angularFourier_def,
        show (fun y : ℝ ↦ Complex.exp (-(Complex.I * (γ : ℂ) * (y : ℂ))) * (c • φ) y) =
          fun y : ℝ ↦ c * (Complex.exp (-(Complex.I * (γ : ℂ) * (y : ℂ))) * φ y) by
            ext y; simp [smul_eq_mul]; ring,
        integral_const_mul]
  rw [show (fun γ : ℝ ↦ Complex.exp (Complex.I * (γ : ℂ) * (x : ℂ)) * ((|γ| ^ β : ℝ) : ℂ) *
        angularFourier (⇑(c • φ)) γ) =
      fun γ : ℝ ↦ c * (Complex.exp (Complex.I * (γ : ℂ) * (x : ℂ)) * ((|γ| ^ β : ℝ) : ℂ) *
        angularFourier (φ : ℝ → ℂ) γ) by ext γ; rw [hfour γ]; ring,
    integral_const_mul]
  ring

private lemma integrable_rpow_abs_mul_fourier {β : ℝ} (hβ : 0 ≤ β) (φ : 𝓢(ℝ, ℂ)) :
    Integrable (fun ξ : ℝ ↦ ((|ξ| ^ β : ℝ) : ℂ) * 𝓕 (φ : ℝ → ℂ) ξ) volume := by
  let k : ℕ := ⌈β⌉₊ + 2
  let ψhat : 𝓢(ℝ, ℂ) := 𝓕 φ
  let S : ℝ := 2 ^ k * ((Finset.Iic (k, 0)).sup fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) ψhat
  have hS_nn : 0 ≤ S := by positivity
  have hdom : Integrable (fun ξ : ℝ ↦ S * (1 + ‖ξ‖) ^ (-2 : ℝ)) volume :=
    (integrable_one_add_norm (by simp : (Module.finrank ℝ ℝ : ℝ) < 2)).const_mul S
  have hm : AEStronglyMeasurable (fun ξ : ℝ ↦ ((|ξ| ^ β : ℝ) : ℂ) * 𝓕 (φ : ℝ → ℂ) ξ) volume :=
    ((Complex.continuous_ofReal.comp (continuous_abs.rpow_const fun _ ↦ Or.inr hβ)).mul
      (ψhat.continuous.congr (fun ξ ↦ by rw [SchwartzMap.fourier_coe]))).aestronglyMeasurable
  refine hdom.mono' hm (Eventually.of_forall fun ξ ↦ ?_)
  have hpos : 0 < 1 + ‖ξ‖ := by positivity
  have hdec := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, 0))
    le_rfl le_rfl ψhat ξ
  simp only [norm_iteratedFDeriv_zero] at hdec
  rw [SchwartzMap.fourier_coe] at hdec
  have hk_ge : β ≤ (⌈β⌉₊ : ℝ) := Nat.le_ceil β
  have hpow_le : |ξ| ^ β ≤ (1 + ‖ξ‖) ^ ⌈β⌉₊ := by
    have h1 : |ξ| ≤ 1 + ‖ξ‖ := by rw [Real.norm_eq_abs]; linarith
    calc |ξ| ^ β ≤ (1 + ‖ξ‖) ^ β := Real.rpow_le_rpow (abs_nonneg ξ) h1 hβ
      _ ≤ (1 + ‖ξ‖) ^ (⌈β⌉₊ : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg ξ]) hk_ge
      _ = (1 + ‖ξ‖) ^ ⌈β⌉₊ := Real.rpow_natCast _ _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg ξ) _),
    Real.rpow_neg hpos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    ← div_eq_mul_inv, le_div_iff₀ (pow_pos hpos 2)]
  calc |ξ| ^ β * ‖𝓕 (φ : ℝ → ℂ) ξ‖ * (1 + ‖ξ‖) ^ 2
      ≤ (1 + ‖ξ‖) ^ ⌈β⌉₊ * ‖𝓕 (φ : ℝ → ℂ) ξ‖ * (1 + ‖ξ‖) ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)) (by positivity)
    _ = (1 + ‖ξ‖) ^ k * ‖𝓕 (φ : ℝ → ℂ) ξ‖ := by dsimp [k]; rw [pow_add]; ring
    _ ≤ S := hdec

private lemma integrable_rpow_abs_mul_angularFourier {β : ℝ} (hβ : 0 ≤ β) (φ : 𝓢(ℝ, ℂ)) :
    Integrable (fun γ : ℝ ↦ ((|γ| ^ β : ℝ) : ℂ) * angularFourier (φ : ℝ → ℂ) γ) volume := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have h1 := (integrable_rpow_abs_mul_fourier hβ φ).comp_mul_left' (inv_ne_zero hpi)
  have h2 := h1.const_mul (((2 * Real.pi) ^ β : ℝ) : ℂ)
  refine h2.congr (Eventually.of_forall fun γ ↦ ?_)
  dsimp only
  rw [angularFourier_eq_fourier, ← div_eq_inv_mul,
    show |γ| = (2 * Real.pi) * |γ / (2 * Real.pi)| by
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi), mul_div_cancel₀ _ hpi],
    Real.mul_rpow (by positivity) (abs_nonneg _)]
  push_cast
  ring

/-- Additivity of `rieszFourierOp` for $\beta \ge 0$. -/
theorem rieszFourierOp_add {β : ℝ} (hβ : 0 ≤ β) (φ ψ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    rieszFourierOp β (φ + ψ) x = rieszFourierOp β φ x + rieszFourierOp β ψ x := by
  have hint : ∀ f : 𝓢(ℝ, ℂ),
      Integrable (fun γ : ℝ ↦ Complex.exp (Complex.I * (γ : ℂ) * (x : ℂ)) *
        ((|γ| ^ β : ℝ) : ℂ) * angularFourier (f : ℝ → ℂ) γ) volume := fun f ↦ by
    have h1 : Integrable (fun γ : ℝ ↦ Complex.exp (Complex.I * (γ : ℂ) * (x : ℂ)) *
        (((|γ| ^ β : ℝ) : ℂ) * angularFourier (f : ℝ → ℂ) γ)) volume := by
      have hmeas : AEStronglyMeasurable (fun γ : ℝ ↦
          Complex.exp (Complex.I * (γ : ℂ) * (x : ℂ)) *
            (((|γ| ^ β : ℝ) : ℂ) * angularFourier (f : ℝ → ℂ) γ)) volume :=
        (Continuous.aestronglyMeasurable
          (by fun_prop : Continuous fun γ : ℝ ↦ Complex.exp (Complex.I * (γ : ℂ) * (x : ℂ)))).mul
          (integrable_rpow_abs_mul_angularFourier hβ f).aestronglyMeasurable
      refine (integrable_rpow_abs_mul_angularFourier hβ f).norm.mono' hmeas
        (Eventually.of_forall fun γ ↦ ?_)
      rw [norm_mul, show Complex.I * (γ : ℂ) * (x : ℂ) = ((γ * x : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact h1.congr (Eventually.of_forall fun γ ↦ by ring)
  have hfour : ∀ γ : ℝ,
      angularFourier (⇑(φ + ψ)) γ =
        angularFourier (φ : ℝ → ℂ) γ + angularFourier (ψ : ℝ → ℂ) γ := fun γ ↦ by
    rw [angularFourier_def, angularFourier_def, angularFourier_def,
      show (fun y : ℝ ↦ Complex.exp (-(Complex.I * (γ : ℂ) * (y : ℂ))) * (φ + ψ) y) =
        fun y : ℝ ↦ Complex.exp (-(Complex.I * (γ : ℂ) * (y : ℂ))) * φ y +
          Complex.exp (-(Complex.I * (γ : ℂ) * (y : ℂ))) * ψ y by
        ext y; simp [mul_add],
      integral_add]
    · have hmeas : AEStronglyMeasurable (fun y : ℝ ↦
          Complex.exp (-(Complex.I * (γ : ℂ) * (y : ℂ))) * φ y) volume :=
        (Continuous.aestronglyMeasurable
          (by fun_prop : Continuous fun y : ℝ ↦
            Complex.exp (-(Complex.I * (γ : ℂ) * (y : ℂ))))).mul
          φ.continuous.aestronglyMeasurable
      refine φ.integrable.norm.mono' hmeas (Eventually.of_forall fun y ↦ ?_)
      rw [norm_mul, show -(Complex.I * (γ : ℂ) * (y : ℂ)) = ((-(γ * y) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
    · have hmeas : AEStronglyMeasurable (fun y : ℝ ↦
          Complex.exp (-(Complex.I * (γ : ℂ) * (y : ℂ))) * ψ y) volume :=
        (Continuous.aestronglyMeasurable
          (by fun_prop : Continuous fun y : ℝ ↦
            Complex.exp (-(Complex.I * (γ : ℂ) * (y : ℂ))))).mul
          ψ.continuous.aestronglyMeasurable
      refine ψ.integrable.norm.mono' hmeas (Eventually.of_forall fun y ↦ ?_)
      rw [norm_mul, show -(Complex.I * (γ : ℂ) * (y : ℂ)) = ((-(γ * y) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [rieszFourierOp_def, rieszFourierOp_def, rieszFourierOp_def, ← mul_add, ← integral_add
    (hint φ) (hint ψ)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun γ ↦ ?_)
  dsimp only
  rw [hfour γ]
  ring

private lemma rieszFourierOp_eq_fourierInv_of_integrable {β : ℝ} (hβ : 0 ≤ β) {φ : 𝓢(ℝ, ℂ)}
    {g : ℝ → ℂ} (hg_cont : Continuous g) (hg_int : Integrable g volume)
    (hg_four : ∀ γ : ℝ, angularFourier g γ = -((|γ| ^ β : ℝ) : ℂ) * angularFourier (φ : ℝ → ℂ) γ)
    (x : ℝ) :
    rieszFourierOp β φ x = g x := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hFg_int : Integrable (𝓕 g) volume := by
    have heq : 𝓕 g = fun ξ : ℝ ↦
        -(((2 * Real.pi) ^ β : ℝ) : ℂ) * (((|ξ| ^ β : ℝ) : ℂ) * 𝓕 (φ : ℝ → ℂ) ξ) := by
      ext ξ
      have h0 := hg_four (2 * Real.pi * ξ)
      rw [angularFourier_eq_fourier, angularFourier_eq_fourier,
        mul_div_cancel_left₀ _ hpi.ne'] at h0
      rw [h0, abs_mul, abs_of_pos hpi, Real.mul_rpow hpi.le (abs_nonneg ξ)]
      push_cast; ring
    rw [heq]
    exact (integrable_rpow_abs_mul_fourier hβ φ).const_mul _
  have hinv : 𝓕⁻ (𝓕 g) x = g x := hg_int.fourierInv_fourier_eq hFg_int hg_cont.continuousAt
  rw [← hinv, Real.fourierInv_eq', rieszFourierOp_def]
  have hscale :
      (∫ γ : ℝ, Complex.exp (Complex.I * (γ : ℂ) * (x : ℂ)) * ((|γ| ^ β : ℝ) : ℂ) *
          angularFourier (φ : ℝ → ℂ) γ) =
        -(2 * (Real.pi : ℂ)) * ∫ ξ : ℝ,
          Complex.exp ((2 * (Real.pi : ℂ) * (inner ℝ ξ x : ℂ)) * Complex.I) • 𝓕 g ξ := by
    have heq : (fun γ : ℝ ↦ Complex.exp (Complex.I * (γ : ℂ) * (x : ℂ)) *
          ((|γ| ^ β : ℝ) : ℂ) * angularFourier (φ : ℝ → ℂ) γ) =
        fun γ : ℝ ↦ -(Complex.exp ((2 * (Real.pi : ℂ) *
            (inner ℝ (γ / (2 * Real.pi)) x : ℂ)) * Complex.I) • 𝓕 g (γ / (2 * Real.pi))) := by
      ext γ
      rw [← angularFourier_eq_fourier, hg_four γ, smul_eq_mul]
      simp only [RCLike.inner_apply, conj_trivial]
      push_cast
      have hpic : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast hpi.ne'
      have hexp : Complex.I * (γ : ℂ) * (x : ℂ) =
          (2 * (Real.pi : ℂ) * ((γ : ℂ) / (2 * (Real.pi : ℂ)) * (x : ℂ))) * Complex.I := by
        field_simp [hpic]
      rw [hexp]
      ring_nf
    rw [heq, integral_neg, Measure.integral_comp_div
        (fun ξ : ℝ ↦
          Complex.exp ((2 * (Real.pi : ℂ) * (inner ℝ ξ x : ℂ)) * Complex.I) • 𝓕 g ξ)
        (2 * Real.pi),
      abs_of_pos hpi, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  rw [hscale]
  have hpic : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast hpi.ne'
  have heq_int :
      (∫ ξ : ℝ, Complex.exp ((2 * (Real.pi : ℂ) * (inner ℝ ξ x : ℂ)) * Complex.I) • 𝓕 g ξ) =
        ∫ v : ℝ, Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (inner ℝ v x : ℂ))) • 𝓕 g v := by
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    dsimp only
    congr 2; ring
  push_cast
  rw [heq_int]
  have hnorm_simp :
      -(2 * (Real.pi : ℂ))⁻¹ * (-(2 * (Real.pi : ℂ)) *
        ∫ v : ℝ, Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (inner ℝ v x : ℂ))) • 𝓕 g v) =
      ∫ v : ℝ, Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (inner ℝ v x : ℂ))) • 𝓕 g v := by
    field_simp [hpic]
  rw [hnorm_simp]

/-- Equivalence between the Fourier-multiplier Riesz operator `rieszFourierOp` and the explicit
two-sided Weyl representation `rieszWeylDeriv` on Schwartz functions for non-integer orders
$m - 1 < \beta < m$ ($m \ge 1$). -/
theorem rieszFourierOp_eq_rieszWeylDeriv {m : ℕ} {β : ℝ}
    (hm : 1 ≤ m) (hlo : (m : ℝ) - 1 < β) (hhi : β < (m : ℝ)) (φ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    rieszFourierOp β φ x = rieszWeylDeriv m β (φ : ℝ → ℂ) x := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  exact rieszFourierOp_eq_fourierInv_of_integrable (by linarith)
    (continuous_rieszWeylDeriv hm hlo hhi φ)
    (integrable_rieszWeylDeriv hm hlo hhi φ)
    (angularFourier_rieszWeylDeriv_schwartz hm hlo hhi φ) x

/-- Even-integer specialization of `rieszFourierOp`: for every $n \in \mathbb{N}$,
$\varphi \in \mathcal{S}(\mathbb{R}, \mathbb{C})$, and $x \in \mathbb{R}$,
$$(\mathcal{D}_{|\cdot|}^{2n} \varphi)(x) = (-1)^{n+1}
\frac{\mathrm{d}^{2n}\varphi}{\mathrm{d}x^{2n}}(x).$$ -/
theorem rieszFourierOp_two_mul_natCast (n : ℕ) (φ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    rieszFourierOp (2 * (n : ℝ)) φ x =
      (-1 : ℂ) ^ (n + 1) * iteratedDeriv (2 * n) (φ : ℝ → ℂ) x := by
  let g : ℝ → ℂ := fun y ↦ (-1 : ℂ) ^ (n + 1) * iteratedDeriv (2 * n) (φ : ℝ → ℂ) y
  have hg_cont : Continuous g := by
    have hc : Continuous (iteratedDeriv (2 * n) (φ : ℝ → ℂ)) :=
      (φ.smooth ⊤).continuous_iteratedDeriv (2 * n) (WithTop.coe_le_coe.mpr le_top)
    exact continuous_const.mul hc
  have hg_int : Integrable g volume := by
    let ψ2n : 𝓢(ℝ, ℂ) := (SchwartzMap.derivCLM ℂ ℂ)^[2 * n] φ
    have hψ : (ψ2n : ℝ → ℂ) = iteratedDeriv (2 * n) (φ : ℝ → ℂ) :=
      funext (derivCLM_iterate_apply (2 * n) φ)
    have hg_eq : g = fun y ↦ (-1 : ℂ) ^ (n + 1) * ψ2n y := by ext y; dsimp [g]; rw [hψ]
    rw [hg_eq]
    exact ψ2n.integrable.const_mul _
  have hg_four : ∀ γ : ℝ,
      angularFourier g γ = -((|γ| ^ (2 * (n : ℝ)) : ℝ) : ℂ) * angularFourier (φ : ℝ → ℂ) γ := by
    intro γ
    have hiter_int : ∀ (k : ℕ), (k : ℕ∞) ≤ (⊤ : ℕ∞) →
        Integrable (iteratedDeriv k (φ : ℝ → ℂ)) volume := by
      intro k _
      let ψk : 𝓢(ℝ, ℂ) := (SchwartzMap.derivCLM ℂ ℂ)^[k] φ
      have hψ : (ψk : ℝ → ℂ) = iteratedDeriv k (φ : ℝ → ℂ) :=
        funext (derivCLM_iterate_apply k φ)
      rw [← hψ]
      exact ψk.integrable
    have hfour_iter := congrFun (Real.fourier_iteratedDeriv (f := (φ : ℝ → ℂ))
      (N := (⊤ : ℕ∞)) (n := 2 * n) (φ.smooth ⊤) hiter_int le_top) (γ / (2 * Real.pi))
    have hF_g : 𝓕 g (γ / (2 * Real.pi)) =
        (-1 : ℂ) ^ (n + 1) * 𝓕 (iteratedDeriv (2 * n) (φ : ℝ → ℂ)) (γ / (2 * Real.pi)) := by
      rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
        ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      simp only [g, smul_eq_mul]
      ring
    rw [angularFourier_eq_fourier, angularFourier_eq_fourier, hF_g, hfour_iter, smul_eq_mul]
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    have hpow_I : (Complex.I * (γ : ℂ)) ^ (2 * n) = (-1 : ℂ) ^ n * (γ : ℂ) ^ (2 * n) := by
      rw [mul_pow, pow_mul, Complex.I_sq, pow_mul]
    have h_abs : ((|γ| ^ (2 * (n : ℝ)) : ℝ) : ℂ) = (γ : ℂ) ^ (2 * n) := by
      rw [show 2 * (n : ℝ) = ((2 * n : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
        pow_mul, sq_abs, ← pow_mul, Complex.ofReal_pow]
    rw [show (2 : ℂ) * (Real.pi : ℂ) * Complex.I * ((γ / (2 * Real.pi) : ℝ) : ℂ) =
        Complex.I * (γ : ℂ) by push_cast; field_simp [hpi],
      hpow_I, h_abs, pow_succ (-1 : ℂ) n]
    have hsq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by rw [← mul_pow]; norm_num
    linear_combination (-(γ : ℂ) ^ (2 * n) * 𝓕 (φ : ℝ → ℂ) (γ / (2 * Real.pi))) * hsq
  exact rieszFourierOp_eq_fourierInv_of_integrable (by positivity) hg_cont hg_int hg_four x

/-- Non-vacuity benchmark for `rieszFourierOp`: for every order $\beta > 0$, there exists a
Schwartz function $\varphi \in \mathcal{S}(\mathbb{R}, \mathbb{C})$ (namely the standard
Gaussian $\varphi(x) = e^{-x^2}$) with $(\mathcal{D}_{|\cdot|}^\beta \varphi)(0) \ne 0$. -/
theorem exists_rieszFourierOp_apply_zero_ne_zero {β : ℝ} (hβ : 0 < β) :
    ∃ φ : 𝓢(ℝ, ℂ), rieszFourierOp β φ 0 ≠ 0 := by
  let φ : 𝓢(ℝ, ℂ) := SchwartzMap.gaussian (V := ℝ) (b := 1) (by simp)
  refine ⟨φ, ?_⟩
  have hfour : ∀ γ : ℝ, angularFourier (φ : ℝ → ℂ) γ =
      (Real.pi : ℂ) ^ (1 / 2 : ℂ) * Complex.exp (-((γ : ℂ) ^ 2) / 4) := fun γ ↦ by
    rw [angularFourier_def]
    have heq : (fun x : ℝ ↦ Complex.exp (-(Complex.I * (γ : ℂ) * (x : ℂ))) * φ x) =
        fun x : ℝ ↦ Complex.exp (Complex.I * (-γ : ℂ) * (x : ℂ)) *
          Complex.exp (-(1 : ℂ) * (x : ℂ) ^ 2) := by
      ext x
      rw [SchwartzMap.gaussian_apply (b := (1 : ℂ)) (by simp)]
      simp only [Real.norm_eq_abs]
      rw [← Complex.ofReal_pow, sq_abs, Complex.ofReal_pow]
      congr 2; ring
    rw [heq, fourierIntegral_gaussian (b := (1 : ℂ)) (by simp) (-γ)]
    simp
  let h : ℝ → ℝ := fun γ ↦
    |γ| ^ β * (Real.pi ^ (1 / 2 : ℝ) * Real.exp (-(γ ^ 2) / 4))
  have hh_eq : ∀ γ : ℝ,
      Complex.exp (Complex.I * (γ : ℂ) * ((0 : ℝ) : ℂ)) * ((|γ| ^ β : ℝ) : ℂ) *
          angularFourier (φ : ℝ → ℂ) γ = (h γ : ℂ) := fun γ ↦ by
    rw [hfour γ, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
    dsimp [h]
    push_cast
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow Real.pi_pos.le]
  have hh_int : Integrable h volume := by
    have hc : Integrable (fun γ : ℝ ↦ (h γ : ℂ)) volume := by
      refine (integrable_rpow_abs_mul_angularFourier hβ.le φ).congr
        (Eventually.of_forall fun γ ↦ ?_)
      have h0 := hh_eq γ
      rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at h0
      exact h0
    exact (Complex.reCLM.integrable_comp hc).congr (Eventually.of_forall fun γ ↦ by simp)
  have hh_cont : Continuous h :=
    (continuous_abs.rpow_const fun _ ↦ Or.inr hβ.le).mul
      (continuous_const.mul (Real.continuous_exp.comp ((continuous_id.pow 2).neg.div_const 4)))
  have hh_nn : 0 ≤ h := fun γ ↦ by
    dsimp [h]; positivity
  have hh_pos : 0 < ∫ γ : ℝ, h γ :=
    integral_pos_of_integrable_nonneg_ne_zero hh_cont hh_int hh_nn (x := 1) (by
      dsimp [h]; positivity)
  rw [rieszFourierOp_def]
  have hint_c :
      (∫ γ : ℝ, Complex.exp (Complex.I * (γ : ℂ) * ((0 : ℝ) : ℂ)) * ((|γ| ^ β : ℝ) : ℂ) *
          angularFourier (φ : ℝ → ℂ) γ) = ((∫ γ : ℝ, h γ : ℝ) : ℂ) := by
    rw [integral_congr_ae (Eventually.of_forall hh_eq), _root_.integral_complex_ofReal]
  rw [hint_c]
  push_cast
  have hpi_ne_c : -(2 * (Real.pi : ℂ))⁻¹ ≠ 0 := by
    have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    exact neg_ne_zero.mpr (inv_ne_zero h2pi)
  exact mul_ne_zero hpi_ne_c (Complex.ofReal_ne_zero.mpr hh_pos.ne')

end Papers.arxiv_2212_06913
