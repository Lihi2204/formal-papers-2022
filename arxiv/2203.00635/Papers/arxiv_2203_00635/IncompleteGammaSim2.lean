module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Grabchak, Piergiacomo Sabino,
   "Efficient Simulation of $p$-Tempered $\alpha$-Stable OU Processes", arXiv:2203.00635,
   https://arxiv.org/abs/2203.00635. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00635.IncompleteGammaSim

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import TauCeti.Probability.Cdf
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Density

/-!
# Simulation Algorithms for Incomplete Gamma (`IGa`) and Its Mixing Laws (Part 2)

Formalization under standard Lean axioms of the second half of Section 2.1 (L261–310) of
`arXiv:2203.00635v1`:
1. Integer-$\gamma$ expansion (6) (`eq:mix:ig`), closed-form CDF (7) (`eq: cdf IGa`),
   monotonicity/continuity/quantile inverse `igaMixInvCDF`, inverse-transform Algorithm `M2`,
   and reduction to Algorithm `M0` when $\gamma = 1$.
2. Bignami–de Matteis decomposition: auxiliary coefficients $H^*_{k,\beta,\gamma,\eta}$, envelope
   constant $V_2^* \ge 1$, mixture PMF $p_{\beta,\gamma,\eta}$, mixture density
   $\tilde{m}_{\beta,\gamma,1,\eta}$, Algorithm `BD`, acceptance ratio $\varphi_2^*$, rejection
   sampling Algorithm `M3` ($\gamma \ge 2$), acceptance probability $1/V_2^*$, and small-$\eta$
   limit $1/V_2^* \to 0$.

## Source correspondence

- `Grabchak_Sabino_PTSOUPTSArxiv.tex` (`arXiv:2203.00635v1`), §2.1 (,
  , , L261–310).

## Formalization Notes

- Minor typographical slip in (6) (L263 of `arXiv:2203.00635v1`): writes $1 < y < \eta$ in the
  domain side-condition for the density $m_{\beta,\gamma,1,\eta}(\theta)$; formalized faithfully
  with $1 < \theta < \eta$ (`igaMixPDF_nat_eq`).
- Minor typographical slip in Algorithm `BD` PMF normalization denominator (L287 of
  `arXiv:2203.00635v1`): writes $H^*_{2k,\beta,\gamma,1,\eta}$ with an extra $1$ subscript for
  $H^*_{2k,\beta,\gamma,\eta}$ defined in L291.
- Typographical/index error in the PMF summation check (L293 of `arXiv:2203.00635v1`): writes
  $\sum_{k=1}^{\lfloor (\gamma-1)/2 \rfloor} p_{\beta,\gamma,\eta}(k) = 1$, starting at $k = 1$
  instead of $k = 0$ (which omits the strictly positive $k = 0$ term and vanishes for
  $\gamma \in \{1, 2\}$; proved in `sum_Icc_one_igaBignamiPMF_lt_one` alongside the valid
  0-indexed identity `sum_igaBignamiPMF_eq_one`).
- Minor typographical slip in $\varphi_2^*$ (L301 of `arXiv:2203.00635v1`): writes $\varphi_2^*(y)$
  on the left-hand side with variable $\theta$ on the right-hand side.
-/

public section
noncomputable section

namespace Papers.arxiv_2203_00635

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real Topology

private theorem integrable_finset_sum' {ι : Type*} (s : Finset ι) {μ : Measure ℝ}
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem integral_finset_sum' {ι : Type*} (s : Finset ι) {μ : Measure ℝ}
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem lintegral_finset_sum' {ι : Type*} (s : Finset ι) {μ : Measure ℝ}
    {f : ι → ℝ → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [lintegral_add_left (hf a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-! ### Section 1: Integer-$\gamma$ Expansion (6), Closed-Form CDF (7), and Algorithm `M2` -/

/-- Binomial expansion (6) (`eq:mix:ig`) of `igaMixPDF β γ 1 η θ` on $(1, \eta)$ for integer
$\gamma \ge 1$. -/
theorem igaMixPDF_nat_eq {β : ℝ} {γ : ℕ} (hγ : 1 ≤ γ) {η θ : ℝ} (hη : 1 < η)
    (hβ : β < (γ : ℝ)) (hθ : θ ∈ Ioo 1 η) :
    igaMixPDF β (γ : ℝ) 1 η θ =
      (igaConstKStar β (γ : ℝ) 1 η)⁻¹ *
        ∑ k ∈ Finset.range γ,
          (Nat.choose (γ - 1) k : ℝ) * (-1 : ℝ) ^ k * θ ^ (-1 - (k : ℝ) + β) := by
  have hγ_pos : (0 : ℝ) < (γ : ℝ) := Nat.cast_pos.mpr hγ
  have hθ0 : 0 < θ := zero_lt_one.trans hθ.1
  have hγ1 : ((γ : ℝ) - 1) = ((γ - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hγ, Nat.cast_one]
  rw [igaMixPDF_apply, ite_eq_left_iff.mpr fun hn ↦ (hn ⟨hγ_pos, one_pos, hη,
      by simpa using hβ, hθ.1, by simpa using hθ.2⟩).elim,
    one_div, Real.rpow_one, mul_assoc,
    hγ1, Real.rpow_natCast, sub_eq_add_neg θ 1, add_pow, Finset.sum_mul,
    Nat.sub_add_cancel hγ]
  congr 1
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have hk_le : k ≤ γ - 1 := Nat.le_sub_one_of_lt hk
  rw [Nat.choose_symm hk_le, Nat.sub_sub_self hk_le, ← Real.rpow_natCast θ (γ - 1 - k)]
  have hexp : ((γ - 1 - k : ℕ) : ℝ) + (1 + β - 1 * (γ : ℝ) - 1) = -1 - (k : ℝ) + β := by
    rw [Nat.cast_sub hk_le, Nat.cast_sub hγ, Nat.cast_one]; ring
  calc θ ^ ((γ - 1 - k : ℕ) : ℝ) * (-1 : ℝ) ^ k * (Nat.choose (γ - 1) k : ℝ) *
        θ ^ (1 + β - 1 * (γ : ℝ) - 1)
      = (Nat.choose (γ - 1) k : ℝ) * (-1 : ℝ) ^ k *
          (θ ^ ((γ - 1 - k : ℕ) : ℝ) * θ ^ (1 + β - 1 * (γ : ℝ) - 1)) := by ring
    _ = (Nat.choose (γ - 1) k : ℝ) * (-1 : ℝ) ^ k * θ ^ (-1 - (k : ℝ) + β) := by
          rw [← Real.rpow_add hθ0, hexp]

/-- Closed-form cumulative distribution function $M_{\beta,\gamma,p,\eta}(y)$ (7) (`eq: cdf IGa`)
for integer $\gamma \ge 1$ (clamped by $0$ for $y \le 1$ and $1$ for $\eta^{1/p} \le y$, with
removable singularity at $k = \beta / p$ resolved by `rpowQuot`). -/
def igaMixCDF (β : ℝ) (γ : ℕ) (p η y : ℝ) : ℝ :=
  if y ≤ 1 then 0
  else if η ^ (1 / p) ≤ y then 1
  else (igaConstKStar (β / p) (γ : ℝ) 1 η)⁻¹ *
    ∑ k ∈ Finset.range γ,
      (Nat.choose (γ - 1) k : ℝ) * (-1 : ℝ) ^ k * rpowQuot (y ^ p) (β / p - k)

theorem igaMixCDF_def (β : ℝ) (γ : ℕ) (p η : ℝ) :
    igaMixCDF β γ p η = fun y ↦
      if y ≤ 1 then 0
      else if η ^ (1 / p) ≤ y then 1
      else (igaConstKStar (β / p) (γ : ℝ) 1 η)⁻¹ *
        ∑ k ∈ Finset.range γ,
          (Nat.choose (γ - 1) k : ℝ) * (-1 : ℝ) ^ k * rpowQuot (y ^ p) (β / p - k) := by rfl

@[simp, grind =]
theorem igaMixCDF_apply (β : ℝ) (γ : ℕ) (p η y : ℝ) :
    igaMixCDF β γ p η y =
      if y ≤ 1 then 0
      else if η ^ (1 / p) ≤ y then 1
      else (igaConstKStar (β / p) (γ : ℝ) 1 η)⁻¹ *
        ∑ k ∈ Finset.range γ,
          (Nat.choose (γ - 1) k : ℝ) * (-1 : ℝ) ^ k * rpowQuot (y ^ p) (β / p - k) := by rfl

/-- Evaluation of `igaMixCDF β γ 1 η y` for $y \in (1, \eta)$. -/
theorem igaMixCDF_one_of_mem_Ioo {β : ℝ} {γ : ℕ} {η y : ℝ} (hy : y ∈ Ioo 1 η) :
    igaMixCDF β γ 1 η y =
      (igaConstKStar β (γ : ℝ) 1 η)⁻¹ *
        ∑ k ∈ Finset.range γ,
          (Nat.choose (γ - 1) k : ℝ) * (-1 : ℝ) ^ k * rpowQuot y (β - k) := by
  rw [igaMixCDF_apply, ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hy.1 h).elim,
    ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hy.2 (by simpa using h)).elim,
    div_one, Real.rpow_one]

/-- Set integral of `igaMixPDF β γ 1 η` over $(1, y)$ for $1 < y \le \eta$ equals
`igaMixCDF β γ 1 η y`. -/
theorem setIntegral_igaMixPDF_Ioo_eq_igaMixCDF {β : ℝ} {γ : ℕ} (hγ : 1 ≤ γ) {η y : ℝ}
    (hη : 1 < η) (hβ : β < (γ : ℝ)) (hy1 : 1 < y) (hyη : y ≤ η) :
    ∫ θ in Ioo 1 y, igaMixPDF β (γ : ℝ) 1 η θ = igaMixCDF β γ 1 η y := by
  have hγ_pos : (0 : ℝ) < (γ : ℝ) := Nat.cast_pos.mpr hγ
  have hcongr : ∀ θ ∈ Ioo 1 y, igaMixPDF β (γ : ℝ) 1 η θ =
      (igaConstKStar β (γ : ℝ) 1 η)⁻¹ *
        ∑ k ∈ Finset.range γ,
          (Nat.choose (γ - 1) k : ℝ) * (-1 : ℝ) ^ k * θ ^ (-1 - (k : ℝ) + β) :=
    fun θ hθ ↦ igaMixPDF_nat_eq hγ hη hβ ⟨hθ.1, hθ.2.trans_le hyη⟩
  have hint_term : ∀ k ∈ Finset.range γ,
      IntegrableOn (fun θ : ℝ ↦ (Nat.choose (γ - 1) k : ℝ) * (-1 : ℝ) ^ k * θ ^ (-1 - (k : ℝ) + β))
        (Ioo 1 y) := by
    intro k _
    have hpow : IntegrableOn (fun θ : ℝ ↦ θ ^ (-1 - (k : ℝ) + β)) (Ioo 1 y) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hy1.le]
      apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hy1.le]
      exact ContinuousOn.rpow_const continuousOn_id fun θ hθ ↦
        Or.inl (lt_of_lt_of_le zero_lt_one hθ.1).ne'
    exact hpow.const_mul _
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul,
    integral_finset_sum' (Finset.range γ) hint_term]
  have hsum_eq : (∑ k ∈ Finset.range γ,
      ∫ θ in Ioo 1 y, (Nat.choose (γ - 1) k : ℝ) * (-1 : ℝ) ^ k * θ ^ (-1 - (k : ℝ) + β)) =
      ∑ k ∈ Finset.range γ,
        (Nat.choose (γ - 1) k : ℝ) * (-1 : ℝ) ^ k * rpowQuot y (β - k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, setIntegral_rpow_Ioo_one hy1 (-1 - (k : ℝ) + β)]
    congr 2; ring
  rw [hsum_eq]
  rcases lt_or_eq_of_le hyη with hy_lt | rfl
  · rw [igaMixCDF_one_of_mem_Ioo ⟨hy1, hy_lt⟩]
  · rw [igaMixCDF_apply, ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hy1 h).elim,
      ite_eq_left_iff.mpr fun h ↦ (h (by simp)).elim]
    have hfull : ∫ θ in Ioo 1 y, igaMixPDF β (γ : ℝ) 1 y θ = 1 := by
      rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun θ hθ ↦ by
          rw [igaMixPDF_apply, ite_eq_right_iff]; rintro ⟨_, _, _, _, h1, h2⟩
          exact (hθ ⟨h1, by simpa using h2⟩).elim]
      exact integral_igaMixPDF_eq_one hγ_pos one_pos hy1 (by simpa using hβ)
    rw [← hsum_eq, ← integral_finset_sum' (Finset.range γ) hint_term,
      ← integral_const_mul, ← setIntegral_congr_fun measurableSet_Ioo hcongr, hfull]

/-- Pointwise equality `igaMixCDF β γ p η y = cdf (igaMixMeasure β γ p η) y` for all
$y \in \mathbb{R}$, integer $\gamma \ge 1$, $p > 0$, $\eta > 1$, and $\beta < p\gamma$. -/
theorem igaMixCDF_eq_cdf {β : ℝ} {γ : ℕ} (hγ : 1 ≤ γ) {p η : ℝ} (hp : 0 < p) (hη : 1 < η)
    (hβ : β < p * (γ : ℝ)) (y : ℝ) :
    igaMixCDF β γ p η y = ProbabilityTheory.cdf (igaMixMeasure β (γ : ℝ) p η) y := by
  have hγ_pos : (0 : ℝ) < (γ : ℝ) := Nat.cast_pos.mpr hγ
  have hβp : β / p < (γ : ℝ) := (div_lt_iff₀ hp).mpr (by linarith)
  have _ : IsProbabilityMeasure (igaMixMeasure β (γ : ℝ) p η) :=
    isProbabilityMeasure_igaMixMeasure hγ_pos hp hη hβ
  have hint := TauCeti.Probability.integrable_of_eq_withDensity
    (igaMixMeasure_def β (γ : ℝ) p η) (measurable_igaMixPDF β (γ : ℝ) p η).aemeasurable
    (ae_of_all _ (igaMixPDF_nonneg β (γ : ℝ) p η))
  rw [cdf_eq_real, igaMixMeasure_def, TauCeti.Probability.measureReal_withDensity_ofReal
    (ae_of_all _ (igaMixPDF_nonneg β (γ : ℝ) p η)) measurableSet_Iic
    hint.integrableOn.aemeasurable]
  rcases le_or_gt y 1 with hy1 | hy1
  · rw [igaMixCDF_apply, ite_eq_left_iff.mpr fun h ↦ (h hy1).elim]
    symm
    exact setIntegral_eq_zero_of_forall_eq_zero fun θ hθ ↦ by
      rw [igaMixPDF_apply, ite_eq_right_iff]; rintro ⟨_, _, _, _, h1, _⟩
      linarith [mem_Iic.mp hθ]
  · have hcut_y : ∫ θ in Iic y, igaMixPDF β (γ : ℝ) p η θ =
        ∫ θ in Ioo 1 y, igaMixPDF β (γ : ℝ) p η θ := by
      rw [← Iic_union_Ioc_eq_Iic hy1.le,
        setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
          hint.integrableOn hint.integrableOn,
        setIntegral_eq_zero_of_forall_eq_zero fun θ hθ ↦ by
          rw [igaMixPDF_apply, ite_eq_right_iff]; rintro ⟨_, _, _, _, h1, _⟩
          linarith [mem_Iic.mp hθ],
        zero_add, integral_Ioc_eq_integral_Ioo]
    rw [hcut_y]
    have hmap : ∫ θ in Ioo 1 y, igaMixPDF β (γ : ℝ) p η θ =
        ∫ z in Ioo 1 (y ^ p), igaMixPDF (β / p) (γ : ℝ) 1 η z := by
      have hmeas_rpow : Measurable fun z : ℝ ↦ z ^ (1 / p) := by fun_prop
      have _ : IsProbabilityMeasure (igaMixMeasure (β / p) (γ : ℝ) 1 η) :=
        isProbabilityMeasure_igaMixMeasure hγ_pos one_pos hη (by simpa using hβp)
      have hint1 := TauCeti.Probability.integrable_of_eq_withDensity
        (igaMixMeasure_def (β / p) (γ : ℝ) 1 η)
        (measurable_igaMixPDF (β / p) (γ : ℝ) 1 η).aemeasurable
        (ae_of_all _ (igaMixPDF_nonneg (β / p) (γ : ℝ) 1 η))
      have hnull : (igaMixMeasure (β / p) (γ : ℝ) 1 η) (Iic 0) = 0 := by
        rw [igaMixMeasure_def, withDensity_apply _ measurableSet_Iic]
        refine (setLIntegral_eq_zero_iff measurableSet_Iic
          (ENNReal.measurable_ofReal.comp (measurable_igaMixPDF _ _ _ _))).mpr
          (ae_of_all _ fun z hz ↦ ?_)
        dsimp only [Function.comp_def]
        rw [igaMixPDF_apply, ite_eq_right_iff.mpr fun h ↦ by linarith [mem_Iic.mp hz, h.2.2.2.2.1],
          ENNReal.ofReal_zero]
      have hae_pos : ∀ᵐ z ∂igaMixMeasure (β / p) (γ : ℝ) 1 η, 0 < z := by
        rw [ae_iff]
        convert hnull using 2
        ext z
        simp [not_lt]
      have hae_pre : ((fun z : ℝ ↦ z ^ (1 / p)) ⁻¹' Ioo 1 y : Set ℝ) =ᵐ[
          igaMixMeasure (β / p) (γ : ℝ) 1 η] Ioo 1 (y ^ p) := by
        filter_upwards [hae_pos] with z hz0
        simp only [mem_preimage, mem_Ioo]
        refine ⟨?_, ?_⟩
        · rintro ⟨h1, h2⟩
          exact ⟨(by simpa using Real.rpow_lt_rpow zero_le_one h1 hp :
              (1 : ℝ) < (z ^ (1 / p)) ^ p).trans_eq
              (by rw [← Real.rpow_mul hz0.le, one_div_mul_cancel hp.ne', Real.rpow_one]),
            (by rw [← Real.rpow_mul hz0.le, one_div_mul_cancel hp.ne', Real.rpow_one] :
              z = (z ^ (1 / p)) ^ p).trans_lt
              (Real.rpow_lt_rpow (Real.rpow_nonneg hz0.le _) h2 hp)⟩
        · rintro ⟨h1, h2⟩
          exact ⟨by simpa using Real.rpow_lt_rpow zero_le_one h1 (one_div_pos.mpr hp),
            (Real.rpow_lt_rpow (zero_lt_one.trans h1).le h2 (one_div_pos.mpr hp)).trans_eq
              (by rw [← Real.rpow_mul (zero_lt_one.trans hy1).le, mul_one_div_cancel hp.ne',
                Real.rpow_one])⟩
      have hmeas_eq : (igaMixMeasure β (γ : ℝ) p η).real (Ioo 1 y) =
          (igaMixMeasure (β / p) (γ : ℝ) 1 η).real (Ioo 1 (y ^ p)) := by
        rw [← igaMixMeasure_map_rpow hγ_pos hp hη hβ,
          map_measureReal_apply hmeas_rpow measurableSet_Ioo,
          Measure.real, Measure.real, measure_congr hae_pre]
      rwa [igaMixMeasure_def, TauCeti.Probability.measureReal_withDensity_ofReal
          (ae_of_all _ (igaMixPDF_nonneg β (γ : ℝ) p η)) measurableSet_Ioo
          hint.integrableOn.aemeasurable,
        igaMixMeasure_def, TauCeti.Probability.measureReal_withDensity_ofReal
          (ae_of_all _ (igaMixPDF_nonneg (β / p) (γ : ℝ) 1 η)) measurableSet_Ioo
          hint1.integrableOn.aemeasurable] at hmeas_eq
    have hyp1 : 1 < y ^ p := by simpa using Real.rpow_lt_rpow zero_le_one hy1 hp
    rcases le_or_gt (η ^ (1 / p)) y with hyη | hyη
    · have hyp_ge : η ≤ y ^ p := by
        calc η = (η ^ (1 / p)) ^ p := by
              rw [← Real.rpow_mul (zero_lt_one.trans hη).le, one_div_mul_cancel hp.ne',
                Real.rpow_one]
          _ ≤ y ^ p := Real.rpow_le_rpow
              (Real.rpow_nonneg (zero_lt_one.trans hη).le _) hyη hp.le
      have hcut_η : ∫ z in Ioo 1 (y ^ p), igaMixPDF (β / p) (γ : ℝ) 1 η z =
          ∫ z in Ioo 1 η, igaMixPDF (β / p) (γ : ℝ) 1 η z := by
        rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        by_cases hz1 : 1 < z
        · by_cases hzη : z < η
          · simp [indicator, hz1, hzη, hzη.trans_le hyp_ge]
          · have hzero : igaMixPDF (β / p) (γ : ℝ) 1 η z = 0 := by
              rw [igaMixPDF_apply, ite_eq_right_iff]; rintro ⟨_, _, _, _, _, h2⟩
              exact (hzη (by simpa using h2)).elim
            by_cases hzy : z < y ^ p <;> simp [indicator, hz1, hzη, hzy]
        · simp [indicator, hz1]
      have hcdf_y : igaMixCDF β γ p η y = 1 := by
        rw [igaMixCDF_apply, ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hy1 h).elim,
          ite_eq_left_iff.mpr fun h ↦ (h hyη).elim]
      have hcdf_η : igaMixCDF (β / p) γ 1 η η = 1 := by
        rw [igaMixCDF_apply, ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hη h).elim,
          ite_eq_left_iff.mpr fun h ↦ (h (by simp)).elim]
      rw [hmap, hcut_η, setIntegral_igaMixPDF_Ioo_eq_igaMixCDF hγ hη hβp hη le_rfl,
        hcdf_y, hcdf_η]
    · have hyp_lt : y ^ p < η := (Real.rpow_lt_rpow (zero_lt_one.trans hy1).le hyη hp).trans_eq
        (by rw [← Real.rpow_mul (zero_lt_one.trans hη).le, one_div_mul_cancel hp.ne',
          Real.rpow_one])
      rw [hmap, setIntegral_igaMixPDF_Ioo_eq_igaMixCDF hγ hη hβp hyp1 hyp_lt.le,
        igaMixCDF_one_of_mem_Ioo ⟨hyp1, hyp_lt⟩,
        igaMixCDF_apply, ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hy1 h).elim,
        ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hyη h).elim]

/-- Continuity of `igaMixCDF β γ p η` on `ℝ` (and hence on $[1, \eta]$). -/
theorem continuous_igaMixCDF {β : ℝ} {γ : ℕ} (hγ : 1 ≤ γ) {p η : ℝ} (hp : 0 < p) (hη : 1 < η)
    (hβ : β < p * (γ : ℝ)) :
    Continuous (igaMixCDF β γ p η) := by
  have hγ_pos : (0 : ℝ) < (γ : ℝ) := Nat.cast_pos.mpr hγ
  have _ : IsProbabilityMeasure (igaMixMeasure β (γ : ℝ) p η) :=
    isProbabilityMeasure_igaMixMeasure hγ_pos hp hη hβ
  have _ : NullSingletonClass (igaMixMeasure β (γ : ℝ) p η) :=
    ⟨fun x ↦ by
      rw [igaMixMeasure_def, withDensity_apply _ (measurableSet_singleton x),
        Measure.restrict_eq_zero.mpr (measure_singleton x), lintegral_zero_measure]⟩
  have hcdf_eq : igaMixCDF β γ p η = ProbabilityTheory.cdf (igaMixMeasure β (γ : ℝ) p η) :=
    funext (igaMixCDF_eq_cdf hγ hp hη hβ)
  rw [hcdf_eq]
  exact Measure.continuous_cdf_of_noAtoms (igaMixMeasure β (γ : ℝ) p η)

/-- Strict monotonicity of `igaMixCDF β γ 1 η` on $[1, \eta]$ for integer $\gamma \ge 1$. -/
theorem strictMonoOn_igaMixCDF {β : ℝ} {γ : ℕ} (hγ : 1 ≤ γ) {η : ℝ} (hη : 1 < η)
    (hβ : β < (γ : ℝ)) :
    StrictMonoOn (igaMixCDF β γ 1 η) (Icc 1 η) := by
  have hγ_pos : (0 : ℝ) < (γ : ℝ) := Nat.cast_pos.mpr hγ
  have _ : IsProbabilityMeasure (igaMixMeasure β (γ : ℝ) 1 η) :=
    isProbabilityMeasure_igaMixMeasure hγ_pos one_pos hη (by simpa using hβ)
  have hint := TauCeti.Probability.integrable_of_eq_withDensity
    (igaMixMeasure_def β (γ : ℝ) 1 η) (measurable_igaMixPDF β (γ : ℝ) 1 η).aemeasurable
    (ae_of_all _ (igaMixPDF_nonneg β (γ : ℝ) 1 η))
  intro y₁ hy₁ y₂ hy₂ hlt
  rw [igaMixCDF_eq_cdf hγ one_pos hη (by simpa using hβ),
    igaMixCDF_eq_cdf hγ one_pos hη (by simpa using hβ),
    ← sub_pos, ← Measure.measureReal_Ioc_eq_cdf_sub _ hlt.le,
    igaMixMeasure_def, TauCeti.Probability.measureReal_withDensity_ofReal
      (ae_of_all _ (igaMixPDF_nonneg β (γ : ℝ) 1 η)) measurableSet_Ioc
      hint.integrableOn.aemeasurable,
    integral_Ioc_eq_integral_Ioo]
  have hpos_on : ∀ θ ∈ Ioo y₁ y₂, 0 < igaMixPDF β (γ : ℝ) 1 η θ := by
    intro θ hθ
    have hθ1 : 1 < θ := hy₁.1.trans_lt hθ.1
    have hθη : θ < η := hθ.2.trans_le hy₂.2
    rw [igaMixPDF_apply, ite_eq_left_iff.mpr fun hn ↦ (hn ⟨hγ_pos, one_pos, hη,
        by simpa using hβ, hθ1, by simpa using hθη⟩).elim, Real.rpow_one]
    exact mul_pos (mul_pos (div_pos one_pos (igaConstKStar_pos β 1 hγ_pos hη))
      (Real.rpow_pos_of_pos (sub_pos.mpr hθ1) _))
      (Real.rpow_pos_of_pos (zero_lt_one.trans hθ1) _)
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_ae (ae_of_all _ (igaMixPDF_nonneg β (γ : ℝ) 1 η))) hint.integrableOn]
  have hsub : Ioo y₁ y₂ ⊆ Function.support (igaMixPDF β (γ : ℝ) 1 η) ∩ Ioo y₁ y₂ :=
    fun θ hθ ↦ ⟨Function.mem_support.mpr (hpos_on θ hθ).ne', hθ⟩
  have hIoo_pos : (0 : ℝ≥0∞) < volume (Ioo y₁ y₂) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt)
  exact hIoo_pos.trans_le (measure_mono hsub)

/-- Inverse cumulative distribution function $M_{\beta,\gamma,1,\eta}^{-1}(u)$ via
`MeasureTheory.Measure.quantile (igaMixMeasure β γ 1 η) u`. -/
def igaMixInvCDF (β : ℝ) (γ : ℕ) (η u : ℝ) : ℝ :=
  (igaMixMeasure β (γ : ℝ) 1 η).quantile u

theorem igaMixInvCDF_def (β : ℝ) (γ : ℕ) (η : ℝ) :
    igaMixInvCDF β γ η = (igaMixMeasure β (γ : ℝ) 1 η).quantile := by rfl

@[simp, grind =]
theorem igaMixInvCDF_apply (β : ℝ) (γ : ℕ) (η u : ℝ) :
    igaMixInvCDF β γ η u = (igaMixMeasure β (γ : ℝ) 1 η).quantile u := by rfl

/-- Characterization `igaMixInvCDF β γ η u = x ↔ x ∈ Icc 1 η ∧ igaMixCDF β γ 1 η x = u` (existence
and uniqueness of the inverse CDF value on $(0, 1)$). -/
theorem igaMixInvCDF_eq_iff {β : ℝ} {γ : ℕ} (hγ : 1 ≤ γ) {η u x : ℝ} (hη : 1 < η)
    (hβ : β < (γ : ℝ)) (hu : u ∈ Ioo 0 1) :
    igaMixInvCDF β γ η u = x ↔ x ∈ Icc 1 η ∧ igaMixCDF β γ 1 η x = u := by
  have hγ_pos : (0 : ℝ) < (γ : ℝ) := Nat.cast_pos.mpr hγ
  have _ : IsProbabilityMeasure (igaMixMeasure β (γ : ℝ) 1 η) :=
    isProbabilityMeasure_igaMixMeasure hγ_pos one_pos hη (by simpa using hβ)
  have hae_mem : ∀ᵐ y ∂igaMixMeasure β (γ : ℝ) 1 η, y ∈ Icc 1 η := by
    have hcompl : {a : ℝ | a ∉ Icc 1 η} = (Icc 1 η)ᶜ := rfl
    rw [igaMixMeasure_def, ae_iff, hcompl, withDensity_apply _ measurableSet_Icc.compl]
    refine (setLIntegral_eq_zero_iff measurableSet_Icc.compl
      (ENNReal.measurable_ofReal.comp (measurable_igaMixPDF _ _ _ _))).mpr
      (ae_of_all _ fun y hy ↦ ?_)
    dsimp only [Function.comp_def]
    rw [igaMixPDF_apply, ite_eq_right_iff.mpr fun h ↦
        (hy ⟨h.2.2.2.2.1.le, (by simpa using h.2.2.2.2.2 : y < η).le⟩).elim,
      ENNReal.ofReal_zero]
  have hcont : Continuous (cdf (igaMixMeasure β (γ : ℝ) 1 η)) := by
    have hcdf_eq : cdf (igaMixMeasure β (γ : ℝ) 1 η) = igaMixCDF β γ 1 η :=
      funext fun z ↦ (igaMixCDF_eq_cdf hγ one_pos hη (by simpa using hβ) z).symm
    rw [hcdf_eq]
    exact continuous_igaMixCDF hγ one_pos hη (by simpa using hβ)
  have hmono : StrictMonoOn (cdf (igaMixMeasure β (γ : ℝ) 1 η)) (Icc 1 η) := by
    intro a ha b hb hab
    rw [← igaMixCDF_eq_cdf hγ one_pos hη (by simpa using hβ),
      ← igaMixCDF_eq_cdf hγ one_pos hη (by simpa using hβ)]
    exact strictMonoOn_igaMixCDF hγ hη hβ ha hb hab
  rw [igaMixInvCDF_apply, Measure.quantile_eq_iff_of_ae_mem_of_strictMonoOn
    (igaMixMeasure β (γ : ℝ) 1 η) ordConnected_Icc hae_mem hcont hmono hu,
    igaMixCDF_eq_cdf hγ one_pos hη (by simpa using hβ)]

/-- Right-inverse property `igaMixCDF β γ 1 η (igaMixInvCDF β γ η u) = u` and range
`igaMixInvCDF β γ η u ∈ Icc 1 η` for $u \in (0, 1)$. -/
theorem igaMixCDF_igaMixInvCDF {β : ℝ} {γ : ℕ} (hγ : 1 ≤ γ) {η u : ℝ} (hη : 1 < η)
    (hβ : β < (γ : ℝ)) (hu : u ∈ Ioo 0 1) :
    igaMixInvCDF β γ η u ∈ Icc 1 η ∧ igaMixCDF β γ 1 η (igaMixInvCDF β γ η u) = u :=
  (igaMixInvCDF_eq_iff hγ hη hβ hu).mp rfl

/-- Algorithm `M2`: for integer $\gamma \ge 1$, $\eta > 1$, $\beta < \gamma$, and $U \sim U(0, 1)$,
`igaMixInvCDF β γ η (U ω)` has distribution `igaMixMeasure β γ 1 η`. -/
theorem hasLaw_m2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ}
    {β : ℝ} {γ : ℕ} (hγ : 1 ≤ γ) {η : ℝ} (hη : 1 < η) (hβ : β < (γ : ℝ))
    (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P) :
    HasLaw (fun ω ↦ igaMixInvCDF β γ η (U ω)) (igaMixMeasure β (γ : ℝ) 1 η) P := by
  have _ : IsProbabilityMeasure (igaMixMeasure β (γ : ℝ) 1 η) :=
    isProbabilityMeasure_igaMixMeasure (Nat.cast_pos.mpr hγ) one_pos hη (by simpa using hβ)
  have hUnif : TauCeti.Probability.uniformMeasure 0 1 = volume.restrict (Ioo 0 1) := by
    ext s hs
    rw [TauCeti.Probability.uniformMeasure_apply, sub_zero, ENNReal.ofReal_one, inv_one, one_mul,
      Measure.restrict_apply hs,
        measure_congr (Filter.EventuallyEqSet.inter Filter.EventuallyEqSet.rfl Ioo_ae_eq_Ioc)]
  have hmap : (TauCeti.Probability.uniformMeasure 0 1).map (igaMixInvCDF β γ η) =
      igaMixMeasure β (γ : ℝ) 1 η := by
    rw [hUnif, igaMixInvCDF_def]
    exact Measure.map_quantile_volume_Ioo (igaMixMeasure β (γ : ℝ) 1 η)
  rw [← hmap]
  exact (hasLaw_map (Measure.measurable_quantile _).aemeasurable).fun_comp hU

private theorem strictMonoOn_powerMixSampler_sub_one (β : ℝ) {η : ℝ} (hη : 1 < η) :
    StrictMonoOn (powerMixSampler (β - 1) η) (Icc 0 1) := by
  intro u hu v hv huv
  have hη0 : 0 < η := zero_lt_one.trans hη
  rw [powerMixSampler_sub_one, powerMixSampler_sub_one]
  split_ifs with h0
  · exact Real.rpow_lt_rpow_of_exponent_lt hη huv
  · rcases lt_or_gt_of_ne h0 with hneg | hpos
    · have hlt : η ^ β < 1 := by simpa using Real.rpow_lt_rpow_of_exponent_lt hη hneg
      have hηβ_pos : 0 < η ^ β := Real.rpow_pos_of_pos hη0 β
      have hbase_v_pos : 0 < v * (η ^ β - 1) + 1 := by nlinarith [hv.2]
      have hbase_lt : v * (η ^ β - 1) + 1 < u * (η ^ β - 1) + 1 := by nlinarith
      exact Real.rpow_lt_rpow_of_neg hbase_v_pos hbase_lt (one_div_neg.mpr hneg)
    · have hgt : 1 < η ^ β := by simpa using Real.rpow_lt_rpow_of_exponent_lt hη hpos
      have hbase_u_pos : 0 < u * (η ^ β - 1) + 1 := by nlinarith [hu.1]
      have hbase_lt : u * (η ^ β - 1) + 1 < v * (η ^ β - 1) + 1 := by nlinarith
      exact Real.rpow_lt_rpow hbase_u_pos.le hbase_lt (one_div_pos.mpr hpos)

/-- Reduction of Algorithm `M2` to Algorithm `M0` when $\gamma = 1$:
`igaMixInvCDF β 1 η u = powerMixSampler (β - 1) η u` for all $u \in (0, 1)$. -/
theorem igaMixInvCDF_one_eq_powerMixSampler {β η u : ℝ} (hη : 1 < η) (hβ : β < 1)
    (hu : u ∈ Ioo 0 1) :
    igaMixInvCDF β 1 η u = powerMixSampler (β - 1) η u := by
  rw [igaMixInvCDF_eq_iff le_rfl hη (by simpa using hβ) hu]
  have hη0 : 0 < η := zero_lt_one.trans hη
  have hmem : powerMixSampler (β - 1) η u ∈ Icc 1 η := by
    rw [powerMixSampler_sub_one]
    split_ifs with h0
    · exact ⟨Real.one_le_rpow hη.le hu.1.le,
        (Real.rpow_le_rpow_of_exponent_le hη.le hu.2.le).trans_eq (Real.rpow_one η)⟩
    · rcases lt_or_gt_of_ne h0 with hneg | hpos
      · have hlt : η ^ β < 1 := by simpa using Real.rpow_lt_rpow_of_exponent_lt hη hneg
        have hηβ_pos : 0 < η ^ β := Real.rpow_pos_of_pos hη0 β
        have hbase_ge_η : η ^ β ≤ u * (η ^ β - 1) + 1 := by nlinarith [hu.2]
        have hbase_le_one : u * (η ^ β - 1) + 1 ≤ 1 := by nlinarith [hu.1]
        have hbase_pos : 0 < u * (η ^ β - 1) + 1 := hηβ_pos.trans_le hbase_ge_η
        refine ⟨?_, ?_⟩
        · simpa using Real.rpow_le_rpow_of_nonpos hbase_pos hbase_le_one (one_div_neg.mpr hneg).le
        · calc (u * (η ^ β - 1) + 1) ^ (1 / β)
              ≤ (η ^ β) ^ (1 / β) :=
                Real.rpow_le_rpow_of_nonpos hηβ_pos hbase_ge_η (one_div_neg.mpr hneg).le
            _ = η := by rw [← Real.rpow_mul hη0.le, mul_one_div_cancel h0, Real.rpow_one]
      · have hgt : 1 < η ^ β := by simpa using Real.rpow_lt_rpow_of_exponent_lt hη hpos
        have hbase_ge : 1 ≤ u * (η ^ β - 1) + 1 := by nlinarith [hu.1]
        have hbase_le : u * (η ^ β - 1) + 1 ≤ η ^ β := by nlinarith [hu.2]
        have hbase_pos : 0 < u * (η ^ β - 1) + 1 := zero_lt_one.trans_le hbase_ge
        refine ⟨Real.one_le_rpow hbase_ge (one_div_pos.mpr hpos).le, ?_⟩
        calc (u * (η ^ β - 1) + 1) ^ (1 / β)
            ≤ (η ^ β) ^ (1 / β) :=
              Real.rpow_le_rpow hbase_pos.le hbase_le (one_div_pos.mpr hpos).le
          _ = η := by rw [← Real.rpow_mul hη0.le, mul_one_div_cancel h0, Real.rpow_one]
  refine ⟨hmem, ?_⟩
  rw [igaMixCDF_eq_cdf le_rfl one_pos hη (by simpa using hβ), Nat.cast_one,
    igaMixMeasure_one_one_eq_powerMixMeasure hβ η]
  have hlaw := hasLaw_powerMixSampler (β - 1) hη
    (HasLaw.id (μ := TauCeti.Probability.uniformMeasure 0 1))
  simp only [id_eq] at hlaw
  have hmeas_S : Measurable (powerMixSampler (β - 1) η) := by
    rw [powerMixSampler_def]; by_cases hδ : β - 1 = -1 <;> simp only [hδ, ↓reduceIte] <;> fun_prop
  rw [← hlaw.map_eq, cdf_eq_real, map_measureReal_apply hmeas_S measurableSet_Iic,
    Measure.real, TauCeti.Probability.uniformMeasure_apply, sub_zero, ENNReal.ofReal_one,
    inv_one, one_mul]
  have hmono := strictMonoOn_powerMixSampler_sub_one β hη
  have hsub : powerMixSampler (β - 1) η ⁻¹' Iic (powerMixSampler (β - 1) η u) ∩ Ioc 0 1 =
      Ioc 0 u := by
    ext v; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc]
    constructor
    · rintro ⟨hv, hv0, hv1⟩
      refine ⟨hv0, ?_⟩
      by_contra hlt; push Not at hlt
      exact not_lt_of_ge hv (hmono ⟨hu.1.le, hu.2.le⟩ ⟨hv0.le, hv1⟩ hlt)
    · rintro ⟨hv0, hvu⟩
      refine ⟨?_, hv0, hvu.trans hu.2.le⟩
      rcases lt_or_eq_of_le hvu with huv | rfl
      · exact (hmono ⟨hv0.le, huv.le.trans hu.2.le⟩ ⟨hu.1.le, hu.2.le⟩ huv).le
      · exact le_rfl
  rw [hsub, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hu.1.le]

/-! ### Section 2: Bignami–de Matteis Decomposition, Algorithm `BD`, and Algorithm `M3` -/

/-- Auxiliary Bignami–de Matteis term
$H^*_{k,\beta,\gamma,\eta} = \binom{\gamma - 1}{k} \frac{\eta^{\beta - k} - 1}{\beta - k}$
(resolved at $k = \beta$ via `rpowQuot`). -/
def igaHStar (k : ℕ) (β : ℝ) (γ : ℕ) (η : ℝ) : ℝ :=
  (Nat.choose (γ - 1) k : ℝ) * rpowQuot η (β - k)

theorem igaHStar_def (k : ℕ) (β : ℝ) (γ : ℕ) (η : ℝ) :
    igaHStar k β γ η = (Nat.choose (γ - 1) k : ℝ) * rpowQuot η (β - k) := by rfl

@[simp, grind =]
theorem igaHStar_apply (k : ℕ) (β : ℝ) (γ : ℕ) (η : ℝ) :
    igaHStar k β γ η = (Nat.choose (γ - 1) k : ℝ) * rpowQuot η (β - k) := by rfl

theorem igaHStar_nonneg (k : ℕ) (β : ℝ) (γ : ℕ) {η : ℝ} (hη : 1 < η) :
    0 ≤ igaHStar k β γ η :=
  mul_nonneg (Nat.cast_nonneg _) (rpowQuot_pos hη _).le

theorem igaHStar_zero_pos (β : ℝ) (γ : ℕ) {η : ℝ} (hη : 1 < η) :
    0 < igaHStar 0 β γ η := by
  rw [igaHStar_apply, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.cast_zero, sub_zero]
  exact rpowQuot_pos hη β

/-- Alternating binomial identity
$K^*_{\beta,\gamma,1,\eta} = \sum_{k=0}^{\gamma - 1} (-1)^k H^*_{k,\beta,\gamma,\eta}$
for integer $\gamma \ge 1$ and $\eta > 1$. -/
theorem igaConstKStar_eq_alt_sum_igaHStar (β : ℝ) {γ : ℕ} (hγ : 1 ≤ γ) {η : ℝ} (hη : 1 < η) :
    igaConstKStar β (γ : ℝ) 1 η =
      ∑ k ∈ Finset.range γ, (-1 : ℝ) ^ k * igaHStar k β γ η := by
  have hγ_pos : (0 : ℝ) < (γ : ℝ) := Nat.cast_pos.mpr hγ
  have hγ1 : ((γ : ℝ) - 1) = ((γ - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hγ, Nat.cast_one]
  rw [igaConstKStar_eq_setIntegral_Ioo β (γ : ℝ) 1 hη, hγ1]
  have hcongr : ∀ x ∈ Ioo 1 η, (x - 1) ^ ((γ - 1 : ℕ) : ℝ) * x ^ (β / 1 - (γ : ℝ)) =
      ∑ k ∈ Finset.range γ,
        (Nat.choose (γ - 1) k : ℝ) * (-1 : ℝ) ^ k * x ^ (-1 - (k : ℝ) + β) := by
    intro x hx
    have hx0 : 0 < x := zero_lt_one.trans hx.1
    rw [Real.rpow_natCast, sub_eq_add_neg x 1, add_pow, Finset.sum_mul, Nat.sub_add_cancel hγ,
      ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hk_le : k ≤ γ - 1 := Nat.le_sub_one_of_lt hk
    rw [Nat.choose_symm hk_le, Nat.sub_sub_self hk_le, ← Real.rpow_natCast x (γ - 1 - k)]
    have hexp : ((γ - 1 - k : ℕ) : ℝ) + (β / 1 - (γ : ℝ)) = -1 - (k : ℝ) + β := by
      rw [Nat.cast_sub hk_le, Nat.cast_sub hγ, Nat.cast_one]; ring
    calc x ^ ((γ - 1 - k : ℕ) : ℝ) * (-1 : ℝ) ^ k * (Nat.choose (γ - 1) k : ℝ) *
          x ^ (β / 1 - (γ : ℝ))
        = (Nat.choose (γ - 1) k : ℝ) * (-1 : ℝ) ^ k *
            (x ^ ((γ - 1 - k : ℕ) : ℝ) * x ^ (β / 1 - (γ : ℝ))) := by ring
      _ = (Nat.choose (γ - 1) k : ℝ) * (-1 : ℝ) ^ k * x ^ (-1 - (k : ℝ) + β) := by
            rw [← Real.rpow_add hx0, hexp]
  have hint : ∀ k ∈ Finset.range γ,
      IntegrableOn (fun x : ℝ ↦ (Nat.choose (γ - 1) k : ℝ) * (-1 : ℝ) ^ k * x ^ (-1 - (k : ℝ) + β))
        (Ioo 1 η) := by
    intro k _
    have hpow : IntegrableOn (fun x : ℝ ↦ x ^ (-1 - (k : ℝ) + β)) (Ioo 1 η) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hη.le]
      apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hη.le]
      exact ContinuousOn.rpow_const continuousOn_id fun x hx ↦
        Or.inl (lt_of_lt_of_le zero_lt_one hx.1).ne'
    exact hpow.const_mul _
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
    integral_finset_sum' (Finset.range γ) hint]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, setIntegral_rpow_Ioo_one hη (-1 - (k : ℝ) + β), igaHStar_apply]
  have hexp : -1 - (k : ℝ) + β + 1 = β - (k : ℝ) := by ring
  rw [hexp]; ring

/-- Bignami–de Matteis envelope constant
$V_2^* = (\sum_{k=0}^{\lfloor (\gamma-1)/2 \rfloor} H^*_{2k,\beta,\gamma,\eta}) /
K^*_{\beta,\gamma,1,\eta}$. -/
def igaBignamiV2Star (β : ℝ) (γ : ℕ) (η : ℝ) : ℝ :=
  (∑ k ∈ Finset.range ((γ - 1) / 2 + 1), igaHStar (2 * k) β γ η) /
    igaConstKStar β (γ : ℝ) 1 η

theorem igaBignamiV2Star_def (β : ℝ) (γ : ℕ) (η : ℝ) :
    igaBignamiV2Star β γ η =
      (∑ k ∈ Finset.range ((γ - 1) / 2 + 1), igaHStar (2 * k) β γ η) /
        igaConstKStar β (γ : ℝ) 1 η := by rfl

/-- Bound $1 \le V_2^*$ for integer $\gamma \ge 1$ and $\eta > 1$. -/
theorem one_le_igaBignamiV2Star (β : ℝ) {γ : ℕ} (hγ : 1 ≤ γ) {η : ℝ} (hη : 1 < η) :
    1 ≤ igaBignamiV2Star β γ η := by
  have hγ_pos : (0 : ℝ) < (γ : ℝ) := Nat.cast_pos.mpr hγ
  have hK_pos : 0 < igaConstKStar β (γ : ℝ) 1 η := igaConstKStar_pos β 1 hγ_pos hη
  rw [igaBignamiV2Star_def, one_le_div hK_pos, igaConstKStar_eq_alt_sum_igaHStar β hγ hη]
  set f : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ n * igaHStar n β γ η
  have hsplit : ∑ n ∈ Finset.range γ, f n =
      (∑ n ∈ (Finset.range γ).filter Even, f n) +
        (∑ n ∈ (Finset.range γ).filter (fun n ↦ ¬ Even n), f n) :=
    (Finset.sum_filter_add_sum_filter_not (Finset.range γ) Even f).symm
  have hodd : ∑ n ∈ (Finset.range γ).filter (fun n ↦ ¬ Even n), f n ≤ 0 := by
    refine Finset.sum_nonpos fun n hn ↦ ?_
    rw [Finset.mem_filter, Nat.not_even_iff_odd] at hn
    dsimp [f]
    rw [hn.2.neg_one_pow]
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (igaHStar_nonneg n β γ hη)
  have heven : ∑ n ∈ (Finset.range γ).filter Even, f n =
      ∑ k ∈ Finset.range ((γ - 1) / 2 + 1), igaHStar (2 * k) β γ η := by
    refine Finset.sum_nbij' (fun n ↦ n / 2) (fun k ↦ 2 * k) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      rw [Finset.mem_filter, Finset.mem_range] at hn
      rw [Finset.mem_range]
      obtain ⟨k, rfl⟩ := hn.2
      omega
    · intro k hk
      rw [Finset.mem_range] at hk
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, even_two_mul k⟩
    · intro n hn
      rw [Finset.mem_filter] at hn
      exact Nat.mul_div_cancel' hn.2.two_dvd
    · intro k _
      omega
    · intro n hn
      rw [Finset.mem_filter] at hn
      dsimp [f]
      rw [hn.2.neg_one_pow, one_mul, Nat.mul_div_cancel' hn.2.two_dvd]
  linarith

theorem igaBignamiV2Star_pos (β : ℝ) {γ : ℕ} (hγ : 1 ≤ γ) {η : ℝ} (hη : 1 < η) :
    0 < igaBignamiV2Star β γ η :=
  zero_lt_one.trans_le (one_le_igaBignamiV2Star β hγ hη)

/-- Bignami–de Matteis mixture PMF
$p_{\beta,\gamma,\eta}(k) = H^*_{2k,\beta,\gamma,\eta} / \sum_{j=0}^{\lfloor(\gamma-1)/2\rfloor}
H^*_{2j,\beta,\gamma,\eta}$ for $k \in \{0, \dots, \lfloor (\gamma - 1) / 2 \rfloor\}$ (and $0$
otherwise). -/
def igaBignamiPMF (β : ℝ) (γ : ℕ) (η : ℝ) (k : ℕ) : ℝ :=
  if k < (γ - 1) / 2 + 1 then
    igaHStar (2 * k) β γ η / ∑ j ∈ Finset.range ((γ - 1) / 2 + 1), igaHStar (2 * j) β γ η
  else 0

theorem igaBignamiPMF_def (β : ℝ) (γ : ℕ) (η : ℝ) :
    igaBignamiPMF β γ η = fun k ↦
      if k < (γ - 1) / 2 + 1 then
        igaHStar (2 * k) β γ η / ∑ j ∈ Finset.range ((γ - 1) / 2 + 1), igaHStar (2 * j) β γ η
      else 0 := by rfl

@[simp, grind =]
theorem igaBignamiPMF_apply (β : ℝ) (γ : ℕ) (η : ℝ) (k : ℕ) :
    igaBignamiPMF β γ η k =
      if k < (γ - 1) / 2 + 1 then
        igaHStar (2 * k) β γ η / ∑ j ∈ Finset.range ((γ - 1) / 2 + 1), igaHStar (2 * j) β γ η
      else 0 := by rfl

theorem igaBignamiPMF_nonneg (β : ℝ) (γ : ℕ) {η : ℝ} (hη : 1 < η) (k : ℕ) :
    0 ≤ igaBignamiPMF β γ η k := by
  rw [igaBignamiPMF_apply]; split_ifs
  · exact div_nonneg (igaHStar_nonneg _ β γ hη)
      (Finset.sum_nonneg fun _ _ ↦ igaHStar_nonneg _ β γ hη)
  · exact le_rfl

private theorem sum_igaHStar_even_pos (β : ℝ) (γ : ℕ) {η : ℝ} (hη : 1 < η) :
    0 < ∑ j ∈ Finset.range ((γ - 1) / 2 + 1), igaHStar (2 * j) β γ η := by
  have hle : igaHStar 0 β γ η ≤ ∑ j ∈ Finset.range ((γ - 1) / 2 + 1), igaHStar (2 * j) β γ η :=
    Finset.single_le_sum (fun j _ ↦ igaHStar_nonneg (2 * j) β γ hη)
      (Finset.mem_range.mpr (Nat.succ_pos ((γ - 1) / 2)))
  exact (igaHStar_zero_pos β γ hη).trans_le hle

/-- Valid PMF normalization $\sum_{k=0}^{\lfloor (\gamma-1)/2 \rfloor} p_{\beta,\gamma,\eta}(k) = 1$
starting at $k = 0$. -/
theorem sum_igaBignamiPMF_eq_one (β : ℝ) (γ : ℕ) {η : ℝ} (hη : 1 < η) :
    ∑ k ∈ Finset.range ((γ - 1) / 2 + 1), igaBignamiPMF β γ η k = 1 := by
  have hcongr : ∀ k ∈ Finset.range ((γ - 1) / 2 + 1), igaBignamiPMF β γ η k =
      igaHStar (2 * k) β γ η / ∑ j ∈ Finset.range ((γ - 1) / 2 + 1), igaHStar (2 * j) β γ η :=
    fun k hk ↦ by rw [igaBignamiPMF_apply, ite_eq_left_iff.mpr fun hn ↦
      (hn (Finset.mem_range.mp hk)).elim]
  rw [Finset.sum_congr rfl hcongr, ← Finset.sum_div,
    div_self (sum_igaHStar_even_pos β γ hη).ne']

/-- Refutation of the L293 1-indexed summation slip: starting at $k = 1$ omits the strictly
positive $k = 0$ term $p_{\beta,\gamma,\eta}(0) > 0$, so
$\sum_{k=1}^{\lfloor(\gamma-1)/2\rfloor} p_{\beta,\gamma,\eta}(k) < 1$ for all $\gamma \ge 1$
and $\eta > 1$. -/
theorem sum_Icc_one_igaBignamiPMF_lt_one (β : ℝ) (γ : ℕ) {η : ℝ} (hη : 1 < η) :
    ∑ k ∈ Finset.Icc 1 ((γ - 1) / 2), igaBignamiPMF β γ η k < 1 := by
  have h0_pos : 0 < igaBignamiPMF β γ η 0 := by
    rw [igaBignamiPMF_apply, ite_eq_left_iff.mpr fun hn ↦
      (hn (Nat.succ_pos ((γ - 1) / 2))).elim, mul_zero]
    exact div_pos (igaHStar_zero_pos β γ hη) (sum_igaHStar_even_pos β γ hη)
  have hsplit : ∑ k ∈ Finset.range ((γ - 1) / 2 + 1), igaBignamiPMF β γ η k =
      igaBignamiPMF β γ η 0 + ∑ k ∈ Finset.Icc 1 ((γ - 1) / 2), igaBignamiPMF β γ η k := by
    have heq_erase : Finset.Icc 1 ((γ - 1) / 2) =
        (Finset.range ((γ - 1) / 2 + 1)).erase 0 := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_erase, Finset.mem_range]
      omega
    rw [heq_erase, Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.succ_pos ((γ - 1) / 2)))]
  rw [sum_igaBignamiPMF_eq_one β γ hη] at hsplit
  linarith

/-- Discrete probability measure on $\mathbb{N}$ induced by `igaBignamiPMF β γ η`. -/
def igaBignamiIndexMeasure (β : ℝ) (γ : ℕ) (η : ℝ) : Measure ℕ :=
  Measure.sum fun k ↦ ENNReal.ofReal (igaBignamiPMF β γ η k) • Measure.dirac k

theorem igaBignamiIndexMeasure_def (β : ℝ) (γ : ℕ) (η : ℝ) :
    igaBignamiIndexMeasure β γ η =
      Measure.sum fun k ↦ ENNReal.ofReal (igaBignamiPMF β γ η k) • Measure.dirac k := by rfl

theorem igaBignamiIndexMeasure_singleton (β : ℝ) (γ : ℕ) (η : ℝ) (k : ℕ) :
    igaBignamiIndexMeasure β γ η {k} = ENNReal.ofReal (igaBignamiPMF β γ η k) := by
  rw [igaBignamiIndexMeasure_def, Measure.sum_apply _ (measurableSet_singleton k),
    tsum_eq_single k (fun j hj ↦ by simp [Measure.dirac_apply' _ (measurableSet_singleton k),
      hj.symm])]
  simp [Measure.dirac_apply' _ (measurableSet_singleton k)]

theorem isProbabilityMeasure_igaBignamiIndexMeasure (β : ℝ) (γ : ℕ) {η : ℝ}
    (hη : 1 < η) :
    IsProbabilityMeasure (igaBignamiIndexMeasure β γ η) := by
  refine ⟨?_⟩
  rw [igaBignamiIndexMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  have hsum : HasSum (fun k ↦ ENNReal.ofReal (igaBignamiPMF β γ η k))
      (∑ k ∈ Finset.range ((γ - 1) / 2 + 1), ENNReal.ofReal (igaBignamiPMF β γ η k)) := by
    refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
    rw [Finset.mem_range, not_lt] at hk
    rw [igaBignamiPMF_apply, ite_eq_right_iff.mpr fun h ↦ (not_lt_of_ge hk h).elim,
      ENNReal.ofReal_zero]
  rw [hsum.tsum_eq, ← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ igaBignamiPMF_nonneg β γ hη k),
    sum_igaBignamiPMF_eq_one β γ hη, ENNReal.ofReal_one]

/-- Bignami–de Matteis mixture density
$\tilde{m}_{\beta,\gamma,1,\eta}(\theta) = \sum_{k=0}^{\lfloor (\gamma - 1) / 2 \rfloor}
p_{\beta,\gamma,\eta}(k) \ell_{\beta - 2k - 1, \eta}(\theta)$. -/
def igaBignamiMixPDF (β : ℝ) (γ : ℕ) (η θ : ℝ) : ℝ :=
  ∑ k ∈ Finset.range ((γ - 1) / 2 + 1),
    igaBignamiPMF β γ η k * powerMixPDF (β - 2 * (k : ℝ) - 1) η θ

theorem igaBignamiMixPDF_def (β : ℝ) (γ : ℕ) (η : ℝ) :
    igaBignamiMixPDF β γ η = fun θ ↦
      ∑ k ∈ Finset.range ((γ - 1) / 2 + 1),
        igaBignamiPMF β γ η k * powerMixPDF (β - 2 * (k : ℝ) - 1) η θ := by rfl

@[simp, grind =]
theorem igaBignamiMixPDF_apply (β : ℝ) (γ : ℕ) (η θ : ℝ) :
    igaBignamiMixPDF β γ η θ =
      ∑ k ∈ Finset.range ((γ - 1) / 2 + 1),
        igaBignamiPMF β γ η k * powerMixPDF (β - 2 * (k : ℝ) - 1) η θ := by rfl

theorem igaBignamiMixPDF_nonneg (β : ℝ) (γ : ℕ) {η : ℝ} (hη : 1 < η) (θ : ℝ) :
    0 ≤ igaBignamiMixPDF β γ η θ :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (igaBignamiPMF_nonneg β γ hη _) (powerMixPDF_nonneg _ _ _)

theorem measurable_igaBignamiMixPDF (β : ℝ) (γ : ℕ) (η : ℝ) :
    Measurable (igaBignamiMixPDF β γ η) := by
  rw [igaBignamiMixPDF_def]
  exact Finset.measurable_sum _ fun _ _ ↦ measurable_const.mul (measurable_powerMixPDF _ _)

/-- Bignami–de Matteis mixture probability measure $\tilde{m}_{\beta,\gamma,1,\eta}$. -/
def igaBignamiMixMeasure (β : ℝ) (γ : ℕ) (η : ℝ) : Measure ℝ :=
  volume.withDensity fun θ ↦ ENNReal.ofReal (igaBignamiMixPDF β γ η θ)

theorem igaBignamiMixMeasure_def (β : ℝ) (γ : ℕ) (η : ℝ) :
    igaBignamiMixMeasure β γ η =
      volume.withDensity fun θ ↦ ENNReal.ofReal (igaBignamiMixPDF β γ η θ) := by rfl

theorem isProbabilityMeasure_igaBignamiMixMeasure (β : ℝ) (γ : ℕ) {η : ℝ}
    (hη : 1 < η) :
    IsProbabilityMeasure (igaBignamiMixMeasure β γ η) := by
  refine ⟨?_⟩
  rw [igaBignamiMixMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hcongr : ∀ θ, ENNReal.ofReal (igaBignamiMixPDF β γ η θ) =
      ∑ k ∈ Finset.range ((γ - 1) / 2 + 1),
        ENNReal.ofReal (igaBignamiPMF β γ η k) *
          ENNReal.ofReal (powerMixPDF (β - 2 * (k : ℝ) - 1) η θ) := by
    intro θ
    rw [igaBignamiMixPDF_apply,
      ENNReal.ofReal_sum_of_nonneg (fun k _ ↦
        mul_nonneg (igaBignamiPMF_nonneg β γ hη k) (powerMixPDF_nonneg _ _ _))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ENNReal.ofReal_mul (igaBignamiPMF_nonneg β γ hη k)]
  simp_rw [hcongr]
  rw [lintegral_finset_sum'
    (f := fun k θ ↦ ENNReal.ofReal (igaBignamiPMF β γ η k) *
      ENNReal.ofReal (powerMixPDF (β - 2 * (k : ℝ) - 1) η θ))
    _ fun k _ ↦ measurable_const.mul (ENNReal.measurable_ofReal.comp (measurable_powerMixPDF _ _))]
  have hterm : ∀ k ∈ Finset.range ((γ - 1) / 2 + 1),
      (∫⁻ θ, ENNReal.ofReal (igaBignamiPMF β γ η k) *
          ENNReal.ofReal (powerMixPDF (β - 2 * (k : ℝ) - 1) η θ)) =
        ENNReal.ofReal (igaBignamiPMF β γ η k) := by
    intro k _
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have _ := isProbabilityMeasure_powerMixMeasure (β - 2 * (k : ℝ) - 1) hη
    have hu : (∫⁻ θ, ENNReal.ofReal (powerMixPDF (β - 2 * (k : ℝ) - 1) η θ)) = 1 := by
      have h2 : powerMixMeasure (β - 2 * (k : ℝ) - 1) η univ = 1 := measure_univ
      rwa [powerMixMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h2
    rw [hu, mul_one]
  rw [Finset.sum_congr rfl hterm,
    ← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ igaBignamiPMF_nonneg β γ hη k),
    sum_igaBignamiPMF_eq_one β γ hη, ENNReal.ofReal_one]

/-- Algorithm `BD` (two-stage hierarchical mixture representation): binding
`igaBignamiIndexMeasure β γ η` with the conditional kernel $k \mapsto \ell_{\beta - 2k - 1, \eta}$
yields `igaBignamiMixMeasure β γ η`. -/
theorem igaBignamiIndexMeasure_bind_eq (β : ℝ) (γ : ℕ) {η : ℝ} (hη : 1 < η) :
    (igaBignamiIndexMeasure β γ η).bind (fun k ↦ powerMixMeasure (β - 2 * (k : ℝ) - 1) η) =
      igaBignamiMixMeasure β γ η := by
  have hk_meas : Measurable fun k : ℕ ↦ powerMixMeasure (β - 2 * (k : ℝ) - 1) η :=
    Measure.measurable_of_measurable_coe _ fun s hs ↦ Measurable.of_discrete
  ext s hs
  rw [Measure.bind_apply hs hk_meas.aemeasurable, igaBignamiIndexMeasure_def,
    MeasureTheory.lintegral_sum_measure]
  simp_rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  have hsum_eq : (∑' k : ℕ,
      ENNReal.ofReal (igaBignamiPMF β γ η k) * powerMixMeasure (β - 2 * (k : ℝ) - 1) η s) =
      ∑ k ∈ Finset.range ((γ - 1) / 2 + 1),
        ENNReal.ofReal (igaBignamiPMF β γ η k) * powerMixMeasure (β - 2 * (k : ℝ) - 1) η s := by
    refine (hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_).tsum_eq
    rw [Finset.mem_range, not_lt] at hk
    rw [igaBignamiPMF_apply, ite_eq_right_iff.mpr fun h ↦ (not_lt_of_ge hk h).elim,
      ENNReal.ofReal_zero, zero_mul]
  rw [hsum_eq, igaBignamiMixMeasure_def, withDensity_apply _ hs]
  have hcongr : ∀ θ, ENNReal.ofReal (igaBignamiMixPDF β γ η θ) =
      ∑ k ∈ Finset.range ((γ - 1) / 2 + 1),
        ENNReal.ofReal (igaBignamiPMF β γ η k) *
          ENNReal.ofReal (powerMixPDF (β - 2 * (k : ℝ) - 1) η θ) := by
    intro θ
    rw [igaBignamiMixPDF_apply,
      ENNReal.ofReal_sum_of_nonneg (fun k _ ↦
        mul_nonneg (igaBignamiPMF_nonneg β γ hη k) (powerMixPDF_nonneg _ _ _))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ENNReal.ofReal_mul (igaBignamiPMF_nonneg β γ hη k)]
  simp_rw [hcongr]
  rw [lintegral_finset_sum'
    (f := fun k θ ↦ ENNReal.ofReal (igaBignamiPMF β γ η k) *
      ENNReal.ofReal (powerMixPDF (β - 2 * (k : ℝ) - 1) η θ))
    _ fun k _ ↦ measurable_const.mul (ENNReal.measurable_ofReal.comp (measurable_powerMixPDF _ _))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [powerMixMeasure_def, withDensity_apply _ hs, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- Random-variable formulation of Algorithm `BD`: if $S \sim p_{\beta,\gamma,\eta}$ and,
conditionally on $S = k$ ($p_{\beta,\gamma,\eta}(k) > 0$), $Y \mid (S = k) \sim
\ell_{\beta - 2k - 1, \eta}$, then unconditionally $Y \sim \tilde{m}_{\beta,\gamma,1,\eta}$. -/
theorem hasLaw_bd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Ω → ℕ} {Y : Ω → ℝ} {β : ℝ} (γ : ℕ) {η : ℝ} (hη : 1 < η)
    (hS : HasLaw S (igaBignamiIndexMeasure β γ η) P)
    (hY : Measurable Y)
    (hY_cond : ∀ k : ℕ, 0 < igaBignamiPMF β γ η k →
      HasLaw Y (powerMixMeasure (β - 2 * (k : ℝ) - 1) η) (P[|S ⁻¹' {k}])) :
    HasLaw Y (igaBignamiMixMeasure β γ η) P := by
  refine ⟨hY.aemeasurable, ?_⟩
  rw [← igaBignamiIndexMeasure_bind_eq β γ hη]
  have hk_meas : Measurable fun k : ℕ ↦ powerMixMeasure (β - 2 * (k : ℝ) - 1) η :=
    Measure.measurable_of_measurable_coe _ fun s hs ↦ Measurable.of_discrete
  ext s hs
  rw [Measure.map_apply hY hs, Measure.bind_apply hs hk_meas.aemeasurable,
    igaBignamiIndexMeasure_def, MeasureTheory.lintegral_sum_measure]
  simp_rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  have hS_null : ∀ k : ℕ, NullMeasurableSet (S ⁻¹' {k}) P := fun k ↦
    hS.aemeasurable.nullMeasurable (measurableSet_singleton k)
  have hterm : ∀ k : ℕ,
      ENNReal.ofReal (igaBignamiPMF β γ η k) *
        powerMixMeasure (β - 2 * (k : ℝ) - 1) η s =
      P (S ⁻¹' {k} ∩ Y ⁻¹' s) := by
    intro k
    have hSk : P (S ⁻¹' {k}) = ENNReal.ofReal (igaBignamiPMF β γ η k) := by
      rw [← Measure.map_apply_of_aemeasurable hS.aemeasurable (measurableSet_singleton k),
        hS.map_eq, igaBignamiIndexMeasure_singleton]
    by_cases hpos : 0 < igaBignamiPMF β γ η k
    · rw [← (hY_cond k hpos).map_eq, Measure.map_apply hY hs,
        ProbabilityTheory.cond, smul_apply, smul_eq_mul,
        Measure.restrict_apply₀' (hS_null k), Set.inter_comm, ← hSk,
        ← mul_assoc, ENNReal.mul_inv_cancel (by rw [hSk]; positivity) (measure_ne_top P _),
        one_mul]
    · have hzero : igaBignamiPMF β γ η k = 0 :=
        le_antisymm (not_lt.mp hpos) (igaBignamiPMF_nonneg β γ hη k)
      rw [hzero, ENNReal.ofReal_zero, zero_mul]
      symm
      exact measure_mono_null Set.inter_subset_left (by rw [hSk, hzero, ENNReal.ofReal_zero])
  simp_rw [hterm]
  have hunion : (⋃ k : ℕ, S ⁻¹' {k} ∩ Y ⁻¹' s) = Y ⁻¹' s := by
    ext ω; simp
  have hsum_union : P (⋃ k : ℕ, S ⁻¹' {k} ∩ Y ⁻¹' s) = ∑' k : ℕ, P (S ⁻¹' {k} ∩ Y ⁻¹' s) := by
    refine measure_iUnion₀ ?_ fun k ↦ (hS_null k).inter (hY hs).nullMeasurableSet
    intro i j hij
    exact (Disjoint.mono Set.inter_subset_left Set.inter_subset_left
      (Set.disjoint_left.mpr fun ω h1 h2 ↦ by
        simp only [mem_preimage, mem_singleton_iff] at h1 h2
        exact hij (h1.symm.trans h2))).aedisjoint
  rw [← hsum_union, hunion]

/-- Acceptance ratio $\varphi_2^*(\theta) = \frac{(\theta - 1)^{\gamma - 1} \theta^{1 - \gamma}}
{\sum_{k=0}^{\lfloor (\gamma-1)/2 \rfloor} \binom{\gamma - 1}{2k} \theta^{-2k}}$ for $\theta > 1$
(and $0$ otherwise) in Algorithm `M3`. -/
def igaM3AcceptRatio (γ : ℕ) (θ : ℝ) : ℝ :=
  if 1 < θ then
    ((θ - 1) ^ (γ - 1) * θ ^ ((1 : ℝ) - (γ : ℝ))) /
      ∑ k ∈ Finset.range ((γ - 1) / 2 + 1), (Nat.choose (γ - 1) (2 * k) : ℝ) * θ ^ (-2 * (k : ℝ))
  else 0

theorem igaM3AcceptRatio_def (γ : ℕ) :
    igaM3AcceptRatio γ = fun θ ↦
      if 1 < θ then
        ((θ - 1) ^ (γ - 1) * θ ^ ((1 : ℝ) - (γ : ℝ))) /
          ∑ k ∈ Finset.range ((γ - 1) / 2 + 1),
            (Nat.choose (γ - 1) (2 * k) : ℝ) * θ ^ (-2 * (k : ℝ))
      else 0 := by rfl

@[simp, grind =]
theorem igaM3AcceptRatio_apply (γ : ℕ) (θ : ℝ) :
    igaM3AcceptRatio γ θ =
      if 1 < θ then
        ((θ - 1) ^ (γ - 1) * θ ^ ((1 : ℝ) - (γ : ℝ))) /
          ∑ k ∈ Finset.range ((γ - 1) / 2 + 1),
            (Nat.choose (γ - 1) (2 * k) : ℝ) * θ ^ (-2 * (k : ℝ))
      else 0 := by rfl

theorem igaM3AcceptRatio_nonneg (γ : ℕ) (θ : ℝ) : 0 ≤ igaM3AcceptRatio γ θ := by
  rw [igaM3AcceptRatio_apply]; split_ifs with h
  · exact div_nonneg (mul_nonneg (pow_nonneg (sub_pos.mpr h).le _)
        (Real.rpow_nonneg (zero_lt_one.trans h).le _))
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _)
        (Real.rpow_nonneg (zero_lt_one.trans h).le _))
  · exact le_rfl

private theorem bignami_even_sum_rpow_eq {γ : ℕ} (hγ : 1 ≤ γ) {θ : ℝ} (hθ : 1 < θ) :
    θ ^ (-(1 : ℝ) + (γ : ℝ)) *
        (∑ k ∈ Finset.range ((γ - 1) / 2 + 1),
          (Nat.choose (γ - 1) (2 * k) : ℝ) * θ ^ (-2 * (k : ℝ))) =
      ∑ k ∈ Finset.range ((γ - 1) / 2 + 1),
        (Nat.choose (γ - 1) (2 * k) : ℝ) * θ ^ (γ - 1 - 2 * k) := by
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have h2k_le : 2 * k ≤ γ - 1 := by omega
  rw [mul_left_comm, ← Real.rpow_add hθ0, ← Real.rpow_natCast θ (γ - 1 - 2 * k)]
  congr 2
  push_cast [Nat.cast_sub h2k_le, Nat.cast_sub hγ]
  ring

private theorem bignami_sub_one_pow_le {γ : ℕ} (hγ : 1 ≤ γ) {θ : ℝ} (hθ : 1 < θ) :
    (θ - 1) ^ (γ - 1) ≤
      ∑ k ∈ Finset.range ((γ - 1) / 2 + 1),
        (Nat.choose (γ - 1) (2 * k) : ℝ) * θ ^ (γ - 1 - 2 * k) := by
  have hθ0 : 0 ≤ θ := (zero_lt_one.trans hθ).le
  set f : ℕ → ℝ := fun n ↦ θ ^ (γ - 1 - n) * (-1 : ℝ) ^ n * (Nat.choose (γ - 1) n : ℝ)
  have hpow_eq : (θ - 1) ^ (γ - 1) = ∑ n ∈ Finset.range γ, f n := by
    rw [sub_eq_add_neg θ 1, add_pow, Nat.sub_add_cancel hγ,
      ← Finset.sum_range_reflect (fun m ↦ θ ^ m * (-1 : ℝ) ^ (γ - 1 - m) *
        (Nat.choose (γ - 1) m : ℝ)) γ]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_range] at hn
    have hn_le : n ≤ γ - 1 := Nat.le_sub_one_of_lt hn
    dsimp [f]
    rw [Nat.sub_sub_self hn_le, Nat.choose_symm hn_le]
  have hsplit : ∑ n ∈ Finset.range γ, f n =
      (∑ n ∈ (Finset.range γ).filter Even, f n) +
        (∑ n ∈ (Finset.range γ).filter (fun n ↦ ¬ Even n), f n) :=
    (Finset.sum_filter_add_sum_filter_not (Finset.range γ) Even f).symm
  have hodd : ∑ n ∈ (Finset.range γ).filter (fun n ↦ ¬ Even n), f n ≤ 0 := by
    refine Finset.sum_nonpos fun n hn ↦ ?_
    rw [Finset.mem_filter, Nat.not_even_iff_odd] at hn
    dsimp [f]
    rw [hn.2.neg_one_pow]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hθ0 _) (by norm_num)) (Nat.cast_nonneg _)
  have heven : ∑ n ∈ (Finset.range γ).filter Even, f n =
      ∑ k ∈ Finset.range ((γ - 1) / 2 + 1),
        (Nat.choose (γ - 1) (2 * k) : ℝ) * θ ^ (γ - 1 - 2 * k) := by
    refine Finset.sum_nbij' (fun n ↦ n / 2) (fun k ↦ 2 * k) ?_ ?_ ?_ ?_ ?_
    · intro n hn; rw [Finset.mem_filter, Finset.mem_range] at hn; obtain ⟨k, rfl⟩ := hn.2
      rw [Finset.mem_range]; omega
    · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, even_two_mul k⟩
    · intro n hn; rw [Finset.mem_filter] at hn; exact Nat.mul_div_cancel' hn.2.two_dvd
    · intro k _; omega
    · intro n hn
      rw [Finset.mem_filter] at hn
      dsimp [f]
      rw [hn.2.neg_one_pow, Nat.mul_div_cancel' hn.2.two_dvd]
      ring
  rw [hpow_eq, hsplit]
  linarith

theorem igaM3AcceptRatio_le_one {γ : ℕ} (hγ : 1 ≤ γ) (θ : ℝ) : igaM3AcceptRatio γ θ ≤ 1 := by
  rw [igaM3AcceptRatio_apply]; split_ifs with h
  · have hθ0 : 0 < θ := zero_lt_one.trans h
    have hden_pos : 0 < ∑ k ∈ Finset.range ((γ - 1) / 2 + 1),
        (Nat.choose (γ - 1) (2 * k) : ℝ) * θ ^ (-2 * (k : ℝ)) := by
      have h0 := Finset.single_le_sum (f := fun k ↦ (Nat.choose (γ - 1) (2 * k) : ℝ) *
          θ ^ (-2 * (k : ℝ)))
        (fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hθ0.le _))
        (Finset.mem_range.mpr (Nat.succ_pos ((γ - 1) / 2)))
      simp only [mul_zero, Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero,
        Real.rpow_zero, mul_one] at h0
      exact zero_lt_one.trans_le h0
    rw [div_le_one hden_pos]
    have hmul_eq : (θ - 1) ^ (γ - 1) * θ ^ ((1 : ℝ) - (γ : ℝ)) ≤
        ∑ k ∈ Finset.range ((γ - 1) / 2 + 1),
          (Nat.choose (γ - 1) (2 * k) : ℝ) * θ ^ (-2 * (k : ℝ)) := by
      have hpow_pos : 0 < θ ^ (-(1 : ℝ) + (γ : ℝ)) := Real.rpow_pos_of_pos hθ0 _
      rw [← mul_le_mul_iff_right₀ hpow_pos, bignami_even_sum_rpow_eq hγ h]
      calc θ ^ (-(1 : ℝ) + (γ : ℝ)) * ((θ - 1) ^ (γ - 1) * θ ^ ((1 : ℝ) - (γ : ℝ)))
          = (θ - 1) ^ (γ - 1) * (θ ^ (-(1 : ℝ) + (γ : ℝ)) * θ ^ ((1 : ℝ) - (γ : ℝ))) := by ring
        _ = (θ - 1) ^ (γ - 1) := by
            rw [← Real.rpow_add hθ0, show -(1 : ℝ) + (γ : ℝ) + ((1 : ℝ) - (γ : ℝ)) = 0 by ring,
              Real.rpow_zero, mul_one]
        _ ≤ _ := bignami_sub_one_pow_le hγ h
    exact hmul_eq
  · exact zero_le_one

theorem measurable_igaM3AcceptRatio (γ : ℕ) : Measurable (igaM3AcceptRatio γ) := by
  rw [igaM3AcceptRatio_def]
  rw [show (fun θ : ℝ ↦ if 1 < θ then ((θ - 1) ^ (γ - 1) * θ ^ ((1 : ℝ) - (γ : ℝ))) /
        ∑ k ∈ Finset.range ((γ - 1) / 2 + 1),
          (Nat.choose (γ - 1) (2 * k) : ℝ) * θ ^ (-2 * (k : ℝ)) else 0) =
      (Ioi 1).indicator fun θ : ℝ ↦ ((θ - 1) ^ (γ - 1) * θ ^ ((1 : ℝ) - (γ : ℝ))) /
        ∑ k ∈ Finset.range ((γ - 1) / 2 + 1),
          (Nat.choose (γ - 1) (2 * k) : ℝ) * θ ^ (-2 * (k : ℝ)) by
      ext θ; simp [indicator, mem_Ioi]]
  refine Measurable.indicator (Measurable.div ?_ (Finset.measurable_sum _ fun _ _ ↦ ?_))
    measurableSet_Ioi
  · fun_prop
  · fun_prop

/-- Exact density factorization $m_{\beta,\gamma,1,\eta}(\theta) =
V_2^* \tilde{m}_{\beta,\gamma,1,\eta}(\theta) \varphi_2^*(\theta)$ for integer $\gamma \ge 1$. -/
theorem igaMixPDF_eq_bignami_mul_acceptRatio {β : ℝ} {γ : ℕ} (hγ : 1 ≤ γ) {η : ℝ} (hη : 1 < η)
    (hβ : β < (γ : ℝ)) (θ : ℝ) :
    igaMixPDF β (γ : ℝ) 1 η θ =
      igaBignamiV2Star β γ η * igaBignamiMixPDF β γ η θ * igaM3AcceptRatio γ θ := by
  by_cases hθ : θ ∈ Ioo 1 η
  · have hθ0 : 0 < θ := zero_lt_one.trans hθ.1
    have hγ_pos : (0 : ℝ) < (γ : ℝ) := Nat.cast_pos.mpr hγ
    have hγ1 : ((γ : ℝ) - 1) = ((γ - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hγ, Nat.cast_one]
    have hsum_pos := sum_igaHStar_even_pos β γ hη
    have hmix_eq : igaBignamiMixPDF β γ η θ =
        (∑ j ∈ Finset.range ((γ - 1) / 2 + 1), igaHStar (2 * j) β γ η)⁻¹ *
          ∑ k ∈ Finset.range ((γ - 1) / 2 + 1),
            (Nat.choose (γ - 1) (2 * k) : ℝ) * θ ^ (β - 2 * (k : ℝ) - 1) := by
      rw [igaBignamiMixPDF_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [igaBignamiPMF_apply, ite_eq_left_iff.mpr fun hn ↦ (hn (Finset.mem_range.mp hk)).elim,
        igaHStar_apply, powerMixPDF_apply,
        ite_eq_left_iff.mpr fun hn ↦ (hn ⟨hη, hθ.1, hθ.2⟩).elim,
        show β - 2 * (k : ℝ) - 1 + 1 = β - ((2 * k : ℕ) : ℝ) by push_cast; ring]
      have hrq_ne : rpowQuot η (β - ((2 * k : ℕ) : ℝ)) ≠ 0 := (rpowQuot_pos hη _).ne'
      field_simp [hrq_ne, hsum_pos.ne']
    have hden_pos : 0 < ∑ k ∈ Finset.range ((γ - 1) / 2 + 1),
        (Nat.choose (γ - 1) (2 * k) : ℝ) * θ ^ (-2 * (k : ℝ)) := by
      have h0 := Finset.single_le_sum (f := fun k ↦ (Nat.choose (γ - 1) (2 * k) : ℝ) *
          θ ^ (-2 * (k : ℝ)))
        (fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hθ0.le _))
        (Finset.mem_range.mpr (Nat.succ_pos ((γ - 1) / 2)))
      simp only [mul_zero, Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero,
        Real.rpow_zero, mul_one] at h0
      exact zero_lt_one.trans_le h0
    have hsum_θ : (∑ k ∈ Finset.range ((γ - 1) / 2 + 1),
        (Nat.choose (γ - 1) (2 * k) : ℝ) * θ ^ (β - 2 * (k : ℝ) - 1)) =
        θ ^ (β - 1) * ∑ k ∈ Finset.range ((γ - 1) / 2 + 1),
          (Nat.choose (γ - 1) (2 * k) : ℝ) * θ ^ (-2 * (k : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_left_comm, ← Real.rpow_add hθ0]
      congr 2; ring
    rw [igaMixPDF_apply, ite_eq_left_iff.mpr fun hn ↦ (hn ⟨hγ_pos, one_pos, hη,
        by simpa using hβ, hθ.1, by simpa using hθ.2⟩).elim,
      igaBignamiV2Star_def, hmix_eq, hsum_θ, igaM3AcceptRatio_apply,
      ite_eq_left_iff.mpr fun hn ↦ (hn hθ.1).elim, hγ1, Real.rpow_natCast, one_div]
    have hθ_pow : θ ^ (1 + β - 1 * (γ : ℝ) - 1) = θ ^ ((1 : ℝ) - (γ : ℝ)) * θ ^ (β - 1) := by
      rw [← Real.rpow_add hθ0]; congr 1; ring
    rw [hθ_pow, Real.rpow_one θ]
    field_simp [(igaConstKStar_pos β (γ : ℝ) hγ_pos hη).ne', hsum_pos.ne', hden_pos.ne']
    exact (mul_div_mul_right _ _ (by simpa [neg_mul] using hden_pos.ne')).symm
  · have h1 : igaMixPDF β (γ : ℝ) 1 η θ = 0 := by
      rw [igaMixPDF_apply, ite_eq_right_iff]; rintro ⟨_, _, _, _, ha, hb⟩
      exact (hθ ⟨ha, by simpa using hb⟩).elim
    have h2 : igaBignamiMixPDF β γ η θ = 0 := by
      rw [igaBignamiMixPDF_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hp0 : powerMixPDF (β - 2 * (k : ℝ) - 1) η θ = 0 := by
        rw [powerMixPDF_apply, ite_eq_right_iff]; rintro ⟨_, ha, hb⟩; exact (hθ ⟨ha, hb⟩).elim
      rw [hp0, mul_zero]
    rw [h1, h2, mul_zero, zero_mul]

/-- Rejection-envelope bound
$m_{\beta,\gamma,1,\eta}(\theta) \le V_2^* \tilde{m}_{\beta,\gamma,1,\eta}(\theta)$ for integer
$\gamma \ge 1$. -/
theorem igaMixPDF_le_bignami_bound {β : ℝ} {γ : ℕ} (hγ : 1 ≤ γ) {η : ℝ} (hη : 1 < η)
    (hβ : β < (γ : ℝ)) (θ : ℝ) :
    igaMixPDF β (γ : ℝ) 1 η θ ≤ igaBignamiV2Star β γ η * igaBignamiMixPDF β γ η θ := by
  rw [igaMixPDF_eq_bignami_mul_acceptRatio hγ hη hβ θ]
  exact mul_le_of_le_one_right
    (mul_nonneg (igaBignamiV2Star_pos β hγ hη).le (igaBignamiMixPDF_nonneg β γ hη θ))
    (igaM3AcceptRatio_le_one hγ θ)

private theorem rejection_prod_inter_eq' {f g φ : ℝ → ℝ} {V : ℝ} (hV : 0 < V)
    (hf_meas : Measurable f) (hg_meas : Measurable g) (hg_nn : ∀ y, 0 ≤ g y)
    (hφ_meas : Measurable φ)
    (hφ_bound : ∀ᵐ y ∂(volume.withDensity fun x ↦ ENNReal.ofReal (g x)), 0 ≤ φ y ∧ φ y ≤ 1)
    (hfac : ∀ y, f y = V * g y * φ y) {s : Set ℝ} (hs : MeasurableSet s) :
    ((volume.withDensity fun x ↦ ENNReal.ofReal (g x)).prod
        (TauCeti.Probability.uniformMeasure 0 1))
        ({q : ℝ × ℝ | q.2 ≤ φ q.1} ∩ Prod.fst ⁻¹' s) =
      ENNReal.ofReal (1 / V) * (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) s := by
  set ν := volume.withDensity fun x ↦ ENNReal.ofReal (g x)
  set μU := TauCeti.Probability.uniformMeasure 0 1
  have hA : MeasurableSet {q : ℝ × ℝ | q.2 ≤ φ q.1} :=
    measurableSet_le measurable_snd (hφ_meas.comp measurable_fst)
  rw [Measure.prod_apply (hA.inter (hs.preimage measurable_fst))]
  have hslice_ind :
      (fun y ↦ μU (Prod.mk y ⁻¹' ({q : ℝ × ℝ | q.2 ≤ φ q.1} ∩ Prod.fst ⁻¹' s))) =
        s.indicator fun y ↦ μU {u | u ≤ φ y} := by
    ext y; by_cases hy : y ∈ s
    · rw [indicator_of_mem hy]; congr 1; ext u; simp [hy]
    · have hemp : Prod.mk y ⁻¹' ({q : ℝ × ℝ | q.2 ≤ φ q.1} ∩ Prod.fst ⁻¹' s) = ∅ := by
        ext u; simp [hy]
      rw [indicator_of_notMem hy, hemp, measure_empty]
  rw [hslice_ind, lintegral_indicator hs]
  have hae_slice : ∀ᵐ y ∂ν.restrict s, μU {u | u ≤ φ y} = ENNReal.ofReal (φ y) := by
    filter_upwards [ae_restrict_of_ae hφ_bound] with y hy
    have hae_ev : ({u : ℝ | u ≤ φ y} : Set ℝ) =ᵐ[μU]
        {u : ℝ | (y, u) ∈ ProbabilityTheory.normRejectionAcceptEvent φ 1} := by
      filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with u hu
      simp only [ProbabilityTheory.mem_normRejectionAcceptEvent, one_mul,
        abs_of_nonneg hy.1, hu.1.le, hu.2, true_and]
    rw [measure_congr hae_ev, ProbabilityTheory.uniformMeasure_normRejectionAcceptEvent_slice
      one_pos ((abs_of_nonneg hy.1).trans_le hy.2), div_one, abs_of_nonneg hy.1]
  rw [lintegral_congr_ae hae_slice]
  dsimp only [ν]
  have hg_ofReal : Measurable fun x ↦ ENNReal.ofReal (g x) := ENNReal.measurable_ofReal.comp hg_meas
  have hφ_ofReal : Measurable fun x ↦ ENNReal.ofReal (φ x) := ENNReal.measurable_ofReal.comp hφ_meas
  have hf_ofReal : Measurable fun x ↦ ENNReal.ofReal (f x) := ENNReal.measurable_ofReal.comp hf_meas
  rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hg_ofReal hφ_ofReal hs,
    withDensity_apply _ hs, ← lintegral_const_mul _ hf_ofReal]
  refine setLIntegral_congr_fun hs fun y _ ↦ ?_
  dsimp only [Pi.mul_apply, Function.comp_def]
  rw [← ENNReal.ofReal_mul (hg_nn y), ← ENNReal.ofReal_mul (div_nonneg zero_le_one hV.le)]
  congr 1; rw [hfac y]; field_simp [hV.ne']

private theorem rejection_acceptProb_eq' {f g φ : ℝ → ℝ} {V : ℝ} (hV : 0 < V)
    (hf_meas : Measurable f)
    (hμ_prob : IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x)))
    (hg_meas : Measurable g) (hg_nn : ∀ y, 0 ≤ g y) (hφ_meas : Measurable φ)
    (hφ_bound : ∀ᵐ y ∂(volume.withDensity fun x ↦ ENNReal.ofReal (g x)), 0 ≤ φ y ∧ φ y ≤ 1)
    (hfac : ∀ y, f y = V * g y * φ y) :
    ((volume.withDensity fun x ↦ ENNReal.ofReal (g x)).prod
        (TauCeti.Probability.uniformMeasure 0 1)).real {q : ℝ × ℝ | q.2 ≤ φ q.1} = 1 / V := by
  have hprod := rejection_prod_inter_eq' hV hf_meas hg_meas hg_nn hφ_meas hφ_bound hfac
    MeasurableSet.univ
  rw [preimage_univ, inter_univ, measure_univ, mul_one] at hprod
  rw [Measure.real, hprod, ENNReal.toReal_ofReal (div_nonneg zero_le_one hV.le)]

private theorem rejection_hasLaw_cond' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y U : Ω → ℝ} {f g φ : ℝ → ℝ} {V : ℝ} (hV : 0 < V) (hf_meas : Measurable f)
    (hμ_prob : IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x)))
    (hg_meas : Measurable g) (hg_nn : ∀ y, 0 ≤ g y)
    (hν_prob : IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (g x)))
    (hφ_meas : Measurable φ)
    (hφ_bound : ∀ᵐ y ∂(volume.withDensity fun x ↦ ENNReal.ofReal (g x)), 0 ≤ φ y ∧ φ y ≤ 1)
    (hfac : ∀ y, f y = V * g y * φ y) (hYU : IndepFun Y U P)
    (hY : HasLaw Y (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) P)
    (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P) :
    HasLaw Y (volume.withDensity fun x ↦ ENNReal.ofReal (f x))
      (P[|{ω | U ω ≤ φ (Y ω)}]) := by
  have _ : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have hprod := hYU.hasLaw_prod hY hU
  have hA : MeasurableSet {q : ℝ × ℝ | q.2 ≤ φ q.1} :=
    measurableSet_le measurable_snd (hφ_meas.comp measurable_fst)
  have hc0 : ENNReal.ofReal (1 / V) ≠ 0 := (ENNReal.ofReal_pos.mpr (one_div_pos.mpr hV)).ne'
  have huniv := rejection_prod_inter_eq' hV hf_meas hg_meas hg_nn hφ_meas hφ_bound hfac
    MeasurableSet.univ
  rw [preimage_univ, inter_univ, measure_univ, mul_one] at huniv
  have hae : AEMeasurable Y (P[|{ω | U ω ≤ φ (Y ω)}]) :=
    hY.aemeasurable.mono_ac cond_absolutelyContinuous
  refine ⟨hae, ?_⟩
  ext s hs
  have hevA : {ω | U ω ≤ φ (Y ω)} =
      (fun ω ↦ (Y ω, U ω)) ⁻¹' {q : ℝ × ℝ | q.2 ≤ φ q.1} := rfl
  have hevInter : Y ⁻¹' s ∩ ((fun ω ↦ (Y ω, U ω)) ⁻¹' {q : ℝ × ℝ | q.2 ≤ φ q.1}) =
      (fun ω ↦ (Y ω, U ω)) ⁻¹' ({q : ℝ × ℝ | q.2 ≤ φ q.1} ∩ Prod.fst ⁻¹' s) := by
    ext ω; simp [and_comm]
  rw [Measure.map_apply_of_aemeasurable hae hs, ProbabilityTheory.cond, smul_apply, smul_eq_mul,
    hevA, Measure.restrict_apply₀' (hprod.aemeasurable.nullMeasurable hA), hevInter,
    ← Measure.map_apply_of_aemeasurable hprod.aemeasurable hA,
    ← Measure.map_apply_of_aemeasurable hprod.aemeasurable (hA.inter (hs.preimage measurable_fst)),
    hprod.map_eq, huniv, rejection_prod_inter_eq' hV hf_meas hg_meas hg_nn hφ_meas hφ_bound hfac hs,
    ← mul_assoc, ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top, one_mul]

/-- Single-iteration acceptance probability $1 / V_2^*$ for Algorithm `M3` ($\gamma \ge 2$). -/
theorem m3AcceptProb_eq {β : ℝ} {γ : ℕ} (hγ : 2 ≤ γ) {η : ℝ} (hη : 1 < η) (hβ : β < (γ : ℝ)) :
    ((igaBignamiMixMeasure β γ η).prod (TauCeti.Probability.uniformMeasure 0 1)).real
        {q : ℝ × ℝ | q.2 ≤ igaM3AcceptRatio γ q.1} = 1 / igaBignamiV2Star β γ η := by
  have h1γ : 1 ≤ γ := by omega
  have _ : IsProbabilityMeasure (igaMixMeasure β (γ : ℝ) 1 η) :=
    isProbabilityMeasure_igaMixMeasure (Nat.cast_pos.mpr h1γ) one_pos hη (by simpa using hβ)
  rw [igaBignamiMixMeasure_def]
  exact rejection_acceptProb_eq' (igaBignamiV2Star_pos β h1γ hη)
    (measurable_igaMixPDF β (γ : ℝ) 1 η)
    (igaMixMeasure_def β (γ : ℝ) 1 η ▸ isProbabilityMeasure_igaMixMeasure (Nat.cast_pos.mpr h1γ)
      one_pos hη (by simpa using hβ))
    (measurable_igaBignamiMixPDF β γ η) (igaBignamiMixPDF_nonneg β γ hη)
    (measurable_igaM3AcceptRatio γ)
    (ae_of_all _ fun y ↦ ⟨igaM3AcceptRatio_nonneg γ y, igaM3AcceptRatio_le_one h1γ y⟩)
    (igaMixPDF_eq_bignami_mul_acceptRatio h1γ hη hβ)

/-- Algorithm `M3`: for integer $\gamma \ge 2$, $\eta > 1$, $\beta < \gamma$, if
$Y \sim \tilde{m}_{\beta,\gamma,1,\eta}$ and $U \sim U(0, 1)$ are independent, then conditional
on $U \le \varphi_2^*(Y)$, $Y$ has law `igaMixMeasure β γ 1 η`. -/
theorem hasLaw_m3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y U : Ω → ℝ}
    {β : ℝ} {γ : ℕ} (hγ : 2 ≤ γ) {η : ℝ} (hη : 1 < η) (hβ : β < (γ : ℝ))
    (hYU : IndepFun Y U P) (hY : HasLaw Y (igaBignamiMixMeasure β γ η) P)
    (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P) :
    HasLaw Y (igaMixMeasure β (γ : ℝ) 1 η) (P[|{ω | U ω ≤ igaM3AcceptRatio γ (Y ω)}]) := by
  have h1γ : 1 ≤ γ := by omega
  rw [igaMixMeasure_def]
  exact rejection_hasLaw_cond' (igaBignamiV2Star_pos β h1γ hη)
    (measurable_igaMixPDF β (γ : ℝ) 1 η)
    (igaMixMeasure_def β (γ : ℝ) 1 η ▸ isProbabilityMeasure_igaMixMeasure (Nat.cast_pos.mpr h1γ)
      one_pos hη (by simpa using hβ))
    (measurable_igaBignamiMixPDF β γ η) (igaBignamiMixPDF_nonneg β γ hη)
    (igaBignamiMixMeasure_def β γ η ▸ isProbabilityMeasure_igaBignamiMixMeasure β γ hη)
    (measurable_igaM3AcceptRatio γ)
    (ae_of_all _ fun y ↦ ⟨igaM3AcceptRatio_nonneg γ y, igaM3AcceptRatio_le_one h1γ y⟩)
    (igaMixPDF_eq_bignami_mul_acceptRatio h1γ hη hβ)
    hYU (by rwa [← igaBignamiMixMeasure_def]) hU

/-- Small-$\eta$ acceptance-rate limit $1 / V_2^* \to 0$ as $\eta \downarrow 1$ for Algorithm `M3`
($\gamma \ge 2$). -/
theorem tendsto_m3AcceptProb_zero (β : ℝ) {γ : ℕ} (hγ : 2 ≤ γ) :
    Tendsto (fun η ↦ 1 / igaBignamiV2Star β γ η) (𝓝[>] 1) (𝓝 0) := by
  have h1γ : 1 ≤ γ := by omega
  have hγ_gt : (1 : ℝ) < (γ : ℝ) := by exact_mod_cast hγ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_m1AltAcceptProb_zero β hγ_gt) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with η (hη : 1 < η)
    exact div_nonneg zero_le_one (igaBignamiV2Star_pos β h1γ hη).le
  · filter_upwards [self_mem_nhdsWithin] with η (hη : 1 < η)
    have hK_pos : 0 < igaConstKStar β (γ : ℝ) 1 η :=
      igaConstKStar_pos β 1 (Nat.cast_pos.mpr h1γ) hη
    have hq_pos : 0 < rpowQuot η β := rpowQuot_pos hη β
    have hle_sum : rpowQuot η β ≤
        ∑ k ∈ Finset.range ((γ - 1) / 2 + 1), igaHStar (2 * k) β γ η := by
      have h0 := Finset.single_le_sum (f := fun k ↦ igaHStar (2 * k) β γ η)
        (fun k _ ↦ igaHStar_nonneg (2 * k) β γ hη)
        (Finset.mem_range.mpr (Nat.succ_pos ((γ - 1) / 2)))
      simpa [igaHStar_apply] using h0
    rw [igaBignamiV2Star_def, igaM1AltEnvelope_def, one_div_div, one_div, mul_inv, inv_inv,
      ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hK_pos.le hq_pos hle_sum

end Papers.arxiv_2203_00635
