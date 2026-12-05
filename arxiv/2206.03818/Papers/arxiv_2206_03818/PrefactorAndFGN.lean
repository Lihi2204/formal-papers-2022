module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Balcerek, Krzysztof Burnecki,
   Samudrajit Thapa, Agnieszka Wyłomańska, Aleksei Chechkin, "Fractional Brownian motion with
   random Hurst exponent: accelerating diffusion and persistence transitions", arXiv:2206.03818
   (v1), https://arxiv.org/abs/2206.03818v1, DOI: https://doi.org/10.1063/5.0101913. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Malliavin.IsonormalChaos.Basic
public import PaperLib.Probability.StochasticProcess.TwoSidedFbm
public import Papers.arxiv_2206_03818.Defs

import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Brownian
import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Modification
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Moments.Covariance

/-!
# Mandelbrot–van Ness Prefactor, Appendix A Derivation, and Fractional Gaussian Noise

Formalization of Section 2 (ll. 159–199) and Appendix A (`\label{appA}`, ll. 858–904) of
Balcerek et al. (`arXiv:2206.03818v1`):

1. **Two-sided Brownian extension** (Eq. on ll. 168–173): evaluation, zero mean, variance
   `|t|`, covariance `twoSidedFbmCov (1 / 2) s t`, and `IsTwoSidedFBM (1 / 2)` for
   `twoSidedBrownianExt B₁ B₂`.
2. **Appendix A derivation of `A_H`** (`\label{appA}`, `\label{eq-msd-a1}`–`\label{eq-msd-a2}`,
   Eq. (A6)) and **Mandelbrot–van Ness representation**: `L²(ℝ)` membership
   and scaling of `mandelbrotVanNessKernel`, asymptotic limit decomposition, exact and asymptotic
   two-fold integration by parts of `incompleteBetaTailIntegral`, Beta/Gamma/Euler-reflection
   evaluation of `fbmPrefactor`, kernel inner-product covariance, second-moment identity, and
   isonormal white-noise representation with continuous `IsFractionalBrownianMotion` modification.
3. **Self-similarity and `H = 1 / 2` Brownian correspondence** (l. 178; fractional Gaussian noise
   is formalized in `FractionalGaussianNoise.lean`).

## Main declarations

* `Papers.arxiv_2206_03818.twoSidedBrownianExt_covariance_eval`
* `Papers.arxiv_2206_03818.isTwoSidedFBM_twoSidedBrownianExt`
* `Papers.arxiv_2206_03818.memLp_mandelbrotVanNessKernel`
* `Papers.arxiv_2206_03818.integral_mandelbrotVanNessKernel_sq`
* `Papers.arxiv_2206_03818.tendsto_incompleteBetaTailIntegral_decomp`
* `Papers.arxiv_2206_03818.incompleteBetaTailIntegral_eq_dera3_counterexample`
* `Papers.arxiv_2206_03818.incompleteBetaTailIntegral_eq_exact_ibp`
* `Papers.arxiv_2206_03818.tendsto_incompleteBetaTailIntegral_sub_asymptotic`
* `Papers.arxiv_2206_03818.kernelDiff_sq_integral_eq_beta`
* `Papers.arxiv_2206_03818.beta_prefactor_eq_gamma_div_sin`
* `Papers.arxiv_2206_03818.fbmPrefactor_sq_mul_integral_kernel_mul`
* `Papers.arxiv_2206_03818.mandelbrotVanNessIntegral`
* `Papers.arxiv_2206_03818.mandelbrotVanNessIntegral_integral_sq`
* `Papers.arxiv_2206_03818.exists_isFractionalBrownianMotion_mandelbrotVanNessIntegral`
* `Papers.arxiv_2206_03818.isFractionalBrownianMotion_selfSimilar_finDim`
* `Papers.arxiv_2206_03818.isBrownianReal_iff_isFractionalBrownianMotion_half`

## Source correspondence

Compiled source `Chaos_text.tex` (`arXiv:2206.03818v1`):
* Section 2, ll. 163–178: two-sided Brownian extension, Mandelbrot–van Ness
  integral, self-similarity, and `H = 1 / 2` Brownian case.
* Appendix A (`\label{appA}`, ll. 858–904): `\label{eq-msd-a1}`–`\label{eq-msd-a2}` and Eq. (A6).

## Formalization notes

In `Chaos_text.tex` (`arXiv:2206.03818v1`), Appendix A
`\label{eq-dera3}` (ll. 884–886) writes a finite-`a` equality for `incompleteBetaTailIntegral a H`
omitting `O(a ^ (2 * H - 2))` boundary terms (Note 1 in `Papers/arxiv_2206_03818/README.md`,
`## Formalization Notes`); at `H = 1 / 2`, `a = 1`, the left side equals `1` while the right side
equals `5 / 4` (`incompleteBetaTailIntegral_eq_dera3_counterexample`). The exact finite-`a`
formula (`incompleteBetaTailIntegral_eq_exact_ibp`) and its `a → ∞` asymptotic limit
(`tendsto_incompleteBetaTailIntegral_sub_asymptotic`), which suffices for `\label{eq-dera4}`,
are proved in Section 2 below.
-/

public section

namespace Papers.arxiv_2206_03818

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### 1. Two-sided Brownian extension (ll. 168–173) -/

section TwoSidedBrownian

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {B₁ B₂ : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- Evaluation of `twoSidedBrownianExt B₁ B₂` at positive times `t > 0`. -/
theorem twoSidedBrownianExt_pos {t : ℝ} (ht : 0 < t) (ω : Ω) :
    twoSidedBrownianExt B₁ B₂ t ω = B₁ t.toNNReal ω := by
  simp [twoSidedBrownianExt_apply, ht]

/-- Evaluation of `twoSidedBrownianExt B₁ B₂` at nonpositive times `t ≤ 0`. -/
theorem twoSidedBrownianExt_nonpos {t : ℝ} (ht : t ≤ 0) (ω : Ω) :
    twoSidedBrownianExt B₁ B₂ t ω = B₂ (-t).toNNReal ω := by
  simp [twoSidedBrownianExt_apply, not_lt.mpr ht]

/-- Evaluation of `twoSidedBrownianExt B₁ B₂` at `t = 0`. -/
theorem twoSidedBrownianExt_zero (ω : Ω) :
    twoSidedBrownianExt B₁ B₂ 0 ω = B₂ 0 ω := by
  simp [twoSidedBrownianExt_apply]

/-- For two Brownian motions `B₁, B₂`, `twoSidedBrownianExt B₁ B₂ t` is centered (`𝔼 = 0`). -/
theorem twoSidedBrownianExt_integral_eval (hB₁ : IsBrownianReal B₁ P)
    (hB₂ : IsBrownianReal B₂ P) (t : ℝ) :
    ∫ ω, twoSidedBrownianExt B₁ B₂ t ω ∂P = 0 := by
  by_cases ht : 0 < t
  · simp_rw [twoSidedBrownianExt_pos ht]; exact hB₁.integral_eval t.toNNReal
  · simp_rw [twoSidedBrownianExt_nonpos (not_lt.mp ht)]; exact hB₂.integral_eval (-t).toNNReal

/-- For two Brownian motions `B₁, B₂`, `Var[twoSidedBrownianExt B₁ B₂ t; P] = |t|`. -/
theorem twoSidedBrownianExt_variance_eval (hB₁ : IsBrownianReal B₁ P)
    (hB₂ : IsBrownianReal B₂ P) (t : ℝ) :
    Var[twoSidedBrownianExt B₁ B₂ t; P] = |t| := by
  have hvar (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (r : ℝ≥0) :
      Var[B r; P] = (r : ℝ) := by
    rw [← covariance_self (hB.aemeasurable r), hB.covariance_eval r r, min_self]
  by_cases ht : 0 < t
  · have heq : twoSidedBrownianExt B₁ B₂ t = B₁ t.toNNReal := funext (twoSidedBrownianExt_pos ht)
    rw [heq, hvar B₁ hB₁ t.toNNReal, Real.coe_toNNReal t ht.le, abs_of_pos ht]
  · have hle : t ≤ 0 := not_lt.mp ht
    have heq : twoSidedBrownianExt B₁ B₂ t = B₂ (-t).toNNReal :=
      funext (twoSidedBrownianExt_nonpos hle)
    rw [heq, hvar B₂ hB₂ (-t).toNNReal, Real.coe_toNNReal (-t) (neg_nonneg.mpr hle),
      abs_of_nonpos hle]

/-- For independent Brownian motions `B₁, B₂`, `twoSidedBrownianExt B₁ B₂` has covariance
`twoSidedFbmCov (1 / 2) s t = if 0 ≤ s * t then min |s| |t| else 0`. -/
theorem twoSidedBrownianExt_covariance_eval (hB₁ : IsBrownianReal B₁ P)
    (hB₂ : IsBrownianReal B₂ P)
    (hind : IndepFun (fun ω t ↦ B₁ t ω) (fun ω t ↦ B₂ t ω) P) (s t : ℝ) :
    cov[twoSidedBrownianExt B₁ B₂ s, twoSidedBrownianExt B₁ B₂ t; P] =
      twoSidedFbmCov (1 / 2) s t := by
  have hmem₁ : ∀ r : ℝ≥0, MemLp (B₁ r) 2 P := fun r ↦
    (hB₁.isGaussianProcess.hasGaussianLaw_eval r).memLp_two
  have hmem₂ : ∀ r : ℝ≥0, MemLp (B₂ r) 2 P := fun r ↦
    (hB₂.isGaussianProcess.hasGaussianLaw_eval r).memLp_two
  have hind_pt (r₁ r₂ : ℝ≥0) : cov[B₁ r₁, B₂ r₂; P] = 0 :=
    (hind.comp (measurable_pi_apply r₁) (measurable_pi_apply r₂)).covariance_eq_zero
      (hmem₁ r₁) (hmem₂ r₂)
  rw [twoSidedFbmCov_half]
  by_cases hs : 0 < s <;> by_cases ht : 0 < t
  · have hs_eq : twoSidedBrownianExt B₁ B₂ s = B₁ s.toNNReal :=
      funext (twoSidedBrownianExt_pos hs)
    have ht_eq : twoSidedBrownianExt B₁ B₂ t = B₁ t.toNNReal :=
      funext (twoSidedBrownianExt_pos ht)
    rw [hs_eq, ht_eq, hB₁.covariance_eval, NNReal.coe_min, Real.coe_toNNReal _ hs.le,
      Real.coe_toNNReal _ ht.le, abs_of_pos hs, abs_of_pos ht,
      ite_eq_left_iff.mpr (fun h ↦ absurd (mul_nonneg hs.le ht.le) h)]
  · have htle : t ≤ 0 := not_lt.mp ht
    have hs_eq : twoSidedBrownianExt B₁ B₂ s = B₁ s.toNNReal :=
      funext (twoSidedBrownianExt_pos hs)
    have ht_eq : twoSidedBrownianExt B₁ B₂ t = B₂ (-t).toNNReal :=
      funext (twoSidedBrownianExt_nonpos htle)
    rw [hs_eq, ht_eq, hind_pt]
    split_ifs with hst
    · have ht0 : t = 0 := le_antisymm htle (nonneg_of_mul_nonneg_right hst hs)
      rw [ht0, abs_zero, min_eq_right (abs_nonneg _)]
    · rfl
  · have hsle : s ≤ 0 := not_lt.mp hs
    have hs_eq : twoSidedBrownianExt B₁ B₂ s = B₂ (-s).toNNReal :=
      funext (twoSidedBrownianExt_nonpos hsle)
    have ht_eq : twoSidedBrownianExt B₁ B₂ t = B₁ t.toNNReal :=
      funext (twoSidedBrownianExt_pos ht)
    rw [hs_eq, ht_eq, covariance_comm, hind_pt]
    split_ifs with hst
    · have hs0 : s = 0 := le_antisymm hsle (nonneg_of_mul_nonneg_left hst ht)
      rw [hs0, abs_zero, min_eq_left (abs_nonneg _)]
    · rfl
  · have hsle : s ≤ 0 := not_lt.mp hs
    have htle : t ≤ 0 := not_lt.mp ht
    have hs_eq : twoSidedBrownianExt B₁ B₂ s = B₂ (-s).toNNReal :=
      funext (twoSidedBrownianExt_nonpos hsle)
    have ht_eq : twoSidedBrownianExt B₁ B₂ t = B₂ (-t).toNNReal :=
      funext (twoSidedBrownianExt_nonpos htle)
    rw [hs_eq, ht_eq, hB₂.covariance_eval, NNReal.coe_min,
      Real.coe_toNNReal _ (neg_nonneg.mpr hsle), Real.coe_toNNReal _ (neg_nonneg.mpr htle),
      abs_of_nonpos hsle, abs_of_nonpos htle,
      ite_eq_left_iff.mpr (fun h ↦ absurd (mul_nonneg_of_nonpos_of_nonpos hsle htle) h)]

/-- Explicit `if`-branch covariance formula for `twoSidedBrownianExt B₁ B₂`. -/
theorem twoSidedBrownianExt_covariance_eval_ite (hB₁ : IsBrownianReal B₁ P)
    (hB₂ : IsBrownianReal B₂ P)
    (hind : IndepFun (fun ω t ↦ B₁ t ω) (fun ω t ↦ B₂ t ω) P) (s t : ℝ) :
    cov[twoSidedBrownianExt B₁ B₂ s, twoSidedBrownianExt B₁ B₂ t; P] =
      if 0 ≤ s * t then min |s| |t| else 0 := by
  rw [twoSidedBrownianExt_covariance_eval hB₁ hB₂ hind s t, twoSidedFbmCov_half]

/-- For independent Brownian motions `B₁, B₂`, `twoSidedBrownianExt B₁ B₂` is a two-sided
fractional Brownian motion with Hurst exponent `H = 1 / 2`. -/
theorem isTwoSidedFBM_twoSidedBrownianExt (hB₁ : IsBrownianReal B₁ P)
    (hB₂ : IsBrownianReal B₂ P)
    (hind : IndepFun (fun ω t ↦ B₁ t ω) (fun ω t ↦ B₂ t ω) P) :
    IsTwoSidedFBM (1 / 2) (twoSidedBrownianExt B₁ B₂) P where
  isGaussianProcess := by
    classical
    refine ⟨fun I ↦ ?_⟩
    let I₁ : Finset ℝ≥0 := I.image Real.toNNReal
    let I₂ : Finset ℝ≥0 := I.image (fun t : ℝ ↦ (-t).toNNReal)
    have hg₁ : HasGaussianLaw (fun ω ↦ I₁.restrict (B₁ · ω)) P :=
      hB₁.isGaussianProcess.hasGaussianLaw I₁
    have hg₂ : HasGaussianLaw (fun ω ↦ I₂.restrict (B₂ · ω)) P :=
      hB₂.isGaussianProcess.hasGaussianLaw I₂
    have hi : IndepFun (fun ω ↦ I₁.restrict (B₁ · ω)) (fun ω ↦ I₂.restrict (B₂ · ω)) P :=
      hind.comp (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
        (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
    have hprod := hi.hasGaussianLaw hg₁ hg₂
    let L : (I₁ → ℝ) × (I₂ → ℝ) →L[ℝ] (I → ℝ) :=
      { toLinearMap :=
          { toFun := fun p i ↦
              if 0 < i.1 then p.1 ⟨i.1.toNNReal, Finset.mem_image_of_mem _ i.2⟩
              else p.2 ⟨(-i.1).toNNReal, Finset.mem_image_of_mem _ i.2⟩
            map_add' := fun p q ↦ by ext i; dsimp; split_ifs <;> rfl
            map_smul' := fun c p ↦ by ext i; dsimp; split_ifs <;> rfl }
        cont := continuous_pi fun i ↦ by
          split_ifs
          · exact (continuous_apply _).comp continuous_fst
          · exact (continuous_apply _).comp continuous_snd }
    refine (hprod.map L).congr (.of_forall fun ω ↦ ?_)
    ext i
    simp [L, twoSidedBrownianExt_apply]
  integral_eval := twoSidedBrownianExt_integral_eval hB₁ hB₂
  covariance_eval := twoSidedBrownianExt_covariance_eval hB₁ hB₂ hind
  ae_continuous := by
    filter_upwards [hB₁.cont, hB₂.cont, hB₁.eval_zero_ae_eq_zero,
      hB₂.eval_zero_ae_eq_zero] with ω h₁ h₂ h10 h20
    have hpos : ContinuousOn (fun t : ℝ ↦ twoSidedBrownianExt B₁ B₂ t ω) (Set.Ici 0) := by
      have h1_nn : ContinuousOn (fun t : ℝ ↦ B₁ t.toNNReal ω) (Set.Ici 0) :=
        (h₁.comp continuous_real_toNNReal).continuousOn
      refine h1_nn.congr fun t ht ↦ ?_
      rcases lt_or_eq_of_le (Set.mem_Ici.mp ht) with hpos | rfl
      · exact twoSidedBrownianExt_pos hpos ω
      · simp [h10, h20]
    have hneg : ContinuousOn (fun t : ℝ ↦ twoSidedBrownianExt B₁ B₂ t ω) (Set.Iic 0) := by
      have h2_nn : ContinuousOn (fun t : ℝ ↦ B₂ (-t).toNNReal ω) (Set.Iic 0) :=
        (h₂.comp (continuous_real_toNNReal.comp continuous_neg)).continuousOn
      refine h2_nn.congr fun t ht ↦ twoSidedBrownianExt_nonpos (Set.mem_Iic.mp ht) ω
    rw [← continuousOn_univ, ← Set.Iic_union_Ici (a := (0 : ℝ))]
    exact hneg.union_of_isClosed hpos isClosed_Iic isClosed_Ici

end TwoSidedBrownian

/-! ### 2. Appendix A derivation of `A_H` and Mandelbrot–van Ness integral -/

section AppendixADerivation

private noncomputable def kTail (H u : ℝ) : ℝ :=
  (1 + u) ^ (H - 1 / 2) - u ^ (H - 1 / 2)

private noncomputable def ibpComb (H u : ℝ) : ℝ :=
  u * kTail H u ^ 2 + u * (1 + u) ^ (2 * H - 2) - u ^ (H + 1 / 2) * (1 + u) ^ (H - 3 / 2)

private lemma mvt_kernelDiff_bound {H : ℝ} (hH1 : H < 1) {u : ℝ} (hu : 0 < u) :
    |kTail H u| ≤ |H - 1 / 2| * u ^ (H - 3 / 2) := by
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x (hx : x ∈ Set.Icc u (u + 1)) ↦
      (Real.hasDerivAt_rpow_const (p := H - 1 / 2)
        (Or.inl (hu.trans_le hx.1).ne')).hasDerivWithinAt)
    (fun x (hx : x ∈ Set.Icc u (u + 1)) ↦ by
      have hx0 : 0 < x := hu.trans_le hx.1
      rw [Real.norm_eq_abs, abs_mul, show H - 1 / 2 - 1 = H - 3 / 2 by ring,
        abs_of_nonneg (Real.rpow_nonneg hx0.le _)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hu hx.1 (by linarith)) (abs_nonneg _))
    (convex_Icc u (u + 1)) ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
  simpa [kTail, add_comm 1 u, Real.norm_eq_abs] using hmvt

/-- At `t = 0`, `mandelbrotVanNessKernel H 0` vanishes identically. -/
theorem mandelbrotVanNessKernel_zero (H u : ℝ) : mandelbrotVanNessKernel H 0 u = 0 := by
  rw [mandelbrotVanNessKernel_apply]
  split_ifs with h1 h2
  · rw [zero_sub, sub_self]
  · exfalso; linarith
  · rfl

/-- Integrability on `(0, ∞)` of the squared kernel tail `((1 + u)^(H - 1/2) - u^(H - 1/2))^2`
for `0 < H < 1`. -/
theorem integrableOn_kernelDiff_sq_Ioi {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) :
    IntegrableOn (fun u : ℝ ↦ ((1 + u) ^ (H - 1 / 2) - u ^ (H - 1 / 2)) ^ 2)
      (Set.Ioi 0) := by
  have hmeas : AEStronglyMeasurable
      (fun u : ℝ ↦ ((1 + u) ^ (H - 1 / 2) - u ^ (H - 1 / 2)) ^ 2) volume := by fun_prop
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · refine IntegrableOn.congr_set_ae (t := Set.Ioo 0 1) ?_ Ioo_ae_eq_Ioc.symm
    have h1 : IntegrableOn (fun u : ℝ ↦ (1 + u) ^ (2 * H - 1)) (Set.Ioo 0 1) :=
      (ContinuousOn.rpow_const (by fun_prop) (fun u hu ↦
        Or.inl (by linarith [hu.1]))).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have h2 : IntegrableOn (fun u : ℝ ↦ u ^ (2 * H - 1)) (Set.Ioo 0 1) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)
    refine ((h1.add h2).const_mul 2).mono' (hmeas.mono_measure Measure.restrict_le_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hu0 : 0 < u := hu.1
    have hsq1 : (1 + u) ^ (2 * H - 1) = ((1 + u) ^ (H - 1 / 2)) ^ 2 := by
      rw [sq, ← Real.rpow_add (by linarith)]; congr 1; ring
    have hsq2 : u ^ (2 * H - 1) = (u ^ (H - 1 / 2)) ^ 2 := by
      rw [sq, ← Real.rpow_add hu0]; congr 1; ring
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    change ((1 + u) ^ (H - 1 / 2) - u ^ (H - 1 / 2)) ^ 2 ≤
      2 * ((1 + u) ^ (2 * H - 1) + u ^ (2 * H - 1))
    rw [hsq1, hsq2]
    nlinarith [sq_nonneg ((1 + u) ^ (H - 1 / 2) + u ^ (H - 1 / 2))]
  · have hdom : IntegrableOn (fun u : ℝ ↦ (H - 1 / 2) ^ 2 * u ^ (2 * H - 3)) (Set.Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul _
    refine hdom.mono' (hmeas.mono_measure Measure.restrict_le_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := zero_lt_one.trans hu
    have hb := mvt_kernelDiff_bound hH1 hu0
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    calc |kTail H u| ^ 2
        ≤ (|H - 1 / 2| * u ^ (H - 3 / 2)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
      _ = (H - 1 / 2) ^ 2 * u ^ (2 * H - 3) := by
          rw [mul_pow, sq_abs, sq (u ^ (H - 3 / 2)), ← Real.rpow_add hu0]; congr 2; ring

/-- For `0 < H < 1` and `0 ≤ t`, the Mandelbrot–van Ness kernel belongs to `L²(ℝ)`. -/
theorem memLp_mandelbrotVanNessKernel {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    {t : ℝ} (ht : 0 ≤ t) :
    MemLp (mandelbrotVanNessKernel H t) 2 (volume : Measure ℝ) := by
  have hmeas : Measurable (mandelbrotVanNessKernel H t) := by
    have heq : mandelbrotVanNessKernel H t = fun u ↦
        if u ≤ 0 then (t - u) ^ (H - 1 / 2) - (-u) ^ (H - 1 / 2)
        else if u < t then (t - u) ^ (H - 1 / 2)
        else 0 := funext (mandelbrotVanNessKernel_apply H t)
    rw [heq]
    refine Measurable.ite measurableSet_Iic (by fun_prop)
      (Measurable.ite measurableSet_Iio (by fun_prop) measurable_const)
  rw [memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable]
  rcases ht.eq_or_lt with rfl | ht0
  · simp_rw [mandelbrotVanNessKernel_zero, zero_pow two_ne_zero]; exact integrable_zero _ _ _
  · have htail := integrableOn_kernelDiff_sq_Ioi hH0 hH1
    have hcomp : IntegrableOn
        (fun v : ℝ ↦ t ^ (2 * H - 1) *
          ((1 + t⁻¹ * v) ^ (H - 1 / 2) - (t⁻¹ * v) ^ (H - 1 / 2)) ^ 2) (Set.Ioi 0) := by
      have h' := (integrableOn_Ioi_comp_mul_left_iff
        (fun u : ℝ ↦ ((1 + u) ^ (H - 1 / 2) - u ^ (H - 1 / 2)) ^ 2) 0
        (inv_pos.mpr ht0)).mpr (by simpa [mul_zero] using htail)
      exact h'.const_mul (t ^ (2 * H - 1))
    have hneg : IntegrableOn (fun u : ℝ ↦ (mandelbrotVanNessKernel H t u) ^ 2) (Set.Iic 0) := by
      have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
      have himg : IntegrableOn
          (fun u : ℝ ↦ t ^ (2 * H - 1) *
            ((1 + t⁻¹ * (-u)) ^ (H - 1 / 2) - (t⁻¹ * (-u)) ^ (H - 1 / 2)) ^ 2)
          (Set.Iio 0) := by
        have hpre : ((fun u : ℝ ↦ -u) ⁻¹' Set.Ioi 0) = Set.Iio 0 := by ext u; simp
        rw [← hpre]
        exact (hmp.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr
          hcomp
      refine (himg.congr_set_ae Iio_ae_eq_Iic.symm).congr_fun (fun u hu ↦ ?_) measurableSet_Iic
      have hu0 : 0 ≤ -u := neg_nonneg.mpr (Set.mem_Iic.mp hu)
      rw [mandelbrotVanNessKernel_apply,
        ite_eq_left_iff.mpr (fun h ↦ absurd (Set.mem_Iic.mp hu) h)]
      have hpow1 : (t - u) ^ (H - 1 / 2) = t ^ (H - 1 / 2) * (1 + t⁻¹ * (-u)) ^ (H - 1 / 2) := by
        rw [← Real.mul_rpow ht0.le (by positivity)]; congr 1; field_simp; ring
      have hpow2 : (-u) ^ (H - 1 / 2) = t ^ (H - 1 / 2) * (t⁻¹ * (-u)) ^ (H - 1 / 2) := by
        rw [← Real.mul_rpow ht0.le (by positivity)]; congr 1; field_simp
      rw [hpow1, hpow2, ← mul_sub, mul_pow, sq (t ^ (H - 1 / 2)), ← Real.rpow_add ht0,
        show H - 1 / 2 + (H - 1 / 2) = 2 * H - 1 by ring]
    have hmid : IntegrableOn (fun u : ℝ ↦ (mandelbrotVanNessKernel H t u) ^ 2) (Set.Ioo 0 t) := by
      have hint_int : IntervalIntegrable (fun u : ℝ ↦ (t - u) ^ (2 * H - 1)) volume 0 t := by
        have hi : IntervalIntegrable (fun v : ℝ ↦ v ^ (2 * H - 1)) volume 0 t :=
          intervalIntegral.intervalIntegrable_rpow' (by linarith)
        simpa [sub_self, sub_zero] using (hi.comp_sub_left t).symm
      refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht0.le).mp hint_int).congr_fun
        (fun u hu ↦ ?_) measurableSet_Ioo
      rw [mandelbrotVanNessKernel_apply]
      split_ifs with h1 h2
      · exfalso; linarith [hu.1]
      · rw [sq, ← Real.rpow_add (sub_pos.mpr hu.2),
          show H - 1 / 2 + (H - 1 / 2) = 2 * H - 1 by ring]
      · exact absurd hu.2 h2
    have hhi : IntegrableOn (fun u : ℝ ↦ (mandelbrotVanNessKernel H t u) ^ 2) (Set.Ici t) := by
      refine (integrableOn_zero (μ := volume) (s := Set.Ici t)).congr_fun (fun u hu ↦ ?_)
        measurableSet_Ici
      rw [mandelbrotVanNessKernel_apply]
      split_ifs with h1 h2
      · exfalso; linarith [ht0, Set.mem_Ici.mp hu]
      · exfalso; linarith [Set.mem_Ici.mp hu]
      · rw [zero_pow two_ne_zero]
    have hpos_part :
        IntegrableOn (fun u : ℝ ↦ (mandelbrotVanNessKernel H t u) ^ 2) (Set.Ioi 0) := by
      have hunion : Set.Ioi (0 : ℝ) = Set.Ioo 0 t ∪ Set.Ici t := by
        ext u; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
        exact ⟨fun hu ↦ (lt_or_ge u t).imp (fun h ↦ ⟨hu, h⟩) id,
          fun h ↦ h.elim And.left ht0.trans_le⟩
      rw [hunion]; exact hmid.union hhi
    rw [← integrableOn_univ, show (Set.univ : Set ℝ) = Set.Iic 0 ∪ Set.Ioi 0 by ext u; simp]
    exact hneg.union hpos_part

/-- Appendix A scaling identity: for `0 < H < 1` and `0 ≤ t`,
`∫ u, (mandelbrotVanNessKernel H t u) ^ 2 = t ^ (2 * H) * (1 / (2 * H) + ∫_{u>0} kTail H u ^ 2)`.
-/
theorem integral_mandelbrotVanNessKernel_sq {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ u : ℝ, (mandelbrotVanNessKernel H t u) ^ 2 =
      t ^ (2 * H) * (1 / (2 * H) +
        ∫ u in Set.Ioi (0 : ℝ), ((1 + u) ^ (H - 1 / 2) - u ^ (H - 1 / 2)) ^ 2) := by
  rcases ht.eq_or_lt with rfl | ht0
  · simp_rw [mandelbrotVanNessKernel_zero, zero_pow two_ne_zero, integral_zero]
    rw [Real.zero_rpow (by positivity), zero_mul]
  · have hmem := memLp_mandelbrotVanNessKernel hH0 hH1 ht0.le
    have hint : Integrable (fun u : ℝ ↦ mandelbrotVanNessKernel H t u ^ 2) :=
      (memLp_two_iff_integrable_sq hmem.aestronglyMeasurable).mp hmem
    have hsplit1 : (∫ u : ℝ, mandelbrotVanNessKernel H t u ^ 2) =
        (∫ u in Set.Iic 0, mandelbrotVanNessKernel H t u ^ 2) +
          ∫ u in Set.Ioi 0, mandelbrotVanNessKernel H t u ^ 2 := by
      rw [← integral_add_compl measurableSet_Iic hint, Set.compl_Iic]
    have hsplit2 : (∫ u in Set.Ioi 0, mandelbrotVanNessKernel H t u ^ 2) =
        (∫ u in Set.Ioc 0 t, mandelbrotVanNessKernel H t u ^ 2) +
          ∫ u in Set.Ioi t, mandelbrotVanNessKernel H t u ^ 2 := by
      rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        hint.integrableOn hint.integrableOn, Set.Ioc_union_Ioi_eq_Ioi ht0.le]
    have hhi : (∫ u in Set.Ioi t, mandelbrotVanNessKernel H t u ^ 2) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ ?_
      rw [mandelbrotVanNessKernel_apply]
      split_ifs <;> first | (exfalso; linarith [ht0, Set.mem_Ioi.mp hu]) | simp
    have hmid : (∫ u in Set.Ioc 0 t, mandelbrotVanNessKernel H t u ^ 2) =
        t ^ (2 * H) * (1 / (2 * H)) := by
      have hcongr : (∫ u in Set.Ioc 0 t, mandelbrotVanNessKernel H t u ^ 2) =
          ∫ u in Set.Ioc 0 t, (t - u) ^ (2 * H - 1) := by
        rw [setIntegral_congr_set Ioo_ae_eq_Ioc.symm,
          setIntegral_congr_set (f := fun u ↦ (t - u) ^ (2 * H - 1)) Ioo_ae_eq_Ioc.symm]
        refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
        rw [mandelbrotVanNessKernel_apply]
        split_ifs with h1 h2
        · exfalso; linarith [hu.1]
        · rw [sq, ← Real.rpow_add (sub_pos.mpr hu.2)]; congr 1; ring
        · exact absurd hu.2 h2
      rw [hcongr, ← intervalIntegral.integral_of_le ht0.le,
        intervalIntegral.integral_comp_sub_left (fun v ↦ v ^ (2 * H - 1)) t, sub_self, sub_zero,
        integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero]
      have hexp : 2 * H - 1 + 1 = 2 * H := by ring
      rw [hexp]; ring
    have hneg : (∫ u in Set.Iic 0, mandelbrotVanNessKernel H t u ^ 2) =
        t ^ (2 * H) *
          ∫ u in Set.Ioi (0 : ℝ), ((1 + u) ^ (H - 1 / 2) - u ^ (H - 1 / 2)) ^ 2 := by
      have hcongr : (∫ u in Set.Iic 0, mandelbrotVanNessKernel H t u ^ 2) =
          ∫ u in Set.Iic 0, t ^ (2 * H - 1) *
            ((1 + t⁻¹ * (-u)) ^ (H - 1 / 2) - (t⁻¹ * (-u)) ^ (H - 1 / 2)) ^ 2 := by
        refine setIntegral_congr_fun measurableSet_Iic fun u hu ↦ ?_
        have hu0 : 0 ≤ -u := neg_nonneg.mpr (Set.mem_Iic.mp hu)
        rw [mandelbrotVanNessKernel_apply,
          ite_eq_left_iff.mpr (fun h ↦ absurd (Set.mem_Iic.mp hu) h)]
        have hpow1 : (t - u) ^ (H - 1 / 2) =
            t ^ (H - 1 / 2) * (1 + t⁻¹ * (-u)) ^ (H - 1 / 2) := by
          rw [← Real.mul_rpow ht0.le (by positivity)]; congr 1; field_simp; ring
        have hpow2 : (-u) ^ (H - 1 / 2) = t ^ (H - 1 / 2) * (t⁻¹ * (-u)) ^ (H - 1 / 2) := by
          rw [← Real.mul_rpow ht0.le (by positivity)]; congr 1; field_simp
        rw [hpow1, hpow2, ← mul_sub, mul_pow, sq (t ^ (H - 1 / 2)), ← Real.rpow_add ht0]
        congr 2; ring
      rw [hcongr, integral_comp_neg_Iic (0 : ℝ) (fun v ↦ t ^ (2 * H - 1) *
          ((1 + t⁻¹ * v) ^ (H - 1 / 2) - (t⁻¹ * v) ^ (H - 1 / 2)) ^ 2),
        neg_zero, integral_const_mul, MeasureTheory.integral_comp_mul_left_Ioi
          (fun w ↦ ((1 + w) ^ (H - 1 / 2) - w ^ (H - 1 / 2)) ^ 2) 0 (inv_pos.mpr ht0),
        mul_zero, inv_inv, smul_eq_mul, ← mul_assoc, ← Real.rpow_add_one ht0.ne']
      congr 2; ring
    rw [hsplit1, hsplit2, hhi, add_zero, hmid, hneg, ← mul_add, add_comm]

private lemma tendsto_one_add_rpow_sub_linear {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) :
    Tendsto (fun a : ℝ ↦ (1 + a) ^ (2 * H) - a ^ (2 * H) - 2 * H * a ^ (2 * H - 1))
      atTop (𝓝 0) := by
  have hbound : ∀ᶠ a : ℝ in atTop,
      |(1 + a) ^ (2 * H) - a ^ (2 * H) - 2 * H * a ^ (2 * H - 1)| ≤
        2 * H * |2 * H - 1| * a ^ (2 * H - 2) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    have hd1 : ∀ x ∈ Set.Ioo a (a + 1),
        HasDerivAt (fun u : ℝ ↦ u ^ (2 * H)) (2 * H * x ^ (2 * H - 1)) x := fun x hx ↦ by
      simpa using Real.hasDerivAt_rpow_const (Or.inl (ha.trans hx.1).ne') (p := 2 * H)
    obtain ⟨c, ⟨hc0, hc1⟩, hc⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ ↦ u ^ (2 * H))
      (fun u : ℝ ↦ 2 * H * u ^ (2 * H - 1)) (by linarith : a < a + 1)
      ((Real.continuous_rpow_const (by positivity)).continuousOn) hd1
    have hd2 : ∀ x ∈ Set.Ioo a c,
        HasDerivAt (fun u : ℝ ↦ u ^ (2 * H - 1)) ((2 * H - 1) * x ^ (2 * H - 2)) x := fun x hx ↦ by
      refine (Real.hasDerivAt_rpow_const (Or.inl (ha.trans hx.1).ne')
        (p := 2 * H - 1)).congr_deriv ?_
      rw [show 2 * H - 1 - 1 = 2 * H - 2 by ring]
    obtain ⟨d, ⟨hd_lo, _⟩, hd⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ ↦ u ^ (2 * H - 1))
      (fun u : ℝ ↦ (2 * H - 1) * u ^ (2 * H - 2)) hc0
      (ContinuousOn.rpow_const (by fun_prop) fun u hu ↦ Or.inl (ha.trans_le hu.1).ne') hd2
    have h1 : (1 + a) ^ (2 * H) - a ^ (2 * H) = 2 * H * c ^ (2 * H - 1) := by
      rw [add_comm 1 a]; simpa using hc.symm
    have h2 : c ^ (2 * H - 1) - a ^ (2 * H - 1) = (2 * H - 1) * d ^ (2 * H - 2) * (c - a) :=
      (div_eq_iff (sub_ne_zero.mpr hc0.ne')).mp hd.symm
    have hfac : (1 + a) ^ (2 * H) - a ^ (2 * H) - 2 * H * a ^ (2 * H - 1) =
        2 * H * (2 * H - 1) * d ^ (2 * H - 2) * (c - a) := by
      rw [h1, ← mul_sub, h2]; ring
    rw [hfac, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity),
      abs_of_pos (Real.rpow_pos_of_pos (ha.trans hd_lo) _), abs_of_pos (sub_pos.mpr hc0)]
    have hdp : d ^ (2 * H - 2) ≤ a ^ (2 * H - 2) :=
      Real.rpow_le_rpow_of_nonpos ha hd_lo.le (by linarith)
    have hca : c - a ≤ 1 := by linarith
    calc 2 * H * |2 * H - 1| * d ^ (2 * H - 2) * (c - a)
        ≤ 2 * H * |2 * H - 1| * a ^ (2 * H - 2) * 1 := by gcongr
      _ = 2 * H * |2 * H - 1| * a ^ (2 * H - 2) := mul_one _
  have hlim : Tendsto (fun a : ℝ ↦ 2 * H * |2 * H - 1| * a ^ (2 * H - 2)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun a : ℝ ↦ a ^ (2 * H - 2)) atTop (𝓝 0) := by
      simpa only [neg_sub] using tendsto_rpow_neg_atTop (show 0 < 2 - 2 * H by linarith)
    simpa using hpow.const_mul (2 * H * |2 * H - 1|)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (.of_forall fun _ ↦ abs_nonneg _) hbound)

private lemma rpow_mul_one_add_inv_rpow {u a b : ℝ} (hu : 0 < u) :
    u ^ a * (1 + 1 / u) ^ b = u ^ (a - b) * (1 + u) ^ b := by
  have hfrac : 1 + 1 / u = (1 + u) * u⁻¹ := by
    rw [one_div, add_mul, mul_inv_cancel₀ hu.ne', one_mul, add_comm]
  rw [hfrac, Real.mul_rpow (by linarith) (inv_pos.mpr hu).le, Real.inv_rpow hu.le,
    ← Real.rpow_neg hu.le, mul_comm (u ^ a) _, mul_assoc, ← Real.rpow_add hu,
    mul_comm _ ((1 + u) ^ b), sub_eq_add_neg]
  congr 2; ring

private lemma intervalIntegrable_incompleteBetaTail {H : ℝ} (hH0 : 0 < H) {a : ℝ} (ha : 0 ≤ a) :
    IntervalIntegrable (fun u : ℝ ↦ u ^ (2 * H - 1) * (1 + 1 / u) ^ (H - 1 / 2)) volume 0 a := by
  have hint : IntervalIntegrable (fun u : ℝ ↦ u ^ (H - 1 / 2) * (1 + u) ^ (H - 1 / 2))
      volume 0 a :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := a) (by linarith)).mul_continuousOn
      ((continuousOn_const.add continuousOn_id).rpow_const fun u hu ↦ by
        rw [Set.uIcc_of_le ha] at hu; exact Or.inl (by dsimp; linarith [hu.1]))
  refine hint.congr (fun u hu ↦ ?_)
  rw [Set.uIoc_of_le ha] at hu
  rw [rpow_mul_one_add_inv_rpow hu.1, show 2 * H - 1 - (H - 1 / 2) = H - 1 / 2 by ring]

private lemma intervalIntegral_kernelDiff_sq_eq {H : ℝ} (hH0 : 0 < H) {a : ℝ} (ha : 0 ≤ a) :
    1 / (2 * H) + ∫ u in (0 : ℝ)..a, ((1 + u) ^ (H - 1 / 2) - u ^ (H - 1 / 2)) ^ 2 =
      ((1 + a) ^ (2 * H) + a ^ (2 * H)) / (2 * H) - 2 * incompleteBetaTailIntegral a H := by
  have h1 : IntervalIntegrable (fun u : ℝ ↦ (1 + u) ^ (2 * H - 1)) volume 0 a :=
    ((continuousOn_const.add continuousOn_id).rpow_const fun u hu ↦ by
      exact Or.inl (by dsimp; linarith [hu.1])).intervalIntegrable_of_Icc ha
  have h2 : IntervalIntegrable (fun u : ℝ ↦ u ^ (2 * H - 1)) volume 0 a :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h3 : IntervalIntegrable (fun u : ℝ ↦ 2 * (u ^ (2 * H - 1) * (1 + 1 / u) ^ (H - 1 / 2)))
      volume 0 a := (intervalIntegrable_incompleteBetaTail hH0 ha).const_mul 2
  have hcongr : ∫ u in (0 : ℝ)..a, ((1 + u) ^ (H - 1 / 2) - u ^ (H - 1 / 2)) ^ 2 =
      ∫ u in (0 : ℝ)..a, ((1 + u) ^ (2 * H - 1) + u ^ (2 * H - 1) -
        2 * (u ^ (2 * H - 1) * (1 + 1 / u) ^ (H - 1 / 2))) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with u hu
    rw [Set.uIoc_of_le ha] at hu
    have hu0 : 0 < u := hu.1
    have hp1 : ((1 + u) ^ (H - 1 / 2)) ^ 2 = (1 + u) ^ (2 * H - 1) := by
      rw [sq, ← Real.rpow_add (by linarith)]; congr 1; ring
    have hp2 : (u ^ (H - 1 / 2)) ^ 2 = u ^ (2 * H - 1) := by
      rw [sq, ← Real.rpow_add hu0]; congr 1; ring
    have hp3 : (1 + u) ^ (H - 1 / 2) * u ^ (H - 1 / 2) =
        u ^ (2 * H - 1) * (1 + 1 / u) ^ (H - 1 / 2) := by
      rw [rpow_mul_one_add_inv_rpow hu0, mul_comm,
        show 2 * H - 1 - (H - 1 / 2) = H - 1 / 2 by ring]
    linear_combination hp1 + hp2 - 2 * hp3
  rw [hcongr, intervalIntegral.integral_sub (h1.add h2) h3, intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_const_mul, ← incompleteBetaTailIntegral_apply]
  have hexp : 2 * H - 1 + 1 = 2 * H := by ring
  have hi1 : ∫ u in (0 : ℝ)..a, (1 + u) ^ (2 * H - 1) = ((1 + a) ^ (2 * H) - 1) / (2 * H) := by
    rw [show (fun u : ℝ ↦ (1 + u) ^ (2 * H - 1)) = fun u ↦ (u + 1) ^ (2 * H - 1) by
        ext u; ring_nf,
      intervalIntegral.integral_comp_add_right (fun v ↦ v ^ (2 * H - 1)) 1, zero_add,
      integral_rpow (Or.inl (by linarith)), Real.one_rpow, hexp, add_comm a 1]
  have hi2 : ∫ u in (0 : ℝ)..a, u ^ (2 * H - 1) = a ^ (2 * H) / (2 * H) := by
    rw [integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero, hexp]
  rw [hi1, hi2]; ring

/-- Appendix A limit decomposition: for `0 < H < 1`,
`a ^ (2 * H) / H + a ^ (2 * H - 1) - 2 * incompleteBetaTailIntegral a H` converges as `a → ∞` to
`1 / (2 * H) + ∫_{u>0} ((1 + u)^(H - 1/2) - u^(H - 1/2))^2`. -/
theorem tendsto_incompleteBetaTailIntegral_decomp {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) :
    Tendsto
      (fun a : ℝ ↦ a ^ (2 * H) / H + a ^ (2 * H - 1) - 2 * incompleteBetaTailIntegral a H)
      atTop (𝓝 (1 / (2 * H) +
        ∫ u in Set.Ioi (0 : ℝ), ((1 + u) ^ (H - 1 / 2) - u ^ (H - 1 / 2)) ^ 2)) := by
  have hint : IntegrableOn
      (fun u : ℝ ↦ ((1 + u) ^ (H - 1 / 2) - u ^ (H - 1 / 2)) ^ 2) (Set.Ioi 0) :=
    integrableOn_kernelDiff_sq_Ioi hH0 hH1
  have h1 : Tendsto
      (fun a : ℝ ↦ 1 / (2 * H) + ∫ u in (0 : ℝ)..a,
        ((1 + u) ^ (H - 1 / 2) - u ^ (H - 1 / 2)) ^ 2)
      atTop (𝓝 (1 / (2 * H) +
        ∫ u in Set.Ioi (0 : ℝ), ((1 + u) ^ (H - 1 / 2) - u ^ (H - 1 / 2)) ^ 2)) :=
    tendsto_const_nhds.add (intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id)
  have h2 : Tendsto
      (fun a : ℝ ↦ ((1 + a) ^ (2 * H) - a ^ (2 * H) - 2 * H * a ^ (2 * H - 1)) / (2 * H))
      atTop (𝓝 0) := by
    simpa using (tendsto_one_add_rpow_sub_linear hH0 hH1).div_const (2 * H)
  have heq : ∀ᶠ a : ℝ in atTop,
      a ^ (2 * H) / H + a ^ (2 * H - 1) - 2 * incompleteBetaTailIntegral a H =
        (1 / (2 * H) + ∫ u in (0 : ℝ)..a, ((1 + u) ^ (H - 1 / 2) - u ^ (H - 1 / 2)) ^ 2) -
          ((1 + a) ^ (2 * H) - a ^ (2 * H) - 2 * H * a ^ (2 * H - 1)) / (2 * H) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with a ha
    rw [intervalIntegral_kernelDiff_sq_eq hH0 ha]
    field_simp [hH0.ne']; ring
  simpa using (h1.sub h2).congr' (heq.mono fun _ h ↦ h.symm)

private lemma hasDerivAt_ibpComb {H u : ℝ} (hu : 0 < u) :
    HasDerivAt (ibpComb H)
      (2 * H * kTail H u ^ 2 - (2 * H - 2) * (1 + u) ^ (2 * H - 3) +
        (H - 3 / 2) * (u ^ (H - 1 / 2) * (1 + u) ^ (H - 5 / 2))) u := by
  have hu0 : u ≠ 0 := hu.ne'
  have h1u : 1 + u ≠ 0 := by linarith
  have h1_d : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 u := by simpa using (hasDerivAt_id u).const_add 1
  have hk : HasDerivAt (kTail H)
      ((H - 1 / 2) * ((1 + u) ^ (H - 3 / 2) - u ^ (H - 3 / 2))) u := by
    refine ((h1_d.rpow_const (Or.inl h1u) (p := H - 1 / 2)).sub
      (Real.hasDerivAt_rpow_const (Or.inl hu0) (p := H - 1 / 2))).congr_deriv ?_
    rw [show H - 1 / 2 - 1 = H - 3 / 2 by ring]; ring
  have hg1 : HasDerivAt (fun x ↦ x * kTail H x ^ 2)
      (kTail H u ^ 2 + u * (2 * kTail H u *
        ((H - 1 / 2) * ((1 + u) ^ (H - 3 / 2) - u ^ (H - 3 / 2))))) u := by
    refine ((hasDerivAt_id u).mul (hk.pow 2)).congr_deriv ?_
    simp
  have hg2a : HasDerivAt (fun x ↦ x * (1 + x) ^ (2 * H - 2))
      ((1 + u) ^ (2 * H - 2) + u * ((2 * H - 2) * (1 + u) ^ (2 * H - 3))) u := by
    refine ((hasDerivAt_id u).mul (h1_d.rpow_const (Or.inl h1u) (p := 2 * H - 2))).congr_deriv ?_
    simp [show 2 * H - 2 - 1 = 2 * H - 3 by ring]
  have hg2b : HasDerivAt (fun x ↦ x ^ (H + 1 / 2) * (1 + x) ^ (H - 3 / 2))
      ((H + 1 / 2) * u ^ (H - 1 / 2) * (1 + u) ^ (H - 3 / 2) +
        u ^ (H + 1 / 2) * ((H - 3 / 2) * (1 + u) ^ (H - 5 / 2))) u := by
    refine ((Real.hasDerivAt_rpow_const (Or.inl hu0) (p := H + 1 / 2)).mul
      (h1_d.rpow_const (Or.inl h1u) (p := H - 3 / 2))).congr_deriv ?_
    rw [show H + 1 / 2 - 1 = H - 1 / 2 by ring, show H - 3 / 2 - 1 = H - 5 / 2 by ring]; ring
  refine ((hg1.add hg2a).sub hg2b).congr_deriv ?_
  have rpow_step (x p : ℝ) (hx : 0 < x) : x * x ^ (p - 1) = x ^ p := by
    nth_rw 1 [← Real.rpow_one x]; rw [← Real.rpow_add hx]; congr 1; ring
  have e1 : u * (1 + u) ^ (H - 3 / 2) = (1 + u) ^ (H - 1 / 2) - (1 + u) ^ (H - 3 / 2) := by
    have := rpow_step (1 + u) (H - 1 / 2) (by linarith)
    rw [show H - 1 / 2 - 1 = H - 3 / 2 by ring] at this; linarith
  have e2 : u * u ^ (H - 3 / 2) = u ^ (H - 1 / 2) := by
    have := rpow_step u (H - 1 / 2) hu; rwa [show H - 1 / 2 - 1 = H - 3 / 2 by ring] at this
  have e3 : u * (1 + u) ^ (2 * H - 3) = (1 + u) ^ (2 * H - 2) - (1 + u) ^ (2 * H - 3) := by
    have := rpow_step (1 + u) (2 * H - 2) (by linarith)
    rw [show 2 * H - 2 - 1 = 2 * H - 3 by ring] at this; linarith
  have e4 : u ^ (H + 1 / 2) = u * u ^ (H - 1 / 2) := by
    have := rpow_step u (H + 1 / 2) hu
    rw [show H + 1 / 2 - 1 = H - 1 / 2 by ring] at this; exact this.symm
  have e5 : u * (1 + u) ^ (H - 5 / 2) = (1 + u) ^ (H - 3 / 2) - (1 + u) ^ (H - 5 / 2) := by
    have := rpow_step (1 + u) (H - 3 / 2) (by linarith)
    rw [show H - 3 / 2 - 1 = H - 5 / 2 by ring] at this; linarith
  have e6 : (1 + u) ^ (2 * H - 2) = (1 + u) ^ (H - 1 / 2) * (1 + u) ^ (H - 3 / 2) := by
    rw [← Real.rpow_add (by linarith)]; congr 1; ring
  have r1 : u * (2 * kTail H u * ((H - 1 / 2) * ((1 + u) ^ (H - 3 / 2) - u ^ (H - 3 / 2)))) =
      (2 * H - 1) * kTail H u * (u * (1 + u) ^ (H - 3 / 2) - u * u ^ (H - 3 / 2)) := by ring
  have r2 : u * ((2 * H - 2) * (1 + u) ^ (2 * H - 3)) =
      (2 * H - 2) * (u * (1 + u) ^ (2 * H - 3)) := by ring
  have r3 : u * ((H - 3 / 2) * (1 + u) ^ (H - 5 / 2) * u ^ (H - 1 / 2)) =
      (H - 3 / 2) * (u * (1 + u) ^ (H - 5 / 2)) * u ^ (H - 1 / 2) := by ring
  rw [r1, e1, e2, r2, e3, e4, mul_assoc u (u ^ (H - 1 / 2)) _,
    mul_comm (u ^ (H - 1 / 2)) ((H - 3 / 2) * (1 + u) ^ (H - 5 / 2)), r3, e5, e6, kTail]
  ring

private lemma tendsto_ibpComb_zero_right {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) :
    Tendsto (ibpComb H) (𝓝[>] 0) (𝓝 0) := by
  have hbound : ∀ᶠ u : ℝ in 𝓝[>] 0, |ibpComb H u| ≤
      8 * u + 2 * u ^ (2 * H) + u + u ^ (H + 1 / 2) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u ⟨hu0, hu1⟩
    have h1u_hi : (1 + u) ^ (H - 1 / 2) ≤ 2 := by
      by_cases h : H - 1 / 2 ≤ 0
      · exact (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) h).trans (by norm_num)
      · calc (1 + u) ^ (H - 1 / 2) ≤ (2 : ℝ) ^ (H - 1 / 2) :=
            Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
          _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 2 := Real.rpow_one 2
    have h1u_2H2 : (1 + u) ^ (2 * H - 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    have h1u_H32 : (1 + u) ^ (H - 3 / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    have hk_sq : u * kTail H u ^ 2 ≤ 8 * u + 2 * u ^ (2 * H) := by
      have hp2 : u * (u ^ (H - 1 / 2)) ^ 2 = u ^ (2 * H) := by
        rw [sq, ← Real.rpow_add hu0]; nth_rw 1 [← Real.rpow_one u]; rw [← Real.rpow_add hu0]
        congr 1; ring
      have h1_sq : ((1 + u) ^ (H - 1 / 2)) ^ 2 ≤ 4 := by
        nlinarith [Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ 1 + u) (H - 1 / 2)]
      have hsq : kTail H u ^ 2 ≤ 2 * (((1 + u) ^ (H - 1 / 2)) ^ 2 + (u ^ (H - 1 / 2)) ^ 2) := by
        dsimp [kTail]; nlinarith [sq_nonneg ((1 + u) ^ (H - 1 / 2) + u ^ (H - 1 / 2))]
      nlinarith
    have ha : 0 ≤ u * kTail H u ^ 2 := mul_nonneg hu0.le (sq_nonneg _)
    have hb : 0 ≤ u * (1 + u) ^ (2 * H - 2) := mul_nonneg hu0.le (Real.rpow_nonneg (by linarith) _)
    have hc : 0 ≤ u ^ (H + 1 / 2) * (1 + u) ^ (H - 3 / 2) :=
      mul_nonneg (Real.rpow_nonneg hu0.le _) (Real.rpow_nonneg (by linarith) _)
    calc |ibpComb H u|
        ≤ |u * kTail H u ^ 2 + u * (1 + u) ^ (2 * H - 2)| +
            |u ^ (H + 1 / 2) * (1 + u) ^ (H - 3 / 2)| := abs_sub _ _
      _ = u * kTail H u ^ 2 + u * (1 + u) ^ (2 * H - 2) +
            u ^ (H + 1 / 2) * (1 + u) ^ (H - 3 / 2) := by
          rw [abs_of_nonneg (add_nonneg ha hb), abs_of_nonneg hc]
      _ ≤ (8 * u + 2 * u ^ (2 * H)) + u * 1 + u ^ (H + 1 / 2) * 1 := by gcongr
      _ = 8 * u + 2 * u ^ (2 * H) + u + u ^ (H + 1 / 2) := by ring
  have hlim : Tendsto (fun u : ℝ ↦ 8 * u + 2 * u ^ (2 * H) + u + u ^ (H + 1 / 2))
      (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun u : ℝ ↦ u) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) tendsto_id
    have hp_lim (p : ℝ) (hp : 0 < p) : Tendsto (fun u : ℝ ↦ u ^ p) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow hp.ne'] using tendsto_nhdsWithin_of_tendsto_nhds
        (s := Set.Ioi (0 : ℝ)) ((Real.continuous_rpow_const hp.le).tendsto 0)
    simpa using (((hid.const_mul 8).add ((hp_lim (2 * H) (by positivity)).const_mul 2)).add hid).add
      (hp_lim (H + 1 / 2) (by positivity))
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (.of_forall fun _ ↦ abs_nonneg _) hbound)

private lemma tendsto_ibpComb_atTop {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) :
    Tendsto (ibpComb H) atTop (𝓝 0) := by
  let C : ℝ := (H - 1 / 2) ^ 2 + |H - 1 / 2|
  have hbound : ∀ᶠ u : ℝ in atTop, |ibpComb H u| ≤ C * u ^ (2 * H - 2) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    have hpow2 : u * (u ^ (H - 3 / 2)) ^ 2 = u ^ (2 * H - 2) := by
      rw [sq, ← Real.rpow_add hu]; nth_rw 1 [← Real.rpow_one u]; rw [← Real.rpow_add hu]
      congr 1; ring
    have h1 : |u * kTail H u ^ 2| ≤ (H - 1 / 2) ^ 2 * u ^ (2 * H - 2) := by
      rw [abs_mul, abs_of_pos hu, abs_pow]
      calc u * |kTail H u| ^ 2
          ≤ u * (|H - 1 / 2| * u ^ (H - 3 / 2)) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (abs_nonneg _) (mvt_kernelDiff_bound hH1 hu) 2) hu.le
        _ = (H - 1 / 2) ^ 2 * (u * (u ^ (H - 3 / 2)) ^ 2) := by rw [mul_pow, sq_abs]; ring
        _ = (H - 1 / 2) ^ 2 * u ^ (2 * H - 2) := by rw [hpow2]
    have hfac : u * (1 + u) ^ (2 * H - 2) - u ^ (H + 1 / 2) * (1 + u) ^ (H - 3 / 2) =
        u * (1 + u) ^ (H - 3 / 2) * kTail H u := by
      have e1 : (1 + u) ^ (2 * H - 2) = (1 + u) ^ (H - 3 / 2) * (1 + u) ^ (H - 1 / 2) := by
        rw [← Real.rpow_add (by linarith)]; congr 1; ring
      have e2 : u ^ (H + 1 / 2) = u * u ^ (H - 1 / 2) := by
        nth_rw 2 [← Real.rpow_one u]; rw [← Real.rpow_add hu]; congr 1; ring
      rw [e1, e2, kTail]; ring
    have h2 : |u * (1 + u) ^ (2 * H - 2) - u ^ (H + 1 / 2) * (1 + u) ^ (H - 3 / 2)| ≤
        |H - 1 / 2| * u ^ (2 * H - 2) := by
      have hle1 : (1 + u) ^ (H - 3 / 2) ≤ u ^ (H - 3 / 2) :=
        Real.rpow_le_rpow_of_nonpos hu (by linarith) (by linarith)
      rw [hfac, abs_mul, abs_mul, abs_of_pos hu, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
      calc u * (1 + u) ^ (H - 3 / 2) * |kTail H u|
          ≤ u * u ^ (H - 3 / 2) * (|H - 1 / 2| * u ^ (H - 3 / 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hle1 hu.le) (mvt_kernelDiff_bound hH1 hu)
              (abs_nonneg _) (mul_nonneg hu.le (Real.rpow_nonneg hu.le _))
        _ = |H - 1 / 2| * (u * (u ^ (H - 3 / 2)) ^ 2) := by rw [sq]; ring
        _ = |H - 1 / 2| * u ^ (2 * H - 2) := by rw [hpow2]
    have hcomb : ibpComb H u = u * kTail H u ^ 2 +
        (u * (1 + u) ^ (2 * H - 2) - u ^ (H + 1 / 2) * (1 + u) ^ (H - 3 / 2)) := by
      dsimp [ibpComb]; ring
    rw [hcomb]
    calc |u * kTail H u ^ 2 +
            (u * (1 + u) ^ (2 * H - 2) - u ^ (H + 1 / 2) * (1 + u) ^ (H - 3 / 2))|
        ≤ |u * kTail H u ^ 2| +
            |u * (1 + u) ^ (2 * H - 2) - u ^ (H + 1 / 2) * (1 + u) ^ (H - 3 / 2)| := abs_add_le _ _
      _ ≤ (H - 1 / 2) ^ 2 * u ^ (2 * H - 2) + |H - 1 / 2| * u ^ (2 * H - 2) := add_le_add h1 h2
      _ = C * u ^ (2 * H - 2) := by dsimp [C]; ring
  have hlim : Tendsto (fun u : ℝ ↦ C * u ^ (2 * H - 2)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun u : ℝ ↦ u ^ (2 * H - 2)) atTop (𝓝 0) := by
      simpa only [neg_sub] using tendsto_rpow_neg_atTop (show 0 < 2 - 2 * H by linarith)
    simpa using hpow.const_mul C
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (.of_forall fun _ ↦ abs_nonneg _) hbound)

private lemma tendsto_intervalIntegral_left_Ioo {f : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hf : IntegrableOn f (Set.Ioc 0 a)) :
    Tendsto (fun ε : ℝ ↦ ∫ u in ε..a, f u) (𝓝[>] 0) (𝓝 (∫ u in (0 : ℝ)..a, f u)) := by
  have heq : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (∫ u in ε..a, f u) = ∫ u in Set.Ioc 0 a, (Set.Ioi ε).indicator f u := by
    filter_upwards [Ioo_mem_nhdsGT ha] with ε hε
    rw [intervalIntegral.integral_of_le hε.2.le, setIntegral_indicator measurableSet_Ioi,
      show Set.Ioc 0 a ∩ Set.Ioi ε = Set.Ioc ε a from
        Set.ext fun u ↦ ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hε.1.trans h.1, h.2⟩, h.1⟩⟩]
  rw [intervalIntegral.integral_of_le ha.le]
  refine (MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun u ↦ ‖f u‖)
    (.of_forall fun ε ↦ hf.aestronglyMeasurable.indicator measurableSet_Ioi)
    (.of_forall fun ε ↦ .of_forall fun u ↦ norm_indicator_le_norm_self f u)
    hf.norm ?_).congr' (heq.mono fun _ h ↦ h.symm)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hu.1] with ε hε
  exact (Set.indicator_of_mem hε.2 f).symm

/-- **Source discrepancy witness for Appendix A `\label{eq-dera3}`**: at `H = 1 / 2` and `a = 1`,
`incompleteBetaTailIntegral 1 (1 / 2) = 1`, whereas the right-hand side of `\label{eq-dera3}`
evaluates to `5 / 4`. -/
theorem incompleteBetaTailIntegral_eq_dera3_counterexample :
    incompleteBetaTailIntegral 1 (1 / 2) = 1 ∧
      (1 : ℝ) ^ (2 * (1 / 2 : ℝ)) / (2 * (1 / 2 : ℝ)) +
        (1 : ℝ) ^ (2 * (1 / 2 : ℝ) - 1) / 2 +
        ((1 / 2 : ℝ) - 3 / 2) / (4 * (1 / 2 : ℝ)) *
          ∫ u in (0 : ℝ)..1, u ^ (2 * (1 / 2 : ℝ) - 3) * (1 + 1 / u) ^ ((1 / 2 : ℝ) - 5 / 2) =
        5 / 4 := by
  have hlhs : incompleteBetaTailIntegral 1 (1 / 2) = 1 := by
    rw [incompleteBetaTailIntegral_apply]
    have hcongr :
        ∫ u in (0 : ℝ)..1, u ^ (2 * (1 / 2 : ℝ) - 1) * (1 + 1 / u) ^ ((1 / 2 : ℝ) - 1 / 2) =
          ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with u hu
      rw [Set.uIoc_of_le zero_le_one] at hu
      rw [show 2 * (1 / 2 : ℝ) - 1 = 0 by norm_num, show (1 / 2 : ℝ) - 1 / 2 = 0 by norm_num,
        Real.rpow_zero, Real.rpow_zero, mul_one]
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]; norm_num
  have hrhs_int :
      ∫ u in (0 : ℝ)..1, u ^ (2 * (1 / 2 : ℝ) - 3) * (1 + 1 / u) ^ ((1 / 2 : ℝ) - 5 / 2) =
        1 / 2 := by
    have hcongr :
        ∫ u in (0 : ℝ)..1, u ^ (2 * (1 / 2 : ℝ) - 3) * (1 + 1 / u) ^ ((1 / 2 : ℝ) - 5 / 2) =
          ∫ u in (0 : ℝ)..1, (u + 1) ^ (-2 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with u hu
      rw [Set.uIoc_of_le zero_le_one] at hu
      have hu0 : 0 < u := hu.1
      rw [show 2 * (1 / 2 : ℝ) - 3 = -2 by norm_num, show (1 / 2 : ℝ) - 5 / 2 = -2 by norm_num,
        ← Real.mul_rpow hu0.le (by positivity),
        show u * (1 + 1 / u) = u + 1 by field_simp [hu0.ne']]
    rw [hcongr, intervalIntegral.integral_comp_add_right (fun v : ℝ ↦ v ^ (-2 : ℝ)) 1,
      zero_add, integral_rpow (Or.inr ⟨by norm_num, by simp⟩)]
    norm_num
  exact ⟨hlhs, by rw [hrhs_int]; norm_num⟩

/-- **Exact finite-`a` integration-by-parts identity** repairing Appendix A `\label{eq-dera3}`
for all `0 < H < 1` and `0 < a`. -/
theorem incompleteBetaTailIntegral_eq_exact_ibp {H a : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (ha : 0 < a) :
    incompleteBetaTailIntegral a H =
      ((1 + a) ^ (2 * H) + a ^ (2 * H) - 1) / (4 * H) -
        (a * ((1 + a) ^ (H - 1 / 2) - a ^ (H - 1 / 2)) ^ 2 +
          a * (1 + a) ^ (2 * H - 2) - a ^ (H + 1 / 2) * (1 + a) ^ (H - 3 / 2) +
          ((1 + a) ^ (2 * H - 2) - 1) -
          (H - 3 / 2) * ∫ u in (0 : ℝ)..a,
            u ^ (2 * H - 3) * (1 + 1 / u) ^ (H - 5 / 2)) / (4 * H) := by
  have hint_beta : IntervalIntegrable
      (fun u : ℝ ↦ u ^ (H - 1 / 2) * (1 + u) ^ (H - 5 / 2)) volume 0 a :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := a) (by linarith)).mul_continuousOn
      (ContinuousOn.rpow_const (by fun_prop) fun u hu ↦ by
        rw [Set.uIcc_of_le ha.le] at hu; exact Or.inl (by linarith [hu.1]))
  have hint_2H3 : IntervalIntegrable (fun u : ℝ ↦ (1 + u) ^ (2 * H - 3)) volume 0 a :=
    (ContinuousOn.rpow_const (by fun_prop) fun u hu ↦
      Or.inl (by linarith [hu.1])).intervalIntegrable_of_Icc ha.le
  have hint_k : IntervalIntegrable (fun u : ℝ ↦ kTail H u ^ 2) volume 0 a :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).mpr
      ((integrableOn_kernelDiff_sq_Ioi hH0 hH1).mono_set Set.Ioc_subset_Ioi_self)
  have hftc : ∀ ε : ℝ, 0 < ε → ε ≤ a →
      ibpComb H a - ibpComb H ε =
        (2 * H * ∫ u in ε..a, kTail H u ^ 2) -
          ((1 + a) ^ (2 * H - 2) - (1 + ε) ^ (2 * H - 2)) +
          (H - 3 / 2) * ∫ u in ε..a, u ^ (H - 1 / 2) * (1 + u) ^ (H - 5 / 2) := by
    intro ε hε hεa
    have hsub : Set.uIcc ε a ⊆ Set.uIcc 0 a := by
      rw [Set.uIcc_of_le hεa, Set.uIcc_of_le ha.le]
      exact Set.Icc_subset_Icc hε.le le_rfl
    have hd : ∀ u ∈ Set.uIcc ε a, HasDerivAt (ibpComb H)
        (2 * H * kTail H u ^ 2 - (2 * H - 2) * (1 + u) ^ (2 * H - 3) +
          (H - 3 / 2) * (u ^ (H - 1 / 2) * (1 + u) ^ (H - 5 / 2))) u := by
      intro u hu; rw [Set.uIcc_of_le hεa] at hu
      exact hasDerivAt_ibpComb (hε.trans_le hu.1)
    have hi_k : IntervalIntegrable (fun u : ℝ ↦ 2 * H * kTail H u ^ 2) volume ε a :=
      (hint_k.mono_set hsub).const_mul _
    have hi_2 : IntervalIntegrable (fun u : ℝ ↦ (2 * H - 2) * (1 + u) ^ (2 * H - 3)) volume ε a :=
      (hint_2H3.mono_set hsub).const_mul _
    have hi_b : IntervalIntegrable
        (fun u : ℝ ↦ (H - 3 / 2) * (u ^ (H - 1 / 2) * (1 + u) ^ (H - 5 / 2))) volume ε a :=
      (hint_beta.mono_set hsub).const_mul _
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((hi_k.sub hi_2).add hi_b),
      intervalIntegral.integral_add (hi_k.sub hi_2) hi_b,
      intervalIntegral.integral_sub hi_k hi_2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    have hmid2 : ∫ u in ε..a, (1 + u) ^ (2 * H - 3) =
        ((1 + a) ^ (2 * H - 2) - (1 + ε) ^ (2 * H - 2)) / (2 * H - 2) := by
      have hexp : 2 * H - 3 + 1 = 2 * H - 2 := by ring
      rw [show (fun u : ℝ ↦ (1 + u) ^ (2 * H - 3)) = fun u ↦ (u + 1) ^ (2 * H - 3) by
          ext u; rw [add_comm],
        intervalIntegral.integral_comp_add_right (fun v ↦ v ^ (2 * H - 3)) 1,
        integral_rpow (Or.inr ⟨by linarith, by
          rw [Set.uIcc_of_le (by linarith : ε + 1 ≤ a + 1)]; rintro ⟨h1, _⟩; linarith⟩),
        hexp, add_comm a 1, add_comm ε 1]
    have hne : 2 * H - 2 ≠ 0 := by linarith
    rw [hmid2, mul_div_cancel₀ _ hne]
  have hlim_lhs : Tendsto (fun ε : ℝ ↦ ibpComb H a - ibpComb H ε) (𝓝[>] 0) (𝓝 (ibpComb H a)) := by
    simpa using tendsto_const_nhds.sub (tendsto_ibpComb_zero_right hH0 hH1)
  have hlim_rhs : Tendsto
      (fun ε : ℝ ↦ (2 * H * ∫ u in ε..a, kTail H u ^ 2) -
        ((1 + a) ^ (2 * H - 2) - (1 + ε) ^ (2 * H - 2)) +
        (H - 3 / 2) * ∫ u in ε..a, u ^ (H - 1 / 2) * (1 + u) ^ (H - 5 / 2))
      (𝓝[>] 0)
      (𝓝 ((2 * H * ∫ u in (0 : ℝ)..a, kTail H u ^ 2) -
        ((1 + a) ^ (2 * H - 2) - 1) +
        (H - 3 / 2) * ∫ u in (0 : ℝ)..a, u ^ (H - 1 / 2) * (1 + u) ^ (H - 5 / 2))) := by
    have hk_lim : Tendsto (fun ε : ℝ ↦ ∫ u in ε..a, kTail H u ^ 2) (𝓝[>] 0)
        (𝓝 (∫ u in (0 : ℝ)..a, kTail H u ^ 2)) :=
      tendsto_intervalIntegral_left_Ioo ha
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).mp hint_k)
    have hb_lim : Tendsto (fun ε : ℝ ↦ ∫ u in ε..a, u ^ (H - 1 / 2) * (1 + u) ^ (H - 5 / 2))
        (𝓝[>] 0) (𝓝 (∫ u in (0 : ℝ)..a, u ^ (H - 1 / 2) * (1 + u) ^ (H - 5 / 2))) :=
      tendsto_intervalIntegral_left_Ioo ha
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).mp hint_beta)
    have hp_lim : Tendsto (fun ε : ℝ ↦ (1 + ε) ^ (2 * H - 2)) (𝓝[>] 0) (𝓝 1) := by
      have hc : ContinuousAt (fun x : ℝ ↦ (1 + x) ^ (2 * H - 2)) 0 :=
        ContinuousAt.rpow_const (by fun_prop) (Or.inl (by norm_num))
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    exact ((hk_lim.const_mul (2 * H)).sub
      (tendsto_const_nhds.sub hp_lim)).add (hb_lim.const_mul (H - 3 / 2))
  have hibp_zero : ibpComb H a =
      (2 * H * ∫ u in (0 : ℝ)..a, kTail H u ^ 2) -
        ((1 + a) ^ (2 * H - 2) - 1) +
        (H - 3 / 2) * ∫ u in (0 : ℝ)..a, u ^ (H - 1 / 2) * (1 + u) ^ (H - 5 / 2) :=
    tendsto_nhds_unique (hlim_lhs.congr' (by
      filter_upwards [Ioo_mem_nhdsGT ha] with ε hε; exact hftc ε hε.1 hε.2.le)) hlim_rhs
  have hint_congr :
      ∫ u in (0 : ℝ)..a, u ^ (H - 1 / 2) * (1 + u) ^ (H - 5 / 2) =
        ∫ u in (0 : ℝ)..a, u ^ (2 * H - 3) * (1 + 1 / u) ^ (H - 5 / 2) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u hu ↦ ?_)
    rw [Set.uIoc_of_le ha.le] at hu
    rw [rpow_mul_one_add_inv_rpow hu.1, show 2 * H - 3 - (H - 5 / 2) = H - 1 / 2 by ring]
  have hsq_eq := intervalIntegral_kernelDiff_sq_eq hH0 ha.le
  change 1 / (2 * H) + ∫ u in (0 : ℝ)..a, kTail H u ^ 2 = _ at hsq_eq
  change incompleteBetaTailIntegral a H =
    ((1 + a) ^ (2 * H) + a ^ (2 * H) - 1) / (4 * H) -
      (ibpComb H a + ((1 + a) ^ (2 * H - 2) - 1) -
        (H - 3 / 2) * ∫ u in (0 : ℝ)..a,
          u ^ (2 * H - 3) * (1 + 1 / u) ^ (H - 5 / 2)) / (4 * H)
  rw [hibp_zero, hint_congr]
  field_simp [hH0.ne'] at hsq_eq ⊢
  linarith

private lemma integrableOn_beta_tail_Ioi {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) :
    IntegrableOn (fun u : ℝ ↦ u ^ (2 * H - 3) * (1 + 1 / u) ^ (H - 5 / 2)) (Set.Ioi 0) := by
  have hb : IntegrableOn
      (fun u : ℝ ↦ u ^ (H + 1 / 2 - 1) * (1 + u) ^ (-((H + 1 / 2) + (2 - 2 * H))))
      (Set.Ioi 0) :=
    TauCeti.integrableOn_rpow_mul_one_add_rpow (by linarith) (by linarith)
  refine hb.congr_fun (fun u hu ↦ ?_) measurableSet_Ioi
  rw [rpow_mul_one_add_inv_rpow (Set.mem_Ioi.mp hu),
    show 2 * H - 3 - (H - 5 / 2) = H + 1 / 2 - 1 by ring,
    show H - 5 / 2 = -((H + 1 / 2) + (2 - 2 * H)) by ring]

/-- **Asymptotic two-fold integration by parts** (Appendix A, Eq. (A6)): for `0 < H < 1`,
`incompleteBetaTailIntegral a H - (a ^ (2 * H) / (2 * H) + a ^ (2 * H - 1) / 2)` converges as
`a → ∞` to
`(H - 3 / 2) / (4 * H) * ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * H - 3) * (1 + 1 / u) ^ (H - 5 / 2)`. -/
theorem tendsto_incompleteBetaTailIntegral_sub_asymptotic {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) :
    Tendsto
      (fun a : ℝ ↦ incompleteBetaTailIntegral a H -
        (a ^ (2 * H) / (2 * H) + a ^ (2 * H - 1) / 2))
      atTop
      (𝓝 ((H - 3 / 2) / (4 * H) *
        ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * H - 3) * (1 + 1 / u) ^ (H - 5 / 2))) := by
  have hint := integrableOn_beta_tail_Ioi hH0 hH1
  have hlim_int : Tendsto
      (fun a : ℝ ↦ (H - 3 / 2) / (4 * H) *
        ∫ u in (0 : ℝ)..a, u ^ (2 * H - 3) * (1 + 1 / u) ^ (H - 5 / 2))
      atTop
      (𝓝 ((H - 3 / 2) / (4 * H) *
        ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * H - 3) * (1 + 1 / u) ^ (H - 5 / 2))) :=
    (intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id).const_mul _
  have hlim_lin : Tendsto
      (fun a : ℝ ↦ ((1 + a) ^ (2 * H) - a ^ (2 * H) - 2 * H * a ^ (2 * H - 1)) / (4 * H))
      atTop (𝓝 0) := by
    simpa using (tendsto_one_add_rpow_sub_linear hH0 hH1).div_const (4 * H)
  have hlim_ibp : Tendsto (fun a : ℝ ↦ ibpComb H a / (4 * H)) atTop (𝓝 0) := by
    simpa using (tendsto_ibpComb_atTop hH0 hH1).div_const (4 * H)
  have hlim_pow : Tendsto (fun a : ℝ ↦ (1 + a) ^ (2 * H - 2) / (4 * H)) atTop (𝓝 0) := by
    have hp : Tendsto (fun a : ℝ ↦ (1 + a) ^ (2 * H - 2)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (show 0 < 2 - 2 * H by linarith)).comp
        (tendsto_atTop_add_const_left atTop 1 tendsto_id) |>.congr fun a ↦ by
          simp only [Function.comp_apply, id_eq, neg_sub]
    simpa using hp.div_const (4 * H)
  have heq : ∀ᶠ a : ℝ in atTop,
      incompleteBetaTailIntegral a H - (a ^ (2 * H) / (2 * H) + a ^ (2 * H - 1) / 2) =
        ((1 + a) ^ (2 * H) - a ^ (2 * H) - 2 * H * a ^ (2 * H - 1)) / (4 * H) -
          ibpComb H a / (4 * H) - (1 + a) ^ (2 * H - 2) / (4 * H) +
          (H - 3 / 2) / (4 * H) *
            ∫ u in (0 : ℝ)..a, u ^ (2 * H - 3) * (1 + 1 / u) ^ (H - 5 / 2) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    rw [incompleteBetaTailIntegral_eq_exact_ibp hH0 hH1 ha]
    change ((1 + a) ^ (2 * H) + a ^ (2 * H) - 1) / (4 * H) -
        (ibpComb H a + ((1 + a) ^ (2 * H - 2) - 1) -
          (H - 3 / 2) * ∫ u in (0 : ℝ)..a,
            u ^ (2 * H - 3) * (1 + 1 / u) ^ (H - 5 / 2)) / (4 * H) -
        (a ^ (2 * H) / (2 * H) + a ^ (2 * H - 1) / 2) = _
    field_simp [hH0.ne']; ring
  simpa using
    (((hlim_lin.sub hlim_ibp).sub hlim_pow).add hlim_int).congr' (heq.mono fun _ h ↦ h.symm)

/-- **Beta-function evaluation of the squared kernel integral** (Appendix A):
for `0 < H < 1`,
`1 / (2 * H) + ∫ u in Set.Ioi (0 : ℝ), ((1 + u) ^ (H - 1 / 2) - u ^ (H - 1 / 2)) ^ 2 =`
`(3 / 2 - H) / (2 * H) * beta (H + 1 / 2) (2 - 2 * H)`. -/
theorem kernelDiff_sq_integral_eq_beta {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) :
    1 / (2 * H) + ∫ u in Set.Ioi (0 : ℝ), ((1 + u) ^ (H - 1 / 2) - u ^ (H - 1 / 2)) ^ 2 =
      (3 / 2 - H) / (2 * H) * beta (H + 1 / 2) (2 - 2 * H) := by
  have hlim1 := tendsto_incompleteBetaTailIntegral_decomp hH0 hH1
  have hlim2 : Tendsto
      (fun a : ℝ ↦ a ^ (2 * H) / H + a ^ (2 * H - 1) - 2 * incompleteBetaTailIntegral a H)
      atTop
      (𝓝 ((3 / 2 - H) / (2 * H) *
        ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * H - 3) * (1 + 1 / u) ^ (H - 5 / 2))) := by
    have hmul := (tendsto_incompleteBetaTailIntegral_sub_asymptotic hH0 hH1).const_mul (-2)
    have hcongr : (fun a : ℝ ↦ -2 * (incompleteBetaTailIntegral a H -
        (a ^ (2 * H) / (2 * H) + a ^ (2 * H - 1) / 2))) =
        fun a : ℝ ↦ a ^ (2 * H) / H + a ^ (2 * H - 1) - 2 * incompleteBetaTailIntegral a H := by
      ext a; field_simp [hH0.ne']; ring
    rw [hcongr] at hmul
    convert hmul using 2; ring
  rw [tendsto_nhds_unique hlim1 hlim2]
  congr 1
  have hbeta := TauCeti.integral_rpow_mul_one_add_rpow
    (by linarith : 0 < H + 1 / 2) (by linarith : 0 < 2 - 2 * H)
  rw [← hbeta]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  have hu0 : 0 < u := Set.mem_Ioi.mp hu
  have h1 : (1 + 1 / u) ^ (H - 5 / 2) = (1 + u) ^ (H - 5 / 2) * u ^ (-(H - 5 / 2)) := by
    rw [show 1 + 1 / u = (1 + u) * u⁻¹ by field_simp; ring,
      Real.mul_rpow (by linarith) (inv_pos.mpr hu0).le, Real.inv_rpow hu0.le,
      ← Real.rpow_neg hu0.le]
  rw [h1, mul_comm ((1 + u) ^ (H - 5 / 2)) _, ← mul_assoc, ← Real.rpow_add hu0]
  congr 1 <;> congr 1 <;> ring

/-- **Gamma and Euler-reflection simplification of the Beta prefactor** (Appendix A): for `0 < H
< 1`,
`(3 / 2 - H) / (2 * H) * beta (H + 1 / 2) (2 - 2 * H) =`
`Real.Gamma (H + 1 / 2) ^ 2 / (Real.Gamma (2 * H + 1) * Real.sin (Real.pi * H))`. -/
theorem beta_prefactor_eq_gamma_div_sin {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) :
    (3 / 2 - H) / (2 * H) * beta (H + 1 / 2) (2 - 2 * H) =
      Real.Gamma (H + 1 / 2) ^ 2 / (Real.Gamma (2 * H + 1) * Real.sin (Real.pi * H)) := by
  have hsum : H + 1 / 2 + (2 - 2 * H) = 3 / 2 - H + 1 := by ring
  rw [ProbabilityTheory.beta, hsum, Real.Gamma_add_one (by linarith : 3 / 2 - H ≠ 0),
    Real.Gamma_add_one (by linarith : 2 * H ≠ 0)]
  have hdup1 : Real.Gamma (1 - H) * Real.Gamma (3 / 2 - H) =
      Real.Gamma (2 - 2 * H) * (2 : ℝ) ^ (2 * H - 1) * √Real.pi := by
    have h := Real.Gamma_mul_Gamma_add_half (1 - H)
    have e1 : 1 - H + 1 / 2 = 3 / 2 - H := by ring
    have e2 : 2 * (1 - H) = 2 - 2 * H := by ring
    have e3 : 1 - (2 - 2 * H) = 2 * H - 1 := by ring
    rwa [e1, e2, e3] at h
  have hdup2 := Real.Gamma_mul_Gamma_add_half H
  have hrefl := Real.Gamma_mul_Gamma_one_sub H
  have hpow2 : (2 : ℝ) ^ (2 * H - 1) * (2 : ℝ) ^ (1 - 2 * H) = 1 := by
    rw [← Real.rpow_add two_pos]; norm_num
  have hpi_sq : √Real.pi * √Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  have hg1 := (Real.Gamma_pos_of_pos hH0).ne'
  have hg2 := (Real.Gamma_pos_of_pos (by linarith : 0 < H + 1 / 2)).ne'
  have hg3 : Real.Gamma ((3 - 2 * H) / 2) ≠ 0 :=
    (show 3 / 2 - H = (3 - 2 * H) / 2 by ring) ▸
      (Real.Gamma_pos_of_pos (by linarith : 0 < 3 / 2 - H)).ne'
  have hg4 := (Real.Gamma_pos_of_pos (by linarith : 0 < 2 * H)).ne'
  have hsin : Real.sin (Real.pi * H) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hH0) (by nlinarith [Real.pi_pos])).ne'
  have h2_pow : (2 : ℝ) ^ (2 * H - 1) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have hsqrt : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hG2 : Real.Gamma (2 - 2 * H) =
      Real.Gamma (1 - H) * Real.Gamma (3 / 2 - H) / ((2 : ℝ) ^ (2 * H - 1) * √Real.pi) := by
    rw [hdup1]; field_simp [h2_pow, hsqrt]
  rw [hG2]
  have hscale :
      Real.Gamma (H + 1 / 2) ^ 2 / (2 * H * Real.Gamma (2 * H) * Real.sin (Real.pi * H)) =
        (Real.Gamma (H + 1 / 2) ^ 2 * (Real.Gamma H * Real.Gamma (1 - H))) /
          (2 * H * (2 : ℝ) ^ (2 * H - 1) * √Real.pi *
            (Real.Gamma H * Real.Gamma (H + 1 / 2))) := by
    rw [hrefl, hdup2]
    calc Real.Gamma (H + 1 / 2) ^ 2 / (2 * H * Real.Gamma (2 * H) * Real.sin (Real.pi * H))
        = (Real.Gamma (H + 1 / 2) ^ 2 * (Real.pi / Real.sin (Real.pi * H))) /
            (2 * H * Real.Gamma (2 * H) *
              ((2 : ℝ) ^ (2 * H - 1) * (2 : ℝ) ^ (1 - 2 * H)) * (√Real.pi * √Real.pi)) := by
          rw [hpow2, hpi_sq]; field_simp [hH0.ne', hg4, hsin, Real.pi_pos.ne']
      _ = _ := by ring
  rw [hscale]
  field_simp [show 3 / 2 - H ≠ 0 by linarith, hH0.ne', hg1, hg2, hg3, h2_pow, hsqrt]
  exact div_self (by linarith)

/-- **Normalization of the Mandelbrot–van Ness prefactor** (Appendix A, Eq. (A7)): for
`0 < H < 1` and `0 ≤ t`,
`fbmPrefactor H ^ 2 * ∫ u, mandelbrotVanNessKernel H t u ^ 2 = t ^ (2 * H)`. -/
theorem fbmPrefactor_sq_mul_integral_kernel_sq {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    {t : ℝ} (ht : 0 ≤ t) :
    fbmPrefactor H ^ 2 * ∫ u : ℝ, mandelbrotVanNessKernel H t u ^ 2 = t ^ (2 * H) := by
  rw [integral_mandelbrotVanNessKernel_sq hH0 hH1 ht,
    kernelDiff_sq_integral_eq_beta hH0 hH1, beta_prefactor_eq_gamma_div_sin hH0 hH1,
    fbmPrefactor_apply]
  have hg2H1_pos : 0 < Real.Gamma (2 * H + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hsin_pos : 0 < Real.sin (Real.pi * H) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hH0) (by nlinarith [Real.pi_pos])
  have hgH := (Real.Gamma_pos_of_pos (by linarith : 0 < H + 1 / 2)).ne'
  rw [div_pow, Real.sq_sqrt (mul_pos hg2H1_pos hsin_pos).le]
  field_simp [hg2H1_pos.ne', hsin_pos.ne', hgH]
  exact mul_div_cancel_left₀ _ (by rw [mul_comm]; exact hsin_pos.ne')

private lemma mandelbrotVanNessKernel_sub_ae (H : ℝ) {s t : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) :
    (fun u : ℝ ↦ mandelbrotVanNessKernel H t u - mandelbrotVanNessKernel H s u) =ᵐ[volume]
      fun u : ℝ ↦ mandelbrotVanNessKernel H (t - s) (u - s) := by
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton s)] with u hus
  simp only [mandelbrotVanNessKernel_apply]
  by_cases hu0 : u ≤ 0
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hu0 h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hu0 h),
      ite_eq_left_iff.mpr (fun h ↦ absurd (by linarith : u - s ≤ 0) h),
      show t - s - (u - s) = t - u by ring, show -(u - s) = s - u by ring]; ring
  · push Not at hu0
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hu0)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hu0))]
    by_cases hus_lt : u < s
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hus_lt.trans_le hst) h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hus_lt h),
        ite_eq_left_iff.mpr (fun h ↦ absurd (by linarith : u - s ≤ 0) h),
        show t - s - (u - s) = t - u by ring, show -(u - s) = s - u by ring]
    · push Not at hus_lt
      have hus_ne : u ≠ s := Set.mem_compl_singleton_iff.mp hus
      have hus_gt : s < u := lt_of_le_of_ne hus_lt hus_ne.symm
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hus_lt)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr (sub_pos.mpr hus_gt)))]
      by_cases hut : u < t
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hut h),
          ite_eq_left_iff.mpr (fun h ↦ absurd (sub_lt_sub_right hut s) h),
          show t - s - (u - s) = t - u by ring, sub_zero]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hut),
          ite_eq_right_iff.mpr (fun h ↦ absurd ((sub_lt_sub_iff_right s).mp h) hut), sub_self]

private lemma fbmPrefactor_sq_mul_integral_kernel_sub_sq {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (s t : ℝ≥0) :
    fbmPrefactor H ^ 2 *
      ∫ u : ℝ, (mandelbrotVanNessKernel H t u - mandelbrotVanNessKernel H s u) ^ 2 =
      |(t : ℝ) - (s : ℝ)| ^ (2 * H) := by
  rcases le_total s t with hst | hts
  · have hst' : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hst
    have hcongr :
        (∫ u : ℝ, (mandelbrotVanNessKernel H t u - mandelbrotVanNessKernel H s u) ^ 2) =
          ∫ u : ℝ, mandelbrotVanNessKernel H ((t : ℝ) - (s : ℝ)) (u - (s : ℝ)) ^ 2 :=
      integral_congr_ae
        ((mandelbrotVanNessKernel_sub_ae H s.2 hst').mono fun _ h ↦ congrArg (· ^ 2) h)
    rw [hcongr, MeasureTheory.integral_sub_right_eq_self
      (fun v : ℝ ↦ mandelbrotVanNessKernel H ((t : ℝ) - (s : ℝ)) v ^ 2) (s : ℝ)]
    exact (fbmPrefactor_sq_mul_integral_kernel_sq hH0 hH1 (sub_nonneg.mpr hst')).trans
      (by rw [abs_of_nonneg (sub_nonneg.mpr hst')])
  · have hts' : (t : ℝ) ≤ (s : ℝ) := NNReal.coe_le_coe.mpr hts
    have hcongr :
        (∫ u : ℝ, (mandelbrotVanNessKernel H t u - mandelbrotVanNessKernel H s u) ^ 2) =
          ∫ u : ℝ, mandelbrotVanNessKernel H ((s : ℝ) - (t : ℝ)) (u - (t : ℝ)) ^ 2 :=
      integral_congr_ae ((mandelbrotVanNessKernel_sub_ae H t.2 hts').mono fun u h ↦ by
        dsimp only at h ⊢
        rw [← neg_sub (mandelbrotVanNessKernel H s u), neg_sq]
        exact congrArg (· ^ 2) h)
    rw [hcongr, MeasureTheory.integral_sub_right_eq_self
      (fun v : ℝ ↦ mandelbrotVanNessKernel H ((s : ℝ) - (t : ℝ)) v ^ 2) (t : ℝ)]
    exact (fbmPrefactor_sq_mul_integral_kernel_sq hH0 hH1 (sub_nonneg.mpr hts')).trans
      (by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hts')])

/-- **Kernel inner-product covariance identity**: for `0 < H < 1` and
`s, t : ℝ≥0`,
`fbmPrefactor H ^ 2 * ∫ u, mandelbrotVanNessKernel H s u * mandelbrotVanNessKernel H t u =`
`fbmCov H s t`. -/
theorem fbmPrefactor_sq_mul_integral_kernel_mul {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (s t : ℝ≥0) :
    fbmPrefactor H ^ 2 *
      ∫ u : ℝ, mandelbrotVanNessKernel H s u * mandelbrotVanNessKernel H t u =
      fbmCov H s t := by
  have hs_mem := memLp_mandelbrotVanNessKernel hH0 hH1 s.2
  have ht_mem := memLp_mandelbrotVanNessKernel hH0 hH1 t.2
  have hs_int := (memLp_two_iff_integrable_sq hs_mem.aestronglyMeasurable).mp hs_mem
  have ht_int := (memLp_two_iff_integrable_sq ht_mem.aestronglyMeasurable).mp ht_mem
  have hprod_int := hs_mem.integrable_mul ht_mem
  have hexp : (∫ u : ℝ, (mandelbrotVanNessKernel H t u - mandelbrotVanNessKernel H s u) ^ 2) =
      (∫ u : ℝ, mandelbrotVanNessKernel H s u ^ 2) +
        (∫ u : ℝ, mandelbrotVanNessKernel H t u ^ 2) -
        2 * ∫ u : ℝ, mandelbrotVanNessKernel H s u * mandelbrotVanNessKernel H t u := by
    have hcongr :
        (∫ u : ℝ, (mandelbrotVanNessKernel H t u - mandelbrotVanNessKernel H s u) ^ 2) =
          ∫ u : ℝ, (mandelbrotVanNessKernel H s u ^ 2 + mandelbrotVanNessKernel H t u ^ 2 -
            2 * (mandelbrotVanNessKernel H s u * mandelbrotVanNessKernel H t u)) :=
      integral_congr_ae (.of_forall fun _ ↦ by ring)
    rw [hcongr,
      integral_sub (f := fun u : ℝ ↦ mandelbrotVanNessKernel H s u ^ 2 +
          mandelbrotVanNessKernel H t u ^ 2)
        (g := fun u : ℝ ↦ 2 * (mandelbrotVanNessKernel H s u * mandelbrotVanNessKernel H t u))
        (hs_int.add ht_int) (hprod_int.const_mul 2),
      integral_add (f := fun u : ℝ ↦ mandelbrotVanNessKernel H s u ^ 2)
        (g := fun u : ℝ ↦ mandelbrotVanNessKernel H t u ^ 2) hs_int ht_int,
      integral_const_mul]
  have hsq_s := fbmPrefactor_sq_mul_integral_kernel_sq hH0 hH1 s.coe_nonneg
  have hsq_t := fbmPrefactor_sq_mul_integral_kernel_sq hH0 hH1 t.coe_nonneg
  have hsq_st := fbmPrefactor_sq_mul_integral_kernel_sub_sq hH0 hH1 s t
  rw [hexp, mul_sub, mul_add, hsq_s, hsq_t] at hsq_st
  rw [fbmCov_apply]
  linear_combination -hsq_st / 2

end AppendixADerivation

/-! ### 2b. Mandelbrot–van Ness white-noise integral (`\label{FBM_main}`, ll. 163–175) -/

section MandelbrotVanNessProcess

/-- **Mandelbrot–van Ness white-noise integral**: given `H ∈ (0, 1)` and an
isonormal Gaussian process `W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)`, the un-modified
fractional Brownian motion at time `t : ℝ≥0` is `A_H W(K_H(t, ·))`. -/
@[expose]
noncomputable def mandelbrotVanNessIntegral {Ω : Type*}
    (W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ))
    {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (t : ℝ≥0) (ω : Ω) : ℝ :=
  fbmPrefactor H * W ((memLp_mandelbrotVanNessKernel hH0 hH1 t.2).toLp _) ω

/-- Unapplied definitional equation for `mandelbrotVanNessIntegral`. -/
theorem mandelbrotVanNessIntegral_def {Ω : Type*}
    (W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ))
    {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) :
    mandelbrotVanNessIntegral W hH0 hH1 = fun t ω ↦
      fbmPrefactor H * W ((memLp_mandelbrotVanNessKernel hH0 hH1 t.2).toLp _) ω :=
  rfl

/-- Applied definitional equation for `mandelbrotVanNessIntegral`. -/
@[simp]
theorem mandelbrotVanNessIntegral_apply {Ω : Type*}
    (W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ))
    {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (t : ℝ≥0) (ω : Ω) :
    mandelbrotVanNessIntegral W hH0 hH1 t ω =
      fbmPrefactor H * W ((memLp_mandelbrotVanNessKernel hH0 hH1 t.2).toLp _) ω :=
  rfl

private lemma inner_toLp_mandelbrotVanNessKernel {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (s t : ℝ≥0) :
    inner ℝ ((memLp_mandelbrotVanNessKernel hH0 hH1 s.2).toLp _)
      ((memLp_mandelbrotVanNessKernel hH0 hH1 t.2).toLp _) =
      ∫ u : ℝ, mandelbrotVanNessKernel H s u * mandelbrotVanNessKernel H t u := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_mandelbrotVanNessKernel hH0 hH1 s.2).coeFn_toLp,
    (memLp_mandelbrotVanNessKernel hH0 hH1 t.2).coeFn_toLp] with u hs ht
  rw [hs, ht, RCLike.inner_apply, conj_trivial, mul_comm]; rfl

/-- **Second moment of the Mandelbrot–van Ness integral** (`\label{FBM_main}`, l. 174): for
`0 < H < 1` and `t : ℝ≥0`, `𝔼[X₀(t)^2] = t^{2H}`. -/
theorem mandelbrotVanNessIntegral_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)}
    (hW : IsIsonormalProcess W P) {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (t : ℝ≥0) :
    ∫ ω, mandelbrotVanNessIntegral W hH0 hH1 t ω ^ 2 ∂P = (t : ℝ) ^ (2 * H) := by
  have h : (fun ω ↦ mandelbrotVanNessIntegral W hH0 hH1 t ω ^ 2) =
      fun ω ↦ fbmPrefactor H ^ 2 *
        W ((memLp_mandelbrotVanNessKernel hH0 hH1 t.2).toLp _) ω ^ 2 := by
    ext ω; simp only [mandelbrotVanNessIntegral_apply]; ring
  rw [h, integral_const_mul, hW.integral_sq, ← real_inner_self_eq_norm_sq,
    inner_toLp_mandelbrotVanNessKernel hH0 hH1 t t]
  simp_rw [← sq]
  exact fbmPrefactor_sq_mul_integral_kernel_sq hH0 hH1 t.2

/-- **Mandelbrot–van Ness representation theorem** (`\label{FBM_main}`, ll. 163–175): for any
`0 < H < 1` and isonormal Gaussian process `W` on `L²(ℝ)`, `X₀ := mandelbrotVanNessIntegral W`
is a centered Gaussian process with covariance `fbmCov H`, satisfies `X₀(1) ~ 𝒩(0, 1)`, and
admits an everywhere-continuous modification `B` satisfying `IsFractionalBrownianMotion H B P`. -/
theorem exists_isFractionalBrownianMotion_mandelbrotVanNessIntegral {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω}
    {W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)} (hW : IsIsonormalProcess W P)
    {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) :
    let X₀ := mandelbrotVanNessIntegral W hH0 hH1
    IsGaussianProcess X₀ P ∧
      (∀ t : ℝ≥0, ∫ ω, X₀ t ω ∂P = 0) ∧
      (∀ s t : ℝ≥0, cov[X₀ s, X₀ t; P] = fbmCov H s t) ∧
      HasLaw (X₀ 1) (gaussianReal 0 1) P ∧
      ∃ B : ℝ≥0 → Ω → ℝ,
        IsModification P X₀ B ∧ IsFractionalBrownianMotion H B P ∧ (∀ ω, Continuous (B · ω)) := by
  classical
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  set X₀ := mandelbrotVanNessIntegral W hH0 hH1
  let f : ℝ≥0 → Lp ℝ 2 (volume : Measure ℝ) :=
    fun t ↦ (memLp_mandelbrotVanNessKernel hH0 hH1 t.2).toLp _
  have hX_meas : ∀ t : ℝ≥0, Measurable (X₀ t) :=
    fun t ↦ (hW.measurable (f t)).const_mul _
  have hmean : ∀ t : ℝ≥0, ∫ ω, X₀ t ω ∂P = 0 := fun t ↦ by
    simp only [X₀, mandelbrotVanNessIntegral_apply, integral_const_mul, hW.integral_eq_zero,
      mul_zero]
  have hcov : ∀ s t : ℝ≥0, cov[X₀ s, X₀ t; P] = fbmCov H s t := fun s t ↦ by
    have hs_mem : MemLp (X₀ s) 2 P := (hW.memLp (f s) (by norm_num)).const_mul _
    have ht_mem : MemLp (X₀ t) 2 P := (hW.memLp (f t) (by norm_num)).const_mul _
    rw [covariance_eq_sub hs_mem ht_mem, hmean s, hmean t, mul_zero, sub_zero]
    have hmul_eq : X₀ s * X₀ t =
        fun ω ↦ fbmPrefactor H ^ 2 * (W (f s) ω * W (f t) ω) := by
      ext ω; simp only [Pi.mul_apply, X₀, mandelbrotVanNessIntegral_apply]; ring
    rw [hmul_eq, integral_const_mul, hW.integral_mul,
      inner_toLp_mandelbrotVanNessKernel hH0 hH1 s t,
      fbmPrefactor_sq_mul_integral_kernel_mul hH0 hH1 s t]
  have hgp : IsGaussianProcess X₀ P := ⟨fun I ↦ by
    have hY_meas : Measurable (fun ω ↦ I.restrict (X₀ · ω)) :=
      Measurable.of_eval fun i ↦ hX_meas i
    refine (hasGaussianLaw_iff_charFunDual_map_eq hY_meas.aemeasurable).mpr fun L ↦ ?_
    let hL : Lp ℝ 2 (volume : Measure ℝ) :=
      ∑ i : I, (fbmPrefactor H * L (Pi.single i 1)) • f i.1
    have hLY : L ∘ (fun ω ↦ I.restrict (X₀ · ω)) = W hL := by
      ext ω
      have hx : I.restrict (X₀ · ω) = ∑ i : I, X₀ i.1 ω • Pi.single i (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      simp only [Function.comp_apply, hL, map_sum, Finset.sum_apply]
      rw [hx, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ContinuousLinearMap.map_smul, map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      simp only [X₀, mandelbrotVanNessIntegral_apply]; ring
    have hL_gauss : HasGaussianLaw (L ∘ (fun ω ↦ I.restrict (X₀ · ω))) P :=
      hLY ▸ (hW.hasLaw hL).hasGaussianLaw
    have hcf : charFunDual (P.map (fun ω ↦ I.restrict (X₀ · ω))) L =
        charFunDual (P.map (L ∘ (fun ω ↦ I.restrict (X₀ · ω))))
          (ContinuousLinearMap.id ℝ ℝ) := by
      rw [charFunDual_apply, charFunDual_apply,
        integral_map hY_meas.aemeasurable (by fun_prop),
        integral_map hL_gauss.aemeasurable (by fun_prop)]; rfl
    rw [hcf, hL_gauss.charFunDual_map_eq (ContinuousLinearMap.id ℝ ℝ)]; rfl⟩
  have hlaw_sub : ∀ s t : ℝ≥0,
      HasLaw (X₀ t - X₀ s) (gaussianReal 0 ((|(t : ℝ) - (s : ℝ)| ^ (2 * H)).toNNReal)) P := by
    intro s t
    have hsub_eq : X₀ t - X₀ s = fun ω ↦ fbmPrefactor H * W (f t - f s) ω := by
      ext ω; simp only [Pi.sub_apply, X₀, mandelbrotVanNessIntegral_apply, map_sub]; ring
    rw [hsub_eq]
    have hbase : HasLaw (fun ω ↦ fbmPrefactor H * W (f t - f s) ω)
        ((gaussianReal 0 (‖f t - f s‖₊ ^ 2)).map (fbmPrefactor H * ·)) P :=
      { aemeasurable := ((hW.measurable (f t - f s)).const_mul _).aemeasurable
        map_eq := by
          change Measure.map ((fun x : ℝ ↦ fbmPrefactor H * x) ∘ W (f t - f s)) P = _
          rw [← Measure.map_map (by fun_prop) (hW.measurable (f t - f s)),
            (hW.hasLaw (f t - f s)).map_eq] }
    rw [gaussianReal_map_const_mul, mul_zero] at hbase
    have hvar_eq : NNReal.mk (fbmPrefactor H ^ 2) (sq_nonneg _) * ‖f t - f s‖₊ ^ 2 =
        (|(t : ℝ) - (s : ℝ)| ^ (2 * H)).toNNReal := by
      ext
      have hnorm : ‖f t - f s‖ ^ 2 =
          ∫ u : ℝ, (mandelbrotVanNessKernel H t u - mandelbrotVanNessKernel H s u) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (f t) (f s),
          (memLp_mandelbrotVanNessKernel hH0 hH1 t.2).coeFn_toLp,
          (memLp_mandelbrotVanNessKernel hH0 hH1 s.2).coeFn_toLp] with u hsub ht hs
        rw [hsub, Pi.sub_apply, ht, hs, RCLike.inner_apply, conj_trivial, ← sq]; rfl
      simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_pow, coe_nnNorm]
      rw [hnorm, fbmPrefactor_sq_mul_integral_kernel_sub_sq hH0 hH1 s t,
        Real.coe_toNNReal _ (Real.rpow_nonneg (abs_nonneg _) _)]
    rwa [hvar_eq] at hbase
  have hlaw1 : HasLaw (X₀ 1) (gaussianReal 0 1) P := by
    have h10 := hlaw_sub 0 1
    have h0 : X₀ 0 = 0 := by
      ext ω
      simp [X₀, mandelbrotVanNessIntegral_apply,
        (funext (mandelbrotVanNessKernel_zero H) : mandelbrotVanNessKernel H (0 : ℝ) = 0)]
    rw [h0, sub_zero] at h10
    simpa [NNReal.coe_one, sub_zero, abs_one, Real.one_rpow] using h10
  let p : ℝ := 2 / H
  have hp : 0 < p := div_pos two_pos hH0
  have hpH : 1 < p * H := by
    dsimp [p]; rw [div_mul_cancel₀ _ hH0.ne']; norm_num
  have hAEKolm : IsAEKolmogorovProcess X₀ P p (p * H) (stdGaussianAbsMoment p).toNNReal := by
    refine ⟨X₀, IsKolmogorovProcess.mk_of_secondCountableTopology hX_meas (fun s t ↦ ?_) hp
      (mul_pos hp hH0), fun _ ↦ EventuallyEq.rfl⟩
    have hlaw := hlaw_sub t s
    set v : ℝ≥0 := (|(s : ℝ) - (t : ℝ)| ^ (2 * H)).toNNReal
    have hv_coe : (v : ℝ) = dist s t ^ (2 * H) := by
      rw [Real.coe_toNNReal _ (Real.rpow_nonneg (abs_nonneg _) _), NNReal.dist_eq, abs_sub_comm]
    have hg : Integrable (fun z : ℝ ↦ |z| ^ p) (gaussianReal 0 v) :=
      integrable_abs_rpow_gaussianReal v hp.le
    have hsub_fn :
        (fun ω ↦ |X₀ s ω - X₀ t ω| ^ p) = (fun z : ℝ ↦ |z| ^ p) ∘ (X₀ s - X₀ t) := rfl
    have hint_X : Integrable (fun ω ↦ |X₀ s ω - X₀ t ω| ^ p) P := by
      rw [hsub_fn]
      have hg' : Integrable (fun z : ℝ ↦ |z| ^ p) (P.map (X₀ s - X₀ t)) :=
        hlaw.map_eq.symm ▸ hg
      exact (integrable_map_measure hg'.aestronglyMeasurable hlaw.aemeasurable).mp hg'
    have hint_real :
        ∫ ω, |X₀ s ω - X₀ t ω| ^ p ∂P = stdGaussianAbsMoment p * dist s t ^ (p * H) := by
      rw [hsub_fn, hlaw.integral_comp (f := fun z : ℝ ↦ |z| ^ p) (by fun_prop)]
      by_cases hv : v = 0
      · have hd0 : dist s t = 0 := by
          have hpow0 : dist s t ^ (2 * H) = 0 := by rw [← hv_coe, hv, NNReal.coe_zero]
          exact (Real.rpow_eq_zero dist_nonneg (by positivity)).mp hpow0
        rw [hv, gaussianReal_zero_var, integral_dirac, abs_zero, Real.zero_rpow hp.ne',
          hd0, Real.zero_rpow (by positivity), mul_zero]
      · have hmap : gaussianReal 0 v = (gaussianReal 0 1).map (fun z : ℝ ↦ √(v : ℝ) * z) := by
          rw [gaussianReal_map_const_mul]; congr 1
          · ring
          · ext; simp [Real.sq_sqrt (NNReal.coe_nonneg v)]
        rw [hmap, integral_map (by fun_prop) (by fun_prop)]
        have hpull : (fun x : ℝ ↦ |√(v : ℝ) * x| ^ p) =
            fun x : ℝ ↦ dist s t ^ (p * H) * |x| ^ p := funext fun x ↦ by
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Real.mul_rpow (Real.sqrt_nonneg _)
            (abs_nonneg x), Real.sqrt_eq_rpow, ← Real.rpow_mul (NNReal.coe_nonneg v), hv_coe,
            ← Real.rpow_mul dist_nonneg, show 2 * H * (1 / 2 * p) = p * H by ring]
        rw [hpull, integral_const_mul, ← stdGaussianAbsMoment_def, mul_comm]
    have hlint := ofReal_integral_eq_lintegral_ofReal hint_X
      (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
    refine le_of_eq ?_
    calc ∫⁻ ω, edist (X₀ s ω) (X₀ t ω) ^ p ∂P
        = ∫⁻ ω, ENNReal.ofReal (|X₀ s ω - X₀ t ω| ^ p) ∂P := lintegral_congr fun ω ↦ by
            rw [edist_dist, Real.dist_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
      _ = ENNReal.ofReal (∫ ω, |X₀ s ω - X₀ t ω| ^ p ∂P) := hlint.symm
      _ = ((stdGaussianAbsMoment p).toNNReal : ℝ≥0∞) * edist s t ^ (p * H) := by
            rw [hint_real, ENNReal.ofReal_mul (stdGaussianAbsMoment_nonneg p),
              ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by positivity), ← edist_dist]; rfl
  obtain ⟨B, hB_mod, hB_cont, _⟩ :=
    ProbabilityTheory.IsAEKolmogorovProcess.exists_locallyHolder_modification_nnreal hAEKolm hpH
  have hB_fbm : IsFractionalBrownianMotion H B P :=
    { isGaussianProcess := hgp.congr hB_mod
      integral_eval := fun t ↦ by rw [← integral_congr_ae (hB_mod t)]; exact hmean t
      covariance_eval := fun s t ↦ by
        rw [← TauCeti.covariance_congr_ae (hB_mod s) (hB_mod t)]; exact hcov s t
      ae_continuous := .of_forall hB_cont }
  exact ⟨hgp, hmean, hcov, hlaw1, B, hB_mod, hB_fbm, hB_cont⟩

end MandelbrotVanNessProcess

/-! ### 3. Self-similarity and `H = 1 / 2` Brownian specialization (Section 2, l. 178) -/

section SelfSimilarity

/-- **Self-similarity of fractional Brownian motion** (Section 2, l. 178): for any FBM `X`
and `a : ℝ≥0`, `{B_H(a t)}_{t ≥ 0}` has the same finite-dimensional distributions as
`{a^H B_H(t)}_{t ≥ 0}`. -/
theorem isFractionalBrownianMotion_selfSimilar_finDim {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {H : ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsFractionalBrownianMotion H X P) (a : ℝ≥0) (I : Finset ℝ≥0) :
    P.map (fun ω ↦ I.restrict (fun t ↦ X (a * t) ω)) =
      P.map (fun ω ↦ I.restrict (fun t ↦ (a : ℝ) ^ H * X t ω)) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let Z : ℝ≥0 → Ω → ℝ := fun t ω ↦ (hX.aemeasurable t).mk (X t) ω
  have hZ_meas : ∀ t, Measurable (Z t) := fun t ↦ (hX.aemeasurable t).measurable_mk
  have hXZ : ∀ t, X t =ᵐ[P] Z t := fun t ↦ (hX.aemeasurable t).ae_eq_mk
  let X₁ : ℝ≥0 → Ω → ℝ := fun t ω ↦ Z (a * t) ω
  let X₂ : ℝ≥0 → Ω → ℝ := fun t ω ↦ (a : ℝ) ^ H * Z t ω
  have hZ_gp : IsGaussianProcess Z P := hX.isGaussianProcess.congr hXZ
  have hZ_mean : ∀ t, ∫ ω, Z t ω ∂P = 0 := fun t ↦ by
    rw [← integral_congr_ae (hXZ t), hX.integral_eval t]
  have hZ_cov : ∀ s t, cov[Z s, Z t; P] = fbmCov H s t := fun s t ↦ by
    rw [← TauCeti.covariance_congr_ae (hXZ s) (hXZ t), hX.covariance_eval s t]
  have hgp1 : IsGaussianProcess X₁ P := hZ_gp.comp_right (fun t ↦ a * t)
  have hgp2 : IsGaussianProcess X₂ P := hZ_gp.smul (fun _ ↦ (a : ℝ) ^ H)
  have hm1 : ∀ t, ∫ ω, X₁ t ω ∂P = 0 := fun t ↦ hZ_mean (a * t)
  have hm2 : ∀ t, ∫ ω, X₂ t ω ∂P = 0 := fun t ↦ by
    simp only [X₂, integral_const_mul, hZ_mean, mul_zero]
  have hcov : ∀ s t, cov[X₁ s, X₁ t; P] = (a : ℝ) ^ (2 * H) * fbmCov H s t := fun s t ↦ by
    change cov[Z (a * s), Z (a * t); P] = _
    rw [hZ_cov (a * s) (a * t), fbmCov_apply, fbmCov_apply]
    push_cast
    have e3 : |(a : ℝ) * (t : ℝ) - (a : ℝ) * (s : ℝ)| ^ (2 * H) =
        (a : ℝ) ^ (2 * H) * |(t : ℝ) - (s : ℝ)| ^ (2 * H) := by
      rw [← mul_sub, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
        abs_of_nonneg (NNReal.coe_nonneg a)]
    rw [Real.mul_rpow a.coe_nonneg s.coe_nonneg, Real.mul_rpow a.coe_nonneg t.coe_nonneg, e3]
    ring
  have hcov2 : ∀ s t, cov[X₂ s, X₂ t; P] = (a : ℝ) ^ (2 * H) * fbmCov H s t := fun s t ↦ by
    change cov[fun ω ↦ (a : ℝ) ^ H * Z s ω, fun ω ↦ (a : ℝ) ^ H * Z t ω; P] = _
    rw [covariance_const_mul_left, covariance_const_mul_right, hZ_cov s t,
      ← mul_assoc, ← sq, ← Real.rpow_natCast, ← Real.rpow_mul (NNReal.coe_nonneg a),
      Nat.cast_ofNat, mul_comm H 2]
  obtain ⟨hK, hmap1⟩ := map_eq_gaussianProcessLaw_of_isGaussianProcess
    (fun t ↦ hZ_meas (a * t)) hgp1 hm1 hcov
  obtain ⟨_, hmap2⟩ := map_eq_gaussianProcessLaw_of_isGaussianProcess
    (fun t ↦ (hZ_meas t).const_mul _) hgp2 hm2 hcov2
  have hpath : P.map (fun ω t ↦ X₁ t ω) = P.map (fun ω t ↦ X₂ t ω) := hmap1.trans hmap2.symm
  have h_ae1 : P.map (fun ω ↦ I.restrict (fun t ↦ X (a * t) ω)) =
      P.map (fun ω ↦ I.restrict (fun t ↦ X₁ t ω)) := by
    refine Measure.map_congr ?_
    have hall : ∀ᵐ ω ∂P, ∀ i : I, X (a * i.1) ω = Z (a * i.1) ω :=
      ae_all_iff.mpr fun i ↦ hXZ (a * i.1)
    filter_upwards [hall] with ω hω
    ext i; exact hω i
  have h_ae2 : P.map (fun ω ↦ I.restrict (fun t ↦ (a : ℝ) ^ H * X t ω)) =
      P.map (fun ω ↦ I.restrict (fun t ↦ X₂ t ω)) := by
    refine Measure.map_congr ?_
    have hall : ∀ᵐ ω ∂P, ∀ i : I, X i.1 ω = Z i.1 ω := ae_all_iff.mpr fun i ↦ hXZ i.1
    filter_upwards [hall] with ω hω
    ext i; exact congrArg ((a : ℝ) ^ H * ·) (hω i)
  rw [h_ae1, h_ae2]
  change P.map (I.restrict ∘ fun ω t ↦ X₁ t ω) = P.map (I.restrict ∘ fun ω t ↦ X₂ t ω)
  rw [← Measure.map_map (Finset.measurable_restrict I)
      (measurable_pi_iff.mpr fun t ↦ hZ_meas (a * t)),
    ← Measure.map_map (Finset.measurable_restrict I)
      (measurable_pi_iff.mpr fun t ↦ (hZ_meas t).const_mul _)]
  exact congrArg (Measure.map I.restrict) hpath

/-- **Brownian motion specialization at `H = 1 / 2`** (Section 2, l. 178): a process `X` on `ℝ≥0`
is a standard real Brownian motion if and only if it is a fractional Brownian motion with Hurst
parameter `H = 1 / 2`. -/
theorem isBrownianReal_iff_isFractionalBrownianMotion_half {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} :
    IsBrownianReal X P ↔ IsFractionalBrownianMotion (1 / 2) X P :=
  ProbabilityTheory.isBrownianReal_iff_isFractionalBrownianMotion_half

end SelfSimilarity

end Papers.arxiv_2206_03818
