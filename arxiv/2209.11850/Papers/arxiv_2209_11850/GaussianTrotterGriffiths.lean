module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ira Herbst, "Griffiths inequalities for
   non-interacting rotors", arXiv:2209.11850 (v1), https://arxiv.org/abs/2209.11850. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_11850.GaussianGeneratorBounds

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Ornstein–Uhlenbeck Correlation Decay and Proposition 3.1 (Gaussian Griffiths Inequalities)

Completing Section 3 (`Proposition 3.1`) of Ira Herbst, *Griffiths inequalities for
non-interacting rotors* (`arXiv:2209.11850v1`, lines 506–524), we combine:
- exact cone invariance $e^{tA} \mathcal{E}_{\mathrm{Gauss}} \subseteq \mathcal{E}_{\mathrm{Gauss}}$
  (`ouMehlerOp_mem_gaussianCone` in `GaussianConeInvariance.lean`),
- $L^2(\mu)$ self-adjointness (`inner_ouSemigroupL2_symm`) and $t \to \infty$ ergodicity
  (`tendsto_inner_ouSemigroupL2_atTop` in `GaussianTrotter.lean`),
- positivity of the Gaussian Dirichlet form (`gaussianDirichletForm_nonneg` in
  `GaussianDirichletForm.lean`), and
- Gaussian generator integration by parts and small-time asymptotics
  (`integral_mul_ouGenerator_eq_neg_gaussianDirichletForm`,
  `ouMehlerOp_small_time_bound_and_limit` in `GaussianGeneratorBounds.lean`).

## Main declarations

- `hasDerivAt_inner_ouSemigroupL2`, `antitoneOn_inner_ouSemigroupL2`: time derivative and
  antitone decay of $t \mapsto \langle f, e^{tA} g \rangle_{L^2(\mu)}$.
- `griffiths_second_gaussian`, `griffiths_gaussian_proposition`: **Proposition 3.1** of
  `arXiv:2209.11850v1` (Section 3, lines 510–516).
- `gaussian_griffiths_nonvacuous`: non-vacuity witness on $n = 2, N = 2$ with non-diagonal
  ferromagnetic coupling.

## Source correspondence

- `main.tex` (`arXiv:2209.11850v1`, Section 3, lines 510–524):
  - Proposition 3.1 ($E f \ge 0$, $E fg \ge E f\, E g$, lines 510–516):
    `hasDerivAt_inner_ouSemigroupL2`, `antitoneOn_inner_ouSemigroupL2`,
    `griffiths_second_gaussian`, `griffiths_gaussian_proposition`,
    `gaussian_griffiths_nonvacuous`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Filter Topology NormedSpace
open scoped ENNReal NNReal BigOperators RealInnerProductSpace Kronecker MatrixOrder Matrix

namespace Papers.arxiv_2209_11850

section PropositionThreeOne

open scoped Matrix.Norms.L2Operator

private lemma ouSemigroupL2_toLp_of_mem_gaussianCone {n N : ℕ}
    {F : Matrix (Fin N) (Fin N) ℝ} (hF : IsFerromagneticCoupling F)
    {g : GaussianSpinConfig n N → ℝ} (hg : g ∈ GaussianCone n N) {t : ℝ} (ht : 0 ≤ t) :
    ouSemigroupL2 n N hF t.toNNReal ((memLp_two_of_mem_gaussianCone F hg).toLp g) =
      (memLp_two_of_mem_gaussianCone F (ouMehlerOp_mem_gaussianCone hF ht hg)).toLp
        (ouMehlerOp n N F t g) := by
  let μ := gaussianSpinMeasure n N F
  rw [ouSemigroupL2_apply]
  apply Lp.ext
  filter_upwards [ouSemigroupL2Op_coeFn n N hF t.toNNReal _,
    ouMehlerOp_ae_congr hF (t := (t.toNNReal : ℝ)) t.toNNReal.2
      (MemLp.coeFn_toLp (memLp_two_of_mem_gaussianCone F hg)),
    MemLp.coeFn_toLp
      (memLp_two_of_mem_gaussianCone F (ouMehlerOp_mem_gaussianCone hF ht hg))]
    with x hx1 hx2 hx3
  rw [hx1, hx2, hx3, Real.coe_toNNReal t ht]

/-- **Time derivative of correlations along the Ornstein–Uhlenbeck semigroup**
(Herbst, Section 3, lines 518–520): for $f, g \in \mathcal{E}_{\mathrm{Gauss}}$ and $t > 0$,
$$\frac{d}{dt} \langle f, e^{tA} g \rangle_{L^2(\mu)} =
  -\mathrm{gaussianDirichletForm}\ n\ N\ F\ f\ (e^{tA} g).$$ -/
theorem hasDerivAt_inner_ouSemigroupL2 {n N : ℕ} {F : Matrix (Fin N) (Fin N) ℝ}
    (hF : IsFerromagneticCoupling F) {f g : GaussianSpinConfig n N → ℝ}
    (hf : f ∈ GaussianCone n N) (hg : g ∈ GaussianCone n N) {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun s : ℝ ↦
        ⟪(memLp_two_of_mem_gaussianCone F hf).toLp f,
          ouSemigroupL2 n N hF s.toNNReal ((memLp_two_of_mem_gaussianCone F hg).toLp g)⟫)
      (-gaussianDirichletForm n N F f (ouMehlerOp n N F t g)) t := by
  let μ := gaussianSpinMeasure n N F
  let fLp := (memLp_two_of_mem_gaussianCone F hf).toLp f
  let gLp := (memLp_two_of_mem_gaussianCone F hg).toLp g
  let u := ouMehlerOp n N F t g
  have hu_cone : u ∈ GaussianCone n N := ouMehlerOp_mem_gaussianCone hF ht.le hg
  have hf_poly := hasPolyGrowthDeriv3_of_mem_gaussianCone hf
  have hu_poly := hasPolyGrowthDeriv3_of_mem_gaussianCone hu_cone
  obtain ⟨C₀f, d₀f, hC₀f, hb₀f⟩ := hf_poly.2.1
  obtain ⟨Cu, du, hCu, hbu⟩ := (ouMehlerOp_small_time_bound_and_limit hF hu_poly).1
  have hlim_u := ouMehlerOp_small_time_bound_and_limit hF hu_poly |>.2
  have hright : Tendsto
      (slope (fun r : ℝ ↦ ⟪fLp, ouSemigroupL2 n N hF r.toNNReal gLp⟫) t)
      (𝓝[>] t) (𝓝 (-gaussianDirichletForm n N F f u)) := by
    have hshift : Tendsto (fun s : ℝ ↦ s⁻¹ • (⟪fLp, ouSemigroupL2 n N hF (t + s).toNNReal gLp⟫ -
        ⟪fLp, ouSemigroupL2 n N hF t.toNNReal gLp⟫)) (𝓝[>] 0)
        (𝓝 (-gaussianDirichletForm n N F f u)) := by
      have hint_eq : ∀ᶠ s : ℝ in 𝓝[>] 0,
          s⁻¹ • (⟪fLp, ouSemigroupL2 n N hF (t + s).toNNReal gLp⟫ -
            ⟪fLp, ouSemigroupL2 n N hF t.toNNReal gLp⟫) =
          ∫ x, f x * ((ouMehlerOp n N F s u x - u x) / s) ∂μ := by
        filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
        have hadd : (t + s).toNNReal = s.toNNReal + t.toNNReal := by
          ext; simp [ht.le, hs.le, add_comm]
        rw [hadd, ← (ouSemigroupL2 n N hF).toStronglyContinuousSemigroup_apply,
          (ouSemigroupL2 n N hF).toStronglyContinuousSemigroup.map_add_apply,
          (ouSemigroupL2 n N hF).toStronglyContinuousSemigroup_apply,
          (ouSemigroupL2 n N hF).toStronglyContinuousSemigroup_apply,
          ouSemigroupL2_toLp_of_mem_gaussianCone hF hg ht.le,
          ouSemigroupL2_toLp_of_mem_gaussianCone hF hu_cone hs.le,
          ← inner_sub_right, L2.inner_def, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_two_of_mem_gaussianCone F hf),
          Lp.coeFn_sub
            ((memLp_two_of_mem_gaussianCone F
              (ouMehlerOp_mem_gaussianCone hF hs.le hu_cone)).toLp (ouMehlerOp n N F s u))
            ((memLp_two_of_mem_gaussianCone F hu_cone).toLp u),
          MemLp.coeFn_toLp
            (memLp_two_of_mem_gaussianCone F (ouMehlerOp_mem_gaussianCone hF hs.le hu_cone)),
          MemLp.coeFn_toLp (memLp_two_of_mem_gaussianCone F hu_cone)]
          with x hx1 hx2 hx3 hx4
        rw [hx1, hx2, Pi.sub_apply, hx3, hx4, RCLike.inner_apply, conj_trivial]
        ring
      have hdct : Tendsto (fun s : ℝ ↦ ∫ x, f x * ((ouMehlerOp n N F s u x - u x) / s) ∂μ)
          (𝓝[>] 0) (𝓝 (∫ x, f x * ouGeneratorApply n N F u x ∂μ)) := by
        refine tendsto_integral_filter_of_dominated_convergence
          (fun x ↦ C₀f * Cu * (1 + ‖x‖) ^ (d₀f + du))
          (by
            filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
            have hcont_s : Continuous (ouMehlerOp n N F s u) :=
              continuous_of_mem_gaussianCone (ouMehlerOp_mem_gaussianCone hF hs.le hu_cone)
            exact ((continuous_of_mem_gaussianCone hf).mul
              ((hcont_s.sub (continuous_of_mem_gaussianCone hu_cone)).div_const s))
              |>.aestronglyMeasurable)
          (by
            filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with s hs
            refine ae_of_all _ fun x ↦ ?_
            rw [Real.norm_eq_abs, abs_mul, pow_add]
            exact (mul_le_mul (hb₀f x) (hbu hs.1 hs.2.le x) (abs_nonneg _)
              (by positivity)).trans_eq (by ring))
          (integrable_poly_gaussianSpinMeasure hF _
            ((continuous_const.mul ((continuous_const.add continuous_norm).pow
              (d₀f + du))).measurable)
            (C := C₀f * Cu) (d := d₀f + du) fun x ↦ by
              rw [abs_of_nonneg (by positivity)])
          (ae_of_all _ fun x ↦ tendsto_const_nhds.mul (hlim_u x))
      rw [← integral_mul_ouGenerator_eq_neg_gaussianDirichletForm hF hf_poly hu_poly]
      exact hdct.congr' (hint_eq.mono fun _ h ↦ h.symm)
    have hcomp : Tendsto (fun s : ℝ ↦
        slope (fun r : ℝ ↦ ⟪fLp, ouSemigroupL2 n N hF r.toNNReal gLp⟫) t (t + s))
        (𝓝[>] 0) (𝓝 (-gaussianDirichletForm n N F f u)) := by
      refine hshift.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (_ : 0 < s)
      rw [slope_def_field, add_sub_cancel_left, smul_eq_mul, div_eq_inv_mul]
    have hinv : Tendsto (fun r : ℝ ↦ r - t) (𝓝[>] t) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hcont : Continuous (fun r : ℝ ↦ r - t) := by fun_prop
        simpa only [sub_self] using (hcont.tendsto t).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r (hr : t < r)
        exact sub_pos.mpr hr
    exact (hcomp.comp hinv).congr fun r ↦ by
      rw [Function.comp_apply, add_sub_cancel]
  obtain ⟨Cf, df, hCf, hbf⟩ := ouMehlerOp_small_time_bound_and_limit hF hf_poly |>.1
  have hlim_f := ouMehlerOp_small_time_bound_and_limit hF hf_poly |>.2
  have hleft : Tendsto
      (slope (fun r : ℝ ↦ ⟪fLp, ouSemigroupL2 n N hF r.toNNReal gLp⟫) t)
      (𝓝[<] t) (𝓝 (-gaussianDirichletForm n N F f u)) := by
    let δ₀ : ℝ := min 1 t
    have hδ₀ : 0 < δ₀ := lt_min zero_lt_one ht
    obtain ⟨C₀g, d₀g, hC₀g, hb₀g⟩ := (hasPolyGrowthDeriv3_of_mem_gaussianCone hg).2.1
    let KA_t : ℝ := Real.exp (t * ‖gaussianCouplingKronecker n N F‖)
    let KC_t : ℝ := Real.sqrt (‖gaussianSpinCov n N F‖ * (1 + KA_t ^ 2))
    have hKA_t : 0 ≤ KA_t := Real.exp_nonneg _
    have hKC_t : 0 ≤ KC_t := Real.sqrt_nonneg _
    let Cg_unif : ℝ := C₀g * (1 + KA_t + KC_t) ^ d₀g *
      ∫ y : GaussianSpinConfig n N, (1 + ‖y‖) ^ d₀g ∂stdGaussian (GaussianSpinConfig n N)
    have hCg_unif : 0 ≤ Cg_unif := by
      refine mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity)
    have hpt_bd : ∀ {s : ℝ}, s ∈ Set.Ioo 0 δ₀ → ∀ x y : GaussianSpinConfig n N,
        |g (Matrix.toEuclideanCLM (𝕜 := ℝ) (ouDriftMatrix n N F (t - s)) x +
            Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (ouCovDiff n N F (t - s))) y)| ≤
          C₀g * (1 + KA_t + KC_t) ^ d₀g * (1 + ‖x‖) ^ d₀g * (1 + ‖y‖) ^ d₀g := by
      intro s hs x y
      have hts0 : 0 ≤ t - s := by linarith [hs.2, min_le_right (1 : ℝ) t]
      have hts_le : t - s ≤ t := by linarith [hs.1]
      have hA_bd : ‖ouDriftMatrix n N F (t - s)‖ ≤ KA_t := by
        let : NormedAlgebra ℝ (Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) :=
          Matrix.l2OpNormedAlgebraReal
        let +nondep : NormedAlgebra ℚ (Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) :=
          .restrictScalars ℚ ℝ _
        rw [ouDriftMatrix_def]
        calc ‖NormedSpace.exp ((-(t - s)) • gaussianCouplingKronecker n N F)‖
            ≤ Real.exp ‖(-(t - s)) • gaussianCouplingKronecker n N F‖ :=
              TauCeti.norm_exp_le_exp_norm Matrix.l2_opNorm_one_le _
          _ ≤ KA_t := by
              apply Real.exp_le_exp.mpr
              rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hts0]
              exact mul_le_mul_of_nonneg_right hts_le (norm_nonneg _)
      have hC_bd : ‖ouCovDiff n N F (t - s)‖ ≤ ‖gaussianSpinCov n N F‖ * (1 + KA_t ^ 2) := by
        rw [ouCovDiff_def]
        calc ‖gaussianSpinCov n N F -
              ouDriftMatrix n N F (t - s) * gaussianSpinCov n N F *
                ouDriftMatrix n N F (t - s)‖
            ≤ ‖gaussianSpinCov n N F‖ +
                ‖ouDriftMatrix n N F (t - s) * gaussianSpinCov n N F *
                  ouDriftMatrix n N F (t - s)‖ := norm_sub_le _ _
          _ ≤ ‖gaussianSpinCov n N F‖ +
                (‖ouDriftMatrix n N F (t - s)‖ * ‖gaussianSpinCov n N F‖) *
                  ‖ouDriftMatrix n N F (t - s)‖ := by
                gcongr; exact (norm_mul_le _ _).trans
                  (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
          _ ≤ ‖gaussianSpinCov n N F‖ + (KA_t * ‖gaussianSpinCov n N F‖) * KA_t := by gcongr
          _ = ‖gaussianSpinCov n N F‖ * (1 + KA_t ^ 2) := by ring
      have hAx : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (ouDriftMatrix n N F (t - s)) x‖ ≤
          KA_t * ‖x‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
          ((Matrix.l2_opNorm_toEuclideanCLM _).le.trans hA_bd) (norm_nonneg x))
      have hBy : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (ouCovDiff n N F (t - s))) y‖ ≤
          KC_t * ‖y‖ :=
        (norm_cfc_sqrt_ouCovDiff_apply_le hF hts0 y).trans
          (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hC_bd) (norm_nonneg y))
      have hnorm : 1 + ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (ouDriftMatrix n N F (t - s)) x +
          Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (ouCovDiff n N F (t - s))) y‖ ≤
          (1 + KA_t + KC_t) * (1 + ‖x‖) * (1 + ‖y‖) := by
        have ht1 := norm_add_le
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (ouDriftMatrix n N F (t - s)) x)
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (ouCovDiff n N F (t - s))) y)
        have hx0 : 0 ≤ ‖x‖ := norm_nonneg x
        have hy0 : 0 ≤ ‖y‖ := norm_nonneg y
        have h1 : (1 : ℝ) ≤ 1 * (1 + ‖x‖) * (1 + ‖y‖) := by nlinarith
        have h2 : KA_t * ‖x‖ ≤ KA_t * (1 + ‖x‖) * (1 + ‖y‖) := by
          have hxy : ‖x‖ ≤ (1 + ‖x‖) * (1 + ‖y‖) := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_left hxy hKA_t]
        have h3 : KC_t * ‖y‖ ≤ KC_t * (1 + ‖x‖) * (1 + ‖y‖) := by
          have hyx : ‖y‖ ≤ (1 + ‖x‖) * (1 + ‖y‖) := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_left hyx hKC_t]
        linarith
      exact ((hb₀g _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hnorm _) hC₀g)).trans_eq
        (by rw [mul_pow, mul_pow]; ring)
    have hshift : Tendsto (fun s : ℝ ↦ (-s)⁻¹ • (⟪fLp, ouSemigroupL2 n N hF (t - s).toNNReal gLp⟫ -
        ⟪fLp, ouSemigroupL2 n N hF t.toNNReal gLp⟫)) (𝓝[>] 0)
        (𝓝 (-gaussianDirichletForm n N F f u)) := by
      have hint_eq : ∀ᶠ s : ℝ in 𝓝[>] 0,
          (-s)⁻¹ • (⟪fLp, ouSemigroupL2 n N hF (t - s).toNNReal gLp⟫ -
            ⟪fLp, ouSemigroupL2 n N hF t.toNNReal gLp⟫) =
          ∫ x, ((ouMehlerOp n N F s f x - f x) / s) * ouMehlerOp n N F (t - s) g x ∂μ := by
        filter_upwards [Ioo_mem_nhdsGT hδ₀] with s hs
        have hts_pos : 0 < t - s := by linarith [hs.2, min_le_right (1 : ℝ) t]
        have hadd : t.toNNReal = s.toNNReal + (t - s).toNNReal := by
          ext; simp [ht.le, hs.1.le, hts_pos.le]
        have hsym_step : ⟪fLp, ouSemigroupL2 n N hF t.toNNReal gLp⟫ =
            ⟪ouSemigroupL2 n N hF s.toNNReal fLp,
              ouSemigroupL2 n N hF (t - s).toNNReal gLp⟫ := by
          rw [hadd, ← (ouSemigroupL2 n N hF).toStronglyContinuousSemigroup_apply,
            (ouSemigroupL2 n N hF).toStronglyContinuousSemigroup.map_add_apply,
            (ouSemigroupL2 n N hF).toStronglyContinuousSemigroup_apply,
            (ouSemigroupL2 n N hF).toStronglyContinuousSemigroup_apply,
            inner_ouSemigroupL2_symm]
        rw [hsym_step, smul_eq_mul, inv_neg, neg_mul, ← mul_neg, neg_sub, ← inner_sub_left,
          ouSemigroupL2_toLp_of_mem_gaussianCone hF hf hs.1.le,
          ouSemigroupL2_toLp_of_mem_gaussianCone hF hg hts_pos.le,
          L2.inner_def, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [
          Lp.coeFn_sub
            ((memLp_two_of_mem_gaussianCone F
              (ouMehlerOp_mem_gaussianCone hF hs.1.le hf)).toLp (ouMehlerOp n N F s f))
            fLp,
          MemLp.coeFn_toLp
            (memLp_two_of_mem_gaussianCone F (ouMehlerOp_mem_gaussianCone hF hs.1.le hf)),
          MemLp.coeFn_toLp (memLp_two_of_mem_gaussianCone F hf),
          MemLp.coeFn_toLp
            (memLp_two_of_mem_gaussianCone F (ouMehlerOp_mem_gaussianCone hF hts_pos.le hg))]
          with x hx1 hx2 hx3 hx4
        rw [hx1, Pi.sub_apply, hx2, hx3, hx4, RCLike.inner_apply, conj_trivial]
        ring
      have hdct : Tendsto (fun s : ℝ ↦
          ∫ x, ((ouMehlerOp n N F s f x - f x) / s) * ouMehlerOp n N F (t - s) g x ∂μ)
          (𝓝[>] 0) (𝓝 (∫ x, ouGeneratorApply n N F f x * u x ∂μ)) := by
        refine tendsto_integral_filter_of_dominated_convergence
          (fun x ↦ Cf * Cg_unif * (1 + ‖x‖) ^ (df + d₀g))
          (by
            filter_upwards [Ioo_mem_nhdsGT hδ₀] with s hs
            have hts_pos : 0 < t - s := by linarith [hs.2, min_le_right (1 : ℝ) t]
            have hcont1 : Continuous (ouMehlerOp n N F s f) :=
              continuous_of_mem_gaussianCone (ouMehlerOp_mem_gaussianCone hF hs.1.le hf)
            have hcont2 : Continuous (ouMehlerOp n N F (t - s) g) :=
              continuous_of_mem_gaussianCone (ouMehlerOp_mem_gaussianCone hF hts_pos.le hg)
            exact (((hcont1.sub (continuous_of_mem_gaussianCone hf)).div_const s).mul
              hcont2).aestronglyMeasurable)
          (by
            filter_upwards [Ioo_mem_nhdsGT hδ₀] with s hs
            have hs1 : s ≤ 1 := hs.2.le.trans (min_le_left 1 t)
            refine ae_of_all _ fun x ↦ ?_
            have hg_bd_x : |ouMehlerOp n N F (t - s) g x| ≤ Cg_unif * (1 + ‖x‖) ^ d₀g := by
              rw [ouMehlerOp_def]
              have hdom_y : Integrable (fun y : GaussianSpinConfig n N ↦
                  C₀g * (1 + KA_t + KC_t) ^ d₀g * (1 + ‖x‖) ^ d₀g * (1 + ‖y‖) ^ d₀g)
                  (stdGaussian (GaussianSpinConfig n N)) :=
                (integrable_poly_stdGaussian (fun y : GaussianSpinConfig n N ↦ (1 + ‖y‖) ^ d₀g)
                  ((continuous_const.add continuous_norm).pow d₀g).measurable
                  (C := 1) (d := d₀g) fun y ↦ by
                    rw [one_mul, abs_of_nonneg (by positivity)]).const_mul _
              have hg_int_y : Integrable (fun y : GaussianSpinConfig n N ↦
                  g (Matrix.toEuclideanCLM (𝕜 := ℝ) (ouDriftMatrix n N F (t - s)) x +
                    Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (ouCovDiff n N F (t - s))) y))
                  (stdGaussian (GaussianSpinConfig n N)) :=
                integrable_poly_stdGaussian _
                  ((continuous_of_mem_gaussianCone hg).comp
                    (continuous_const.add (ContinuousLinearMap.continuous _))).measurable
                  (C := C₀g * (1 + KA_t + KC_t) ^ d₀g * (1 + ‖x‖) ^ d₀g) (d := d₀g)
                  fun y ↦ hpt_bd hs x y
              calc |∫ y, g (Matrix.toEuclideanCLM (𝕜 := ℝ) (ouDriftMatrix n N F (t - s)) x +
                      Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (ouCovDiff n N F (t - s))) y)
                    ∂stdGaussian (GaussianSpinConfig n N)|
                  ≤ ∫ y, |g (Matrix.toEuclideanCLM (𝕜 := ℝ) (ouDriftMatrix n N F (t - s)) x +
                      Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (ouCovDiff n N F (t - s))) y)|
                    ∂stdGaussian (GaussianSpinConfig n N) := abs_integral_le_integral_abs
                _ ≤ ∫ y, C₀g * (1 + KA_t + KC_t) ^ d₀g * (1 + ‖x‖) ^ d₀g * (1 + ‖y‖) ^ d₀g
                    ∂stdGaussian (GaussianSpinConfig n N) :=
                    integral_mono hg_int_y.abs hdom_y fun y ↦ hpt_bd hs x y
                _ = Cg_unif * (1 + ‖x‖) ^ d₀g := by
                    rw [integral_const_mul]; dsimp only [Cg_unif]; ring
            rw [Real.norm_eq_abs, abs_mul, pow_add]
            exact (mul_le_mul (hbf hs.1 hs1 x) hg_bd_x (abs_nonneg _) (by positivity)).trans_eq
              (by ring))
          (integrable_poly_gaussianSpinMeasure hF _
            ((continuous_const.mul
              ((continuous_const.add continuous_norm).pow (df + d₀g))).measurable)
            (C := Cf * Cg_unif) (d := df + d₀g) fun x ↦ by
              rw [abs_of_nonneg (by positivity)])
          (ae_of_all _ fun x ↦ ?_)
        have hg_cont_t : Tendsto (fun s : ℝ ↦ ouMehlerOp n N F (t - s) g x) (𝓝[>] 0)
            (𝓝 (u x)) := by
          let B_y : GaussianSpinConfig n N → ℝ := fun y ↦
            C₀g * (1 + KA_t + KC_t) ^ d₀g * (1 + ‖x‖) ^ d₀g * (1 + ‖y‖) ^ d₀g
          have hB_y_int : Integrable B_y (stdGaussian (GaussianSpinConfig n N)) :=
            (integrable_poly_stdGaussian (fun y : GaussianSpinConfig n N ↦ (1 + ‖y‖) ^ d₀g)
              ((continuous_const.add continuous_norm).pow d₀g).measurable
              (C := 1) (d := d₀g) fun y ↦ by
                rw [one_mul, abs_of_nonneg (by positivity)]).const_mul _
          have hsub_t : Tendsto (fun s : ℝ ↦ t - s) (𝓝[>] 0) (𝓝 t) := by
            have hcont : Continuous (fun s : ℝ ↦ t - s) := by fun_prop
            simpa only [sub_zero] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
          have hA_lim : Tendsto (fun s : ℝ ↦ ouDriftMatrix n N F (t - s)) (𝓝[>] 0)
              (𝓝 (ouDriftMatrix n N F t)) := by
            let : NormedAlgebra ℝ (Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) :=
              Matrix.l2OpNormedAlgebraReal
            let +nondep : NormedAlgebra ℚ (Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) :=
              .restrictScalars ℚ ℝ _
            have hA_cont : Continuous (fun r : ℝ ↦ ouDriftMatrix n N F r) := by
              simp_rw [ouDriftMatrix_def]
              exact NormedSpace.exp_continuous.comp (continuous_id.neg.smul continuous_const)
            exact (hA_cont.continuousAt.tendsto).comp hsub_t
          have hC_lim : Tendsto (fun s : ℝ ↦ ouCovDiff n N F (t - s)) (𝓝[>] 0)
              (𝓝 (ouCovDiff n N F t)) := by
            simp_rw [ouCovDiff_def]
            exact tendsto_const_nhds.sub ((hA_lim.mul tendsto_const_nhds).mul hA_lim)
          have hB_lim : Tendsto (fun s : ℝ ↦ CFC.sqrt (ouCovDiff n N F (t - s))) (𝓝[>] 0)
              (𝓝 (CFC.sqrt (ouCovDiff n N F t))) := by
            have hcont : ContinuousWithinAt CFC.sqrt
                {A : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ | 0 ≤ A} (ouCovDiff n N F t) :=
              CFC.continuousOn_sqrt _ (ouCovDiff_posSemidef hF.1 ht.le).nonneg
            refine hcont.tendsto.comp
              (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hC_lim ?_)
            filter_upwards [Ioo_mem_nhdsGT hδ₀] with s hs
            exact (ouCovDiff_posSemidef hF.1 (by linarith [hs.2, min_le_right (1 : ℝ) t])).nonneg
          have hcont_eval : ∀ z : GaussianSpinConfig n N,
              Continuous (fun M : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ ↦
                Matrix.toEuclideanCLM (𝕜 := ℝ) M z) := fun z ↦ by
            have heq : (fun M : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ ↦
                Matrix.toEuclideanCLM (𝕜 := ℝ) M z) =
                WithLp.toLp 2 ∘ fun M p ↦ ∑ q, M p q * z.ofLp q := by
              ext M p; rw [Matrix.toEuclideanCLM_apply]; rfl
            rw [heq]
            exact (PiLp.continuous_toLp 2 (fun _ : Fin N × Fin n ↦ ℝ)).comp (by fun_prop)
          refine tendsto_integral_filter_of_dominated_convergence B_y
            (Eventually.of_forall fun s ↦ ((continuous_of_mem_gaussianCone hg).comp
              (continuous_const.add (ContinuousLinearMap.continuous _))).aestronglyMeasurable)
            (by
              filter_upwards [Ioo_mem_nhdsGT hδ₀] with s hs
              refine ae_of_all _ fun y ↦ ?_
              rw [Real.norm_eq_abs]
              exact hpt_bd hs x y)
            hB_y_int
            (ae_of_all _ fun y ↦ ?_)
          have hpt : Tendsto (fun s : ℝ ↦
              Matrix.toEuclideanCLM (𝕜 := ℝ) (ouDriftMatrix n N F (t - s)) x +
                Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (ouCovDiff n N F (t - s))) y)
              (𝓝[>] 0)
              (𝓝 (Matrix.toEuclideanCLM (𝕜 := ℝ) (ouDriftMatrix n N F t) x +
                Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (ouCovDiff n N F t)) y)) :=
            ((hcont_eval x).continuousAt.tendsto.comp hA_lim).add
              ((hcont_eval y).continuousAt.tendsto.comp hB_lim)
          exact ((continuous_of_mem_gaussianCone hg).continuousAt.tendsto).comp hpt
        exact (hlim_f x).mul hg_cont_t
      have hsymm_df : ∫ x, ouGeneratorApply n N F f x * u x ∂μ =
          -gaussianDirichletForm n N F f u := by
        simp_rw [mul_comm (ouGeneratorApply n N F f _) (u _)]
        rw [integral_mul_ouGenerator_eq_neg_gaussianDirichletForm hF hu_poly hf_poly,
          gaussianDirichletForm_def, gaussianDirichletForm_def]
        congr 1
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        refine Finset.sum_congr rfl fun i _ ↦ real_inner_comm _ _
      rw [← hsymm_df]
      exact hdct.congr' (hint_eq.mono fun _ h ↦ h.symm)
    have hcomp : Tendsto (fun s : ℝ ↦
        slope (fun r : ℝ ↦ ⟪fLp, ouSemigroupL2 n N hF r.toNNReal gLp⟫) t (t - s))
        (𝓝[>] 0) (𝓝 (-gaussianDirichletForm n N F f u)) := by
      refine hshift.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (_ : 0 < s)
      rw [slope_def_field, sub_sub_cancel_left, smul_eq_mul, div_eq_inv_mul]
    have hinv : Tendsto (fun r : ℝ ↦ t - r) (𝓝[<] t) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hcont : Continuous (fun r : ℝ ↦ t - r) := by fun_prop
        simpa only [sub_self] using (hcont.tendsto t).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r (hr : r < t)
        exact sub_pos.mpr hr
    exact (hcomp.comp hinv).congr fun r ↦ by
      rw [Function.comp_apply, sub_sub_cancel]
  exact hasDerivAt_iff_tendsto_slope_left_right.mpr ⟨hleft, hright⟩

/-- **Antitone correlation decay along the Ornstein–Uhlenbeck semigroup**
(Herbst, Section 3, lines 518–520): for $f, g \in \mathcal{E}_{\mathrm{Gauss}}$,
$t \mapsto \langle f, e^{tA} g \rangle_{L^2(\mu)}$ is antitone on $[0, \infty)$. -/
theorem antitoneOn_inner_ouSemigroupL2 {n N : ℕ} {F : Matrix (Fin N) (Fin N) ℝ}
    (hF : IsFerromagneticCoupling F) {f g : GaussianSpinConfig n N → ℝ}
    (hf : f ∈ GaussianCone n N) (hg : g ∈ GaussianCone n N) :
    AntitoneOn
      (fun t : ℝ ↦
        ⟪(memLp_two_of_mem_gaussianCone F hf).toLp f,
          ouSemigroupL2 n N hF t.toNNReal ((memLp_two_of_mem_gaussianCone F hg).toLp g)⟫)
      (Set.Ici 0) := by
  let fLp := (memLp_two_of_mem_gaussianCone F hf).toLp f
  let gLp := (memLp_two_of_mem_gaussianCone F hg).toLp g
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
  · have horb : ∀ t : ℝ, ouSemigroupL2 n N hF t.toNNReal gLp =
        (ouSemigroupL2 n N hF).toStronglyContinuousSemigroup.realOperator t gLp := fun t ↦ by
      rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def,
        (ouSemigroupL2 n N hF).toStronglyContinuousSemigroup_apply]
    change ContinuousOn (fun t : ℝ ↦ ⟪fLp, ouSemigroupL2 n N hF t.toNNReal gLp⟫) (Set.Ici 0)
    simp_rw [horb]
    exact (continuous_const.inner
      ((ouSemigroupL2 n N hF).toStronglyContinuousSemigroup.continuous_realOperator_apply
        gLp)).continuousOn
  · rw [interior_Ici]
    exact fun t ht ↦
      (hasDerivAt_inner_ouSemigroupL2 hF hf hg ht).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro t ht
    rw [(hasDerivAt_inner_ouSemigroupL2 hF hf hg ht).deriv, neg_nonpos]
    exact gaussianDirichletForm_nonneg hF hf (ouMehlerOp_mem_gaussianCone hF (le_of_lt ht) hg)

/-- **Proposition 3.1 (Second Griffiths inequality for ferromagnetic Gaussian spins)**
(`arXiv:2209.11850v1`, Section 3, lines 510–516): for $n, N \in \mathbb{N}$, a ferromagnetic
coupling matrix $F = (f_{ij})$ (`IsFerromagneticCoupling F`), and $f, g \in \mathcal{E}$,
$$\mathbb{E}(f)\,\mathbb{E}(g) \le \mathbb{E}(fg).$$ -/
theorem griffiths_second_gaussian {n N : ℕ} {F : Matrix (Fin N) (Fin N) ℝ}
    (hF : IsFerromagneticCoupling F) {f g : GaussianSpinConfig n N → ℝ}
    (hf : f ∈ GaussianCone n N) (hg : g ∈ GaussianCone n N) :
    gaussianSpinExpectation n N F f * gaussianSpinExpectation n N F g ≤
      gaussianSpinExpectation n N F (f * g) := by
  let μ := gaussianSpinMeasure n N F
  let fLp := (memLp_two_of_mem_gaussianCone F hf).toLp f
  let gLp := (memLp_two_of_mem_gaussianCone F hg).toLp g
  let Φ : ℝ → ℝ := fun t ↦ ⟪fLp, ouSemigroupL2 n N hF t.toNNReal gLp⟫
  have hΦ0 : Φ 0 = gaussianSpinExpectation n N F (f * g) := by
    dsimp only [Φ]
    rw [Real.toNNReal_zero, ← (ouSemigroupL2 n N hF).toStronglyContinuousSemigroup_apply 0,
      (ouSemigroupL2 n N hF).toStronglyContinuousSemigroup.map_zero_apply gLp,
      L2.inner_def, gaussianSpinExpectation_def]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_two_of_mem_gaussianCone F hf),
      MemLp.coeFn_toLp (memLp_two_of_mem_gaussianCone F hg)] with x hfx hgx
    rw [hfx, hgx, RCLike.inner_apply, conj_trivial, Pi.mul_apply, mul_comm]
  have hΦ_lim : Tendsto Φ atTop
      (𝓝 (gaussianSpinExpectation n N F f * gaussianSpinExpectation n N F g)) := by
    have hf_int : ∫ x, (fLp : GaussianSpinConfig n N → ℝ) x ∂μ =
        gaussianSpinExpectation n N F f := by
      rw [gaussianSpinExpectation_def]
      exact integral_congr_ae (MemLp.coeFn_toLp (memLp_two_of_mem_gaussianCone F hf))
    have hg_int : ∫ x, (gLp : GaussianSpinConfig n N → ℝ) x ∂μ =
        gaussianSpinExpectation n N F g := by
      rw [gaussianSpinExpectation_def]
      exact integral_congr_ae (MemLp.coeFn_toLp (memLp_two_of_mem_gaussianCone F hg))
    rw [← hf_int, ← hg_int]
    exact tendsto_inner_ouSemigroupL2_atTop n N hF fLp gLp
  have hant : AntitoneOn Φ (Set.Ici 0) := antitoneOn_inner_ouSemigroupL2 hF hf hg
  have hle0 : ∀ᶠ t : ℝ in atTop, Φ t ≤ Φ 0 := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact hant (Set.mem_Ici.mpr le_rfl) ht ht
  rw [← hΦ0]
  exact le_of_tendsto hΦ_lim hle0

/-- **Proposition 3.1 (First and second Griffiths inequalities for ferromagnetic Gaussian spins)**
(`arXiv:2209.11850v1`, Section 3, lines 510–516): for $n, N \in \mathbb{N}$, a ferromagnetic
coupling matrix $F = (f_{ij})$ (`IsFerromagneticCoupling F`), and $f, g \in \mathcal{E}$,
$$\mathbb{E}(f) \ge 0 \quad \text{and} \quad \mathbb{E}(f)\,\mathbb{E}(g) \le \mathbb{E}(fg).$$ -/
theorem griffiths_gaussian_proposition {n N : ℕ} {F : Matrix (Fin N) (Fin N) ℝ}
    (hF : IsFerromagneticCoupling F) {f g : GaussianSpinConfig n N → ℝ}
    (hf : f ∈ GaussianCone n N) (hg : g ∈ GaussianCone n N) :
    0 ≤ gaussianSpinExpectation n N F f ∧
      gaussianSpinExpectation n N F f * gaussianSpinExpectation n N F g ≤
        gaussianSpinExpectation n N F (f * g) :=
  ⟨griffiths_first_gaussian hF hf, griffiths_second_gaussian hF hf hg⟩

/-- Non-vacuity witness for `griffiths_gaussian_proposition`: for $n = 2$, $N = 2$, and the
non-diagonal ferromagnetic coupling matrix $F = \begin{pmatrix} 2 & -1 \\ -1 & 2 \end{pmatrix}$,
the hypotheses of Proposition 3.1 hold jointly on a pair of distinct, non-constant functions in
`GaussianCone 2 2`, together with the first and second Griffiths inequalities. -/
theorem gaussian_griffiths_nonvacuous :
    let n : ℕ := 2
    let N : ℕ := 2
    let F : Matrix (Fin N) (Fin N) ℝ := !![2, -1; -1, 2]
    let f : GaussianSpinConfig n N → ℝ := fun x ↦ ⟪spinAt 0 x, spinAt 1 x⟫
    let g : GaussianSpinConfig n N → ℝ := fun x ↦ 1 + ⟪spinAt 0 x, spinAt 1 x⟫
    IsFerromagneticCoupling F ∧ F 0 1 ≠ 0 ∧
      f ∈ GaussianCone n N ∧ g ∈ GaussianCone n N ∧
      (∃ x₁ x₂, f x₁ ≠ f x₂) ∧ (∃ x₁ x₂, g x₁ ≠ g x₂) ∧ f ≠ g ∧
      0 ≤ gaussianSpinExpectation n N F f ∧
      gaussianSpinExpectation n N F f * gaussianSpinExpectation n N F g ≤
        gaussianSpinExpectation n N F (f * g) := by
  intro n N F f g
  have hF_herm : F.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [F]
  have hF_pos : F.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hF_herm fun x hx ↦ ?_
    have hexp : star x ⬝ᵥ F.mulVec x = x 0 ^ 2 + (x 0 - x 1) ^ 2 + x 1 ^ 2 := by
      change ∑ i : Fin 2, x i * ∑ j : Fin 2, F i j * x j = _
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [F]
      ring
    rw [hexp]
    have hnz : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hx
      ext i
      fin_cases i
      · exact h.1
      · exact h.2
    rcases hnz with h0 | h1
    · exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0)
        (sq_nonneg _)) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (add_nonneg (sq_nonneg _) (sq_nonneg _))
        (sq_pos_of_ne_zero h1)
  have hF : IsFerromagneticCoupling F := by
    refine ⟨hF_pos, fun i j hij ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp_all [F]
  have hF01 : F 0 1 ≠ 0 := by norm_num [F]
  have hf : f ∈ GaussianCone 2 2 := inner_spinAt_mem_gaussianCone 2 2 0 1
  have hg : g ∈ GaussianCone 2 2 := by
    have hg_eq : g = (1 : GaussianSpinConfig 2 2 → ℝ) + f := rfl
    rw [hg_eq]
    exact add_mem_gaussianCone (one_mem_gaussianCone 2 2) hf
  let x₁ : GaussianSpinConfig 2 2 := 0
  let x₂ : GaussianSpinConfig 2 2 :=
    EuclideanSpace.single (0, 0) (1 : ℝ) + EuclideanSpace.single (1, 0) (1 : ℝ)
  have hf1 : f x₁ = 0 := by
    dsimp only [f, x₁]
    rw [inner_spinAt_eq_sum]
    simp
  have hf2 : f x₂ = 1 := by
    dsimp only [f]
    rw [inner_spinAt_eq_sum, Fin.sum_univ_two]
    simp [x₂]
  have hg1 : g x₁ = 1 := by change 1 + f x₁ = 1; rw [hf1]; norm_num
  have hg2 : g x₂ = 2 := by change 1 + f x₂ = 2; rw [hf2]; norm_num
  have hmain := griffiths_gaussian_proposition hF hf hg
  refine ⟨hF, hF01, hf, hg, ⟨x₁, x₂, ?_⟩, ⟨x₁, x₂, ?_⟩, ?_, hmain.1, hmain.2⟩
  · rw [hf1, hf2]; norm_num
  · rw [hg1, hg2]; norm_num
  · intro hfg
    have h1 := congrFun hfg x₁
    rw [hf1, hg1] at h1
    norm_num at h1

end PropositionThreeOne

end Papers.arxiv_2209_11850
end
