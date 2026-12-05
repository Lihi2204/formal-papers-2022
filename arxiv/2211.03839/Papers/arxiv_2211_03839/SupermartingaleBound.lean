module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Di Persio, Yuri Kondratiev, Viktorya
   Vardanyan, "Diffusion Approximation for Transport Equations with Dissipative Drifts for Time
   Dependent Coefficients", arXiv:2211.03839, https://arxiv.org/abs/2211.03839. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.MultiIto
public import Papers.arxiv_2211_03839.Defs
public import Papers.arxiv_2211_03839.LipschitzSDEPicard

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import PaperLib.Probability.Martingale.SupermartingaleMaximal
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.ItoMoments
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.LocalVectorIto
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.VectorIto
import TauCeti.Analysis.Calculus.FDeriv.Norm

/-!
# Dissipative Supermartingale Maximal Bound and Uniform $L^2$ Estimate for Truncated SDEs

This module establishes the key probabilistic estimates for the radially truncated dissipative SDEs
in Section 4.1 (`main.tex`, lines 374–408) of Luca Di Persio, Yuri Kondratiev, and Viktorya
Vardanyan, *Diffusion Approximation for Transport Equations with Dissipative Drifts for Time
Dependent Coefficients* (`arXiv:2211.03839v1`):

1. **Independence-to-cross-orthogonality bridge** (`isCrossOrthogonalBrownian_of_indep`): any
   family of continuous independent filtered Brownian motions satisfies
   `IsCrossOrthogonalBrownian`.
2. **Initial-state damping weight** (`psiWeight`): $\psi(y) = (1 + \|y\|^2)^{-1}$ (`main.tex`,
   line 379) together with its positivity, boundedness, and regularity API.
3. **Uniform-in-$N$ $L^2$ moment estimate** (`one_add_integral_norm_sq_trunc_le`): for any
   strong $L^2$ solution $X_N$ of the $N$-truncated perturbed SDE with $N \ge 1$ and
   $\varepsilon^2 \le 2$,
   $1 + \mathbb{E}\|X_N(t)\|^2 \le (1 + \mathbb{E}\|x_0\|^2) e^{(2 + \varepsilon^2) K_T^2 t}$.
4. **Dissipative supermartingale maximal inequality** (`measureReal_sSup_trunc_gt_le` and
   `tendsto_measureReal_sSup_trunc_gt_zero`, `\eqref{probability N}`, `main.tex`, lines 374–408):
   applying Itô's formula to $\psi(x_0) e^{-\lambda t} (1 + \|X_N(t)\|^2)$ with
   $\lambda = (2 + \varepsilon^2) K_T^2$ yields a continuous nonnegative supermartingale, and the
   continuous-time Ville maximal inequality implies
   $$\mathbb{P}\!\left(\sup_{0 \le s \le T} \|X_N(s)\| > N\right)
     \le \frac{e^{(2 + \varepsilon^2) K_T^2 T}}{\delta (1 + N^2)}
         + \mathbb{P}(\psi(x_0) \le \delta)
     \xrightarrow[N \to \infty]{} 0.$$

## Main declarations

* `Papers.arxiv_2211_03839.isCrossOrthogonalBrownian_of_indep`
* `Papers.arxiv_2211_03839.psiWeight`, `Papers.arxiv_2211_03839.psiWeight_def`,
  `Papers.arxiv_2211_03839.psiWeight_apply`, `Papers.arxiv_2211_03839.psiWeight_pos`,
  `Papers.arxiv_2211_03839.psiWeight_nonneg`, `Papers.arxiv_2211_03839.psiWeight_le_one`,
  `Papers.arxiv_2211_03839.psiWeight_mul_one_add_norm_sq`,
  `Papers.arxiv_2211_03839.continuous_psiWeight`,
  `Papers.arxiv_2211_03839.measurable_psiWeight`
* `Papers.arxiv_2211_03839.one_add_integral_norm_sq_trunc_le`
* `Papers.arxiv_2211_03839.measureReal_sSup_trunc_gt_le`
* `Papers.arxiv_2211_03839.tendsto_measureReal_sSup_trunc_gt_zero`
-/

public section

noncomputable section

namespace Papers.arxiv_2211_03839

open MeasureTheory ProbabilityTheory Filter Set Finset Matrix Real TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace

/-! ### 1. Bridge from Independent Filtered Brownian Motions to Cross-Orthogonality -/

section CrossOrthogonality

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω}

/-- Any family of continuous independent filtered Brownian motions satisfies
`IsCrossOrthogonalBrownian`. -/
theorem isCrossOrthogonalBrownian_of_indep
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω)) :
    IsCrossOrthogonalBrownian ℱ W P hW.coord_isFilteredPreBrownianReal :=
  isCrossOrthogonalBrownian_iff.mpr fun j₁ j₂ hne _ _ hH₁ hH₂ t ↦
    hW.integral_itoIntegral_mul_of_ne hne (hW_cont j₁) (hW_cont j₂) hH₁ hH₂ t

end CrossOrthogonality

/-! ### 2. Weight Function $\psi(y) = (1 + \|y\|^2)^{-1}$ -/

section PsiWeight

variable {n : Type*} [Fintype n]

/-- Damping weight $\psi(y) = (1 + \|y\|^2)^{-1}$ used to bound the initial value of the
exponentially discounted Lyapunov supermartingale (`main.tex`, line 379). -/
def psiWeight (y : EuclideanSpace ℝ n) : ℝ :=
  (1 + ‖y‖ ^ 2)⁻¹

/-- Definitional unfolding of `psiWeight`. -/
theorem psiWeight_def :
    psiWeight (n := n) = fun y ↦ (1 + ‖y‖ ^ 2)⁻¹ := by rfl

/-- Pointwise evaluation of `psiWeight`. -/
@[simp, grind =]
theorem psiWeight_apply (y : EuclideanSpace ℝ n) :
    psiWeight y = (1 + ‖y‖ ^ 2)⁻¹ := by rfl

/-- `psiWeight y` is strictly positive for every `y`. -/
theorem psiWeight_pos (y : EuclideanSpace ℝ n) : 0 < psiWeight y := by
  rw [psiWeight_apply]
  positivity

/-- `psiWeight y` is nonnegative for every `y`. -/
theorem psiWeight_nonneg (y : EuclideanSpace ℝ n) : 0 ≤ psiWeight y :=
  (psiWeight_pos y).le

/-- `psiWeight y` is bounded above by `1`. -/
theorem psiWeight_le_one (y : EuclideanSpace ℝ n) : psiWeight y ≤ 1 := by
  rw [psiWeight_apply]
  exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ‖y‖])

/-- Cancellation identity $\psi(y)(1 + \|y\|^2) = 1$. -/
theorem psiWeight_mul_one_add_norm_sq (y : EuclideanSpace ℝ n) :
    psiWeight y * (1 + ‖y‖ ^ 2) = 1 := by
  rw [psiWeight_apply]
  exact inv_mul_cancel₀ (by positivity)

/-- `psiWeight` is continuous on `EuclideanSpace ℝ n`. -/
theorem continuous_psiWeight : Continuous (psiWeight (n := n)) := by
  rw [psiWeight_def]
  exact (continuous_const.add (continuous_norm.pow 2)).inv₀
    fun y ↦ ne_of_gt (by positivity : (0 : ℝ) < 1 + ‖y‖ ^ 2)

/-- `psiWeight` is Borel measurable on `EuclideanSpace ℝ n`. -/
theorem measurable_psiWeight : Measurable (psiWeight (n := n)) :=
  continuous_psiWeight.measurable

end PsiWeight

/-! ### 3. Uniform-in-$N$ Second-Moment Bound for Truncated SDE Solutions -/

section UniformL2Bound

variable {Ω n ι : Type*} [Fintype n] [Fintype ι] {mΩ : MeasurableSpace Ω}

private lemma dotProduct_one_mulVec_eq_inner' [DecidableEq n] (u v : EuclideanSpace ℝ n) :
    u.ofLp ⬝ᵥ ((1 : Matrix n n ℝ) *ᵥ v.ofLp) = ⟪u, v⟫_ℝ := by
  rw [Matrix.one_mulVec, PiLp.inner_apply]
  simp only [dotProduct, RCLike.inner_apply, conj_trivial, mul_comm]

private lemma dotProduct_one_mulVec_self_eq_norm_sq' [DecidableEq n] (v : EuclideanSpace ℝ n) :
    v.ofLp ⬝ᵥ ((1 : Matrix n n ℝ) *ᵥ v.ofLp) = ‖v‖ ^ 2 := by
  rw [Matrix.one_mulVec, EuclideanSpace.norm_sq_eq, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, sq]

/-- **Uniform-in-$N$ $L^2$ moment estimate for truncated dissipative SDE solutions**: for any
truncation radius $N \ge 1$, noise scale $\varepsilon$ with $\varepsilon^2 \le 2$, and strong
$L^2$ solution $X_N$ of the $N$-truncated perturbed SDE with dissipative coefficients,
$$1 + \mathbb{E}\|X_N(t)\|^2 \le
  \bigl(1 + \mathbb{E}\|x_0\|^2\bigr) e^{(2 K_T^2 + \varepsilon^2 K_T^2) t}$$
for every $t \le T$. -/
theorem one_add_integral_norm_sq_trunc_le
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P}
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {T : ℝ≥0} {K_T N ε : ℝ} (hN : 1 ≤ N) (hε : ε ^ 2 ≤ 2)
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hdiss : HasDissipativeCoeff T K_T b σ)
    {x₀ : Ω → EuclideanSpace ℝ n} {X_N : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : IsPerturbedSDESolution ℱ W P hW (truncDrift b N) (truncDiffusion σ N) ε x₀ X_N)
    {t : ℝ≥0} (ht : t ≤ T) :
    1 + ∫ ω, ‖X_N t ω‖ ^ 2 ∂P ≤
      (1 + ∫ ω, ‖x₀ ω‖ ^ 2 ∂P) * Real.exp ((2 * K_T ^ 2 + ε ^ 2 * K_T ^ 2) * (t : ℝ)) := by
  classical
  have hdissN := hdiss.trunc_hasDissipativeCoeff hN
  let α : ℝ := 2 * K_T ^ 2 + ε ^ 2 * K_T ^ 2
  have hα : 0 ≤ α := by positivity
  let m (s : ℝ≥0) : ℝ := 1 + ∫ ω, ‖X_N s ω‖ ^ 2 ∂P
  have h1_int : IntegrableOn (fun _ : ℝ≥0 ↦ (1 : ℝ)) (Set.Ioc 0 T) nnvolume :=
    ((continuous_const : Continuous (fun _ : ℝ≥0 ↦ (1 : ℝ))).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have hm_int : IntegrableOn m (Set.Ioc 0 T) nnvolume :=
    h1_int.add (integrableOn_integral_norm_sq_isVectorMultiItoProcess hW_cont
      hX.isVectorMultiItoProcess T)
  have hineq : ∀ s ≤ T, m s ≤ (1 + ∫ ω, ‖x₀ ω‖ ^ 2 ∂P) + α * ∫ u in Set.Ioc 0 s, m u ∂nnvolume := by
    intro s hs
    have hito := hX.integral_norm_sq_sub_eq hW_cont hW_orth s
    let μ := (timeMeasure s).prod P
    have hF_int : Integrable (fun p : ℝ≥0 × Ω ↦
        2 * ⟪X_N p.1 p.2, truncDrift b N p.1 (X_N p.1 p.2)⟫_ℝ +
          ε ^ 2 * diffusionNormSq (truncDiffusion σ N) p.1 (X_N p.1 p.2)) μ := by
      have hq := hX.isVectorMultiItoProcess.integrable_quadForm_const_integrand hW_cont
        (1 : Matrix n n ℝ) s
      refine hq.congr (.of_forall fun p ↦ ?_)
      dsimp only
      rw [dotProduct_one_mulVec_eq_inner', diffusionNormSq_apply]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [dotProduct_one_mulVec_self_eq_norm_sq', norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hX_lp : MemLp (Function.uncurry X_N) 2 μ :=
      hX.isVectorMultiItoProcess.memLp_timeMeasure hW_cont s
    have hnorm_int : Integrable (fun p : ℝ≥0 × Ω ↦ ‖X_N p.1 p.2‖ ^ 2) μ :=
      (memLp_two_iff_integrable_sq_norm hX_lp.aestronglyMeasurable).mp hX_lp
    have hG_int : Integrable (fun p : ℝ≥0 × Ω ↦ α * (1 + ‖X_N p.1 p.2‖ ^ 2)) μ :=
      ((integrable_const (1 : ℝ)).add hnorm_int).const_mul α
    have hprod_le :
        (∫ p, (2 * ⟪X_N p.1 p.2, truncDrift b N p.1 (X_N p.1 p.2)⟫_ℝ +
          ε ^ 2 * diffusionNormSq (truncDiffusion σ N) p.1 (X_N p.1 p.2)) ∂μ) ≤
        ∫ p, α * (1 + ‖X_N p.1 p.2‖ ^ 2) ∂μ := by
      refine integral_mono_ae hF_int hG_int ?_
      have hdom : ∀ᵐ u ∂(timeMeasure s), u ∈ Set.Ioc 0 s := by
        rw [timeMeasure_eq_nnvolume_restrict]
        exact ae_restrict_mem measurableSet_Ioc
      have hprod_mem : ∀ᵐ p : ℝ≥0 × Ω ∂μ, p.1 ∈ Set.Ioc 0 s :=
        Measure.quasiMeasurePreserving_fst.ae hdom
      exact hprod_mem.mono fun p hp ↦
        hdissN.two_inner_add_eps_sq_diffusion_le hε (hp.2.trans hs) (X_N p.1 p.2)
    have hlhs_eq :
        ∫ u in Set.Ioc 0 s,
          (∫ ω, (2 * ⟪X_N u ω, truncDrift b N u (X_N u ω)⟫_ℝ +
            ε ^ 2 * diffusionNormSq (truncDiffusion σ N) u (X_N u ω)) ∂P) ∂nnvolume =
        ∫ p, (2 * ⟪X_N p.1 p.2, truncDrift b N p.1 (X_N p.1 p.2)⟫_ℝ +
          ε ^ 2 * diffusionNormSq (truncDiffusion σ N) p.1 (X_N p.1 p.2)) ∂μ := by
      rw [integral_prod _ hF_int, timeMeasure_eq_nnvolume_restrict]
    have hrhs_eq :
        ∫ p, α * (1 + ‖X_N p.1 p.2‖ ^ 2) ∂μ = α * ∫ u in Set.Ioc 0 s, m u ∂nnvolume := by
      rw [integral_prod _ hG_int, timeMeasure_eq_nnvolume_restrict, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
      have hu_lp := hX.isVectorMultiItoProcess.memLp u
      have hu_int : Integrable (fun ω ↦ ‖X_N u ω‖ ^ 2) P :=
        (memLp_two_iff_integrable_sq_norm hu_lp.aestronglyMeasurable).mp hu_lp
      rw [integral_const_mul, integral_add (integrable_const (1 : ℝ)) hu_int, integral_const,
        probReal_univ, one_smul]
    dsimp only [m]
    linarith
  exact gronwall_lemma_Ioc hα hm_int hineq t ht

end UniformL2Bound

/-! ### 4. Dissipative Supermartingale Maximal Inequality (`\eqref{probability N}`) -/

section SupermartingaleMaximalBound

variable {Ω n ι : Type*} [Fintype n] [Fintype ι] {mΩ : MeasurableSpace Ω}

private lemma nnvolume_restrict_Iic_eq_Ioc (t : ℝ≥0) :
    nnvolume.restrict (Set.Iic t) = nnvolume.restrict (Set.Ioc 0 t) := by
  have h0 : nnvolume ({(0 : ℝ≥0)} : Set ℝ≥0) = 0 := by
    rw [nnvolume_def, Measure.comap_apply NNReal.toReal Subtype.val_injective
      (fun s hs ↦ NNReal.isClosedEmbedding_coe.measurableEmbedding.measurableSet_image.mpr hs) _
      (measurableSet_singleton 0), Set.image_singleton, NNReal.coe_zero, Real.volume_singleton]
  have hae : (Set.Iic t : Set ℝ≥0) =ᵐ[nnvolume] Set.Ioc 0 t := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (fun s hs ↦ ?_) h0,
      measure_mono_null (fun s hs ↦ ?_) measure_empty⟩
    · simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_Ioc, not_and_or, not_lt, nonpos_iff_eq_zero,
        not_le] at hs
      rcases hs.2 with hzero | hgt
      · exact hzero
      · exact absurd hs.1 (not_le.mpr hgt)
    · simp only [Set.mem_sdiff, Set.mem_Ioc, Set.mem_Iic] at hs
      exact absurd hs.1.2 hs.2
  exact Measure.restrict_congr_set hae

private lemma nnvolume_Iic_toReal (t : ℝ≥0) :
    (nnvolume (Set.Iic t)).toReal = (t : ℝ) := by
  have h1 : nnvolume (Set.Iic t) = nnvolume (Set.Ioc 0 t) := by
    have := congrArg (fun μ : Measure ℝ≥0 ↦ μ Set.univ) (nnvolume_restrict_Iic_eq_Ioc t)
    simpa only [Measure.restrict_apply_univ] using this
  rw [h1, nnvolume_def, Measure.comap_apply NNReal.toReal Subtype.val_injective
    (fun s hs ↦ NNReal.isClosedEmbedding_coe.measurableEmbedding.measurableSet_image.mpr hs) _
    measurableSet_Ioc]
  have himg : NNReal.toReal '' Set.Ioc (0 : ℝ≥0) t = Set.Ioc (0 : ℝ) (t : ℝ) := by
    ext r
    simp only [Set.mem_image, Set.mem_Ioc]
    constructor
    · rintro ⟨s, ⟨hs0, hst⟩, rfl⟩
      exact ⟨NNReal.coe_pos.mpr hs0, NNReal.coe_le_coe.mpr hst⟩
    · rintro ⟨hr0, hrt⟩
      exact ⟨⟨r, hr0.le⟩, ⟨NNReal.coe_pos.mp hr0, NNReal.coe_le_coe.mp hrt⟩, rfl⟩
  rw [himg, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal t.coe_nonneg]

private lemma integrableOn_Iic_of_brownianIntegrable
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {g : ℝ≥0 → Ω → ℝ} (hg : BrownianIntegrable ℱ P g) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ g s ω) (Set.Iic T) nnvolume := by
  filter_upwards [hg.locallyBrownianIntegrable.ae_memLp] with ω hω
  have hlp : MemLp (fun s ↦ g s ω) 2 (nnvolume.restrict (Set.Ioc 0 T)) := by
    simpa only [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def] using hω T
  have hfin : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 T)) := by
    rw [← timeMeasure_eq_nnvolume_restrict]
    infer_instance
  rw [IntegrableOn, nnvolume_restrict_Iic_eq_Ioc T]
  exact hlp.integrable one_le_two

private lemma ae_forall_integrableOn_Ioc_of_brownianIntegrable
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {g : ℝ≥0 → Ω → ℝ} (hg : BrownianIntegrable ℱ P g) :
    ∀ᵐ ω ∂P, ∀ S : ℝ≥0, IntegrableOn (fun s ↦ g s ω) (Set.Ioc 0 S) nnvolume := by
  have hall : ∀ᵐ ω ∂P, ∀ k : ℕ, IntegrableOn (fun s ↦ g s ω) (Set.Iic (k : ℝ≥0)) nnvolume :=
    ae_all_iff.mpr fun k ↦ integrableOn_Iic_of_brownianIntegrable hg (k : ℝ≥0)
  filter_upwards [hall] with ω hω S
  obtain ⟨k, hk⟩ := exists_nat_ge (S : ℝ)
  have hSk : S ≤ (k : ℝ≥0) := by exact_mod_cast hk
  exact (hω k).mono_set (Set.Ioc_subset_Iic_self.trans (Set.Iic_subset_Iic.mpr hSk))

private lemma measurableSet_predictable_Iic_prod
    (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) :
    MeasurableSet[ℱ.predictable] ((Set.Iic T : Set ℝ≥0) ×ˢ (Set.univ : Set Ω)) := by
  have heq : (Set.Iic T : Set ℝ≥0) ×ˢ (Set.univ : Set Ω) =
      ({0} ×ˢ (Set.univ : Set Ω)) ∪ (Set.Ioc 0 T ×ˢ (Set.univ : Set Ω)) := by
    ext ⟨s, ω⟩
    simp only [Set.mem_prod, Set.mem_Iic, Set.mem_univ, and_true, Set.mem_union,
      Set.mem_singleton_iff, Set.mem_Ioc]
    exact ⟨fun h ↦ (eq_or_lt_of_le (zero_le : 0 ≤ s)).imp Eq.symm fun h0 ↦ ⟨h0, h⟩,
      fun h ↦ h.elim (fun h0 ↦ h0 ▸ zero_le) fun h1 ↦ h1.2⟩
  rw [heq]
  exact (measurableSet_predictable_singleton_bot_prod MeasurableSet.univ).union
    (measurableSet_predictable_Ioc_prod 0 T MeasurableSet.univ)

private lemma truncDiffusion_norm_le
    {T : ℝ≥0} {K_T N L_NT : ℝ} (hN : 0 ≤ N)
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hdiss : HasDissipativeCoeff T K_T b σ)
    (hlipN : HasLocalLipschitzCoeff T N L_NT b σ)
    {t : ℝ≥0} (ht : t ≤ T) (k : ι) (x : EuclideanSpace ℝ n) :
    ‖truncDiffusion σ N k t x‖ ≤ Real.sqrt (2 * K_T ^ 2 + 2 * L_NT ^ 2 * N ^ 2) := by
  let y : EuclideanSpace ℝ n := radialTrunc N x
  have hy_norm : ‖y‖ ≤ N := norm_radialTrunc_le hN x
  have h0_norm : ‖(0 : EuclideanSpace ℝ n)‖ ≤ N := by simpa using hN
  have hσ0 : diffusionNormSq σ t 0 ≤ K_T ^ 2 := by
    have h := (hasDissipativeCoeff_iff.mp hdiss).2 t ht 0
    simp only [inner_zero_left, zero_add, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, mul_one] at h
    exact h
  have hσ_dist : diffusionDistSq σ σ t y 0 ≤ L_NT ^ 2 * N ^ 2 := by
    have h := hlipN.diffusionDistSq_le ht hy_norm h0_norm
    rw [sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy_norm 2)
      (sq_nonneg L_NT))
  have hσ_sq : diffusionNormSq σ t y ≤ 2 * K_T ^ 2 + 2 * L_NT ^ 2 * N ^ 2 := by
    have hpw : diffusionNormSq σ t y ≤
        2 * diffusionNormSq σ t 0 + 2 * diffusionDistSq σ σ t y 0 := by
      rw [diffusionNormSq_apply, diffusionNormSq_apply, diffusionDistSq_apply,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have htri : ‖σ j t y‖ ≤ ‖σ j t 0‖ + ‖σ j t y - σ j t 0‖ := by
        simpa [add_sub_cancel] using norm_add_le (σ j t 0) (σ j t y - σ j t 0)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖σ j t 0‖ - ‖σ j t y - σ j t 0‖)]
    linarith
  have hk_sq : ‖truncDiffusion σ N k t x‖ ^ 2 ≤ 2 * K_T ^ 2 + 2 * L_NT ^ 2 * N ^ 2 := by
    have hle : ‖σ k t y‖ ^ 2 ≤ diffusionNormSq σ t y := by
      rw [diffusionNormSq_apply]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖σ j t y‖) (Finset.mem_univ k)
    simpa only [truncDiffusion_apply, y] using hle.trans hσ_sq
  rw [← Real.sqrt_sq (norm_nonneg (truncDiffusion σ N k t x))]
  exact Real.sqrt_le_sqrt hk_sq

private lemma contDiff_one_add_norm_sq :
    ContDiff ℝ 2 (fun x : EuclideanSpace ℝ n ↦ (1 : ℝ) + ‖x‖ ^ 2) := by
  have hsq : (fun x : EuclideanSpace ℝ n ↦ (1 : ℝ) + ‖x‖ ^ 2) = fun x ↦ 1 + ⟪x, x⟫_ℝ := by
    ext x; rw [real_inner_self_eq_norm_sq]
  rw [hsq]
  exact contDiff_const.add (contDiff_id.inner ℝ contDiff_id)

private lemma fderiv_one_add_norm_sq (x v : EuclideanSpace ℝ n) :
    fderiv ℝ (fun y : EuclideanSpace ℝ n ↦ (1 : ℝ) + ‖y‖ ^ 2) x v = 2 * ⟪x, v⟫_ℝ := by
  have hnorm : HasFDerivAt (fun y : EuclideanSpace ℝ n ↦ ‖y‖ ^ 2)
      ((2 : ℕ) • innerSL ℝ x) x := by
    simpa only [sub_zero] using TauCeti.hasFDerivAt_norm_sq_sub (0 : EuclideanSpace ℝ n) x
  have hd : HasFDerivAt (fun y : EuclideanSpace ℝ n ↦ (1 : ℝ) + ‖y‖ ^ 2)
      ((0 : EuclideanSpace ℝ n →L[ℝ] ℝ) + (2 : ℕ) • innerSL ℝ x) x :=
    (hasFDerivAt_const (1 : ℝ) x).add hnorm
  rw [hd.fderiv]
  simp only [zero_add, smul_apply, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply]

private lemma fderiv_fderiv_one_add_norm_sq (x v : EuclideanSpace ℝ n) :
    fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ n ↦ (1 : ℝ) + ‖y‖ ^ 2)) x v v = 2 * ‖v‖ ^ 2 := by
  let L : EuclideanSpace ℝ n →L[ℝ] (EuclideanSpace ℝ n →L[ℝ] ℝ) := (2 : ℝ) • innerSL ℝ
  have hfd : fderiv ℝ (fun y : EuclideanSpace ℝ n ↦ (1 : ℝ) + ‖y‖ ^ 2) = fun y ↦ L y := by
    ext y w
    rw [fderiv_one_add_norm_sq y w]
    change 2 * ⟪y, w⟫_ℝ = 2 * ⟪y, w⟫_ℝ
    rfl
  rw [hfd, L.fderiv]
  change 2 * ⟪v, v⟫_ℝ = 2 * ‖v‖ ^ 2
  rw [real_inner_self_eq_norm_sq]

/-- **Dissipative supermartingale maximal inequality for truncated SDE solutions**
(`\eqref{probability N}`, `main.tex`, lines 374–408):
under dissipativity (`HasDissipativeCoeff T K_T b σ`) and local Lipschitz continuity on the ball
of radius `N ≥ 1`, any strong $L^2$ solution `X_N` of the `N`-truncated perturbed SDE with
`ε ^ 2 ≤ 2` and initial condition `‖x₀_N‖ ≤ ‖x₀‖` a.s. satisfies, for every `δ > 0`,
$$\mathbb{P}\!\left(\sup_{0 \le s \le T} \|X_N(s)\| > N\right)
  \le \frac{e^{(2 + \varepsilon^2) K_T^2 T}}{\delta (1 + N^2)}
      + \mathbb{P}(\psi(x_0) \le \delta).$$ -/
theorem measureReal_sSup_trunc_gt_le
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {T : ℝ≥0} {K_T N L_NT ε δ : ℝ} (hN : 1 ≤ N) (hε : ε ^ 2 ≤ 2) (hδ : 0 < δ)
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hdiss : HasDissipativeCoeff T K_T b σ)
    (hlipN : HasLocalLipschitzCoeff T N L_NT b σ)
    {x₀ x₀_N : Ω → EuclideanSpace ℝ n}
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀)
    (hx₀_le : ∀ᵐ ω ∂P, ‖x₀_N ω‖ ≤ ‖x₀ ω‖)
    {X_N : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : IsPerturbedSDESolution ℱ W P hW.coord_isFilteredPreBrownianReal
      (truncDrift b N) (truncDiffusion σ N) ε x₀_N X_N) :
    P.real {ω | N < sSup ((fun s ↦ ‖X_N s ω‖) '' Set.Icc 0 T)} ≤
      Real.exp ((2 + ε ^ 2) * K_T ^ 2 * (T : ℝ)) / (δ * (1 + N ^ 2)) +
        P.real {ω | psiWeight (x₀ ω) ≤ δ} := by
  classical
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let hWc := hW.coord_isFilteredPreBrownianReal
  let bN := truncDrift b N
  let σN := truncDiffusion σ N
  let c : ℝ := (2 + ε ^ 2) * K_T ^ 2
  have hc_nn : 0 ≤ c := by positivity
  have hdissN : HasDissipativeCoeff T K_T bN σN := hdiss.trunc_hasDissipativeCoeff hN
  have hX_vec := hX.isVectorMultiItoProcess
  have hX_pred : IsStronglyPredictable ℱ X_N := hX_vec.isStronglyPredictable
  have hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X_N t ω) := hX_vec.ae_continuous
  have hX_zero : X_N 0 =ᵐ[P] x₀_N := hX_vec.zero_ae_eq hW_cont
  -- Step A: Vector C² Itô formula for F(x) = 1 + ‖x‖² on [0, T]
  let F : EuclideanSpace ℝ n → ℝ := fun x ↦ (1 : ℝ) + ‖x‖ ^ 2
  have hσ_loc : ∀ k j, LocallyBrownianIntegrable ℱ P (fun s ω ↦ (ε • σN k s (X_N s ω)).ofLp j) :=
    fun k j ↦ ((hX.coord j).brownianIntegrable_diff k).locallyBrownianIntegrable
  have hb_int : ∀ j, ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ (bN s (X_N s ω)).ofLp j) (Set.Iic T) nnvolume :=
    fun j ↦ integrableOn_Iic_of_brownianIntegrable (hX.coord j).brownianIntegrable_drift T
  have hX_semimart : ∀ j, ∀ᵐ ω ∂P, ∀ t ≤ T, (X_N t ω).ofLp j = (X_N 0 ω).ofLp j +
      multiLocalItoIntegral hW (fun k s ω' ↦ (ε • σN k s (X_N s ω')).ofLp j) t ω +
      ∫ s in Set.Iic t, (bN s (X_N s ω)).ofLp j ∂nnvolume := by
    intro j
    have hdiff_bi (k : ι) : BrownianIntegrable ℱ P (fun s ω ↦ (ε • σN k s (X_N s ω)).ofLp j) :=
      (hX.coord j).brownianIntegrable_diff k
    have hloc_eq := hW.multiLocalItoIntegral_eq_indepMultiIto_indist hW_cont hdiff_bi
    have hrhs_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦
        (X_N 0 ω).ofLp j +
          multiLocalItoIntegral hW (fun k s ω' ↦ (ε • σN k s (X_N s ω')).ofLp j) t ω +
          ∫ s in Set.Iic t, (bN s (X_N s ω)).ofLp j ∂nnvolume) := by
      filter_upwards [hW.ae_continuous_multiLocalItoIntegral hW_cont (fun k ↦ hσ_loc k j),
        ae_forall_integrableOn_Ioc_of_brownianIntegrable (hX.coord j).brownianIntegrable_drift]
        with ω hMc hbi
      have hint_cont :
          Continuous (fun t ↦ ∫ s in Set.Iic t, (bN s (X_N s ω)).ofLp j ∂nnvolume) := by
        have hrew : (fun t ↦ ∫ s in Set.Iic t, (bN s (X_N s ω)).ofLp j ∂nnvolume) =
            fun t ↦ ∫ s in Set.Ioc 0 t, (bN s (X_N s ω)).ofLp j ∂nnvolume := by
          ext t; rw [nnvolume_restrict_Iic_eq_Ioc t]
        rw [hrew]
        exact continuous_integral_Ioc_of_forall_integrable hbi
      exact (continuous_const.add hMc).add hint_cont
    have hind : (fun t ω ↦ (X_N t ω).ofLp j) ≡ᵐ[P] fun t ω ↦
        (X_N 0 ω).ofLp j +
          multiLocalItoIntegral hW (fun k s ω' ↦ (ε • σN k s (X_N s ω')).ofLp j) t ω +
          ∫ s in Set.Iic t, (bN s (X_N s ω)).ofLp j ∂nnvolume := by
      rw [indist_iff_forall_ae_eq ((ae_continuous_euclidean_iff.mp hX_cont) j) hrhs_cont]
      intro t
      filter_upwards [hX.ae_eq_coord t j, hX_zero, hloc_eq.ae_eq_eval t] with ω hxt hx0 hloc
      rw [hxt, hx0, hloc, indepMultiIto_apply, nnvolume_restrict_Iic_eq_Ioc t]
      dsimp only [PiLp.smul_apply, smul_eq_mul]
      ring
    exact hind.mono fun ω hω t _ ↦ hω t
  have hito_U := hW.ito_formula_contDiff_vector_predictable hW_cont contDiff_one_add_norm_sq
    hX_pred hX_cont hσ_loc hb_int hX_semimart
  -- Step B: Exponential-drift multiplier rule for exp (-c * t) * (1 + ‖X_N t‖²)
  let A (t : ℝ≥0) (_ : Ω) : ℝ := -c * (t : ℝ)
  let a (_ : ℝ≥0) (_ : Ω) : ℝ := -c
  let U (t : ℝ≥0) (ω : Ω) : ℝ := 1 + ‖X_N t ω‖ ^ 2
  let η₁ (k : ι) (s : ℝ≥0) (ω : Ω) : ℝ :=
    fderiv ℝ F (X_N s ω) (ε • σN k s (X_N s ω))
  let bU (s : ℝ≥0) (ω : Ω) : ℝ :=
    fderiv ℝ F (X_N s ω) (bN s (X_N s ω)) +
      (1 / 2) * ∑ k : ι,
        fderiv ℝ (fderiv ℝ F) (X_N s ω) (ε • σN k s (X_N s ω)) (ε • σN k s (X_N s ω))
  have hA_pred : IsStronglyPredictable ℱ A :=
    StronglyAdapted.isStronglyPredictable_of_continuous
      (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ continuous_const.mul NNReal.continuous_coe)
  have hA_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ A t ω) :=
    .of_forall fun _ ↦ continuous_const.mul NNReal.continuous_coe
  have hU_ad : Adapted ℱ U := fun t ↦
    (continuous_const.add (continuous_norm.pow 2)).measurable.comp
      (hX_pred.stronglyAdapted t).measurable
  have hU_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ U t ω) :=
    hX_cont.mono fun _ hc ↦ continuous_const.add (hc.norm.pow 2)
  have hη₁_loc (k : ι) : LocallyBrownianIntegrable ℱ P (η₁ k) := by
    have hX_ad : Adapted ℱ X_N := fun t ↦ (hX_pred.stronglyAdapted t).measurable
    have hpred_η : IsStronglyPredictable ℱ (η₁ k) := by
      have heq : η₁ k = fun s ω ↦
          ∑ j : n, 2 * (X_N s ω).ofLp j * (ε • σN k s (X_N s ω)).ofLp j := by
        ext s ω
        dsimp only [η₁, F]
        rw [fderiv_one_add_norm_sq, inner_smul_right, PiLp.inner_apply, Finset.mul_sum,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [RCLike.inner_apply, conj_trivial, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [heq]
      let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      refine Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ?_
      exact (stronglyMeasurable_const.mul ((isStronglyPredictable_euclidean_iff.mp hX_pred) j)).mul
        (hσ_loc k j).isStronglyPredictable
    have hbase := locallyBrownianIntegrable_fderiv_comp contDiff_one_add_norm_sq hX_ad hX_cont
      (fun j ↦ hσ_loc k j)
    refine ⟨hpred_η, ?_⟩
    filter_upwards [hX_cont, hbase.ae_memLp] with ω hcX hlp S
    have hcongr : (fun s ↦ η₁ k s ω) =
        fun s ↦ fderiv ℝ F (predictableLeftSample X_N s ω) (ε • σN k s (X_N s ω)) := by
      ext s
      dsimp only [η₁, F]
      rw [predictableLeftSample_eq_of_continuous hcX s]
    rw [hcongr]
    exact hlp S
  have ha_int : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ a s ω) (Set.Iic T) nnvolume :=
    .of_forall fun _ ↦
      ((continuous_const : Continuous (fun _ : ℝ≥0 ↦ -c)).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set (fun s hs ↦ ⟨zero_le, hs⟩)
  have hbU_int : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ bU s ω) (Set.Iic T) nnvolume := by
    filter_upwards [hX_cont, ae_all_iff.mpr hb_int,
      ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun j ↦ (hσ_loc k j).ae_memLp]
      with ω hcX hbω hσlp
    exact integrableOn_vector_ito_drift contDiff_one_add_norm_sq hcX hbω fun k j ↦ by
      simpa only [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def] using hσlp k j T
  have hA_eq : ∀ᵐ ω ∂P, ∀ t ≤ T, A t ω = A 0 ω + ∫ s in Set.Iic t, a s ω ∂nnvolume :=
    .of_forall fun ω t _ ↦ by
      dsimp only [A, a]
      rw [setIntegral_const, Measure.real_def, nnvolume_Iic_toReal t, smul_eq_mul]
      simp [mul_comm]
  have hU_eq : ∀ᵐ ω ∂P, ∀ t ≤ T,
      U t ω = U 0 ω + multiLocalItoIntegral hW η₁ t ω + ∫ s in Set.Iic t, bU s ω ∂nnvolume :=
    hito_U.mono fun ω hω t ht ↦ by linarith [hω t ht]
  have hito_exp := hW.ito_formula_exp_drift_mul_multiSemimartingale_predictable hW_cont
    hA_pred hA_cont hU_ad hU_cont hη₁_loc ha_int hbU_int hA_eq hU_eq
  -- Step C: Truncate martingale integrand to [0, T], multiply by ψ(x₀), prove Martingale
  let η_raw (k : ι) (s : ℝ≥0) (ω : Ω) : ℝ := Real.exp (A s ω) * η₁ k s ω
  let τT : Ω → WithTop ℝ≥0 := fun _ ↦ (T : WithTop ℝ≥0)
  have hτT : IsStoppingTime ℱ τT := isStoppingTime_const ℱ T
  let η_T (k : ι) (s : ℝ≥0) (ω : Ω) : ℝ :=
    if (s : WithTop ℝ≥0) ≤ τT ω then η_raw k s ω else 0
  have hη_raw_loc (k : ι) : LocallyBrownianIntegrable ℱ P (η_raw k) :=
    (hη₁_loc k).mul_continuous_predictable
      (by
        let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
        exact Real.continuous_exp.stronglyMeasurable.comp_measurable hA_pred.measurable)
      (hA_cont.mono fun _ hc ↦ Real.continuous_exp.comp hc)
  have hη_T_bi (k : ι) : BrownianIntegrable ℱ P (η_T k) := by
    let Mσ : ℝ := Real.sqrt (2 * K_T ^ 2 + 2 * L_NT ^ 2 * N ^ 2)
    have hMσ_nn : 0 ≤ Mσ := Real.sqrt_nonneg _
    have hpred_T : IsStronglyPredictable ℱ (η_T k) := by
      let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      have heq : Function.uncurry (η_T k) =
          ((Set.Iic T : Set ℝ≥0) ×ˢ (Set.univ : Set Ω)).indicator (Function.uncurry (η_raw k)) := by
        ext ⟨s, ω⟩
        simp only [Function.uncurry, η_T, τT, WithTop.coe_le_coe, Set.indicator, Set.mem_prod,
          Set.mem_Iic, Set.mem_univ, and_true]
      change StronglyMeasurable[ℱ.predictable] (Function.uncurry (η_T k))
      rw [heq]
      exact (hη_raw_loc k).isStronglyPredictable.indicator (measurableSet_predictable_Iic_prod ℱ T)
    refine ⟨hpred_T, fun S ↦ ?_⟩
    rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
    have hX_lp : MemLp (Function.uncurry X_N) 2 ((timeMeasure S).prod P) :=
      hX_vec.memLp_timeMeasure hW_cont S
    have hC_nn : 0 ≤ 2 * |ε| * Mσ := by positivity
    refine ((hX_lp.norm).const_mul (2 * |ε| * Mσ)).mono
      (hpred_T.mono ℱ.predictable_le_prod).aestronglyMeasurable (.of_forall fun p ↦ ?_)
    dsimp only [Function.uncurry, η_T, τT]
    split_ifs with hs
    · have hsT : p.1 ≤ T := WithTop.coe_le_coe.mp hs
      dsimp only [η_raw, η₁, F, A]
      rw [fderiv_one_add_norm_sq, inner_smul_right, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_pos (Real.exp_pos _), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have hexp1 : Real.exp (-c * (p.1 : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [p.1.coe_nonneg])
      have hcs : |⟪X_N p.1 p.2, σN k p.1 (X_N p.1 p.2)⟫_ℝ| ≤
          ‖X_N p.1 p.2‖ * ‖σN k p.1 (X_N p.1 p.2)‖ := abs_real_inner_le_norm _ _
      have hσb : ‖σN k p.1 (X_N p.1 p.2)‖ ≤ Mσ :=
        truncDiffusion_norm_le (by linarith) hdiss hlipN hsT k (X_N p.1 p.2)
      have h1 : |⟪X_N p.1 p.2, σN k p.1 (X_N p.1 p.2)⟫_ℝ| ≤ Mσ * ‖X_N p.1 p.2‖ :=
        hcs.trans (by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right hσb (norm_nonneg _))
      have h2 : 2 * |ε| * |⟪X_N p.1 p.2, σN k p.1 (X_N p.1 p.2)⟫_ℝ| ≤
          2 * |ε| * (Mσ * ‖X_N p.1 p.2‖) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 : Real.exp (-c * (p.1 : ℝ)) *
          (2 * |ε| * |⟪X_N p.1 p.2, σN k p.1 (X_N p.1 p.2)⟫_ℝ|) ≤
          1 * (2 * |ε| * (Mσ * ‖X_N p.1 p.2‖)) :=
        mul_le_mul hexp1 h2 (by positivity) zero_le_one
      have h4 : ‖2 * |ε| * Mσ * ‖X_N p.1 p.2‖‖ = 2 * |ε| * Mσ * ‖X_N p.1 p.2‖ :=
        Real.norm_of_nonneg (by positivity)
      rw [h4]
      linarith
    · rw [norm_zero]
      exact norm_nonneg _
  let ψ (ω : Ω) : ℝ := psiWeight (x₀ ω)
  have hψ_sm : StronglyMeasurable[ℱ 0] ψ :=
    continuous_psiWeight.stronglyMeasurable.comp_measurable hx₀_meas.measurable
  have hψ_bdd : ∃ K : ℝ, ∀ ω, |ψ ω| ≤ K :=
    ⟨1, fun ω ↦ by rw [abs_of_nonneg (psiWeight_nonneg _)]; exact psiWeight_le_one _⟩
  let ψη_T (k : ι) (s : ℝ≥0) (ω : Ω) : ℝ := ψ ω * η_T k s ω
  have hψη_bi (k : ι) : BrownianIntegrable ℱ P (ψη_T k) :=
    (hη_T_bi k).mul_of_stronglyMeasurable_zero hψ_sm hψ_bdd
  let M (t : ℝ≥0) (ω : Ω) : ℝ := indepMultiIto hW ψη_T t ω
  have hM_mart : Martingale M ℱ P := hW.martingale_indepMultiIto hW_cont hψη_bi
  have hM_eq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      M t ω = ψ ω * multiLocalItoIntegral hW η_raw (min t T) ω := by
    have hk_eq (k : ι) : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        (hWc k).itoIntegral (ψη_T k) t ω =
          ψ ω * (hWc k).localItoIntegral (η_raw k) (min t T) ω := by
      have h1 := (hWc k).itoIntegral_mul_of_stronglyMeasurable_zero (hW_cont k) (hη_T_bi k)
        hψ_sm hψ_bdd
      have h2 := (hWc k).localItoIntegral_eq_itoIntegral_indist (hW_cont k) (hη_T_bi k)
      have h3 := (hWc k).stoppedProcess_localItoIntegral_indist (hW_cont k) (hη_raw_loc k) hτT
      filter_upwards [h1, h2, h3] with ω hω1 hω2 hω3 t
      have hstop : stoppedProcess ((hWc k).localItoIntegral (η_raw k)) τT t ω =
          (hWc k).localItoIntegral (η_raw k) (min t T) ω := by
        simp only [stoppedProcess, τT, ← WithTop.coe_min, WithTop.untopA]
        rfl
      rw [hω1 t, ← hω2 t, ← hω3 t, hstop]
    filter_upwards [ae_all_iff.mpr hk_eq] with ω hω t
    dsimp only [M]
    rw [indepMultiIto_apply, multiLocalItoIntegral_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ hω k t
  -- Step D: Supermartingale property for Z(t) = ψ(x₀) * exp (-c * min t T) * (1 + ‖X_N (min t T)‖²)
  let Z (t : ℝ≥0) (ω : Ω) : ℝ :=
    ψ ω * Real.exp (-c * ((min t T : ℝ≥0) : ℝ)) * (1 + ‖X_N (min t T) ω‖ ^ 2)
  have hZ_ad : StronglyAdapted ℱ Z := fun t ↦ by
    have hψt : StronglyMeasurable[ℱ t] ψ := hψ_sm.mono (ℱ.mono zero_le)
    have hXt : StronglyMeasurable[ℱ t] (X_N (min t T)) :=
      (hX_pred.stronglyAdapted (min t T)).mono (ℱ.mono (min_le_left t T))
    have hUt : StronglyMeasurable[ℱ t] (fun ω ↦ 1 + ‖X_N (min t T) ω‖ ^ 2) :=
      (continuous_const.add (continuous_norm.pow 2)).stronglyMeasurable.comp_measurable
        hXt.measurable
    exact (hψt.mul stronglyMeasurable_const).mul hUt
  have hZ_nn (t : ℝ≥0) : 0 ≤ᵐ[P] Z t := .of_forall fun ω ↦ by
    dsimp only [Z]
    exact mul_nonneg (mul_nonneg (psiWeight_nonneg _) (Real.exp_pos _).le) (by positivity)
  have hZ_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Z t ω) :=
    hX_cont.mono fun ω hcX ↦
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul
          (NNReal.continuous_coe.comp (continuous_id.min continuous_const))))).mul
        (continuous_const.add ((hcX.comp (continuous_id.min continuous_const)).norm.pow 2))
  have hZ_int (t : ℝ≥0) : Integrable (Z t) P := by
    have hlp := hX_vec.memLp (min t T)
    have hU_int : Integrable (fun ω ↦ 1 + ‖X_N (min t T) ω‖ ^ 2) P :=
      (integrable_const (1 : ℝ)).add
        ((memLp_two_iff_integrable_sq_norm hlp.aestronglyMeasurable).mp hlp)
    refine hU_int.mono' ((hZ_ad t).mono (ℱ.le t)).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    have hnn : 0 ≤ Z t ω := mul_nonneg (mul_nonneg (psiWeight_nonneg _) (Real.exp_pos _).le)
      (by positivity)
    rw [Real.norm_of_nonneg hnn]
    dsimp only [Z]
    have h1 : ψ ω * Real.exp (-c * ((min t T : ℝ≥0) : ℝ)) ≤ 1 := by
      have hexp : Real.exp (-c * ((min t T : ℝ≥0) : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [(min t T).coe_nonneg])
      exact (mul_le_mul (psiWeight_le_one _) hexp (Real.exp_pos _).le zero_le_one).trans_eq
        (one_mul 1)
    nlinarith [show (0 : ℝ) ≤ 1 + ‖X_N (min t T) ω‖ ^ 2 by positivity]
  have hbU_eval (s : ℝ≥0) (ω : Ω) :
      bU s ω = 2 * ⟪X_N s ω, bN s (X_N s ω)⟫_ℝ + ε ^ 2 * diffusionNormSq σN s (X_N s ω) := by
    dsimp only [bU, F]
    rw [fderiv_one_add_norm_sq, diffusionNormSq_apply]
    congr 1
    have hsum : (∑ k : ι, fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ n ↦ 1 + ‖y‖ ^ 2))
        (X_N s ω) (ε • σN k s (X_N s ω)) (ε • σN k s (X_N s ω))) =
        ∑ k : ι, 2 * (ε ^ 2 * ‖σN k s (X_N s ω)‖ ^ 2) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [fderiv_fderiv_one_add_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hsum, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  have hZ_super : Supermartingale Z ℱ P := by
    refine ⟨hZ_ad, fun s t hst ↦ ?_, hZ_int⟩
    have hle_ae : Z t ≤ᵐ[P] fun ω ↦ Z s ω + (M t ω - M s ω) := by
      filter_upwards [hito_exp, hM_eq, hbU_int, hX_cont] with ω hito hM hbω hcX
      have ht_eq := hito (min t T) (min_le_right t T)
      have hs_eq := hito (min s T) (min_le_right s T)
      have hmin_le : min s T ≤ min t T := min_le_min_right T hst
      let d (u : ℝ≥0) : ℝ := Real.exp (A u ω) * (a u ω * U u ω + bU u ω)
      have hd_int : IntegrableOn d (Set.Iic T) nnvolume := by
        have hcont1 : Continuous (fun u : ℝ≥0 ↦ Real.exp (A u ω) * (a u ω * U u ω)) :=
          (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
            (continuous_const.mul (continuous_const.add (hcX.norm.pow 2)))
        have hint1 : IntegrableOn (fun u : ℝ≥0 ↦ Real.exp (A u ω) * (a u ω * U u ω))
            (Set.Iic T) nnvolume :=
          (hcont1.continuousOn.integrableOn_compact isCompact_Icc).mono_set
            (fun u hu ↦ ⟨zero_le, hu⟩)
        have hint2 : IntegrableOn (fun u : ℝ≥0 ↦ Real.exp (A u ω) * bU u ω)
            (Set.Iic T) nnvolume := by
          refine Integrable.mono hbω
            (((Real.continuous_exp.comp
              (continuous_const.mul NNReal.continuous_coe)).aestronglyMeasurable).mul
              hbω.aestronglyMeasurable) ?_
          refine (ae_restrict_mem measurableSet_Iic).mono fun u _ ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs]
          have hexp1 : Real.exp (A u ω) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by dsimp only [A]; nlinarith [u.coe_nonneg])
          nlinarith [abs_nonneg (bU u ω)]
        have hrew : d = fun u ↦ Real.exp (A u ω) * (a u ω * U u ω) +
            Real.exp (A u ω) * bU u ω := by
          ext u; dsimp only [d]; ring
        rw [hrew]
        exact hint1.add hint2
      have hsplit : (∫ u in Set.Iic (min t T), d u ∂nnvolume) -
          (∫ u in Set.Iic (min s T), d u ∂nnvolume) =
          ∫ u in Set.Ioc (min s T) (min t T), d u ∂nnvolume := by
        have hunion : Set.Iic (min t T) = Set.Iic (min s T) ∪ Set.Ioc (min s T) (min t T) := by
          ext u
          simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
          constructor
          · intro hu
            by_cases hus : u ≤ min s T
            · exact Or.inl hus
            · exact Or.inr ⟨not_le.mp hus, hu⟩
          · rintro (hu | hu)
            · exact hu.trans hmin_le
            · exact hu.2
        have hdisj : Disjoint (Set.Iic (min s T)) (Set.Ioc (min s T) (min t T)) :=
          Set.disjoint_left.mpr fun u hu1 hu2 ↦ not_lt_of_ge hu1 hu2.1
        rw [hunion, setIntegral_union hdisj measurableSet_Ioc
          (hd_int.mono_set (Set.Iic_subset_Iic.mpr (min_le_right s T)))
          (hd_int.mono_set
            (Set.Ioc_subset_Iic_self.trans (Set.Iic_subset_Iic.mpr (min_le_right t T))))]
        ring
      have hnonpos : ∫ u in Set.Ioc (min s T) (min t T), d u ∂nnvolume ≤ 0 := by
        refine setIntegral_nonpos measurableSet_Ioc fun u hu ↦ ?_
        have huT : u ≤ T := hu.2.trans (min_le_right t T)
        dsimp only [d, a, U]
        rw [hbU_eval u ω]
        refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
        have hdiss_u := hdissN.two_inner_add_eps_sq_diffusion_le hε huT (X_N u ω)
        have hc_eq : c = 2 * K_T ^ 2 + ε ^ 2 * K_T ^ 2 := by dsimp only [c]; ring
        linarith
      have hZt : Z t ω - Z 0 ω = M t ω + ψ ω * ∫ u in Set.Iic (min t T), d u ∂nnvolume := by
        have hmul := congrArg (fun r ↦ ψ ω * r) ht_eq
        dsimp only [Z, A, U] at hmul ⊢
        simp only [zero_min, NNReal.coe_zero, mul_zero, Real.exp_zero, one_mul, mul_one] at hmul ⊢
        rw [hM t]
        linarith
      have hZs : Z s ω - Z 0 ω = M s ω + ψ ω * ∫ u in Set.Iic (min s T), d u ∂nnvolume := by
        have hmul := congrArg (fun r ↦ ψ ω * r) hs_eq
        dsimp only [Z, A, U] at hmul ⊢
        simp only [zero_min, NNReal.coe_zero, mul_zero, Real.exp_zero, one_mul, mul_one] at hmul ⊢
        rw [hM s]
        linarith
      have hmul_split : ψ ω * (∫ u in Set.Iic (min t T), d u ∂nnvolume) -
          ψ ω * (∫ u in Set.Iic (min s T), d u ∂nnvolume) =
          ψ ω * ∫ u in Set.Ioc (min s T) (min t T), d u ∂nnvolume := by
        rw [← mul_sub, hsplit]
      have hdiff_nonpos : ψ ω * ∫ u in Set.Ioc (min s T) (min t T), d u ∂nnvolume ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (psiWeight_nonneg _) hnonpos
      linarith
    have hce_mono : P[Z t | ℱ s] ≤ᵐ[P] P[fun ω ↦ Z s ω + (M t ω - M s ω) | ℱ s] :=
      condExp_mono (hZ_int t)
        ((hZ_int s).add ((hM_mart.integrable t).sub (hM_mart.integrable s))) hle_ae
    have hce_rhs : P[fun ω ↦ Z s ω + (M t ω - M s ω) | ℱ s] =ᵐ[P] Z s := by
      have hadd := condExp_add (hZ_int s) ((hM_mart.integrable t).sub (hM_mart.integrable s)) (ℱ s)
      have hsub := condExp_sub (hM_mart.integrable t) (hM_mart.integrable s) (ℱ s)
      have hZs_ce : P[Z s | ℱ s] = Z s :=
        condExp_of_stronglyMeasurable (ℱ.le s) (hZ_ad s) (hZ_int s)
      have hMs_ce : P[M s | ℱ s] = M s :=
        condExp_of_stronglyMeasurable (ℱ.le s) (hM_mart.stronglyAdapted s) (hM_mart.integrable s)
      have hMt_ce : P[M t | ℱ s] =ᵐ[P] M s := hM_mart.condExp_ae_eq hst
      filter_upwards [hadd, hsub, hMt_ce] with ω h1 h2 h3
      change P[fun ω' ↦ Z s ω' + (M t ω' - M s ω') | ℱ s] ω = Z s ω
      rw [show (fun ω' ↦ Z s ω' + (M t ω' - M s ω')) = Z s + (M t - M s) from rfl,
        h1, Pi.add_apply, hZs_ce, h2, Pi.sub_apply, h3, hMs_ce, sub_self, add_zero]
    exact hce_mono.trans hce_rhs.le
  -- Step E: Apply continuous-time Ville maximal inequality and split on {ψ(x₀) ≤ δ}
  have hZ0_le : ∫ ω, Z 0 ω ∂P ≤ 1 := by
    have hle1 : Z 0 ≤ᵐ[P] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hX_zero, hx₀_le] with ω hx0 hle
      dsimp only [Z, ψ]
      simp only [zero_min, NNReal.coe_zero, mul_zero, Real.exp_zero, mul_one]
      rw [hx0]
      have hsq : 1 + ‖x₀_N ω‖ ^ 2 ≤ 1 + ‖x₀ ω‖ ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) hle 2
        linarith
      calc psiWeight (x₀ ω) * (1 + ‖x₀_N ω‖ ^ 2)
          ≤ psiWeight (x₀ ω) * (1 + ‖x₀ ω‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (psiWeight_nonneg _)
        _ = 1 := psiWeight_mul_one_add_norm_sq (x₀ ω)
    calc ∫ ω, Z 0 ω ∂P ≤ ∫ _ω, (1 : ℝ) ∂P := integral_mono_ae (hZ_int 0) (integrable_const 1) hle1
      _ = 1 := by simp
  let m : ℝ := δ * Real.exp (-c * (T : ℝ)) * (1 + N ^ 2)
  have hm_pos : 0 < m := by positivity
  have hsub_ae :
      ({ω | N < sSup ((fun s ↦ ‖X_N s ω‖) '' Set.Icc 0 T)} : Set Ω) ≤ᵐ[P]
        ({ω | m < ⨆ t : Set.Icc (0 : ℝ≥0) T, Z t ω} ∪ {ω | psiWeight (x₀ ω) ≤ δ}) := by
    filter_upwards [hX_cont] with ω hcX hlt
    by_cases hψδ : psiWeight (x₀ ω) ≤ δ
    · exact Or.inr hψδ
    · left
      have hψ_gt : δ < psiWeight (x₀ ω) := not_le.mp hψδ
      have hne : ((fun s ↦ ‖X_N s ω‖) '' Set.Icc 0 T).Nonempty :=
        ⟨‖X_N 0 ω‖, 0, ⟨le_rfl, zero_le⟩, rfl⟩
      have hbdd : BddAbove ((fun s ↦ ‖X_N s ω‖) '' Set.Icc 0 T) :=
        (isCompact_Icc.image hcX.norm).bddAbove
      obtain ⟨_, ⟨t, ht, rfl⟩, hNt⟩ := (lt_csSup_iff hbdd hne).mp hlt
      have hsq : 1 + N ^ 2 < 1 + ‖X_N t ω‖ ^ 2 := by
        have := pow_lt_pow_left₀ hNt (by linarith) two_ne_zero
        linarith
      have hexp : Real.exp (-c * (T : ℝ)) ≤ Real.exp (-c * (t : ℝ)) :=
        Real.exp_le_exp.mpr (by nlinarith [NNReal.coe_le_coe.mpr ht.2])
      have hZ_gt : m < Z t ω := by
        dsimp only [m, Z, ψ]
        rw [min_eq_left ht.2]
        have h1 : δ * Real.exp (-c * (T : ℝ)) < psiWeight (x₀ ω) * Real.exp (-c * (t : ℝ)) :=
          lt_of_lt_of_le (mul_lt_mul_of_pos_right hψ_gt (Real.exp_pos _))
            (mul_le_mul_of_nonneg_left hexp (psiWeight_nonneg _))
        exact mul_lt_mul' h1.le hsq (by positivity)
          (mul_pos (psiWeight_pos _) (Real.exp_pos _))
      have hZ_bdd : BddAbove (Set.range fun u : Set.Icc (0 : ℝ≥0) T ↦ Z u ω) := by
        have hcontZ : Continuous (fun u : ℝ≥0 ↦ Z u ω) :=
          (continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul (NNReal.continuous_coe.comp
              (continuous_id.min continuous_const))))).mul
            (continuous_const.add ((hcX.comp (continuous_id.min continuous_const)).norm.pow 2))
        have himg : Set.range (fun u : Set.Icc (0 : ℝ≥0) T ↦ Z u ω) =
            (fun u : ℝ≥0 ↦ Z u ω) '' Set.Icc 0 T := by
          ext r; simp
        rw [himg]
        exact (isCompact_Icc.image hcontZ).bddAbove
      exact hZ_gt.trans_le (le_ciSup hZ_bdd ⟨t, ht⟩)
  have hmeas_le :
      P.real {ω | N < sSup ((fun s ↦ ‖X_N s ω‖) '' Set.Icc 0 T)} ≤
        P.real {ω | m < ⨆ t : Set.Icc (0 : ℝ≥0) T, Z t ω} +
          P.real {ω | psiWeight (x₀ ω) ≤ δ} := by
    have h1 : P {ω | N < sSup ((fun s ↦ ‖X_N s ω‖) '' Set.Icc 0 T)} ≤
        P {ω | m < ⨆ t : Set.Icc (0 : ℝ≥0) T, Z t ω} + P {ω | psiWeight (x₀ ω) ≤ δ} :=
      (measure_mono_ae hsub_ae).trans (measure_union_le _ _)
    rw [Measure.real_def, Measure.real_def, Measure.real_def,
      ← ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top P _, measure_ne_top P _⟩) h1
  have hville := hZ_super.measureReal_iSup_gt_le hZ_nn hZ_cont T hm_pos
  have hdiv : (∫ ω, Z 0 ω ∂P) / m ≤
      Real.exp ((2 + ε ^ 2) * K_T ^ 2 * (T : ℝ)) / (δ * (1 + N ^ 2)) := by
    calc (∫ ω, Z 0 ω ∂P) / m
        ≤ 1 / m := div_le_div_of_nonneg_right hZ0_le hm_pos.le
      _ = Real.exp ((2 + ε ^ 2) * K_T ^ 2 * (T : ℝ)) / (δ * (1 + N ^ 2)) := by
          dsimp only [m, c]
          rw [show -((2 + ε ^ 2) * K_T ^ 2) * (T : ℝ) = -((2 + ε ^ 2) * K_T ^ 2 * (T : ℝ)) by ring,
            Real.exp_neg]
          have hpos1 : (0 : ℝ) < δ * (1 + N ^ 2) := by positivity
          have hexp_ne : Real.exp ((2 + ε ^ 2) * K_T ^ 2 * (T : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
          field_simp
  linarith

/-- **Asymptotic vanishing of the escape probability (`\eqref{probability N}`, `main.tex`,
line 377)**: for any sequence `X_N` of strong $L^2$ solutions to the `N`-truncated dissipative
perturbed SDEs with `ε ^ 2 ≤ 2` and initial conditions satisfying `‖x₀_N N ω‖ ≤ ‖x₀ ω‖` a.s.,
$$\lim_{N \to \infty} \mathbb{P}\!\left(\sup_{0 \le s \le T} \|X_N(s)\| > N\right) = 0.$$ -/
theorem tendsto_measureReal_sSup_trunc_gt_zero
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {T : ℝ≥0} {K_T ε : ℝ} (hε : ε ^ 2 ≤ 2)
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hdiss : HasDissipativeCoeff T K_T b σ)
    (hlip : ∀ N : ℕ, 1 ≤ N → ∃ L_NT : ℝ, HasLocalLipschitzCoeff T (N : ℝ) L_NT b σ)
    {x₀ : Ω → EuclideanSpace ℝ n} (hx₀_meas : StronglyMeasurable[ℱ 0] x₀)
    {x₀_N : ℕ → Ω → EuclideanSpace ℝ n}
    (hx₀_le : ∀ N : ℕ, 1 ≤ N → ∀ᵐ ω ∂P, ‖x₀_N N ω‖ ≤ ‖x₀ ω‖)
    {X_N : ℕ → ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : ∀ N : ℕ, 1 ≤ N →
      IsPerturbedSDESolution ℱ W P hW.coord_isFilteredPreBrownianReal
        (truncDrift b (N : ℝ)) (truncDiffusion σ (N : ℝ)) ε (x₀_N N) (X_N N)) :
    Tendsto
      (fun N : ℕ ↦ P.real {ω | (N : ℝ) < sSup ((fun s ↦ ‖X_N N s ω‖) '' Set.Icc 0 T)})
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  rw [Metric.tendsto_atTop]
  intro η hη
  let A (k : ℕ) : Set Ω := {ω | psiWeight (x₀ ω) ≤ 1 / ((k : ℝ) + 1)}
  have hA_meas (k : ℕ) : MeasurableSet (A k) :=
    measurableSet_le (measurable_psiWeight.comp (hx₀_meas.mono (ℱ.le 0)).measurable)
      measurable_const
  have hA_anti : Antitone A := by
    intro k₁ k₂ hk ω hω
    simp only [A, Set.mem_ofPred_eq] at hω ⊢
    refine hω.trans ?_
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
  have hA_inter : (⋂ k : ℕ, A k) = ∅ := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall, A, Set.mem_ofPred_eq,
      not_le]
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (psiWeight_pos (x₀ ω))
    exact ⟨k, hk⟩
  have hA_lim : Tendsto (fun k : ℕ ↦ P.real (A k)) atTop (𝓝 0) := by
    have h1 := tendsto_measure_iInter_atTop (μ := P)
      (fun k ↦ (hA_meas k).nullMeasurableSet) hA_anti ⟨0, measure_ne_top P _⟩
    rw [hA_inter, measure_empty] at h1
    have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    simpa only [Function.comp_def, ENNReal.toReal_zero, Measure.real_def] using h2
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hA_lim (η / 2) (half_pos hη)
  have hAk_lt : P.real (A k) < η / 2 := by
    have h := hk k le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h
    exact h
  let δ : ℝ := 1 / ((k : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  let C : ℝ := Real.exp ((2 + ε ^ 2) * K_T ^ 2 * (T : ℝ))
  have hdenom : Tendsto (fun N : ℕ ↦ δ * (1 + (N : ℝ) ^ 2)) atTop atTop := by
    have hsq : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun N : ℕ ↦ 1 + (N : ℝ) ^ 2) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1 hsq
    exact Tendsto.const_mul_atTop hδ h1
  have hfrac_lim : Tendsto (fun N : ℕ ↦ C / (δ * (1 + (N : ℝ) ^ 2))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hdenom
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hfrac_lim (η / 2) (half_pos hη)
  refine ⟨max N₁ 1, fun N hN ↦ ?_⟩
  have hN_ge1 : 1 ≤ N := (le_max_right N₁ 1).trans hN
  have hN_geN1 : N₁ ≤ N := (le_max_left N₁ 1).trans hN
  obtain ⟨L_NT, hlipN⟩ := hlip N hN_ge1
  have hbound := measureReal_sSup_trunc_gt_le hW hW_cont
    (by exact_mod_cast hN_ge1 : (1 : ℝ) ≤ (N : ℝ)) hε hδ hdiss hlipN hx₀_meas
    (hx₀_le N hN_ge1) (hX N hN_ge1)
  have hfrac_lt : C / (δ * (1 + (N : ℝ) ^ 2)) < η / 2 := by
    have h := hN₁ N hN_geN1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h
  have hδ_lt : P.real {ω | psiWeight (x₀ ω) ≤ δ} < η / 2 := hAk_lt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  change P.real {ω | (N : ℝ) < sSup ((fun s ↦ ‖X_N N s ω‖) '' Set.Icc 0 T)} < η
  dsimp only [C] at hfrac_lt
  linarith

end SupermartingaleMaximalBound

end Papers.arxiv_2211_03839

end
end
