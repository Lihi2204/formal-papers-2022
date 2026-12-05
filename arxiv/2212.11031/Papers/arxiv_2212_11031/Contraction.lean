module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Nieman, Botond Szabo, Harry van
   Zanten, "Uncertainty quantification for sparse spectral variational approximations in
   Gaussian process regression", arXiv:2212.11031, https://arxiv.org/abs/2212.11031. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11031.Defs
public import Papers.arxiv_2212_11031.MatrixBounds
public import Papers.arxiv_2212_11031.MeanLoss

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Sqrt

/-!
# Posterior Contraction Rates

This module formalizes Section 3, Theorem `t:contraction` (eqs. `eq:thm:contraction`,
`def:spread`), and Appendix A.1 (`sec:proof:thm:contraction`, eqs. `e:normSq`,
`e:learningcurve`) of Nieman, Szabo, and van Zanten (`arXiv:2212.11031`):

- **Pointwise posterior Markov bound**: for any threshold `t > 0`, Markov's inequality and the
  exact posterior spread identity `integral_norm_sq_sub_varPostMean` (`e:normSq`) yield
  $\Psi(\|f - f_0\| \ge t \mid \boldsymbol{x}, \boldsymbol{y}) \le
  2 t^{-2}(\mathrm{tr}(C_m) + \sum_{j \ge m} \lambda_j + \|\hat{f}_m^{\mathrm{v}} - f_0\|^2)$.
- **Measurability and integrability**: using the pushforward representation
  `varPostMeasure_eq_map_stdGaussian_prod_tail`, the posterior tail probability
  $(\boldsymbol{x}, \boldsymbol{y}) \mapsto \Psi(\|f - f_0\| \ge t \mid \boldsymbol{x},
  \boldsymbol{y})$ is measurable and integrable under `obsMeasure μ σ f₀ n`.
- **Expected posterior spread identity and bound** (`e:normSq`, `e:learningcurve`): projecting
  `obsMeasure` onto `designMeasure` and combining with `integral_trace_varCovMatrix_le` gives
  $\mathrm{P}_0 \Psi[\|f - \hat{f}_m^{\mathrm{v}}\|^2 \mid \boldsymbol{x}, \boldsymbol{y}]
  \lesssim V_n$.
- **Theorem `t:contraction`**: combining the expected spread bound with Lemma `l:loss`
  (`lemma_loss_general`), the posterior tail probability $\mathrm{P}_0 \Psi(\|f - f_0\| \ge
  M_n \epsilon_n \mid \boldsymbol{x}, \boldsymbol{y}) \to 0$ for every $M_n \to \infty$, proved
  for arbitrary dominating positive rates $\epsilon_n$ and $n$-dependent eigenvalues
  (`theorem_contraction_of_le_general`), for the exact rate $\epsilon_n = \sqrt{B_n + V_n + W_n}$
  (`theorem_contraction_general`), and for fixed eigenvalues (`theorem_contraction`).

## Main declarations

- `Papers.arxiv_2212_11031.varPostMeasure_norm_sub_ge_le`
- `Papers.arxiv_2212_11031.measurable_varPostMeasure_norm_sub_ge`
- `Papers.arxiv_2212_11031.integrable_varPostMeasure_norm_sub_ge`
- `Papers.arxiv_2212_11031.obsMeasure_map_fst`
- `Papers.arxiv_2212_11031.expected_integral_norm_sq_sub_varPostMean_eq`
- `Papers.arxiv_2212_11031.expected_integral_norm_sq_sub_varPostMean_le`
- `Papers.arxiv_2212_11031.theorem_contraction_of_le_general`
- `Papers.arxiv_2212_11031.theorem_contraction_of_le`
- `Papers.arxiv_2212_11031.theorem_contraction_general`
- `Papers.arxiv_2212_11031.theorem_contraction`

## Source correspondence

- Theorem `t:contraction`, eqs. `eq:thm:contraction`, `def:spread` (Section 3), and
  Appendix A.1 (`sec:proof:thm:contraction`, eqs. `e:normSq`, `e:learningcurve`) in
  `variationalUQ.tex` (`arXiv:2212.11031`).
-/

public section

namespace Papers.arxiv_2212_11031

open MeasureTheory ProbabilityTheory Matrix InnerProductSpace Filter
open scoped InnerProductSpace BigOperators ENNReal NNReal MatrixOrder Topology

section PointwiseMarkovBound

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private lemma norm_add_sq_le_two_mul {E : Type*} [SeminormedAddCommGroup E] (u v : E) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h1 : ‖u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
  nlinarith [sq_nonneg (‖u‖ - ‖v‖)]

/-- **Pointwise posterior Markov bound** (Appendix A.1, lines 569--579): for any threshold
$t > 0$,
$\Psi(\|f - f_0\| \ge t \mid \boldsymbol{x}, \boldsymbol{y}) \le
t^{-2} \bigl(2 (\mathrm{tr}(C_m) + \sum_{j \ge m} \lambda_j) +
2 \|\hat{f}_m^{\mathrm{v}} - f_0\|^2\bigr)$. -/
theorem varPostMeasure_norm_sub_ge_le [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {lam : ℕ → ℝ} (hlam_nn : ∀ j, 0 ≤ lam j)
    (hlam_sum : Summable lam) (σ : ℝ) (φ : ℕ → X → ℝ)
    {n : ℕ} (m : ℕ) (x : Fin n → X) (y : Fin n → ℝ) (f₀_L2 : Lp ℝ 2 μ)
    {t : ℝ} (ht : 0 < t) :
    (varPostMeasure b lam σ φ m x y).real {f | t ≤ ‖f - f₀_L2‖} ≤
      t⁻¹ ^ 2 * (2 * ((varCovMatrix lam σ φ m x).trace + ∑' j : ℕ, tailEigenvalues lam m j) +
        2 * ‖varPostMean b lam σ φ m x y - f₀_L2‖ ^ 2) := by
  have : SecondCountableTopology (Lp ℝ 2 μ) := secondCountableTopology_of_hilbertBasis b
  set P := varPostMeasure b lam σ φ m x y
  set c := varPostMean b lam σ φ m x y
  set A : Set (Lp ℝ 2 μ) := {f | t ≤ ‖f - f₀_L2‖}
  have hA_meas : MeasurableSet A :=
    measurableSet_le measurable_const (continuous_id.sub continuous_const).norm.measurable
  have hint_f0 : Integrable (fun f : Lp ℝ 2 μ ↦ ‖f - f₀_L2‖ ^ 2) P :=
    ((IsGaussian.memLp_id P 2 (by simp)).sub (memLp_const f₀_L2)).integrable_norm_pow (by norm_num)
  have hint_c : Integrable (fun f : Lp ℝ 2 μ ↦ ‖f - c‖ ^ 2) P :=
    ((IsGaussian.memLp_id P 2 (by simp)).sub (memLp_const c)).integrable_norm_pow (by norm_num)
  have hmarkov : t ^ 2 * P.real A ≤ ∫ f, ‖f - f₀_L2‖ ^ 2 ∂P := by
    rw [show t ^ 2 * P.real A = ∫ _ in A, t ^ 2 ∂P by
      rw [setIntegral_const, smul_eq_mul, mul_comm]]
    refine (setIntegral_mono_on (integrableOn_const (hs := measure_ne_top P A))
      hint_f0.integrableOn hA_meas fun f hf ↦ pow_le_pow_left₀ ht.le hf 2).trans
      (setIntegral_le_integral hint_f0 (ae_of_all _ fun _ ↦ sq_nonneg _))
  have htri : ∫ f, ‖f - f₀_L2‖ ^ 2 ∂P ≤
      2 * ((varCovMatrix lam σ φ m x).trace + ∑' j : ℕ, tailEigenvalues lam m j) +
        2 * ‖c - f₀_L2‖ ^ 2 := by
    have hpt : ∀ f : Lp ℝ 2 μ, ‖f - f₀_L2‖ ^ 2 ≤ 2 * ‖f - c‖ ^ 2 + 2 * ‖c - f₀_L2‖ ^ 2 :=
      fun f ↦ by
        have hsplit : f - f₀_L2 = (f - c) + (c - f₀_L2) := by abel
        rw [hsplit]
        exact norm_add_sq_le_two_mul (f - c) (c - f₀_L2)
    have hmono := integral_mono hint_f0 ((hint_c.const_mul 2).fun_add (integrable_const _)) hpt
    rw [integral_add (hint_c.const_mul 2) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul,
      integral_norm_sq_sub_varPostMean b hlam_nn hlam_sum σ φ m x y] at hmono
    exact hmono
  have hcomb : t ^ 2 * P.real A ≤
      2 * ((varCovMatrix lam σ φ m x).trace + ∑' j : ℕ, tailEigenvalues lam m j) +
        2 * ‖c - f₀_L2‖ ^ 2 := hmarkov.trans htri
  have hmul := mul_le_mul_of_nonneg_left hcomb (sq_nonneg t⁻¹)
  have hcancel : t⁻¹ ^ 2 * (t ^ 2 * P.real A) = P.real A := by
    field_simp [ht.ne']
  rwa [hcancel] at hmul

end PointwiseMarkovBound

section MeasurabilityAndIntegrability

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private lemma measurable_cfc_sqrt_varCovMatrix (lam : ℕ → ℝ) (σ : ℝ) {φ : ℕ → X → ℝ}
    (hφ_meas : ∀ j, Measurable (φ j)) (n m : ℕ) :
    Measurable (fun x : Fin n → X ↦ CFC.sqrt (varCovMatrix lam σ φ m x)) := by
  have hsqrt_cont :
      ContinuousOn (CFC.sqrt : Matrix (Fin m) (Fin m) ℝ → Matrix (Fin m) (Fin m) ℝ)
        {A | 0 ≤ A} := by
    open scoped Matrix.Norms.L2Operator in
    let := Matrix.l2OpNormedAlgebraReal (n := Fin m) (𝕜 := ℝ)
    exact CFC.continuousOn_sqrt
  have hrestrict_meas :
      Measurable ({A : Matrix (Fin m) (Fin m) ℝ | 0 ≤ A}.domRestrict CFC.sqrt) :=
    (continuousOn_iff_continuous_domRestrict.mp hsqrt_cont).measurable
  have hvar_sub :
      Measurable (fun x : Fin n → X ↦
        (⟨varCovMatrix lam σ φ m x,
          Matrix.nonneg_iff_posSemidef.mpr (posSemidef_varCovMatrix lam σ φ m x)⟩ :
          {A : Matrix (Fin m) (Fin m) ℝ | 0 ≤ A})) :=
    (measurable_varCovMatrix lam σ hφ_meas n m).subtype_mk
  exact hrestrict_meas.comp hvar_sub

private lemma isGaussian_tailGaussianMeasure [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) (m : ℕ) :
    IsGaussian (tailGaussianMeasure b lam m) := by
  have : SecondCountableTopology (Lp ℝ 2 μ) := secondCountableTopology_of_hilbertBasis b
  rw [tailGaussianMeasure_def]
  exact ProbabilityTheory.instIsGaussianHilbertGaussian _ _

/-- The variational posterior tail probability
$(\boldsymbol{x}, \boldsymbol{y}) \mapsto \Psi(\|f - f_0\| \ge t \mid \boldsymbol{x},
\boldsymbol{y})$ is measurable on $\mathcal{X}^n \times \mathbb{R}^n$. -/
theorem measurable_varPostMeasure_norm_sub_ge [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {lam : ℕ → ℝ} (hlam_nn : ∀ j, 0 ≤ lam j)
    (hlam_sum : Summable lam) (σ : ℝ) {φ : ℕ → X → ℝ} (hφ_meas : ∀ j, Measurable (φ j))
    (n m : ℕ) (f₀_L2 : Lp ℝ 2 μ) (t : ℝ) :
    Measurable (fun ω : (Fin n → X) × (Fin n → ℝ) ↦
      (varPostMeasure b lam σ φ m ω.1 ω.2).real {f | t ≤ ‖f - f₀_L2‖}) := by
  have : SecondCountableTopology (Lp ℝ 2 μ) := secondCountableTopology_of_hilbertBasis b
  have : IsGaussian (tailGaussianMeasure b lam m) := isGaussian_tailGaussianMeasure b lam m
  set ν₀ := (stdGaussian (EuclideanSpace ℝ (Fin m))).prod (tailGaussianMeasure b lam m)
  let T : ((Fin n → X) × (Fin n → ℝ)) × (EuclideanSpace ℝ (Fin m) × Lp ℝ 2 μ) → Lp ℝ 2 μ :=
    fun q ↦ varPostMean b lam σ φ m q.1.1 q.1.2 +
      headEmbedCLM b m ((CFC.sqrt (varCovMatrix lam σ φ m q.1.1)).toEuclideanLin q.2.1) + q.2.2
  have hrewrite :
      (fun ω : (Fin n → X) × (Fin n → ℝ) ↦
          (varPostMeasure b lam σ φ m ω.1 ω.2).real {f | t ≤ ‖f - f₀_L2‖}) =
        fun ω ↦ ν₀.real {p | t ≤ ‖T (ω, p) - f₀_L2‖} := by
    ext ω
    have hT_cont : Continuous (fun p ↦ T (ω, p)) := by
      dsimp only [T]
      exact (continuous_const.add ((headEmbedCLM b m).continuous.comp
        ((Matrix.toEuclideanCLM (𝕜 := ℝ)
          (CFC.sqrt (varCovMatrix lam σ φ m ω.1))).continuous.comp continuous_fst))).add
        continuous_snd
    have hset_meas : MeasurableSet {f : Lp ℝ 2 μ | t ≤ ‖f - f₀_L2‖} :=
      measurableSet_le measurable_const (continuous_id.sub continuous_const).norm.measurable
    rw [varPostMeasure_eq_map_stdGaussian_prod_tail b hlam_nn hlam_sum σ φ m ω.1 ω.2,
      Measure.real_def, Measure.map_apply hT_cont.measurable hset_meas, ← Measure.real_def]
    rfl
  rw [hrewrite]
  have hsqrt_meas : ∀ j k : Fin m,
      Measurable fun ω : (Fin n → X) × (Fin n → ℝ) ↦
        CFC.sqrt (varCovMatrix lam σ φ m ω.1) j k := fun j k ↦
    (measurable_pi_apply k).comp ((measurable_pi_apply j).comp
      ((measurable_cfc_sqrt_varCovMatrix lam σ hφ_meas n m).comp measurable_fst))
  have hhead_meas :
      Measurable (fun q : ((Fin n → X) × (Fin n → ℝ)) × (EuclideanSpace ℝ (Fin m) × Lp ℝ 2 μ) ↦
        headEmbedCLM b m ((CFC.sqrt (varCovMatrix lam σ φ m q.1.1)).toEuclideanLin q.2.1)) := by
    have heq :
        (fun q : ((Fin n → X) × (Fin n → ℝ)) × (EuclideanSpace ℝ (Fin m) × Lp ℝ 2 μ) ↦
            headEmbedCLM b m ((CFC.sqrt (varCovMatrix lam σ φ m q.1.1)).toEuclideanLin q.2.1)) =
          fun q ↦ ∑ j : Fin m,
            (∑ k : Fin m, CFC.sqrt (varCovMatrix lam σ φ m q.1.1) j k * q.2.1.ofLp k) • b j.1 := by
      ext q; rw [headEmbedCLM_apply]; rfl
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
    refine (Finset.measurable_sum Finset.univ fun k _ ↦ ?_).smul_const (b j.1)
    exact ((hsqrt_meas j k).comp measurable_fst).mul
      ((EuclideanSpace.proj k).continuous.measurable.comp (measurable_fst.comp measurable_snd))
  have hT_meas : Measurable T :=
    (((measurable_varPostMean b lam σ hφ_meas n m).comp measurable_fst).add hhead_meas).add
      (measurable_snd.comp measurable_snd)
  have hS_meas : MeasurableSet
      {q : ((Fin n → X) × (Fin n → ℝ)) × (EuclideanSpace ℝ (Fin m) × Lp ℝ 2 μ) |
        t ≤ ‖T q - f₀_L2‖} :=
    measurableSet_le measurable_const (hT_meas.sub_const f₀_L2).norm
  simpa [Measure.real_def] using (measurable_measure_prodMk_left (ν := ν₀) hS_meas).ennreal_toReal

/-- The variational posterior tail probability is integrable under `obsMeasure μ σ f₀ n`. -/
theorem integrable_varPostMeasure_norm_sub_ge [IsProbabilityMeasure μ]
    [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {lam : ℕ → ℝ} (hlam_nn : ∀ j, 0 ≤ lam j)
    (hlam_sum : Summable lam) (σ : ℝ) {φ : ℕ → X → ℝ} (hφ_meas : ∀ j, Measurable (φ j))
    {f₀ : X → ℝ} (hf₀_meas : Measurable f₀) (n m : ℕ) (f₀_L2 : Lp ℝ 2 μ) (t : ℝ) :
    Integrable (fun ω : (Fin n → X) × (Fin n → ℝ) ↦
      (varPostMeasure b lam σ φ m ω.1 ω.2).real {f | t ≤ ‖f - f₀_L2‖})
      (obsMeasure μ σ f₀ n) := by
  have : IsProbabilityMeasure (obsMeasure μ σ f₀ n) :=
    isProbabilityMeasure_obsMeasure μ σ hf₀_meas n
  refine Integrable.of_bound
    (measurable_varPostMeasure_norm_sub_ge b hlam_nn hlam_sum σ hφ_meas n m f₀_L2
      t).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg measureReal_nonneg]
  simp

end MeasurabilityAndIntegrability

section ExpectedPosteriorSpread

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private lemma measurable_trace_varCovMatrix (lam : ℕ → ℝ) (σ : ℝ) {φ : ℕ → X → ℝ}
    (hφ_meas : ∀ j, Measurable (φ j)) (n m : ℕ) :
    Measurable fun x : Fin n → X ↦ (varCovMatrix lam σ φ m x).trace :=
  Finset.measurable_sum Finset.univ fun j _ ↦
    (measurable_pi_apply j).comp
      ((measurable_pi_apply j).comp (measurable_varCovMatrix lam σ hφ_meas n m))

/-- The first marginal of `obsMeasure μ σ f₀ n` is the i.i.d. design measure `designMeasure μ n`. -/
theorem obsMeasure_map_fst (σ : ℝ)
    {f₀ : X → ℝ} (hf₀_meas : Measurable f₀) (n : ℕ) :
    (obsMeasure μ σ f₀ n).map Prod.fst = designMeasure μ n := by
  rw [obsMeasure_def, Measure.map_map measurable_fst (measurable_obsMap hf₀_meas n)]
  have hcomp : Prod.fst ∘ obsMap f₀ (n := n) = Prod.fst := by ext p; simp [obsMap_apply]
  rw [hcomp, dataMeasure_def, Measure.map_fst_prod, measure_univ, one_smul]

private lemma integrable_trace_varCovMatrix_obsMeasure [IsProbabilityMeasure μ] {lam : ℕ → ℝ}
    (hlam_nn : ∀ j, 0 ≤ lam j) (σ : ℝ) {φ : ℕ → X → ℝ} (hφ_meas : ∀ j, Measurable (φ j))
    {f₀ : X → ℝ} (hf₀_meas : Measurable f₀) (n m : ℕ) :
    Integrable (fun ω : (Fin n → X) × (Fin n → ℝ) ↦ (varCovMatrix lam σ φ m ω.1).trace)
      (obsMeasure μ σ f₀ n) := by
  have h1 : Integrable (fun x : Fin n → X ↦ (varCovMatrix lam σ φ m x).trace)
      ((obsMeasure μ σ f₀ n).map Prod.fst) := by
    rw [obsMeasure_map_fst σ hf₀_meas n]
    exact integrable_trace_varCovMatrix hlam_nn σ hφ_meas n m
  exact (integrable_map_measure
    (measurable_trace_varCovMatrix lam σ hφ_meas n m).aestronglyMeasurable
    measurable_fst.aemeasurable).mp h1

/-- **Expected posterior spread identity** (eq. `e:normSq`, lines 573--578):
$\mathrm{P}_0 \Psi[\|f - \hat{f}_m^{\mathrm{v}}\|^2 \mid \boldsymbol{x}, \boldsymbol{y}] =
\mathrm{P}_0 \mathrm{tr}(C_m) + \sum_{j \ge m} \lambda_j$. -/
theorem expected_integral_norm_sq_sub_varPostMean_eq [IsProbabilityMeasure μ]
    [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {lam : ℕ → ℝ} (hlam_nn : ∀ j, 0 ≤ lam j)
    (hlam_sum : Summable lam) (σ : ℝ) {φ : ℕ → X → ℝ} (hφ_meas : ∀ j, Measurable (φ j))
    {f₀ : X → ℝ} (hf₀_meas : Measurable f₀) (n m : ℕ) :
    ∫ ω, (∫ f, ‖f - varPostMean b lam σ φ m ω.1 ω.2‖ ^ 2
        ∂(varPostMeasure b lam σ φ m ω.1 ω.2)) ∂(obsMeasure μ σ f₀ n) =
      (∫ x, (varCovMatrix lam σ φ m x).trace ∂(designMeasure μ n)) +
        ∑' j : ℕ, tailEigenvalues lam m j := by
  have : IsProbabilityMeasure (obsMeasure μ σ f₀ n) :=
    isProbabilityMeasure_obsMeasure μ σ hf₀_meas n
  simp_rw [integral_norm_sq_sub_varPostMean b hlam_nn hlam_sum σ φ m]
  rw [integral_add (integrable_trace_varCovMatrix_obsMeasure hlam_nn σ hφ_meas hf₀_meas n m)
    (integrable_const _), integral_const, probReal_univ, one_smul]
  congr 1
  rw [← obsMeasure_map_fst (μ := μ) σ hf₀_meas n,
    integral_map measurable_fst.aemeasurable
      (measurable_trace_varCovMatrix lam σ hφ_meas n m).aestronglyMeasurable]

/-- **Expected posterior spread bound** (eqs. `e:normSq` and `e:learningcurve`, lines 570--583):
under $m_n^2 n^{-1} \log n \to 0$ and uniformly bounded antitone eigenvalues $\lambda_{n,j} \ge 0$,
$\mathrm{P}_0 \Psi[\|f - \hat{f}_{m_n}^{\mathrm{v}}\|^2 \mid \boldsymbol{x}, \boldsymbol{y}]
\lesssim V_n$. -/
theorem expected_integral_norm_sq_sub_varPostMean_le [IsProbabilityMeasure μ]
    [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {φ : ℕ → X → ℝ} {Cφ : ℝ}
    (hCφ : 0 < Cφ) (hφ_meas : ∀ j, Measurable (φ j))
    (hφ_ae : ∀ j, (b j : X → ℝ) =ᵐ[μ] φ j) (hφ_bdd : ∀ j x, |φ j x| ≤ Cφ)
    {f₀ : X → ℝ} (hf₀_meas : Measurable f₀)
    {m : ℕ → ℕ} {lam : ℕ → ℕ → ℝ} (hlam_anti : ∀ n, Antitone (lam n))
    (hlam_nn : ∀ n j, 0 ≤ lam n j) (hlam_sum : ∀ n, Summable (lam n))
    (hlam_bdd : ∃ L, ∀ n, lam n 0 ≤ L) {σ : ℝ} (hσ : 0 < σ)
    (hm_tendsto : Tendsto (fun n : ℕ ↦ (m n : ℝ) ^ 2 * Real.log n / n) atTop (𝓝 0)) :
    ∃ K > 0, ∀ᶠ n in atTop,
      ∫ ω, (∫ f, ‖f - varPostMean b (lam n) σ φ (m n) ω.1 ω.2‖ ^ 2
          ∂(varPostMeasure b (lam n) σ φ (m n) ω.1 ω.2)) ∂(obsMeasure μ σ f₀ n) ≤
        K * spreadTerm (lam n) σ n (m n) := by
  obtain ⟨K₀, hK₀_pos, hev⟩ := integral_trace_varCovMatrix_le b hCφ hφ_meas hφ_ae hφ_bdd
    hlam_anti hlam_nn hlam_bdd hσ hm_tendsto
  refine ⟨max K₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right K₀ 1), ?_⟩
  filter_upwards [hev] with n htr
  rw [expected_integral_norm_sq_sub_varPostMean_eq b (hlam_nn n) (hlam_sum n) σ hφ_meas hf₀_meas,
    spreadTerm_def, mul_add]
  have hhead_nn : 0 ≤ (n : ℝ)⁻¹ * ∑ j ∈ Finset.range (m n), nuWeight (lam n) σ n j :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun j _ ↦ nuWeight_nonneg (hlam_nn n) σ n j)
  have htail_nn : 0 ≤ ∑' j : ℕ, tailEigenvalues (lam n) (m n) j :=
    tsum_nonneg fun j ↦ by
      rw [tailEigenvalues_apply]
      split_ifs <;> [exact hlam_nn n j; exact le_rfl]
  have h1 : K₀ * ((n : ℝ)⁻¹ * ∑ j ∈ Finset.range (m n), nuWeight (lam n) σ n j) ≤
      max K₀ 1 * ((n : ℝ)⁻¹ * ∑ j ∈ Finset.range (m n), nuWeight (lam n) σ n j) :=
    mul_le_mul_of_nonneg_right (le_max_left K₀ 1) hhead_nn
  have h2 : ∑' j : ℕ, tailEigenvalues (lam n) (m n) j ≤
      max K₀ 1 * ∑' j : ℕ, tailEigenvalues (lam n) (m n) j :=
    le_mul_of_one_le_left htail_nn (le_max_right K₀ 1)
  linarith

end ExpectedPosteriorSpread

section TheoremContraction

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- **Posterior contraction rate (`t:contraction`, dominating rate & $n$-dependent eigenvalues)**:
for any bounded measurable $f_0 \in L^2(\mathcal{X}, \mu)$, uniformly bounded antitone eigenvalues
$\lambda_{n,j} \ge 0$, $m_n^2 n^{-1} \log n \to 0$, and any eventually positive rate sequence
$\varepsilon_n$ dominating $B_n + V_n + W_n \lesssim \varepsilon_n^2$, the variational posterior
contracts around $f_0$ at rate $\varepsilon_n$:
$\mathrm{P}_0 \Psi(\|f - f_0\| \ge M_n \varepsilon_n \mid \boldsymbol{x}, \boldsymbol{y}) \to 0$
for every $M_n \to \infty$. -/
theorem theorem_contraction_of_le_general [IsProbabilityMeasure μ]
    [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {φ : ℕ → X → ℝ} {Cφ : ℝ}
    (hCφ : 0 < Cφ) (hφ_meas : ∀ j, Measurable (φ j))
    (hφ_ae : ∀ j, (b j : X → ℝ) =ᵐ[μ] φ j) (hφ_bdd : ∀ j x, |φ j x| ≤ Cφ)
    {f₀ : X → ℝ} {M₀ : ℝ} (hf₀_meas : Measurable f₀) (hf₀_bdd : ∀ x, |f₀ x| ≤ M₀)
    (f₀_L2 : Lp ℝ 2 μ) (hf₀_ae : (f₀_L2 : X → ℝ) =ᵐ[μ] f₀)
    {m : ℕ → ℕ} {lam : ℕ → ℕ → ℝ} (hlam_anti : ∀ n, Antitone (lam n))
    (hlam_nn : ∀ n j, 0 ≤ lam n j) (hlam_sum : ∀ n, Summable (lam n))
    (hlam_bdd : ∃ L, ∀ n, lam n 0 ≤ L) {σ : ℝ} (hσ : 0 < σ)
    (hm_tendsto : Tendsto (fun n : ℕ ↦ (m n : ℝ) ^ 2 * Real.log n / n) atTop (𝓝 0))
    {ε : ℕ → ℝ} (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_dom : ∃ C_ε > 0, ∀ᶠ n in atTop,
      contractionRateSq b (lam n) σ n (m n) f₀_L2 ≤ C_ε * (ε n) ^ 2)
    {M : ℕ → ℝ} (hM : Tendsto M atTop atTop) :
    Tendsto
      (fun n : ℕ ↦ ∫ ω, (varPostMeasure b (lam n) σ φ (m n) ω.1 ω.2).real
        {f | M n * ε n ≤ ‖f - f₀_L2‖} ∂(obsMeasure μ σ f₀ n))
      atTop (𝓝 0) := by
  obtain ⟨K₁, hK₁_pos, hev_spread⟩ := expected_integral_norm_sq_sub_varPostMean_le b hCφ hφ_meas
    hφ_ae hφ_bdd hf₀_meas hlam_anti hlam_nn hlam_sum hlam_bdd hσ hm_tendsto
  obtain ⟨K₂, hK₂_pos, hev_loss⟩ := lemma_loss_general b hCφ hφ_meas hφ_ae hφ_bdd hf₀_meas hf₀_bdd
    f₀_L2 hf₀_ae hlam_anti hlam_nn hlam_bdd hσ hm_tendsto
  obtain ⟨C_ε, hC_ε_pos, hev_dom⟩ := hε_dom
  let K : ℝ := 2 * max K₁ K₂ * C_ε
  have hlim_upper : Tendsto (fun n : ℕ ↦ K * (M n)⁻¹ ^ 2) atTop (𝓝 0) := by
    simpa using (((tendsto_inv_atTop_zero.comp hM).pow 2).const_mul K)
  refine squeeze_zero' (Eventually.of_forall fun n ↦
    integral_nonneg fun _ ↦ ENNReal.toReal_nonneg) ?_ hlim_upper
  filter_upwards [hev_spread, hev_loss, hε_pos, hev_dom, hM.eventually_gt_atTop 0]
    with n hspread hloss hεn hdom hMn
  have : IsProbabilityMeasure (obsMeasure μ σ f₀ n) :=
    isProbabilityMeasure_obsMeasure μ σ hf₀_meas n
  set t : ℝ := M n * ε n
  have ht : 0 < t := mul_pos hMn hεn
  have hint_lhs := integrable_varPostMeasure_norm_sub_ge b (hlam_nn n) (hlam_sum n) σ hφ_meas
    hf₀_meas n (m n) f₀_L2 t
  have hint_tr := integrable_trace_varCovMatrix_obsMeasure (μ := μ) (hlam_nn n) σ hφ_meas
    hf₀_meas n (m n)
  have hint_tail : Integrable (fun _ : (Fin n → X) × (Fin n → ℝ) ↦
      ∑' j : ℕ, tailEigenvalues (lam n) (m n) j) (obsMeasure μ σ f₀ n) := integrable_const _
  have hint_spread : Integrable (fun ω : (Fin n → X) × (Fin n → ℝ) ↦
      (varCovMatrix (lam n) σ φ (m n) ω.1).trace +
        ∑' j : ℕ, tailEigenvalues (lam n) (m n) j) (obsMeasure μ σ f₀ n) :=
    hint_tr.fun_add hint_tail
  have hint_mean := integrable_norm_sq_varPostMean_sub b (hlam_nn n) σ hφ_meas hφ_bdd
    hf₀_meas hf₀_bdd n (m n) f₀_L2
  have hmono := integral_mono hint_lhs
    (((hint_spread.const_mul 2).fun_add (hint_mean.const_mul 2)).const_mul (t⁻¹ ^ 2))
    fun ω ↦ varPostMeasure_norm_sub_ge_le b (hlam_nn n) (hlam_sum n) σ φ (m n) ω.1 ω.2 f₀_L2 ht
  rw [integral_const_mul, integral_add (hint_spread.const_mul 2) (hint_mean.const_mul 2),
    integral_const_mul, integral_const_mul] at hmono
  have hspread_eq :
      ∫ ω, ((varCovMatrix (lam n) σ φ (m n) ω.1).trace +
          ∑' j : ℕ, tailEigenvalues (lam n) (m n) j) ∂(obsMeasure μ σ f₀ n) =
        ∫ ω, (∫ f, ‖f - varPostMean b (lam n) σ φ (m n) ω.1 ω.2‖ ^ 2
            ∂(varPostMeasure b (lam n) σ φ (m n) ω.1 ω.2)) ∂(obsMeasure μ σ f₀ n) := by
    simp_rw [integral_norm_sq_sub_varPostMean b (hlam_nn n) (hlam_sum n) σ φ (m n)]
  rw [hspread_eq] at hmono
  have hsum_le :
      2 * (∫ ω, (∫ f, ‖f - varPostMean b (lam n) σ φ (m n) ω.1 ω.2‖ ^ 2
            ∂(varPostMeasure b (lam n) σ φ (m n) ω.1 ω.2)) ∂(obsMeasure μ σ f₀ n)) +
          2 * (∫ ω, ‖varPostMean b (lam n) σ φ (m n) ω.1 ω.2 - f₀_L2‖ ^ 2
            ∂(obsMeasure μ σ f₀ n)) ≤
        2 * max K₁ K₂ * contractionRateSq b (lam n) σ n (m n) f₀_L2 := by
    have h1 := mul_le_mul_of_nonneg_right (le_max_left K₁ K₂)
      (spreadTerm_nonneg (hlam_nn n) σ n (m n))
    have h2 := mul_le_mul_of_nonneg_right (le_max_right K₁ K₂)
      (add_nonneg (biasTerm_nonneg b (lam n) σ n (m n) f₀_L2) (varTerm_nonneg (lam n) σ n (m n)))
    rw [contractionRateSq_def]
    linarith
  have hmax_nn : 0 ≤ 2 * max K₁ K₂ := by positivity
  calc ∫ ω, (varPostMeasure b (lam n) σ φ (m n) ω.1 ω.2).real
        {f | t ≤ ‖f - f₀_L2‖} ∂(obsMeasure μ σ f₀ n)
      ≤ t⁻¹ ^ 2 * (2 * max K₁ K₂ * contractionRateSq b (lam n) σ n (m n) f₀_L2) :=
        hmono.trans (mul_le_mul_of_nonneg_left hsum_le (sq_nonneg t⁻¹))
    _ ≤ t⁻¹ ^ 2 * (2 * max K₁ K₂ * (C_ε * (ε n) ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdom hmax_nn) (sq_nonneg t⁻¹)
    _ = K * (M n)⁻¹ ^ 2 := by
        dsimp only [K, t]
        field_simp [hMn.ne', hεn.ne']

/-- **Posterior contraction rate (`t:contraction`, dominating rate & fixed eigenvalues)**:
specialization of `theorem_contraction_of_le_general` to a fixed nonnegative, antitone, summable
eigenvalue sequence `lam`. -/
theorem theorem_contraction_of_le [IsProbabilityMeasure μ]
    [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {φ : ℕ → X → ℝ} {Cφ : ℝ}
    (hCφ : 0 < Cφ) (hφ_meas : ∀ j, Measurable (φ j))
    (hφ_ae : ∀ j, (b j : X → ℝ) =ᵐ[μ] φ j) (hφ_bdd : ∀ j x, |φ j x| ≤ Cφ)
    {f₀ : X → ℝ} {M₀ : ℝ} (hf₀_meas : Measurable f₀) (hf₀_bdd : ∀ x, |f₀ x| ≤ M₀)
    (f₀_L2 : Lp ℝ 2 μ) (hf₀_ae : (f₀_L2 : X → ℝ) =ᵐ[μ] f₀)
    {m : ℕ → ℕ} {lam : ℕ → ℝ} (hlam_anti : Antitone lam) (hlam_nn : ∀ j, 0 ≤ lam j)
    (hlam_sum : Summable lam) {σ : ℝ} (hσ : 0 < σ)
    (hm_tendsto : Tendsto (fun n : ℕ ↦ (m n : ℝ) ^ 2 * Real.log n / n) atTop (𝓝 0))
    {ε : ℕ → ℝ} (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_dom : ∃ C_ε > 0, ∀ᶠ n in atTop,
      contractionRateSq b lam σ n (m n) f₀_L2 ≤ C_ε * (ε n) ^ 2)
    {M : ℕ → ℝ} (hM : Tendsto M atTop atTop) :
    Tendsto
      (fun n : ℕ ↦ ∫ ω, (varPostMeasure b lam σ φ (m n) ω.1 ω.2).real
        {f | M n * ε n ≤ ‖f - f₀_L2‖} ∂(obsMeasure μ σ f₀ n))
      atTop (𝓝 0) :=
  theorem_contraction_of_le_general b hCφ hφ_meas hφ_ae hφ_bdd hf₀_meas hf₀_bdd f₀_L2 hf₀_ae
    (fun _ ↦ hlam_anti) (fun _ ↦ hlam_nn) (fun _ ↦ hlam_sum) ⟨lam 0, fun _ ↦ le_rfl⟩ hσ
    hm_tendsto hε_pos hε_dom hM

/-- **Posterior contraction rate (`t:contraction`, exact rate & $n$-dependent eigenvalues)**: for
any bounded measurable $f_0 \in L^2(\mathcal{X}, \mu)$, uniformly bounded antitone eigenvalues
$\lambda_{n,j} \ge 0$, and $m_n^2 n^{-1} \log n \to 0$ with eventually strictly positive
$\epsilon_n^2 = B_n + V_n + W_n$,
$\mathrm{P}_0 \Psi(\|f - f_0\| \ge M_n \epsilon_n \mid \boldsymbol{x}, \boldsymbol{y}) \to 0$
for every $M_n \to \infty$. -/
theorem theorem_contraction_general [IsProbabilityMeasure μ]
    [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {φ : ℕ → X → ℝ} {Cφ : ℝ}
    (hCφ : 0 < Cφ) (hφ_meas : ∀ j, Measurable (φ j))
    (hφ_ae : ∀ j, (b j : X → ℝ) =ᵐ[μ] φ j) (hφ_bdd : ∀ j x, |φ j x| ≤ Cφ)
    {f₀ : X → ℝ} {M₀ : ℝ} (hf₀_meas : Measurable f₀) (hf₀_bdd : ∀ x, |f₀ x| ≤ M₀)
    (f₀_L2 : Lp ℝ 2 μ) (hf₀_ae : (f₀_L2 : X → ℝ) =ᵐ[μ] f₀)
    {m : ℕ → ℕ} {lam : ℕ → ℕ → ℝ} (hlam_anti : ∀ n, Antitone (lam n))
    (hlam_nn : ∀ n j, 0 ≤ lam n j) (hlam_sum : ∀ n, Summable (lam n))
    (hlam_bdd : ∃ L, ∀ n, lam n 0 ≤ L) {σ : ℝ} (hσ : 0 < σ)
    (hm_tendsto : Tendsto (fun n : ℕ ↦ (m n : ℝ) ^ 2 * Real.log n / n) atTop (𝓝 0))
    (hrate_pos : ∀ᶠ n in atTop, 0 < contractionRateSq b (lam n) σ n (m n) f₀_L2)
    {M : ℕ → ℝ} (hM : Tendsto M atTop atTop) :
    Tendsto
      (fun n : ℕ ↦ ∫ ω, (varPostMeasure b (lam n) σ φ (m n) ω.1 ω.2).real
        {f | M n * Real.sqrt (contractionRateSq b (lam n) σ n (m n) f₀_L2) ≤ ‖f - f₀_L2‖}
        ∂(obsMeasure μ σ f₀ n))
      atTop (𝓝 0) :=
  theorem_contraction_of_le_general b hCφ hφ_meas hφ_ae hφ_bdd hf₀_meas hf₀_bdd f₀_L2 hf₀_ae
    hlam_anti hlam_nn hlam_sum hlam_bdd hσ hm_tendsto
    (hrate_pos.mono fun _ h ↦ Real.sqrt_pos.mpr h)
    ⟨1, zero_lt_one, hrate_pos.mono fun _ h ↦ by rw [one_mul, Real.sq_sqrt h.le]⟩ hM

/-- **Posterior contraction rate (`t:contraction`, eqs. `eq:thm:contraction`, `def:spread`)**:
for any bounded measurable $f_0 \in L^2(\mathcal{X}, \mu)$, fixed decreasing nonnegative summable
prior eigenvalues $(\lambda_j)$ with at least one positive eigenvalue, and
$m_n^2 n^{-1} \log n \to 0$,
$\mathrm{P}_0 \Psi(\|f - f_0\| \ge M_n \epsilon_n \mid \boldsymbol{x}, \boldsymbol{y}) \to 0$
for every $M_n \to \infty$, where $\epsilon_n = \sqrt{B_n + V_n + W_n}$. -/
theorem theorem_contraction [IsProbabilityMeasure μ]
    [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {φ : ℕ → X → ℝ} {Cφ : ℝ}
    (hCφ : 0 < Cφ) (hφ_meas : ∀ j, Measurable (φ j))
    (hφ_ae : ∀ j, (b j : X → ℝ) =ᵐ[μ] φ j) (hφ_bdd : ∀ j x, |φ j x| ≤ Cφ)
    {f₀ : X → ℝ} {M₀ : ℝ} (hf₀_meas : Measurable f₀) (hf₀_bdd : ∀ x, |f₀ x| ≤ M₀)
    (f₀_L2 : Lp ℝ 2 μ) (hf₀_ae : (f₀_L2 : X → ℝ) =ᵐ[μ] f₀)
    {m : ℕ → ℕ} {lam : ℕ → ℝ} (hlam_anti : Antitone lam) (hlam_nn : ∀ j, 0 ≤ lam j)
    (hlam_sum : Summable lam) (hlam_pos : ∃ j, 0 < lam j) {σ : ℝ} (hσ : 0 < σ)
    (hm_tendsto : Tendsto (fun n : ℕ ↦ (m n : ℝ) ^ 2 * Real.log n / n) atTop (𝓝 0))
    {M : ℕ → ℝ} (hM : Tendsto M atTop atTop) :
    Tendsto
      (fun n : ℕ ↦ ∫ ω, (varPostMeasure b lam σ φ (m n) ω.1 ω.2).real
        {f | M n * Real.sqrt (contractionRateSq b lam σ n (m n) f₀_L2) ≤ ‖f - f₀_L2‖}
        ∂(obsMeasure μ σ f₀ n))
      atTop (𝓝 0) := by
  obtain ⟨j, hj⟩ := hlam_pos
  have hlam0 : 0 < lam 0 := lt_of_lt_of_le hj (hlam_anti (Nat.zero_le j))
  have hrate_pos : ∀ᶠ n : ℕ in atTop, 0 < contractionRateSq b lam σ n (m n) f₀_L2 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hV : 0 < spreadTerm lam σ n (m n) :=
      spreadTerm_pos hlam_nn hlam_sum hlam0 hσ (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) (m n)
    have hB : 0 ≤ biasTerm b lam σ n (m n) f₀_L2 := biasTerm_nonneg b lam σ n (m n) f₀_L2
    have hW : 0 ≤ varTerm lam σ n (m n) := varTerm_nonneg lam σ n (m n)
    rw [contractionRateSq_def]
    linarith
  exact theorem_contraction_general b hCφ hφ_meas hφ_ae hφ_bdd hf₀_meas hf₀_bdd f₀_L2 hf₀_ae
    (fun _ ↦ hlam_anti) (fun _ ↦ hlam_nn) (fun _ ↦ hlam_sum) ⟨lam 0, fun _ ↦ le_rfl⟩ hσ
    hm_tendsto hrate_pos hM

end TheoremContraction

end Papers.arxiv_2212_11031
