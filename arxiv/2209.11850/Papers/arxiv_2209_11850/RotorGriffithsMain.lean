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

public import Papers.arxiv_2209_11850.RotorPolynomialKernel
public import Papers.arxiv_2209_11850.SphericalHeatSemigroup

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Cone Closure Invariance and Griffiths Inequalities for Non-Interacting Rotors

Completing Section 2 (`Theorem 2.1`, lines 404–412 and 465–475) of Ira Herbst,
*Griffiths inequalities for non-interacting rotors* (`arXiv:2209.11850v1`), we combine
polynomial inner-product kernel preservation (`RotorPolynomialKernel.lean`) with the spectral
heat semigroup and Chernoff convergence (`SphericalHeatSemigroup.lean`):

1. **Multi-site spherical heat kernel $U^{\otimes N}(t)$ and closure invariance
   $e^{t\Delta}\mathcal{E} \subseteq \overline{\mathcal{E}}$**: expanding
   $e^{-|\sigma_r - \sigma'_r|^2/(4t)} = e^{-1/(2t)} e^{\langle \sigma_r, \sigma'_r\rangle/(2t)}$
   in a uniformly convergent Taylor series, we show $U^{\otimes N}(t) \mathcal{E} \subseteq
   \overline{\mathcal{E}}$ in $L^2((\mathbb{S}^d)^N)$, iterate $m$ times, and pass to
   $m \to \infty$ via Chernoff's theorem (`tendsto_chernoffApprox_multiSiteHeatKernel`).
2. **Theorem 2.1 (First and second Griffiths inequalities for non-interacting rotors)**:
   deducing $\int \sum_{r=1}^N \langle \nabla_r f, \nabla_r e^{t\Delta} g\rangle\, d\sigma \ge 0$
   by pairing $e^{t\Delta} g \in \overline{\mathcal{E}}$ against $-\Delta f$, we obtain
   $\frac{d}{dt} E[f e^{t\Delta} g] \le 0$ for $t > 0$ and pass to $t \to \infty$ to conclude
   $(E f)(E g) \le E(f g)$ for all $n \ge 2$, $N \in \mathbb{N}$, and $f, g \in \mathcal{E}$.

## Main declarations

- `multiSiteHeatKernelUnnorm`, `multiSiteHeatKernelOp`, `multiSiteHeatKernelCLM`,
  `tendsto_chernoffApprox_multiSiteHeatKernel`: multi-site spherical heat kernel approximation
  $U^{\otimes N}(t)$ and strong convergence $U^{\otimes N}(t/m)^m \to e^{t\Delta}$.
- `rotorConeLp`, `multiSiteHeatKernelCLM_mem_closure_rotorConeLp`,
  `multiSiteHeatSemigroup_mem_closure_rotorConeLp`: $L^2((\mathbb{S}^d)^N)$-closure invariance
  $e^{t\Delta}\mathcal{E} \subseteq \overline{\mathcal{E}}$ (line 465).
- `dirichletForm_multiSiteHeatSemigroupPoly_nonneg`, `antitoneOn_inner_multiSiteHeatSemigroup`,
  `griffiths_second_rotor`, `griffiths_rotor_theorem`: Dirichlet form positivity along
  $e^{t\Delta} g$, monotonicity of $t \mapsto \langle f, e^{t\Delta} g\rangle$, and
  **Theorem 2.1** (lines 404–412).
- `polar_gaussian_const_source_counterexample`, `rotor_griffiths_nonvacuous`: counterexample to
  the literal denominator exponent $-n$ in line 472, and non-vacuity witness for Theorem 2.1 on
  `RotorCone 2 2`.

## Source correspondence

- `main.tex` (`arXiv:2209.11850v1`, Section 2):
  - Closure invariance $e^{t\Delta}\mathcal{E} \subseteq \overline{\mathcal{E}}$ (lines 465–467):
    `multiSiteHeatKernelCLM_mem_closure_rotorConeLp`,
    `multiSiteHeatSemigroup_mem_closure_rotorConeLp`.
  - Monotonicity $(d/dt) E f e^{t\Delta} g \le 0$ and Theorem 2.1 ($E f \ge 0$,
    $E fg \ge E f\, E g$, lines 404–412):
    `dirichletForm_multiSiteHeatSemigroupPoly_nonneg`, `antitoneOn_inner_multiSiteHeatSemigroup`,
    `griffiths_second_rotor`, `griffiths_rotor_theorem`.

## Formalization notes

- `main.tex`, line 472 (`arXiv:2209.11850v1`): the source writes
  $C^{-1} = A_{n-1} \int_0^\infty s^{(\sum n_k + n - 1 + \sum_j n_{1,j})} e^{-s^2/2}\, ds /
  (\sqrt{2\pi})^{-n}$ with exponent $-n$ instead of $+n$ in the denominator $(\sqrt{2\pi})^n$,
  yielding $C_{\mathrm{lit}}^{-1} = 4\pi^2 \ne 1$ for $n = 2$ and $L = 0$
  (`polar_gaussian_const_source_counterexample`). The polar-to-Gaussian conversion
  (`RotorGriffiths.lean`) and all downstream results hold using the true normalization constant
  `sphereGaussianMomentRatio` corresponding to exponent $+n$.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Filter Topology Finset
open scoped ENNReal NNReal BigOperators RealInnerProductSpace ContDiff

namespace Papers.arxiv_2209_11850

private lemma continuous_finset_sum' {α β ι : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_prod' {α β ι : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [CommMonoid β] [ContinuousMul β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma exists_bound_compact {α : Type*} [TopologicalSpace α] [CompactSpace α]
    {f : α → ℝ} (hf : Continuous f) : ∃ C : ℝ, ∀ x, |f x| ≤ C := by
  rcases isEmpty_or_nonempty α with _ | _
  · exact ⟨0, fun x ↦ (IsEmpty.false x).elim⟩
  · obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.abs.continuousOn
    exact ⟨|f x₀|, fun x ↦ hx₀ (Set.mem_univ x)⟩

/-! ### 2. Multi-Site Spherical Heat Kernel $U^{\otimes N}(t)$ and Closure Invariance -/

/-- Multi-site normalized heat kernel $\prod_{r=1}^N c(t) e^{-|\sigma_r - \sigma'_r|^2/(4t)}$. -/
def multiSiteHeatKernelUnnorm (d N : ℕ) (t : ℝ) (σ σ' : RotorConfig (d + 1) N) : ℝ :=
  ∏ r : Fin N, heatKernelNormConst d t * heatKernelUnnorm d t (σ r) (σ' r)

theorem multiSiteHeatKernelUnnorm_def (d N : ℕ) (t : ℝ) (σ σ' : RotorConfig (d + 1) N) :
    multiSiteHeatKernelUnnorm d N t σ σ' =
      ∏ r : Fin N, heatKernelNormConst d t * heatKernelUnnorm d t (σ r) (σ' r) := rfl

theorem multiSiteHeatKernelUnnorm_nonneg (d N : ℕ) (t : ℝ) (σ σ' : RotorConfig (d + 1) N) :
    0 ≤ multiSiteHeatKernelUnnorm d N t σ σ' :=
  Finset.prod_nonneg fun r _ ↦
    mul_nonneg (heatKernelNormConst_pos d t).le (heatKernelUnnorm_nonneg d t (σ r) (σ' r))

theorem multiSiteHeatKernelUnnorm_symm (d N : ℕ) (t : ℝ) (σ σ' : RotorConfig (d + 1) N) :
    multiSiteHeatKernelUnnorm d N t σ σ' = multiSiteHeatKernelUnnorm d N t σ' σ := by
  simp only [multiSiteHeatKernelUnnorm_def, heatKernelUnnorm_symm]

theorem continuous_multiSiteHeatKernelUnnorm (d N : ℕ) (t : ℝ) :
    Continuous (Function.uncurry (multiSiteHeatKernelUnnorm d N t)) := by
  have heq : Function.uncurry (multiSiteHeatKernelUnnorm d N t) =
      fun q : RotorConfig (d + 1) N × RotorConfig (d + 1) N ↦
        ∏ r : Fin N, heatKernelNormConst d t *
          Function.uncurry (heatKernelUnnorm d t) (q.1 r, q.2 r) := rfl
  rw [heq]
  refine continuous_finset_prod' _ fun r _ ↦ continuous_const.mul ?_
  exact (continuous_heatKernelUnnorm d t).comp
    (((continuous_apply r).comp continuous_fst).prodMk ((continuous_apply r).comp continuous_snd))

theorem integral_multiSiteHeatKernelUnnorm_eq_one (d N : ℕ) {t : ℝ} (ht : 0 < t)
    (σ : RotorConfig (d + 1) N) :
    ∫ σ' : RotorConfig (d + 1) N, multiSiteHeatKernelUnnorm d N t σ σ'
      ∂rotorProductMeasure (d + 1) N = 1 := by
  rw [rotorProductMeasure_def]
  simp_rw [multiSiteHeatKernelUnnorm_def]
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (μ := fun _ : Fin N ↦ rotorSphereMeasure (d + 1))
    (f := fun (r : Fin N) (u : RotorSphere (d + 1)) ↦
      heatKernelNormConst d t * heatKernelUnnorm d t (σ r) u)]
  refine Finset.prod_eq_one fun r _ ↦ ?_
  rw [integral_const_mul]
  exact heatKernelNormConst_mul_integral_eq_one d ht (σ r)

/-- Multi-site spherical heat kernel integral operator $U^{\otimes N}(t)$ on
$(\mathbb{S}^d)^N$ (`id` for $t \le 0$). -/
def multiSiteHeatKernelOp (d N : ℕ) (t : ℝ) (g : RotorConfig (d + 1) N → ℝ)
    (σ : RotorConfig (d + 1) N) : ℝ :=
  if 0 < t then
    ∫ σ' : RotorConfig (d + 1) N,
      multiSiteHeatKernelUnnorm d N t σ σ' * g σ' ∂rotorProductMeasure (d + 1) N
  else g σ

theorem multiSiteHeatKernelOp_of_pos (d N : ℕ) {t : ℝ} (ht : 0 < t)
    (g : RotorConfig (d + 1) N → ℝ) (σ : RotorConfig (d + 1) N) :
    multiSiteHeatKernelOp d N t g σ =
      ∫ σ' : RotorConfig (d + 1) N,
        multiSiteHeatKernelUnnorm d N t σ σ' * g σ' ∂rotorProductMeasure (d + 1) N :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

theorem multiSiteHeatKernelOp_of_nonpos (d N : ℕ) {t : ℝ} (ht : t ≤ 0)
    (g : RotorConfig (d + 1) N → ℝ) (σ : RotorConfig (d + 1) N) :
    multiSiteHeatKernelOp d N t g σ = g σ :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht)

private theorem continuous_multiSiteHeatKernelOp_of_integrable (d N : ℕ) {t : ℝ} (ht : 0 < t)
    {g : RotorConfig (d + 1) N → ℝ} (hg : Integrable g (rotorProductMeasure (d + 1) N)) :
    Continuous (multiSiteHeatKernelOp d N t g) := by
  let μN := rotorProductMeasure (d + 1) N
  have heq : multiSiteHeatKernelOp d N t g = fun σ ↦
      ∫ σ' : RotorConfig (d + 1) N, multiSiteHeatKernelUnnorm d N t σ σ' * g σ' ∂μN :=
    funext (multiSiteHeatKernelOp_of_pos d N ht g)
  rw [heq]
  obtain ⟨C, hC⟩ := exists_bound_compact (continuous_multiSiteHeatKernelUnnorm d N t)
  refine MeasureTheory.continuous_of_dominated
    (bound := fun σ' ↦ max C 0 * ‖g σ'‖) ?_ ?_ (hg.norm.const_mul _) ?_
  · intro σ
    exact (((continuous_multiSiteHeatKernelUnnorm d N t).comp
      ((continuous_const (y := σ)).prodMk continuous_id)).aestronglyMeasurable).mul
      hg.aestronglyMeasurable
  · intro σ
    refine ae_of_all _ fun σ' ↦ ?_
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((hC (σ, σ')).trans (le_max_left C 0)) (norm_nonneg _)
  · refine ae_of_all _ fun σ' ↦ ?_
    exact ((continuous_multiSiteHeatKernelUnnorm d N t).comp
      (continuous_id.prodMk (continuous_const (y := σ')))).mul continuous_const

private theorem multiSiteHeatKernelOp_sq_le (d N : ℕ) {t : ℝ} (ht : 0 < t)
    {g : RotorConfig (d + 1) N → ℝ}
    (hg_meas : AEStronglyMeasurable g (rotorProductMeasure (d + 1) N))
    (hg2 : Integrable (fun σ' ↦ g σ' ^ 2) (rotorProductMeasure (d + 1) N))
    (σ : RotorConfig (d + 1) N) :
    (multiSiteHeatKernelOp d N t g σ) ^ 2 ≤
      multiSiteHeatKernelOp d N t (fun σ' ↦ g σ' ^ 2) σ := by
  let μN := rotorProductMeasure (d + 1) N
  let p : RotorConfig (d + 1) N → ℝ := multiSiteHeatKernelUnnorm d N t σ
  have hp_nonneg : ∀ σ', 0 ≤ p σ' := multiSiteHeatKernelUnnorm_nonneg d N t σ
  obtain ⟨C, hC⟩ := exists_bound_compact
    ((continuous_multiSiteHeatKernelUnnorm d N t).comp
      ((continuous_const (y := σ)).prodMk continuous_id))
  have hp_meas : AEStronglyMeasurable p μN :=
    ((continuous_multiSiteHeatKernelUnnorm d N t).comp
      ((continuous_const (y := σ)).prodMk continuous_id)).aestronglyMeasurable
  let u : RotorConfig (d + 1) N → ℝ := fun σ' ↦ Real.sqrt (p σ')
  let v : RotorConfig (d + 1) N → ℝ := fun σ' ↦ Real.sqrt (p σ') * g σ'
  have hu_mem : MemLp u 2 μN :=
    MemLp.of_bound (Real.continuous_sqrt.comp_aestronglyMeasurable hp_meas)
      (Real.sqrt (max C 0)) (ae_of_all _ fun σ' ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sqrt_le_sqrt (((le_abs_self (p σ')).trans (hC σ')).trans (le_max_left C 0)))
  have hv_mem : MemLp v 2 μN := by
    have hv_meas : AEStronglyMeasurable v μN :=
      (Real.continuous_sqrt.comp_aestronglyMeasurable hp_meas).mul hg_meas
    rw [memLp_two_iff_integrable_sq hv_meas]
    have hv_sq : (fun σ' ↦ v σ' ^ 2) = fun σ' ↦ p σ' * g σ' ^ 2 := by
      ext σ'; dsimp only [v]; rw [mul_pow, Real.sq_sqrt (hp_nonneg σ')]
    rw [hv_sq]; exact hg2.bdd_mul hp_meas (ae_of_all _ hC)
  let uL2 : Lp ℝ 2 μN := hu_mem.toLp u
  let vL2 : Lp ℝ 2 μN := hv_mem.toLp v
  have hu_norm : ‖uL2‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hcongr : (fun σ' ↦ inner ℝ (uL2 σ') (uL2 σ')) =ᵐ[μN] p := by
      filter_upwards [hu_mem.coeFn_toLp] with σ' hσ'
      rw [hσ', RCLike.inner_apply, starRingEnd_apply, star_trivial,
        Real.mul_self_sqrt (hp_nonneg σ')]
    rw [integral_congr_ae hcongr, integral_multiSiteHeatKernelUnnorm_eq_one d N ht σ]
  have hv_norm : ‖vL2‖ ^ 2 = multiSiteHeatKernelOp d N t (fun σ' ↦ g σ' ^ 2) σ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, multiSiteHeatKernelOp_of_pos d N ht]
    refine integral_congr_ae ?_
    filter_upwards [hv_mem.coeFn_toLp] with σ' hσ'
    rw [hσ', RCLike.inner_apply, starRingEnd_apply, star_trivial]
    dsimp only [v]; rw [mul_mul_mul_comm, Real.mul_self_sqrt (hp_nonneg σ'), sq]
  have huv_inner : ⟪uL2, vL2⟫ = multiSiteHeatKernelOp d N t g σ := by
    rw [L2.inner_def, multiSiteHeatKernelOp_of_pos d N ht]
    refine integral_congr_ae ?_
    filter_upwards [hu_mem.coeFn_toLp, hv_mem.coeFn_toLp] with σ' huσ' hvσ'
    rw [huσ', hvσ', RCLike.inner_apply, starRingEnd_apply, star_trivial]
    dsimp only [v, u]
    rw [mul_comm (Real.sqrt _ * g _), ← mul_assoc, Real.mul_self_sqrt (hp_nonneg σ')]
  calc (multiSiteHeatKernelOp d N t g σ) ^ 2
      = |⟪uL2, vL2⟫| ^ 2 := by rw [huv_inner, sq_abs]
    _ ≤ (‖uL2‖ * ‖vL2‖) ^ 2 :=
        (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (abs_real_inner_le_norm uL2 vL2)
    _ = ‖uL2‖ ^ 2 * ‖vL2‖ ^ 2 := by ring
    _ = multiSiteHeatKernelOp d N t (fun σ' ↦ g σ' ^ 2) σ := by rw [hu_norm, hv_norm, one_mul]

private theorem integral_multiSiteHeatKernelOp (d N : ℕ) {t : ℝ} (ht : 0 < t)
    {g : RotorConfig (d + 1) N → ℝ} (hg : Integrable g (rotorProductMeasure (d + 1) N)) :
    ∫ σ : RotorConfig (d + 1) N, multiSiteHeatKernelOp d N t g σ
        ∂rotorProductMeasure (d + 1) N =
      ∫ σ' : RotorConfig (d + 1) N, g σ' ∂rotorProductMeasure (d + 1) N := by
  let μN := rotorProductMeasure (d + 1) N
  obtain ⟨C, hC⟩ := exists_bound_compact (continuous_multiSiteHeatKernelUnnorm d N t)
  have hprod : Integrable (fun q : RotorConfig (d + 1) N × RotorConfig (d + 1) N ↦
      multiSiteHeatKernelUnnorm d N t q.1 q.2 * g q.2) (μN.prod μN) :=
    (hg.comp_snd μN).bdd_mul (continuous_multiSiteHeatKernelUnnorm d N t).aestronglyMeasurable
      (ae_of_all _ fun q ↦ hC q)
  simp_rw [multiSiteHeatKernelOp_of_pos d N ht]
  rw [integral_integral_swap hprod]
  refine integral_congr_ae (ae_of_all _ fun σ' ↦ ?_)
  dsimp only
  simp_rw [multiSiteHeatKernelUnnorm_symm d N t _ σ']
  rw [integral_mul_const, integral_multiSiteHeatKernelUnnorm_eq_one d N ht σ', one_mul]

theorem memLp_multiSiteHeatKernelOp (d N : ℕ) {t : ℝ} (ht : 0 < t)
    (f : Lp ℝ 2 (rotorProductMeasure (d + 1) N)) :
    MemLp (multiSiteHeatKernelOp d N t f) 2 (rotorProductMeasure (d + 1) N) :=
  ContinuousMap.memLp (rotorProductMeasure (d + 1) N) ℝ
    ⟨multiSiteHeatKernelOp d N t f,
      continuous_multiSiteHeatKernelOp_of_integrable d N ht ((Lp.memLp f).integrable one_le_two)⟩

private theorem norm_toLp_multiSiteHeatKernelOp_le (d N : ℕ) {t : ℝ} (ht : 0 < t)
    (f : Lp ℝ 2 (rotorProductMeasure (d + 1) N)) :
    ‖(memLp_multiSiteHeatKernelOp d N ht f).toLp (multiSiteHeatKernelOp d N t f)‖ ≤ ‖f‖ := by
  let μN := rotorProductMeasure (d + 1) N
  have hf2 : Integrable (fun σ' ↦ (f : RotorConfig (d + 1) N → ℝ) σ' ^ 2) μN :=
    (Lp.memLp f).integrable_sq
  have hU2 : Integrable
      (multiSiteHeatKernelOp d N t (fun σ' ↦ (f : RotorConfig (d + 1) N → ℝ) σ' ^ 2)) μN :=
    (ContinuousMap.memLp μN ℝ (p := 1)
      ⟨_, continuous_multiSiteHeatKernelOp_of_integrable d N ht hf2⟩).integrable le_rfl
  have hLHS : ‖(memLp_multiSiteHeatKernelOp d N ht f).toLp (multiSiteHeatKernelOp d N t f)‖ ^ 2 =
      ∫ σ, (multiSiteHeatKernelOp d N t f σ) ^ 2 ∂μN := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_multiSiteHeatKernelOp d N ht f).coeFn_toLp] with σ hσ
    rw [hσ, RCLike.inner_apply, starRingEnd_apply, star_trivial, sq]
  have hRHS : ‖f‖ ^ 2 = ∫ σ', (f : RotorConfig (d + 1) N → ℝ) σ' ^ 2 ∂μN := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (ae_of_all _ fun σ' ↦ by
      dsimp only; rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, sq])
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hLHS, hRHS,
    ← integral_multiSiteHeatKernelOp d N ht hf2]
  exact integral_mono (memLp_multiSiteHeatKernelOp d N ht f).integrable_sq hU2
    (multiSiteHeatKernelOp_sq_le d N ht (Lp.aestronglyMeasurable f) hf2)

/-- Multi-site spherical heat kernel contraction $U^{\otimes N}(t)$ on
$L^2((\mathbb{S}^d)^N, d\sigma_1 \cdots d\sigma_N)$ (`ContinuousLinearMap.id` for $t \le 0$). -/
def multiSiteHeatKernelCLM (d N : ℕ) (t : ℝ) :
    Lp ℝ 2 (rotorProductMeasure (d + 1) N) →L[ℝ] Lp ℝ 2 (rotorProductMeasure (d + 1) N) :=
  if ht : 0 < t then
    LinearMap.mkContinuous
      { toFun := fun f ↦
          (memLp_multiSiteHeatKernelOp d N ht f).toLp (multiSiteHeatKernelOp d N t f)
        map_add' := fun f g ↦ by
          obtain ⟨C, hC⟩ := exists_bound_compact (continuous_multiSiteHeatKernelUnnorm d N t)
          have hint (h : Lp ℝ 2 (rotorProductMeasure (d + 1) N)) (σ) :
              Integrable (fun σ' ↦ multiSiteHeatKernelUnnorm d N t σ σ' * h σ')
                (rotorProductMeasure (d + 1) N) :=
            ((Lp.memLp h).integrable one_le_two).bdd_mul
              ((continuous_multiSiteHeatKernelUnnorm d N t).comp
                ((continuous_const (y := σ)).prodMk continuous_id)).aestronglyMeasurable
              (ae_of_all _ fun σ' ↦ hC (σ, σ'))
          refine Lp.ext ?_
          filter_upwards [(memLp_multiSiteHeatKernelOp d N ht (f + g)).coeFn_toLp,
            (memLp_multiSiteHeatKernelOp d N ht f).coeFn_toLp,
            (memLp_multiSiteHeatKernelOp d N ht g).coeFn_toLp,
            Lp.coeFn_add ((memLp_multiSiteHeatKernelOp d N ht f).toLp _)
              ((memLp_multiSiteHeatKernelOp d N ht g).toLp _)] with σ hfg hf hg hadd
          rw [hfg, hadd, Pi.add_apply, hf, hg, multiSiteHeatKernelOp_of_pos d N ht,
            multiSiteHeatKernelOp_of_pos d N ht, multiSiteHeatKernelOp_of_pos d N ht,
            ← integral_add (hint f σ) (hint g σ)]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_add f g] with σ' hσ'
          rw [hσ', Pi.add_apply, mul_add]
        map_smul' := fun c f ↦ by
          refine Lp.ext ?_
          filter_upwards [(memLp_multiSiteHeatKernelOp d N ht (c • f)).coeFn_toLp,
            (memLp_multiSiteHeatKernelOp d N ht f).coeFn_toLp,
            Lp.coeFn_smul c ((memLp_multiSiteHeatKernelOp d N ht f).toLp _)] with σ hcf hf hsmul
          dsimp only [RingHom.id_apply]
          rw [hcf, hsmul, Pi.smul_apply, hf, multiSiteHeatKernelOp_of_pos d N ht,
            multiSiteHeatKernelOp_of_pos d N ht, smul_eq_mul, ← integral_const_mul]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_smul c f] with σ' hσ'
          rw [hσ', Pi.smul_apply, smul_eq_mul]; ring }
      1
      (fun f ↦ by rw [one_mul]; exact norm_toLp_multiSiteHeatKernelOp_le d N ht f)
  else ContinuousLinearMap.id ℝ _

theorem multiSiteHeatKernelCLM_of_pos (d N : ℕ) {t : ℝ} (ht : 0 < t)
    (f : Lp ℝ 2 (rotorProductMeasure (d + 1) N)) :
    multiSiteHeatKernelCLM d N t f =
      (memLp_multiSiteHeatKernelOp d N ht f).toLp (multiSiteHeatKernelOp d N t f) := by
  rw [multiSiteHeatKernelCLM, dite_eq_left_of_eq_true (eq_true ht)]; rfl

theorem multiSiteHeatKernelCLM_of_nonpos (d N : ℕ) {t : ℝ} (ht : t ≤ 0) :
    multiSiteHeatKernelCLM d N t = ContinuousLinearMap.id ℝ _ := by
  rw [multiSiteHeatKernelCLM, dite_eq_right_of_eq_false (eq_false (not_lt.mpr ht))]

theorem norm_multiSiteHeatKernelCLM_le_one (d N : ℕ) (t : ℝ) :
    ‖multiSiteHeatKernelCLM d N t‖ ≤ 1 := by
  by_cases ht : 0 < t
  · rw [multiSiteHeatKernelCLM, dite_eq_left_of_eq_true (eq_true ht)]
    exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  · rw [multiSiteHeatKernelCLM_of_nonpos d N (not_lt.mp ht)]
    exact ContinuousLinearMap.norm_id_le

theorem multiSiteHeatKernelCLM_elementaryTensorLp (d N : ℕ) (t : ℝ)
    (f : Fin N → Lp ℝ 2 (rotorSphereMeasure (d + 1))) :
    multiSiteHeatKernelCLM d N t (elementaryTensorLp d N f) =
      elementaryTensorLp d N (fun r ↦ sphericalHeatKernelCLM d t (f r)) := by
  by_cases ht : 0 < t
  · let μN := rotorProductMeasure (d + 1) N
    let μ := rotorSphereMeasure (d + 1)
    have hae_site : ∀ r : Fin N, ∀ᵐ σ ∂μN,
        (sphericalHeatKernelCLM d t (f r) : RotorSphere (d + 1) → ℝ) (σ r) =
          sphericalHeatKernelOp d t (f r) (σ r) := fun r ↦
      (measurePreserving_eval (fun _ : Fin N ↦ μ) r).quasiMeasurePreserving.ae
        (sphericalHeatKernelCLM_coeFn_of_pos d ht (f r))
    refine Lp.ext ?_
    have h1_ae : (multiSiteHeatKernelCLM d N t (elementaryTensorLp d N f) :
        RotorConfig (d + 1) N → ℝ) =ᵐ[μN]
        multiSiteHeatKernelOp d N t (elementaryTensorLp d N f) := by
      rw [multiSiteHeatKernelCLM_of_pos d N ht]
      exact (memLp_multiSiteHeatKernelOp d N ht (elementaryTensorLp d N f)).coeFn_toLp
    have h2_ae : (elementaryTensorLp d N (fun r ↦ sphericalHeatKernelCLM d t (f r)) :
        RotorConfig (d + 1) N → ℝ) =ᵐ[μN]
        fun σ ↦ ∏ r : Fin N, (sphericalHeatKernelCLM d t (f r) : RotorSphere (d + 1) → ℝ) (σ r) :=
      elementaryTensorLp_def d N (fun r ↦ sphericalHeatKernelCLM d t (f r)) ▸
        TauCeti.coeFn_L2piMul (fun r ↦ sphericalHeatKernelCLM d t (f r))
    filter_upwards [h1_ae, h2_ae, ae_all_iff.mpr hae_site] with σ h1 h2 h3
    rw [h1, h2, multiSiteHeatKernelOp_of_pos d N ht]
    have hint_congr : (∫ σ' : RotorConfig (d + 1) N,
        multiSiteHeatKernelUnnorm d N t σ σ' *
          (elementaryTensorLp d N f : RotorConfig (d + 1) N → ℝ) σ' ∂μN) =
        ∫ σ' : RotorConfig (d + 1) N,
          ∏ r : Fin N, (heatKernelNormConst d t * heatKernelUnnorm d t (σ r) (σ' r)) *
            (f r : RotorSphere (d + 1) → ℝ) (σ' r) ∂μN := by
      have hf_ae : (elementaryTensorLp d N f : RotorConfig (d + 1) N → ℝ) =ᵐ[μN]
          fun σ' ↦ ∏ r : Fin N, (f r : RotorSphere (d + 1) → ℝ) (σ' r) :=
        elementaryTensorLp_def d N f ▸ TauCeti.coeFn_L2piMul f
      refine integral_congr_ae ?_
      filter_upwards [hf_ae] with σ' hσ'
      rw [hσ', multiSiteHeatKernelUnnorm_def, ← Finset.prod_mul_distrib]
    rw [hint_congr]
    dsimp only [μN, μ]
    rw [rotorProductMeasure_def, MeasureTheory.integral_fintype_prod_eq_prod
      (μ := fun _ : Fin N ↦ rotorSphereMeasure (d + 1))
      (f := fun (r : Fin N) (u : RotorSphere (d + 1)) ↦
        (heatKernelNormConst d t * heatKernelUnnorm d t (σ r) u) *
          (f r : RotorSphere (d + 1) → ℝ) u)]
    exact Finset.prod_congr rfl fun r _ ↦ by
      simp_rw [h3 r, sphericalHeatKernelOp_of_pos d ht, mul_assoc, integral_const_mul]
  · have hle : t ≤ 0 := not_lt.mp ht
    rw [multiSiteHeatKernelCLM_of_nonpos d N hle, ContinuousLinearMap.id_apply]
    simp_rw [sphericalHeatKernelCLM_of_nonpos d hle, ContinuousLinearMap.id_apply]

theorem multiSiteHeatKernelCLM_pow_elementaryTensorLp (d N : ℕ) (t : ℝ) (m : ℕ)
    (f : Fin N → Lp ℝ 2 (rotorSphereMeasure (d + 1))) :
    (multiSiteHeatKernelCLM d N t ^ m) (elementaryTensorLp d N f) =
      elementaryTensorLp d N (fun r ↦ (sphericalHeatKernelCLM d t ^ m) (f r)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, multiSiteHeatKernelCLM_elementaryTensorLp]
    congr 1; ext r; rw [pow_succ', mul_apply_eq_comp]

private theorem continuous_elementaryTensorLp (d N : ℕ) :
    Continuous (elementaryTensorLp d N) := by
  let μ := rotorSphereMeasure (d + 1)
  have hsubset : ∀ (s : Finset (Fin N)) (F G : Fin N → Lp ℝ 2 μ),
      (∀ r ∉ s, F r = G r) →
      ‖elementaryTensorLp d N F - elementaryTensorLp d N G‖ ≤
        ∑ r ∈ s, (∏ q ∈ Finset.univ.erase r, max ‖F q‖ ‖G q‖) * ‖F r - G r‖ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro F G hFG
      have heq : F = G := funext fun r ↦ hFG r (Finset.notMem_empty r)
      subst heq; simp
    | @insert r s hr ih =>
      intro F G hFG
      let F' : Fin N → Lp ℝ 2 μ := Function.update F r (G r)
      have hsub1 : elementaryTensorLp d N F - elementaryTensorLp d N F' =
          TauCeti.L2piMul (Function.update F r (F r - G r)) := by
        rw [elementaryTensorLp_def, elementaryTensorLp_def]
        have hadd := TauCeti.L2piMul_update_add r F (F r - G r) (G r)
        rw [sub_add_cancel, Function.update_eq_self] at hadd
        exact sub_eq_iff_eq_add.mpr hadd
      have hnorm1 : ‖elementaryTensorLp d N F - elementaryTensorLp d N F'‖ ≤
          (∏ q ∈ Finset.univ.erase r, max ‖F q‖ ‖G q‖) * ‖F r - G r‖ := by
        rw [hsub1]
        change ‖TauCeti.L2piMul (Function.update F r (F r - G r))‖ ≤ _
        rw [TauCeti.norm_L2piMul_update]
        exact mul_le_mul_of_nonneg_right
          (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun q _ ↦ le_max_left _ _)
          (norm_nonneg _)
      have hih := ih F' G fun q hq ↦ by
        by_cases hqr : q = r
        · subst hqr; simp [F']
        · simp [F', Function.update_of_ne hqr, hFG q (by simp [hq, hqr])]
      have hih' : ‖elementaryTensorLp d N F' - elementaryTensorLp d N G‖ ≤
          ∑ q ∈ s, (∏ u ∈ Finset.univ.erase q, max ‖F u‖ ‖G u‖) * ‖F q - G q‖ := by
        refine hih.trans (Finset.sum_le_sum fun q hq ↦ ?_)
        have hqr : q ≠ r := fun h ↦ hr (h ▸ hq)
        have hF'q : F' q = F q := Function.update_of_ne hqr (G r) F
        rw [hF'q]
        refine mul_le_mul_of_nonneg_right
          (Finset.prod_le_prod₀ (fun _ _ ↦ le_max_of_le_right (norm_nonneg _)) fun u _ ↦ ?_)
          (norm_nonneg _)
        by_cases hur : u = r
        · subst hur; simp [F']
        · simp [F', Function.update_of_ne hur]
      rw [Finset.sum_insert hr]
      exact (norm_sub_le_norm_sub_add_norm_sub _ (elementaryTensorLp d N F') _).trans
        (add_le_add hnorm1 hih')
  rw [Metric.continuous_iff]
  intro F ε hε
  let M : ℝ := ∏ q : Fin N, (‖F q‖ + 1)
  have hM : 0 < M := Finset.prod_pos fun q _ ↦ by linarith [norm_nonneg (F q)]
  refine ⟨min 1 (ε / ((N : ℝ) * M + 1)), lt_min zero_lt_one (by positivity), fun {G} hG ↦ ?_⟩
  rw [dist_pi_lt_iff (lt_min zero_lt_one (by positivity))] at hG
  have hle := hsubset Finset.univ G F (fun r hr ↦ (hr (Finset.mem_univ r)).elim)
  rw [norm_sub_rev] at hle
  rw [dist_eq_norm, norm_sub_rev]
  refine hle.trans_lt ?_
  calc ∑ r : Fin N, (∏ q ∈ Finset.univ.erase r, max ‖G q‖ ‖F q‖) * ‖G r - F r‖
      ≤ ∑ _r : Fin N, M * (ε / ((N : ℝ) * M + 1)) := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        have hGr := (hG r).trans_le (min_le_right _ _)
        rw [dist_eq_norm] at hGr
        have hprod_le : (∏ q ∈ Finset.univ.erase r, max ‖G q‖ ‖F q‖) ≤ M := by
          have h1 : (∏ q ∈ Finset.univ.erase r, max ‖G q‖ ‖F q‖) ≤
              ∏ q ∈ Finset.univ.erase r, (‖F q‖ + 1) := by
            refine Finset.prod_le_prod₀
              (fun _ _ ↦ le_max_of_le_right (norm_nonneg _)) fun q _ ↦ ?_
            have hGq := (hG q).trans_le (min_le_left _ _)
            rw [dist_eq_norm] at hGq
            exact max_le (by linarith [norm_sub_norm_le (G q) (F q)]) (by linarith)
          refine h1.trans ?_
          dsimp only [M]
          rw [← Finset.mul_prod_erase Finset.univ (fun q : Fin N ↦ ‖F q‖ + 1) (Finset.mem_univ r)]
          exact le_mul_of_one_le_left
            (Finset.prod_nonneg fun q _ ↦ by linarith [norm_nonneg (F q)])
            (by linarith [norm_nonneg (F r)])
        exact mul_le_mul hprod_le hGr.le (norm_nonneg _) hM.le
    _ = ((N : ℝ) * M) * (ε / ((N : ℝ) * M + 1)) := by simp [mul_assoc]
    _ < ((N : ℝ) * M + 1) * (ε / ((N : ℝ) * M + 1)) := by gcongr; linarith
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- Strong convergence $U^{\otimes N}(t/m)^m x \to e^{t\Delta} x$ in $L^2((\mathbb{S}^d)^N)$
as $m \to \infty$ for $d \ge 1$ and $t \ge 0$ (Section 2, line 465). -/
theorem tendsto_chernoffApprox_multiSiteHeatKernel {d N : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : 0 ≤ t)
    (x : Lp ℝ 2 (rotorProductMeasure (d + 1) N)) :
    Tendsto (fun m : ℕ ↦ (multiSiteHeatKernelCLM d N (t / (m : ℝ)).toNNReal ^ m) x)
      atTop (𝓝 (multiSiteHeatSemigroup d N hd t.toNNReal x)) := by
  let H := Lp ℝ 2 (rotorProductMeasure (d + 1) N)
  let D : Submodule ℝ H := Submodule.span ℝ (Set.range (multiSiteHarmonicBasis d N))
  have hD_dense : Dense (D : Set H) := dense_iff_closure_eq.mpr
    ((Submodule.topologicalClosure_coe D).symm.trans
      (congrArg SetLike.coe (multiSiteHarmonicBasis d N).dense_span))
  have hpow_norm (s : ℝ) : ∀ k : ℕ, ‖multiSiteHeatKernelCLM d N s ^ k‖ ≤ 1 := by
    intro k
    induction k with
    | zero => rw [pow_zero]; exact ContinuousLinearMap.norm_id_le
    | succ k ih =>
      rw [pow_succ']
      calc ‖multiSiteHeatKernelCLM d N s * multiSiteHeatKernelCLM d N s ^ k‖
          ≤ ‖multiSiteHeatKernelCLM d N s‖ * ‖multiSiteHeatKernelCLM d N s ^ k‖ :=
            norm_mul_le _ _
        _ ≤ 1 * 1 := mul_le_mul (norm_multiSiteHeatKernelCLM_le_one d N s) ih
            (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  refine tendsto_of_dense_contraction hD_dense
    (fun m : ℕ ↦ multiSiteHeatKernelCLM d N (t / (m : ℝ)).toNNReal ^ m)
    (Eventually.of_forall fun m ↦ hpow_norm _ m)
    (multiSiteHeatSemigroup d N hd t.toNNReal)
    ((multiSiteHeatSemigroup d N hd).contracting t.toNNReal) ?_ x
  intro y hy
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨k, rfl⟩ := hz
    have hb_eq : (multiSiteHarmonicBasis d N) k =
        elementaryTensorLp d N (fun r ↦ singleSiteHarmonicBasis d (k r)) := by
      have h1 := DFunLike.congr_fun (multiSiteHarmonicBasis_def d N) k
      rw [h1]
      exact (TauCeti.piHilbertBasis_apply (fun _ ↦ singleSiteHarmonicBasis d) k).trans
        (elementaryTensorLp_def d N _).symm
    have hLHS : (fun a : ℕ ↦
        (multiSiteHeatKernelCLM d N ↑(t / ↑a).toNNReal ^ a) ((multiSiteHarmonicBasis d N) k)) =
        fun a : ℕ ↦ elementaryTensorLp d N
          (fun r ↦ (sphericalHeatKernelCLM d ↑(t / ↑a).toNNReal ^ a)
            (singleSiteHarmonicBasis d (k r))) := funext fun a ↦ by
      rw [hb_eq]
      exact multiSiteHeatKernelCLM_pow_elementaryTensorLp d N _ a _
    rw [hLHS, hb_eq, multiSiteHeatSemigroup_elementaryTensorLp]
    refine (continuous_elementaryTensorLp d N).continuousAt.tendsto.comp ?_
    rw [tendsto_pi_nhds]
    exact fun r ↦
      tendsto_chernoffApprox_sphericalHeatKernel hd ht (singleSiteHarmonicBasis d (k r))
  | zero => simp only [map_zero]; exact tendsto_const_nhds
  | add u v _ _ hu hv => simp only [map_add]; exact hu.add hv
  | smul c u _ hu => simp only [map_smul]; exact hu.const_smul c

/-- Embedded image of the cone $\mathcal{E}$ inside
$L^2((\mathbb{S}^d)^N, d\sigma_1 \cdots d\sigma_N)$. -/
def rotorConeLp (d N : ℕ) : Set (Lp ℝ 2 (rotorProductMeasure (d + 1) N)) :=
  { x | ∃ (g : RotorConfig (d + 1) N → ℝ) (hg : g ∈ RotorCone (d + 1) N),
    x = ContinuousMap.toLp 2 (rotorProductMeasure (d + 1) N) ℝ
      ⟨g, continuous_of_mem_rotorCone hg⟩ }

private theorem abs_exp_sub_sum_range_le {x R : ℝ} (hx : |x| ≤ R) (M : ℕ) :
    |Real.exp x - ∑ k ∈ Finset.range M, x ^ k / (k.factorial : ℝ)| ≤
      Real.exp R - ∑ k ∈ Finset.range M, R ^ k / (k.factorial : ℝ) := by
  have hsum_x : HasSum (fun k : ℕ ↦ x ^ k / (k.factorial : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x).congr_fun fun k ↦ by
      rw [smul_eq_mul, div_eq_inv_mul]
  have hsum_R : HasSum (fun k : ℕ ↦ R ^ k / (k.factorial : ℝ)) (Real.exp R) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) R).congr_fun fun k ↦ by
      rw [smul_eq_mul, div_eq_inv_mul]
  have htail_x : HasSum (fun k : ℕ ↦ x ^ (k + M) / ((k + M).factorial : ℝ))
      (Real.exp x - ∑ k ∈ Finset.range M, x ^ k / (k.factorial : ℝ)) :=
    (hasSum_nat_add_iff' M).mpr hsum_x
  have htail_R : HasSum (fun k : ℕ ↦ R ^ (k + M) / ((k + M).factorial : ℝ))
      (Real.exp R - ∑ k ∈ Finset.range M, R ^ k / (k.factorial : ℝ)) :=
    (hasSum_nat_add_iff' M).mpr hsum_R
  calc |Real.exp x - ∑ k ∈ Finset.range M, x ^ k / (k.factorial : ℝ)|
      = ‖∑' k : ℕ, x ^ (k + M) / ((k + M).factorial : ℝ)‖ := by
        rw [htail_x.tsum_eq, Real.norm_eq_abs]
    _ ≤ ∑' k : ℕ, ‖x ^ (k + M) / ((k + M).factorial : ℝ)‖ :=
        norm_tsum_le_tsum_norm htail_x.summable.norm
    _ ≤ ∑' k : ℕ, R ^ (k + M) / ((k + M).factorial : ℝ) := by
        refine htail_x.summable.norm.tsum_le_tsum (fun k ↦ ?_) htail_R.summable
        rw [Real.norm_eq_abs, abs_div, abs_pow,
          abs_of_pos (by positivity : (0 : ℝ) < ((k + M).factorial : ℝ))]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg x) hx _)
          (Nat.cast_nonneg _)
    _ = Real.exp R - ∑ k ∈ Finset.range M, R ^ k / (k.factorial : ℝ) := htail_R.tsum_eq

theorem multiSiteHeatKernelCLM_mem_closure_rotorConeLp {d N : ℕ} (t : ℝ)
    {g : RotorConfig (d + 1) N → ℝ} (hg : g ∈ RotorCone (d + 1) N) :
    multiSiteHeatKernelCLM d N t
        (ContinuousMap.toLp 2 (rotorProductMeasure (d + 1) N) ℝ
          ⟨g, continuous_of_mem_rotorCone hg⟩) ∈
      closure (rotorConeLp d N) := by
  let μN := rotorProductMeasure (d + 1) N
  let gLp := ContinuousMap.toLp 2 μN ℝ ⟨g, continuous_of_mem_rotorCone hg⟩
  by_cases ht : 0 < t
  · let α : ℝ := heatKernelNormConst d t * Real.exp (-(1 / (2 * t)))
    have hα_pos : 0 < α := mul_pos (heatKernelNormConst_pos d t) (Real.exp_pos _)
    let R : ℝ := (2 * t)⁻¹
    have hR_pos : 0 < R := inv_pos.mpr (by positivity)
    have hker_split (u v : RotorSphere (d + 1)) :
        heatKernelNormConst d t * heatKernelUnnorm d t u v =
          α * Real.exp (⟪(u : EuclideanSpace ℝ (Fin (d + 1))),
            (v : EuclideanSpace ℝ (Fin (d + 1)))⟫ * R) := by
      rw [heatKernelUnnorm_def, norm_sub_sq_real, norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere v]
      dsimp only [α, R]; rw [mul_assoc, ← Real.exp_add]; congr 2
      have ht_ne : t ≠ 0 := ht.ne'; field_simp; ring
    let K_M : ℕ → RotorConfig (d + 1) N → RotorConfig (d + 1) N → ℝ := fun M σ σ' ↦
      α ^ N * ∏ r : Fin N, ∑ k ∈ Finset.range M,
        (⟪(σ r : EuclideanSpace ℝ (Fin (d + 1))),
          (σ' r : EuclideanSpace ℝ (Fin (d + 1)))⟫ * R) ^ k / (k.factorial : ℝ)
    let U_M : ℕ → RotorConfig (d + 1) N → ℝ := fun M σ ↦
      ∫ σ' : RotorConfig (d + 1) N, K_M M σ σ' * g σ' ∂μN
    have hUM_cone : ∀ M : ℕ, U_M M ∈ RotorCone (d + 1) N := by
      intro M
      have heq : U_M M = ∑ p : Fin N → Fin M,
          (α ^ N * ∏ r : Fin N, R ^ (p r : ℕ) / ((p r : ℕ).factorial : ℝ)) •
            fun σ : RotorConfig (d + 1) N ↦
              ∫ σ' : RotorConfig (d + 1) N,
                (∏ r : Fin N,
                  ⟪(σ r : EuclideanSpace ℝ (Fin (d + 1))),
                    (σ' r : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (p r : ℕ)) * g σ' ∂μN := by
        ext σ; dsimp only [U_M, K_M]
        simp_rw [← Fin.sum_univ_eq_sum_range, Fintype.prod_sum, Finset.mul_sum, Finset.sum_mul]
        have hint_p (p : Fin N → Fin M) :
            Integrable (fun σ' : RotorConfig (d + 1) N ↦
              (α ^ N * ∏ r : Fin N,
                (⟪(σ r : EuclideanSpace ℝ (Fin (d + 1))),
                  (σ' r : EuclideanSpace ℝ (Fin (d + 1)))⟫ * R) ^ (p r : ℕ) /
                ((p r : ℕ).factorial : ℝ)) * g σ') μN := by
          refine integrable_of_continuous_rotorConfig ?_
          have hker_cont : Continuous (fun σ' : RotorConfig (d + 1) N ↦
              α ^ N * ∏ r : Fin N,
                (⟪(σ r : EuclideanSpace ℝ (Fin (d + 1))),
                  (σ' r : EuclideanSpace ℝ (Fin (d + 1)))⟫ * R) ^ (p r : ℕ) /
                ((p r : ℕ).factorial : ℝ)) := by
            refine continuous_const.mul (continuous_finset_prod' Finset.univ fun r _ ↦ ?_)
            have h1 : Continuous (fun σ' : RotorConfig (d + 1) N ↦
                ⟪(σ r : EuclideanSpace ℝ (Fin (d + 1))),
                  (σ' r : EuclideanSpace ℝ (Fin (d + 1)))⟫) :=
              (continuous_const (y := (σ r : EuclideanSpace ℝ (Fin (d + 1))))).inner
                (continuous_subtype_val.comp (continuous_apply r))
            exact ((h1.mul continuous_const).pow _).div_const _
          exact hker_cont.mul (continuous_of_mem_rotorCone hg)
        rw [integral_finsetSum _ fun p _ ↦ hint_p p]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hterm (σ' : RotorConfig (d + 1) N) :
            (α ^ N * ∏ r : Fin N,
              (⟪(σ r : EuclideanSpace ℝ (Fin (d + 1))),
                (σ' r : EuclideanSpace ℝ (Fin (d + 1)))⟫ * R) ^ (p r : ℕ) /
              ((p r : ℕ).factorial : ℝ)) * g σ' =
            (α ^ N * ∏ r : Fin N, R ^ (p r : ℕ) / ((p r : ℕ).factorial : ℝ)) *
              ((∏ r : Fin N,
                ⟪(σ r : EuclideanSpace ℝ (Fin (d + 1))),
                  (σ' r : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (p r : ℕ)) * g σ') := by
          simp_rw [mul_pow, div_eq_mul_inv, Finset.prod_mul_distrib]; ring
        simp_rw [hterm, integral_const_mul]
      rw [heq]
      refine sum_mem_rotorCone Finset.univ fun p _ ↦ smul_mem_rotorCone
        (mul_nonneg (pow_nonneg hα_pos.le N)
          (Finset.prod_nonneg fun r _ ↦ div_nonneg (pow_nonneg hR_pos.le _) (Nat.cast_nonneg _)))
        (integral_prod_inner_mul_mem_rotorCone (fun r ↦ (p r : ℕ)) hg)
    have hinner_bd (u v : RotorSphere (d + 1)) :
        |⟪(u : EuclideanSpace ℝ (Fin (d + 1))),
          (v : EuclideanSpace ℝ (Fin (d + 1)))⟫ * R| ≤ R := by
      rw [abs_mul, abs_of_pos hR_pos]
      exact mul_le_of_le_one_left hR_pos.le
        ((abs_real_inner_le_norm _ _).trans (by simp [norm_eq_of_mem_sphere]))
    let err : ℕ → ℝ := fun M ↦ Real.exp R - ∑ k ∈ Finset.range M, R ^ k / (k.factorial : ℝ)
    have herr_nn (M : ℕ) : 0 ≤ err M :=
      (abs_nonneg _).trans (abs_exp_sub_sum_range_le (abs_of_pos hR_pos).le M)
    have herr_lim : Tendsto err atTop (𝓝 0) := by
      have hsum := Real.exp_eq_exp_ℝ ▸ (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) R)
      have hlim := hsum.tendsto_sum_nat
      simpa [err, smul_eq_mul, div_eq_inv_mul, mul_comm, sub_self] using
        (tendsto_const_nhds (x := Real.exp R)).sub hlim
    obtain ⟨Cg, hCg⟩ := exists_bound_compact (continuous_of_mem_rotorCone hg)
    let Cg₀ : ℝ := max Cg 0
    have hK_diff_le (M : ℕ) (σ σ' : RotorConfig (d + 1) N) :
        |multiSiteHeatKernelUnnorm d N t σ σ' - K_M M σ σ'| ≤
          α ^ N * (N : ℝ) * (Real.exp R + err M) ^ N * err M := by
      have hK_eq : multiSiteHeatKernelUnnorm d N t σ σ' =
          α ^ N * ∏ r : Fin N, Real.exp (⟪(σ r : EuclideanSpace ℝ (Fin (d + 1))),
            (σ' r : EuclideanSpace ℝ (Fin (d + 1)))⟫ * R) := by
        rw [multiSiteHeatKernelUnnorm_def]
        simp_rw [hker_split]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hK_eq]; dsimp only [K_M]
      rw [← mul_sub, abs_mul, abs_of_pos (pow_pos hα_pos N),
        show α ^ N * (N : ℝ) * (Real.exp R + err M) ^ N * err M =
          α ^ N * ((N : ℝ) * (Real.exp R + err M) ^ N * err M) by ring]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hα_pos.le N)
      let a : Fin N → ℝ := fun r ↦ Real.exp (⟪(σ r : EuclideanSpace ℝ (Fin (d + 1))),
        (σ' r : EuclideanSpace ℝ (Fin (d + 1)))⟫ * R)
      let b : Fin N → ℝ := fun r ↦ ∑ k ∈ Finset.range M,
        (⟪(σ r : EuclideanSpace ℝ (Fin (d + 1))),
          (σ' r : EuclideanSpace ℝ (Fin (d + 1)))⟫ * R) ^ k / (k.factorial : ℝ)
      let B : ℝ := Real.exp R + err M
      have hB1 : 1 ≤ B := by dsimp only [B]; linarith [Real.one_le_exp hR_pos.le, herr_nn M]
      have hab_le (r : Fin N) : |a r - b r| ≤ err M :=
        abs_exp_sub_sum_range_le (hinner_bd (σ r) (σ' r)) M
      have ha_exp (r : Fin N) : |a r| ≤ Real.exp R := by
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hinner_bd (σ r) (σ' r)))
      have ha_le (r : Fin N) : |a r| ≤ B :=
        (ha_exp r).trans (by dsimp only [B]; linarith [herr_nn M])
      have hb_le (r : Fin N) : |b r| ≤ B := by
        have htri : |b r| ≤ |a r| + |a r - b r| := by simpa using abs_sub (a r) (a r - b r)
        linarith [htri, ha_exp r, hab_le r]
      have hprod_diff : ∀ s : Finset (Fin N),
          |∏ r ∈ s, a r - ∏ r ∈ s, b r| ≤ (s.card : ℝ) * B ^ s.card * err M := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | @insert r s hr ih =>
          rw [Finset.prod_insert hr, Finset.prod_insert hr, Finset.card_insert_of_notMem hr,
            Nat.cast_add, Nat.cast_one]
          have hsplit : a r * ∏ q ∈ s, a q - b r * ∏ q ∈ s, b q =
              (a r - b r) * ∏ q ∈ s, a q + b r * (∏ q ∈ s, a q - ∏ q ∈ s, b q) := by ring
          have hp : (∏ q ∈ s, |a q|) ≤ B ^ (s.card + 1) :=
            ((Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun q _ ↦ ha_le q).trans_eq
              (by simp [B])).trans (pow_le_pow_right₀ hB1 (Nat.le_succ _))
          rw [hsplit]
          calc |(a r - b r) * ∏ q ∈ s, a q + b r * (∏ q ∈ s, a q - ∏ q ∈ s, b q)|
              ≤ |a r - b r| * ∏ q ∈ s, |a q| + |b r| * |∏ q ∈ s, a q - ∏ q ∈ s, b q| := by
                simpa [abs_mul, Finset.abs_prod] using
                  abs_add_le ((a r - b r) * ∏ q ∈ s, a q) (b r * (∏ q ∈ s, a q - ∏ q ∈ s, b q))
            _ ≤ err M * B ^ (s.card + 1) + B * ((s.card : ℝ) * B ^ s.card * err M) :=
                add_le_add
                  (mul_le_mul (hab_le r) hp (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
                    (herr_nn M))
                  (mul_le_mul (hb_le r) ih (abs_nonneg _) (by positivity))
            _ = ((s.card : ℝ) + 1) * B ^ (s.card + 1) * err M := by rw [pow_succ]; ring
      simpa [B] using hprod_diff Finset.univ
    let δ : ℕ → ℝ := fun M ↦ α ^ N * ((N : ℝ) * (Real.exp R + err M) ^ N * err M)
    have hδ_nn (M : ℕ) : 0 ≤ δ M := by
      dsimp only [δ]
      have h1 : 0 ≤ Real.exp R + err M := by linarith [Real.exp_pos R, herr_nn M]
      exact mul_nonneg (pow_nonneg hα_pos.le N)
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg N) (pow_nonneg h1 N)) (herr_nn M))
    have hδ_lim : Tendsto δ atTop (𝓝 0) := by
      have hpow : Tendsto (fun M ↦ (Real.exp R + err M) ^ N) atTop (𝓝 ((Real.exp R + 0) ^ N)) :=
        (tendsto_const_nhds.add herr_lim).pow N
      simpa [δ] using ((hpow.const_mul (N : ℝ)).mul herr_lim).const_mul (α ^ N)
    let uSeq : ℕ → Lp ℝ 2 μN := fun M ↦
      ContinuousMap.toLp 2 μN ℝ ⟨U_M M, continuous_of_mem_rotorCone (hUM_cone M)⟩
    have huSeq_lim : Tendsto uSeq atTop (𝓝 (multiSiteHeatKernelCLM d N t gLp)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun M ↦ ?_)
        (by simpa using hδ_lim.mul_const Cg₀)
      obtain ⟨CK, hCK⟩ := exists_bound_compact (continuous_multiSiteHeatKernelUnnorm d N t)
      have hpt (σ : RotorConfig (d + 1) N) :
          |multiSiteHeatKernelOp d N t gLp σ - U_M M σ| ≤ δ M * Cg₀ := by
        have hop_g : multiSiteHeatKernelOp d N t gLp σ =
            ∫ σ', multiSiteHeatKernelUnnorm d N t σ σ' * g σ' ∂μN := by
          rw [multiSiteHeatKernelOp_of_pos d N ht]
          refine integral_congr_ae ?_
          filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μN
              ⟨g, continuous_of_mem_rotorCone hg⟩]
            with σ' hσ'; rw [hσ', ContinuousMap.coe_mk]
        rw [hop_g]; dsimp only [U_M]
        have hint_U : Integrable (fun σ' ↦ multiSiteHeatKernelUnnorm d N t σ σ' * g σ') μN :=
          (integrable_of_continuous_rotorConfig (continuous_of_mem_rotorCone hg)).bdd_mul
            ((continuous_multiSiteHeatKernelUnnorm d N t).comp
              ((continuous_const (y := σ)).prodMk continuous_id)).aestronglyMeasurable
            (ae_of_all _ fun σ' ↦ hCK (σ, σ'))
        have hint_K : Integrable (fun σ' ↦ K_M M σ σ' * g σ') μN := by
          refine integrable_of_continuous_rotorConfig ?_
          have hK_cont : Continuous (fun σ' : RotorConfig (d + 1) N ↦ K_M M σ σ') := by
            refine continuous_const.mul (continuous_finset_prod' Finset.univ fun r _ ↦ ?_)
            refine continuous_finset_sum' (Finset.range M) fun k _ ↦ ?_
            have h1 : Continuous (fun σ' : RotorConfig (d + 1) N ↦
                ⟪(σ r : EuclideanSpace ℝ (Fin (d + 1))),
                  (σ' r : EuclideanSpace ℝ (Fin (d + 1)))⟫) :=
              (continuous_const (y := (σ r : EuclideanSpace ℝ (Fin (d + 1))))).inner
                (continuous_subtype_val.comp (continuous_apply r))
            exact ((h1.mul continuous_const).pow k).div_const _
          exact hK_cont.mul (continuous_of_mem_rotorCone hg)
        rw [← integral_sub hint_U hint_K]
        calc |∫ σ', (multiSiteHeatKernelUnnorm d N t σ σ' * g σ' - K_M M σ σ' * g σ') ∂μN|
            = ‖∫ σ', (multiSiteHeatKernelUnnorm d N t σ σ' * g σ' - K_M M σ σ' * g σ') ∂μN‖ :=
              (Real.norm_eq_abs _).symm
          _ ≤ ∫ σ', ‖multiSiteHeatKernelUnnorm d N t σ σ' * g σ' - K_M M σ σ' * g σ'‖ ∂μN :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ _σ' : RotorConfig (d + 1) N, δ M * Cg₀ ∂μN := by
              refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
                (integrable_const _) (ae_of_all _ fun σ' ↦ ?_)
              dsimp only; rw [← sub_mul, Real.norm_eq_abs, abs_mul]
              have hk := hK_diff_le M σ σ'
              rw [show α ^ N * (N : ℝ) * (Real.exp R + err M) ^ N * err M = δ M by
                dsimp only [δ]; ring] at hk
              exact mul_le_mul hk ((hCg σ').trans (le_max_left Cg 0))
                (abs_nonneg _) (hδ_nn M)
          _ = δ M * Cg₀ := by simp
      have hsq_le : ‖uSeq M - multiSiteHeatKernelCLM d N t gLp‖ ^ 2 ≤ (δ M * Cg₀) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have hcongr : (fun σ ↦ inner ℝ ((uSeq M - multiSiteHeatKernelCLM d N t gLp) σ)
            ((uSeq M - multiSiteHeatKernelCLM d N t gLp) σ)) =ᵐ[μN]
            fun σ ↦ (U_M M σ - multiSiteHeatKernelOp d N t gLp σ) ^ 2 := by
          filter_upwards [Lp.coeFn_sub (uSeq M) (multiSiteHeatKernelCLM d N t gLp),
            ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μN
              ⟨U_M M, continuous_of_mem_rotorCone (hUM_cone M)⟩,
            multiSiteHeatKernelCLM_of_pos d N ht gLp ▸
              (memLp_multiSiteHeatKernelOp d N ht gLp).coeFn_toLp] with σ hsub hu hU
          rw [hsub, Pi.sub_apply, hu, ContinuousMap.coe_mk, hU, RCLike.inner_apply,
            starRingEnd_apply, star_trivial, sq]
        rw [integral_congr_ae hcongr]
        calc ∫ σ, (U_M M σ - multiSiteHeatKernelOp d N t gLp σ) ^ 2 ∂μN
            ≤ ∫ _σ : RotorConfig (d + 1) N, (δ M * Cg₀) ^ 2 ∂μN := by
              refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
                (integrable_const _) (ae_of_all _ fun σ ↦ ?_)
              have habs : |U_M M σ - multiSiteHeatKernelOp d N t gLp σ| ≤ δ M * Cg₀ := by
                rw [abs_sub_comm]; exact hpt σ
              calc (U_M M σ - multiSiteHeatKernelOp d N t gLp σ) ^ 2
                  = |U_M M σ - multiSiteHeatKernelOp d N t gLp σ| ^ 2 := (sq_abs _).symm
                _ ≤ (δ M * Cg₀) ^ 2 :=
                    (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (hδ_nn M) (le_max_right Cg 0))).mpr habs
          _ = (δ M * Cg₀) ^ 2 := by simp
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (hδ_nn M) (le_max_right Cg 0))).mp hsq_le
    exact mem_closure_of_tendsto huSeq_lim (Eventually.of_forall fun M ↦ ⟨U_M M, hUM_cone M, rfl⟩)
  · rw [multiSiteHeatKernelCLM_of_nonpos d N (not_lt.mp ht), ContinuousLinearMap.id_apply]
    exact subset_closure ⟨g, hg, rfl⟩

theorem multiSiteHeatKernelCLM_pow_mem_closure_rotorConeLp {d N : ℕ} (t : ℝ) (m : ℕ)
    {g : RotorConfig (d + 1) N → ℝ} (hg : g ∈ RotorCone (d + 1) N) :
    (multiSiteHeatKernelCLM d N t ^ m)
        (ContinuousMap.toLp 2 (rotorProductMeasure (d + 1) N) ℝ
          ⟨g, continuous_of_mem_rotorCone hg⟩) ∈
      closure (rotorConeLp d N) := by
  let T := multiSiteHeatKernelCLM d N t
  have hmaps : Set.MapsTo T (rotorConeLp d N) (closure (rotorConeLp d N)) := by
    rintro _ ⟨h, hh, rfl⟩; exact multiSiteHeatKernelCLM_mem_closure_rotorConeLp t hh
  have hcl_maps : ∀ x ∈ closure (rotorConeLp d N), T x ∈ closure (rotorConeLp d N) := fun x hx ↦
    closure_minimal hmaps.image_subset isClosed_closure
      (image_closure_subset_closure_image T.continuous (Set.mem_image_of_mem T hx))
  induction m with
  | zero =>
    rw [pow_zero, one_apply_eq_self]
    exact subset_closure ⟨g, hg, rfl⟩
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact hcl_maps _ ih

theorem multiSiteHeatSemigroup_mem_closure_rotorConeLp {d N : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : 0 ≤ t)
    {g : RotorConfig (d + 1) N → ℝ} (hg : g ∈ RotorCone (d + 1) N) :
    multiSiteHeatSemigroup d N hd t.toNNReal
        (ContinuousMap.toLp 2 (rotorProductMeasure (d + 1) N) ℝ
          ⟨g, continuous_of_mem_rotorCone hg⟩) ∈
      closure (rotorConeLp d N) := by
  let gLp := ContinuousMap.toLp 2 (rotorProductMeasure (d + 1) N) ℝ
    ⟨g, continuous_of_mem_rotorCone hg⟩
  exact isClosed_closure.mem_of_tendsto (tendsto_chernoffApprox_multiSiteHeatKernel hd ht gLp)
    (Eventually.of_forall fun m ↦ multiSiteHeatKernelCLM_pow_mem_closure_rotorConeLp _ m hg)

/-! ### 3. Dirichlet Form Nonnegativity, Correlation Decay, and Theorem 2.1 -/

/-- Nonnegativity of $\langle f, (-\Delta) e^{t\Delta} g\rangle \ge 0$ for $f, g \in \mathcal{E}$
and $t \ge 0$ (Section 2, line 476). -/
theorem dirichletForm_multiSiteHeatSemigroupPoly_nonneg {d N : ℕ} (hd : 1 ≤ d)
    {t : ℝ} (ht : 0 ≤ t) {f g : RotorConfig (d + 1) N → ℝ}
    (hf : f ∈ RotorCone (d + 1) N) (hg : g ∈ RotorCone (d + 1) N) :
    0 ≤ dirichletForm d N f (multiSiteHeatSemigroupPoly d N t g) := by
  let μN := rotorProductMeasure (d + 1) N
  let fLp := ContinuousMap.toLp 2 μN ℝ ⟨f, continuous_of_mem_rotorCone hf⟩
  rw [dirichletForm_eq_neg_inner_siteLaplacian_left hd hf
      (continuous_multiSiteHeatSemigroupPoly d N t g)
      (fun σ r ↦ (contMDiff_multiSiteHeatSemigroupPoly_update t g σ r).of_le
        (by decide : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)))
      (continuous_siteSphereGrad_multiSiteHeatSemigroupPoly d N t g),
    ← multiSiteHeatSemigroup_toLp_of_mem_rotorCone hd hg ht]
  let φ : Lp ℝ 2 μN → ℝ := fun x ↦
    -⟪ContinuousMap.toLp 2 μN ℝ
        ⟨siteLaplacian d N f, continuous_siteLaplacian_of_mem_rotorCone hd hf⟩,
      x⟫
  have hsub : rotorConeLp d N ⊆ φ ⁻¹' Set.Ici 0 := by
    rintro _ ⟨h, hh, rfl⟩
    simp only [Set.mem_preimage, Set.mem_Ici, φ]
    rw [← dirichletForm_eq_neg_inner_siteLaplacian_of_mem_rotorCone hd hf hh]
    exact dirichletForm_nonneg_of_mem_rotorCone hf hh
  exact closure_minimal hsub (isClosed_Ici.preimage (continuous_const.inner continuous_id).neg)
    (multiSiteHeatSemigroup_mem_closure_rotorConeLp hd ht hg)

/-- Antitone decay of $t \mapsto \langle f, e^{t\Delta} g\rangle_{L^2}$ on $[0, \infty)$ for
$f, g \in \mathcal{E}$ (Section 2, lines 441–476). -/
theorem antitoneOn_inner_multiSiteHeatSemigroup {d N : ℕ} (hd : 1 ≤ d)
    {f g : RotorConfig (d + 1) N → ℝ}
    (hf : f ∈ RotorCone (d + 1) N) (hg : g ∈ RotorCone (d + 1) N) :
    AntitoneOn
      (fun t : ℝ ↦
        ⟪ContinuousMap.toLp 2 (rotorProductMeasure (d + 1) N) ℝ
            ⟨f, continuous_of_mem_rotorCone hf⟩,
          multiSiteHeatSemigroup d N hd t.toNNReal
            (ContinuousMap.toLp 2 (rotorProductMeasure (d + 1) N) ℝ
              ⟨g, continuous_of_mem_rotorCone hg⟩)⟫)
      (Set.Ici 0) := by
  let μN := rotorProductMeasure (d + 1) N
  let fLp := ContinuousMap.toLp 2 μN ℝ ⟨f, continuous_of_mem_rotorCone hf⟩
  let gLp := ContinuousMap.toLp 2 μN ℝ ⟨g, continuous_of_mem_rotorCone hg⟩
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
  · have horb : (fun t : ℝ ↦ multiSiteHeatSemigroup d N hd t.toNNReal gLp) =
        fun t : ℝ ↦
          (multiSiteHeatSemigroup d N hd).toStronglyContinuousSemigroup.realOperator t gLp :=
      funext fun t ↦
        congrArg (· gLp)
          ((multiSiteHeatSemigroup d N hd).toStronglyContinuousSemigroup.realOperator_def t).symm
    have hfn : (fun t : ℝ ↦ ⟪fLp, multiSiteHeatSemigroup d N hd t.toNNReal gLp⟫) =
        fun t : ℝ ↦
          ⟪fLp, (multiSiteHeatSemigroup d N hd).toStronglyContinuousSemigroup.realOperator
            t gLp⟫ := by
      ext t; rw [congrFun horb t]
    rw [hfn]
    exact ((continuous_const (y := fLp) (X := ℝ)).inner
      ((multiSiteHeatSemigroup d N hd).toStronglyContinuousSemigroup.continuous_realOperator_apply
        gLp)).continuousOn
  · rw [interior_Ici]
    exact fun t ht ↦
      (hasDerivAt_inner_multiSiteHeatSemigroup hd hf hg ht).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro t ht
    rw [(hasDerivAt_inner_multiSiteHeatSemigroup hd hf hg ht).deriv, neg_nonpos]
    exact dirichletForm_multiSiteHeatSemigroupPoly_nonneg hd (le_of_lt ht) hf hg

/-- **Theorem 2.1 (Second Griffiths inequality for non-interacting rotors)**
(`arXiv:2209.11850v1`, Section 2, line 400): for $n \ge 2$, $N \in \mathbb{N}$, and
$f, g \in \mathcal{E}$,
$$\mathbb{E}(f)\,\mathbb{E}(g) \le \mathbb{E}(fg).$$ -/
theorem griffiths_second_rotor {n N : ℕ} (hn : 2 ≤ n)
    {f g : RotorConfig n N → ℝ} (hf : f ∈ RotorCone n N) (hg : g ∈ RotorCone n N) :
    rotorExpectation n N f * rotorExpectation n N g ≤ rotorExpectation n N (f * g) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  have hd : 1 ≤ d := by omega
  let μN := rotorProductMeasure (d + 1) N
  let fLp := ContinuousMap.toLp 2 μN ℝ ⟨f, continuous_of_mem_rotorCone hf⟩
  let gLp := ContinuousMap.toLp 2 μN ℝ ⟨g, continuous_of_mem_rotorCone hg⟩
  let F : ℝ → ℝ := fun t ↦ ⟪fLp, multiSiteHeatSemigroup d N hd t.toNNReal gLp⟫
  have hF0 : F 0 = rotorExpectation (d + 1) N (f * g) := by
    dsimp only [F]
    rw [Real.toNNReal_zero,
      ← (multiSiteHeatSemigroup d N hd).toStronglyContinuousSemigroup_apply 0,
      (multiSiteHeatSemigroup d N hd).toStronglyContinuousSemigroup.map_zero_apply gLp,
      L2.inner_def, rotorExpectation_def]
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μN
        ⟨f, continuous_of_mem_rotorCone hf⟩,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μN
        ⟨g, continuous_of_mem_rotorCone hg⟩] with σ hfσ hgσ
    rw [hfσ, hgσ, ContinuousMap.coe_mk, ContinuousMap.coe_mk, RCLike.inner_apply,
      starRingEnd_apply, star_trivial, Pi.mul_apply, mul_comm]
  have hant : AntitoneOn F (Set.Ici 0) := antitoneOn_inner_multiSiteHeatSemigroup hd hf hg
  have hle0 : ∀ᶠ t : ℝ in atTop, F t ≤ F 0 := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact hant (Set.mem_Ici.mpr le_rfl) ht ht
  rw [← hF0]
  exact le_of_tendsto (tendsto_inner_multiSiteHeatSemigroup_atTop hd
    (continuous_of_mem_rotorCone hf) (continuous_of_mem_rotorCone hg)) hle0

/-- **Theorem 2.1 (First and second Griffiths inequalities for non-interacting rotors)**
(`arXiv:2209.11850v1`, Section 2, line 400): for $n \ge 2$, $N \in \mathbb{N}$, and
$f, g \in \mathcal{E}$,
$$\mathbb{E}(f) \ge 0 \quad \text{and} \quad \mathbb{E}(f)\,\mathbb{E}(g) \le \mathbb{E}(fg).$$ -/
theorem griffiths_rotor_theorem {n N : ℕ} (hn : 2 ≤ n)
    {f g : RotorConfig n N → ℝ} (hf : f ∈ RotorCone n N) (hg : g ∈ RotorCone n N) :
    0 ≤ rotorExpectation n N f ∧
      rotorExpectation n N f * rotorExpectation n N g ≤ rotorExpectation n N (f * g) := by
  have : NeZero n := ⟨by omega⟩
  exact ⟨griffiths_first_rotor hf, griffiths_second_rotor hn hf hg⟩

/-! ### 4. Source Erratum Counterexample and Non-Vacuity Witness -/

/-- **Source erratum counterexample (`arXiv:2209.11850v1`, Section 2, line 472)**:
the literal printed denominator exponent $-n$ in
$C^{-1} = A_{n-1} \int_0^\infty s^{\sum n_k + n - 1 + \sum n_{1,j}} e^{-s^2/2}\, ds /
(\sqrt{2\pi})^{-n}$ yields $C_{\mathrm{lit}}^{-1} = 4\pi^2 \ne 1 = (C_{1, 0})^{-1}$ for
$n = 2$ ($d = 1$) and $L = 0$, contradicting the polar-to-Gaussian conversion formula for $P = 1$.
Replacing the denominator exponent $-n$ by $+n$ restores $C^{-1} = (C_{1, 0})^{-1} = 1$. -/
theorem polar_gaussian_const_source_counterexample :
    let A₁ : ℝ := 2 * Real.pi ^ ((2 : ℝ) / 2) / Real.Gamma ((2 : ℝ) / 2)
    let C_lit_inv : ℝ :=
      A₁ * (∫ s in Set.Ioi (0 : ℝ), s ^ (0 + 2 - 1 : ℕ) * Real.exp (-s ^ 2 / 2)) /
        (Real.sqrt (2 * Real.pi)) ^ (-(2 : ℤ))
    let C_lit : ℝ := C_lit_inv⁻¹
    C_lit_inv = 4 * Real.pi ^ 2 ∧
      (sphereGaussianMomentRatio 1 0)⁻¹ = 1 ∧
      C_lit_inv ≠ (sphereGaussianMomentRatio 1 0)⁻¹ ∧
      ∫ _σ : RotorSphere 2, (1 : ℝ) ∂rotorSphereMeasure 2 ≠
        C_lit * ∫ _x : EuclideanSpace ℝ (Fin 2), (1 : ℝ)
          ∂stdGaussian (EuclideanSpace ℝ (Fin 2)) := by
  intro A₁ C_lit_inv C_lit
  have hA₁ : A₁ = 2 * Real.pi := by
    dsimp only [A₁]
    norm_num [Real.rpow_one, Real.Gamma_one]
  have hrad_int :
      (∫ s in Set.Ioi (0 : ℝ), s ^ (0 + 2 - 1 : ℕ) * Real.exp (-s ^ 2 / 2)) = 1 := by
    have hpow : (fun s : ℝ ↦ s ^ (0 + 2 - 1 : ℕ) * Real.exp (-s ^ 2 / 2)) =
        fun s : ℝ ↦ s * Real.exp (-s ^ 2 / 2) := by
      ext s; norm_num
    rw [hpow]
    let g : ℝ → ℝ := fun s ↦ -Real.exp (-s ^ 2 / 2)
    have hcont : ContinuousWithinAt g (Set.Ici 0) 0 := by
      have hg_cont : Continuous g :=
        (Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 2)).neg
      exact hg_cont.continuousWithinAt
    have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt g (x * Real.exp (-x ^ 2 / 2)) x := by
      intro x _
      have hd1 : HasDerivAt (fun s : ℝ ↦ -s ^ 2 / 2) (-x) x := by
        simpa [mul_comm] using (((hasDerivAt_pow 2 x).neg).div_const 2).congr_deriv (by ring)
      exact ((Real.hasDerivAt_exp _).comp x hd1).neg.congr_deriv (by ring)
    have hpos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ x * Real.exp (-x ^ 2 / 2) := fun x hx ↦
      mul_nonneg (le_of_lt hx) (Real.exp_pos _).le
    have htend : Tendsto g atTop (𝓝 0) := by
      have harg : Tendsto (fun s : ℝ ↦ -s ^ 2 / 2) atTop atBot := by
        have hsq : Tendsto (fun s : ℝ ↦ s ^ 2) atTop atTop :=
          (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_id
        have harg1 : Tendsto (fun s : ℝ ↦ -(s ^ 2 / 2)) atTop atBot :=
          Filter.tendsto_neg_atTop_atBot.comp (hsq.atTop_div_const zero_lt_two)
        simpa [neg_div] using harg1
      simpa [g] using (Real.tendsto_exp_atBot.comp harg).neg
    have hint := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hpos htend
    simpa [g] using hint
  have hden : (Real.sqrt (2 * Real.pi)) ^ (-(2 : ℤ)) = (2 * Real.pi)⁻¹ := by
    rw [zpow_neg, zpow_two, Real.mul_self_sqrt (by positivity)]
  have hClit_inv : C_lit_inv = 4 * Real.pi ^ 2 := by
    dsimp only [C_lit_inv]
    rw [hA₁, hrad_int, hden, mul_one, div_inv_eq_mul]
    ring
  have htrue : (sphereGaussianMomentRatio 1 0)⁻¹ = 1 := by
    rw [sphereGaussianMomentRatio_def, inv_inv]
    simp
  have hpi : 1 < 4 * Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
  have hne : C_lit_inv ≠ (sphereGaussianMomentRatio 1 0)⁻¹ := by
    rw [hClit_inv, htrue]
    exact hpi.ne'
  refine ⟨hClit_inv, htrue, hne, ?_⟩
  have hS : ∫ _σ : RotorSphere 2, (1 : ℝ) ∂rotorSphereMeasure 2 = 1 := by simp
  have hG : ∫ _x : EuclideanSpace ℝ (Fin 2), (1 : ℝ)
      ∂stdGaussian (EuclideanSpace ℝ (Fin 2)) = 1 := by simp
  rw [hS, hG, mul_one]
  dsimp only [C_lit]
  rw [hClit_inv]
  intro heq
  have heq' := congrArg (· * (4 * Real.pi ^ 2)) heq
  rw [one_mul, inv_mul_cancel₀ (by positivity)] at heq'
  linarith

/-- Non-vacuity witness for `griffiths_rotor_theorem`: for $n = 2$ and $N = 2$, the hypotheses
of Theorem 2.1 hold jointly on a pair of distinct, non-constant functions in `RotorCone 2 2`,
together with the first and second Griffiths inequalities. -/
theorem rotor_griffiths_nonvacuous :
    let n : ℕ := 2
    let N : ℕ := 2
    let f : RotorConfig n N → ℝ :=
      fun σ ↦ ⟪(σ 0 : EuclideanSpace ℝ (Fin n)), (σ 1 : EuclideanSpace ℝ (Fin n))⟫
    let g : RotorConfig n N → ℝ :=
      fun σ ↦ 1 + ⟪(σ 0 : EuclideanSpace ℝ (Fin n)), (σ 1 : EuclideanSpace ℝ (Fin n))⟫
    2 ≤ n ∧ f ∈ RotorCone n N ∧ g ∈ RotorCone n N ∧
      (∃ σ₁ σ₂, f σ₁ ≠ f σ₂) ∧ (∃ σ₁ σ₂, g σ₁ ≠ g σ₂) ∧ f ≠ g ∧
      0 ≤ rotorExpectation n N f ∧
      rotorExpectation n N f * rotorExpectation n N g ≤ rotorExpectation n N (f * g) := by
  intro n N f g
  let m : Fin 2 → Fin 2 → ℕ := fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  have hf_eq : f = rotorMonomial (n := 2) (N := 2) m := by
    ext σ
    rw [rotorMonomial_def]
    have hfilt : (Finset.univ.filter (fun p : Fin 2 × Fin 2 ↦ p.1 < p.2)) = {(0, 1)} := by
      decide
    rw [hfilt, Finset.prod_singleton]
    simp [f, m]
  have hf : f ∈ RotorCone 2 2 := by
    rw [hf_eq]
    exact rotorMonomial_mem_rotorCone m
  have hg_eq : g = (1 : RotorConfig 2 2 → ℝ) + f := rfl
  have hg : g ∈ RotorCone 2 2 := by
    rw [hg_eq]
    exact add_mem_rotorCone (one_mem_rotorCone 2 2) hf
  let u : RotorSphere 2 := northPole 1
  let v : RotorSphere 2 := ⟨-(u : EuclideanSpace ℝ (Fin 2)), by simp [norm_neg]⟩
  let σ₁ : RotorConfig 2 2 := fun _ ↦ u
  let σ₂ : RotorConfig 2 2 := ![u, v]
  have hf1 : f σ₁ = 1 := by simp [f, σ₁]
  have hf2 : f σ₂ = -1 := by simp [f, σ₂, v, inner_neg_right]
  have hg1 : g σ₁ = 2 := by change 1 + f σ₁ = 2; rw [hf1]; norm_num
  have hg2 : g σ₂ = 0 := by change 1 + f σ₂ = 0; rw [hf2]; norm_num
  have hmain := griffiths_rotor_theorem (n := 2) (N := 2) le_rfl hf hg
  refine ⟨le_rfl, hf, hg, ⟨σ₁, σ₂, ?_⟩, ⟨σ₁, σ₂, ?_⟩, ?_, hmain.1, hmain.2⟩
  · rw [hf1, hf2]; norm_num
  · rw [hg1, hg2]; norm_num
  · intro hfg
    have h1 := congrFun hfg σ₁
    rw [hf1, hg1] at h1
    norm_num at h1

end Papers.arxiv_2209_11850
end
