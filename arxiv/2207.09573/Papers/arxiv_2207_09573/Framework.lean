module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agustin G. Nogales, "Consistency of the
   Bayes Estimator of a Regression Curve", arXiv:2207.09573, https://arxiv.org/abs/2207.09573.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Bayesian.DoobConsistency
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.Posterior

/-!
# Section 2 (Part I): Image Bayesian Experiment, Sample Spaces, Posterior, and Posterior Predictive

Formalization of the first part of Section 2 (`\section{The framework.}`) of Agustin G. Nogales,
*Consistency of the Bayes Estimator of a Regression Curve* (`arXiv:2207.09573`), built on Mathlib's
`MeasureTheory.Measure` and `ProbabilityTheory.Kernel` carriers and
`ProbabilityTheory.Kernel.finSample` / `ProbabilityTheory.Kernel.iidSample` in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2207_09573.imageKernel`, `Papers.arxiv_2207_09573.coord₁`,
  `Papers.arxiv_2207_09573.coord₂`, `Papers.arxiv_2207_09573.map_fst_imageKernel`,
  `Papers.arxiv_2207_09573.condDistrib_imageKernel_ae_eq`,
  `Papers.arxiv_2207_09573.integral_condDistrib_imageKernel`: image Bayesian statistical
  experiment of $(X_1, X_2)$ and equality of marginal and conditional distributions.
* `Papers.arxiv_2207_09573.sampleKernelFin`, `Papers.arxiv_2207_09573.sampleKernelInf`,
  `Papers.arxiv_2207_09573.jointSampleFin`, `Papers.arxiv_2207_09573.jointSampleInf`,
  `Papers.arxiv_2207_09573.priorPredFin`, `Papers.arxiv_2207_09573.priorPredInf`,
  `Papers.arxiv_2207_09573.posteriorFin`, `Papers.arxiv_2207_09573.posteriorInf`,
  `Papers.arxiv_2207_09573.postPredFin`, `Papers.arxiv_2207_09573.postPredInf`,
  `Papers.arxiv_2207_09573.postPredSampleFin`,
  `Papers.arxiv_2207_09573.postPredSampleInf`: finite $n$-sample and countable i.i.d. sample
  kernels, joint parameter-sample distributions, prior predictive measures, posterior Markov
  kernels, and posterior predictive Markov kernels on observations and samples.

## Source correspondence

From `main.tex`, Section 2 (`\section{The framework.}`,
lines 85–141):

* Image Bayesian experiment and marginals (lines 89–98): `imageKernel`, `coord₁`, `coord₂`,
  `map_fst_imageKernel`, `condDistrib_imageKernel_ae_eq`, `integral_condDistrib_imageKernel`.
* Finite and infinite sample experiments, prior predictive, posterior, and posterior predictive
  kernels (lines 101–141): `sampleKernelFin`, `sampleKernelInf`, `jointSampleFin`,
  `jointSampleInf`, `priorPredFin`, `priorPredInf`, `posteriorFin`, `posteriorInf`,
  `compProd_posteriorFin_eq_map_swap`, `compProd_posteriorInf_eq_map_swap`, `postPredFin`,
  `postPredInf`, `integral_postPredFin`, `integral_postPredInf`, `postPredSampleFin`,
  `postPredSampleInf`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2207_09573

/-! ### Experiment Image Kernel and Marginals -/

section CoordinateProjections

variable {Ω₁ Ω₂ : Type*}

/-- First coordinate projection $p_1(x_1, x_2) = x_1$ on $\Omega_1 \times \Omega_2$. -/
def coord₁ : Ω₁ × Ω₂ → Ω₁ := Prod.fst

/-- Second coordinate projection $p_2(x_1, x_2) = x_2$ on $\Omega_1 \times \Omega_2$. -/
def coord₂ : Ω₁ × Ω₂ → Ω₂ := Prod.snd

@[simp] theorem coord₁_apply (x : Ω₁ × Ω₂) : coord₁ x = x.1 := rfl
@[simp] theorem coord₂_apply (x : Ω₁ × Ω₂) : coord₂ x = x.2 := rfl

end CoordinateProjections

section ImageExperiment

variable {Θ Ω Ω₁ Ω₂ : Type*}
  [MeasurableSpace Θ] [MeasurableSpace Ω] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]

@[fun_prop] theorem measurable_coord₁ : Measurable (coord₁ : Ω₁ × Ω₂ → Ω₁) := measurable_fst
@[fun_prop] theorem measurable_coord₂ : Measurable (coord₂ : Ω₁ × Ω₂ → Ω₂) := measurable_snd

/-- The image Markov kernel $R_\theta = P_\theta^{(X_1, X_2)}$ on $\Omega_1 \times \Omega_2$
induced by a statistical experiment `P : Kernel Θ Ω` and measurable statistics `X₁ : Ω → Ω₁`
and `X₂ : Ω → Ω₂`. -/
noncomputable def imageKernel (P : Kernel Θ Ω) {X₁ : Ω → Ω₁} {X₂ : Ω → Ω₂}
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) : Kernel Θ (Ω₁ × Ω₂) :=
  Kernel.mapOfMeasurable P (fun ω ↦ (X₁ ω, X₂ ω)) (hX₁.prodMk hX₂)

/-- Unfolding equation for `imageKernel`. -/
theorem imageKernel_def (P : Kernel Θ Ω) {X₁ : Ω → Ω₁} {X₂ : Ω → Ω₂}
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) :
    imageKernel P hX₁ hX₂ = P.map (fun ω ↦ (X₁ ω, X₂ ω)) :=
  Kernel.mapOfMeasurable_eq_map P (hX₁.prodMk hX₂)

/-- Evaluation of `imageKernel P hX₁ hX₂` at parameter `θ : Θ`. -/
@[simp, grind =]
theorem imageKernel_apply (P : Kernel Θ Ω) {X₁ : Ω → Ω₁} {X₂ : Ω → Ω₂}
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) (θ : Θ) :
    imageKernel P hX₁ hX₂ θ = (P θ).map (fun ω ↦ (X₁ ω, X₂ ω)) := rfl

/-- Evaluation of `imageKernel P hX₁ hX₂ θ` on a measurable set `A`. -/
theorem imageKernel_apply' (P : Kernel Θ Ω) {X₁ : Ω → Ω₁} {X₂ : Ω → Ω₂}
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) (θ : Θ)
    {A : Set (Ω₁ × Ω₂)} (hA : MeasurableSet A) :
    imageKernel P hX₁ hX₂ θ A = P θ ((fun ω ↦ (X₁ ω, X₂ ω)) ⁻¹' A) := by
  rw [imageKernel_apply, Measure.map_apply (hX₁.prodMk hX₂) hA]

instance instIsSFiniteKernelImageKernel (P : Kernel Θ Ω) [IsSFiniteKernel P]
    {X₁ : Ω → Ω₁} {X₂ : Ω → Ω₂} (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) :
    IsSFiniteKernel (imageKernel P hX₁ hX₂) := by
  rw [imageKernel_def]; infer_instance

instance instIsFiniteKernelImageKernel (P : Kernel Θ Ω) [IsFiniteKernel P]
    {X₁ : Ω → Ω₁} {X₂ : Ω → Ω₂} (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) :
    IsFiniteKernel (imageKernel P hX₁ hX₂) := by
  rw [imageKernel_def]; infer_instance

instance instIsMarkovKernelImageKernel (P : Kernel Θ Ω) [IsMarkovKernel P]
    {X₁ : Ω → Ω₁} {X₂ : Ω → Ω₂} (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) :
    IsMarkovKernel (imageKernel P hX₁ hX₂) := by
  rw [imageKernel_def]; exact Kernel.IsMarkovKernel.map P (hX₁.prodMk hX₂)

/-- The first marginal of `imageKernel P hX₁ hX₂ θ` equals the pushforward `(P θ).map X₁`. -/
theorem map_fst_imageKernel (P : Kernel Θ Ω) {X₁ : Ω → Ω₁} {X₂ : Ω → Ω₂}
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) (θ : Θ) :
    (imageKernel P hX₁ hX₂ θ).map Prod.fst = (P θ).map X₁ := by
  rw [imageKernel_apply, Measure.map_map measurable_fst (hX₁.prodMk hX₂)]; rfl

/-- Pushforward of `imageKernel P hX₁ hX₂ θ` along `coord₁` equals `(P θ).map X₁`. -/
theorem map_coord₁_imageKernel (P : Kernel Θ Ω) {X₁ : Ω → Ω₁} {X₂ : Ω → Ω₂}
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) (θ : Θ) :
    (imageKernel P hX₁ hX₂ θ).map coord₁ = (P θ).map X₁ :=
  map_fst_imageKernel P hX₁ hX₂ θ

/-- The second marginal of `imageKernel P hX₁ hX₂ θ` equals the pushforward `(P θ).map X₂`. -/
theorem map_snd_imageKernel (P : Kernel Θ Ω) {X₁ : Ω → Ω₁} {X₂ : Ω → Ω₂}
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) (θ : Θ) :
    (imageKernel P hX₁ hX₂ θ).map Prod.snd = (P θ).map X₂ := by
  rw [imageKernel_apply, Measure.map_map measurable_snd (hX₁.prodMk hX₂)]; rfl

/-- Pushforward of `imageKernel P hX₁ hX₂ θ` along `coord₂` equals `(P θ).map X₂`. -/
theorem map_coord₂_imageKernel (P : Kernel Θ Ω) {X₁ : Ω → Ω₁} {X₂ : Ω → Ω₂}
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) (θ : Θ) :
    (imageKernel P hX₁ hX₂ θ).map coord₂ = (P θ).map X₂ :=
  map_snd_imageKernel P hX₁ hX₂ θ

/-- Almost-everywhere equality of regular conditional distributions
$R_\theta^{p_2 \mid p_1 = x_1}$ and $P_\theta^{X_2 \mid X_1 = x_1}$ with respect to
$P_\theta^{X_1}$. -/
theorem condDistrib_imageKernel_ae_eq [StandardBorelSpace Ω₂] [Nonempty Ω₂]
    (P : Kernel Θ Ω) [IsMarkovKernel P] {X₁ : Ω → Ω₁} {X₂ : Ω → Ω₂}
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) (θ : Θ) :
    condDistrib Prod.snd Prod.fst (imageKernel P hX₁ hX₂ θ) =ᵐ[(P θ).map X₁]
      condDistrib X₂ X₁ (P θ) := by
  have hcomp : (imageKernel P hX₁ hX₂ θ).map (fun p : Ω₁ × Ω₂ ↦ (p.1, p.2)) =
      ((imageKernel P hX₁ hX₂ θ).map Prod.fst) ⊗ₘ condDistrib X₂ X₁ (P θ) := by
    have hid : (fun p : Ω₁ × Ω₂ ↦ (p.1, p.2)) = id := rfl
    rw [hid, Measure.map_id, map_fst_imageKernel, imageKernel_apply]
    exact (compProd_map_condDistrib hX₁.aemeasurable hX₂.aemeasurable).symm
  have hcd := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
    measurable_fst measurable_snd hcomp
  rwa [map_fst_imageKernel] at hcd

/-- Almost-everywhere equality of regular conditional distributions along `coord₂` and `coord₁`
with respect to `(P θ).map X₁`. -/
theorem condDistrib_coord_imageKernel_ae_eq [StandardBorelSpace Ω₂] [Nonempty Ω₂]
    (P : Kernel Θ Ω) [IsMarkovKernel P] {X₁ : Ω → Ω₁} {X₂ : Ω → Ω₂}
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) (θ : Θ) :
    condDistrib coord₂ coord₁ (imageKernel P hX₁ hX₂ θ) =ᵐ[(P θ).map X₁]
      condDistrib X₂ X₁ (P θ) :=
  condDistrib_imageKernel_ae_eq P hX₁ hX₂ θ

/-- Almost-everywhere equality of conditional expectations
$E_{R_\theta}(p_2 \mid p_1 = x_1) = E_{P_\theta}(X_2 \mid X_1 = x_1)$ when $\Omega_2$ is a
real normed space. -/
theorem integral_condDistrib_imageKernel [StandardBorelSpace Ω₂] [Nonempty Ω₂]
    [NormedAddCommGroup Ω₂] [NormedSpace ℝ Ω₂]
    (P : Kernel Θ Ω) [IsMarkovKernel P] {X₁ : Ω → Ω₁} {X₂ : Ω → Ω₂}
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) (θ : Θ) :
    (fun x₁ ↦ ∫ x₂, x₂ ∂(condDistrib Prod.snd Prod.fst (imageKernel P hX₁ hX₂ θ) x₁))
      =ᵐ[(P θ).map X₁]
    fun x₁ ↦ ∫ x₂, x₂ ∂(condDistrib X₂ X₁ (P θ) x₁) :=
  (condDistrib_imageKernel_ae_eq P hX₁ hX₂ θ).mono fun _ hx ↦ by dsimp only; rw [hx]

end ImageExperiment

/-! ### Finite and Infinite Sample Spaces, Prior Predictive, Posterior, and Posterior Predictive -/

section SampleAndPosterior

variable {Θ Ω₁ Ω₂ : Type*}
  [MeasurableSpace Θ] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]

/-- The $n$-fold i.i.d. sampling Markov kernel $R^n : \Theta \rightsquigarrow (\Omega_1 \times
\Omega_2)^n$. -/
noncomputable def sampleKernelFin (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R] (n : ℕ) :
    Kernel Θ (Fin n → Ω₁ × Ω₂) :=
  ProbabilityTheory.Kernel.finSample R n

/-- Unfolding equation for `sampleKernelFin`. -/
theorem sampleKernelFin_def (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R] (n : ℕ) :
    sampleKernelFin R n = ProbabilityTheory.Kernel.finSample R n := rfl

/-- Evaluation of `sampleKernelFin R n` at parameter `θ`. -/
@[simp, grind =]
theorem sampleKernelFin_apply (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R] (n : ℕ) (θ : Θ) :
    sampleKernelFin R n θ = Measure.pi (fun _ : Fin n ↦ R θ) :=
  ProbabilityTheory.Kernel.finSample_apply R n θ

instance instIsMarkovKernelSampleKernelFin (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R] (n : ℕ) :
    IsMarkovKernel (sampleKernelFin R n) := by
  rw [sampleKernelFin_def]; infer_instance

/-- The countable i.i.d. sampling Markov kernel $R^{\mathbb{N}} : \Theta \rightsquigarrow
(\Omega_1 \times \Omega_2)^{\mathbb{N}}$. -/
noncomputable def sampleKernelInf (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R] :
    Kernel Θ (ℕ → Ω₁ × Ω₂) :=
  ProbabilityTheory.Kernel.iidSample R

/-- Unfolding equation for `sampleKernelInf`. -/
theorem sampleKernelInf_def (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R] :
    sampleKernelInf R = ProbabilityTheory.Kernel.iidSample R := rfl

/-- Evaluation of `sampleKernelInf R` at parameter `θ`. -/
@[simp, grind =]
theorem sampleKernelInf_apply (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R] (θ : Θ) :
    sampleKernelInf R θ = Measure.infinitePi (fun _ : ℕ ↦ R θ) :=
  ProbabilityTheory.Kernel.iidSample_apply R θ

instance instIsMarkovKernelSampleKernelInf (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R] :
    IsMarkovKernel (sampleKernelInf R) := by
  rw [sampleKernelInf_def]; infer_instance

/-- Prefix restriction of `sampleKernelInf R` to the first `n` coordinates equals
`sampleKernelFin R n`. -/
@[simp]
theorem sampleKernelInf_map_finRestrict (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R] (n : ℕ) :
    (sampleKernelInf R).map (fun x (i : Fin n) ↦ x i) = sampleKernelFin R n :=
  ProbabilityTheory.Kernel.iidSample_map_finRestrict R n

/-- Prefix restriction of `sampleKernelFin R n` to the first `m ≤ n` coordinates equals
`sampleKernelFin R m`. -/
theorem sampleKernelFin_map_castLE (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R]
    {m n : ℕ} (hmn : m ≤ n) :
    (sampleKernelFin R n).map (fun x (i : Fin m) ↦ x (Fin.castLE hmn i)) =
      sampleKernelFin R m :=
  ProbabilityTheory.Kernel.finSample_map_castLE R hmn

/-- The $1$-sample kernel `sampleKernelFin R 1` equals the pushforward of `R` along
`(MeasurableEquiv.funUnique (Fin 1) (Ω₁ × Ω₂)).symm`. -/
theorem sampleKernelFin_one_eq_map (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R] :
    sampleKernelFin R 1 = R.map (MeasurableEquiv.funUnique (Fin 1) (Ω₁ × Ω₂)).symm := by
  let e : (Fin 1 → Ω₁ × Ω₂) ≃ᵐ Ω₁ × Ω₂ := MeasurableEquiv.funUnique (Fin 1) (Ω₁ × Ω₂)
  ext θ : 1
  rw [sampleKernelFin_apply, Kernel.map_apply _ e.symm.measurable]
  have hpi : Measure.pi (fun _ : Fin 1 ↦ R θ) = (R θ).map e.symm := by
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi hs)]
    have hpre : e.symm ⁻¹' Set.univ.pi s = s 0 := by ext x; simp [e, Fin.forall_fin_one]
    rw [hpre, Fin.prod_univ_one]
  exact hpi

/-- The finite-sample joint parameter-sample measure $\Pi_{12, n} = Q \otimes R^n$. -/
noncomputable def jointSampleFin (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R]
    (n : ℕ) : Measure (Θ × (Fin n → Ω₁ × Ω₂)) :=
  Q ⊗ₘ sampleKernelFin R n

/-- Unfolding equation for `jointSampleFin`. -/
theorem jointSampleFin_def (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R] (n : ℕ) :
    jointSampleFin Q R n = Q ⊗ₘ sampleKernelFin R n := rfl

/-- Evaluation of `jointSampleFin Q R n` on a measurable rectangle `T ×ˢ A'`. -/
theorem jointSampleFin_apply_prod (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [SFinite Q] [IsMarkovKernel R] (n : ℕ)
    {T : Set Θ} {A' : Set (Fin n → Ω₁ × Ω₂)} (hT : MeasurableSet T) (hA' : MeasurableSet A') :
    jointSampleFin Q R n (T ×ˢ A') = ∫⁻ θ in T, sampleKernelFin R n θ A' ∂Q :=
  Measure.compProd_apply_prod hT hA'

instance instSFiniteJointSampleFin (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [IsMarkovKernel R] (n : ℕ) : SFinite (jointSampleFin Q R n) := by
  rw [jointSampleFin_def]; infer_instance

instance instIsFiniteMeasureJointSampleFin (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [IsFiniteMeasure Q] [IsMarkovKernel R] (n : ℕ) :
    IsFiniteMeasure (jointSampleFin Q R n) := by
  rw [jointSampleFin_def]; infer_instance

instance instIsProbabilityMeasureJointSampleFin (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [IsProbabilityMeasure Q] [IsMarkovKernel R] (n : ℕ) :
    IsProbabilityMeasure (jointSampleFin Q R n) := by
  rw [jointSampleFin_def]; infer_instance

/-- The infinite-sample joint parameter-sample measure $\Pi_{12, \mathbb{N}} =
Q \otimes R^{\mathbb{N}}$. -/
noncomputable def jointSampleInf (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R] :
    Measure (Θ × (ℕ → Ω₁ × Ω₂)) :=
  Q ⊗ₘ sampleKernelInf R

/-- Unfolding equation for `jointSampleInf`. -/
theorem jointSampleInf_def (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R] :
    jointSampleInf Q R = Q ⊗ₘ sampleKernelInf R := rfl

/-- Evaluation of `jointSampleInf Q R` on a measurable rectangle `T ×ˢ A'`. -/
theorem jointSampleInf_apply_prod (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [SFinite Q] [IsMarkovKernel R]
    {T : Set Θ} {A' : Set (ℕ → Ω₁ × Ω₂)} (hT : MeasurableSet T) (hA' : MeasurableSet A') :
    jointSampleInf Q R (T ×ˢ A') = ∫⁻ θ in T, sampleKernelInf R θ A' ∂Q :=
  Measure.compProd_apply_prod hT hA'

instance instSFiniteJointSampleInf (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [IsMarkovKernel R] : SFinite (jointSampleInf Q R) := by
  rw [jointSampleInf_def]; infer_instance

instance instIsFiniteMeasureJointSampleInf (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [IsFiniteMeasure Q] [IsMarkovKernel R] : IsFiniteMeasure (jointSampleInf Q R) := by
  rw [jointSampleInf_def]; infer_instance

instance instIsProbabilityMeasureJointSampleInf (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [IsProbabilityMeasure Q] [IsMarkovKernel R] : IsProbabilityMeasure (jointSampleInf Q R) := by
  rw [jointSampleInf_def]; infer_instance

/-- The finite-sample prior predictive distribution $\beta_{12, n, Q}^* = R^n \circ_m Q$. -/
noncomputable def priorPredFin (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R]
    (n : ℕ) : Measure (Fin n → Ω₁ × Ω₂) :=
  (sampleKernelFin R n) ∘ₘ Q

/-- Unfolding equation for `priorPredFin`. -/
theorem priorPredFin_def (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R] (n : ℕ) :
    priorPredFin Q R n = (sampleKernelFin R n) ∘ₘ Q := rfl

/-- Evaluation of `priorPredFin Q R n` on a measurable set `A'`. -/
@[simp, grind =]
theorem priorPredFin_apply (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R] (n : ℕ)
    {A' : Set (Fin n → Ω₁ × Ω₂)} (hA' : MeasurableSet A') :
    priorPredFin Q R n A' = ∫⁻ θ, sampleKernelFin R n θ A' ∂Q :=
  Measure.bind_apply hA' (sampleKernelFin R n).aemeasurable

instance instSFinitePriorPredFin (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [SFinite Q] [IsMarkovKernel R] (n : ℕ) : SFinite (priorPredFin Q R n) := by
  rw [priorPredFin_def]; infer_instance

instance instIsFiniteMeasurePriorPredFin (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [IsFiniteMeasure Q] [IsMarkovKernel R] (n : ℕ) :
    IsFiniteMeasure (priorPredFin Q R n) := by
  rw [priorPredFin_def]; infer_instance

instance instIsProbabilityMeasurePriorPredFin (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [IsProbabilityMeasure Q] [IsMarkovKernel R] (n : ℕ) :
    IsProbabilityMeasure (priorPredFin Q R n) := by
  rw [priorPredFin_def]; infer_instance

/-- The $1$-sample prior predictive distribution `priorPredFin Q R 1` equals the pushforward of
`R ∘ₘ Q` along `(MeasurableEquiv.funUnique (Fin 1) (Ω₁ × Ω₂)).symm`. -/
theorem priorPredFin_one_eq_map (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [IsMarkovKernel R] :
    priorPredFin Q R 1 = (R ∘ₘ Q).map (MeasurableEquiv.funUnique (Fin 1) (Ω₁ × Ω₂)).symm := by
  let e : (Fin 1 → Ω₁ × Ω₂) ≃ᵐ Ω₁ × Ω₂ := MeasurableEquiv.funUnique (Fin 1) (Ω₁ × Ω₂)
  rw [priorPredFin_def, sampleKernelFin_one_eq_map, ← Measure.map_comp Q R e.symm.measurable]

/-- The infinite-sample prior predictive distribution $\beta_{12, \mathbb{N}, Q}^* =
R^{\mathbb{N}} \circ_m Q$. -/
noncomputable def priorPredInf (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R] :
    Measure (ℕ → Ω₁ × Ω₂) :=
  (sampleKernelInf R) ∘ₘ Q

/-- Unfolding equation for `priorPredInf`. -/
theorem priorPredInf_def (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R] :
    priorPredInf Q R = (sampleKernelInf R) ∘ₘ Q := rfl

/-- Evaluation of `priorPredInf Q R` on a measurable set `A'`. -/
@[simp, grind =]
theorem priorPredInf_apply (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R]
    {A' : Set (ℕ → Ω₁ × Ω₂)} (hA' : MeasurableSet A') :
    priorPredInf Q R A' = ∫⁻ θ, sampleKernelInf R θ A' ∂Q :=
  Measure.bind_apply hA' (sampleKernelInf R).aemeasurable

instance instSFinitePriorPredInf (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [SFinite Q] [IsMarkovKernel R] : SFinite (priorPredInf Q R) := by
  rw [priorPredInf_def]; infer_instance

instance instIsFiniteMeasurePriorPredInf (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [IsFiniteMeasure Q] [IsMarkovKernel R] : IsFiniteMeasure (priorPredInf Q R) := by
  rw [priorPredInf_def]; infer_instance

instance instIsProbabilityMeasurePriorPredInf (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [IsProbabilityMeasure Q] [IsMarkovKernel R] : IsProbabilityMeasure (priorPredInf Q R) := by
  rw [priorPredInf_def]; infer_instance

/-- The finite-sample posterior Markov kernel $R_n^* = (R^n)^\dagger Q$. -/
noncomputable def posteriorFin (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel R] (n : ℕ) :
    Kernel (Fin n → Ω₁ × Ω₂) Θ :=
  (sampleKernelFin R n)†Q

/-- Unfolding equation for `posteriorFin`. -/
theorem posteriorFin_def (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel R] (n : ℕ) :
    posteriorFin Q R n = (sampleKernelFin R n)†Q := rfl

instance instIsMarkovKernelPosteriorFin (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel R] (n : ℕ) :
    IsMarkovKernel (posteriorFin Q R n) := by
  rw [posteriorFin_def]; infer_instance

/-- The infinite-sample posterior Markov kernel $R_{\mathbb{N}}^* = (R^{\mathbb{N}})^\dagger Q$. -/
noncomputable def posteriorInf (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel R] :
    Kernel (ℕ → Ω₁ × Ω₂) Θ :=
  (sampleKernelInf R)†Q

/-- Unfolding equation for `posteriorInf`. -/
theorem posteriorInf_def (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel R] :
    posteriorInf Q R = (sampleKernelInf R)†Q := rfl

instance instIsMarkovKernelPosteriorInf (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel R] :
    IsMarkovKernel (posteriorInf Q R) := by
  rw [posteriorInf_def]; infer_instance

/-- Bayes disintegration identity for `posteriorFin`:
`(priorPredFin Q R n) ⊗ₘ (posteriorFin Q R n) = (jointSampleFin Q R n).map Prod.swap`. -/
theorem compProd_posteriorFin_eq_map_swap (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel R] (n : ℕ) :
    (priorPredFin Q R n) ⊗ₘ (posteriorFin Q R n) = (jointSampleFin Q R n).map Prod.swap :=
  compProd_posterior_eq_map_swap

/-- Bayes disintegration identity for `posteriorInf`:
`(priorPredInf Q R) ⊗ₘ (posteriorInf Q R) = (jointSampleInf Q R).map Prod.swap`. -/
theorem compProd_posteriorInf_eq_map_swap (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel R] :
    (priorPredInf Q R) ⊗ₘ (posteriorInf Q R) = (jointSampleInf Q R).map Prod.swap :=
  compProd_posterior_eq_map_swap

/-- Set-wise Bayes disintegration identity for `posteriorFin` on measurable rectangles. -/
theorem lintegral_posteriorFin_eq (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel R] (n : ℕ)
    {A' : Set (Fin n → Ω₁ × Ω₂)} {T : Set Θ} (hA' : MeasurableSet A') (hT : MeasurableSet T) :
    ∫⁻ x' in A', posteriorFin Q R n x' T ∂(priorPredFin Q R n) =
      ∫⁻ θ in T, sampleKernelFin R n θ A' ∂Q := by
  rw [← Measure.compProd_apply_prod (μ := priorPredFin Q R n) (κ := posteriorFin Q R n) hA' hT,
    compProd_posteriorFin_eq_map_swap, Measure.map_apply measurable_swap (hA'.prod hT),
    Set.preimage_swap_prod, jointSampleFin_apply_prod Q R n hT hA']

/-- Set-wise Bayes disintegration identity for `posteriorInf` on measurable rectangles. -/
theorem lintegral_posteriorInf_eq (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel R]
    {A' : Set (ℕ → Ω₁ × Ω₂)} {T : Set Θ} (hA' : MeasurableSet A') (hT : MeasurableSet T) :
    ∫⁻ x' in A', posteriorInf Q R x' T ∂(priorPredInf Q R) =
      ∫⁻ θ in T, sampleKernelInf R θ A' ∂Q := by
  rw [← Measure.compProd_apply_prod (μ := priorPredInf Q R) (κ := posteriorInf Q R) hA' hT,
    compProd_posteriorInf_eq_map_swap, Measure.map_apply measurable_swap (hA'.prod hT),
    Set.preimage_swap_prod, jointSampleInf_apply_prod Q R hT hA']

/-- Almost-everywhere identification of the $1$-sample posterior `posteriorFin Q R 1` (evaluated
at constant $1$-tuples `fun _ ↦ x`) with `R†Q` under `R ∘ₘ Q`. -/
theorem posteriorFin_one_ae_eq_posterior (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel R] :
    (fun x : Ω₁ × Ω₂ ↦ posteriorFin Q R 1 (fun _ ↦ x)) =ᵐ[R ∘ₘ Q] R†Q := by
  let e : (Fin 1 → Ω₁ × Ω₂) ≃ᵐ Ω₁ × Ω₂ := MeasurableEquiv.funUnique (Fin 1) (Ω₁ × Ω₂)
  let η : Kernel (Ω₁ × Ω₂) Θ := (posteriorFin Q R 1).comap e.symm e.symm.measurable
  have hcomp : (R ∘ₘ Q) ⊗ₘ η = (Q ⊗ₘ R).map Prod.swap := by
    refine Measure.ext_prod fun {A} {T} hA hT ↦ ?_
    rw [Measure.compProd_apply_prod hA hT, Measure.map_apply measurable_swap (hA.prod hT),
      Set.preimage_swap_prod, Measure.compProd_apply_prod hT hA]
    have hpreA : e.symm ⁻¹' (e ⁻¹' A) = A := by ext x; simp [e]
    have hmap_int :
        ∫⁻ x in A, η x T ∂(R ∘ₘ Q) =
          ∫⁻ y in e ⁻¹' A, posteriorFin Q R 1 y T ∂(priorPredFin Q R 1) := by
      rw [priorPredFin_one_eq_map Q R, setLIntegral_map (hA.preimage e.measurable)
        ((posteriorFin Q R 1).measurable_coe hT) e.symm.measurable]
      simp_rw [hpreA]; rfl
    rw [hmap_int, lintegral_posteriorFin_eq Q R 1 (hA.preimage e.measurable) hT]
    refine setLIntegral_congr_fun hT fun θ _ ↦ ?_
    rw [sampleKernelFin_one_eq_map, Kernel.map_apply _ e.symm.measurable,
      Measure.map_apply e.symm.measurable (hA.preimage e.measurable), hpreA]
  exact ae_eq_posterior_of_compProd_eq hcomp

/-- The finite-sample posterior predictive Markov kernel ${R_n^*}^R : (\Omega_1 \times \Omega_2)^n
\rightsquigarrow \Omega_1 \times \Omega_2$. -/
noncomputable def postPredFin (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel R] (n : ℕ) :
    Kernel (Fin n → Ω₁ × Ω₂) (Ω₁ × Ω₂) :=
  R ∘ₖ posteriorFin Q R n

/-- Unfolding equation for `postPredFin`. -/
theorem postPredFin_def (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel R] (n : ℕ) :
    postPredFin Q R n = R ∘ₖ posteriorFin Q R n := rfl

/-- Evaluation of `postPredFin Q R n x'` on a measurable set `A`. -/
@[simp, grind =]
theorem postPredFin_apply (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel R] (n : ℕ)
    (x' : Fin n → Ω₁ × Ω₂) {A : Set (Ω₁ × Ω₂)} (hA : MeasurableSet A) :
    postPredFin Q R n x' A = ∫⁻ θ, R θ A ∂(posteriorFin Q R n x') :=
  Kernel.comp_apply' R (posteriorFin Q R n) x' hA

instance instIsMarkovKernelPostPredFin (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel R] (n : ℕ) :
    IsMarkovKernel (postPredFin Q R n) := by
  rw [postPredFin_def]; infer_instance

/-- Lebesgue integral against the finite-sample posterior predictive distribution `postPredFin`. -/
theorem lintegral_postPredFin (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel R] (n : ℕ)
    (x' : Fin n → Ω₁ × Ω₂) {f : Ω₁ × Ω₂ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(postPredFin Q R n x') = ∫⁻ θ, ∫⁻ x, f x ∂(R θ) ∂(posteriorFin Q R n x') :=
  Kernel.lintegral_comp R (posteriorFin Q R n) x' hf

/-- Bochner integral against the finite-sample posterior predictive distribution `postPredFin`. -/
theorem integral_postPredFin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel R] (n : ℕ)
    (x' : Fin n → Ω₁ × Ω₂) {f : Ω₁ × Ω₂ → E} (hf : Integrable f (postPredFin Q R n x')) :
    ∫ x, f x ∂(postPredFin Q R n x') = ∫ θ, ∫ x, f x ∂(R θ) ∂(posteriorFin Q R n x') :=
  Kernel.integral_comp hf

/-- The infinite-sample posterior predictive Markov kernel ${R_{\mathbb{N}}^*}^R :
(\Omega_1 \times \Omega_2)^{\mathbb{N}} \rightsquigarrow \Omega_1 \times \Omega_2$. -/
noncomputable def postPredInf (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel R] :
    Kernel (ℕ → Ω₁ × Ω₂) (Ω₁ × Ω₂) :=
  R ∘ₖ posteriorInf Q R

/-- Unfolding equation for `postPredInf`. -/
theorem postPredInf_def (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel R] :
    postPredInf Q R = R ∘ₖ posteriorInf Q R := rfl

/-- Evaluation of `postPredInf Q R x'` on a measurable set `A`. -/
@[simp, grind =]
theorem postPredInf_apply (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel R]
    (x' : ℕ → Ω₁ × Ω₂) {A : Set (Ω₁ × Ω₂)} (hA : MeasurableSet A) :
    postPredInf Q R x' A = ∫⁻ θ, R θ A ∂(posteriorInf Q R x') :=
  Kernel.comp_apply' R (posteriorInf Q R) x' hA

instance instIsMarkovKernelPostPredInf (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel R] :
    IsMarkovKernel (postPredInf Q R) := by
  rw [postPredInf_def]; infer_instance

/-- Lebesgue integral against the infinite-sample posterior predictive distribution
`postPredInf`. -/
theorem lintegral_postPredInf (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel R]
    (x' : ℕ → Ω₁ × Ω₂) {f : Ω₁ × Ω₂ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(postPredInf Q R x') = ∫⁻ θ, ∫⁻ x, f x ∂(R θ) ∂(posteriorInf Q R x') :=
  Kernel.lintegral_comp R (posteriorInf Q R) x' hf

/-- Bochner integral against the infinite-sample posterior predictive distribution `postPredInf`. -/
theorem integral_postPredInf {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel R]
    (x' : ℕ → Ω₁ × Ω₂) {f : Ω₁ × Ω₂ → E} (hf : Integrable f (postPredInf Q R x')) :
    ∫ x, f x ∂(postPredInf Q R x') = ∫ θ, ∫ x, f x ∂(R θ) ∂(posteriorInf Q R x') :=
  Kernel.integral_comp hf

/-- The finite-sample posterior predictive Markov kernel on the sample space
${R_n^*}^{R^n} : (\Omega_1 \times \Omega_2)^n \rightsquigarrow (\Omega_1 \times \Omega_2)^n$. -/
noncomputable def postPredSampleFin (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel R] (n : ℕ) :
    Kernel (Fin n → Ω₁ × Ω₂) (Fin n → Ω₁ × Ω₂) :=
  sampleKernelFin R n ∘ₖ posteriorFin Q R n

/-- Unfolding equation for `postPredSampleFin`. -/
theorem postPredSampleFin_def (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel R] (n : ℕ) :
    postPredSampleFin Q R n = sampleKernelFin R n ∘ₖ posteriorFin Q R n := rfl

/-- Evaluation of `postPredSampleFin Q R n x'` on a measurable set `A'`. -/
@[simp, grind =]
theorem postPredSampleFin_apply (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel R] (n : ℕ)
    (x' : Fin n → Ω₁ × Ω₂) {A' : Set (Fin n → Ω₁ × Ω₂)} (hA' : MeasurableSet A') :
    postPredSampleFin Q R n x' A' = ∫⁻ θ, sampleKernelFin R n θ A' ∂(posteriorFin Q R n x') :=
  Kernel.comp_apply' (sampleKernelFin R n) (posteriorFin Q R n) x' hA'

instance instIsMarkovKernelPostPredSampleFin (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel R] (n : ℕ) :
    IsMarkovKernel (postPredSampleFin Q R n) := by
  rw [postPredSampleFin_def]; infer_instance

/-- Lebesgue integral against `postPredSampleFin`. -/
theorem lintegral_postPredSampleFin (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel R] (n : ℕ)
    (x' : Fin n → Ω₁ × Ω₂) {f : (Fin n → Ω₁ × Ω₂) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y', f y' ∂(postPredSampleFin Q R n x') =
      ∫⁻ θ, ∫⁻ y', f y' ∂(sampleKernelFin R n θ) ∂(posteriorFin Q R n x') :=
  Kernel.lintegral_comp (sampleKernelFin R n) (posteriorFin Q R n) x' hf

/-- Bochner integral against `postPredSampleFin`. -/
theorem integral_postPredSampleFin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel R] (n : ℕ)
    (x' : Fin n → Ω₁ × Ω₂) {f : (Fin n → Ω₁ × Ω₂) → E}
    (hf : Integrable f (postPredSampleFin Q R n x')) :
    ∫ y', f y' ∂(postPredSampleFin Q R n x') =
      ∫ θ, ∫ y', f y' ∂(sampleKernelFin R n θ) ∂(posteriorFin Q R n x') :=
  Kernel.integral_comp hf

/-- The infinite-sample posterior predictive Markov kernel on the sample space
${R_{\mathbb{N}}^*}^{R^{\mathbb{N}}} : (\Omega_1 \times \Omega_2)^{\mathbb{N}} \rightsquigarrow
(\Omega_1 \times \Omega_2)^{\mathbb{N}}$. -/
noncomputable def postPredSampleInf (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel R] :
    Kernel (ℕ → Ω₁ × Ω₂) (ℕ → Ω₁ × Ω₂) :=
  sampleKernelInf R ∘ₖ posteriorInf Q R

/-- Unfolding equation for `postPredSampleInf`. -/
theorem postPredSampleInf_def (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel R] :
    postPredSampleInf Q R = sampleKernelInf R ∘ₖ posteriorInf Q R := rfl

/-- Evaluation of `postPredSampleInf Q R x'` on a measurable set `A'`. -/
@[simp, grind =]
theorem postPredSampleInf_apply (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel R]
    (x' : ℕ → Ω₁ × Ω₂) {A' : Set (ℕ → Ω₁ × Ω₂)} (hA' : MeasurableSet A') :
    postPredSampleInf Q R x' A' = ∫⁻ θ, sampleKernelInf R θ A' ∂(posteriorInf Q R x') :=
  Kernel.comp_apply' (sampleKernelInf R) (posteriorInf Q R) x' hA'

instance instIsMarkovKernelPostPredSampleInf (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel R] :
    IsMarkovKernel (postPredSampleInf Q R) := by
  rw [postPredSampleInf_def]; infer_instance

/-- Lebesgue integral against `postPredSampleInf`. -/
theorem lintegral_postPredSampleInf (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel R]
    (x' : ℕ → Ω₁ × Ω₂) {f : (ℕ → Ω₁ × Ω₂) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y', f y' ∂(postPredSampleInf Q R x') =
      ∫⁻ θ, ∫⁻ y', f y' ∂(sampleKernelInf R θ) ∂(posteriorInf Q R x') :=
  Kernel.lintegral_comp (sampleKernelInf R) (posteriorInf Q R) x' hf

/-- Bochner integral against `postPredSampleInf`. -/
theorem integral_postPredSampleInf {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel R]
    (x' : ℕ → Ω₁ × Ω₂) {f : (ℕ → Ω₁ × Ω₂) → E}
    (hf : Integrable f (postPredSampleInf Q R x')) :
    ∫ y', f y' ∂(postPredSampleInf Q R x') =
      ∫ θ, ∫ y', f y' ∂(sampleKernelInf R θ) ∂(posteriorInf Q R x') :=
  Kernel.integral_comp hf

end SampleAndPosterior

end Papers.arxiv_2207_09573
