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
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.Integral
public import Mathlib.Probability.Kernel.Posterior
public import Papers.arxiv_2207_09573.Framework

/-!
# Section 2 (Part II): Joint Experiment Spaces $\Pi_n$, $\Pi_{\mathbb{N}}$, and Proposition 1

Formalization of the joint experiment probability spaces $\Pi_n$ and $\Pi_{\mathbb{N}}$ and all
11 marginal and conditional distribution identities of Proposition 1 in Section 2
(`\section{The framework.}`) of Agustin G. Nogales, *Consistency of the Bayes Estimator of a
Regression Curve* (`arXiv:2207.09573`), built on `Papers.arxiv_2207_09573.Framework`.

## Main declarations

* `Papers.arxiv_2207_09573.projSampleFin`, `Papers.arxiv_2207_09573.projObsFin`,
  `Papers.arxiv_2207_09573.projObs1Fin`, `Papers.arxiv_2207_09573.projObs2Fin`,
  `Papers.arxiv_2207_09573.projParamFin`, `Papers.arxiv_2207_09573.projSampleCoordFin`,
  `Papers.arxiv_2207_09573.projSamplePrefixFin` (and `Inf` counterparts): coordinate and prefix
  projections on the finite- and infinite-sample joint experiment spaces.
* `Papers.arxiv_2207_09573.piFin`, `Papers.arxiv_2207_09573.piInf`,
  `Papers.arxiv_2207_09573.piFin_apply_prod`, `Papers.arxiv_2207_09573.piInf_apply_prod`,
  `Papers.arxiv_2207_09573.lintegral_piFin`, `Papers.arxiv_2207_09573.lintegral_piInf`,
  `Papers.arxiv_2207_09573.integral_piFin`, `Papers.arxiv_2207_09573.integral_piInf`,
  `Papers.arxiv_2207_09573.integral_piFin_obs_param`,
  `Papers.arxiv_2207_09573.integral_piInf_obs_param`: joint experiment measures $\Pi_n$ and
  $\Pi_{\mathbb{N}}$, product-rectangle evaluations, and iterated Fubini-Tonelli integrals.
* `Papers.arxiv_2207_09573.map_piInf_prefix_obs_param`,
  `Papers.arxiv_2207_09573.map_piInf_prefix_obs1_param`,
  `Papers.arxiv_2207_09573.map_piInf_prefix_obs1`, `Papers.arxiv_2207_09573.map_piFin_param`,
  `Papers.arxiv_2207_09573.map_piInf_param`, `Papers.arxiv_2207_09573.map_piFin_sample_param`,
  `Papers.arxiv_2207_09573.map_piInf_sample_param`, `Papers.arxiv_2207_09573.map_piFin_sample`,
  `Papers.arxiv_2207_09573.map_piInf_sample`, `Papers.arxiv_2207_09573.map_piFin_obs_param`,
  `Papers.arxiv_2207_09573.map_piInf_obs_param`, `Papers.arxiv_2207_09573.map_piFin_obs`,
  `Papers.arxiv_2207_09573.map_piInf_obs`,
  `Papers.arxiv_2207_09573.integral_piFin_obs_param_eq_posterior`,
  `Papers.arxiv_2207_09573.integral_piInf_obs_param_eq_posterior`,
  `Papers.arxiv_2207_09573.condDistrib_piFin_sample_given_param`,
  `Papers.arxiv_2207_09573.condDistrib_piInf_sample_given_param`,
  `Papers.arxiv_2207_09573.condDistrib_piFin_obs_given_param`,
  `Papers.arxiv_2207_09573.condDistrib_piInf_obs_given_param`,
  `Papers.arxiv_2207_09573.condDistrib_piFin_param_given_sample`,
  `Papers.arxiv_2207_09573.condDistrib_piInf_param_given_sample`,
  `Papers.arxiv_2207_09573.condDistrib_piFin_param_given_obs`,
  `Papers.arxiv_2207_09573.condDistrib_piInf_param_given_obs`: all 11 marginal and conditional
  distribution identities of Proposition 1.

## Source correspondence

From `main.tex`, Section 2 (`\section{The framework.}`,
lines 142–182):

* Joint experiment probability spaces $\Pi_n$ and $\Pi_{\mathbb{N}}$ (lines 142–166):
  projections `proj*Fin`/`proj*Inf`, joint measures `piFin`/`piInf`, product evaluations
  `piFin_apply_prod`/`piInf_apply_prod`, and iterated integral formulas `lintegral_pi*`,
  `integral_pi*`, `integral_pi*_obs_param`.
* Proposition 1 (lines 171–179): identities (1)–(2) (`map_piInf_prefix_obs_param`,
  `map_piInf_prefix_obs1_param`, `map_piInf_prefix_obs1`), (3)–(7) (`map_pi*_param`,
  `map_pi*_sample_param`, `map_pi*_sample`, `map_pi*_obs_param`, `map_pi*_obs`), and (8)–(11)
  (`condDistrib_pi*_sample_given_param`, `condDistrib_pi*_obs_given_param`,
  `condDistrib_pi*_param_given_sample`, `condDistrib_pi*_param_given_obs`, and
  `condDistrib_pi*_param_given_obs_eq_posteriorOne`).

## Formalization notes

* In Proposition 1 (line 174), the pushforward of $\Pi_{\mathbb{N}}$ along
  $(\pi'_{(n),\mathbb{N}}, \pi_{1,\mathbb{N}}, q_{\mathbb{N}})$ is written as $\Pi_n$, whereas
  $\pi_{1,\mathbb{N}}$ takes values in $\Omega_1$ rather than $\Omega_1 \times \Omega_2$.
  Pushing forward along $(\pi'_{(n),\mathbb{N}}, \pi_{\mathbb{N}}, q_{\mathbb{N}})$ yields
  $\Pi_n$ (`map_piInf_prefix_obs_param`), while pushing forward along
  $(\pi'_{(n),\mathbb{N}}, \pi_{1,\mathbb{N}}, q_{\mathbb{N}})$ equals the corresponding
  pushforward $\Pi_n^{(\pi'_n, \pi_{1,n}, q_n)}$ of $\Pi_n$ (`map_piInf_prefix_obs1_param`).
* In Proposition 1 (line 178), the conditional distribution $\Pi_m^{q_m \mid \pi_m = x}$ is
  printed with a primed subscript $R^*_{1, x'}$ instead of $R^*_{1, x}$
  (`condDistrib_piFin_param_given_obs`, `condDistrib_piInf_param_given_obs`, and
  `condDistrib_piFin_param_given_obs_eq_posteriorOne`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2207_09573

/-! ### Joint Experiment Probability Spaces $\Pi_n$ and $\Pi_{\mathbb{N}}$ -/

section JointProjections

variable {Θ Ω₁ Ω₂ : Type*}

/-- Sample projection $\pi'_n(x', x, \theta) = x'$ on the finite-sample joint space. -/
def projSampleFin {n : ℕ} (z : (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) : Fin n → Ω₁ × Ω₂ := z.1

/-- Future observation projection $\pi_n(x', x, \theta) = x$ on the finite-sample joint space. -/
def projObsFin {n : ℕ} (z : (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) : Ω₁ × Ω₂ := z.2.1

/-- First coordinate projection $\pi_{1, n}(x', x, \theta) = x_1$ on the finite-sample space. -/
def projObs1Fin {n : ℕ} (z : (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) : Ω₁ := z.2.1.1

/-- Second coordinate projection $\pi_{2, n}(x', x, \theta) = x_2$ on the finite-sample space. -/
def projObs2Fin {n : ℕ} (z : (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) : Ω₂ := z.2.1.2

/-- Parameter projection $q_n(x', x, \theta) = \theta$ on the finite-sample joint space. -/
def projParamFin {n : ℕ} (z : (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) : Θ := z.2.2

/-- Coordinate sample projection $\pi'_{i, n}(x', x, \theta) = x'_i$ on the finite-sample space. -/
def projSampleCoordFin {n : ℕ} (i : Fin n) (z : (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) :
    Ω₁ × Ω₂ := z.1 i

/-- Prefix sample projection $\pi'_{(m), n}(x', x, \theta) = (x'_0, \dots, x'_{m-1})$ for
$m \le n$. -/
def projSamplePrefixFin {m n : ℕ} (hmn : m ≤ n)
    (z : (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) (i : Fin m) : Ω₁ × Ω₂ :=
  z.1 (Fin.castLE hmn i)

@[simp] theorem projSampleFin_apply {n : ℕ} (z : (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) :
    projSampleFin z = z.1 := rfl
@[simp] theorem projObsFin_apply {n : ℕ} (z : (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) :
    projObsFin z = z.2.1 := rfl
@[simp] theorem projObs1Fin_apply {n : ℕ} (z : (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) :
    projObs1Fin z = z.2.1.1 := rfl
@[simp] theorem projObs2Fin_apply {n : ℕ} (z : (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) :
    projObs2Fin z = z.2.1.2 := rfl
@[simp] theorem projParamFin_apply {n : ℕ} (z : (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) :
    projParamFin z = z.2.2 := rfl
@[simp] theorem projSampleCoordFin_apply {n : ℕ} (i : Fin n)
    (z : (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) : projSampleCoordFin i z = z.1 i := rfl
@[simp] theorem projSamplePrefixFin_apply {m n : ℕ} (hmn : m ≤ n)
    (z : (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) (i : Fin m) :
    projSamplePrefixFin hmn z i = z.1 (Fin.castLE hmn i) := rfl

/-- Sample projection $\pi'_{\mathbb{N}}(x', x, \theta) = x'$ on the infinite-sample space. -/
def projSampleInf (z : (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) : ℕ → Ω₁ × Ω₂ := z.1

/-- Future observation projection $\pi_{\mathbb{N}}(x', x, \theta) = x$ on the infinite space. -/
def projObsInf (z : (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) : Ω₁ × Ω₂ := z.2.1

/-- First coordinate projection $\pi_{1, \mathbb{N}}(x', x, \theta) = x_1$ on the infinite space. -/
def projObs1Inf (z : (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) : Ω₁ := z.2.1.1

/-- Second coordinate projection $\pi_{2, \mathbb{N}}(x', x, \theta) = x_2$ on the infinite
space. -/
def projObs2Inf (z : (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) : Ω₂ := z.2.1.2

/-- Parameter projection $q_{\mathbb{N}}(x', x, \theta) = \theta$ on the infinite-sample space. -/
def projParamInf (z : (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) : Θ := z.2.2

/-- Coordinate sample projection $\pi'_{i, \mathbb{N}}(x', x, \theta) = x'_i$ on the infinite
space. -/
def projSampleCoordInf (i : ℕ) (z : (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) : Ω₁ × Ω₂ := z.1 i

/-- Prefix sample projection $\pi'_{(n), \mathbb{N}}(x', x, \theta) = (x'_0, \dots, x'_{n-1})$. -/
def projSamplePrefixInf (n : ℕ) (z : (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) (i : Fin n) : Ω₁ × Ω₂ :=
  z.1 i

@[simp] theorem projSampleInf_apply (z : (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) :
    projSampleInf z = z.1 := rfl
@[simp] theorem projObsInf_apply (z : (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) : projObsInf z = z.2.1 := rfl
@[simp] theorem projObs1Inf_apply (z : (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) :
    projObs1Inf z = z.2.1.1 := rfl
@[simp] theorem projObs2Inf_apply (z : (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) :
    projObs2Inf z = z.2.1.2 := rfl
@[simp] theorem projParamInf_apply (z : (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) :
    projParamInf z = z.2.2 := rfl
@[simp] theorem projSampleCoordInf_apply (i : ℕ) (z : (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) :
    projSampleCoordInf i z = z.1 i := rfl
@[simp] theorem projSamplePrefixInf_apply (n : ℕ) (z : (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ)
    (i : Fin n) : projSamplePrefixInf n z i = z.1 i := rfl

end JointProjections

section JointExperimentSpaces

variable {Θ Ω₁ Ω₂ : Type*}
  [MeasurableSpace Θ] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]

@[fun_prop] theorem measurable_projSampleFin {n : ℕ} :
    Measurable (projSampleFin : (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → Fin n → Ω₁ × Ω₂) :=
  measurable_fst

@[fun_prop] theorem measurable_projObsFin {n : ℕ} :
    Measurable (projObsFin : (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → Ω₁ × Ω₂) :=
  measurable_fst.comp measurable_snd

@[fun_prop] theorem measurable_projObs1Fin {n : ℕ} :
    Measurable (projObs1Fin : (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → Ω₁) :=
  measurable_fst.comp (measurable_fst.comp measurable_snd)

@[fun_prop] theorem measurable_projObs2Fin {n : ℕ} :
    Measurable (projObs2Fin : (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → Ω₂) :=
  measurable_snd.comp (measurable_fst.comp measurable_snd)

@[fun_prop] theorem measurable_projParamFin {n : ℕ} :
    Measurable (projParamFin : (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → Θ) :=
  measurable_snd.comp measurable_snd

@[fun_prop] theorem measurable_projSampleCoordFin {n : ℕ} (i : Fin n) :
    Measurable (projSampleCoordFin i : (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → Ω₁ × Ω₂) :=
  (measurable_pi_apply i).comp measurable_fst

@[fun_prop] theorem measurable_projSamplePrefixFin {m n : ℕ} (hmn : m ≤ n) :
    Measurable (projSamplePrefixFin hmn :
      (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → Fin m → Ω₁ × Ω₂) :=
  measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply (Fin.castLE hmn i)).comp measurable_fst

@[fun_prop] theorem measurable_projSampleInf :
    Measurable (projSampleInf : (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → ℕ → Ω₁ × Ω₂) := measurable_fst

@[fun_prop] theorem measurable_projObsInf :
    Measurable (projObsInf : (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → Ω₁ × Ω₂) :=
  measurable_fst.comp measurable_snd

@[fun_prop] theorem measurable_projObs1Inf :
    Measurable (projObs1Inf : (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → Ω₁) :=
  measurable_fst.comp (measurable_fst.comp measurable_snd)

@[fun_prop] theorem measurable_projObs2Inf :
    Measurable (projObs2Inf : (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → Ω₂) :=
  measurable_snd.comp (measurable_fst.comp measurable_snd)

@[fun_prop] theorem measurable_projParamInf :
    Measurable (projParamInf : (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → Θ) :=
  measurable_snd.comp measurable_snd

@[fun_prop] theorem measurable_projSampleCoordInf (i : ℕ) :
    Measurable (projSampleCoordInf i : (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → Ω₁ × Ω₂) :=
  (measurable_pi_apply i).comp measurable_fst

@[fun_prop] theorem measurable_projSamplePrefixInf (n : ℕ) :
    Measurable (projSamplePrefixInf n : (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → Fin n → Ω₁ × Ω₂) :=
  measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply (i : ℕ)).comp measurable_fst

/-- The finite-sample joint experiment probability measure $\Pi_n$ on
$(\Omega_1 \times \Omega_2)^n \times (\Omega_1 \times \Omega_2) \times \Theta$. -/
noncomputable def piFin (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R] (n : ℕ) :
    Measure ((Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) :=
  (Q ⊗ₘ ((sampleKernelFin R n) ×ₖ R)).map fun p ↦ (p.2.1, p.2.2, p.1)

/-- Unfolding equation for `piFin`. -/
theorem piFin_def (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R] (n : ℕ) :
    piFin Q R n = (Q ⊗ₘ ((sampleKernelFin R n) ×ₖ R)).map fun p ↦ (p.2.1, p.2.2, p.1) := rfl

instance instSFinitePiFin (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R]
    (n : ℕ) : SFinite (piFin Q R n) := by
  rw [piFin_def]; infer_instance

instance instIsFiniteMeasurePiFin (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [IsFiniteMeasure Q] [IsMarkovKernel R] (n : ℕ) : IsFiniteMeasure (piFin Q R n) := by
  rw [piFin_def]; infer_instance

instance instIsProbabilityMeasurePiFin (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [IsProbabilityMeasure Q] [IsMarkovKernel R] (n : ℕ) : IsProbabilityMeasure (piFin Q R n) :=
  ⟨by rw [piFin_def, Measure.map_apply (by fun_prop) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- Product-rectangle formula for `piFin Q R n`:
$\Pi_n(A'_{12, n} \times A_{12} \times T) = \int_T R_\theta(A_{12}) R_\theta^n(A'_{12, n})\,
\mathrm{d}Q(\theta)$. -/
theorem piFin_apply_prod (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [SFinite Q] [IsMarkovKernel R]
    (n : ℕ) {A' : Set (Fin n → Ω₁ × Ω₂)} {A : Set (Ω₁ × Ω₂)} {T : Set Θ}
    (hA' : MeasurableSet A') (hA : MeasurableSet A) (hT : MeasurableSet T) :
    piFin Q R n (A' ×ˢ (A ×ˢ T)) = ∫⁻ θ in T, R θ A * sampleKernelFin R n θ A' ∂Q := by
  have hpre : (fun p : Θ × (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) ↦ (p.2.1, p.2.2, p.1)) ⁻¹'
      (A' ×ˢ (A ×ˢ T)) = T ×ˢ (A' ×ˢ A) := by
    ext p; simp only [Set.mem_preimage, Set.mem_prod]; tauto
  rw [piFin_def, Measure.map_apply (by fun_prop) (hA'.prod (hA.prod hT)), hpre,
    Measure.compProd_apply_prod hT (hA'.prod hA)]
  refine setLIntegral_congr_fun hT fun θ _ ↦ ?_
  rw [Kernel.prod_apply, Measure.prod_prod, mul_comm]

/-- The infinite-sample joint experiment probability measure $\Pi_{\mathbb{N}}$ on
$(\Omega_1 \times \Omega_2)^{\mathbb{N}} \times (\Omega_1 \times \Omega_2) \times \Theta$. -/
noncomputable def piInf (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R] :
    Measure ((ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) :=
  (Q ⊗ₘ ((sampleKernelInf R) ×ₖ R)).map fun p ↦ (p.2.1, p.2.2, p.1)

/-- Unfolding equation for `piInf`. -/
theorem piInf_def (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R] :
    piInf Q R = (Q ⊗ₘ ((sampleKernelInf R) ×ₖ R)).map fun p ↦ (p.2.1, p.2.2, p.1) := rfl

instance instSFinitePiInf (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R] :
    SFinite (piInf Q R) := by
  rw [piInf_def]; infer_instance

instance instIsFiniteMeasurePiInf (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [IsFiniteMeasure Q] [IsMarkovKernel R] : IsFiniteMeasure (piInf Q R) := by
  rw [piInf_def]; infer_instance

instance instIsProbabilityMeasurePiInf (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [IsProbabilityMeasure Q] [IsMarkovKernel R] : IsProbabilityMeasure (piInf Q R) :=
  ⟨by rw [piInf_def, Measure.map_apply (by fun_prop) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- Product-rectangle formula for `piInf Q R`:
$\Pi_{\mathbb{N}}(A'_{12, \mathbb{N}} \times A_{12} \times T) =
\int_T R_\theta(A_{12}) R_\theta^{\mathbb{N}}(A'_{12, \mathbb{N}})\,\mathrm{d}Q(\theta)$. -/
theorem piInf_apply_prod (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [SFinite Q] [IsMarkovKernel R]
    {A' : Set (ℕ → Ω₁ × Ω₂)} {A : Set (Ω₁ × Ω₂)} {T : Set Θ}
    (hA' : MeasurableSet A') (hA : MeasurableSet A) (hT : MeasurableSet T) :
    piInf Q R (A' ×ˢ (A ×ˢ T)) = ∫⁻ θ in T, R θ A * sampleKernelInf R θ A' ∂Q := by
  have hpre : (fun p : Θ × (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) ↦ (p.2.1, p.2.2, p.1)) ⁻¹'
      (A' ×ˢ (A ×ˢ T)) = T ×ˢ (A' ×ˢ A) := by
    ext p; simp only [Set.mem_preimage, Set.mem_prod]; tauto
  rw [piInf_def, Measure.map_apply (by fun_prop) (hA'.prod (hA.prod hT)), hpre,
    Measure.compProd_apply_prod hT (hA'.prod hA)]
  refine setLIntegral_congr_fun hT fun θ _ ↦ ?_
  rw [Kernel.prod_apply, Measure.prod_prod, mul_comm]

/-- Iterated Lebesgue integral against `piFin Q R n`. -/
theorem lintegral_piFin (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [SFinite Q] [IsMarkovKernel R]
    (n : ℕ) {f : (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂(piFin Q R n) =
      ∫⁻ θ, ∫⁻ x', ∫⁻ x, f (x', x, θ) ∂(R θ) ∂(sampleKernelFin R n θ) ∂Q := by
  have hcomp : Measurable (fun p : Θ × (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) ↦ f (p.2.1, p.2.2, p.1)) :=
    by fun_prop
  rw [piFin_def, lintegral_map hf (by fun_prop), Measure.lintegral_compProd hcomp]
  refine lintegral_congr fun θ ↦ ?_
  rw [Kernel.prod_apply]
  exact lintegral_prod _ (hf.comp (measurable_fst.prodMk
    (measurable_snd.prodMk measurable_const))).aemeasurable

/-- Iterated Lebesgue integral against `piInf Q R`. -/
theorem lintegral_piInf (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [SFinite Q] [IsMarkovKernel R]
    {f : (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂(piInf Q R) =
      ∫⁻ θ, ∫⁻ x', ∫⁻ x, f (x', x, θ) ∂(R θ) ∂(sampleKernelInf R θ) ∂Q := by
  have hcomp : Measurable (fun p : Θ × (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) ↦ f (p.2.1, p.2.2, p.1)) :=
    by fun_prop
  rw [piInf_def, lintegral_map hf (by fun_prop), Measure.lintegral_compProd hcomp]
  refine lintegral_congr fun θ ↦ ?_
  rw [Kernel.prod_apply]
  exact lintegral_prod _ (hf.comp (measurable_fst.prodMk
    (measurable_snd.prodMk measurable_const))).aemeasurable

/-- Iterated Bochner integral against `piFin Q R n`. -/
theorem integral_piFin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [SFinite Q] [IsMarkovKernel R] (n : ℕ)
    {f : (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → E} (hf : Integrable f (piFin Q R n)) :
    ∫ z, f z ∂(piFin Q R n) =
      ∫ θ, ∫ x', ∫ x, f (x', x, θ) ∂(R θ) ∂(sampleKernelFin R n θ) ∂Q := by
  have hf_comp : Integrable
      (fun p : Θ × (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) ↦ f (p.2.1, p.2.2, p.1))
      (Q ⊗ₘ ((sampleKernelFin R n) ×ₖ R)) :=
    (integrable_map_measure hf.aestronglyMeasurable (by fun_prop)).mp hf
  rw [piFin_def, integral_map (by fun_prop) hf.aestronglyMeasurable,
    Measure.integral_compProd hf_comp]
  refine integral_congr_ae ?_
  filter_upwards [hf_comp.ae_of_compProd] with θ hθ
  simp_rw [Kernel.prodMkLeft_apply, Kernel.prod_apply] at hθ ⊢
  exact integral_prod _ hθ

/-- Iterated Bochner integral against `piInf Q R`. -/
theorem integral_piInf {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [SFinite Q] [IsMarkovKernel R]
    {f : (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → E} (hf : Integrable f (piInf Q R)) :
    ∫ z, f z ∂(piInf Q R) =
      ∫ θ, ∫ x', ∫ x, f (x', x, θ) ∂(R θ) ∂(sampleKernelInf R θ) ∂Q := by
  have hf_comp : Integrable
      (fun p : Θ × (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) ↦ f (p.2.1, p.2.2, p.1))
      (Q ⊗ₘ ((sampleKernelInf R) ×ₖ R)) :=
    (integrable_map_measure hf.aestronglyMeasurable (by fun_prop)).mp hf
  rw [piInf_def, integral_map (by fun_prop) hf.aestronglyMeasurable,
    Measure.integral_compProd hf_comp]
  refine integral_congr_ae ?_
  filter_upwards [hf_comp.ae_of_compProd] with θ hθ
  simp_rw [Kernel.prodMkLeft_apply, Kernel.prod_apply] at hθ ⊢
  exact integral_prod _ hθ

/-- Marginal `(x, θ)` integral formula on `piFin Q R n`. -/
theorem integral_piFin_obs_param {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [SFinite Q] [IsMarkovKernel R]
    (n : ℕ) {h : (Ω₁ × Ω₂) × Θ → E}
    (hh : Integrable (fun z : (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦ h (z.2.1, z.2.2))
      (piFin Q R n)) :
    ∫ z, h (z.2.1, z.2.2) ∂(piFin Q R n) = ∫ θ, ∫ x, h (x, θ) ∂(R θ) ∂Q := by
  rw [integral_piFin Q R n hh]
  refine integral_congr_ae (ae_of_all Q fun θ ↦ ?_)
  dsimp only
  rw [MeasureTheory.integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]

/-- Marginal `(x, θ)` integral formula on `piInf Q R`. -/
theorem integral_piInf_obs_param {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [SFinite Q] [IsMarkovKernel R]
    {h : (Ω₁ × Ω₂) × Θ → E}
    (hh : Integrable (fun z : (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦ h (z.2.1, z.2.2)) (piInf Q R)) :
    ∫ z, h (z.2.1, z.2.2) ∂(piInf Q R) = ∫ θ, ∫ x, h (x, θ) ∂(R θ) ∂Q := by
  rw [integral_piInf Q R hh]
  refine integral_congr_ae (ae_of_all Q fun θ ↦ ?_)
  dsimp only
  rw [MeasureTheory.integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]

end JointExperimentSpaces

/-! ### Proposition 1: Marginal and Conditional Identities on $\Pi_n$ and $\Pi_{\mathbb{N}}$ -/

section Proposition1

variable {Θ Ω₁ Ω₂ : Type*}
  [MeasurableSpace Θ] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]

/-- First identity of Proposition 1 (full future observation $x$): pushing forward
$\Pi_{\mathbb{N}}$ along $(\pi'_{(n), \mathbb{N}}, \pi_{\mathbb{N}}, q_{\mathbb{N}})$ yields
$\Pi_n$. -/
theorem map_piInf_prefix_obs_param (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [IsFiniteMeasure Q] [IsMarkovKernel R] (n : ℕ) :
    (piInf Q R).map (fun z ↦ (projSamplePrefixInf n z, z.2.1, z.2.2)) = piFin Q R n := by
  refine Measure.ext_prod₃ fun {A'} {A} {T} hA' hA hT ↦ ?_
  let ψ : (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ :=
    fun z ↦ (projSamplePrefixInf n z, z.2.1, z.2.2)
  have hψ : Measurable ψ := by fun_prop
  let B' : Set (ℕ → Ω₁ × Ω₂) := (fun x' : ℕ → Ω₁ × Ω₂ ↦ fun i : Fin n ↦ x' i) ⁻¹' A'
  have hB' : MeasurableSet B' := hA'.preimage (by fun_prop)
  have hpre : ψ ⁻¹' (A' ×ˢ (A ×ˢ T)) = B' ×ˢ (A ×ˢ T) := by ext z; rfl
  rw [Measure.map_apply hψ (hA'.prod (hA.prod hT)), hpre, piInf_apply_prod Q R hB' hA hT,
    piFin_apply_prod Q R n hA' hA hT]
  refine setLIntegral_congr_fun hT fun θ _ ↦ ?_
  have hmap : sampleKernelInf R θ B' = sampleKernelFin R n θ A' := by
    rw [← Measure.map_apply (by fun_prop) hA',
      ← Kernel.map_apply (sampleKernelInf R) (by fun_prop) θ,
      sampleKernelInf_map_finRestrict]
  rw [hmap]

/-- Repaired first identity of Proposition 1 (first coordinate $x_1$ of future observation):
pushing forward $\Pi_{\mathbb{N}}$ along
$(\pi'_{(n), \mathbb{N}}, \pi_{1, \mathbb{N}}, q_{\mathbb{N}})$ equals the pushforward of
$\Pi_n$ along $(\pi'_n, \pi_{1, n}, q_n)$. -/
theorem map_piInf_prefix_obs1_param (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [IsFiniteMeasure Q] [IsMarkovKernel R] (n : ℕ) :
    (piInf Q R).map (fun z ↦ (projSamplePrefixInf n z, z.2.1.1, z.2.2)) =
      (piFin Q R n).map (fun z ↦ (z.1, z.2.1.1, z.2.2)) := by
  rw [← map_piInf_prefix_obs_param Q R n, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- Second identity of Proposition 1: pushing forward $\Pi_{\mathbb{N}}$ along
$(\pi'_{(n), \mathbb{N}}, \pi_{1, \mathbb{N}})$ equals the pushforward of $\Pi_n$ along
$(\pi'_n, \pi_{1, n})$. -/
theorem map_piInf_prefix_obs1 (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [IsFiniteMeasure Q] [IsMarkovKernel R] (n : ℕ) :
    (piInf Q R).map (fun z ↦ (projSamplePrefixInf n z, z.2.1.1)) =
      (piFin Q R n).map (fun z ↦ (z.1, z.2.1.1)) := by
  rw [← map_piInf_prefix_obs_param Q R n, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- Third identity of Proposition 1 (finite sample): $\Pi_n^{q_n} = Q$. -/
theorem map_piFin_param (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [SFinite Q] [IsMarkovKernel R]
    (n : ℕ) : (piFin Q R n).map projParamFin = Q := by
  ext T hT
  have hpre : (projParamFin : (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → Θ) ⁻¹' T =
      Set.univ ×ˢ (Set.univ ×ˢ T) := by ext z; simp [projParamFin]
  rw [Measure.map_apply measurable_projParamFin hT, hpre,
    piFin_apply_prod Q R n MeasurableSet.univ MeasurableSet.univ hT]
  simp only [measure_univ, mul_one]
  exact setLIntegral_one T

/-- Third identity of Proposition 1 (infinite sample): $\Pi_{\mathbb{N}}^{q_{\mathbb{N}}} = Q$. -/
theorem map_piInf_param (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [SFinite Q] [IsMarkovKernel R] :
    (piInf Q R).map projParamInf = Q := by
  ext T hT
  have hpre : (projParamInf : (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → Θ) ⁻¹' T =
      Set.univ ×ˢ (Set.univ ×ˢ T) := by ext z; simp [projParamInf]
  rw [Measure.map_apply measurable_projParamInf hT, hpre,
    piInf_apply_prod Q R MeasurableSet.univ MeasurableSet.univ hT]
  simp only [measure_univ, mul_one]
  exact setLIntegral_one T

/-- Fourth identity of Proposition 1 (finite sample): $\Pi_n^{(q_n, \pi'_n)} = \Pi_{12, n}$. -/
theorem map_piFin_sample_param (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [IsFiniteMeasure Q] [IsMarkovKernel R] (n : ℕ) :
    (piFin Q R n).map (fun z ↦ (z.2.2, z.1)) = jointSampleFin Q R n := by
  refine Measure.ext_prod fun {T} {A'} hT hA' ↦ ?_
  let ψ : (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → Θ × (Fin n → Ω₁ × Ω₂) := fun z ↦ (z.2.2, z.1)
  have hψ : Measurable ψ := by fun_prop
  have hpre : ψ ⁻¹' (T ×ˢ A') = A' ×ˢ (Set.univ ×ˢ T) := by
    ext z; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and, ψ]; tauto
  rw [Measure.map_apply hψ (hT.prod hA'), hpre,
    piFin_apply_prod Q R n hA' MeasurableSet.univ hT, jointSampleFin_apply_prod Q R n hT hA']
  simp

/-- Fourth identity of Proposition 1 (infinite sample):
$\Pi_{\mathbb{N}}^{(q_{\mathbb{N}}, \pi'_{\mathbb{N}})} = \Pi_{12, \mathbb{N}}$. -/
theorem map_piInf_sample_param (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [IsFiniteMeasure Q] [IsMarkovKernel R] :
    (piInf Q R).map (fun z ↦ (z.2.2, z.1)) = jointSampleInf Q R := by
  refine Measure.ext_prod fun {T} {A'} hT hA' ↦ ?_
  let ψ : (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → Θ × (ℕ → Ω₁ × Ω₂) := fun z ↦ (z.2.2, z.1)
  have hψ : Measurable ψ := by fun_prop
  have hpre : ψ ⁻¹' (T ×ˢ A') = A' ×ˢ (Set.univ ×ˢ T) := by
    ext z; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and, ψ]; tauto
  rw [Measure.map_apply hψ (hT.prod hA'), hpre,
    piInf_apply_prod Q R hA' MeasurableSet.univ hT, jointSampleInf_apply_prod Q R hT hA']
  simp

/-- Fifth identity of Proposition 1 (finite sample): $\Pi_n^{\pi'_n} = \beta_{12, n, Q}^*$. -/
theorem map_piFin_sample (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [IsFiniteMeasure Q] [IsMarkovKernel R] (n : ℕ) :
    (piFin Q R n).map projSampleFin = priorPredFin Q R n := by
  have hcomp : (projSampleFin : (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → Fin n → Ω₁ × Ω₂) =
      Prod.snd ∘ fun z ↦ (z.2.2, z.1) := rfl
  rw [hcomp, ← Measure.map_map measurable_snd (by fun_prop), map_piFin_sample_param Q R n]
  change (jointSampleFin Q R n).snd = priorPredFin Q R n
  rw [jointSampleFin_def, Measure.snd_compProd, priorPredFin_def]

/-- Fifth identity of Proposition 1 (infinite sample):
$\Pi_{\mathbb{N}}^{\pi'_{\mathbb{N}}} = \beta_{12, \mathbb{N}, Q}^*$. -/
theorem map_piInf_sample (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [IsFiniteMeasure Q] [IsMarkovKernel R] :
    (piInf Q R).map projSampleInf = priorPredInf Q R := by
  have hcomp : (projSampleInf : (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → ℕ → Ω₁ × Ω₂) =
      Prod.snd ∘ fun z ↦ (z.2.2, z.1) := rfl
  rw [hcomp, ← Measure.map_map measurable_snd (by fun_prop), map_piInf_sample_param Q R]
  change (jointSampleInf Q R).snd = priorPredInf Q R
  rw [jointSampleInf_def, Measure.snd_compProd, priorPredInf_def]

/-- Sixth identity of Proposition 1 (finite sample): $\Pi_n^{(q_n, \pi_n)} = Q \otimes R$. -/
theorem map_piFin_obs_param (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [IsFiniteMeasure Q] [IsMarkovKernel R] (n : ℕ) :
    (piFin Q R n).map (fun z ↦ (z.2.2, z.2.1)) = Q ⊗ₘ R := by
  refine Measure.ext_prod fun {T} {A} hT hA ↦ ?_
  let ψ : (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → Θ × (Ω₁ × Ω₂) := fun z ↦ (z.2.2, z.2.1)
  have hψ : Measurable ψ := by fun_prop
  have hpre : ψ ⁻¹' (T ×ˢ A) = Set.univ ×ˢ (A ×ˢ T) := by
    ext z; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and, ψ]; tauto
  rw [Measure.map_apply hψ (hT.prod hA), hpre,
    piFin_apply_prod Q R n MeasurableSet.univ hA hT, Measure.compProd_apply_prod hT hA]
  simp

/-- Sixth identity of Proposition 1 (infinite sample):
$\Pi_{\mathbb{N}}^{(q_{\mathbb{N}}, \pi_{\mathbb{N}})} = Q \otimes R$. -/
theorem map_piInf_obs_param (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [IsFiniteMeasure Q] [IsMarkovKernel R] :
    (piInf Q R).map (fun z ↦ (z.2.2, z.2.1)) = Q ⊗ₘ R := by
  refine Measure.ext_prod fun {T} {A} hT hA ↦ ?_
  let ψ : (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → Θ × (Ω₁ × Ω₂) := fun z ↦ (z.2.2, z.2.1)
  have hψ : Measurable ψ := by fun_prop
  have hpre : ψ ⁻¹' (T ×ˢ A) = Set.univ ×ˢ (A ×ˢ T) := by
    ext z; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and, ψ]; tauto
  rw [Measure.map_apply hψ (hT.prod hA), hpre,
    piInf_apply_prod Q R MeasurableSet.univ hA hT, Measure.compProd_apply_prod hT hA]
  simp

/-- Seventh identity of Proposition 1 (finite sample): $\Pi_n^{\pi_n} = R \circ_m Q$. -/
theorem map_piFin_obs (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [IsFiniteMeasure Q] [IsMarkovKernel R] (n : ℕ) :
    (piFin Q R n).map projObsFin = R ∘ₘ Q := by
  have hcomp : (projObsFin : (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → Ω₁ × Ω₂) =
      Prod.snd ∘ fun z ↦ (z.2.2, z.2.1) := rfl
  rw [hcomp, ← Measure.map_map measurable_snd (by fun_prop), map_piFin_obs_param Q R n]
  exact Measure.snd_compProd Q R

/-- Seventh identity of Proposition 1 (infinite sample):
$\Pi_{\mathbb{N}}^{\pi_{\mathbb{N}}} = R \circ_m Q$. -/
theorem map_piInf_obs (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [IsFiniteMeasure Q] [IsMarkovKernel R] :
    (piInf Q R).map projObsInf = R ∘ₘ Q := by
  have hcomp : (projObsInf : (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → Ω₁ × Ω₂) =
      Prod.snd ∘ fun z ↦ (z.2.2, z.2.1) := rfl
  rw [hcomp, ← Measure.map_map measurable_snd (by fun_prop), map_piInf_obs_param Q R]
  exact Measure.snd_compProd Q R

/-- Marginal `(x, θ)` posterior disintegration on `piFin Q R n`. -/
theorem integral_piFin_obs_param_eq_posterior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel R] (n : ℕ)
    {h : (Ω₁ × Ω₂) × Θ → E} (hhm : StronglyMeasurable h)
    (hh : Integrable (fun z : (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦ h (z.2.1, z.2.2))
      (piFin Q R n)) :
    ∫ z, h (z.2.1, z.2.2) ∂(piFin Q R n) = ∫ x, ∫ θ, h (x, θ) ∂((R†Q) x) ∂(R ∘ₘ Q) := by
  have hmap : (piFin Q R n).map (fun z ↦ (z.2.1, z.2.2)) = (Q ⊗ₘ R).map Prod.swap := by
    have hcomp : (fun z : (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦ (z.2.1, z.2.2)) =
        Prod.swap ∘ fun z ↦ (z.2.2, z.2.1) := rfl
    rw [hcomp, ← Measure.map_map measurable_swap (by fun_prop), map_piFin_obs_param Q R n]
  have hh_swap : Integrable h ((Q ⊗ₘ R).map Prod.swap) := by
    rw [← hmap]; exact (integrable_map_measure hhm.aestronglyMeasurable (by fun_prop)).mpr hh
  have hh_post : Integrable h ((R ∘ₘ Q) ⊗ₘ (R†Q)) := by rwa [compProd_posterior_eq_map_swap]
  rw [← Measure.integral_compProd hh_post, compProd_posterior_eq_map_swap, ← hmap,
    integral_map (by fun_prop) hhm.aestronglyMeasurable]

/-- Marginal `(x, θ)` posterior disintegration on `piInf Q R`. -/
theorem integral_piInf_obs_param_eq_posterior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel R]
    {h : (Ω₁ × Ω₂) × Θ → E} (hhm : StronglyMeasurable h)
    (hh : Integrable (fun z : (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦ h (z.2.1, z.2.2)) (piInf Q R)) :
    ∫ z, h (z.2.1, z.2.2) ∂(piInf Q R) = ∫ x, ∫ θ, h (x, θ) ∂((R†Q) x) ∂(R ∘ₘ Q) := by
  have hmap : (piInf Q R).map (fun z ↦ (z.2.1, z.2.2)) = (Q ⊗ₘ R).map Prod.swap := by
    have hcomp : (fun z : (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦ (z.2.1, z.2.2)) =
        Prod.swap ∘ fun z ↦ (z.2.2, z.2.1) := rfl
    rw [hcomp, ← Measure.map_map measurable_swap (by fun_prop), map_piInf_obs_param Q R]
  have hh_swap : Integrable h ((Q ⊗ₘ R).map Prod.swap) := by
    rw [← hmap]; exact (integrable_map_measure hhm.aestronglyMeasurable (by fun_prop)).mpr hh
  have hh_post : Integrable h ((R ∘ₘ Q) ⊗ₘ (R†Q)) := by rwa [compProd_posterior_eq_map_swap]
  rw [← Measure.integral_compProd hh_post, compProd_posterior_eq_map_swap, ← hmap,
    integral_map (by fun_prop) hhm.aestronglyMeasurable]

private lemma integral_posterior_eq_posteriorOne {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel R]
    {h : (Ω₁ × Ω₂) × Θ → E} (hhm : StronglyMeasurable h) :
    ∫ x, ∫ θ, h (x, θ) ∂((R†Q) x) ∂(R ∘ₘ Q) =
      ∫ x', ∫ θ, h (x' 0, θ) ∂(posteriorFin Q R 1 x') ∂(priorPredFin Q R 1) := by
  let e : (Fin 1 → Ω₁ × Ω₂) ≃ᵐ Ω₁ × Ω₂ := MeasurableEquiv.funUnique (Fin 1) (Ω₁ × Ω₂)
  have hae : (fun x : Ω₁ × Ω₂ ↦ ∫ θ, h (x, θ) ∂((R†Q) x)) =ᵐ[R ∘ₘ Q]
      fun x ↦ ∫ θ, h (x, θ) ∂(posteriorFin Q R 1 (e.symm x)) :=
    (posteriorFin_one_ae_eq_posterior Q R).symm.mono fun x hx ↦ by dsimp only; rw [hx]; rfl
  rw [integral_congr_ae hae, priorPredFin_one_eq_map Q R]
  have hmeas_arg : Measurable (fun p : (Fin 1 → Ω₁ × Ω₂) × Θ ↦ (p.1 0, p.2)) :=
    ((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd
  have hsm_arg : StronglyMeasurable (fun p : (Fin 1 → Ω₁ × Ω₂) × Θ ↦ h (p.1 0, p.2)) :=
    hhm.comp_measurable hmeas_arg
  have hsm : StronglyMeasurable
      (fun x' : Fin 1 → Ω₁ × Ω₂ ↦ ∫ θ, h (x' 0, θ) ∂(posteriorFin Q R 1 x')) :=
    hsm_arg.integral_kernel_prod_right' (κ := posteriorFin Q R 1)
  rw [integral_map e.symm.measurable.aemeasurable hsm.aestronglyMeasurable]
  rfl

/-- Marginal `(x, θ)` posterior disintegration on `piFin Q R n` via $R^*_{1, x'}$ and
$\beta^*_{12, 1, Q}$. -/
theorem integral_piFin_obs_param_eq_posteriorOne {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel R] (n : ℕ)
    {h : (Ω₁ × Ω₂) × Θ → E} (hhm : StronglyMeasurable h)
    (hh : Integrable (fun z : (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦ h (z.2.1, z.2.2))
      (piFin Q R n)) :
    ∫ z, h (z.2.1, z.2.2) ∂(piFin Q R n) =
      ∫ x', ∫ θ, h (x' 0, θ) ∂(posteriorFin Q R 1 x') ∂(priorPredFin Q R 1) :=
  (integral_piFin_obs_param_eq_posterior Q R n hhm hh).trans
    (integral_posterior_eq_posteriorOne Q R hhm)

/-- Marginal `(x, θ)` posterior disintegration on `piInf Q R` via $R^*_{1, x'}$ and
$\beta^*_{12, 1, Q}$. -/
theorem integral_piInf_obs_param_eq_posteriorOne {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂))
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel R]
    {h : (Ω₁ × Ω₂) × Θ → E} (hhm : StronglyMeasurable h)
    (hh : Integrable (fun z : (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦ h (z.2.1, z.2.2)) (piInf Q R)) :
    ∫ z, h (z.2.1, z.2.2) ∂(piInf Q R) =
      ∫ x', ∫ θ, h (x' 0, θ) ∂(posteriorFin Q R 1 x') ∂(priorPredFin Q R 1) :=
  (integral_piInf_obs_param_eq_posterior Q R hhm hh).trans
    (integral_posterior_eq_posteriorOne Q R hhm)

/-- Eighth identity of Proposition 1 (finite sample):
$\Pi_n^{\pi'_n \mid q_n = \theta} = R_\theta^n$ for $Q$-almost every $\theta$. -/
theorem condDistrib_piFin_sample_given_param
    [StandardBorelSpace Ω₁] [StandardBorelSpace Ω₂] [Nonempty Ω₁] [Nonempty Ω₂]
    (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [IsFiniteMeasure Q] [IsMarkovKernel R] (n : ℕ) :
    condDistrib projSampleFin projParamFin (piFin Q R n) =ᵐ[Q] sampleKernelFin R n := by
  have h : (piFin Q R n).map (fun z ↦ (projParamFin z, projSampleFin z)) =
      ((piFin Q R n).map projParamFin) ⊗ₘ sampleKernelFin R n := by
    rw [map_piFin_param Q R n]; exact map_piFin_sample_param Q R n
  have hcd := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
    measurable_projParamFin measurable_projSampleFin h
  rwa [map_piFin_param Q R n] at hcd

/-- Eighth identity of Proposition 1 (infinite sample):
$\Pi_{\mathbb{N}}^{\pi'_{\mathbb{N}} \mid q_{\mathbb{N}} = \theta} = R_\theta^{\mathbb{N}}$
for $Q$-almost every $\theta$. -/
theorem condDistrib_piInf_sample_given_param
    [StandardBorelSpace Ω₁] [StandardBorelSpace Ω₂] [Nonempty Ω₁] [Nonempty Ω₂]
    (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [IsFiniteMeasure Q] [IsMarkovKernel R] :
    condDistrib projSampleInf projParamInf (piInf Q R) =ᵐ[Q] sampleKernelInf R := by
  have h : (piInf Q R).map (fun z ↦ (projParamInf z, projSampleInf z)) =
      ((piInf Q R).map projParamInf) ⊗ₘ sampleKernelInf R := by
    rw [map_piInf_param Q R]; exact map_piInf_sample_param Q R
  have hcd := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
    measurable_projParamInf measurable_projSampleInf h
  rwa [map_piInf_param Q R] at hcd

/-- Ninth identity of Proposition 1 (finite sample):
$\Pi_n^{\pi_n \mid q_n = \theta} = R_\theta$ for $Q$-almost every $\theta$. -/
theorem condDistrib_piFin_obs_given_param
    [StandardBorelSpace Ω₁] [StandardBorelSpace Ω₂] [Nonempty Ω₁] [Nonempty Ω₂]
    (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [IsFiniteMeasure Q] [IsMarkovKernel R] (n : ℕ) :
    condDistrib projObsFin projParamFin (piFin Q R n) =ᵐ[Q] R := by
  have h : (piFin Q R n).map (fun z ↦ (projParamFin z, projObsFin z)) =
      ((piFin Q R n).map projParamFin) ⊗ₘ R := by
    rw [map_piFin_param Q R n]; exact map_piFin_obs_param Q R n
  have hcd := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
    measurable_projParamFin measurable_projObsFin h
  rwa [map_piFin_param Q R n] at hcd

/-- Ninth identity of Proposition 1 (infinite sample):
$\Pi_{\mathbb{N}}^{\pi_{\mathbb{N}} \mid q_{\mathbb{N}} = \theta} = R_\theta$ for
$Q$-almost every $\theta$. -/
theorem condDistrib_piInf_obs_given_param
    [StandardBorelSpace Ω₁] [StandardBorelSpace Ω₂] [Nonempty Ω₁] [Nonempty Ω₂]
    (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [IsFiniteMeasure Q] [IsMarkovKernel R] :
    condDistrib projObsInf projParamInf (piInf Q R) =ᵐ[Q] R := by
  have h : (piInf Q R).map (fun z ↦ (projParamInf z, projObsInf z)) =
      ((piInf Q R).map projParamInf) ⊗ₘ R := by
    rw [map_piInf_param Q R]; exact map_piInf_obs_param Q R
  have hcd := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
    measurable_projParamInf measurable_projObsInf h
  rwa [map_piInf_param Q R] at hcd

/-- Tenth identity of Proposition 1 (finite sample):
$\Pi_n^{q_n \mid \pi'_n = x'} = R_{n, x'}^*$ for $\beta_{12, n, Q}^*$-almost every $x'$. -/
theorem condDistrib_piFin_param_given_sample [StandardBorelSpace Θ] [Nonempty Θ]
    (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [IsFiniteMeasure Q] [IsMarkovKernel R] (n : ℕ) :
    condDistrib projParamFin projSampleFin (piFin Q R n) =ᵐ[priorPredFin Q R n]
      posteriorFin Q R n := by
  have h : (piFin Q R n).map (fun z ↦ (projSampleFin z, projParamFin z)) =
      ((piFin Q R n).map projSampleFin) ⊗ₘ posteriorFin Q R n := by
    rw [show (fun z : (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦
        (projSampleFin z, projParamFin z)) = Prod.swap ∘ fun z ↦ (z.2.2, z.1) from rfl,
      ← Measure.map_map measurable_swap (by fun_prop), map_piFin_sample_param Q R n,
      map_piFin_sample Q R n, compProd_posteriorFin_eq_map_swap]
  have hcd := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
    measurable_projSampleFin measurable_projParamFin h
  rwa [map_piFin_sample Q R n] at hcd

/-- Tenth identity of Proposition 1 (infinite sample):
$\Pi_{\mathbb{N}}^{q_{\mathbb{N}} \mid \pi'_{\mathbb{N}} = x'} = R_{\mathbb{N}, x'}^*$
for $\beta_{12, \mathbb{N}, Q}^*$-almost every $x'$. -/
theorem condDistrib_piInf_param_given_sample [StandardBorelSpace Θ] [Nonempty Θ]
    (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [IsFiniteMeasure Q] [IsMarkovKernel R] :
    condDistrib projParamInf projSampleInf (piInf Q R) =ᵐ[priorPredInf Q R]
      posteriorInf Q R := by
  have h : (piInf Q R).map (fun z ↦ (projSampleInf z, projParamInf z)) =
      ((piInf Q R).map projSampleInf) ⊗ₘ posteriorInf Q R := by
    rw [show (fun z : (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦
        (projSampleInf z, projParamInf z)) = Prod.swap ∘ fun z ↦ (z.2.2, z.1) from rfl,
      ← Measure.map_map measurable_swap (by fun_prop), map_piInf_sample_param Q R,
      map_piInf_sample Q R, compProd_posteriorInf_eq_map_swap]
  have hcd := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
    measurable_projSampleInf measurable_projParamInf h
  rwa [map_piInf_sample Q R] at hcd

/-- Eleventh identity of Proposition 1 (finite sample):
$\Pi_n^{q_n \mid \pi_n = x} = (R^\dagger Q)(x)$ for $(R \circ_m Q)$-almost every $x$. -/
theorem condDistrib_piFin_param_given_obs [StandardBorelSpace Θ] [Nonempty Θ]
    (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [IsFiniteMeasure Q] [IsMarkovKernel R] (n : ℕ) :
    condDistrib projParamFin projObsFin (piFin Q R n) =ᵐ[R ∘ₘ Q] R†Q := by
  have h : (piFin Q R n).map (fun z ↦ (projObsFin z, projParamFin z)) =
      ((piFin Q R n).map projObsFin) ⊗ₘ (R†Q) := by
    rw [show (fun z : (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦
        (projObsFin z, projParamFin z)) = Prod.swap ∘ fun z ↦ (z.2.2, z.2.1) from rfl,
      ← Measure.map_map measurable_swap (by fun_prop), map_piFin_obs_param Q R n,
      map_piFin_obs Q R n, compProd_posterior_eq_map_swap]
  have hcd := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
    measurable_projObsFin measurable_projParamFin h
  rwa [map_piFin_obs Q R n] at hcd

/-- Eleventh identity of Proposition 1 (infinite sample):
$\Pi_{\mathbb{N}}^{q_{\mathbb{N}} \mid \pi_{\mathbb{N}} = x} = (R^\dagger Q)(x)$ for
$(R \circ_m Q)$-almost every $x$. -/
theorem condDistrib_piInf_param_given_obs [StandardBorelSpace Θ] [Nonempty Θ]
    (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [IsFiniteMeasure Q] [IsMarkovKernel R] :
    condDistrib projParamInf projObsInf (piInf Q R) =ᵐ[R ∘ₘ Q] R†Q := by
  have h : (piInf Q R).map (fun z ↦ (projObsInf z, projParamInf z)) =
      ((piInf Q R).map projObsInf) ⊗ₘ (R†Q) := by
    rw [show (fun z : (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦
        (projObsInf z, projParamInf z)) = Prod.swap ∘ fun z ↦ (z.2.2, z.2.1) from rfl,
      ← Measure.map_map measurable_swap (by fun_prop), map_piInf_obs_param Q R,
      map_piInf_obs Q R, compProd_posterior_eq_map_swap]
  have hcd := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
    measurable_projObsInf measurable_projParamInf h
  rwa [map_piInf_obs Q R] at hcd

/-- Eleventh identity of Proposition 1 expressed via the $1$-sample posterior $R^*_{1, x}$
(finite sample). -/
theorem condDistrib_piFin_param_given_obs_eq_posteriorOne [StandardBorelSpace Θ] [Nonempty Θ]
    (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [IsFiniteMeasure Q] [IsMarkovKernel R] (n : ℕ) :
    condDistrib projParamFin projObsFin (piFin Q R n) =ᵐ[R ∘ₘ Q]
      fun x ↦ posteriorFin Q R 1 (fun _ ↦ x) :=
  (condDistrib_piFin_param_given_obs Q R n).trans (posteriorFin_one_ae_eq_posterior Q R).symm

/-- Eleventh identity of Proposition 1 expressed via the $1$-sample posterior $R^*_{1, x}$
(infinite sample). -/
theorem condDistrib_piInf_param_given_obs_eq_posteriorOne [StandardBorelSpace Θ] [Nonempty Θ]
    (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [IsFiniteMeasure Q] [IsMarkovKernel R] :
    condDistrib projParamInf projObsInf (piInf Q R) =ᵐ[R ∘ₘ Q]
      fun x ↦ posteriorFin Q R 1 (fun _ ↦ x) :=
  (condDistrib_piInf_param_given_obs Q R).trans (posteriorFin_one_ae_eq_posterior Q R).symm

end Proposition1

end Papers.arxiv_2207_09573
