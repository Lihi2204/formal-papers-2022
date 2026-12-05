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
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.Posterior
public import Papers.arxiv_2207_09573.Appendix

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Martingale.Convergence

/-!
# Section 3: Consistency of the Bayes Estimator of a Regression Curve

Formalization of Section 3 (`\section{Consistency of the Bayes estimator of the regression curve}`)
of Agustin G. Nogales, *Consistency of the Bayes Estimator of a Regression Curve*
(`arXiv:2207.09573`), built on Mathlib's `MeasureTheory.Measure` and `ProbabilityTheory.Kernel`
carriers and `PaperLib.Statistics.Bayesian.DoobConsistency` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2207_09573.regCurve`, `Papers.arxiv_2207_09573.jointParamCondKernel`,
  `Papers.arxiv_2207_09573.jointParamRegCurve`, `Papers.arxiv_2207_09573.bayesRegEstFin`,
  `Papers.arxiv_2207_09573.bayesRegEstInf`: sampling regression curve $r_\theta(x_1)$, jointly
  measurable version, and finite- and infinite-sample Bayes regression estimators $m_n^*$,
  $m_{\mathbb{N}}^*$.
* `Papers.arxiv_2207_09573.regExpFin`, `Papers.arxiv_2207_09573.regExpInf`,
  `Papers.arxiv_2207_09573.regPrefixSigma`, `Papers.arxiv_2207_09573.regPrefixFiltration`,
  `Papers.arxiv_2207_09573.regInfSigma`,
  `Papers.arxiv_2207_09573.iSup_regPrefixFiltration_eq_regInfSigma`: joint experiment measures
  $\Pi_n$, $\Pi_{\mathbb{N}}$ and prefix filtrations $\mathcal{A}'_{(n)}$.
* `Papers.arxiv_2207_09573.regExpFin_disintegration_eq`,
  `Papers.arxiv_2207_09573.bayesRegEstFin_ae_eq_condExp`,
  `Papers.arxiv_2207_09573.bayesRegEstInf_ae_eq_condExp`: Equation (14) disintegration and
  Lemma 1(i)–(ii) conditional expectation identities.
* `Papers.arxiv_2207_09573.tendsto_ae_bayesRegEstFin_bayesRegEstInf`,
  `Papers.arxiv_2207_09573.tendsto_eLpNorm_one_bayesRegEstFin_bayesRegEstInf`,
  `Papers.arxiv_2207_09573.tendsto_integral_abs_bayesRegEstFin_bayesRegEstInf`: Equations
  (15)–(16) Lévy upward almost-sure and $L^1(\Pi_{\mathbb{N}})$ convergence.
* `Papers.arxiv_2207_09573.bayesRegEstFin_bayes_optimality`,
  `Papers.arxiv_2207_09573.lintegral_sq_sub_bayesRegEstFin_le`,
  `Papers.arxiv_2207_09573.bayesRegEstFin_strong_consistency`,
  `Papers.arxiv_2207_09573.tendsto_bayesRisk_bayesRegEstFin`: Theorem 1(i)–(iii) Bayes
  optimality, strong consistency, and $L^1$/$L^2$ Bayes risk convergence.

## Source correspondence

From `main.tex`, Section 3 (lines 184–332):

* Estimators (lines 188–212): `regCurve`, `jointParamRegCurve`, `bayesRegEstFin`,
  `bayesRegEstInf`, `bayesRegEstFin_ae_eq_postPred_regCurve`,
  `bayesRegEstInf_ae_eq_postPred_regCurve`.
* Lemma 1 & Eq. (14) (lines 219–245): `regExpFin_disintegration_eq`,
  `bayesRegEstFin_ae_eq_condExp`, `bayesRegEstInf_ae_eq_condExp`.
* Eqs. (15)–(16) (lines 248–264): `regPrefixFiltration`,
  `iSup_regPrefixFiltration_eq_regInfSigma`, `tendsto_ae_bayesRegEstFin_bayesRegEstInf`,
  `tendsto_eLpNorm_one_bayesRegEstFin_bayesRegEstInf`,
  `tendsto_integral_abs_bayesRegEstFin_bayesRegEstInf`.
* Theorem 1(i)–(iii) (lines 316–332): `bayesRegEstFin_bayes_optimality`,
  `lintegral_sq_sub_bayesRegEstFin_le`, `bayesRegEstFin_strong_consistency`,
  `tendsto_bayesRisk_bayesRegEstFin`.

## Formalization notes

* In Section 3 (lines 275–282), the intermediate claim that
  $\lim_n E_{(R_{n, x'_{(n)}}^*)^R}(p_2 \mid p_1 = x_1) = E_\theta(X_2 \mid X_1 = x_1)$ holds
  $R_\theta^{\mathbb{N}}$-almost surely for every fixed $x_1 \in \Omega_1$ and $Q$-almost every
  $\theta$ can fail on a $Q$-atom when $x_1$ has zero $R_\theta^{p_1}$-mass; it holds
  $R_\theta^{\mathbb{N}}$-almost surely for $(Q \otimes R^{p_1})$-almost every $(\theta, x_1)$ and
  $\Pi_{\mathbb{N}}$-almost surely (`bayesRegEstFin_strong_consistency`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2207_09573

/-! ### Regression Curves, Bayes Regression Estimators, and Joint Experiment Measures -/

section RegressionDefs

variable {Θ Ω₁ : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω₁]

/-- The sampling regression curve
$r_\theta(x_1) = \int x_2\,\mathrm{d}R_\theta^{p_2 \mid p_1 = x_1}(x_2)$
of $p_2$ given $p_1 = x_1$ under sampling kernel $R$. -/
noncomputable def regCurve (R : Kernel Θ (Ω₁ × ℝ)) [IsMarkovKernel R] (θ : Θ) (x₁ : Ω₁) : ℝ :=
  ∫ x₂ : ℝ, x₂ ∂(condDistrib Prod.snd Prod.fst (R θ) x₁)

/-- Unfolding equation for `regCurve`. -/
theorem regCurve_def (R : Kernel Θ (Ω₁ × ℝ)) [IsMarkovKernel R] :
    regCurve R = fun θ x₁ ↦ ∫ x₂ : ℝ, x₂ ∂(condDistrib Prod.snd Prod.fst (R θ) x₁) := rfl

/-- Evaluation of `regCurve` at `(θ, x₁)`. -/
@[simp, grind =]
theorem regCurve_apply (R : Kernel Θ (Ω₁ × ℝ)) [IsMarkovKernel R] (θ : Θ) (x₁ : Ω₁) :
    regCurve R θ x₁ = ∫ x₂ : ℝ, x₂ ∂(condDistrib Prod.snd Prod.fst (R θ) x₁) := rfl

/-- Joint regular conditional distribution of $X_2$ given $(\theta, X_1)$ under $Q \otimes R$. -/
noncomputable def jointParamCondKernel (Q : Measure Θ) [IsFiniteMeasure Q]
    (R : Kernel Θ (Ω₁ × ℝ)) [IsMarkovKernel R] :
    Kernel (Θ × Ω₁) ℝ :=
  condDistrib (fun p : Θ × (Ω₁ × ℝ) ↦ p.2.2) (fun p ↦ (p.1, p.2.1)) (Q ⊗ₘ R)

instance instIsMarkovKernelJointParamCondKernel (Q : Measure Θ) [IsFiniteMeasure Q]
    (R : Kernel Θ (Ω₁ × ℝ)) [IsMarkovKernel R] :
    IsMarkovKernel (jointParamCondKernel Q R) := by
  rw [jointParamCondKernel]; infer_instance

/-- Jointly measurable version of the sampling regression curve $r_\theta(x_1)$ induced by
`jointParamCondKernel Q R`. -/
noncomputable def jointParamRegCurve (Q : Measure Θ) [IsFiniteMeasure Q]
    (R : Kernel Θ (Ω₁ × ℝ)) [IsMarkovKernel R]
    (θ : Θ) (x₁ : Ω₁) : ℝ :=
  ∫ x₂ : ℝ, x₂ ∂(jointParamCondKernel Q R (θ, x₁))

private lemma measurable_jointParamRegCurve (Q : Measure Θ) [IsFiniteMeasure Q]
    (R : Kernel Θ (Ω₁ × ℝ)) [IsMarkovKernel R] :
    Measurable (Function.uncurry (jointParamRegCurve Q R)) :=
  measurable_snd.stronglyMeasurable.integral_kernel_prod_right'.measurable

/-- Joint measure of sample and future observation `(a, x)` on `α × (Ω₁ × ℝ)` induced by
prior `Q`, sample kernel `K : Kernel Θ α`, and observation kernel `R`. -/
noncomputable def postPredJointGen {α : Type*} [MeasurableSpace α]
    (Q : Measure Θ) (K : Kernel Θ α) (R : Kernel Θ (Ω₁ × ℝ))
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel K] :
    Measure (α × (Ω₁ × ℝ)) :=
  (K ∘ₘ Q) ⊗ₘ (R ∘ₖ (K†Q))

instance instIsFiniteMeasurePostPredJointGen {α : Type*} [MeasurableSpace α]
    (Q : Measure Θ) (K : Kernel Θ α) (R : Kernel Θ (Ω₁ × ℝ))
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel K] [IsMarkovKernel R] :
    IsFiniteMeasure (postPredJointGen Q K R) := by
  rw [postPredJointGen]; infer_instance

/-- Regular conditional distribution of $p_2$ given $(a, p_1)$ under `postPredJointGen Q K R`. -/
noncomputable def postPredCondKernelGen {α : Type*} [MeasurableSpace α]
    (Q : Measure Θ) (K : Kernel Θ α) (R : Kernel Θ (Ω₁ × ℝ))
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel K] [IsMarkovKernel R] :
    Kernel (α × Ω₁) ℝ :=
  condDistrib (fun p : α × (Ω₁ × ℝ) ↦ p.2.2) (fun p ↦ (p.1, p.2.1)) (postPredJointGen Q K R)

private instance instIsMarkovKernelPostPredCondKernelGen {α : Type*} [MeasurableSpace α]
    (Q : Measure Θ) (K : Kernel Θ α) (R : Kernel Θ (Ω₁ × ℝ))
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel K] [IsMarkovKernel R] :
    IsMarkovKernel (postPredCondKernelGen Q K R) := by
  rw [postPredCondKernelGen]; infer_instance

/-- Posterior predictive regression estimator given sample `a : α` and covariate `x₁ : Ω₁`. -/
noncomputable def bayesRegEstGen {α : Type*} [MeasurableSpace α]
    (Q : Measure Θ) (K : Kernel Θ α) (R : Kernel Θ (Ω₁ × ℝ))
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel K] [IsMarkovKernel R]
    (a : α) (x₁ : Ω₁) : ℝ :=
  ∫ x₂ : ℝ, x₂ ∂(postPredCondKernelGen Q K R (a, x₁))

private lemma measurable_bayesRegEstGen {α : Type*} [MeasurableSpace α]
    (Q : Measure Θ) (K : Kernel Θ α) (R : Kernel Θ (Ω₁ × ℝ))
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel K] [IsMarkovKernel R] :
    Measurable (Function.uncurry (bayesRegEstGen Q K R)) :=
  measurable_snd.stronglyMeasurable.integral_kernel_prod_right'.measurable

/-- Finite-sample Bayes regression estimator
$m_n^*(x', x_1) = \int x_2\,\mathrm{d}((R_{n, x'}^*)^R)^{p_2 \mid p_1 = x_1}(x_2)$. -/
noncomputable def bayesRegEstFin (Q : Measure Θ) (R : Kernel Θ (Ω₁ × ℝ))
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel R]
    (n : ℕ) (x' : Fin n → Ω₁ × ℝ) (x₁ : Ω₁) : ℝ :=
  bayesRegEstGen Q (Kernel.finSample R n) R x' x₁

/-- Infinite-sample limit regression estimator
$m_{\mathbb{N}}^*(x', x_1) =
\int x_2\,\mathrm{d}((R_{\mathbb{N}, x'}^*)^R)^{p_2 \mid p_1 = x_1}(x_2)$. -/
noncomputable def bayesRegEstInf (Q : Measure Θ) (R : Kernel Θ (Ω₁ × ℝ))
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel R]
    (x' : ℕ → Ω₁ × ℝ) (x₁ : Ω₁) : ℝ :=
  bayesRegEstGen Q (Kernel.iidSample R) R x' x₁

private lemma measurable_bayesRegEstFin (Q : Measure Θ) (R : Kernel Θ (Ω₁ × ℝ))
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel R] (n : ℕ) :
    Measurable (Function.uncurry (bayesRegEstFin Q R n)) :=
  measurable_bayesRegEstGen Q (Kernel.finSample R n) R

private lemma measurable_bayesRegEstInf (Q : Measure Θ) (R : Kernel Θ (Ω₁ × ℝ))
    [StandardBorelSpace Θ] [Nonempty Θ] [IsFiniteMeasure Q] [IsMarkovKernel R] :
    Measurable (Function.uncurry (bayesRegEstInf Q R)) :=
  measurable_bayesRegEstGen Q (Kernel.iidSample R) R

/-- Finite-horizon joint experiment probability measure $\Pi_n$ on
`((Fin n → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ`. -/
noncomputable def regExpFin (Q : Measure Θ) (R : Kernel Θ (Ω₁ × ℝ)) [IsMarkovKernel R] (n : ℕ) :
    Measure (((Fin n → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ) :=
  bayesJoint Q (Kernel.finSample R n ×ₖ R)

/-- Unfolding equation for `regExpFin`. -/
theorem regExpFin_def (Q : Measure Θ) (R : Kernel Θ (Ω₁ × ℝ)) [IsMarkovKernel R] (n : ℕ) :
    regExpFin Q R n = bayesJoint Q (Kernel.finSample R n ×ₖ R) := rfl

instance instIsProbabilityMeasureRegExpFin (Q : Measure Θ) (R : Kernel Θ (Ω₁ × ℝ))
    [IsProbabilityMeasure Q] [IsMarkovKernel R] (n : ℕ) :
    IsProbabilityMeasure (regExpFin Q R n) := by
  rw [regExpFin_def]; infer_instance

/-- Infinite-horizon joint experiment probability measure $\Pi_{\mathbb{N}}$ on
`((ℕ → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ`. -/
noncomputable def regExpInf (Q : Measure Θ) (R : Kernel Θ (Ω₁ × ℝ)) [IsMarkovKernel R] :
    Measure (((ℕ → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ) :=
  bayesJoint Q (Kernel.iidSample R ×ₖ R)

/-- Unfolding equation for `regExpInf`. -/
theorem regExpInf_def (Q : Measure Θ) (R : Kernel Θ (Ω₁ × ℝ)) [IsMarkovKernel R] :
    regExpInf Q R = bayesJoint Q (Kernel.iidSample R ×ₖ R) := rfl

instance instIsProbabilityMeasureRegExpInf (Q : Measure Θ) (R : Kernel Θ (Ω₁ × ℝ))
    [IsProbabilityMeasure Q] [IsMarkovKernel R] :
    IsProbabilityMeasure (regExpInf Q R) := by
  rw [regExpInf_def]; infer_instance

end RegressionDefs

section FiltrationDefs

/-- Sub-$\sigma$-algebra
$\mathcal{A}'_{(n)} = (\pi'_{(n), \mathbb{N}}, \pi_{1, \mathbb{N}})^{-1}((\mathcal{A}_1 \times
  \mathcal{R})^n \times \mathcal{A}_1)$
on the infinite-horizon experiment space. -/
@[instance_reducible]
def regPrefixSigma (Θ Ω₁ : Type*) [MeasurableSpace Ω₁] (n : ℕ) :
    MeasurableSpace (((ℕ → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ) :=
  MeasurableSpace.comap
    (fun z : ((ℕ → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ ↦ (fun i : Fin n ↦ z.1.1 i, z.1.2.1)) inferInstance

/-- Filtration $(\mathcal{A}'_{(n)})_{n \in \mathbb{N}}$ generated by the first $n$ sample pairs
and the future covariate $x_1$. -/
def regPrefixFiltration (Θ Ω₁ : Type*) [MeasurableSpace Θ] [MeasurableSpace Ω₁] :
    Filtration ℕ (inferInstance : MeasurableSpace (((ℕ → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ)) where
  seq := regPrefixSigma Θ Ω₁
  mono' m n hmn := by
    have hcomp :
        (fun z : ((ℕ → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ ↦ (fun i : Fin m ↦ z.1.1 i, z.1.2.1)) =
        (fun q : (Fin n → Ω₁ × ℝ) × Ω₁ ↦ (fun i : Fin m ↦ q.1 (Fin.castLE hmn i), q.2)) ∘
        (fun z : ((ℕ → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ ↦ (fun j : Fin n ↦ z.1.1 j, z.1.2.1)) := rfl
    rw [regPrefixSigma, regPrefixSigma, hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (by fun_prop : Measurable _).comap_le
  le' n := by rw [regPrefixSigma]; exact (by fun_prop : Measurable _).comap_le

/-- Target $\sigma$-algebra
$(\pi'_{\mathbb{N}}, \pi_{1, \mathbb{N}})^{-1}((\mathcal{A}_1 \times \mathcal{R})^{\mathbb{N}}
  \times \mathcal{A}_1)$
on the infinite-horizon experiment space. -/
@[instance_reducible]
def regInfSigma (Θ Ω₁ : Type*) [MeasurableSpace Ω₁] :
    MeasurableSpace (((ℕ → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ) :=
  MeasurableSpace.comap (fun z : ((ℕ → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ ↦ (z.1.1, z.1.2.1)) inferInstance

/-- The supremum $\bigvee_n \mathcal{A}'_{(n)}$ equals `regInfSigma Θ Ω₁`. -/
theorem iSup_regPrefixFiltration_eq_regInfSigma (Θ Ω₁ : Type*)
    [MeasurableSpace Θ] [MeasurableSpace Ω₁] :
    ⨆ n, regPrefixFiltration Θ Ω₁ n = regInfSigma Θ Ω₁ := by
  refine le_antisymm (iSup_le fun n ↦ ?_) ?_
  · have hcomp :
        (fun z : ((ℕ → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ ↦ (fun i : Fin n ↦ z.1.1 i, z.1.2.1)) =
        (fun q : (ℕ → Ω₁ × ℝ) × Ω₁ ↦ (fun i : Fin n ↦ q.1 i, q.2)) ∘
        (fun z : ((ℕ → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ ↦ (z.1.1, z.1.2.1)) := rfl
    change regPrefixSigma Θ Ω₁ n ≤ regInfSigma Θ Ω₁
    rw [regPrefixSigma, regInfSigma, hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (by fun_prop : Measurable _).comap_le
  · change (MeasurableSpace.prod
        (⨆ k : ℕ, (inferInstance : MeasurableSpace (Ω₁ × ℝ)).comap (fun x' : ℕ → Ω₁ × ℝ ↦ x' k))
        (inferInstance : MeasurableSpace Ω₁)).comap
        (fun z : ((ℕ → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ ↦ (z.1.1, z.1.2.1)) ≤
      ⨆ n, regPrefixFiltration Θ Ω₁ n
    rw [MeasurableSpace.prod, MeasurableSpace.comap_sup, MeasurableSpace.comap_iSup,
      MeasurableSpace.comap_iSup]
    refine sup_le (iSup_le fun k ↦ ?_) ?_
    · rw [MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
      have hcomp : (fun x' : ℕ → Ω₁ × ℝ ↦ x' k) ∘ Prod.fst ∘
          (fun z : ((ℕ → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ ↦ (z.1.1, z.1.2.1)) =
          (fun q : (Fin (k + 1) → Ω₁ × ℝ) × Ω₁ ↦ q.1 ⟨k, Nat.lt_succ_self k⟩) ∘
          (fun z : ((ℕ → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ ↦
            (fun i : Fin (k + 1) ↦ z.1.1 i, z.1.2.1)) := rfl
      rw [hcomp, ← MeasurableSpace.comap_comp]
      exact (MeasurableSpace.comap_mono (by fun_prop : Measurable _).comap_le).trans
        (le_iSup (regPrefixFiltration Θ Ω₁) (k + 1))
    · rw [MeasurableSpace.comap_comp]
      have hcomp : Prod.snd ∘ (fun z : ((ℕ → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ ↦ (z.1.1, z.1.2.1)) =
          (Prod.snd : (Fin 0 → Ω₁ × ℝ) × Ω₁ → Ω₁) ∘
          (fun z : ((ℕ → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ ↦ (fun i : Fin 0 ↦ z.1.1 i, z.1.2.1)) := rfl
      rw [hcomp, ← MeasurableSpace.comap_comp]
      exact (MeasurableSpace.comap_mono measurable_snd.comap_le).trans
        (le_iSup (regPrefixFiltration Θ Ω₁) 0)

end FiltrationDefs

section RegressionDefs

variable {Θ Ω₁ : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω₁]

/-! ### Disintegration Bridges on Standard Borel Spaces -/

private lemma exists_countable_piSystem_generateFrom_aux (𝓧 : Type*) [MeasurableSpace 𝓧]
    [MeasurableSpace.CountablyGenerated 𝓧] :
    ∃ B : ℕ → Set 𝓧, (∀ m, MeasurableSet (B m)) ∧ IsPiSystem (Set.range B) ∧
      IsCountablySpanning (Set.range B) ∧
      ‹MeasurableSpace 𝓧› = MeasurableSpace.generateFrom (Set.range B) := by
  classical
  let A : ℕ → Set 𝓧 := MeasurableSpace.natGeneratingSequence 𝓧
  let C : Set (Set 𝓧) := Set.range (fun I : Finset ℕ ↦ ⋂ n ∈ I, A n)
  have hC_univ : Set.univ ∈ C := ⟨∅, by simp⟩
  let _ : Countable C := (Set.countable_range _).to_subtype
  let _ : Nonempty C := ⟨⟨Set.univ, hC_univ⟩⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat C
  let B : ℕ → Set 𝓧 := fun m ↦ (f m).1
  have hB_range : Set.range B = C := Set.Subset.antisymm
    (by rintro _ ⟨m, rfl⟩; exact (f m).2)
    (fun s hs ↦ by obtain ⟨m, hm⟩ := hf ⟨s, hs⟩; exact ⟨m, congrArg Subtype.val hm⟩)
  obtain ⟨m₀, hm₀⟩ := hB_range.symm ▸ hC_univ
  refine ⟨B, ?_, ?_, ⟨fun _ ↦ Set.univ, fun _ ↦ ⟨m₀, hm₀⟩, iUnion_const _⟩, ?_⟩
  · intro m
    rcases hB_range ▸ Set.mem_range_self m with ⟨I, hI⟩
    exact hI ▸ MeasurableSet.biInter (Finset.countable_toSet I) fun n _ ↦
      MeasurableSpace.measurableSet_natGeneratingSequence n
  · rw [hB_range]
    rintro _ ⟨I₁, rfl⟩ _ ⟨I₂, rfl⟩ _
    exact ⟨I₁ ∪ I₂, by ext x; simp [or_imp, forall_and]⟩
  · rw [hB_range]
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · rw [← MeasurableSpace.generateFrom_natGeneratingSequence 𝓧]
      refine MeasurableSpace.generateFrom_mono ?_
      rintro _ ⟨n, rfl⟩
      exact ⟨{n}, by simp [A]⟩
    · rintro _ ⟨I, rfl⟩
      exact MeasurableSet.biInter (Finset.countable_toSet I) fun n _ ↦
        MeasurableSpace.measurableSet_natGeneratingSequence n

private lemma condDistrib_compProd_ae_eq_fiberwise {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [StandardBorelSpace β]
    (μ : Measure α) [IsFiniteMeasure μ] (K : Kernel α (β × ℝ)) [IsMarkovKernel K] :
    ∀ᵐ a ∂μ, condDistrib Prod.snd Prod.fst (K a) =ᵐ[(K a).map Prod.fst]
      (condDistrib (fun p : α × (β × ℝ) ↦ p.2.2) (fun p ↦ (p.1, p.2.1)) (μ ⊗ₘ K)).comap
        (Prod.mk a) measurable_prodMk_left := by
  have : IsMarkovKernel (K.map Prod.fst) := Kernel.IsMarkovKernel.map K measurable_fst
  let ν : Measure (α × (β × ℝ)) := μ ⊗ₘ K
  let κ : Kernel (α × β) ℝ :=
    condDistrib (fun p : α × (β × ℝ) ↦ p.2.2) (fun p ↦ (p.1, p.2.1)) ν
  have hmap_π : ν.map (fun p : α × (β × ℝ) ↦ (p.1, p.2.1)) = μ ⊗ₘ (K.map Prod.fst) := by
    have hcomp : (fun p : α × (β × ℝ) ↦ (p.1, p.2.1)) = Prod.map id Prod.fst := rfl
    rw [hcomp, ← Measure.compProd_map measurable_fst]
  have hdis : (μ ⊗ₘ (K.map Prod.fst)) ⊗ₘ κ =
      ν.map (fun p : α × (β × ℝ) ↦ ((p.1, p.2.1), p.2.2)) := by
    rw [← hmap_π]
    exact compProd_map_condDistrib (μ := ν)
      (by fun_prop : Measurable fun p : α × (β × ℝ) ↦ (p.1, p.2.1)).aemeasurable
      (measurable_snd.comp measurable_snd).aemeasurable
  rcases exists_countable_piSystem_generateFrom_aux β with
    ⟨B₁, hB₁_meas, hB₁_pi, hB₁_span, hB₁_gen⟩
  rcases exists_countable_piSystem_generateFrom_aux ℝ with
    ⟨B₂, hB₂_meas, hB₂_pi, hB₂_span, hB₂_gen⟩
  have h_rect : ∀ m n : ℕ, ∀ᵐ a ∂μ,
      (((K a).map Prod.fst) ⊗ₘ (κ.comap (Prod.mk a) measurable_prodMk_left))
        (B₁ m ×ˢ B₂ n) = K a (B₁ m ×ˢ B₂ n) := by
    intro m n
    have hm1 : Measurable (fun a : α ↦
        (((K a).map Prod.fst) ⊗ₘ (κ.comap (Prod.mk a) measurable_prodMk_left))
          (B₁ m ×ˢ B₂ n)) := by
      simp_rw [Measure.compProd_apply_prod (hB₁_meas m) (hB₂_meas n), Kernel.comap_apply]
      have heq : (fun a : α ↦ ∫⁻ b in B₁ m, κ (a, b) (B₂ n) ∂((K a).map Prod.fst)) =
          fun a ↦ ∫⁻ b, (Set.univ ×ˢ B₁ m).indicator
            (fun p : α × β ↦ κ p (B₂ n)) (a, b) ∂((K.map Prod.fst) a) := by
        ext a
        rw [← lintegral_indicator (hB₁_meas m), Kernel.map_apply _ measurable_fst]
        exact lintegral_congr fun b ↦ by by_cases hb : b ∈ B₁ m <;> simp [hb]
      rw [heq]
      exact Measurable.lintegral_kernel_prod_right
        (f := fun a b ↦ (Set.univ ×ˢ B₁ m).indicator (fun p : α × β ↦ κ p (B₂ n)) (a, b))
        ((κ.measurable_coe (hB₂_meas n)).indicator (MeasurableSet.univ.prod (hB₁_meas m)))
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hm1
      (K.measurable_coe ((hB₁_meas m).prod (hB₂_meas n))) fun A hA _ ↦ ?_
    have h1 : ∫⁻ a in A,
        (((K a).map Prod.fst) ⊗ₘ (κ.comap (Prod.mk a) measurable_prodMk_left))
          (B₁ m ×ˢ B₂ n) ∂μ =
        ((μ ⊗ₘ (K.map Prod.fst)) ⊗ₘ κ) ((A ×ˢ B₁ m) ×ˢ B₂ n) := by
      rw [Measure.compProd_apply_prod (hA.prod (hB₁_meas m)) (hB₂_meas n),
        Measure.setLIntegral_compProd (κ.measurable_coe (hB₂_meas n)) hA (hB₁_meas m)]
      refine setLIntegral_congr_fun hA fun a _ ↦ ?_
      rw [Measure.compProd_apply_prod (hB₁_meas m) (hB₂_meas n),
        Kernel.map_apply _ measurable_fst]
      simp_rw [Kernel.comap_apply]
    have h2 : ((μ ⊗ₘ (K.map Prod.fst)) ⊗ₘ κ) ((A ×ˢ B₁ m) ×ˢ B₂ n) =
        ∫⁻ a in A, K a (B₁ m ×ˢ B₂ n) ∂μ := by
      rw [hdis, Measure.map_apply (by fun_prop) ((hA.prod (hB₁_meas m)).prod (hB₂_meas n))]
      have hpre : (fun p : α × (β × ℝ) ↦ ((p.1, p.2.1), p.2.2)) ⁻¹' ((A ×ˢ B₁ m) ×ˢ B₂ n) =
          A ×ˢ (B₁ m ×ˢ B₂ n) := by ext p; simp [Set.mem_prod, and_assoc]
      rw [hpre, Measure.compProd_apply_prod hA ((hB₁_meas m).prod (hB₂_meas n))]
    rw [h1, h2]
  have hall : ∀ᵐ a ∂μ, ∀ m n : ℕ,
      (((K a).map Prod.fst) ⊗ₘ (κ.comap (Prod.mk a) measurable_prodMk_left))
        (B₁ m ×ˢ B₂ n) = K a (B₁ m ×ˢ B₂ n) :=
    ae_all_iff.2 fun m ↦ ae_all_iff.2 fun n ↦ h_rect m n
  filter_upwards [hall] with a ha
  have hcomp_a : ((K a).map Prod.fst) ⊗ₘ (κ.comap (Prod.mk a) measurable_prodMk_left) = K a := by
    refine MeasureTheory.ext_of_generate_finite
      (image2 (· ×ˢ ·) (Set.range B₁) (Set.range B₂))
      (by rw [hB₁_gen, hB₂_gen]; exact generateFrom_prod_eq hB₁_span hB₂_span)
      (hB₁_pi.prod hB₂_pi) ?_ (by simp [measure_univ])
    rintro _ ⟨_, ⟨m, rfl⟩, _, ⟨n, rfl⟩, rfl⟩
    exact ha m n
  have hcomp_a' : (K a).map (fun x : β × ℝ ↦ (x.1, x.2)) =
      ((K a).map Prod.fst) ⊗ₘ (κ.comap (Prod.mk a) measurable_prodMk_left) := by
    have hid : (fun x : β × ℝ ↦ (x.1, x.2)) = id := rfl
    rw [hid, Measure.map_id, hcomp_a]
  exact condDistrib_ae_eq_of_measure_eq_compProd measurable_fst.aemeasurable
    measurable_snd.aemeasurable hcomp_a'

/-- Almost-everywhere agreement of `jointParamRegCurve Q R` and `regCurve R` on standard Borel
spaces. -/
theorem jointParamRegCurve_ae_eq_regCurve [StandardBorelSpace Ω₁]
    (Q : Measure Θ) [IsProbabilityMeasure Q] (R : Kernel Θ (Ω₁ × ℝ)) [IsMarkovKernel R] :
    ∀ᵐ θ ∂Q, ∀ᵐ x₁ ∂((R θ).map Prod.fst), jointParamRegCurve Q R θ x₁ = regCurve R θ x₁ := by
  filter_upwards [condDistrib_compProd_ae_eq_fiberwise Q R] with θ hθ
  filter_upwards [hθ] with x₁ hx₁
  rw [regCurve_apply, hx₁]; rfl

private lemma bayesRegEstGen_ae_eq_postPred_regCurve {α : Type*} [MeasurableSpace α]
    [StandardBorelSpace Θ] [Nonempty Θ] [StandardBorelSpace Ω₁]
    (Q : Measure Θ) [IsProbabilityMeasure Q] (K : Kernel Θ α) [IsMarkovKernel K]
    (R : Kernel Θ (Ω₁ × ℝ)) [IsMarkovKernel R] :
    ∀ᵐ a ∂(K ∘ₘ Q), ∀ᵐ x₁ ∂((R ∘ₖ (K†Q)) a).map Prod.fst,
      bayesRegEstGen Q K R a x₁ =
        ∫ x₂ : ℝ, x₂ ∂(condDistrib Prod.snd Prod.fst ((R ∘ₖ (K†Q)) a) x₁) := by
  filter_upwards [condDistrib_compProd_ae_eq_fiberwise (K ∘ₘ Q) (R ∘ₖ (K†Q))] with a ha
  filter_upwards [ha] with x₁ hx₁
  change ∫ x₂ : ℝ, x₂ ∂(postPredCondKernelGen Q K R (a, x₁)) = _
  dsimp only [postPredCondKernelGen, postPredJointGen]
  rw [hx₁]; rfl

/-- Almost-everywhere agreement of `bayesRegEstFin Q R n` with the fiberwise posterior predictive
conditional expectation when `Ω₁` is standard Borel. -/
theorem bayesRegEstFin_ae_eq_postPred_regCurve [StandardBorelSpace Θ] [Nonempty Θ]
    [StandardBorelSpace Ω₁] (Q : Measure Θ) [IsProbabilityMeasure Q]
    (R : Kernel Θ (Ω₁ × ℝ)) [IsMarkovKernel R] (n : ℕ) :
    ∀ᵐ x' ∂((Kernel.finSample R n) ∘ₘ Q),
      ∀ᵐ x₁ ∂((R ∘ₖ ((Kernel.finSample R n)†Q)) x').map Prod.fst,
        bayesRegEstFin Q R n x' x₁ =
          ∫ x₂ : ℝ, x₂
            ∂(condDistrib Prod.snd Prod.fst ((R ∘ₖ ((Kernel.finSample R n)†Q)) x') x₁) :=
  bayesRegEstGen_ae_eq_postPred_regCurve Q (Kernel.finSample R n) R

/-- Almost-everywhere agreement of `bayesRegEstInf Q R` with the fiberwise infinite-sample
posterior predictive conditional expectation when `Ω₁` is standard Borel. -/
theorem bayesRegEstInf_ae_eq_postPred_regCurve [StandardBorelSpace Θ] [Nonempty Θ]
    [StandardBorelSpace Ω₁] (Q : Measure Θ) [IsProbabilityMeasure Q]
    (R : Kernel Θ (Ω₁ × ℝ)) [IsMarkovKernel R] :
    ∀ᵐ x' ∂((Kernel.iidSample R) ∘ₘ Q),
      ∀ᵐ x₁ ∂((R ∘ₖ ((Kernel.iidSample R)†Q)) x').map Prod.fst,
        bayesRegEstInf Q R x' x₁ =
          ∫ x₂ : ℝ, x₂
            ∂(condDistrib Prod.snd Prod.fst ((R ∘ₖ ((Kernel.iidSample R)†Q)) x') x₁) :=
  bayesRegEstGen_ae_eq_postPred_regCurve Q (Kernel.iidSample R) R

/-! ### Equation (14) and Lemma 1(i)–(ii) -/

private lemma integrable_jointParamRegCurve (Q : Measure Θ) [IsProbabilityMeasure Q]
    (R : Kernel Θ (Ω₁ × ℝ)) [IsMarkovKernel R]
    (hX₂ : Integrable (fun p : Θ × (Ω₁ × ℝ) ↦ p.2.2) (Q ⊗ₘ R)) :
    Integrable (fun p : Θ × (Ω₁ × ℝ) ↦ jointParamRegCurve Q R p.1 p.2.1) (Q ⊗ₘ R) := by
  have hf : Integrable (Prod.snd : (Θ × Ω₁) × ℝ → ℝ)
      ((Q ⊗ₘ R).map fun p : Θ × (Ω₁ × ℝ) ↦ ((p.1, p.2.1), p.2.2)) :=
    (integrable_map_measure measurable_snd.aestronglyMeasurable
      (by fun_prop : Measurable _).aemeasurable).2 hX₂
  exact hf.integral_condDistrib (by fun_prop) (by fun_prop)

private lemma integrable_bayesRegEstGen_map {α : Type*} [MeasurableSpace α]
    [StandardBorelSpace Θ] [Nonempty Θ] (Q : Measure Θ) [IsProbabilityMeasure Q]
    (K : Kernel Θ α) [IsMarkovKernel K] (R : Kernel Θ (Ω₁ × ℝ)) [IsMarkovKernel R]
    (hX₂_post : Integrable (fun p : α × (Ω₁ × ℝ) ↦ p.2.2) (postPredJointGen Q K R)) :
    Integrable (fun q : α × Ω₁ ↦ bayesRegEstGen Q K R q.1 q.2)
      ((postPredJointGen Q K R).map fun p : α × (Ω₁ × ℝ) ↦ (p.1, p.2.1)) := by
  have hf : Integrable (Prod.snd : (α × Ω₁) × ℝ → ℝ)
      ((postPredJointGen Q K R).map fun p : α × (Ω₁ × ℝ) ↦ ((p.1, p.2.1), p.2.2)) :=
    (integrable_map_measure measurable_snd.aestronglyMeasurable
      (by fun_prop : Measurable _).aemeasurable).2 hX₂_post
  exact hf.integral_condDistrib_map (by fun_prop) (by fun_prop)

private lemma map_fst_bayesJoint_prod_posterior {α : Type*} [MeasurableSpace α]
    [StandardBorelSpace Θ] [Nonempty Θ] (Q : Measure Θ) [IsProbabilityMeasure Q]
    (K : Kernel Θ α) [IsMarkovKernel K] (R : Kernel Θ (Ω₁ × ℝ)) [IsMarkovKernel R] :
    (bayesJoint Q (K ×ₖ R)).map Prod.fst = postPredJointGen Q K R := by
  refine Measure.ext_prod fun {A'} {A} hA' hA ↦ ?_
  rw [Measure.map_apply measurable_fst (hA'.prod hA),
    show Prod.fst ⁻¹' (A' ×ˢ A) = (A' ×ˢ A) ×ˢ (Set.univ : Set Θ) by ext z; simp [Set.mem_prod],
    bayesJoint_apply_prod _ _ (hA'.prod hA) MeasurableSet.univ,
    postPredJointGen, Measure.compProd_apply_prod hA' hA,
    ← lintegral_indicator hA']
  let f : α × Θ → ℝ≥0∞ := (A' ×ˢ Set.univ).indicator ((fun θ ↦ R θ A) ∘ Prod.snd)
  have hf : Measurable f :=
    ((R.measurable_coe hA).comp measurable_snd).indicator (hA'.prod MeasurableSet.univ)
  have h1 : ∫⁻ p, f p ∂((K ∘ₘ Q) ⊗ₘ (K†Q)) =
      ∫⁻ x', A'.indicator (fun x' ↦ (R ∘ₖ (K†Q)) x' A) x' ∂(K ∘ₘ Q) := by
    rw [Measure.lintegral_compProd hf]
    refine lintegral_congr fun x' ↦ ?_
    by_cases hx' : x' ∈ A'
    · simp [f, hx', Kernel.comp_apply' R (K†Q) x' hA]
    · simp [f, hx']
  have h2 : ∫⁻ p, f p ∂((Q ⊗ₘ K).map Prod.swap) =
      ∫⁻ θ in Set.univ, (K ×ₖ R) θ (A' ×ˢ A) ∂Q := by
    rw [lintegral_map hf measurable_swap]
    change ∫⁻ x, (f ∘ Prod.swap) x ∂(Q ⊗ₘ K) = _
    rw [Measure.lintegral_compProd (hf.comp measurable_swap), Measure.restrict_univ]
    refine lintegral_congr fun θ ↦ ?_
    rw [Kernel.prod_apply_prod, mul_comm, ← lintegral_indicator_const hA']
    exact lintegral_congr fun x' ↦ by by_cases hx' : x' ∈ A' <;> simp [f, hx']
  rw [← h1, compProd_posterior_eq_map_swap, h2]

private lemma measurePreserving_obs_bayesJoint {α : Type*} [MeasurableSpace α]
    (Q : Measure Θ) [IsProbabilityMeasure Q] (K : Kernel Θ α) [IsMarkovKernel K]
    (R : Kernel Θ (Ω₁ × ℝ)) [IsMarkovKernel R] :
    MeasurePreserving (fun z : (α × (Ω₁ × ℝ)) × Θ ↦ (z.2, z.1.2))
      (bayesJoint Q (K ×ₖ R)) (Q ⊗ₘ R) := by
  refine ⟨by fun_prop, Measure.ext_prod fun {T} {B} hT hB ↦ ?_⟩
  rw [Measure.map_apply (by fun_prop) (hT.prod hB),
    show (fun z : (α × (Ω₁ × ℝ)) × Θ ↦ (z.2, z.1.2)) ⁻¹' (T ×ˢ B) = (Set.univ ×ˢ B) ×ˢ T by
      ext z; simp [Set.mem_prod, and_comm],
    bayesJoint_apply_prod _ _ (MeasurableSet.univ.prod hB) hT, Measure.compProd_apply_prod hT hB]
  exact setLIntegral_congr_fun hT fun θ _ ↦ by
    rw [Kernel.prod_apply_prod, measure_univ, one_mul]

private lemma integral_mul_condExp {α : Type*} {m m₀ : MeasurableSpace α} {μ : Measure α}
    [IsFiniteMeasure μ] (hm : m ≤ m₀) {f g : α → ℝ} (hf : StronglyMeasurable[m] f)
    (hfg : Integrable (fun x ↦ f x * g x) μ) (hg : Integrable g μ) :
    ∫ x, f x * μ[g | m] x ∂μ = ∫ x, f x * g x ∂μ := by
  have hpull : μ[f * g | m] =ᵐ[μ] f * μ[g | m] :=
    condExp_mul_of_stronglyMeasurable_left hf hfg hg
  calc ∫ x, f x * μ[g | m] x ∂μ
      = ∫ x, (f * μ[g | m]) x ∂μ := rfl
    _ = ∫ x, μ[f * g | m] x ∂μ := integral_congr_ae hpull.symm
    _ = ∫ x, (f * g) x ∂μ := integral_condExp hm

private lemma setIntegral_jointParamRegCurve_eq_snd_gen {α : Type*} [MeasurableSpace α]
    (Q : Measure Θ) [IsProbabilityMeasure Q] (K : Kernel Θ α) [IsMarkovKernel K]
    (R : Kernel Θ (Ω₁ × ℝ)) [IsMarkovKernel R]
    (hX₂ : Integrable (fun p : Θ × (Ω₁ × ℝ) ↦ p.2.2) (Q ⊗ₘ R))
    {B : Set (α × Ω₁)} (hB : MeasurableSet B) :
    ∫ z in (fun z : (α × (Ω₁ × ℝ)) × Θ ↦ (z.1.1, z.1.2.1)) ⁻¹' B,
        jointParamRegCurve Q R z.2 z.1.2.1 ∂(bayesJoint Q (K ×ₖ R)) =
      ∫ z in (fun z : (α × (Ω₁ × ℝ)) × Θ ↦ (z.1.1, z.1.2.1)) ⁻¹' B,
        z.1.2.2 ∂(bayesJoint Q (K ×ₖ R)) := by
  let μ := bayesJoint Q (K ×ₖ R)
  let π : (α × (Ω₁ × ℝ)) × Θ → α × Ω₁ := fun z ↦ (z.1.1, z.1.2.1)
  have hπ_meas : Measurable π := by fun_prop
  have hmp_obs := measurePreserving_obs_bayesJoint Q K R
  have hY_qr := integrable_jointParamRegCurve Q R hX₂
  have hY_int : Integrable (fun z : (α × (Ω₁ × ℝ)) × Θ ↦ jointParamRegCurve Q R z.2 z.1.2.1) μ :=
    hmp_obs.integrable_comp_of_integrable hY_qr
  have hZ_int : Integrable (fun z : (α × (Ω₁ × ℝ)) × Θ ↦ z.1.2.2) μ :=
    hmp_obs.integrable_comp_of_integrable hX₂
  have h_rect : ∀ {A' : Set α} {A₁ : Set Ω₁}, MeasurableSet A' → MeasurableSet A₁ →
      ∫ z in π ⁻¹' (A' ×ˢ A₁), jointParamRegCurve Q R z.2 z.1.2.1 ∂μ =
        ∫ z in π ⁻¹' (A' ×ˢ A₁), z.1.2.2 ∂μ := by
    intro A' A₁ hA' hA₁
    let e : ((α × (Ω₁ × ℝ)) × Θ) ≃ᵐ (Θ × α × (Ω₁ × ℝ)) := MeasurableEquiv.prodComm
    have hmp_e : MeasurePreserving e μ (Q ⊗ₘ (K ×ₖ R)) := by
      refine ⟨e.measurable, ?_⟩
      dsimp only [μ]
      rw [bayesJoint_def, Measure.map_map e.measurable measurable_swap]
      have hid : e ∘ Prod.swap = id := funext fun ⟨_, _⟩ ↦ rfl
      rw [hid, Measure.map_id]
    let E : Set (Θ × α × (Ω₁ × ℝ)) := Set.univ ×ˢ (A' ×ˢ (A₁ ×ˢ Set.univ))
    have hE : MeasurableSet E := MeasurableSet.univ.prod (hA'.prod (hA₁.prod MeasurableSet.univ))
    have hpre_E : π ⁻¹' (A' ×ˢ A₁) = e ⁻¹' E := by
      ext ⟨⟨a, x₁, x₂⟩, θ⟩; simp [π, e, E, MeasurableEquiv.prodComm]
    have hY_fn : (fun z : (α × (Ω₁ × ℝ)) × Θ ↦ jointParamRegCurve Q R z.2 z.1.2.1) =
        fun z ↦ (fun p : Θ × α × (Ω₁ × ℝ) ↦ jointParamRegCurve Q R p.1 p.2.2.1) (e z) := rfl
    have hZ_fn : (fun z : (α × (Ω₁ × ℝ)) × Θ ↦ z.1.2.2) =
        fun z ↦ (fun p : Θ × α × (Ω₁ × ℝ) ↦ p.2.2.2) (e z) := rfl
    have hY_emb : Integrable (fun p : Θ × α × (Ω₁ × ℝ) ↦ jointParamRegCurve Q R p.1 p.2.2.1)
        (Q ⊗ₘ (K ×ₖ R)) :=
      (hmp_e.symm.integrable_comp_emb e.symm.measurableEmbedding).2 hY_int
    have hZ_emb : Integrable (fun p : Θ × α × (Ω₁ × ℝ) ↦ p.2.2.2) (Q ⊗ₘ (K ×ₖ R)) :=
      (hmp_e.symm.integrable_comp_emb e.symm.measurableEmbedding).2 hZ_int
    rw [hpre_E, hY_fn, hZ_fn,
      ← setIntegral_map (f := fun p : Θ × α × (Ω₁ × ℝ) ↦ jointParamRegCurve Q R p.1 p.2.2.1)
        (g := e) hE (hmp_e.map_eq ▸ hY_emb.aestronglyMeasurable) e.measurable.aemeasurable,
      ← setIntegral_map (f := fun p : Θ × α × (Ω₁ × ℝ) ↦ p.2.2.2)
        (g := e) hE (hmp_e.map_eq ▸ hZ_emb.aestronglyMeasurable) e.measurable.aemeasurable,
      hmp_e.map_eq,
      Measure.setIntegral_compProd MeasurableSet.univ
        (hA'.prod (hA₁.prod MeasurableSet.univ)) hY_emb.integrableOn,
      Measure.setIntegral_compProd MeasurableSet.univ
        (hA'.prod (hA₁.prod MeasurableSet.univ)) hZ_emb.integrableOn]
    simp_rw [Measure.restrict_univ]
    let g : Θ × (Ω₁ × ℝ) → ℝ := fun p ↦ (K p.1).real A' * A₁.indicator 1 p.2.1
    have hg_sm : StronglyMeasurable[MeasurableSpace.comap
        (fun p : Θ × (Ω₁ × ℝ) ↦ (p.1, p.2.1)) inferInstance] g := by
      have hg_base : Measurable (fun q : Θ × Ω₁ ↦ (K q.1).real A' * A₁.indicator 1 q.2) :=
        ((K.measurable_coe hA').ennreal_toReal.comp measurable_fst).mul
          ((measurable_const.indicator hA₁).comp measurable_snd)
      exact (hg_base.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
    have hg_bdd : ∀ p, ‖g p‖ ≤ 1 := fun p ↦ by
      dsimp only [g]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg]
      have h_ind : |A₁.indicator (1 : Ω₁ → ℝ) p.2.1| ≤ 1 := by
        by_cases hx₁ : p.2.1 ∈ A₁ <;> simp [hx₁]
      exact (mul_le_mul measureReal_le_one h_ind (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have h_step : ∀ {f : Θ × (Ω₁ × ℝ) → ℝ}, Integrable f (Q ⊗ₘ R) →
        ∫ θ, ∫ q in A' ×ˢ (A₁ ×ˢ Set.univ), f (θ, q.2) ∂((K ×ₖ R) θ) ∂Q =
          ∫ p, g p * f p ∂(Q ⊗ₘ R) := fun {f} hf ↦ by
      rw [Measure.integral_compProd (hf.bdd_mul
        (hg_sm.mono (Measurable.comap_le (by fun_prop))).aestronglyMeasurable
        (ae_of_all _ hg_bdd))]
      refine integral_congr_ae ?_
      filter_upwards [hf.ae_of_compProd] with θ hθ
      have hθ' : Integrable (fun y : Ω₁ × ℝ ↦ f (θ, y)) (R θ) :=
        Kernel.prodMkLeft_apply R ((), θ) ▸ hθ
      have h_prod_int : Integrable (fun q : α × (Ω₁ × ℝ) ↦ f (θ, q.2)) ((K θ).prod (R θ)) :=
        (integrable_prod_iff (hθ'.aestronglyMeasurable.comp_snd (μ := K θ))).2
          ⟨ae_of_all _ fun _ ↦ hθ', integrable_const (∫ y : Ω₁ × ℝ, ‖f (θ, y)‖ ∂(R θ))⟩
      rw [Kernel.prod_apply,
        setIntegral_prod (fun q : α × (Ω₁ × ℝ) ↦ f (θ, q.2)) h_prod_int.integrableOn]
      dsimp only
      rw [setIntegral_const, smul_eq_mul, ← integral_indicator (hA₁.prod MeasurableSet.univ),
        ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by by_cases hx₁ : x.1 ∈ A₁ <;> simp [g, hx₁])
    have hmap_qr : Integrable (Prod.snd : (Θ × Ω₁) × ℝ → ℝ)
        ((Q ⊗ₘ R).map fun p : Θ × (Ω₁ × ℝ) ↦ ((p.1, p.2.1), p.2.2)) :=
      (integrable_map_measure measurable_snd.aestronglyMeasurable
        (by fun_prop : Measurable _).aemeasurable).2 hX₂
    have hae_mul : (fun p ↦ g p * jointParamRegCurve Q R p.1 p.2.1) =ᵐ[Q ⊗ₘ R]
        fun p ↦ g p * (Q ⊗ₘ R)[fun p' : Θ × (Ω₁ × ℝ) ↦ p'.2.2 |
          MeasurableSpace.comap (fun p' : Θ × (Ω₁ × ℝ) ↦ (p'.1, p'.2.1)) inferInstance] p := by
      filter_upwards
        [condExp_prod_ae_eq_integral_condDistrib' (by fun_prop) (by fun_prop) hmap_qr] with p hp
      rw [hp]; rfl
    rw [h_step hY_qr, h_step hX₂, integral_congr_ae hae_mul, ← integral_mul_condExp
      (Measurable.comap_le (by fun_prop)) hg_sm
      (hX₂.bdd_mul (hg_sm.mono (Measurable.comap_le (by fun_prop))).aestronglyMeasurable
        (ae_of_all _ hg_bdd)) hX₂]
  induction B, hB using MeasurableSpace.induction_on_inter
    generateFrom_prod.symm isPiSystem_prod with
  | empty => simp only [preimage_empty, setIntegral_empty]
  | basic s hs => rcases hs with ⟨A', hA', A₁, hA₁, rfl⟩; exact h_rect hA' hA₁
  | compl C hC hC_eq =>
    rw [preimage_compl, setIntegral_compl (hπ_meas hC) hY_int,
      setIntegral_compl (hπ_meas hC) hZ_int, hC_eq]
    congr 1; simpa [Set.univ_prod_univ] using h_rect MeasurableSet.univ MeasurableSet.univ
  | iUnion f hf_disj hf_meas hf_eq =>
    rw [preimage_iUnion,
      integral_iUnion (fun i ↦ hπ_meas (hf_meas i))
        (hf_disj.mono fun _ _ h ↦ h.preimage _) hY_int.integrableOn,
      integral_iUnion (fun i ↦ hπ_meas (hf_meas i))
        (hf_disj.mono fun _ _ h ↦ h.preimage _) hZ_int.integrableOn]
    exact tsum_congr hf_eq

private lemma bayesRegEstGen_ae_eq_condExp {α : Type*} [MeasurableSpace α]
    [StandardBorelSpace Θ] [Nonempty Θ] (Q : Measure Θ) [IsProbabilityMeasure Q]
    (K : Kernel Θ α) [IsMarkovKernel K] (R : Kernel Θ (Ω₁ × ℝ)) [IsMarkovKernel R]
    (hX₂ : Integrable (fun p : Θ × (Ω₁ × ℝ) ↦ p.2.2) (Q ⊗ₘ R)) :
    (fun z : (α × (Ω₁ × ℝ)) × Θ ↦ bayesRegEstGen Q K R z.1.1 z.1.2.1) =ᵐ[
      bayesJoint Q (K ×ₖ R)]
      (bayesJoint Q (K ×ₖ R))[fun z ↦ jointParamRegCurve Q R z.2 z.1.2.1 |
        MeasurableSpace.comap (fun z : (α × (Ω₁ × ℝ)) × Θ ↦ (z.1.1, z.1.2.1)) inferInstance] := by
  let μ := bayesJoint Q (K ×ₖ R)
  let π : (α × (Ω₁ × ℝ)) × Θ → α × Ω₁ := fun z ↦ (z.1.1, z.1.2.1)
  have hπ_meas : Measurable π := by fun_prop
  have hmp_obs := measurePreserving_obs_bayesJoint Q K R
  have hY_int : Integrable (fun z : (α × (Ω₁ × ℝ)) × Θ ↦ jointParamRegCurve Q R z.2 z.1.2.1) μ :=
    hmp_obs.integrable_comp_of_integrable (integrable_jointParamRegCurve Q R hX₂)
  have hX₂_post : Integrable (fun p : α × (Ω₁ × ℝ) ↦ p.2.2) (postPredJointGen Q K R) := by
    rw [← map_fst_bayesJoint_prod_posterior]
    exact (integrable_map_measure (measurable_snd.comp measurable_snd).aestronglyMeasurable
      measurable_fst.aemeasurable).2 (hmp_obs.integrable_comp_of_integrable hX₂)
  have h_map_π : μ.map π =
      (postPredJointGen Q K R).map (fun p : α × (Ω₁ × ℝ) ↦ (p.1, p.2.1)) := by
    have hcomp : π = (fun p : α × (Ω₁ × ℝ) ↦ (p.1, p.2.1)) ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) measurable_fst, map_fst_bayesJoint_prod_posterior]
  have h_est_int :
      Integrable (fun z : (α × (Ω₁ × ℝ)) × Θ ↦ bayesRegEstGen Q K R z.1.1 z.1.2.1) μ := by
    have h_base := integrable_bayesRegEstGen_map Q K R hX₂_post
    rw [← h_map_π] at h_base
    exact (integrable_map_measure (measurable_bayesRegEstGen Q K R).aestronglyMeasurable
      hπ_meas.aemeasurable).1 h_base
  refine ae_eq_condExp_of_forall_setIntegral_eq (Measurable.comap_le (by fun_prop)) hY_int
    (fun _ _ _ ↦ h_est_int.integrableOn) ?_ ?_
  · rintro S ⟨B, hB, rfl⟩ _
    have hmap_post : Integrable (Prod.snd : (α × Ω₁) × ℝ → ℝ)
        ((postPredJointGen Q K R).map fun p : α × (Ω₁ × ℝ) ↦ ((p.1, p.2.1), p.2.2)) :=
      (integrable_map_measure measurable_snd.aestronglyMeasurable
        (by fun_prop : Measurable _).aemeasurable).2 hX₂_post
    have h_cd_post : (postPredJointGen Q K R)[fun p ↦ p.2.2 |
        MeasurableSpace.comap (fun p : α × (Ω₁ × ℝ) ↦ (p.1, p.2.1)) inferInstance] =ᵐ[
        postPredJointGen Q K R] fun p ↦ bayesRegEstGen Q K R p.1 p.2.1 :=
      condExp_prod_ae_eq_integral_condDistrib' (by fun_prop) (by fun_prop) hmap_post
    have h_lhs : ∫ z in π ⁻¹' B, bayesRegEstGen Q K R z.1.1 z.1.2.1 ∂μ =
        ∫ q in B, Function.uncurry (bayesRegEstGen Q K R) q ∂(μ.map π) :=
      (setIntegral_map (f := Function.uncurry (bayesRegEstGen Q K R)) (g := π)
        hB (measurable_bayesRegEstGen Q K R).aestronglyMeasurable hπ_meas.aemeasurable).symm
    have hB_post : MeasurableSet ((fun p : α × (Ω₁ × ℝ) ↦ (p.1, p.2.1)) ⁻¹' B) :=
      (by fun_prop : Measurable fun p : α × (Ω₁ × ℝ) ↦ (p.1, p.2.1)) hB
    rw [h_lhs, h_map_π,
      setIntegral_map (f := Function.uncurry (bayesRegEstGen Q K R))
        (g := fun p : α × (Ω₁ × ℝ) ↦ (p.1, p.2.1))
        hB (measurable_bayesRegEstGen Q K R).aestronglyMeasurable (by fun_prop)]
    dsimp only [Function.uncurry]
    rw [← setIntegral_congr_ae hB_post (h_cd_post.mono fun _ h _ ↦ h),
      setIntegral_condExp (Measurable.comap_le (by fun_prop)) hX₂_post ⟨B, hB, rfl⟩,
      ← map_fst_bayesJoint_prod_posterior,
      setIntegral_map (f := fun p : α × (Ω₁ × ℝ) ↦ p.2.2) (g := Prod.fst) hB_post
        (by fun_prop : Measurable fun p : α × (Ω₁ × ℝ) ↦ p.2.2).aestronglyMeasurable
        measurable_fst.aemeasurable]
    exact (setIntegral_jointParamRegCurve_eq_snd_gen Q K R hX₂ hB).symm
  · exact ((measurable_bayesRegEstGen Q K R).comp
      (Measurable.of_comap_le le_rfl)).aestronglyMeasurable

private lemma setLIntegral_condDistrib_eq {γ β : Type*} [MeasurableSpace γ] [MeasurableSpace β]
    (ν : Measure γ) [IsFiniteMeasure ν] {X : γ → β} (hX : Measurable X)
    {Y : γ → ℝ} (hY : Measurable Y) {S : Set β} (hS : MeasurableSet S)
    {A₂ : Set ℝ} (hA₂ : MeasurableSet A₂) :
    ∫⁻ q in S, condDistrib Y X ν q A₂ ∂(ν.map X) = ν (X ⁻¹' S ∩ Y ⁻¹' A₂) := by
  rw [← Measure.compProd_apply_prod hS hA₂,
    compProd_map_condDistrib hX.aemeasurable hY.aemeasurable,
    Measure.map_apply (hX.prodMk hY) (hS.prod hA₂)]
  rfl

/-- **Equation (14)**: disintegration identity relating `jointParamCondKernel Q R` under $\Pi_n$ to
`postPredCondKernelGen Q (Kernel.finSample R n) R` under the marginal $(\Pi_n)^{(\pi'_n, p_1)}$. -/
theorem regExpFin_disintegration_eq [StandardBorelSpace Θ] [Nonempty Θ]
    (Q : Measure Θ) [IsProbabilityMeasure Q] (R : Kernel Θ (Ω₁ × ℝ)) [IsMarkovKernel R] (n : ℕ)
    {A' : Set (Fin n → Ω₁ × ℝ)} (hA' : MeasurableSet A')
    {A₁ : Set Ω₁} (hA₁ : MeasurableSet A₁) {A₂ : Set ℝ} (hA₂ : MeasurableSet A₂) :
    ∫⁻ z in (A' ×ˢ (A₁ ×ˢ Set.univ)) ×ˢ (Set.univ : Set Θ),
        jointParamCondKernel Q R (z.2, z.1.2.1) A₂ ∂(regExpFin Q R n) =
      ∫⁻ q in A' ×ˢ A₁, postPredCondKernelGen Q (Kernel.finSample R n) R q A₂
        ∂((regExpFin Q R n).map fun z ↦ (z.1.1, z.1.2.1)) := by
  let proj : (((Fin n → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ) → (Fin n → Ω₁ × ℝ) × Ω₁ :=
    fun z ↦ (z.1.1, z.1.2.1)
  have hproj_eq : proj = (fun p : (Fin n → Ω₁ × ℝ) × (Ω₁ × ℝ) ↦ (p.1, p.2.1)) ∘ Prod.fst := rfl
  have hrhs : ∫⁻ q in A' ×ˢ A₁, postPredCondKernelGen Q (Kernel.finSample R n) R q A₂
      ∂((regExpFin Q R n).map proj) =
      regExpFin Q R n ((A' ×ˢ (A₁ ×ˢ A₂)) ×ˢ (Set.univ : Set Θ)) := by
    rw [hproj_eq, ← Measure.map_map (by fun_prop) measurable_fst, regExpFin_def,
      map_fst_bayesJoint_prod_posterior]
    have hpre : ((fun p : (Fin n → Ω₁ × ℝ) × (Ω₁ × ℝ) ↦ (p.1, p.2.1)) ⁻¹' (A' ×ˢ A₁)) ∩
        ((fun p : (Fin n → Ω₁ × ℝ) × (Ω₁ × ℝ) ↦ p.2.2) ⁻¹' A₂) = A' ×ˢ (A₁ ×ˢ A₂) := by
      ext p; simp [Set.mem_prod, and_assoc]
    rw [postPredCondKernelGen,
      setLIntegral_condDistrib_eq _ (by fun_prop) (by fun_prop) (hA'.prod hA₁) hA₂,
      hpre, ← map_fst_bayesJoint_prod_posterior,
      Measure.map_apply measurable_fst (hA'.prod (hA₁.prod hA₂)),
      show Prod.fst ⁻¹' (A' ×ˢ (A₁ ×ˢ A₂)) = (A' ×ˢ (A₁ ×ˢ A₂)) ×ˢ (Set.univ : Set Θ) by
        ext z; simp [Set.mem_prod]]
  rw [hrhs]
  have h_rect_qr : ∀ {T : Set Θ}, MeasurableSet T →
      ∫⁻ p in T ×ˢ A₁, jointParamCondKernel Q R p A₂ ∂(Q ⊗ₘ (R.map Prod.fst)) =
        ∫⁻ θ in T, R θ (A₁ ×ˢ A₂) ∂Q := fun {T} hT ↦ by
    have hmap_qr : (Q ⊗ₘ R).map (fun p : Θ × (Ω₁ × ℝ) ↦ (p.1, p.2.1)) = Q ⊗ₘ (R.map Prod.fst) :=
      (Measure.compProd_map measurable_fst).symm
    rw [← hmap_qr, jointParamCondKernel,
      setLIntegral_condDistrib_eq _ (by fun_prop) (by fun_prop) (hT.prod hA₁) hA₂]
    have hpre : ((fun p : Θ × (Ω₁ × ℝ) ↦ (p.1, p.2.1)) ⁻¹' (T ×ˢ A₁)) ∩
        ((fun p : Θ × (Ω₁ × ℝ) ↦ p.2.2) ⁻¹' A₂) = T ×ˢ (A₁ ×ˢ A₂) := by
      ext p; simp [Set.mem_prod, and_assoc]
    rw [hpre, Measure.compProd_apply_prod hT (hA₁.prod hA₂)]
  have hae_θ := ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (μ := Q)
    (f := fun θ ↦ ∫⁻ x₁ in A₁, jointParamCondKernel Q R (θ, x₁) A₂ ∂((R θ).map Prod.fst))
    (g := fun θ ↦ R θ (A₁ ×ˢ A₂))
    (by
      have heq : (fun θ ↦ ∫⁻ x₁ in A₁, jointParamCondKernel Q R (θ, x₁) A₂
          ∂((R θ).map Prod.fst)) =
          fun θ ↦ ∫⁻ x₁, (Set.univ ×ˢ A₁).indicator
            (fun p : Θ × Ω₁ ↦ jointParamCondKernel Q R p A₂) (θ, x₁) ∂((R.map Prod.fst) θ) := by
        ext θ; rw [← lintegral_indicator hA₁, Kernel.map_apply _ measurable_fst]
        exact lintegral_congr fun x₁ ↦ by by_cases hx₁ : x₁ ∈ A₁ <;> simp [hx₁]
      rw [heq]
      exact Measurable.lintegral_kernel_prod_right
        (f := fun θ x₁ ↦ (Set.univ ×ˢ A₁).indicator
          (fun p : Θ × Ω₁ ↦ jointParamCondKernel Q R p A₂) (θ, x₁))
        (((jointParamCondKernel Q R).measurable_coe hA₂).indicator (MeasurableSet.univ.prod hA₁)))
    (R.measurable_coe (hA₁.prod hA₂))
    (fun T hT _ ↦ by
      simp_rw [← Kernel.map_apply R measurable_fst]
      rw [← Measure.setLIntegral_compProd ((jointParamCondKernel Q R).measurable_coe hA₂) hT hA₁,
        h_rect_qr hT])
  let S_set : Set (((Fin n → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ) :=
    (A' ×ˢ (A₁ ×ˢ Set.univ)) ×ˢ (Set.univ : Set Θ)
  have hS_set : MeasurableSet S_set :=
    (hA'.prod (hA₁.prod MeasurableSet.univ)).prod MeasurableSet.univ
  have h_meas_s : Measurable
      (S_set.indicator fun z : ((Fin n → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ ↦
        jointParamCondKernel Q R (z.2, z.1.2.1) A₂) :=
    (((jointParamCondKernel Q R).measurable_coe hA₂).comp (by fun_prop)).indicator hS_set
  rw [← lintegral_indicator hS_set, regExpFin_def,
    bayesJoint_apply_prod _ _ (hA'.prod (hA₁.prod hA₂)) MeasurableSet.univ,
    bayesJoint_def, lintegral_map h_meas_s measurable_swap]
  change ∫⁻ x,
    (S_set.indicator (fun z ↦ jointParamCondKernel Q R (z.2, z.1.2.1) A₂) ∘ Prod.swap) x
      ∂(Q ⊗ₘ (Kernel.finSample R n ×ₖ R)) = _
  rw [Measure.lintegral_compProd (h_meas_s.comp measurable_swap), Measure.restrict_univ]
  dsimp only [Function.comp_def]
  refine lintegral_congr_ae ?_
  filter_upwards [hae_θ] with θ hθ
  rw [Kernel.prod_apply,
    lintegral_prod (fun b : (Fin n → Ω₁ × ℝ) × (Ω₁ × ℝ) ↦
        S_set.indicator (fun z ↦ jointParamCondKernel Q R (z.2, z.1.2.1) A₂) (θ, b).swap)
      ((h_meas_s.comp measurable_swap).comp measurable_prodMk_left).aemeasurable]
  dsimp only [Prod.swap]
  have h_in : ∀ w : Fin n → Ω₁ × ℝ,
      ∫⁻ x : Ω₁ × ℝ, S_set.indicator (fun z ↦ jointParamCondKernel Q R (z.2, z.1.2.1) A₂)
        ((w, x), θ) ∂(R θ) =
      A'.indicator (fun _ ↦ ∫⁻ x₁ in A₁, jointParamCondKernel Q R (θ, x₁) A₂
        ∂((R θ).map Prod.fst)) w := fun w ↦ by
    by_cases hw : w ∈ A'
    · have heq : (fun x : Ω₁ × ℝ ↦ S_set.indicator
          (fun z ↦ jointParamCondKernel Q R (z.2, z.1.2.1) A₂) ((w, x), θ)) =
          (A₁ ×ˢ Set.univ).indicator (fun x ↦ jointParamCondKernel Q R (θ, x.1) A₂) := by
        ext x; by_cases hx₁ : x.1 ∈ A₁ <;> simp [S_set, hw, hx₁]
      rw [Set.indicator_of_mem hw, heq, lintegral_indicator (hA₁.prod MeasurableSet.univ),
        show A₁ ×ˢ (Set.univ : Set ℝ) = Prod.fst ⁻¹' A₁ by ext a; simp,
        ← setLIntegral_map (f := fun x₁ : Ω₁ ↦ jointParamCondKernel Q R (θ, x₁) A₂)
          (g := Prod.fst) hA₁
          (((jointParamCondKernel Q R).measurable_coe hA₂).comp measurable_prodMk_left)
          measurable_fst]
    · have heq : (fun x : Ω₁ × ℝ ↦ S_set.indicator
          (fun z ↦ jointParamCondKernel Q R (z.2, z.1.2.1) A₂) ((w, x), θ)) = 0 := by
        ext x; simp [S_set, hw]
      rw [Set.indicator_of_notMem hw, heq]; exact lintegral_zero
  simp_rw [h_in]
  rw [lintegral_indicator hA', setLIntegral_const, mul_comm, hθ, (Measure.prod_prod _ _).symm]

private lemma measurePreserving_bayesJoint_prod_map {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (Q : Measure Θ) [IsProbabilityMeasure Q]
    (K₁ : Kernel Θ α) [IsMarkovKernel K₁] (K₂ : Kernel Θ β) [IsMarkovKernel K₂]
    {f : α → β} (hf : Measurable f) (hmap : ∀ θ, (K₁ θ).map f = K₂ θ) :
    MeasurePreserving (fun z : α × Θ ↦ (f z.1, z.2)) (bayesJoint Q K₁) (bayesJoint Q K₂) := by
  have hmap_meas : Measurable (fun z : α × Θ ↦ (f z.1, z.2)) :=
    (hf.comp measurable_fst).prodMk measurable_snd
  refine ⟨hmap_meas, Measure.ext_prod fun {B} {T} hB hT ↦ ?_⟩
  rw [Measure.map_apply hmap_meas (hB.prod hT),
    show (fun z : α × Θ ↦ (f z.1, z.2)) ⁻¹' (B ×ˢ T) = (f ⁻¹' B) ×ˢ T by ext z; simp,
    bayesJoint_apply_prod _ _ (hf hB) hT, bayesJoint_apply_prod _ _ hB hT]
  exact setLIntegral_congr_fun hT fun θ _ ↦ by rw [← Measure.map_apply hf hB, hmap θ]

private lemma measurePreserving_prefix_regExpInf (Q : Measure Θ) [IsProbabilityMeasure Q]
    (R : Kernel Θ (Ω₁ × ℝ)) [IsMarkovKernel R] (n : ℕ) :
    MeasurePreserving
      (fun z : ((ℕ → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ ↦ ((fun i : Fin n ↦ z.1.1 i, z.1.2), z.2))
      (regExpInf Q R) (regExpFin Q R n) := by
  have hres_n : Measurable (fun (x' : ℕ → Ω₁ × ℝ) (i : Fin n) ↦ x' i) :=
    measurable_pi_iff.2 fun i ↦ measurable_pi_apply (i : ℕ)
  have hp_meas : Measurable (fun p : (ℕ → Ω₁ × ℝ) × (Ω₁ × ℝ) ↦ (fun i : Fin n ↦ p.1 i, p.2)) :=
    (hres_n.comp measurable_fst).prodMk measurable_snd
  refine measurePreserving_bayesJoint_prod_map Q (Kernel.iidSample R ×ₖ R)
    (Kernel.finSample R n ×ₖ R) hp_meas fun θ ↦ ?_
  refine Measure.ext_prod fun {A'} {A₁₂} hA' hA₁₂ ↦ ?_
  rw [Measure.map_apply hp_meas (hA'.prod hA₁₂),
    show ((fun p : (ℕ → Ω₁ × ℝ) × (Ω₁ × ℝ) ↦ (fun i : Fin n ↦ p.1 i, p.2)) ⁻¹' (A' ×ˢ A₁₂)) =
      ((fun (x' : ℕ → Ω₁ × ℝ) (i : Fin n) ↦ x' i) ⁻¹' A') ×ˢ A₁₂ by ext p; simp,
    Kernel.prod_apply_prod, Kernel.prod_apply_prod, ← Kernel.map_apply' _ hres_n _ hA',
    Kernel.iidSample_map_finRestrict]

/-- **Lemma 1(i)**: for every $n \in \mathbb{N}$, the finite-sample Bayes regression estimator
$m_n^*(x'_{(n)}, x_1)$ equals $E_{\Pi_{\mathbb{N}}}(Y \mid \mathcal{A}'_{(n)})$
$\Pi_{\mathbb{N}}$-almost surely. -/
theorem bayesRegEstFin_ae_eq_condExp [StandardBorelSpace Θ] [Nonempty Θ]
    (Q : Measure Θ) [IsProbabilityMeasure Q] (R : Kernel Θ (Ω₁ × ℝ)) [IsMarkovKernel R]
    (hX₂ : Integrable (fun p : Θ × (Ω₁ × ℝ) ↦ p.2.2) (Q ⊗ₘ R)) (n : ℕ) :
    (fun z : ((ℕ → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ ↦
        bayesRegEstFin Q R n (fun i : Fin n ↦ z.1.1 i) z.1.2.1) =ᵐ[regExpInf Q R]
      (regExpInf Q R)[fun z ↦ jointParamRegCurve Q R z.2 z.1.2.1 |
        regPrefixFiltration Θ Ω₁ n] := by
  let hmp := measurePreserving_prefix_regExpInf Q R n
  let lift : (((ℕ → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ) → (((Fin n → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ) :=
    fun z ↦ ((fun i : Fin n ↦ z.1.1 i, z.1.2), z.2)
  have hY_int : Integrable
      (fun z : ((ℕ → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ ↦ jointParamRegCurve Q R z.2 z.1.2.1)
      (regExpInf Q R) :=
    (measurePreserving_obs_bayesJoint Q (Kernel.iidSample R) R).integrable_comp_of_integrable
      (integrable_jointParamRegCurve Q R hX₂)
  have h_fin := bayesRegEstGen_ae_eq_condExp Q (Kernel.finSample R n) R hX₂
  have h_fin_y_int : Integrable
      (fun w : ((Fin n → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ ↦ jointParamRegCurve Q R w.2 w.1.2.1)
      (regExpFin Q R n) :=
    (measurePreserving_obs_bayesJoint Q (Kernel.finSample R n) R).integrable_comp_of_integrable
      (integrable_jointParamRegCurve Q R hX₂)
  have h_fin_ce_int : Integrable
      (fun w : ((Fin n → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ ↦ bayesRegEstFin Q R n w.1.1 w.1.2.1)
      (regExpFin Q R n) := integrable_condExp.congr h_fin.symm
  have h_est_int : Integrable
      (fun z : ((ℕ → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ ↦ bayesRegEstFin Q R n (lift z).1.1 (lift z).1.2.1)
      (regExpInf Q R) := hmp.integrable_comp_of_integrable h_fin_ce_int
  refine ae_eq_condExp_of_forall_setIntegral_eq
    (Filtration.le (regPrefixFiltration Θ Ω₁) n) hY_int
    (fun _ _ _ ↦ h_est_int.integrableOn) ?_ ?_
  · rintro S ⟨B, hB, rfl⟩ _
    let π_fin : (((Fin n → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ) → (Fin n → Ω₁ × ℝ) × Ω₁ :=
      fun w ↦ (w.1.1, w.1.2.1)
    have hπ_fin_meas : Measurable π_fin :=
      (measurable_fst.comp measurable_fst).prodMk
        (measurable_fst.comp (measurable_snd.comp measurable_fst))
    have h_l1 : ∫ z in lift ⁻¹' (π_fin ⁻¹' B),
        bayesRegEstFin Q R n (lift z).1.1 (lift z).1.2.1 ∂(regExpInf Q R) =
        ∫ w in π_fin ⁻¹' B, bayesRegEstFin Q R n w.1.1 w.1.2.1 ∂(regExpFin Q R n) := by
      have h_est_fin_asm : AEStronglyMeasurable
          (fun w : ((Fin n → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ ↦ bayesRegEstFin Q R n w.1.1 w.1.2.1)
          ((regExpInf Q R).map lift) :=
        ((measurable_bayesRegEstFin Q R n).comp hπ_fin_meas).aestronglyMeasurable
      rw [← hmp.map_eq,
        setIntegral_map (hπ_fin_meas hB) h_est_fin_asm hmp.measurable.aemeasurable]
    have h_l2 : ∫ z in lift ⁻¹' (π_fin ⁻¹' B),
        jointParamRegCurve Q R (lift z).2 (lift z).1.2.1 ∂(regExpInf Q R) =
        ∫ w in π_fin ⁻¹' B, jointParamRegCurve Q R w.2 w.1.2.1 ∂(regExpFin Q R n) := by
      have hy_fin_meas : Measurable
          (fun w : ((Fin n → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ ↦ jointParamRegCurve Q R w.2 w.1.2.1) :=
        (measurable_jointParamRegCurve Q R).comp
          (measurable_snd.prodMk (measurable_fst.comp (measurable_snd.comp measurable_fst)))
      rw [← hmp.map_eq, setIntegral_map (hπ_fin_meas hB) hy_fin_meas.aestronglyMeasurable
        hmp.measurable.aemeasurable]
    change ∫ z in lift ⁻¹' (π_fin ⁻¹' B),
        bayesRegEstFin Q R n (lift z).1.1 (lift z).1.2.1 ∂(regExpInf Q R) =
      ∫ z in lift ⁻¹' (π_fin ⁻¹' B),
        jointParamRegCurve Q R (lift z).2 (lift z).1.2.1 ∂(regExpInf Q R)
    have h_fin' : (fun w : ((Fin n → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ ↦
        bayesRegEstFin Q R n w.1.1 w.1.2.1) =ᵐ[regExpFin Q R n]
        (regExpFin Q R n)[fun w ↦ jointParamRegCurve Q R w.2 w.1.2.1 |
          MeasurableSpace.comap
            (fun w : ((Fin n → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ ↦ (w.1.1, w.1.2.1)) inferInstance] :=
      h_fin
    rw [h_l1, h_l2,
      setIntegral_congr_ae (hπ_fin_meas hB) (h_fin'.mono fun _ h _ ↦ h),
      setIntegral_condExp
        (Measurable.comap_le (by fun_prop : Measurable
          fun w : ((Fin n → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ ↦ (w.1.1, w.1.2.1)))
        h_fin_y_int ⟨B, hB, rfl⟩]
  · exact ((measurable_bayesRegEstFin Q R n).comp
      (Measurable.of_comap_le le_rfl)).aestronglyMeasurable

/-- **Lemma 1(ii)**: the infinite-sample limit regression estimator $m_{\mathbb{N}}^*(x', x_1)$
equals $E_{\Pi_{\mathbb{N}}}(Y \mid \mathcal{A}'_{\mathbb{N}})$
$\Pi_{\mathbb{N}}$-almost surely. -/
theorem bayesRegEstInf_ae_eq_condExp [StandardBorelSpace Θ] [Nonempty Θ]
    (Q : Measure Θ) [IsProbabilityMeasure Q] (R : Kernel Θ (Ω₁ × ℝ)) [IsMarkovKernel R]
    (hX₂ : Integrable (fun p : Θ × (Ω₁ × ℝ) ↦ p.2.2) (Q ⊗ₘ R)) :
    (fun z : ((ℕ → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ ↦ bayesRegEstInf Q R z.1.1 z.1.2.1) =ᵐ[
      regExpInf Q R]
      (regExpInf Q R)[fun z ↦ jointParamRegCurve Q R z.2 z.1.2.1 | regInfSigma Θ Ω₁] :=
  bayesRegEstGen_ae_eq_condExp Q (Kernel.iidSample R) R hX₂

/-! ### Equations (15)–(16): Lévy Upward Convergence -/

/-- **Equation (15)**: Lévy upward almost-sure convergence
$\lim_n m_n^*(x'_{(n)}, x_1) = m_{\mathbb{N}}^*(x', x_1)$ $\Pi_{\mathbb{N}}$-almost surely. -/
theorem tendsto_ae_bayesRegEstFin_bayesRegEstInf [StandardBorelSpace Θ] [Nonempty Θ]
    (Q : Measure Θ) [IsProbabilityMeasure Q] (R : Kernel Θ (Ω₁ × ℝ)) [IsMarkovKernel R]
    (hX₂ : Integrable (fun p : Θ × (Ω₁ × ℝ) ↦ p.2.2) (Q ⊗ₘ R)) :
    ∀ᵐ z ∂(regExpInf Q R),
      Tendsto (fun n ↦ bayesRegEstFin Q R n (fun i : Fin n ↦ z.1.1 i) z.1.2.1)
        atTop (𝓝 (bayesRegEstInf Q R z.1.1 z.1.2.1)) := by
  let Y : ((ℕ → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ → ℝ := fun z ↦ jointParamRegCurve Q R z.2 z.1.2.1
  have h_all_n := ae_all_iff.2 (bayesRegEstFin_ae_eq_condExp Q R hX₂)
  have h_sup : (regExpInf Q R)[Y | ⨆ n, regPrefixFiltration Θ Ω₁ n] =ᵐ[regExpInf Q R]
      fun z ↦ bayesRegEstInf Q R z.1.1 z.1.2.1 := by
    rw [iSup_regPrefixFiltration_eq_regInfSigma]
    exact (bayesRegEstInf_ae_eq_condExp Q R hX₂).symm
  filter_upwards [tendsto_ae_condExp (ℱ := regPrefixFiltration Θ Ω₁) Y, h_all_n, h_sup]
    with z hz_tend hz_n hz_inf
  dsimp only [Y] at hz_tend
  rw [← hz_inf]; exact hz_tend.congr fun n ↦ (hz_n n).symm

/-- **Equation (16)** ($L^1$ seminorm form): convergence in $L^1(\Pi_{\mathbb{N}})$ of
$m_n^*(x'_{(n)}, x_1)$ to $m_{\mathbb{N}}^*(x', x_1)$. -/
theorem tendsto_eLpNorm_one_bayesRegEstFin_bayesRegEstInf [StandardBorelSpace Θ] [Nonempty Θ]
    (Q : Measure Θ) [IsProbabilityMeasure Q] (R : Kernel Θ (Ω₁ × ℝ)) [IsMarkovKernel R]
    (hX₂ : Integrable (fun p : Θ × (Ω₁ × ℝ) ↦ p.2.2) (Q ⊗ₘ R)) :
    Tendsto (fun n ↦ eLpNorm
      ((fun z : ((ℕ → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ ↦
        bayesRegEstFin Q R n (fun i : Fin n ↦ z.1.1 i) z.1.2.1) -
        fun z ↦ bayesRegEstInf Q R z.1.1 z.1.2.1) 1 (regExpInf Q R)) atTop (𝓝 0) := by
  let Y : ((ℕ → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ → ℝ := fun z ↦ jointParamRegCurve Q R z.2 z.1.2.1
  have h_sup : (regExpInf Q R)[Y | ⨆ n, regPrefixFiltration Θ Ω₁ n] =ᵐ[regExpInf Q R]
      fun z ↦ bayesRegEstInf Q R z.1.1 z.1.2.1 := by
    rw [iSup_regPrefixFiltration_eq_regInfSigma]; exact (bayesRegEstInf_ae_eq_condExp Q R hX₂).symm
  refine (tendsto_eLpNorm_condExp (ℱ := regPrefixFiltration Θ Ω₁) Y).congr fun n ↦
    eLpNorm_congr_ae ?_
  filter_upwards [bayesRegEstFin_ae_eq_condExp Q R hX₂ n, h_sup] with z hz_n hz_inf
  simp [Y, hz_n, hz_inf]

/-- **Equation (16)** (integral form): convergence to $0$ of
$\int |m_n^*(x'_{(n)}, x_1) - m_{\mathbb{N}}^*(x', x_1)|\,\mathrm{d}\Pi_{\mathbb{N}}$. -/
theorem tendsto_integral_abs_bayesRegEstFin_bayesRegEstInf [StandardBorelSpace Θ] [Nonempty Θ]
    (Q : Measure Θ) [IsProbabilityMeasure Q] (R : Kernel Θ (Ω₁ × ℝ)) [IsMarkovKernel R]
    (hX₂ : Integrable (fun p : Θ × (Ω₁ × ℝ) ↦ p.2.2) (Q ⊗ₘ R)) :
    Tendsto (fun n ↦ ∫ z,
      |bayesRegEstFin Q R n (fun i : Fin n ↦ z.1.1 i) z.1.2.1 -
        bayesRegEstInf Q R z.1.1 z.1.2.1| ∂(regExpInf Q R)) atTop (𝓝 0) := by
  have h_toReal : Tendsto (fun n ↦ (eLpNorm
      ((fun z : ((ℕ → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ ↦
        bayesRegEstFin Q R n (fun i : Fin n ↦ z.1.1 i) z.1.2.1) -
        fun z ↦ bayesRegEstInf Q R z.1.1 z.1.2.1) 1 (regExpInf Q R)).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
      (tendsto_eLpNorm_one_bayesRegEstFin_bayesRegEstInf Q R hX₂)
  refine h_toReal.congr fun n ↦ ?_
  have h_idx : Measurable (fun z : ((ℕ → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ ↦
      (fun i : Fin n ↦ z.1.1 i, z.1.2.1)) :=
    (measurable_pi_iff.2 fun i : Fin n ↦
      (measurable_pi_apply (i : ℕ)).comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_fst))
  have hsub_asm : AEStronglyMeasurable
      ((fun z : ((ℕ → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ ↦
          bayesRegEstFin Q R n (fun i : Fin n ↦ z.1.1 i) z.1.2.1) -
        fun z ↦ bayesRegEstInf Q R z.1.1 z.1.2.1) (regExpInf Q R) :=
    (((measurable_bayesRegEstFin Q R n).comp h_idx).sub
      ((measurable_bayesRegEstInf Q R).comp
        ((measurable_fst.comp measurable_fst).prodMk
          (measurable_fst.comp (measurable_snd.comp measurable_fst))))).aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_eNorm hsub_asm, ← integral_norm_eq_lintegral_eNorm hsub_asm]
  simp [Real.norm_eq_abs]

/-! ### Theorem 1(i)–(iii): Bayes Optimality, Strong Consistency, and Risk Convergence -/

private lemma toReal_eLpNorm_two_sq {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f : α → ℝ} (hf : MemLp f 2 μ) : (eLpNorm f 2 μ).toReal ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
    ENNReal.toReal_ofReal (by positivity), ← Real.rpow_natCast,
    ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity)]
  simp [ENNReal.toReal_ofNat, Real.norm_eq_abs, sq_abs]

private lemma memLp_jointParamRegCurve (Q : Measure Θ) [IsProbabilityMeasure Q]
    (R : Kernel Θ (Ω₁ × ℝ)) [IsMarkovKernel R]
    (hX₂_sq : MemLp (fun p : Θ × (Ω₁ × ℝ) ↦ p.2.2) 2 (Q ⊗ₘ R)) :
    MemLp (fun p : Θ × (Ω₁ × ℝ) ↦ jointParamRegCurve Q R p.1 p.2.1) 2 (Q ⊗ₘ R) := by
  have hmap_int : Integrable (Prod.snd : (Θ × Ω₁) × ℝ → ℝ)
      ((Q ⊗ₘ R).map fun p : Θ × (Ω₁ × ℝ) ↦ ((p.1, p.2.1), p.2.2)) :=
    (integrable_map_measure measurable_snd.aestronglyMeasurable
      (by fun_prop : Measurable _).aemeasurable).2 (hX₂_sq.integrable one_le_two)
  have hcd : (Q ⊗ₘ R)[fun p : Θ × (Ω₁ × ℝ) ↦ p.2.2 |
      MeasurableSpace.comap (fun p : Θ × (Ω₁ × ℝ) ↦ (p.1, p.2.1)) inferInstance] =ᵐ[Q ⊗ₘ R]
      fun p ↦ jointParamRegCurve Q R p.1 p.2.1 :=
    condExp_prod_ae_eq_integral_condDistrib' (by fun_prop) (by fun_prop) hmap_int
  exact (MemLp.condExp (m := MeasurableSpace.comap
      (fun p : Θ × (Ω₁ × ℝ) ↦ (p.1, p.2.1)) inferInstance)
    one_le_two hX₂_sq).ae_eq hcd

private lemma measurable_jointParamRegCurve_fin
    (Q : Measure Θ) [IsProbabilityMeasure Q] (R : Kernel Θ (Ω₁ × ℝ)) [IsMarkovKernel R] (n : ℕ) :
    Measurable (fun z : ((Fin n → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ ↦
      jointParamRegCurve Q R z.2 z.1.2.1) :=
  (measurable_jointParamRegCurve Q R).comp
    (measurable_snd.prodMk (measurable_fst.comp (measurable_snd.comp measurable_fst)))

private lemma measurable_bayesRegEstFin_fin [StandardBorelSpace Θ] [Nonempty Θ]
    (Q : Measure Θ) [IsProbabilityMeasure Q] (R : Kernel Θ (Ω₁ × ℝ)) [IsMarkovKernel R] (n : ℕ) :
    Measurable (fun z : ((Fin n → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ ↦
      bayesRegEstFin Q R n z.1.1 z.1.2.1) :=
  (measurable_bayesRegEstFin Q R n).comp ((measurable_fst.comp measurable_fst).prodMk
    (measurable_fst.comp (measurable_snd.comp measurable_fst)))

private lemma memLp_regExpFin_terms [StandardBorelSpace Θ] [Nonempty Θ]
    (Q : Measure Θ) [IsProbabilityMeasure Q] (R : Kernel Θ (Ω₁ × ℝ)) [IsMarkovKernel R]
    (hX₂_sq : MemLp (fun p : Θ × (Ω₁ × ℝ) ↦ p.2.2) 2 (Q ⊗ₘ R)) (n : ℕ) :
    MemLp (fun z : ((Fin n → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ ↦
        jointParamRegCurve Q R z.2 z.1.2.1) 2 (regExpFin Q R n) ∧
      MemLp (fun z : ((Fin n → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ ↦
        bayesRegEstFin Q R n z.1.1 z.1.2.1) 2 (regExpFin Q R n) := by
  have hU : MemLp (fun z : ((Fin n → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ ↦
      jointParamRegCurve Q R z.2 z.1.2.1) 2 (regExpFin Q R n) :=
    (memLp_jointParamRegCurve Q R hX₂_sq).comp_measurePreserving
      (measurePreserving_obs_bayesJoint Q (Kernel.finSample R n) R)
  refine ⟨hU, (MemLp.condExp (m := MeasurableSpace.comap
      (fun z : ((Fin n → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ ↦ (z.1.1, z.1.2.1)) inferInstance)
    one_le_two hU).ae_eq
    (bayesRegEstGen_ae_eq_condExp Q (Kernel.finSample R n) R (hX₂_sq.integrable one_le_two)).symm⟩

/-- **Theorem 1(i)** (Bochner squared-error Bayes optimality): under finite prior mean of
$E_\theta(X_2^2)$, the posterior predictive regression estimator $m_n^*(x', x_1)$ minimizes
squared-error Bayes risk $E_{\Pi_n}[(m_n(x', x_1) - r_\theta(x_1))^2]$ among all square-integrable
estimators $m_n$. -/
theorem bayesRegEstFin_bayes_optimality [StandardBorelSpace Θ] [Nonempty Θ]
    (Q : Measure Θ) [IsProbabilityMeasure Q] (R : Kernel Θ (Ω₁ × ℝ)) [IsMarkovKernel R]
    (hX₂_sq : MemLp (fun p : Θ × (Ω₁ × ℝ) ↦ p.2.2) 2 (Q ⊗ₘ R)) (n : ℕ)
    {m : (Fin n → Ω₁ × ℝ) → Ω₁ → ℝ} (hm_meas : Measurable (Function.uncurry m))
    (hm_int : Integrable (fun z : ((Fin n → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ ↦
      (m z.1.1 z.1.2.1 - jointParamRegCurve Q R z.2 z.1.2.1) ^ 2) (regExpFin Q R n)) :
    ∫ z, (bayesRegEstFin Q R n z.1.1 z.1.2.1 - jointParamRegCurve Q R z.2 z.1.2.1) ^ 2
        ∂(regExpFin Q R n) ≤
      ∫ z, (m z.1.1 z.1.2.1 - jointParamRegCurve Q R z.2 z.1.2.1) ^ 2
        ∂(regExpFin Q R n) := by
  let μ := regExpFin Q R n
  let U : (((Fin n → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ) → ℝ := fun z ↦ jointParamRegCurve Q R z.2 z.1.2.1
  let MStar : (((Fin n → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ) → ℝ :=
    fun z ↦ bayesRegEstFin Q R n z.1.1 z.1.2.1
  let M : (((Fin n → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ) → ℝ := fun z ↦ m z.1.1 z.1.2.1
  obtain ⟨hU_memLp, hMStar_memLp⟩ := memLp_regExpFin_terms Q R hX₂_sq n
  have hMStar_ae := bayesRegEstGen_ae_eq_condExp Q (Kernel.finSample R n) R
    (hX₂_sq.integrable one_le_two)
  have hM_meas : Measurable M := hm_meas.comp ((measurable_fst.comp measurable_fst).prodMk
    (measurable_fst.comp (measurable_snd.comp measurable_fst)))
  have hMU_memLp : MemLp (M - U) 2 μ := (memLp_two_iff_integrable_sq
    (hM_meas.sub (measurable_jointParamRegCurve_fin Q R n)).aestronglyMeasurable).2 hm_int
  have hM_memLp : MemLp M 2 μ := by simpa [M, U, sub_add_cancel] using hMU_memLp.add hU_memLp
  let ℱ := MeasurableSpace.comap
    (fun z : ((Fin n → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ ↦ (z.1.1, z.1.2.1)) inferInstance
  have hdiff_sm : StronglyMeasurable[ℱ] (M - MStar) :=
    ((hm_meas.comp (Measurable.of_comap_le le_rfl)).sub
      ((measurable_bayesRegEstFin Q R n).comp (Measurable.of_comap_le le_rfl))).stronglyMeasurable
  have hdiff_memLp : MemLp (M - MStar) 2 μ := hM_memLp.sub hMStar_memLp
  have hres_memLp : MemLp (MStar - U) 2 μ := hMStar_memLp.sub hU_memLp
  have hcross_int : Integrable (fun z ↦ (M z - MStar z) * (MStar z - U z)) μ :=
    hdiff_memLp.integrable_mul hres_memLp
  have hcross_zero : ∫ z, (M z - MStar z) * (MStar z - U z) ∂μ = 0 := by
    have h1 : Integrable ((M - MStar) * MStar) μ := hdiff_memLp.integrable_mul hMStar_memLp
    have h2 : Integrable ((M - MStar) * U) μ := hdiff_memLp.integrable_mul hU_memLp
    have h_sub : (fun z ↦ (M z - MStar z) * (MStar z - U z)) =
        fun z ↦ ((M - MStar) * MStar) z - ((M - MStar) * U) z := by ext z; simp; ring
    rw [h_sub, integral_sub h1 h2]
    have h_ce : ((M - MStar) * MStar) =ᵐ[μ] fun z ↦ (M - MStar) z * μ[U | ℱ] z := by
      filter_upwards [hMStar_ae] with z hz; exact congrArg ((M - MStar) z * ·) hz
    rw [integral_congr_ae h_ce, integral_mul_condExp (Measurable.comap_le (by fun_prop))
      hdiff_sm h2 (hU_memLp.integrable one_le_two)]
    simp only [Pi.mul_apply, sub_self]
  have h_decomp : (fun z ↦ (M z - U z) ^ 2) = fun z ↦ (MStar z - U z) ^ 2 +
      ((M z - MStar z) ^ 2 + 2 * ((M z - MStar z) * (MStar z - U z))) := by ext z; ring
  have h_sq1 : Integrable (fun z ↦ (MStar z - U z) ^ 2) μ :=
    (memLp_two_iff_integrable_sq hres_memLp.aestronglyMeasurable).1 hres_memLp
  have h_sq2 : Integrable (fun z ↦ (M z - MStar z) ^ 2) μ :=
    (memLp_two_iff_integrable_sq hdiff_memLp.aestronglyMeasurable).1 hdiff_memLp
  change ∫ z, (MStar z - U z) ^ 2 ∂μ ≤ ∫ z, (M z - U z) ^ 2 ∂μ
  rw [h_decomp, integral_add (f := fun z ↦ (MStar z - U z) ^ 2)
      (g := fun z ↦ (M z - MStar z) ^ 2 + 2 * ((M z - MStar z) * (MStar z - U z)))
      h_sq1 (h_sq2.add (hcross_int.const_mul 2)),
    integral_add (f := fun z ↦ (M z - MStar z) ^ 2)
      (g := fun z ↦ 2 * ((M z - MStar z) * (MStar z - U z)))
      h_sq2 (hcross_int.const_mul 2),
    integral_const_mul, hcross_zero]
  linarith [integral_nonneg (μ := μ) fun z ↦ sq_nonneg (M z - MStar z)]

/-- Extended-real squared-error Bayes optimality (without requiring integrability of the
competing estimator $m$). -/
theorem lintegral_sq_sub_bayesRegEstFin_le [StandardBorelSpace Θ] [Nonempty Θ]
    (Q : Measure Θ) [IsProbabilityMeasure Q] (R : Kernel Θ (Ω₁ × ℝ)) [IsMarkovKernel R]
    (hX₂_sq : MemLp (fun p : Θ × (Ω₁ × ℝ) ↦ p.2.2) 2 (Q ⊗ₘ R)) (n : ℕ)
    {m : (Fin n → Ω₁ × ℝ) → Ω₁ → ℝ} (hm_meas : Measurable (Function.uncurry m)) :
    ∫⁻ z, ENNReal.ofReal
          ((bayesRegEstFin Q R n z.1.1 z.1.2.1 - jointParamRegCurve Q R z.2 z.1.2.1) ^ 2)
        ∂(regExpFin Q R n) ≤
      ∫⁻ z, ENNReal.ofReal ((m z.1.1 z.1.2.1 - jointParamRegCurve Q R z.2 z.1.2.1) ^ 2)
        ∂(regExpFin Q R n) := by
  by_cases htop : ∫⁻ z,
      ENNReal.ofReal ((m z.1.1 z.1.2.1 - jointParamRegCurve Q R z.2 z.1.2.1) ^ 2)
      ∂(regExpFin Q R n) = ⊤
  · rw [htop]; exact le_top
  · have hM_meas : Measurable (fun z : ((Fin n → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ ↦ m z.1.1 z.1.2.1) :=
      hm_meas.comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_fst.comp (measurable_snd.comp measurable_fst)))
    have hm_int : Integrable (fun z : ((Fin n → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ ↦
        (m z.1.1 z.1.2.1 - jointParamRegCurve Q R z.2 z.1.2.1) ^ 2) (regExpFin Q R n) := by
      have h_sub_meas := hM_meas.sub (measurable_jointParamRegCurve_fin Q R n)
      refine ⟨(h_sub_meas.pow_const 2).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      have h_eq : (fun z : ((Fin n → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ ↦
          ‖(m z.1.1 z.1.2.1 - jointParamRegCurve Q R z.2 z.1.2.1) ^ 2‖ₑ) =
          fun z ↦ ENNReal.ofReal ((m z.1.1 z.1.2.1 - jointParamRegCurve Q R z.2 z.1.2.1) ^ 2) := by
        ext z; exact Real.eNorm_of_nonneg (sq_nonneg _)
      rw [h_eq]; exact lt_top_iff_ne_top.mpr htop
    obtain ⟨hU_memLp, hMStar_memLp⟩ := memLp_regExpFin_terms Q R hX₂_sq n
    have hMStar_int : Integrable (fun z : ((Fin n → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ ↦
        (bayesRegEstFin Q R n z.1.1 z.1.2.1 - jointParamRegCurve Q R z.2 z.1.2.1) ^ 2)
        (regExpFin Q R n) :=
      (memLp_two_iff_integrable_sq
        (hMStar_memLp.sub hU_memLp).aestronglyMeasurable).1 (hMStar_memLp.sub hU_memLp)
    rw [← ofReal_integral_eq_lintegral_ofReal hMStar_int (ae_of_all _ fun _ ↦ sq_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal hm_int (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (bayesRegEstFin_bayes_optimality Q R hX₂_sq n hm_meas hm_int)

private lemma measurePreserving_aug_regExpInf (Q : Measure Θ) [IsProbabilityMeasure Q]
    (R : Kernel Θ (Ω₁ × ℝ)) [IsMarkovKernel R] :
    MeasurePreserving (fun z : ((ℕ → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ ↦ (z.2, (z.1.1, z.1.2.1)))
      (regExpInf Q R) (Q ⊗ₘ (Kernel.iidSample R ×ₖ R.map Prod.fst)) := by
  let subProj : (((ℕ → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ) → (ℕ → Ω₁ × ℝ) × Ω₁ := fun z ↦ (z.1.1, z.1.2.1)
  have hsub_meas : Measurable subProj := (measurable_fst.comp measurable_fst).prodMk
    (measurable_fst.comp (measurable_snd.comp measurable_fst))
  refine ⟨measurable_snd.prodMk hsub_meas, Measure.ext_prod fun {T} {B} hT hB ↦ ?_⟩
  have h12 : ((regExpInf Q R).restrict (Prod.snd ⁻¹' T)).map subProj =
      ((Q ⊗ₘ (Kernel.iidSample R ×ₖ R.map Prod.fst)).restrict (Prod.fst ⁻¹' T)).map Prod.snd := by
    refine Measure.ext_prod fun {B'} {B₁} hB' hB₁ ↦ ?_
    rw [Measure.map_apply hsub_meas (hB'.prod hB₁), Measure.map_apply measurable_snd (hB'.prod hB₁),
      Measure.restrict_apply (hsub_meas (hB'.prod hB₁)),
      Measure.restrict_apply (measurable_snd (hB'.prod hB₁)),
      show (subProj ⁻¹' (B' ×ˢ B₁)) ∩ (Prod.snd ⁻¹' T) = (B' ×ˢ (B₁ ×ˢ Set.univ)) ×ˢ T by
        ext z; simp [subProj, Set.mem_prod, and_comm],
      show (Prod.snd ⁻¹' (B' ×ˢ B₁)) ∩ (Prod.fst ⁻¹' T) = T ×ˢ (B' ×ˢ B₁) by
        ext z; simp [Set.mem_prod, and_comm],
      regExpInf_def, bayesJoint_apply_prod _ _ (hB'.prod (hB₁.prod MeasurableSet.univ)) hT,
      Measure.compProd_apply_prod hT (hB'.prod hB₁)]
    refine setLIntegral_congr_fun hT fun θ _ ↦ ?_
    rw [Kernel.prod_apply_prod, Kernel.prod_apply_prod, Kernel.map_apply R measurable_fst θ,
      Measure.map_apply measurable_fst hB₁,
      show Prod.fst ⁻¹' B₁ = B₁ ×ˢ (Set.univ : Set ℝ) by ext x; simp]
  have heval := congrArg (fun ν : Measure ((ℕ → Ω₁ × ℝ) × Ω₁) ↦ ν B) h12
  rw [Measure.map_apply hsub_meas hB, Measure.map_apply measurable_snd hB,
    Measure.restrict_apply (hsub_meas hB), Measure.restrict_apply (measurable_snd hB)] at heval
  rw [Measure.map_apply (measurable_snd.prodMk hsub_meas) (hT.prod hB),
    show ((fun z : ((ℕ → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ ↦ (z.2, subProj z)) ⁻¹' (T ×ˢ B)) =
      (subProj ⁻¹' B) ∩ (Prod.snd ⁻¹' T) by ext z; simp [subProj, and_comm],
    show T ×ˢ B = (Prod.snd ⁻¹' B) ∩ (Prod.fst ⁻¹' T) by ext z; simp [and_comm], heval]

private lemma integrable_jointParamRegCurve_aug (Q : Measure Θ) [IsProbabilityMeasure Q]
    (R : Kernel Θ (Ω₁ × ℝ)) [IsMarkovKernel R]
    (hX₂ : Integrable (fun p : Θ × (Ω₁ × ℝ) ↦ p.2.2) (Q ⊗ₘ R)) :
    Integrable (fun p : Θ × (ℕ → Ω₁ × ℝ) × Ω₁ ↦ jointParamRegCurve Q R p.1 p.2.2)
      (Q ⊗ₘ (Kernel.iidSample R ×ₖ R.map Prod.fst)) := by
  have hmp := measurePreserving_aug_regExpInf Q R
  have hY_meas : Measurable (fun p : Θ × (ℕ → Ω₁ × ℝ) × Ω₁ ↦ jointParamRegCurve Q R p.1 p.2.2) :=
    (measurable_jointParamRegCurve Q R).comp
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  rw [← hmp.map_eq, integrable_map_measure hY_meas.aestronglyMeasurable
    hmp.measurable.aemeasurable, regExpInf_def]
  exact (measurePreserving_obs_bayesJoint Q (Kernel.iidSample R) R).integrable_comp_of_integrable
    (integrable_jointParamRegCurve Q R hX₂)

private lemma condExp_aug_ae_eq_bayesRegEstFin [StandardBorelSpace Θ] [Nonempty Θ]
    (Q : Measure Θ) [IsProbabilityMeasure Q] (R : Kernel Θ (Ω₁ × ℝ)) [IsMarkovKernel R]
    (hX₂ : Integrable (fun p : Θ × (Ω₁ × ℝ) ↦ p.2.2) (Q ⊗ₘ R)) (n : ℕ) :
    (fun p : Θ × (ℕ → Ω₁ × ℝ) × Ω₁ ↦ bayesRegEstFin Q R n (fun i : Fin n ↦ p.2.1 i) p.2.2)
      =ᵐ[Q ⊗ₘ (Kernel.iidSample R ×ₖ R.map Prod.fst)]
      (Q ⊗ₘ (Kernel.iidSample R ×ₖ R.map Prod.fst))[
        fun p : Θ × (ℕ → Ω₁ × ℝ) × Ω₁ ↦ jointParamRegCurve Q R p.1 p.2.2 |
        augPrefixFiltration Θ (Ω₁ × ℝ) Ω₁ n] := by
  set μ_aug := Q ⊗ₘ (Kernel.iidSample R ×ₖ R.map Prod.fst)
  let proj : (((ℕ → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ) → Θ × (ℕ → Ω₁ × ℝ) × Ω₁ :=
    fun z ↦ (z.2, (z.1.1, z.1.2.1))
  let Y₀ : Θ × (ℕ → Ω₁ × ℝ) × Ω₁ → ℝ := fun p ↦ jointParamRegCurve Q R p.1 p.2.2
  have hmp : MeasurePreserving proj (regExpInf Q R) μ_aug := measurePreserving_aug_regExpInf Q R
  have hY₀_meas : Measurable Y₀ := (measurable_jointParamRegCurve Q R).comp
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hY₀_int : Integrable Y₀ μ_aug := integrable_jointParamRegCurve_aug Q R hX₂
  let g_n : Θ × (ℕ → Ω₁ × ℝ) × Ω₁ → ℝ :=
    fun p ↦ bayesRegEstFin Q R n (fun i : Fin n ↦ p.2.1 i) p.2.2
  have h_proj_n : Measurable (fun p : Θ × (ℕ → Ω₁ × ℝ) × Ω₁ ↦ (fun i : Fin n ↦ p.2.1 i, p.2.2)) :=
    (measurable_pi_iff.2 fun i : Fin n ↦
      (measurable_pi_apply (i : ℕ)).comp (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd)
  have hg_meas : Measurable g_n := (measurable_bayesRegEstFin Q R n).comp h_proj_n
  have hg_int : Integrable g_n μ_aug := by
    have h1 := integrable_condExp.congr (bayesRegEstFin_ae_eq_condExp Q R hX₂ n).symm
    rw [← hmp.map_eq]
    exact (integrable_map_measure hg_meas.aestronglyMeasurable hmp.measurable.aemeasurable).2 h1
  refine ae_eq_condExp_of_forall_setIntegral_eq
    (Filtration.le (augPrefixFiltration Θ (Ω₁ × ℝ) Ω₁) n) hY₀_int
    (fun _ _ _ ↦ hg_int.integrableOn) ?_
    ((measurable_bayesRegEstFin Q R n).comp (Measurable.of_comap_le le_rfl)).aestronglyMeasurable
  rintro S ⟨B, hB, rfl⟩ _
  have h_proj_inf_n : Measurable
      (fun z : ((ℕ → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ ↦ (fun i : Fin n ↦ z.1.1 i, z.1.2.1)) :=
    (measurable_pi_iff.2 fun i : Fin n ↦
      (measurable_pi_apply (i : ℕ)).comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_fst))
  have hY_inf_int : Integrable
      (fun z : ((ℕ → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ ↦ jointParamRegCurve Q R z.2 z.1.2.1)
      (bayesJoint Q (Kernel.iidSample R ×ₖ R)) :=
    (measurePreserving_obs_bayesJoint Q (Kernel.iidSample R) R).integrable_comp_of_integrable
      (integrable_jointParamRegCurve Q R hX₂)
  rw [← hmp.map_eq,
    setIntegral_map (h_proj_n hB) hg_meas.aestronglyMeasurable hmp.measurable.aemeasurable,
    setIntegral_map (h_proj_n hB) hY₀_meas.aestronglyMeasurable hmp.measurable.aemeasurable]
  change ∫ z in (fun z : ((ℕ → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ ↦ (fun i : Fin n ↦ z.1.1 i, z.1.2.1)) ⁻¹' B,
    bayesRegEstFin Q R n (fun i : Fin n ↦ z.1.1 i) z.1.2.1 ∂(regExpInf Q R) =
    ∫ z in (fun z : ((ℕ → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ ↦ (fun i : Fin n ↦ z.1.1 i, z.1.2.1)) ⁻¹' B,
      jointParamRegCurve Q R z.2 z.1.2.1 ∂(regExpInf Q R)
  rw [setIntegral_congr_ae (h_proj_inf_n hB)
      ((bayesRegEstFin_ae_eq_condExp Q R hX₂ n).mono fun _ h _ ↦ h),
    regExpInf_def,
    setIntegral_condExp (Filtration.le (regPrefixFiltration Θ Ω₁) n) hY_inf_int ⟨B, hB, rfl⟩]

/-- **Theorem 1(ii)** (strong consistency): on standard Borel spaces $(\Omega_1, \mathcal{A}_1)$
and $\Theta$ with an injective sampling kernel $R$, when $E_\theta(X_2^2)$ has finite prior mean,
$m_n^*(x'_{(n)}, x_1)$ converges to $r_\theta(x_1)$ $R_\theta^{\mathbb{N}}$-almost surely for
$Q$-almost every $\theta$ and $R_\theta^{p_1}$-almost every $x_1$, for $(Q \otimes R^{p_1})$-almost
every $(\theta, x_1)$, and $\Pi_{\mathbb{N}}$-almost surely, and
$m_{\mathbb{N}}^*(x', x_1) = r_\theta(x_1)$ $\Pi_{\mathbb{N}}$-almost surely. -/
theorem bayesRegEstFin_strong_consistency [StandardBorelSpace Θ] [Nonempty Θ]
    [StandardBorelSpace Ω₁] (Q : Measure Θ) [IsProbabilityMeasure Q]
    (R : Kernel Θ (Ω₁ × ℝ)) [IsMarkovKernel R] (hR : Function.Injective R)
    (hX₂_sq : MemLp (fun p : Θ × (Ω₁ × ℝ) ↦ p.2.2) 2 (Q ⊗ₘ R)) :
    (∀ᵐ θ ∂Q, ∀ᵐ x₁ ∂((R θ).map Prod.fst), ∀ᵐ x' ∂(Kernel.iidSample R θ),
      Tendsto (fun n ↦ bayesRegEstFin Q R n (fun i : Fin n ↦ x' i) x₁)
        atTop (𝓝 (regCurve R θ x₁))) ∧
    (∀ᵐ p ∂(Q ⊗ₘ (R.map Prod.fst)), ∀ᵐ x' ∂(Kernel.iidSample R p.1),
      Tendsto (fun n ↦ bayesRegEstFin Q R n (fun i : Fin n ↦ x' i) p.2)
        atTop (𝓝 (jointParamRegCurve Q R p.1 p.2))) ∧
    (∀ᵐ z ∂(regExpInf Q R),
      Tendsto (fun n ↦ bayesRegEstFin Q R n (fun i : Fin n ↦ z.1.1 i) z.1.2.1)
        atTop (𝓝 (jointParamRegCurve Q R z.2 z.1.2.1))) ∧
    ((fun z : ((ℕ → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ ↦ bayesRegEstInf Q R z.1.1 z.1.2.1) =ᵐ[
      regExpInf Q R] fun z ↦ jointParamRegCurve Q R z.2 z.1.2.1) := by
  have : IsMarkovKernel (R.map Prod.fst) := Kernel.IsMarkovKernel.map R measurable_fst
  have hX₂ := hX₂_sq.integrable one_le_two
  set μ_aug := Q ⊗ₘ (Kernel.iidSample R ×ₖ R.map Prod.fst)
  let Y₀ : Θ × Ω₁ → ℝ := Function.uncurry (jointParamRegCurve Q R)
  have hY₀_meas : Measurable Y₀ := measurable_jointParamRegCurve Q R
  have hmp : MeasurePreserving
      (fun z : ((ℕ → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ ↦ (z.2, (z.1.1, z.1.2.1)))
      (regExpInf Q R) μ_aug := measurePreserving_aug_regExpInf Q R
  have hY₀_int : Integrable (fun p : Θ × (ℕ → Ω₁ × ℝ) × Ω₁ ↦ Y₀ (p.1, p.2.2)) μ_aug :=
    integrable_jointParamRegCurve_aug Q R hX₂
  have h_tend_aug : ∀ᵐ p ∂μ_aug,
      Tendsto (fun n ↦ bayesRegEstFin Q R n (fun i : Fin n ↦ p.2.1 i) p.2.2)
        atTop (𝓝 (jointParamRegCurve Q R p.1 p.2.2)) := by
    filter_upwards [tendsto_ae_condExp_iidSample_prod hR (R.map Prod.fst) Q hY₀_meas hY₀_int,
      ae_all_iff.2 (condExp_aug_ae_eq_bayesRegEstFin Q R hX₂)] with p hp_d hp_eq
    exact hp_d.congr fun n ↦ (hp_eq n).symm
  let reorder : Θ × (ℕ → Ω₁ × ℝ) × Ω₁ → (Θ × Ω₁) × (ℕ → Ω₁ × ℝ) := fun p ↦ ((p.1, p.2.2), p.2.1)
  have hreorder_meas : Measurable reorder :=
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd)).prodMk
      (measurable_fst.comp measurable_snd)
  let κ_iid : Kernel (Θ × Ω₁) (ℕ → Ω₁ × ℝ) := (Kernel.iidSample R).comap Prod.fst measurable_fst
  have hmap_reorder : μ_aug.map reorder = (Q ⊗ₘ (R.map Prod.fst)) ⊗ₘ κ_iid := by
    refine Measure.ext_prod fun {A} {B} hA hB ↦ ?_
    let ν₁ : Measure (Θ × Ω₁) :=
      (μ_aug.restrict (reorder ⁻¹' (Set.univ ×ˢ B))).map (fun p ↦ (p.1, p.2.2))
    let ν₂ : Measure (Θ × Ω₁) := (Q ⊗ₘ (R.map Prod.fst)).withDensity (fun q ↦ κ_iid q B)
    have hproj_meas : Measurable (fun p : Θ × (ℕ → Ω₁ × ℝ) × Ω₁ ↦ (p.1, p.2.2)) :=
      measurable_fst.prodMk (measurable_snd.comp measurable_snd)
    have h12 : ν₁ = ν₂ := by
      refine Measure.ext_prod fun {T} {A₁} hT hA₁ ↦ ?_
      dsimp only [ν₁, ν₂]
      rw [Measure.map_apply hproj_meas (hT.prod hA₁),
        Measure.restrict_apply (hproj_meas (hT.prod hA₁)), withDensity_apply _ (hT.prod hA₁),
        Measure.setLIntegral_compProd (κ_iid.measurable_coe hB) hT hA₁,
        show ((fun p : Θ × (ℕ → Ω₁ × ℝ) × Ω₁ ↦ (p.1, p.2.2)) ⁻¹' (T ×ˢ A₁)) ∩
          (reorder ⁻¹' (Set.univ ×ˢ B)) = T ×ˢ (B ×ˢ A₁) by
          ext p; simp [reorder, Set.mem_prod, and_assoc, and_comm],
        Measure.compProd_apply_prod hT (hB.prod hA₁)]
      refine setLIntegral_congr_fun hT fun θ _ ↦ ?_
      dsimp only [κ_iid, Kernel.comap_apply]
      rw [Kernel.prod_apply_prod, setLIntegral_const, mul_comm]
    have heval := congrArg (fun ν : Measure (Θ × Ω₁) ↦ ν A) h12
    dsimp only [ν₁, ν₂] at heval
    rw [Measure.map_apply hproj_meas hA, Measure.restrict_apply (hproj_meas hA),
      withDensity_apply _ hA, ← Measure.compProd_apply_prod hA hB] at heval
    rw [Measure.map_apply hreorder_meas (hA.prod hB),
      show reorder ⁻¹' (A ×ˢ B) =
        ((fun p : Θ × (ℕ → Ω₁ × ℝ) × Ω₁ ↦ (p.1, p.2.2)) ⁻¹' A) ∩ (reorder ⁻¹' (Set.univ ×ˢ B)) by
        ext p; simp [reorder], heval]
  have h_set_meas : MeasurableSet {q : (Θ × Ω₁) × (ℕ → Ω₁ × ℝ) |
      Tendsto (fun n ↦ bayesRegEstFin Q R n (fun i : Fin n ↦ q.2 i) q.1.2)
        atTop (𝓝 (jointParamRegCurve Q R q.1.1 q.1.2))} := by
    refine MeasureTheory.measurableSet_tendsto_fun (fun n ↦ ?_)
      ((measurable_jointParamRegCurve Q R).comp
        ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_fst)))
    have h_q_proj : Measurable
        (fun q : (Θ × Ω₁) × (ℕ → Ω₁ × ℝ) ↦ (fun i : Fin n ↦ q.2 i, q.1.2)) :=
      (measurable_pi_iff.2 fun i : Fin n ↦
        (measurable_pi_apply (i : ℕ)).comp measurable_snd).prodMk
        (measurable_snd.comp measurable_fst)
    exact (measurable_bayesRegEstFin Q R n).comp h_q_proj
  have h_prod_ae : ∀ᵐ p ∂(Q ⊗ₘ (R.map Prod.fst)), ∀ᵐ x' ∂(Kernel.iidSample R p.1),
      Tendsto (fun n ↦ bayesRegEstFin Q R n (fun i : Fin n ↦ x' i) p.2)
        atTop (𝓝 (jointParamRegCurve Q R p.1 p.2)) := by
    have h_re : ∀ᵐ q ∂((Q ⊗ₘ (R.map Prod.fst)) ⊗ₘ κ_iid),
        Tendsto (fun n ↦ bayesRegEstFin Q R n (fun i : Fin n ↦ q.2 i) q.1.2)
          atTop (𝓝 (jointParamRegCurve Q R q.1.1 q.1.2)) := by
      rw [← hmap_reorder, ae_map_iff hreorder_meas.aemeasurable h_set_meas]; exact h_tend_aug
    exact (Measure.ae_compProd_iff h_set_meas).1 h_re
  let S_compl : Set ((Θ × Ω₁) × (ℕ → Ω₁ × ℝ)) :=
    {q | ¬ Tendsto (fun n ↦ bayesRegEstFin Q R n (fun i : Fin n ↦ q.2 i) q.1.2)
      atTop (𝓝 (jointParamRegCurve Q R q.1.1 q.1.2))}
  have h_set_meas2 : MeasurableSet {p : Θ × Ω₁ | ∀ᵐ x' ∂(Kernel.iidSample R p.1),
      Tendsto (fun n ↦ bayesRegEstFin Q R n (fun i : Fin n ↦ x' i) p.2)
        atTop (𝓝 (jointParamRegCurve Q R p.1 p.2))} := by
    have h_eq : {p : Θ × Ω₁ | ∀ᵐ x' ∂(Kernel.iidSample R p.1),
        Tendsto (fun n ↦ bayesRegEstFin Q R n (fun i : Fin n ↦ x' i) p.2)
          atTop (𝓝 (jointParamRegCurve Q R p.1 p.2))} =
        {p : Θ × Ω₁ | κ_iid p (Prod.mk p ⁻¹' S_compl) = 0} := by
      ext p; simp only [ae_iff, κ_iid, S_compl, Kernel.comap_apply, Set.mem_ofPred_eq]; rfl
    rw [h_eq]
    exact measurableSet_eq_fun
      (Kernel.measurable_kernel_prodMk_left h_set_meas.compl) measurable_const
  have h_iter : ∀ᵐ θ ∂Q, ∀ᵐ x₁ ∂((R θ).map Prod.fst), ∀ᵐ x' ∂(Kernel.iidSample R θ),
      Tendsto (fun n ↦ bayesRegEstFin Q R n (fun i : Fin n ↦ x' i) x₁)
        atTop (𝓝 (regCurve R θ x₁)) := by
    filter_upwards [(Measure.ae_compProd_iff h_set_meas2).1 h_prod_ae,
      jointParamRegCurve_ae_eq_regCurve Q R] with θ hθ1 hθ2
    rw [Kernel.map_apply R measurable_fst θ] at hθ1
    filter_upwards [hθ1, hθ2] with x₁ hx₁1 hx₁2; rwa [← hx₁2]
  have h_inf_ae : ∀ᵐ z ∂(regExpInf Q R),
      Tendsto (fun n ↦ bayesRegEstFin Q R n (fun i : Fin n ↦ z.1.1 i) z.1.2.1)
        atTop (𝓝 (jointParamRegCurve Q R z.2 z.1.2.1)) := by
    rw [← hmp.map_eq] at h_tend_aug; exact ae_of_ae_map hmp.measurable.aemeasurable h_tend_aug
  have h_limit_eq : (fun z : ((ℕ → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ ↦
      bayesRegEstInf Q R z.1.1 z.1.2.1) =ᵐ[regExpInf Q R]
      fun z ↦ jointParamRegCurve Q R z.2 z.1.2.1 := by
    filter_upwards [tendsto_ae_bayesRegEstFin_bayesRegEstInf Q R hX₂, h_inf_ae] with z hz1 hz2
    exact tendsto_nhds_unique hz1 hz2
  exact ⟨h_iter, h_prod_ae, h_inf_ae, h_limit_eq⟩

/-- **Theorem 1(iii)** (Bayes risk convergence to $0$): under the hypotheses of Theorem 1,
the Bayes risk of $m_n^*$ converges to $0$ for both the $L^1$-loss and the $L^1$-squared loss
under $\Pi_{\mathbb{N}}$, and the finite-horizon Bayes risk under $\Pi_n$ also converges to $0$. -/
theorem tendsto_bayesRisk_bayesRegEstFin [StandardBorelSpace Θ] [Nonempty Θ]
    [StandardBorelSpace Ω₁] (Q : Measure Θ) [IsProbabilityMeasure Q]
    (R : Kernel Θ (Ω₁ × ℝ)) [IsMarkovKernel R] (hR : Function.Injective R)
    (hX₂_sq : MemLp (fun p : Θ × (Ω₁ × ℝ) ↦ p.2.2) 2 (Q ⊗ₘ R)) :
    Tendsto (fun n ↦ ∫ z,
        |bayesRegEstFin Q R n (fun i : Fin n ↦ z.1.1 i) z.1.2.1 -
          jointParamRegCurve Q R z.2 z.1.2.1| ∂(regExpInf Q R)) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ ∫ z,
        (bayesRegEstFin Q R n (fun i : Fin n ↦ z.1.1 i) z.1.2.1 -
          jointParamRegCurve Q R z.2 z.1.2.1) ^ 2 ∂(regExpInf Q R)) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ ∫ z,
        (bayesRegEstFin Q R n z.1.1 z.1.2.1 -
          jointParamRegCurve Q R z.2 z.1.2.1) ^ 2 ∂(regExpFin Q R n)) atTop (𝓝 0) := by
  have : IsMarkovKernel (R.map Prod.fst) := Kernel.IsMarkovKernel.map R measurable_fst
  have hX₂ := hX₂_sq.integrable one_le_two
  have h_k1 : Tendsto (fun n ↦ ∫ z,
      |bayesRegEstFin Q R n (fun i : Fin n ↦ z.1.1 i) z.1.2.1 -
        jointParamRegCurve Q R z.2 z.1.2.1| ∂(regExpInf Q R)) atTop (𝓝 0) := by
    refine (tendsto_integral_abs_bayesRegEstFin_bayesRegEstInf Q R hX₂).congr fun n ↦
      integral_congr_ae ?_
    filter_upwards [(bayesRegEstFin_strong_consistency Q R hR hX₂_sq).2.2.2] with z hz
    simp [hz]
  set μ_aug := Q ⊗ₘ (Kernel.iidSample R ×ₖ R.map Prod.fst)
  let Y₀ : Θ × Ω₁ → ℝ := Function.uncurry (jointParamRegCurve Q R)
  have hY₀_meas : Measurable Y₀ := measurable_jointParamRegCurve Q R
  have hmp : MeasurePreserving
      (fun z : ((ℕ → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ ↦ (z.2, (z.1.1, z.1.2.1)))
      (regExpInf Q R) μ_aug := measurePreserving_aug_regExpInf Q R
  have hY₀_memLp : MemLp (fun p : Θ × (ℕ → Ω₁ × ℝ) × Ω₁ ↦ Y₀ (p.1, p.2.2)) 2 μ_aug := by
    have hY_aug_meas : Measurable (fun p : Θ × (ℕ → Ω₁ × ℝ) × Ω₁ ↦ Y₀ (p.1, p.2.2)) :=
      hY₀_meas.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    rw [← hmp.map_eq, memLp_map_measure_iff hY_aug_meas.aestronglyMeasurable
      hmp.measurable.aemeasurable, regExpInf_def]
    exact (memLp_jointParamRegCurve Q R hX₂_sq).comp_measurePreserving
      (measurePreserving_obs_bayesJoint Q (Kernel.iidSample R) R)
  set diff_aug : ℕ → Θ × (ℕ → Ω₁ × ℝ) × Ω₁ → ℝ := fun n ↦
    μ_aug[fun p' : Θ × (ℕ → Ω₁ × ℝ) × Ω₁ ↦ Y₀ (p'.1, p'.2.2) |
      augPrefixFiltration Θ (Ω₁ × ℝ) Ω₁ n] - fun p ↦ Y₀ (p.1, p.2.2)
  have h_aug_map : ∀ n,
      (fun p : Θ × (ℕ → Ω₁ × ℝ) × Ω₁ ↦ bayesRegEstFin Q R n (fun i : Fin n ↦ p.2.1 i) p.2.2)
        =ᵐ[(regExpInf Q R).map
          (fun z : ((ℕ → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ ↦ (z.2, (z.1.1, z.1.2.1)))]
        μ_aug[fun p : Θ × (ℕ → Ω₁ × ℝ) × Ω₁ ↦ jointParamRegCurve Q R p.1 p.2.2 |
          augPrefixFiltration Θ (Ω₁ × ℝ) Ω₁ n] := fun n ↦ by
    rw [hmp.map_eq]; exact condExp_aug_ae_eq_bayesRegEstFin Q R hX₂ n
  have h_k2_inf : Tendsto (fun n ↦ ∫ z,
      (bayesRegEstFin Q R n (fun i : Fin n ↦ z.1.1 i) z.1.2.1 -
        jointParamRegCurve Q R z.2 z.1.2.1) ^ 2 ∂(regExpInf Q R)) atTop (𝓝 0) := by
    have h_tr : Tendsto (fun n ↦ (eLpNorm (diff_aug n) 2 μ_aug).toReal) atTop (𝓝 0) :=
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
        (tendsto_eLpNorm_two_condExp_iidSample_prod hR (R.map Prod.fst) Q hY₀_meas hY₀_memLp)
    refine (by simpa using h_tr.pow 2 :
      Tendsto (fun n ↦ ((eLpNorm (diff_aug n) 2 μ_aug).toReal) ^ 2) atTop (𝓝 0)).congr fun n ↦ ?_
    have h_mem_diff : MemLp (diff_aug n) 2 μ_aug :=
      (MemLp.condExp (m := augPrefixFiltration Θ (Ω₁ × ℝ) Ω₁ n) one_le_two hY₀_memLp).sub
        hY₀_memLp
    have h_sq_int := (memLp_two_iff_integrable_sq h_mem_diff.aestronglyMeasurable).1 h_mem_diff
    rw [toReal_eLpNorm_two_sq μ_aug h_mem_diff, ← hmp.map_eq,
      integral_map hmp.measurable.aemeasurable (hmp.map_eq ▸ h_sq_int.aestronglyMeasurable)]
    refine integral_congr_ae ?_
    filter_upwards [ae_of_ae_map hmp.measurable.aemeasurable (h_aug_map n)] with z hz
    simp [diff_aug, Y₀, hz]
  have h_k2_fin : Tendsto (fun n ↦ ∫ z,
      (bayesRegEstFin Q R n z.1.1 z.1.2.1 -
        jointParamRegCurve Q R z.2 z.1.2.1) ^ 2 ∂(regExpFin Q R n)) atTop (𝓝 0) := by
    refine h_k2_inf.congr fun n ↦ ?_
    have hmp_lift := measurePreserving_prefix_regExpInf Q R n
    have h_fn_meas : Measurable (fun z : ((Fin n → Ω₁ × ℝ) × (Ω₁ × ℝ)) × Θ ↦
        (bayesRegEstFin Q R n z.1.1 z.1.2.1 - jointParamRegCurve Q R z.2 z.1.2.1) ^ 2) :=
      ((measurable_bayesRegEstFin_fin Q R n).sub
        (measurable_jointParamRegCurve_fin Q R n)).pow_const 2
    rw [← hmp_lift.map_eq, integral_map hmp_lift.measurable.aemeasurable
      (hmp_lift.map_eq ▸ h_fn_meas.aestronglyMeasurable)]
  exact ⟨h_k1, h_k2_inf, h_k2_fin⟩

end RegressionDefs

end Papers.arxiv_2207_09573
