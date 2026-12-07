module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Ariel Caticha, "Entropic Dynamics and Quantum \"Measurement\"", arXiv:2208.02156 (v1),
   https://arxiv.org/abs/2208.02156. Original paper copyright (c) 2022 Ariel Caticha, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Kernel.Composition.CompProd
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.WithDensity

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Ontological Models and Entropic Dynamics Evasion of No-Go Theorems (`arXiv:2208.02156`, Section 5)

This module formalizes Section 5 (*"Evading the no-go theorems"*) of Ariel Caticha, *Entropic
Dynamics and Quantum "Measurement"* (`arXiv:2208.02156v1`, `main.tex:521–677`):

1. **Prepare-and-measure stochastic channels and marginalization (`Eqs. (24)–(25)`)**:
   `PrepareMeasureChannel Prep Meas Ontic Outcome` packages Markov kernels
   `onticGivenPM : Kernel (Prep × Meas) Ontic` ($p(\lambda_i \mid \mathcal{M}, \mathcal{P})$) and
   `responseGivenPML : Kernel ((Prep × Meas) × Ontic) Outcome`
   ($p(k \mid \mathcal{M}, \mathcal{P}, \lambda_i)$), together with `jointPM`
   ($p(k, \lambda_i \mid \mathcal{M}, \mathcal{P})$) and `outcomeMarginal`
   ($p(k \mid \mathcal{M}, \mathcal{P})$), proving the disintegration identity
   `outcomeMarginal_apply`.
2. **Bell causality and Harrigan–Spekkens ontological response (`Eqs. (26)–(27)`)**:
   `IsBellCausal` ($p(\lambda_i \mid \mathcal{M}, \mathcal{P}) = p(\lambda_i \mid \mathcal{P})$),
   `IsOntologicalResponse` ($p(k \mid \mathcal{M}, \mathcal{P}, \lambda_i) = p(k \mid \mathcal{M},
   \lambda_i)$), and `harrigan_spekkens_mutuallySingular_of_distinguishable` proving that any
   ontological channel reproducing a deterministic outcome contrast ($1$ vs $0$) must assign
   mutually singular ontic distributions to the two preparations ($\psi$-ontic).
3. **de Broglie–Bohm channel vs. Entropic Dynamics channel (`Eqs. (28)–(31)`)**:
   - `bohmianChannel`: including $\psi$ in the ontic state satisfies both `IsBellCausal` and
     `IsOntologicalResponse`.
   - `entropicDynamicsChannel`: factoring preparation information through an epistemic wave
     function map `epistemicWave : Prep → Wave` so that
     $p(\lambda_i \mid \mathcal{M}, \mathcal{P}) = p(\lambda_i \mid \psi(\mathcal{P})) =
     |\Psi_{\psi(\mathcal{P})}(\lambda_i)|^2$ and $p(k \mid \mathcal{M}, \mathcal{P}, \lambda_i) =
     p(k \mid \mathcal{M}, \psi(\mathcal{P}))$ satisfies `IsBellCausal`, reproduces quantum outcome
     statistics (`entropicDynamicsChannel_outcomeMarginal_eq`), and violates
     `IsOntologicalResponse` whenever two preparations induce distinct Born distributions
     (`not_isOntologicalResponse_entropicDynamicsChannel`).
   - `psiEpistemic_orthogonal_overlap_witness`: explicit $L^2(\mathbb{R}, \mathbb{C})$ construction
     showing two orthogonal normalized states $\psi_0 = \mathbf{1}_{[0, 1]}$ and
     $\psi_1 = \mathbf{1}_{[0, 1/2]} - \mathbf{1}_{(1/2, 1]}$ whose Entropic Dynamics position
     distributions are identical (hence not mutually singular), demonstrating why Entropic
     Dynamics evades ontological-model no-go theorems.

## Source correspondence

Corresponds to `main.tex`, Section 5 (lines 521–677):
- Equations (24)–(25) (lines 547–559):
  `PrepareMeasureChannel`, `PrepareMeasureChannel.jointPM`,
  `PrepareMeasureChannel.outcomeMarginal`, `PrepareMeasureChannel.outcomeMarginal_apply`.
- Equation (26) (line 567): `PrepareMeasureChannel.IsBellCausal`,
  `PrepareMeasureChannel.isBellCausal_iff_exists_prior`.
- Equation (27) (line 581):
  `PrepareMeasureChannel.IsOntologicalResponse`,
  `PrepareMeasureChannel.isOntologicalResponse_iff_exists_response`,
  `harrigan_spekkens_mutuallySingular_of_distinguishable`.
- Equation (28) (line 587): `bohmianChannel`,
  `bohmianChannel_isBellCausal`, `bohmianChannel_isOntologicalResponse`.
- Equations (29)–(31) (lines 612–630): `entropicDynamicsChannel`,
  `entropicDynamicsChannel_onticGivenPM_apply`, `entropicDynamicsChannel_responseGivenPML_apply`,
  `entropicDynamicsChannel_isBellCausal`, `entropicDynamicsChannel_outcomeMarginal_eq`,
  `not_isOntologicalResponse_entropicDynamicsChannel`, `psiEpistemic_orthogonal_overlap_witness`.

## Formalization notes

None in Section 5.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2208_02156

section PrepareMeasureFramework

/-- Prepare-and-measure stochastic channel (`Eqs. (24)–(25)`, `main.tex:537–559`) linking a
preparation procedure $\mathcal{P}$, a measurement choice $\mathcal{M}$, an initial ontic state
$\lambda_i$, and a measurement outcome $k$. -/
@[ext]
structure PrepareMeasureChannel (Prep Meas Ontic Outcome : Type*)
    [MeasurableSpace Prep] [MeasurableSpace Meas]
    [MeasurableSpace Ontic] [MeasurableSpace Outcome] where
  /-- Conditional distribution $p(\lambda_i \mid \mathcal{M}, \mathcal{P})$ over initial ontic
  states given preparation $\mathcal{P}$ and measurement $\mathcal{M}$. -/
  onticGivenPM : Kernel (Prep × Meas) Ontic
  /-- Response kernel $p(k \mid \mathcal{M}, \mathcal{P}, \lambda_i)$ over outcomes given
  preparation $\mathcal{P}$, measurement $\mathcal{M}$, and initial ontic state $\lambda_i$. -/
  responseGivenPML : Kernel ((Prep × Meas) × Ontic) Outcome
  [onticGivenPM_markov : IsMarkovKernel onticGivenPM]
  [responseGivenPML_markov : IsMarkovKernel responseGivenPML]

variable {Prep Meas Ontic Outcome : Type*}
  [MeasurableSpace Prep] [MeasurableSpace Meas]
  [MeasurableSpace Ontic] [MeasurableSpace Outcome]

scoped instance instIsMarkovKernelOnticGivenPM
    (ch : PrepareMeasureChannel Prep Meas Ontic Outcome) :
    IsMarkovKernel ch.onticGivenPM :=
  ch.onticGivenPM_markov

scoped instance instIsMarkovKernelResponseGivenPML
    (ch : PrepareMeasureChannel Prep Meas Ontic Outcome) :
    IsMarkovKernel ch.responseGivenPML :=
  ch.responseGivenPML_markov

/-- Joint ontic–outcome kernel $p(k, \lambda_i \mid \mathcal{M}, \mathcal{P}) =
p(\lambda_i \mid \mathcal{M}, \mathcal{P})\, p(k \mid \mathcal{M}, \mathcal{P}, \lambda_i)$
(`Eq. (24)`, `main.tex:547`). -/
@[expose]
noncomputable def PrepareMeasureChannel.jointPM
    (ch : PrepareMeasureChannel Prep Meas Ontic Outcome) :
    Kernel (Prep × Meas) (Ontic × Outcome) :=
  ch.onticGivenPM ⊗ₖ ch.responseGivenPML

/-- Definitional expansion of `PrepareMeasureChannel.jointPM`. -/
lemma PrepareMeasureChannel.jointPM_def
    (ch : PrepareMeasureChannel Prep Meas Ontic Outcome) :
    ch.jointPM = ch.onticGivenPM ⊗ₖ ch.responseGivenPML :=
  rfl

/-- Marginalized outcome kernel $p(k \mid \mathcal{M}, \mathcal{P}) =
\int d\lambda_i\, p(k, \lambda_i \mid \mathcal{M}, \mathcal{P})$
(`Eqs. (24)–(25)`, `main.tex:547, 558`). -/
@[expose]
noncomputable def PrepareMeasureChannel.outcomeMarginal
    (ch : PrepareMeasureChannel Prep Meas Ontic Outcome) :
    Kernel (Prep × Meas) Outcome :=
  Kernel.snd ch.jointPM

/-- Definitional expansion of `PrepareMeasureChannel.outcomeMarginal`. -/
lemma PrepareMeasureChannel.outcomeMarginal_def
    (ch : PrepareMeasureChannel Prep Meas Ontic Outcome) :
    ch.outcomeMarginal = Kernel.snd ch.jointPM :=
  rfl

scoped instance instIsMarkovKernelOutcomeMarginal
    (ch : PrepareMeasureChannel Prep Meas Ontic Outcome) :
    IsMarkovKernel ch.outcomeMarginal := by
  constructor
  intro q
  refine ⟨?_⟩
  rw [PrepareMeasureChannel.outcomeMarginal_def, PrepareMeasureChannel.jointPM_def,
    Kernel.snd_apply' _ _ MeasurableSet.univ, Set.preimage_univ, Kernel.compProd_apply_univ,
    measure_univ]

/-- Marginalization / disintegration formula (`Eqs. (24)–(25)`, `main.tex:547–559`):
$$p(E \mid \mathcal{M}, \mathcal{P}) = \int_{\Lambda}
p(E \mid \mathcal{M}, \mathcal{P}, \lambda_i)\, dp(\lambda_i \mid \mathcal{M}, \mathcal{P}).$$ -/
theorem PrepareMeasureChannel.outcomeMarginal_apply
    (ch : PrepareMeasureChannel Prep Meas Ontic Outcome)
    (P : Prep) (M : Meas) {E : Set Outcome} (hE : MeasurableSet E) :
    ch.outcomeMarginal (P, M) E =
      ∫⁻ lam, ch.responseGivenPML ((P, M), lam) E ∂(ch.onticGivenPM (P, M)) := by
  rw [show ch.outcomeMarginal = Kernel.snd (ch.onticGivenPM ⊗ₖ ch.responseGivenPML) from rfl,
    Kernel.snd_apply' _ _ hE, Kernel.compProd_apply (measurable_snd hE)]
  refine lintegral_congr_ae (Filter.Eventually.of_forall fun lam ↦ ?_)
  rfl

/-- Bell causality condition (`Eq. (26)`, `main.tex:567`): conditional on the
preparation $\mathcal{P}$, the distribution of the initial ontic state $\lambda_i$ is independent
of the later measurement choice $\mathcal{M}$. -/
@[expose]
def PrepareMeasureChannel.IsBellCausal
    (ch : PrepareMeasureChannel Prep Meas Ontic Outcome) : Prop :=
  ∀ P : Prep, ∀ M₁ M₂ : Meas, ch.onticGivenPM (P, M₁) = ch.onticGivenPM (P, M₂)

/-- Definitional expansion of `PrepareMeasureChannel.IsBellCausal`. -/
lemma PrepareMeasureChannel.isBellCausal_def
    (ch : PrepareMeasureChannel Prep Meas Ontic Outcome) :
    ch.IsBellCausal ↔
      ∀ P : Prep, ∀ M₁ M₂ : Meas, ch.onticGivenPM (P, M₁) = ch.onticGivenPM (P, M₂) :=
  ⟨fun h ↦ h, fun h ↦ h⟩

/-- Characterization of Bell causality as factorization $p(\lambda_i \mid \mathcal{M}, \mathcal{P})
= p(\lambda_i \mid \mathcal{P})$ (`Eq. (26)`). -/
theorem PrepareMeasureChannel.isBellCausal_iff_exists_prior [Nonempty Meas]
    (ch : PrepareMeasureChannel Prep Meas Ontic Outcome) :
    ch.IsBellCausal ↔
      ∃ μ : Prep → Measure Ontic, ∀ P M, ch.onticGivenPM (P, M) = μ P := by
  refine ⟨fun h ↦ ⟨fun P ↦ ch.onticGivenPM (P, Classical.arbitrary Meas),
    fun P M ↦ h P M _⟩, ?_⟩
  rintro ⟨μ, hμ⟩ P M₁ M₂
  rw [hμ P M₁, hμ P M₂]

/-- Harrigan–Spekkens ontological response condition (`Eq. (27)`, `main.tex:581`):
conditional on $\mathcal{M}$ and the pre-measurement ontic state $\lambda_i$,
the outcome distribution is independent of all further details of the preparation $\mathcal{P}$. -/
@[expose]
def PrepareMeasureChannel.IsOntologicalResponse
    (ch : PrepareMeasureChannel Prep Meas Ontic Outcome) : Prop :=
  ∀ P₁ P₂ : Prep, ∀ M : Meas, ∀ lam : Ontic,
    ch.responseGivenPML ((P₁, M), lam) = ch.responseGivenPML ((P₂, M), lam)

/-- Definitional expansion of `PrepareMeasureChannel.IsOntologicalResponse`. -/
lemma PrepareMeasureChannel.isOntologicalResponse_def
    (ch : PrepareMeasureChannel Prep Meas Ontic Outcome) :
    ch.IsOntologicalResponse ↔ ∀ P₁ P₂ : Prep, ∀ M : Meas, ∀ lam : Ontic,
      ch.responseGivenPML ((P₁, M), lam) = ch.responseGivenPML ((P₂, M), lam) :=
  ⟨fun h ↦ h, fun h ↦ h⟩

/-- Characterization of ontological response as factorization
$p(k \mid \mathcal{M}, \mathcal{P}, \lambda_i) = p(k \mid \mathcal{M}, \lambda_i)$ (`Eq. (27)`). -/
theorem PrepareMeasureChannel.isOntologicalResponse_iff_exists_response [Nonempty Prep]
    (ch : PrepareMeasureChannel Prep Meas Ontic Outcome) :
    ch.IsOntologicalResponse ↔
      ∃ resp : Meas × Ontic → Measure Outcome,
        ∀ P M lam, ch.responseGivenPML ((P, M), lam) = resp (M, lam) := by
  refine ⟨fun h ↦ ⟨fun q ↦ ch.responseGivenPML ((Classical.arbitrary Prep, q.1), q.2),
    fun P M lam ↦ h P _ M lam⟩, ?_⟩
  rintro ⟨resp, hresp⟩ P₁ P₂ M lam
  rw [hresp P₁ M lam, hresp P₂ M lam]

/-- Harrigan–Spekkens ontic disjointness theorem (`main.tex:573–600`): in any ontological channel
satisfying `IsOntologicalResponse`, if a measurement $\mathcal{M}$ and measurable event $E$
distinguish two preparations $\mathcal{P}_1, \mathcal{P}_2$ with certainty
($p(E \mid \mathcal{M}, \mathcal{P}_1) = 1$ and $p(E \mid \mathcal{M}, \mathcal{P}_2) = 0$),
then their initial ontic state distributions must be mutually singular (`Measure.MutuallySingular`,
i.e., zero ontic overlap). -/
theorem harrigan_spekkens_mutuallySingular_of_distinguishable
    (ch : PrepareMeasureChannel Prep Meas Ontic Outcome)
    (hont : ch.IsOntologicalResponse) (P₁ P₂ : Prep) (M : Meas)
    {E : Set Outcome} (hE : MeasurableSet E)
    (h1 : ch.outcomeMarginal (P₁, M) E = 1)
    (h0 : ch.outcomeMarginal (P₂, M) E = 0) :
    ch.onticGivenPM (P₁, M) ⟂ₘ ch.onticGivenPM (P₂, M) := by
  set μ₁ : Measure Ontic := ch.onticGivenPM (P₁, M)
  set μ₂ : Measure Ontic := ch.onticGivenPM (P₂, M)
  let r : Ontic → ℝ≥0∞ := fun lam ↦ ch.responseGivenPML ((P₁, M), lam) E
  have hr_meas : Measurable r :=
    (Kernel.measurable_coe ch.responseGivenPML hE).comp (measurable_const.prodMk measurable_id)
  have hr_le : ∀ lam, r lam ≤ 1 := fun lam ↦ prob_le_one
  have hint1 : ∫⁻ lam, r lam ∂μ₁ = 1 :=
    (ch.outcomeMarginal_apply P₁ M hE).symm.trans h1
  have hint2 : ∫⁻ lam, r lam ∂μ₂ = 0 := by
    have hr_eq : ∀ lam, ch.responseGivenPML ((P₂, M), lam) E = r lam := fun lam ↦
      congrArg (fun ν : Measure Outcome ↦ ν E) (hont P₂ P₁ M lam)
    have hmar2 := ch.outcomeMarginal_apply P₂ M hE
    simp_rw [hr_eq] at hmar2
    exact hmar2.symm.trans h0
  let S : Set Ontic := {lam | r lam = 1}
  have hS_meas : MeasurableSet S := hr_meas (measurableSet_singleton 1)
  have hμ2 : μ₂ S = 0 := by
    have hae2 : ∀ᵐ lam ∂μ₂, r lam = 0 := (lintegral_eq_zero_iff hr_meas).mp hint2
    have hsub2 : S ⊆ {lam | r lam ≠ 0} := fun lam hlam ↦ by simp [S] at hlam; simp [hlam]
    exact measure_mono_null hsub2 (ae_iff.mp hae2)
  have hμ1 : μ₁ Sᶜ = 0 := by
    have hsub_int : ∫⁻ lam, (1 - r lam) ∂μ₁ = 0 := by
      rw [lintegral_sub hr_meas (hint1.trans_ne ENNReal.one_ne_top)
        (Filter.Eventually.of_forall hr_le), lintegral_const, measure_univ, mul_one, hint1,
        tsub_self]
    have hae1 : ∀ᵐ lam ∂μ₁, 1 - r lam = 0 :=
      (lintegral_eq_zero_iff (measurable_const.sub hr_meas)).mp hsub_int
    have hsub1 : Sᶜ ⊆ {lam | 1 - r lam ≠ 0} := fun lam hlam ↦
      ne_of_gt (tsub_pos_of_lt (lt_of_le_of_ne (hr_le lam) hlam))
    exact measure_mono_null hsub1 (ae_iff.mp hae1)
  exact ⟨Sᶜ, hS_meas.compl, hμ1, by simpa using hμ2⟩

end PrepareMeasureFramework

section BohmianAndEntropicChannels

/-- de Broglie–Bohm ontological channel (`Eq. (28)`, `main.tex:585–592`):
augmenting the particle/pointer positions $x_i, X_i \in \mathrm{Pos}$ with the pilot wave
function $\psi \in \mathrm{Wave}$ determined by $\mathcal{P}$ makes both the prior kernel
$p(x_i, X_i, \psi \mid \mathcal{M}, \mathcal{P}) =
p(x_i, X_i \mid \psi)\,\delta_{\psi, \psi(\mathcal{P})}$
and the response kernel $p(k \mid \mathcal{M}, \mathcal{P}, x_i, X_i, \psi) =
p(k \mid \mathcal{M}, x_i, X_i, \psi)$ satisfy Bell causality and Harrigan–Spekkens ontological
response. -/
@[expose]
noncomputable def bohmianChannel {Prep Meas Pos Wave Outcome : Type*}
    [MeasurableSpace Prep] [MeasurableSpace Meas] [MeasurableSpace Pos]
    [MeasurableSpace Wave] [MeasurableSpace Outcome]
    (pilotWave : Prep → Wave) (hpilot : Measurable pilotWave)
    (posPrior : Kernel Wave Pos) [IsMarkovKernel posPrior]
    (bohmResponse : Kernel (Meas × (Pos × Wave)) Outcome) [IsMarkovKernel bohmResponse] :
    PrepareMeasureChannel Prep Meas (Pos × Wave) Outcome where
  onticGivenPM :=
    (posPrior.comap (fun q : Prep × Meas ↦ pilotWave q.1) (hpilot.comp measurable_fst)) ×ₖ
      (Kernel.deterministic (fun q : Prep × Meas ↦ pilotWave q.1) (hpilot.comp measurable_fst))
  responseGivenPML :=
    bohmResponse.comap (fun q : (Prep × Meas) × (Pos × Wave) ↦ (q.1.2, q.2))
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  onticGivenPM_markov := by
    constructor
    intro q
    refine ⟨?_⟩
    rw [Kernel.prod_apply, ← Set.univ_prod_univ, Measure.prod_prod, measure_univ, measure_univ,
      mul_one]
  responseGivenPML_markov := by infer_instance

/-- The de Broglie–Bohm channel satisfies Bell causality (`Eq. (26)`). -/
theorem bohmianChannel_isBellCausal {Prep Meas Pos Wave Outcome : Type*}
    [MeasurableSpace Prep] [MeasurableSpace Meas] [MeasurableSpace Pos]
    [MeasurableSpace Wave] [MeasurableSpace Outcome]
    (pilotWave : Prep → Wave) (hpilot : Measurable pilotWave)
    (posPrior : Kernel Wave Pos) [IsMarkovKernel posPrior]
    (bohmResponse : Kernel (Meas × (Pos × Wave)) Outcome) [IsMarkovKernel bohmResponse] :
    (bohmianChannel pilotWave hpilot posPrior bohmResponse).IsBellCausal := by
  intro P M₁ M₂
  simp only [bohmianChannel, Kernel.prod_apply, Kernel.comap_apply, Kernel.deterministic_apply]

/-- The de Broglie–Bohm channel satisfies Harrigan–Spekkens ontological response
(`Eq. (28)`). -/
theorem bohmianChannel_isOntologicalResponse {Prep Meas Pos Wave Outcome : Type*}
    [MeasurableSpace Prep] [MeasurableSpace Meas] [MeasurableSpace Pos]
    [MeasurableSpace Wave] [MeasurableSpace Outcome]
    (pilotWave : Prep → Wave) (hpilot : Measurable pilotWave)
    (posPrior : Kernel Wave Pos) [IsMarkovKernel posPrior]
    (bohmResponse : Kernel (Meas × (Pos × Wave)) Outcome) [IsMarkovKernel bohmResponse] :
    (bohmianChannel pilotWave hpilot posPrior bohmResponse).IsOntologicalResponse := by
  intro P₁ P₂ M lam
  rfl

/-- Joint measurability of
$(q, \lambda) \mapsto \mathrm{ENNReal.ofReal}(\|\psi(\mathrm{epistemicWave}(q.1), \lambda)\|^2)$
for `entropicDynamicsChannel`. -/
lemma measurable_edDensity {Prep Meas Ontic Wave : Type*}
    [MeasurableSpace Prep] [MeasurableSpace Meas]
    [MeasurableSpace Ontic] [MeasurableSpace Wave]
    (epistemicWave : Prep → Wave) (hepi : Measurable epistemicWave)
    (wavefn : Wave → Ontic → ℂ) (hwave_meas : Measurable (Function.uncurry wavefn)) :
    Measurable (Function.uncurry
      (fun (q : Prep × Meas) (lam : Ontic) ↦
        ENNReal.ofReal (‖wavefn (epistemicWave q.1) lam‖ ^ 2))) := by
  have hcomp : Function.uncurry
      (fun (q : Prep × Meas) (lam : Ontic) ↦
        ENNReal.ofReal (‖wavefn (epistemicWave q.1) lam‖ ^ 2)) =
      fun r : (Prep × Meas) × Ontic ↦
        ENNReal.ofReal (‖Function.uncurry wavefn (epistemicWave r.1.1, r.2)‖ ^ 2) :=
    rfl
  rw [hcomp]
  exact ENNReal.continuous_ofReal.measurable.comp
    ((continuous_norm.pow 2).measurable.comp
      (hwave_meas.comp ((hepi.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)))

/-- Entropic Dynamics (ED) prepare-and-measure channel (`Eqs. (29)–(30)`, `main.tex:605–625`):
- Preparation information enters strictly through the epistemic wave function map
  `epistemicWave : Prep → Wave`.
- The ontic variables are configuration and pointer positions $\lambda_i = (x_i, X_i) \in \Lambda$
  (without $\psi$), distributed according to $p(\lambda_i \mid \mathcal{M}, \mathcal{P}) =
  p(\lambda_i \mid \psi(\mathcal{P})) = |\Psi_{\psi(\mathcal{P})}(\lambda_i)|^2\,d\mu(\lambda_i)$.
- Conditional on the epistemic wave function $\Psi_{\psi(\mathcal{P})}$, the outcome distribution
  $p(k \mid \mathcal{M}, \mathcal{P}, \lambda_i) = p(k \mid \mathcal{M}, \psi(\mathcal{P}))$
  factors through `Wave` (`bornKernel : Kernel (Meas × Wave) Outcome`) and is independent of the
  initial ontic positions $\lambda_i$. -/
@[expose]
noncomputable def entropicDynamicsChannel {Prep Meas Ontic Wave Outcome : Type*}
    [MeasurableSpace Prep] [MeasurableSpace Meas]
    [MeasurableSpace Ontic] [MeasurableSpace Wave] [MeasurableSpace Outcome]
    (μ : Measure Ontic) [SigmaFinite μ]
    (epistemicWave : Prep → Wave) (hepi : Measurable epistemicWave)
    (wavefn : Wave → Ontic → ℂ)
    (hwave_meas : Measurable (Function.uncurry wavefn))
    (hwave_norm : ∀ w, ∫⁻ lam, ENNReal.ofReal (‖wavefn w lam‖ ^ 2) ∂μ = 1)
    (bornKernel : Kernel (Meas × Wave) Outcome) [IsMarkovKernel bornKernel] :
    PrepareMeasureChannel Prep Meas Ontic Outcome where
  onticGivenPM :=
    (Kernel.const (Prep × Meas) μ).withDensity
      (fun q lam ↦ ENNReal.ofReal (‖wavefn (epistemicWave q.1) lam‖ ^ 2))
  responseGivenPML :=
    bornKernel.comap (fun q : (Prep × Meas) × Ontic ↦ (q.1.2, epistemicWave q.1.1))
      ((measurable_snd.comp measurable_fst).prodMk
        (hepi.comp (measurable_fst.comp measurable_fst)))
  onticGivenPM_markov := by
    constructor
    intro q
    refine ⟨?_⟩
    rw [Kernel.withDensity_apply _ (measurable_edDensity epistemicWave hepi wavefn hwave_meas),
      Kernel.const_apply, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    exact hwave_norm (epistemicWave q.1)
  responseGivenPML_markov := by infer_instance

/-- Evaluation of `entropicDynamicsChannel.onticGivenPM` (`Eq. (29)`), showing factorization
through `epistemicWave P`. -/
lemma entropicDynamicsChannel_onticGivenPM_apply {Prep Meas Ontic Wave Outcome : Type*}
    [MeasurableSpace Prep] [MeasurableSpace Meas]
    [MeasurableSpace Ontic] [MeasurableSpace Wave] [MeasurableSpace Outcome]
    (μ : Measure Ontic) [SigmaFinite μ]
    (epistemicWave : Prep → Wave) (hepi : Measurable epistemicWave)
    (wavefn : Wave → Ontic → ℂ) (hwave_meas : Measurable (Function.uncurry wavefn))
    (hwave_norm : ∀ w, ∫⁻ lam, ENNReal.ofReal (‖wavefn w lam‖ ^ 2) ∂μ = 1)
    (bornKernel : Kernel (Meas × Wave) Outcome) [IsMarkovKernel bornKernel]
    (P : Prep) (M : Meas) :
    (entropicDynamicsChannel μ epistemicWave hepi wavefn hwave_meas hwave_norm
        bornKernel).onticGivenPM (P, M) =
      μ.withDensity (fun lam ↦ ENNReal.ofReal (‖wavefn (epistemicWave P) lam‖ ^ 2)) := by
  rw [entropicDynamicsChannel,
    Kernel.withDensity_apply _ (measurable_edDensity epistemicWave hepi wavefn hwave_meas),
    Kernel.const_apply]

/-- Evaluation of `entropicDynamicsChannel.responseGivenPML` (`Eq. (30)`), showing factorization
through `epistemicWave P` and independence of the initial ontic state `lam`. -/
lemma entropicDynamicsChannel_responseGivenPML_apply {Prep Meas Ontic Wave Outcome : Type*}
    [MeasurableSpace Prep] [MeasurableSpace Meas]
    [MeasurableSpace Ontic] [MeasurableSpace Wave] [MeasurableSpace Outcome]
    (μ : Measure Ontic) [SigmaFinite μ]
    (epistemicWave : Prep → Wave) (hepi : Measurable epistemicWave)
    (wavefn : Wave → Ontic → ℂ) (hwave_meas : Measurable (Function.uncurry wavefn))
    (hwave_norm : ∀ w, ∫⁻ lam, ENNReal.ofReal (‖wavefn w lam‖ ^ 2) ∂μ = 1)
    (bornKernel : Kernel (Meas × Wave) Outcome) [IsMarkovKernel bornKernel]
    (P : Prep) (M : Meas) (lam : Ontic) :
    (entropicDynamicsChannel μ epistemicWave hepi wavefn hwave_meas hwave_norm
        bornKernel).responseGivenPML ((P, M), lam) =
      bornKernel (M, epistemicWave P) :=
  rfl

/-- Entropic Dynamics satisfies Bell causality (`Eq. (29)`, `main.tex:602, 612–614`). -/
theorem entropicDynamicsChannel_isBellCausal {Prep Meas Ontic Wave Outcome : Type*}
    [MeasurableSpace Prep] [MeasurableSpace Meas]
    [MeasurableSpace Ontic] [MeasurableSpace Wave] [MeasurableSpace Outcome]
    (μ : Measure Ontic) [SigmaFinite μ]
    (epistemicWave : Prep → Wave) (hepi : Measurable epistemicWave)
    (wavefn : Wave → Ontic → ℂ) (hwave_meas : Measurable (Function.uncurry wavefn))
    (hwave_norm : ∀ w, ∫⁻ lam, ENNReal.ofReal (‖wavefn w lam‖ ^ 2) ∂μ = 1)
    (bornKernel : Kernel (Meas × Wave) Outcome) [IsMarkovKernel bornKernel] :
    (entropicDynamicsChannel μ epistemicWave hepi wavefn hwave_meas hwave_norm
      bornKernel).IsBellCausal := by
  intro P M₁ M₂
  rw [entropicDynamicsChannel_onticGivenPM_apply, entropicDynamicsChannel_onticGivenPM_apply]

/-- Marginal outcome distribution in Entropic Dynamics agrees identically with the quantum Born
distribution $p(k \mid \mathcal{M}, \mathcal{P}) = p(k \mid \mathcal{M}, \psi(\mathcal{P}))$
(`Eq. (31)`, `main.tex:629`). -/
theorem entropicDynamicsChannel_outcomeMarginal_eq {Prep Meas Ontic Wave Outcome : Type*}
    [MeasurableSpace Prep] [MeasurableSpace Meas]
    [MeasurableSpace Ontic] [MeasurableSpace Wave] [MeasurableSpace Outcome]
    (μ : Measure Ontic) [SigmaFinite μ]
    (epistemicWave : Prep → Wave) (hepi : Measurable epistemicWave)
    (wavefn : Wave → Ontic → ℂ) (hwave_meas : Measurable (Function.uncurry wavefn))
    (hwave_norm : ∀ w, ∫⁻ lam, ENNReal.ofReal (‖wavefn w lam‖ ^ 2) ∂μ = 1)
    (bornKernel : Kernel (Meas × Wave) Outcome) [IsMarkovKernel bornKernel]
    (P : Prep) (M : Meas) {E : Set Outcome} (hE : MeasurableSet E) :
    (entropicDynamicsChannel μ epistemicWave hepi wavefn hwave_meas hwave_norm
        bornKernel).outcomeMarginal (P, M) E =
      bornKernel (M, epistemicWave P) E := by
  rw [(entropicDynamicsChannel μ epistemicWave hepi wavefn hwave_meas hwave_norm
        bornKernel).outcomeMarginal_apply P M hE,
    entropicDynamicsChannel_onticGivenPM_apply]
  have hconst : ∀ lam,
      (entropicDynamicsChannel μ epistemicWave hepi wavefn hwave_meas hwave_norm
          bornKernel).responseGivenPML ((P, M), lam) E =
        bornKernel (M, epistemicWave P) E :=
    fun _ ↦ rfl
  simp_rw [hconst, lintegral_const]
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    hwave_norm (epistemicWave P), mul_one]

/-- Entropic Dynamics violates Harrigan–Spekkens's ontological response assumption (`Eq. (27)`)
whenever two preparations induce distinct Born distributions for some measurement
(`main.tex:602–605`), thereby evading the no-go theorems for $\psi$-epistemic ontological models. -/
theorem not_isOntologicalResponse_entropicDynamicsChannel
    {Prep Meas Ontic Wave Outcome : Type*}
    [MeasurableSpace Prep] [MeasurableSpace Meas]
    [MeasurableSpace Ontic] [MeasurableSpace Wave] [MeasurableSpace Outcome] [Nonempty Ontic]
    (μ : Measure Ontic) [SigmaFinite μ]
    (epistemicWave : Prep → Wave) (hepi : Measurable epistemicWave)
    (wavefn : Wave → Ontic → ℂ) (hwave_meas : Measurable (Function.uncurry wavefn))
    (hwave_norm : ∀ w, ∫⁻ lam, ENNReal.ofReal (‖wavefn w lam‖ ^ 2) ∂μ = 1)
    (bornKernel : Kernel (Meas × Wave) Outcome) [IsMarkovKernel bornKernel]
    (P₁ P₂ : Prep) (M : Meas)
    (hdiff : bornKernel (M, epistemicWave P₁) ≠ bornKernel (M, epistemicWave P₂)) :
    ¬ (entropicDynamicsChannel μ epistemicWave hepi wavefn hwave_meas hwave_norm
        bornKernel).IsOntologicalResponse := by
  intro hont
  apply hdiff
  exact hont P₁ P₂ M (Classical.arbitrary Ontic)

end BohmianAndEntropicChannels

section ConstructivePsiEpistemicWitness

/-- Two orthogonal $L^2(\mathbb{R}, \mathbb{C})$ wave functions $\psi_0 = \mathbf{1}_{[0, 1]}$ and
$\psi_1 = \mathbf{1}_{[0, 1/2]} - \mathbf{1}_{(1/2, 1]}$ with identical position probability
densities $|\psi_0(x)|^2 = |\psi_1(x)|^2 = \mathbf{1}_{[0, 1]}(x)$:
1. Both have unit $L^2(\mathbb{R})$ norm (`∫⁻ x, ENNReal.ofReal ‖ψᵢ x‖² = 1`).
2. They are orthogonal (`∫ x, starRingEnd ℂ (ψ₀ x) * ψ₁ x = 0`), so a projective measurement in
   the $\{\psi_0, \psi_1\}$ basis distinguishes them with certainty ($1$ vs $0$).
3. No ontological channel (`IsOntologicalResponse`) can reproduce those probabilities using their
   Entropic Dynamics position priors because those priors are identical (not mutually singular). -/
noncomputable def psiEpistemicPair (b : Bool) (x : ℝ) : ℂ :=
  if b then
    (Icc (0 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℂ)) x +
      (Ioc (1 / 2 : ℝ) 1).indicator (fun _ ↦ (-1 : ℂ)) x
  else
    (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ)) x

lemma measurable_uncurry_psiEpistemicPair :
    Measurable (Function.uncurry psiEpistemicPair) := by
  refine Measurable.ite (measurable_fst (measurableSet_singleton true)) ?_ ?_
  · exact ((measurable_const.indicator measurableSet_Icc).comp measurable_snd).add
      ((measurable_const.indicator measurableSet_Ioc).comp measurable_snd)
  · exact (measurable_const.indicator measurableSet_Icc).comp measurable_snd

lemma norm_sq_psiEpistemicPair (b : Bool) (x : ℝ) :
    ‖psiEpistemicPair b x‖ ^ 2 = (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) x := by
  cases b
  · simp only [psiEpistemicPair, Bool.false_eq_true, ↓reduceIte, indicator_apply]
    split_ifs <;> norm_num
  · simp only [psiEpistemicPair, ↓reduceIte]
    by_cases hx1 : x ∈ Icc (0 : ℝ) (1 / 2)
    · have hx : x ∈ Icc (0 : ℝ) 1 := ⟨hx1.1, hx1.2.trans (by norm_num)⟩
      have hx2 : x ∉ Ioc (1 / 2 : ℝ) 1 := fun h ↦ h.1.not_ge hx1.2
      rw [indicator_of_mem hx1, indicator_of_notMem hx2, indicator_of_mem hx]
      norm_num
    · by_cases hx2 : x ∈ Ioc (1 / 2 : ℝ) 1
      · have hx : x ∈ Icc (0 : ℝ) 1 := ⟨le_trans (by norm_num) hx2.1.le, hx2.2⟩
        rw [indicator_of_notMem hx1, indicator_of_mem hx2, indicator_of_mem hx]
        norm_num
      · have hnot : x ∉ Icc (0 : ℝ) 1 := by
          rintro ⟨h0, h1⟩
          rcases le_or_gt x (1 / 2 : ℝ) with hle | hgt
          · exact hx1 ⟨h0, hle⟩
          · exact hx2 ⟨hgt, h1⟩
        rw [indicator_of_notMem hx1, indicator_of_notMem hx2, indicator_of_notMem hnot]
        norm_num

lemma lintegral_norm_sq_psiEpistemicPair (b : Bool) :
    ∫⁻ x : ℝ, ENNReal.ofReal (‖psiEpistemicPair b x‖ ^ 2) ∂volume = 1 := by
  simp_rw [norm_sq_psiEpistemicPair]
  have heq : (fun x : ℝ ↦ ENNReal.ofReal ((Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) x)) =
      (Icc (0 : ℝ) 1).indicator (fun _ ↦ 1) := by
    ext x
    by_cases hx : x ∈ Icc (0 : ℝ) 1 <;> simp [hx]
  rw [heq, lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc, sub_zero,
    ENNReal.ofReal_one, one_mul]

lemma integral_inner_psiEpistemicPair :
    ∫ x : ℝ, starRingEnd ℂ (psiEpistemicPair false x) * psiEpistemicPair true x = 0 := by
  have heq : (fun x : ℝ ↦ starRingEnd ℂ (psiEpistemicPair false x) * psiEpistemicPair true x) =
      fun x : ℝ ↦ (Icc (0 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℂ)) x +
        (Ioc (1 / 2 : ℝ) 1).indicator (fun _ ↦ (-1 : ℂ)) x := by
    ext x
    simp only [psiEpistemicPair, Bool.false_eq_true, ↓reduceIte]
    by_cases hx1 : x ∈ Icc (0 : ℝ) (1 / 2)
    · have hx : x ∈ Icc (0 : ℝ) 1 := ⟨hx1.1, hx1.2.trans (by norm_num)⟩
      have hx2 : x ∉ Ioc (1 / 2 : ℝ) 1 := fun h ↦ h.1.not_ge hx1.2
      rw [indicator_of_mem hx, indicator_of_mem hx1, indicator_of_notMem hx2]
      norm_num
    · by_cases hx2 : x ∈ Ioc (1 / 2 : ℝ) 1
      · have hx : x ∈ Icc (0 : ℝ) 1 := ⟨le_trans (by norm_num) hx2.1.le, hx2.2⟩
        rw [indicator_of_mem hx, indicator_of_notMem hx1, indicator_of_mem hx2]
        norm_num
      · have hnot : x ∉ Icc (0 : ℝ) 1 := by
          rintro ⟨h0, h1⟩
          rcases le_or_gt x (1 / 2 : ℝ) with hle | hgt
          · exact hx1 ⟨h0, hle⟩
          · exact hx2 ⟨hgt, h1⟩
        rw [indicator_of_notMem hnot, indicator_of_notMem hx1, indicator_of_notMem hx2]
        norm_num
  have hint1 : Integrable ((Icc (0 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℂ))) volume :=
    integrableOn_const (hs := by simp) |>.integrable_indicator measurableSet_Icc
  have hint2 : Integrable ((Ioc (1 / 2 : ℝ) 1).indicator (fun _ ↦ (-1 : ℂ))) volume :=
    integrableOn_const (hs := by simp) |>.integrable_indicator measurableSet_Ioc
  rw [heq, integral_add hint1 hint2, integral_indicator measurableSet_Icc,
    integral_indicator measurableSet_Ioc, setIntegral_const, setIntegral_const,
    Real.volume_real_Icc_of_le (by norm_num), Real.volume_real_Ioc_of_le (by norm_num)]
  norm_num

/-- Exact quantum Born probability $|\langle \psi_k \mid \psi_w \rangle|^2 = \delta_{k,w}$ for
the orthonormal $L^2(\mathbb{R}, \mathbb{C})$ pair `psiEpistemicPair`. -/
lemma norm_sq_integral_inner_psiEpistemicPair (k w : Bool) :
    ‖∫ x : ℝ, starRingEnd ℂ (psiEpistemicPair k x) * psiEpistemicPair w x‖ ^ 2 =
      if k = w then 1 else 0 := by
  have hself : ∀ b : Bool,
      ∫ x : ℝ, starRingEnd ℂ (psiEpistemicPair b x) * psiEpistemicPair b x = 1 := by
    intro b
    have heq : (fun x : ℝ ↦ starRingEnd ℂ (psiEpistemicPair b x) * psiEpistemicPair b x) =
        (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ)) := by
      ext x
      have hsq : starRingEnd ℂ (psiEpistemicPair b x) * psiEpistemicPair b x =
          ((‖psiEpistemicPair b x‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hsq, norm_sq_psiEpistemicPair]
      by_cases hx : x ∈ Icc (0 : ℝ) 1 <;> simp [hx]
    rw [heq, integral_indicator measurableSet_Icc, setIntegral_const,
      Real.volume_real_Icc_of_le (by norm_num)]
    norm_num
  cases k <;> cases w
  · simp [hself false]
  · simp [integral_inner_psiEpistemicPair]
  · have hsymm :
        ∫ x : ℝ, starRingEnd ℂ (psiEpistemicPair true x) * psiEpistemicPair false x = 0 := by
      have heq : (fun x : ℝ ↦ starRingEnd ℂ (psiEpistemicPair true x) *
            psiEpistemicPair false x) =
          fun x : ℝ ↦ starRingEnd ℂ
            (starRingEnd ℂ (psiEpistemicPair false x) * psiEpistemicPair true x) := by
        ext x
        simp [mul_comm]
      rw [heq, integral_conj, integral_inner_psiEpistemicPair, map_zero]
    simp [hsymm]
  · simp [hself true]

/-- Constructive $\psi$-epistemic witness (`main.tex:602–633`, `661–671`):
for the two orthogonal preparations `false` ($\psi_0 = \mathbf{1}_{[0,1]}$) and `true`
($\psi_1 = \mathbf{1}_{[0,1/2]} - \mathbf{1}_{(1/2,1]}$) factoring through `Wave := Bool` via
`epistemicWave := id`, with binary measurement settings (`false` for projective measurement in the
$\{\psi_0, \psi_1\}$ basis, matching `norm_sq_integral_inner_psiEpistemicPair`, and `true` for a
complementary unbiased measurement):
1. `entropicDynamicsChannel` satisfies Bell causality (`IsBellCausal`),
2. reproduces the deterministic quantum outcome contrast at setting `false` (`1` on `false`,
   `0` on `true`) while giving a genuinely distinct outcome marginal at setting `true`,
3. assigns the exact same (hence non-mutually-singular) ontic position distribution to both
   preparations, and
4. therefore cannot satisfy `IsOntologicalResponse` (by Harrigan–Spekkens). -/
theorem psiEpistemic_orthogonal_overlap_witness :
    let bornKernel : Kernel (Bool × Bool) Bool :=
      Kernel.piecewise (s := {q : Bool × Bool | q.1 = false})
        MeasurableSet.of_discrete
        (Kernel.deterministic Prod.snd measurable_snd)
        (Kernel.const (Bool × Bool)
          (bernoulliMeasure false true ⟨1 / 2, by norm_num, by norm_num⟩))
    let ch := entropicDynamicsChannel (volume : Measure ℝ) (id : Bool → Bool) measurable_id
      psiEpistemicPair measurable_uncurry_psiEpistemicPair lintegral_norm_sq_psiEpistemicPair
      bornKernel
    ch.IsBellCausal ∧
      ch.outcomeMarginal (false, false) {false} = 1 ∧
      ch.outcomeMarginal (true, false) {false} = 0 ∧
      ch.outcomeMarginal (false, false) ≠ ch.outcomeMarginal (false, true) ∧
      ¬ (ch.onticGivenPM (false, false) ⟂ₘ ch.onticGivenPM (true, false)) ∧
      ¬ ch.IsOntologicalResponse := by
  intro bornKernel ch
  refine ⟨entropicDynamicsChannel_isBellCausal _ _ _ _ _ _ _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [entropicDynamicsChannel_outcomeMarginal_eq _ _ _ _ _ _ _ false false
      (measurableSet_singleton false)]
    dsimp only [bornKernel]
    rw [Kernel.piecewise_apply', Kernel.deterministic_apply' _ _ (measurableSet_singleton false)]
    simp
  · rw [entropicDynamicsChannel_outcomeMarginal_eq _ _ _ _ _ _ _ true false
      (measurableSet_singleton false)]
    dsimp only [bornKernel]
    rw [Kernel.piecewise_apply', Kernel.deterministic_apply' _ _ (measurableSet_singleton false)]
    simp
  · intro h
    have h1 := congrArg (fun ν : Measure Bool ↦ ν {false}) h
    rw [entropicDynamicsChannel_outcomeMarginal_eq _ _ _ _ _ _ _ false false
        (measurableSet_singleton false),
      entropicDynamicsChannel_outcomeMarginal_eq _ _ _ _ _ _ _ false true
        (measurableSet_singleton false)] at h1
    dsimp only [bornKernel] at h1
    simp only [one_div, Kernel.piecewise_apply', mem_ofPred_eq, ↓reduceIte,
      Kernel.deterministic_apply' _ _ (measurableSet_singleton false), mem_singleton_iff,
      indicator_of_mem, Bool.true_eq_false, Kernel.const_apply,
      MeasurableSpace.measurableSet_top, not_false_eq_true,
      bernoulliMeasure_apply_of_mem_of_notMem, ENNReal.one_eq_coe, id_eq] at h1
    have h1r := congrArg (fun x : NNReal ↦ (x : ℝ)) h1
    simp at h1r
  · rw [entropicDynamicsChannel_onticGivenPM_apply, entropicDynamicsChannel_onticGivenPM_apply]
    have hsame : (volume : Measure ℝ).withDensity
        (fun x ↦ ENNReal.ofReal (‖psiEpistemicPair false x‖ ^ 2)) =
        (volume : Measure ℝ).withDensity
          (fun x ↦ ENNReal.ofReal (‖psiEpistemicPair true x‖ ^ 2)) := by
      congr 1; ext x; rw [norm_sq_psiEpistemicPair false x, norm_sq_psiEpistemicPair true x]
    rw [id_eq, id_eq, hsame]
    rintro ⟨S, hS, hS1, hS2⟩
    have hone : (volume : Measure ℝ).withDensity
        (fun x ↦ ENNReal.ofReal (‖psiEpistemicPair true x‖ ^ 2)) Set.univ = 1 := by
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
        lintegral_norm_sq_psiEpistemicPair true]
    rw [← measure_add_measure_compl hS, hS1, hS2, zero_add] at hone
    exact zero_ne_one hone
  · refine not_isOntologicalResponse_entropicDynamicsChannel _ _ _ _ _ _ _ false true false ?_
    intro h
    have h1 := congrArg (fun ν : Measure Bool ↦ ν {false}) h
    dsimp only [bornKernel] at h1
    simp [Kernel.piecewise_apply',
      Kernel.deterministic_apply' _ _ (measurableSet_singleton false)] at h1

end ConstructivePsiEpistemicWitness

end Papers.arxiv_2208_02156
