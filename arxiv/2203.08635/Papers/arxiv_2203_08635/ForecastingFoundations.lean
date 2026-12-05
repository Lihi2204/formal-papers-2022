module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Fissler, Hajo Holzmann,
   "Measurability of functionals and of ideal point forecasts", arXiv:2203.08635 (v1),
   https://arxiv.org/abs/2203.08635, DOI: https://doi.org/10.1214/22-EJS2062. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.CondDistrib
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable
public import TauCeti.Probability.Kernel.ProbabilityMeasure

/-!
# Foundations for Measurability of Statistical Functionals and Ideal Forecasts

Foundational infrastructure for the formalization of Tobias Fissler and Hajo Holzmann,
*Measurability of functionals and of ideal point forecasts* (`arXiv:2203.08635v1`,
`main.tex`, Sections 2–3 and the hyperrectangle observation domain
remark in Section 5).

This module establishes:
- Borel measurability of products of intervals (`measurableSet_pi_ordConnected`,
  `euclideanSpace_measurableSet_pi_ordConnected`) and standard Borel structure on Borel subsets
  of `EuclideanSpace ℝ (Fin d)` (`measurableSet_standardBorel_euclidean`).
- Evaluation maps `evalProba B`, projection characterization of the ambient and trace Giry
  $\sigma$-algebras, identification of the trace Giry $\sigma$-algebra with the weak-topology
  Borel $\sigma$-algebra on standard Borel second-countable pseudometrizable domains and Euclidean
  subsets, and the Markov-kernel measurability equivalence (`Lemma \label{lemma:Markov kernels}`).
- Regular conditional probability (`IsRegularCondProb`), existence via
  `ProbabilityTheory.condDistrib`, and measurability of ideal point forecasts
  (`Lemma \label{lemma:ideal forecast}`) in pointwise, `EventuallyMeasurable` ($\Pb$-completion),
  `NullMeasurable`, trimmed-completion, and $\Pb$-a.e. measurable representative forms.
- Integrable-law domains `integrableProbaSet` / `integrableProbaSetSub`, expectation functionals
  `meanFunctional` / `meanFunctionalSub`, $\Pb$-a.e. integrability and conditional-expectation
  identification (`\label{ex:moments}`), and a non-constant Gaussian witness
  `gaussianWitnessKernel` establishing joint non-vacuity.

## Main declarations

- `Papers.«arxiv-2203.08635».measurableSet_pi_ordConnected`,
  `Papers.«arxiv-2203.08635».euclideanSpace_measurableSet_pi_ordConnected`,
  `Papers.«arxiv-2203.08635».measurableSet_standardBorel_euclidean`
- `Papers.«arxiv-2203.08635».evalProba`, `Papers.«arxiv-2203.08635».evalProba_def`,
  `Papers.«arxiv-2203.08635».evalProba_apply`,
  `Papers.«arxiv-2203.08635».evalProba_nonneg`,
  `Papers.«arxiv-2203.08635».evalProba_le_one`,
  `Papers.«arxiv-2203.08635».evalProba_mem_Icc`,
  `Papers.«arxiv-2203.08635».evalProba_univ`,
  `Papers.«arxiv-2203.08635».evalProba_empty`,
  `Papers.«arxiv-2203.08635».measurable_evalProba`,
  `Papers.«arxiv-2203.08635».measurable_evalProba_subtype`,
  `Papers.«arxiv-2203.08635».giryMeasurableSpace_eq_iSup_comap_evalProba`,
  `Papers.«arxiv-2203.08635».traceGiry_eq_iSup_comap_evalProba`,
  `Papers.«arxiv-2203.08635».traceGiry_eq_weakBorel`,
  `Papers.«arxiv-2203.08635».traceGiry_eq_weakBorel_euclidean`,
  `Papers.«arxiv-2203.08635».measurable_probabilityMeasure_iff_forall_evalProba`,
  `Papers.«arxiv-2203.08635».measurable_subtype_probabilityMeasure_iff_forall_evalProba`
- `Papers.«arxiv-2203.08635».IsRegularCondProb`, `Papers.«arxiv-2203.08635».isRegularCondProb_def`,
  `Papers.«arxiv-2203.08635».isRegularCondProb_iff`,
  `Papers.«arxiv-2203.08635».isRegularCondProb_condDistrib`,
  `Papers.«arxiv-2203.08635».isRegularCondProb_condDistrib_euclidean`
- `Papers.«arxiv-2203.08635».idealForecast_measurable_of_markovKernel`,
  `Papers.«arxiv-2203.08635».idealForecast_measurable_of_regularCondProb`,
  `Papers.«arxiv-2203.08635».idealForecast_eventuallyMeasurable_of_regularCondProb`,
  `Papers.«arxiv-2203.08635».idealForecast_nullMeasurable_of_regularCondProb`,
  `Papers.«arxiv-2203.08635».idealForecast_nullMeasurable_trim_of_regularCondProb`,
  `Papers.«arxiv-2203.08635».idealForecast_exists_measurable_ae_eq_of_regularCondProb`
- `Papers.«arxiv-2203.08635».integrableProbaSet`,
  `Papers.«arxiv-2203.08635».integrableProbaSet_def`,
  `Papers.«arxiv-2203.08635».mem_integrableProbaSet_iff`,
  `Papers.«arxiv-2203.08635».measurableSet_integrableProbaSet`,
  `Papers.«arxiv-2203.08635».integrableProbaSetSub`,
  `Papers.«arxiv-2203.08635».integrableProbaSetSub_def`,
  `Papers.«arxiv-2203.08635».mem_integrableProbaSetSub_iff`,
  `Papers.«arxiv-2203.08635».meanFunctional`, `Papers.«arxiv-2203.08635».meanFunctional_def`,
  `Papers.«arxiv-2203.08635».meanFunctional_apply`, `Papers.«arxiv-2203.08635».meanFunctionalSub`,
  `Papers.«arxiv-2203.08635».meanFunctionalSub_def`,
  `Papers.«arxiv-2203.08635».meanFunctionalSub_apply`
- `Papers.«arxiv-2203.08635».ae_integrable_of_integrable`,
  `Papers.«arxiv-2203.08635».ae_mem_integrableProbaSet_of_integrable`,
  `Papers.«arxiv-2203.08635».ae_integrable_of_integrable_sub`,
  `Papers.«arxiv-2203.08635».meanFunctional_regularCondProb_ae_eq_condExp`,
  `Papers.«arxiv-2203.08635».meanFunctionalSub_regularCondProb_ae_eq_condExp`
- `Papers.«arxiv-2203.08635».gaussianWitnessKernel`,
  `Papers.«arxiv-2203.08635».gaussianWitnessKernel_def`,
  `Papers.«arxiv-2203.08635».gaussianWitnessKernel_apply`,
  `Papers.«arxiv-2203.08635».isMarkovKernel_gaussianWitnessKernel`,
  `Papers.«arxiv-2203.08635».isRegularCondProb_gaussianWitnessKernel`,
  `Papers.«arxiv-2203.08635».gaussianWitnessKernel_zero_ne_one`,
  `Papers.«arxiv-2203.08635».mem_integrableProbaSet_gaussianWitnessKernel`,
  `Papers.«arxiv-2203.08635».meanFunctional_gaussianWitnessKernel`,
  `Papers.«arxiv-2203.08635».exists_nontrivial_regularCondProb_witness`

## Source correspondence

Source file: `main.tex` (`arXiv:2203.08635v1`)

- Section 2 (`\label{sec:constscore}`, lines 382–418):
  - Observation domain $\mathcal{O} \subseteq \mathbb{R}^d$ (line 385):
    `measurableSet_standardBorel_euclidean`,
    `measurableSet_pi_ordConnected`, `euclideanSpace_measurableSet_pi_ordConnected`.
  - Markov kernels and regular conditional probability $\mathbb{P}_{Y|\mathcal{F}}$
    (lines 393–404): `IsRegularCondProb`,
    `isRegularCondProb_condDistrib`,
    `isRegularCondProb_condDistrib_euclidean`.
- Section 3 (`\label{sec:mesurability of stat func}`, lines 420–476):
  - Projection $\sigma$-algebra $\mathcal{A}(\mathcal{Q})$ and trace $\sigma$-algebra
    $\mathcal{A}(\mathcal{P})$ via evaluation maps $\pi_B$ (lines 424–432):
    `evalProba`,
    `giryMeasurableSpace_eq_iSup_comap_evalProba`,
    `traceGiry_eq_iSup_comap_evalProba`,
    `traceGiry_eq_weakBorel`,
    `traceGiry_eq_weakBorel_euclidean`.
  - Lemma (`\label{lemma:Markov kernels}`, lines 435–442):
    `measurable_probabilityMeasure_iff_forall_evalProba`,
    `measurable_subtype_probabilityMeasure_iff_forall_evalProba`.
  - Lemma (`\label{lemma:ideal forecast}` and probabilistic forecast remark, lines 447–457):
    `idealForecast_measurable_of_markovKernel`,
    `idealForecast_measurable_of_regularCondProb`,
    `idealForecast_eventuallyMeasurable_of_regularCondProb`,
    `idealForecast_nullMeasurable_of_regularCondProb`,
    `idealForecast_nullMeasurable_trim_of_regularCondProb`,
    `idealForecast_exists_measurable_ae_eq_of_regularCondProb`.
  - Example (`\label{ex:moments}`, lines 463–476) and conditional expectation application:
    `integrableProbaSet`, `integrableProbaSetSub`,
    `meanFunctional`, `meanFunctionalSub`,
    `ae_integrable_of_integrable`,
    `ae_mem_integrableProbaSet_of_integrable`,
    `ae_integrable_of_integrable_sub`,
    `meanFunctional_regularCondProb_ae_eq_condExp`,
    `meanFunctionalSub_regularCondProb_ae_eq_condExp`,
    plus non-constant Gaussian witness `gaussianWitnessKernel` and
    `exists_nontrivial_regularCondProb_witness`.
- Section 5 (`\label{sec:scoring rules}`, line 759): hyperrectangle observation domains:
  `measurableSet_pi_ordConnected`, `euclideanSpace_measurableSet_pi_ordConnected`.
-/

@[expose] public section

namespace Papers.arxiv_2203_08635

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

/-! ### Interval and hyperrectangle Borel measurability -/

/-- A countable Cartesian product of order-connected subsets (in particular, a finite product
`Set.univ.pi O` of real intervals in `Fin d → ℝ`) is Borel measurable. -/
@[measurability]
theorem measurableSet_pi_ordConnected {ι α : Type*} [Countable ι] [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [LinearOrder α] [OrderClosedTopology α]
    {O : ι → Set α} (hO : ∀ i, (O i).OrdConnected) :
    MeasurableSet (Set.univ.pi O) :=
  MeasurableSet.univ_pi fun i ↦ (hO i).measurableSet

/-- A hyperrectangle `{x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ O i}` with interval sides
`O i : Set ℝ` is Borel measurable in `EuclideanSpace ℝ (Fin d)`. -/
@[measurability]
theorem euclideanSpace_measurableSet_pi_ordConnected {d : ℕ} {O : Fin d → Set ℝ}
    (hO : ∀ i, (O i).OrdConnected) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ O i} := by
  have h : {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ O i} =
      WithLp.ofLp ⁻¹' (Set.univ.pi O) := by
    ext x
    simp [Set.mem_pi]
  rw [h]
  exact (WithLp.measurable_ofLp 2 (Fin d → ℝ)) (measurableSet_pi_ordConnected hO)

/-! ### Euclidean observation domain helpers -/

/-- Any Borel measurable subset `O ⊆ EuclideanSpace ℝ (Fin d)` is a standard Borel space under
the subspace measurable space. -/
theorem measurableSet_standardBorel_euclidean {d : ℕ}
    {O : Set (EuclideanSpace ℝ (Fin d))} (hO : MeasurableSet O) :
    StandardBorelSpace ↥O :=
  hO.standardBorel

/-! ### Evaluation maps, projection $\sigma$-algebra, and weak Borel equality -/

section EvalProba

variable {𝓨 : Type*} [MeasurableSpace 𝓨]

/-- The evaluation map $\pi_B(\mathbb{P}) = \mathbb{P}(B)$ on probability measures, valued in
$\mathbb{R}$ (with image in $[0, 1]$). -/
noncomputable def evalProba (B : Set 𝓨) (P : ProbabilityMeasure 𝓨) : ℝ :=
  (P : Measure 𝓨).real B

/-- Definitional unfolding of `MeasureTheory.ProbabilityMeasure.evalProba`. -/
theorem evalProba_def (B : Set 𝓨) :
    evalProba B = fun P : ProbabilityMeasure 𝓨 ↦ (P : Measure 𝓨).real B :=
  rfl

/-- Evaluation formula for `MeasureTheory.ProbabilityMeasure.evalProba`. -/
@[simp, grind =]
theorem evalProba_apply (B : Set 𝓨) (P : ProbabilityMeasure 𝓨) :
    evalProba B P = (P : Measure 𝓨).real B :=
  rfl

/-- `MeasureTheory.ProbabilityMeasure.evalProba` is nonnegative. -/
theorem evalProba_nonneg (B : Set 𝓨) (P : ProbabilityMeasure 𝓨) :
    0 ≤ evalProba B P :=
  measureReal_nonneg

/-- `MeasureTheory.ProbabilityMeasure.evalProba` is bounded above by `1`. -/
theorem evalProba_le_one (B : Set 𝓨) (P : ProbabilityMeasure 𝓨) :
    evalProba B P ≤ 1 := by
  rw [evalProba_apply]
  exact (measureReal_mono (Set.subset_univ B)).trans_eq (by simp)

/-- `MeasureTheory.ProbabilityMeasure.evalProba` takes values in `[0, 1]`. -/
theorem evalProba_mem_Icc (B : Set 𝓨) (P : ProbabilityMeasure 𝓨) :
    evalProba B P ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨evalProba_nonneg B P, evalProba_le_one B P⟩

/-- Evaluating a probability measure on `Set.univ` gives `1`. -/
theorem evalProba_univ (P : ProbabilityMeasure 𝓨) :
    evalProba Set.univ P = 1 := by
  simp [evalProba]

/-- Evaluating a probability measure on `∅` gives `0`. -/
theorem evalProba_empty (P : ProbabilityMeasure 𝓨) :
    evalProba ∅ P = 0 := by
  simp [evalProba]

/-- For every measurable set `B`, `evalProba B` is Giry-measurable. -/
@[fun_prop]
theorem measurable_evalProba {B : Set 𝓨} (hB : MeasurableSet B) :
    Measurable (evalProba B) :=
  ((Measure.measurable_coe hB).comp measurable_subtype_coe).ennreal_toReal

/-- For every measurable set `B` and subfamily `S`, the restricted evaluation map on `↥S` is
measurable for the trace Giry $\sigma$-algebra. -/
@[fun_prop]
theorem measurable_evalProba_subtype {S : Set (ProbabilityMeasure 𝓨)}
    {B : Set 𝓨} (hB : MeasurableSet B) :
    Measurable (fun P : ↥S ↦ evalProba B P.1) :=
  (measurable_evalProba hB).comp measurable_subtype_coe

/-- The Giry $\sigma$-algebra on `ProbabilityMeasure 𝓨` equals the coarsest $\sigma$-algebra
making all evaluation maps `evalProba B` ($B$ measurable) measurable. -/
theorem giryMeasurableSpace_eq_iSup_comap_evalProba :
    (inferInstance : MeasurableSpace (ProbabilityMeasure 𝓨)) =
      ⨆ (B : Set 𝓨) (_ : MeasurableSet B),
        MeasurableSpace.comap (evalProba B) inferInstance := by
  refine le_antisymm ?_ ?_
  · let m' : MeasurableSpace (ProbabilityMeasure 𝓨) :=
      ⨆ (B : Set 𝓨) (_ : MeasurableSet B), MeasurableSpace.comap (evalProba B) inferInstance
    change ProbabilityMeasure.instMeasurableSpace ≤ m'
    have hle : MeasurableSpace.comap ProbabilityMeasure.toMeasure Measure.instMeasurableSpace ≤
        m' := by
      rw [MeasurableSpace.comap_le_iff_le_map]
      refine @Measure.measurable_of_measurable_coe 𝓨 (ProbabilityMeasure 𝓨) _ m'
        ProbabilityMeasure.toMeasure fun B hB ↦ ?_
      have hEq : (fun P : ProbabilityMeasure 𝓨 ↦ (P : Measure 𝓨) B) =
          ENNReal.ofReal ∘ evalProba B := by
        ext P
        simp [evalProba, measureReal_def,
          ENNReal.ofReal_toReal (measure_ne_top (P : Measure 𝓨) B)]
      rw [hEq]
      refine ENNReal.measurable_ofReal.comp ?_
      exact @Measurable.of_comap_le _ _ m' _ (evalProba B)
        (le_iSup₂ (f := fun B _ ↦ MeasurableSpace.comap (evalProba B) inferInstance) B hB)
    exact hle
  · exact iSup₂_le fun B hB ↦ (measurable_evalProba hB).comap_le

/-- For any subfamily `S : Set (ProbabilityMeasure 𝓨)`, the trace Giry $\sigma$-algebra on `↥S`
equals the $\sigma$-algebra generated by the restricted evaluation maps `P ↦ evalProba B P.1`. -/
theorem traceGiry_eq_iSup_comap_evalProba (S : Set (ProbabilityMeasure 𝓨)) :
    (inferInstance : MeasurableSpace ↥S) =
      ⨆ (B : Set 𝓨) (_ : MeasurableSet B),
        MeasurableSpace.comap (fun P : ↥S ↦ evalProba B P.1) inferInstance := by
  change MeasurableSpace.comap (Subtype.val : ↥S → ProbabilityMeasure 𝓨) inferInstance = _
  rw [giryMeasurableSpace_eq_iSup_comap_evalProba]
  simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp, Function.comp_def]

/-- **Markov-kernel / Giry measurability equivalence (ambient version).** A map
`f : Ω → ProbabilityMeasure 𝓨` is measurable for the Giry $\sigma$-algebra if and only if every
set evaluation `ω ↦ evalProba B (f ω)` is measurable. -/
theorem measurable_probabilityMeasure_iff_forall_evalProba {Ω : Type*} [MeasurableSpace Ω]
    {f : Ω → ProbabilityMeasure 𝓨} :
    Measurable f ↔ ∀ B : Set 𝓨, MeasurableSet B → Measurable (fun ω ↦ evalProba B (f ω)) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap f (inferInstance : MeasurableSpace (ProbabilityMeasure 𝓨)) ≤ _ ↔ _
  rw [giryMeasurableSpace_eq_iSup_comap_evalProba]
  simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp, iSup₂_le_iff,
    ← measurable_iff_comap_le, Function.comp_def]

/-- **Lemma (`\label{lemma:Markov kernels}`).** A map `f : Ω → ↥S` into a subfamily of
probability measures is measurable for the trace Giry $\sigma$-algebra if and only if every set
evaluation `ω ↦ evalProba B (f ω).1` is measurable. -/
theorem measurable_subtype_probabilityMeasure_iff_forall_evalProba {Ω : Type*} [MeasurableSpace Ω]
    {S : Set (ProbabilityMeasure 𝓨)} {f : Ω → ↥S} :
    Measurable f ↔ ∀ B : Set 𝓨, MeasurableSet B → Measurable (fun ω ↦ evalProba B (f ω).1) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap f (inferInstance : MeasurableSpace ↥S) ≤ _ ↔ _
  rw [traceGiry_eq_iSup_comap_evalProba S]
  simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp, iSup₂_le_iff,
    ← measurable_iff_comap_le, Function.comp_def]

end EvalProba

section WeakBorel

/-- On a second-countable standard Borel pseudometrizable space `𝓨`, the trace Giry
$\sigma$-algebra on any subset `S : Set (ProbabilityMeasure 𝓨)` equals the Borel $\sigma$-algebra
of the weak topology on `↥S`. -/
theorem traceGiry_eq_weakBorel {𝓨 : Type*} [TopologicalSpace 𝓨]
    [TopologicalSpace.PseudoMetrizableSpace 𝓨] [MeasurableSpace 𝓨] [BorelSpace 𝓨]
    [SecondCountableTopology 𝓨] [StandardBorelSpace 𝓨]
    (S : Set (ProbabilityMeasure 𝓨)) :
    BorelSpace ↥S :=
  inferInstance

/-- Euclidean specialization of `MeasureTheory.ProbabilityMeasure.traceGiry_eq_weakBorel`: for any
measurable subset `O ⊆ EuclideanSpace ℝ (Fin d)` and any family `S : Set (ProbabilityMeasure ↥O)`,
the trace Giry $\sigma$-algebra on `↥S` coincides with its weak-topology Borel $\sigma$-algebra. -/
theorem traceGiry_eq_weakBorel_euclidean {d : ℕ} {O : Set (EuclideanSpace ℝ (Fin d))}
    (hO : MeasurableSet O) (S : Set (ProbabilityMeasure ↥O)) :
    BorelSpace ↥S :=
  have : StandardBorelSpace ↥O := measurableSet_standardBorel_euclidean hO
  traceGiry_eq_weakBorel S

end WeakBorel

/-! ### Regular conditional probabilities and Lemma (`\label{lemma:ideal forecast}`) -/

section RegularCondProb

variable {Ω 𝓨 : Type*} [m𝓨 : MeasurableSpace 𝓨]

/-- A Markov kernel `κ` from `(Ω, mF)` to `(𝓨, m𝓨)` is a regular conditional probability of
`Y : Ω → 𝓨` given `mF` under `P` (`IsRegularCondProb mΩ mF P Y κ`) if it satisfies the
disintegration identity $P(E \cap Y^{-1}(B)) = \int_E \kappa(\omega, B) \, dP(\omega)$ for all
`mF`-measurable `E` and measurable `B`. -/
def IsRegularCondProb (mΩ mF : MeasurableSpace Ω) (P : @Measure Ω mΩ)
    (Y : Ω → 𝓨) (κ : @Kernel Ω 𝓨 mF m𝓨) : Prop :=
  @IsMarkovKernel Ω 𝓨 mF m𝓨 κ ∧
    ∀ ⦃E : Set Ω⦄, MeasurableSet[mF] E → ∀ ⦃B : Set 𝓨⦄, MeasurableSet B →
      P (E ∩ Y ⁻¹' B) = @lintegral Ω mΩ (@Measure.restrict Ω mΩ P E) (fun ω ↦ κ ω B)

/-- Definitional unfolding of `ProbabilityTheory.IsRegularCondProb`. -/
theorem isRegularCondProb_def (mΩ mF : MeasurableSpace Ω) (P : @Measure Ω mΩ)
    (Y : Ω → 𝓨) (κ : @Kernel Ω 𝓨 mF m𝓨) :
    IsRegularCondProb mΩ mF P Y κ ↔
      @IsMarkovKernel Ω 𝓨 mF m𝓨 κ ∧
        ∀ ⦃E : Set Ω⦄, MeasurableSet[mF] E → ∀ ⦃B : Set 𝓨⦄, MeasurableSet B →
          P (E ∩ Y ⁻¹' B) = @lintegral Ω mΩ (@Measure.restrict Ω mΩ P E) (fun ω ↦ κ ω B) :=
  Iff.rfl

/-- Characterization of `ProbabilityTheory.IsRegularCondProb`. -/
@[simp, grind =]
theorem isRegularCondProb_iff (mΩ mF : MeasurableSpace Ω) (P : @Measure Ω mΩ)
    (Y : Ω → 𝓨) (κ : @Kernel Ω 𝓨 mF m𝓨) :
    IsRegularCondProb mΩ mF P Y κ ↔
      @IsMarkovKernel Ω 𝓨 mF m𝓨 κ ∧
        ∀ ⦃E : Set Ω⦄, MeasurableSet[mF] E → ∀ ⦃B : Set 𝓨⦄, MeasurableSet B →
          P (E ∩ Y ⁻¹' B) = @lintegral Ω mΩ (@Measure.restrict Ω mΩ P E) (fun ω ↦ κ ω B) :=
  Iff.rfl

/-- On a nonempty standard Borel space `𝓨` and finite measure space `(Ω, mΩ, P)` with
sub-$\sigma$-algebra `mF ≤ mΩ`, Mathlib's `ProbabilityTheory.condDistrib` (with conditioning map
`id : (Ω, mΩ) → (Ω, mF)`) is a regular conditional probability of `Y` given `mF`. -/
theorem isRegularCondProb_condDistrib {mF : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    (hmF : mF ≤ mΩ) (P : Measure Ω) [IsFiniteMeasure P]
    [StandardBorelSpace 𝓨] [Nonempty 𝓨] {Y : Ω → 𝓨} (hY : AEMeasurable Y P) :
    IsRegularCondProb mΩ mF P Y (@condDistrib Ω Ω 𝓨 m𝓨 _ _ mΩ mF Y id P _) := by
  have hmk : @IsMarkovKernel Ω 𝓨 mF m𝓨 (@condDistrib Ω Ω 𝓨 m𝓨 _ _ mΩ mF Y id P _) := by
    let : MeasurableSpace Ω := mF
    infer_instance
  refine ⟨hmk, fun E hE B hB ↦ ?_⟩
  have hid : @Measurable Ω Ω mΩ mF id := measurable_id'' hmF
  have hE' : MeasurableSet[mF.comap id] E := by rwa [MeasurableSpace.comap_id]
  symm
  exact @setLIntegral_condDistrib_of_measurableSet Ω Ω 𝓨 m𝓨 _ _ mΩ P _ id Y mF B hid hY hB E hE'

/-- Euclidean observation-domain specialization of
`ProbabilityTheory.isRegularCondProb_condDistrib`: for any nonempty Borel subset
`O ⊆ EuclideanSpace ℝ (Fin d)`, `condDistrib` yields a regular conditional probability of any
a.e.-measurable `Y : Ω → ↥O`. -/
theorem isRegularCondProb_condDistrib_euclidean {d : ℕ}
    {O : Set (EuclideanSpace ℝ (Fin d))} (hO : MeasurableSet O) (hO_ne : O.Nonempty)
    {mF : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] (hmF : mF ≤ mΩ)
    (P : Measure Ω) [IsFiniteMeasure P] {Y : Ω → ↥O} (hY : AEMeasurable Y P) :
    IsRegularCondProb mΩ mF P Y
      (@condDistrib Ω Ω ↥O _ (measurableSet_standardBorel_euclidean hO) hO_ne.to_subtype
        mΩ mF Y id P _) := by
  have hsb : StandardBorelSpace ↥O := measurableSet_standardBorel_euclidean hO
  have hne : Nonempty ↥O := hO_ne.to_subtype
  exact isRegularCondProb_condDistrib hmF P hY

end RegularCondProb

section IdealForecast

variable {Ω 𝓨 A : Type*} [MeasurableSpace 𝓨] [MeasurableSpace A]

/-- **General Markov-kernel forecast measurability.** Applying an $\mathcal{A}(\mathcal{P})$-
measurable functional `T : ↥S → A` to a Markov kernel `κ` taking values in `S` produces an
`mF`-measurable forecast. -/
theorem idealForecast_measurable_of_markovKernel {mF : MeasurableSpace Ω}
    (κ : @Kernel Ω 𝓨 mF _) [@IsMarkovKernel Ω 𝓨 mF _ κ]
    {S : Set (ProbabilityMeasure 𝓨)}
    (hmem : ∀ ω, @Kernel.probabilityMeasure Ω 𝓨 _ mF κ _ ω ∈ S)
    {T : ↥S → A} (hT : Measurable T) :
    @Measurable Ω A mF _
      (fun ω ↦ T ⟨@Kernel.probabilityMeasure Ω 𝓨 _ mF κ _ ω, hmem ω⟩) := by
  have hk : @Measurable Ω (ProbabilityMeasure 𝓨) mF _
      (@Kernel.probabilityMeasure Ω 𝓨 _ mF κ _) :=
    @Kernel.measurable_probabilityMeasure Ω 𝓨 _ mF κ _
  exact hT.comp (Measurable.subtype_mk hk)

/-- **Lemma (`\label{lemma:ideal forecast}`, pointwise case).** If `κ` is a regular conditional
probability of `Y` given `mF` whose conditional distributions everywhere belong to `S`, and
`T : ↥S → A` is measurable for the trace Giry $\sigma$-algebra, then the ideal point forecast
`ω ↦ T (κ.probabilityMeasure ω)` is `mF`-measurable. -/
theorem idealForecast_measurable_of_regularCondProb
    {mΩ mF : MeasurableSpace Ω} {P : @Measure Ω mΩ} {Y : Ω → 𝓨}
    {κ : @Kernel Ω 𝓨 mF _} (hκ : IsRegularCondProb mΩ mF P Y κ)
    {S : Set (ProbabilityMeasure 𝓨)}
    (hmem : ∀ ω, @Kernel.probabilityMeasure Ω 𝓨 _ mF κ hκ.1 ω ∈ S)
    {T : ↥S → A} (hT : Measurable T) :
    @Measurable Ω A mF _
      (fun ω ↦ T ⟨@Kernel.probabilityMeasure Ω 𝓨 _ mF κ hκ.1 ω, hmem ω⟩) := by
  have hk : @Measurable Ω (ProbabilityMeasure 𝓨) mF _
      (@Kernel.probabilityMeasure Ω 𝓨 _ mF κ hκ.1) :=
    @Kernel.measurable_probabilityMeasure Ω 𝓨 _ mF κ hκ.1
  exact hT.comp (Measurable.subtype_mk hk)

/-- **Lemma (`\label{lemma:ideal forecast}`, $\mathbb{P}$-a.e. / completion case).** If `κ` is a
regular conditional probability of `Y` given `mF` whose values belong to `S` for `P`-almost every
`ω`, `T : ↥S → A` is measurable for the trace Giry $\sigma$-algebra, and `f : Ω → A` agrees with
`ω ↦ T (κ.probabilityMeasure ω)` `P`-almost everywhere on `{ω | κ.probabilityMeasure ω ∈ S}`,
then `f` is measurable with respect to `eventuallyMeasurableSpace mF (ae P)` (the `P`-completion
of `mF`). -/
theorem idealForecast_eventuallyMeasurable_of_regularCondProb
    {mF : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → 𝓨}
    {κ : @Kernel Ω 𝓨 mF _} (hκ : IsRegularCondProb mΩ mF P Y κ)
    {S : Set (ProbabilityMeasure 𝓨)}
    (hmem : ∀ᵐ ω ∂P, @Kernel.probabilityMeasure Ω 𝓨 _ mF κ hκ.1 ω ∈ S)
    {T : ↥S → A} (hT : Measurable T) {f : Ω → A}
    (hf : ∀ᵐ ω ∂P, ∀ h : @Kernel.probabilityMeasure Ω 𝓨 _ mF κ hκ.1 ω ∈ S,
      f ω = T ⟨@Kernel.probabilityMeasure Ω 𝓨 _ mF κ hκ.1 ω, h⟩) :
    EventuallyMeasurable mF (ae P) f := by
  let k : Ω → ProbabilityMeasure 𝓨 := @Kernel.probabilityMeasure Ω 𝓨 _ mF κ hκ.1
  have hk : @Measurable Ω (ProbabilityMeasure 𝓨) mF _ k :=
    @Kernel.measurable_probabilityMeasure Ω 𝓨 _ mF κ hκ.1
  intro E hE
  obtain ⟨U, hU, hTU⟩ := (hT hE : MeasurableSet (T ⁻¹' E))
  refine ⟨k ⁻¹' U, hk hU, ?_⟩
  rw [eventuallyEqSet_iff]
  filter_upwards [hmem, hf] with ω hω hω_eq
  change (f ω ∈ E) ↔ (k ω ∈ U)
  rw [hω_eq hω]
  have hsub : (⟨k ω, hω⟩ : ↥S) ∈ Subtype.val ⁻¹' U ↔ k ω ∈ U := Iff.rfl
  rw [← hsub, hTU]
  rfl

/-- Ambient null-measurability corollary of
`ProbabilityTheory.idealForecast_eventuallyMeasurable_of_regularCondProb`: when `mF ≤ mΩ`, the
a.e.-defined ideal forecast `f` is `NullMeasurable f P` (and in particular `mΩ`-measurable when `P`
is complete). -/
theorem idealForecast_nullMeasurable_of_regularCondProb
    {mF : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] (hmF : mF ≤ mΩ)
    {P : Measure Ω} {Y : Ω → 𝓨}
    {κ : @Kernel Ω 𝓨 mF _} (hκ : IsRegularCondProb mΩ mF P Y κ)
    {S : Set (ProbabilityMeasure 𝓨)}
    (hmem : ∀ᵐ ω ∂P, @Kernel.probabilityMeasure Ω 𝓨 _ mF κ hκ.1 ω ∈ S)
    {T : ↥S → A} (hT : Measurable T) {f : Ω → A}
    (hf : ∀ᵐ ω ∂P, ∀ h : @Kernel.probabilityMeasure Ω 𝓨 _ mF κ hκ.1 ω ∈ S,
      f ω = T ⟨@Kernel.probabilityMeasure Ω 𝓨 _ mF κ hκ.1 ω, h⟩) :
    NullMeasurable f P := by
  have hev := idealForecast_eventuallyMeasurable_of_regularCondProb hκ hmem hT hf
  intro E hE
  obtain ⟨M, hM, hME⟩ := hev hE
  exact ⟨M, hmF M hM, hME⟩

/-- Trimmed-completion version of Lemma (`\label{lemma:ideal forecast}`): when `mF ≤ mΩ`, `S` is
Giry-measurable, and `f` equals `T (κ.probabilityMeasure ω)` whenever `κ.probabilityMeasure ω ∈ S`,
`f` is `NullMeasurable` with respect to `P.trim hmF` (measurable for `(P.trim hmF).completion`). -/
theorem idealForecast_nullMeasurable_trim_of_regularCondProb
    {mF : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] (hmF : mF ≤ mΩ)
    {P : Measure Ω} {Y : Ω → 𝓨}
    {κ : @Kernel Ω 𝓨 mF _} (hκ : IsRegularCondProb mΩ mF P Y κ)
    {S : Set (ProbabilityMeasure 𝓨)} (hS : MeasurableSet S)
    (hmem : ∀ᵐ ω ∂P, @Kernel.probabilityMeasure Ω 𝓨 _ mF κ hκ.1 ω ∈ S)
    {T : ↥S → A} (hT : Measurable T) {f : Ω → A}
    (hf : ∀ ω, ∀ h : @Kernel.probabilityMeasure Ω 𝓨 _ mF κ hκ.1 ω ∈ S,
      f ω = T ⟨@Kernel.probabilityMeasure Ω 𝓨 _ mF κ hκ.1 ω, h⟩) :
    @NullMeasurable Ω A mF _ f (P.trim hmF) := by
  let k : Ω → ProbabilityMeasure 𝓨 := @Kernel.probabilityMeasure Ω 𝓨 _ mF κ hκ.1
  have hk : @Measurable Ω (ProbabilityMeasure 𝓨) mF _ k :=
    @Kernel.measurable_probabilityMeasure Ω 𝓨 _ mF κ hκ.1
  have hN_mF : MeasurableSet[mF] (k ⁻¹' Sᶜ) := hk hS.compl
  have hN_null_P : P (k ⁻¹' Sᶜ) = 0 := by
    rw [ae_iff] at hmem
    exact hmem
  have hN_null_trim : (P.trim hmF) (k ⁻¹' Sᶜ) = 0 := by
    rw [trim_measurableSet_eq hmF hN_mF, hN_null_P]
  have hmem_trim : ∀ᵐ ω ∂(P.trim hmF), k ω ∈ S := by
    rw [ae_iff]
    exact hN_null_trim
  intro E hE
  obtain ⟨U, hU, hTU⟩ := (hT hE : MeasurableSet (T ⁻¹' E))
  refine ⟨k ⁻¹' U, hk hU, ?_⟩
  rw [eventuallyEqSet_iff]
  filter_upwards [hmem_trim] with ω hω
  change (f ω ∈ E) ↔ (k ω ∈ U)
  rw [hf ω hω]
  have hsub : (⟨k ω, hω⟩ : ↥S) ∈ Subtype.val ⁻¹' U ↔ k ω ∈ U := Iff.rfl
  rw [← hsub, hTU]
  rfl

/-- Representative version of Lemma (`\label{lemma:ideal forecast}`): when `S` is Giry-measurable
and `A` is nonempty, an a.e.-defined ideal forecast agrees `P`-almost everywhere with an
`mF`-measurable function `g : Ω → A`. -/
theorem idealForecast_exists_measurable_ae_eq_of_regularCondProb
    {mF : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → 𝓨}
    {κ : @Kernel Ω 𝓨 mF _} (hκ : IsRegularCondProb mΩ mF P Y κ)
    {S : Set (ProbabilityMeasure 𝓨)} (hS : MeasurableSet S)
    (hmem : ∀ᵐ ω ∂P, @Kernel.probabilityMeasure Ω 𝓨 _ mF κ hκ.1 ω ∈ S)
    [Nonempty A] {T : ↥S → A} (hT : Measurable T) {f : Ω → A}
    (hf : ∀ᵐ ω ∂P, ∀ h : @Kernel.probabilityMeasure Ω 𝓨 _ mF κ hκ.1 ω ∈ S,
      f ω = T ⟨@Kernel.probabilityMeasure Ω 𝓨 _ mF κ hκ.1 ω, h⟩) :
    ∃ g : Ω → A, @Measurable Ω A mF _ g ∧ f =ᵐ[P] g := by
  classical
  let k : Ω → ProbabilityMeasure 𝓨 := @Kernel.probabilityMeasure Ω 𝓨 _ mF κ hκ.1
  have hk : @Measurable Ω (ProbabilityMeasure 𝓨) mF _ k :=
    @Kernel.measurable_probabilityMeasure Ω 𝓨 _ mF κ hκ.1
  obtain ⟨a₀⟩ := ‹Nonempty A›
  let g : Ω → A := fun ω ↦ if h : k ω ∈ S then T ⟨k ω, h⟩ else a₀
  refine ⟨g, fun E hE ↦ ?_, ?_⟩
  · obtain ⟨U, hU, hTU⟩ := (hT hE : MeasurableSet (T ⁻¹' E))
    have hpre : g ⁻¹' E =
        (k ⁻¹' (S ∩ U)) ∪ (if a₀ ∈ E then k ⁻¹' Sᶜ else ∅) := by
      ext ω
      by_cases hω : k ω ∈ S
      · have hval : g ω = T ⟨k ω, hω⟩ := by
          dsimp only [g]
          split_ifs
          rfl
        change g ω ∈ E ↔ (k ω ∈ S ∧ k ω ∈ U) ∨ ω ∈ if a₀ ∈ E then k ⁻¹' Sᶜ else ∅
        rw [hval]
        have hsub : (⟨k ω, hω⟩ : ↥S) ∈ Subtype.val ⁻¹' U ↔ k ω ∈ U := Iff.rfl
        rw [← hsub, hTU]
        by_cases ha₀ : a₀ ∈ E <;> simp [hω, ha₀]
      · have hval : g ω = a₀ := by
          dsimp only [g]
          split_ifs
          rfl
        change g ω ∈ E ↔ (k ω ∈ S ∧ k ω ∈ U) ∨ ω ∈ if a₀ ∈ E then k ⁻¹' Sᶜ else ∅
        rw [hval]
        by_cases ha₀ : a₀ ∈ E <;> simp [hω, ha₀]
    rw [hpre]
    refine (hk (hS.inter hU)).union ?_
    split_ifs
    · exact hk hS.compl
    · exact @MeasurableSet.empty Ω mF
  · filter_upwards [hmem, hf] with ω hω hω_eq
    have hval : g ω = T ⟨k ω, hω⟩ := by
      dsimp only [g]
      split_ifs with h'
      · rfl
      · exact absurd hω h'
    rw [hval]
    exact hω_eq hω

end IdealForecast

/-! ### Conditional expectation and integrable-law examples (`\label{ex:moments}`) -/

/-- The family of probability measures on a normed space `E` with finite first absolute moment
$\int \|y\| \, dP(y) < \infty$. -/
def integrableProbaSet (E : Type*) [NormedAddCommGroup E] [MeasurableSpace E] :
    Set (ProbabilityMeasure E) :=
  {P : ProbabilityMeasure E | Integrable id (P : Measure E)}

/-- Definitional unfolding of `MeasureTheory.integrableProbaSet`. -/
theorem integrableProbaSet_def (E : Type*) [NormedAddCommGroup E] [MeasurableSpace E] :
    integrableProbaSet E = {P : ProbabilityMeasure E | Integrable id (P : Measure E)} :=
  rfl

/-- Membership characterization for `MeasureTheory.integrableProbaSet`. -/
@[simp, grind =]
theorem mem_integrableProbaSet_iff {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {P : ProbabilityMeasure E} :
    P ∈ integrableProbaSet E ↔ Integrable id (P : Measure E) :=
  Iff.rfl

/-- For a second-countable normed space `E` with open sets measurable, `integrableProbaSet E` is
Giry-measurable. -/
theorem measurableSet_integrableProbaSet {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [SecondCountableTopology E] :
    MeasurableSet (integrableProbaSet E) := by
  have hsm : StronglyMeasurable (id : E → E) := continuous_id.stronglyMeasurable
  have hlin : Measurable (fun P : ProbabilityMeasure E ↦ ∫⁻ y : E, ‖y‖ₑ ∂(P : Measure E)) :=
    (Measure.measurable_lintegral hsm.eNorm).comp measurable_subtype_coe
  have heq : integrableProbaSet E =
      (fun P : ProbabilityMeasure E ↦ ∫⁻ y : E, ‖y‖ₑ ∂(P : Measure E)) ⁻¹' Set.Iio ⊤ := by
    ext P
    simp [integrableProbaSet, Integrable, HasFiniteIntegral, hsm.aestronglyMeasurable]
  rw [heq]
  exact hlin measurableSet_Iio

/-- The family of probability measures on a subset `O : Set ℝ` whose underlying real coordinate
has finite first absolute moment $\int_O |y| \, dP(y) < \infty$. -/
def integrableProbaSetSub (O : Set ℝ) : Set (ProbabilityMeasure ↥O) :=
  {P : ProbabilityMeasure ↥O | Integrable Subtype.val (P : Measure ↥O)}

/-- Definitional unfolding of `MeasureTheory.integrableProbaSetSub`. -/
theorem integrableProbaSetSub_def (O : Set ℝ) :
    integrableProbaSetSub O =
      {P : ProbabilityMeasure ↥O | Integrable Subtype.val (P : Measure ↥O)} :=
  rfl

/-- Membership characterization for `MeasureTheory.integrableProbaSetSub`. -/
@[simp, grind =]
theorem mem_integrableProbaSetSub_iff {O : Set ℝ} {P : ProbabilityMeasure ↥O} :
    P ∈ integrableProbaSetSub O ↔ Integrable Subtype.val (P : Measure ↥O) :=
  Iff.rfl

/-- The expectation (mean) functional $T(\mathbb{P}) = \int y \, d\mathbb{P}(y)$ on
`ProbabilityMeasure ℝ` (returning `0` outside `integrableProbaSet ℝ` by Bochner convention). -/
noncomputable def meanFunctional (P : ProbabilityMeasure ℝ) : ℝ :=
  ∫ y, y ∂(P : Measure ℝ)

/-- Definitional unfolding of `MeasureTheory.meanFunctional`. -/
theorem meanFunctional_def :
    meanFunctional = fun P : ProbabilityMeasure ℝ ↦ ∫ y, y ∂(P : Measure ℝ) :=
  rfl

/-- Evaluation formula for `MeasureTheory.meanFunctional`. -/
@[simp, grind =]
theorem meanFunctional_apply (P : ProbabilityMeasure ℝ) :
    meanFunctional P = ∫ y, y ∂(P : Measure ℝ) :=
  rfl

/-- The expectation (mean) functional $T(\mathbb{P}) = \int_{\mathcal{O}} y \, d\mathbb{P}(y)$ on
a real observation domain `O : Set ℝ`. -/
noncomputable def meanFunctionalSub {O : Set ℝ} (P : ProbabilityMeasure ↥O) : ℝ :=
  ∫ y, (y : ℝ) ∂(P : Measure ↥O)

/-- Definitional unfolding of `MeasureTheory.meanFunctionalSub`. -/
theorem meanFunctionalSub_def (O : Set ℝ) :
    (meanFunctionalSub (O := O)) =
      fun P : ProbabilityMeasure ↥O ↦ ∫ y, (y : ℝ) ∂(P : Measure ↥O) :=
  rfl

/-- Evaluation formula for `MeasureTheory.meanFunctionalSub`. -/
@[simp, grind =]
theorem meanFunctionalSub_apply {O : Set ℝ} (P : ProbabilityMeasure ↥O) :
    meanFunctionalSub P = ∫ y, (y : ℝ) ∂(P : Measure ↥O) :=
  rfl

section CondExpBridge

private lemma compProd_map_eq_map_pair_aux {Ω Ω₀ 𝓨 : Type*} [mΩ : MeasurableSpace Ω]
    [mF : MeasurableSpace Ω₀] [m𝓨 : MeasurableSpace 𝓨]
    (e : Ω → Ω₀) (he : Measurable e)
    (P : Measure Ω) [IsFiniteMeasure P]
    (Y : Ω → 𝓨) (hY : AEMeasurable Y P)
    (κ : Kernel Ω₀ 𝓨) [IsMarkovKernel κ]
    (hreg : ∀ ⦃E₀ : Set Ω₀⦄, MeasurableSet E₀ → ∀ ⦃B : Set 𝓨⦄, MeasurableSet B →
      P (e ⁻¹' E₀ ∩ Y ⁻¹' B) = ∫⁻ ω in e ⁻¹' E₀, κ (e ω) B ∂P) :
    (P.map e) ⊗ₘ κ = P.map (fun ω ↦ (e ω, Y ω)) := by
  have : IsFiniteMeasure (P.map e) := inferInstance
  refine Measure.ext_prod fun {E₀ B} hE₀ hB ↦ ?_
  rw [Measure.compProd_apply_prod hE₀ hB, setLIntegral_map hE₀ (κ.measurable_coe hB) he,
    ← hreg hE₀ hB, Measure.map_apply_of_aemeasurable (he.aemeasurable.prodMk hY) (hE₀.prod hB)]
  rfl

private lemma ae_integrable_comp_aux {Ω Ω₀ 𝓨 : Type*} [mΩ : MeasurableSpace Ω]
    [mF : MeasurableSpace Ω₀] [m𝓨 : MeasurableSpace 𝓨]
    (e : Ω → Ω₀) (he : Measurable e)
    (P : Measure Ω) [IsFiniteMeasure P]
    (Y : Ω → 𝓨) (hY : AEMeasurable Y P)
    (φ : 𝓨 → ℝ) (hφ : StronglyMeasurable φ) (hφY : Integrable (fun ω ↦ φ (Y ω)) P)
    (κ : Kernel Ω₀ 𝓨) [IsMarkovKernel κ]
    (hreg : ∀ ⦃E₀ : Set Ω₀⦄, MeasurableSet E₀ → ∀ ⦃B : Set 𝓨⦄, MeasurableSet B →
      P (e ⁻¹' E₀ ∩ Y ⁻¹' B) = ∫⁻ ω in e ⁻¹' E₀, κ (e ω) B ∂P) :
    ∀ᵐ ω ∂P, Integrable φ (κ (e ω)) := by
  have hcp := compProd_map_eq_map_pair_aux e he P Y hY κ hreg
  have hint : Integrable (fun p : Ω₀ × 𝓨 ↦ φ p.2) ((P.map e) ⊗ₘ κ) := by
    rw [hcp]
    exact (integrable_map_measure (hφ.comp_measurable measurable_snd).aestronglyMeasurable
      (he.aemeasurable.prodMk hY)).2 hφY
  have hae : ∀ᵐ x ∂(P.map e), Integrable φ (κ x) := hint.ae_of_compProd
  have hmeas_set : MeasurableSet {x : Ω₀ | Integrable φ (κ x)} :=
    measurableSet_integrable hφ
  change P (e ⁻¹' {x : Ω₀ | Integrable φ (κ x)}ᶜ) = 0
  rw [← Measure.map_apply he hmeas_set.compl]
  rw [ae_iff] at hae
  exact hae

private lemma ae_eq_condExp_comp_aux {Ω Ω₀ 𝓨 : Type*} [mΩ : MeasurableSpace Ω]
    [mF : MeasurableSpace Ω₀] [m𝓨 : MeasurableSpace 𝓨]
    (e : Ω → Ω₀) (he : Measurable e)
    (P : Measure Ω) [IsFiniteMeasure P]
    (Y : Ω → 𝓨) (hY : AEMeasurable Y P)
    (φ : 𝓨 → ℝ) (hφ : StronglyMeasurable φ) (hφY : Integrable (fun ω ↦ φ (Y ω)) P)
    (κ : Kernel Ω₀ 𝓨) [IsMarkovKernel κ]
    (hreg : ∀ ⦃E₀ : Set Ω₀⦄, MeasurableSet E₀ → ∀ ⦃B : Set 𝓨⦄, MeasurableSet B →
      P (e ⁻¹' E₀ ∩ Y ⁻¹' B) = ∫⁻ ω in e ⁻¹' E₀, κ (e ω) B ∂P) :
    (fun ω ↦ ∫ y, φ y ∂(κ (e ω))) =ᵐ[P] P[(fun ω ↦ φ (Y ω)) | mF.comap e] := by
  have hcp := compProd_map_eq_map_pair_aux e he P Y hY κ hreg
  have hint_prod : Integrable (fun p : Ω₀ × 𝓨 ↦ φ p.2) ((P.map e) ⊗ₘ κ) := by
    rw [hcp]
    exact (integrable_map_measure (hφ.comp_measurable measurable_snd).aestronglyMeasurable
      (he.aemeasurable.prodMk hY)).2 hφY
  have hsm_κ : StronglyMeasurable (fun x : Ω₀ ↦ ∫ y, φ y ∂(κ x)) :=
    hφ.integral_kernel
  have hint_map : Integrable (fun x : Ω₀ ↦ ∫ y, φ y ∂(κ x)) (P.map e) :=
    hint_prod.integral_compProd
  have hint_P : Integrable (fun ω ↦ ∫ y, φ y ∂(κ (e ω))) P :=
    (integrable_map_measure hsm_κ.aestronglyMeasurable he.aemeasurable).1 hint_map
  have hm_le : mF.comap e ≤ mΩ := he.comap_le
  have hsm_comap : StronglyMeasurable[mF.comap e] (fun ω ↦ ∫ y, φ y ∂(κ (e ω))) :=
    hsm_κ.comp_measurable (comap_measurable e)
  refine ae_eq_condExp_of_forall_setIntegral_eq hm_le hφY
    (fun _ _ _ ↦ hint_P.integrableOn) (fun E hE _ ↦ ?_) hsm_comap.aestronglyMeasurable
  rcases hE with ⟨E₀, hE₀, rfl⟩
  rw [← setIntegral_map hE₀ hsm_κ.aestronglyMeasurable he.aemeasurable]
  have hset := Measure.setIntegral_compProd hE₀ MeasurableSet.univ hint_prod.integrableOn
  simp only [Measure.restrict_univ] at hset
  rw [← hset, hcp]
  refine (setIntegral_map (hE₀.prod MeasurableSet.univ)
    (hφ.comp_measurable measurable_snd).aestronglyMeasurable
    (he.aemeasurable.prodMk hY)).trans ?_
  have hpre : (fun ω ↦ (e ω, Y ω)) ⁻¹' (E₀ ×ˢ Set.univ) = e ⁻¹' E₀ := by
    ext ω
    simp
  rw [hpre]
  rfl

/-- If `Y : Ω → ℝ` is `P`-integrable and `κ` is a regular conditional probability of `Y` given
`mF ≤ mΩ`, then `id` is `κ ω`-integrable for `P`-almost every `ω`. -/
theorem ae_integrable_of_integrable
    {Ω : Type*} {mF : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] (hmF : mF ≤ mΩ)
    {P : Measure Ω} [IsFiniteMeasure P]
    {Y : Ω → ℝ} (hY : Integrable Y P)
    {κ : @Kernel Ω ℝ mF _} (hκ : IsRegularCondProb mΩ mF P Y κ) :
    ∀ᵐ ω ∂P, Integrable id (κ ω) :=
  @ae_integrable_comp_aux Ω Ω ℝ mΩ mF _ id (measurable_id'' hmF) P _ Y hY.aemeasurable
    id stronglyMeasurable_id hY κ hκ.1 hκ.2

/-- Consequently, for `P`-integrable `Y : Ω → ℝ`, the regular conditional distributions
`κ.probabilityMeasure ω` lie in `MeasureTheory.integrableProbaSet ℝ` for `P`-almost every `ω`. -/
theorem ae_mem_integrableProbaSet_of_integrable
    {Ω : Type*} {mF : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] (hmF : mF ≤ mΩ)
    {P : Measure Ω} [IsFiniteMeasure P]
    {Y : Ω → ℝ} (hY : Integrable Y P)
    {κ : @Kernel Ω ℝ mF _} (hκ : IsRegularCondProb mΩ mF P Y κ) :
    ∀ᵐ ω ∂P, @Kernel.probabilityMeasure Ω ℝ _ mF κ hκ.1 ω ∈ integrableProbaSet ℝ := by
  filter_upwards [ae_integrable_of_integrable hmF hY hκ] with ω hω
  simpa [mem_integrableProbaSet_iff, Kernel.probabilityMeasure_toMeasure] using hω

/-- Subtype observation-domain version of `ProbabilityTheory.ae_integrable_of_integrable`: for
`O : Set ℝ`, `Y : Ω → ↥O` with `AEMeasurable Y P` and `Integrable (fun ω ↦ (Y ω : ℝ)) P`, the
coordinate `Subtype.val` is `κ ω`-integrable for `P`-almost every `ω`. -/
theorem ae_integrable_of_integrable_sub
    {Ω : Type*} {O : Set ℝ} {mF : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] (hmF : mF ≤ mΩ)
    {P : Measure Ω} [IsFiniteMeasure P]
    {Y : Ω → ↥O} (hYm : AEMeasurable Y P) (hY : Integrable (fun ω ↦ (Y ω : ℝ)) P)
    {κ : @Kernel Ω ↥O mF _} (hκ : IsRegularCondProb mΩ mF P Y κ) :
    ∀ᵐ ω ∂P, Integrable Subtype.val (κ ω) :=
  @ae_integrable_comp_aux Ω Ω ↥O mΩ mF _ id (measurable_id'' hmF) P _ Y hYm
    Subtype.val continuous_subtype_val.stronglyMeasurable hY κ hκ.1 hκ.2

/-- **Conditional expectation as ideal forecast (`\label{ex:moments}`).** For `P`-integrable
`Y : Ω → ℝ` and any regular conditional probability `κ` of `Y` given `mF ≤ mΩ`, the ideal mean
forecast `ω ↦ meanFunctional (κ.probabilityMeasure ω)` agrees `P`-almost everywhere with
`P[Y | mF]`. -/
theorem meanFunctional_regularCondProb_ae_eq_condExp
    {Ω : Type*} {mF : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] (hmF : mF ≤ mΩ)
    {P : Measure Ω} [IsFiniteMeasure P]
    {Y : Ω → ℝ} (hY : Integrable Y P)
    {κ : @Kernel Ω ℝ mF _} (hκ : IsRegularCondProb mΩ mF P Y κ) :
    (fun ω ↦ meanFunctional (@Kernel.probabilityMeasure Ω ℝ _ mF κ hκ.1 ω)) =ᵐ[P]
      P[Y | mF] := by
  have h := @ae_eq_condExp_comp_aux Ω Ω ℝ mΩ mF _ id (measurable_id'' hmF) P _ Y hY.aemeasurable
    id stronglyMeasurable_id hY κ hκ.1 hκ.2
  simp only [meanFunctional_apply, Kernel.probabilityMeasure_toMeasure]
  simpa only [MeasurableSpace.comap_id, id_eq] using h

/-- Subtype observation-domain version of
`ProbabilityTheory.meanFunctional_regularCondProb_ae_eq_condExp`: for `O : Set ℝ`,
`ω ↦ meanFunctionalSub (κ.probabilityMeasure ω)` agrees `P`-almost everywhere with
`P[(fun ω ↦ (Y ω : ℝ)) | mF]`. -/
theorem meanFunctionalSub_regularCondProb_ae_eq_condExp
    {Ω : Type*} {O : Set ℝ} {mF : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] (hmF : mF ≤ mΩ)
    {P : Measure Ω} [IsFiniteMeasure P]
    {Y : Ω → ↥O} (hYm : AEMeasurable Y P) (hY : Integrable (fun ω ↦ (Y ω : ℝ)) P)
    {κ : @Kernel Ω ↥O mF _} (hκ : IsRegularCondProb mΩ mF P Y κ) :
    (fun ω ↦ meanFunctionalSub (@Kernel.probabilityMeasure Ω ↥O _ mF κ hκ.1 ω)) =ᵐ[P]
      P[(fun ω ↦ (Y ω : ℝ)) | mF] := by
  have h := @ae_eq_condExp_comp_aux Ω Ω ↥O mΩ mF _ id (measurable_id'' hmF) P _ Y hYm
    Subtype.val continuous_subtype_val.stronglyMeasurable hY κ hκ.1 hκ.2
  simp only [meanFunctionalSub_apply, Kernel.probabilityMeasure_toMeasure]
  simpa only [MeasurableSpace.comap_id, id_eq] using h

end CondExpBridge

/-! ### Non-constant Gaussian regular conditional probability witness -/

section GaussianWitness

private lemma measurable_gaussianReal_one :
    Measurable (fun μ : ℝ ↦ gaussianReal μ 1) :=
  measurable_gaussianReal.comp (measurable_id.prodMk measurable_const)

/-- Explicit Gaussian conditional probability kernel $\kappa((z, \varepsilon), \cdot) =
\mathcal{N}(z, 1)$ from $(\mathbb{R} \times \mathbb{R}, \sigma(\mathrm{fst}))$ to
$(\mathbb{R}, \mathcal{B}(\mathbb{R}))$. -/
noncomputable def gaussianWitnessKernel :
    Kernel[MeasurableSpace.comap Prod.fst inferInstance] (ℝ × ℝ) ℝ :=
  @Kernel.mk (ℝ × ℝ) ℝ (MeasurableSpace.comap Prod.fst inferInstance) inferInstance
    (fun ω ↦ gaussianReal ω.1 1)
    ((measurable_gaussianReal.comp (measurable_id.prodMk measurable_const)).comp
      (comap_measurable Prod.fst))

/-- Definitional unfolding of `ProbabilityTheory.gaussianWitnessKernel`. -/
theorem gaussianWitnessKernel_def :
    ⇑gaussianWitnessKernel = fun ω : ℝ × ℝ ↦ gaussianReal ω.1 1 :=
  rfl

/-- Evaluation formula for `ProbabilityTheory.gaussianWitnessKernel`. -/
@[simp, grind =]
theorem gaussianWitnessKernel_apply (ω : ℝ × ℝ) :
    gaussianWitnessKernel ω = gaussianReal ω.1 1 :=
  rfl

/-- `ProbabilityTheory.gaussianWitnessKernel` is a Markov kernel. -/
theorem isMarkovKernel_gaussianWitnessKernel :
    @IsMarkovKernel (ℝ × ℝ) ℝ (MeasurableSpace.comap Prod.fst inferInstance) inferInstance
      gaussianWitnessKernel := by
  let _ : MeasurableSpace (ℝ × ℝ) := MeasurableSpace.comap Prod.fst inferInstance
  refine ⟨fun ω ↦ ?_⟩
  rw [gaussianWitnessKernel_apply]
  infer_instance

/-- For $P = \mathcal{N}(0, 1) \otimes \mathcal{N}(0, 1)$ on $\mathbb{R} \times \mathbb{R}$,
$\mathcal{F} = \sigma(\mathrm{fst})$, and $Y(z, \varepsilon) = z + \varepsilon$,
`ProbabilityTheory.gaussianWitnessKernel` is a regular conditional probability of $Y$ given
$\mathcal{F}$. -/
theorem isRegularCondProb_gaussianWitnessKernel :
    IsRegularCondProb (inferInstance : MeasurableSpace (ℝ × ℝ))
      (MeasurableSpace.comap Prod.fst inferInstance)
      ((gaussianReal 0 1).prod (gaussianReal 0 1))
      (fun p ↦ p.1 + p.2)
      gaussianWitnessKernel := by
  refine ⟨isMarkovKernel_gaussianWitnessKernel, fun E hE B hB ↦ ?_⟩
  rcases hE with ⟨E₀, hE₀, rfl⟩
  let ν : Measure ℝ := gaussianReal 0 1
  have hprod : (ν.prod ν) (Prod.fst ⁻¹' E₀ ∩ (fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' B) =
      ∫⁻ z in E₀, gaussianReal z 1 B ∂ν := by
    have hS : MeasurableSet (Prod.fst ⁻¹' E₀ ∩ (fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' B) :=
      (measurable_fst hE₀).inter ((continuous_fst.add continuous_snd).measurable hB)
    rw [Measure.prod_apply hS, ← lintegral_indicator hE₀]
    refine lintegral_congr fun z ↦ ?_
    by_cases hz : z ∈ E₀
    · rw [indicator_of_mem hz]
      have hpre : Prod.mk z ⁻¹' (Prod.fst ⁻¹' E₀ ∩ (fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' B) =
          (z + ·) ⁻¹' B := by
        ext ε
        simp [hz]
      rw [hpre, ← Measure.map_apply (measurable_const_add z) hB,
        gaussianReal_map_const_add, zero_add]
    · rw [indicator_of_notMem hz]
      have hpre : Prod.mk z ⁻¹' (Prod.fst ⁻¹' E₀ ∩ (fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' B) = ∅ := by
        ext ε
        simp only [mem_preimage, mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
        exact fun h ↦ absurd h hz
      rw [hpre, measure_empty]
  have hrhs : ∫⁻ ω in Prod.fst ⁻¹' E₀, gaussianWitnessKernel ω B ∂(ν.prod ν) =
      ∫⁻ z in E₀, gaussianReal z 1 B ∂ν := by
    have hκB : Measurable (fun z : ℝ ↦ gaussianReal z 1 B) :=
      (Measure.measurable_coe hB).comp measurable_gaussianReal_one
    change ∫⁻ ω in Prod.fst ⁻¹' E₀, gaussianReal ω.1 1 B ∂(ν.prod ν) = _
    rw [← setLIntegral_map hE₀ hκB measurable_fst]
    change ∫⁻ z in E₀, gaussianReal z 1 B ∂((ν.prod ν).fst) = _
    rw [Measure.fst_prod]
  exact hprod.trans hrhs.symm

/-- `ProbabilityTheory.gaussianWitnessKernel` is non-constant: its conditional distributions at
`(0, 0)` and `(1, 0)` are distinct. -/
theorem gaussianWitnessKernel_zero_ne_one :
    @Kernel.probabilityMeasure (ℝ × ℝ) ℝ _ (MeasurableSpace.comap Prod.fst inferInstance)
        gaussianWitnessKernel isMarkovKernel_gaussianWitnessKernel (0, 0) ≠
      @Kernel.probabilityMeasure (ℝ × ℝ) ℝ _ (MeasurableSpace.comap Prod.fst inferInstance)
        gaussianWitnessKernel isMarkovKernel_gaussianWitnessKernel (1, 0) := by
  intro h
  have h1 : gaussianReal 0 1 = gaussianReal 1 1 := by
    have hm := congrArg ProbabilityMeasure.toMeasure h
    rw [@Kernel.probabilityMeasure_toMeasure (ℝ × ℝ) ℝ _
      (MeasurableSpace.comap Prod.fst inferInstance) gaussianWitnessKernel
      isMarkovKernel_gaussianWitnessKernel (0, 0)] at hm
    rw [@Kernel.probabilityMeasure_toMeasure (ℝ × ℝ) ℝ _
      (MeasurableSpace.comap Prod.fst inferInstance) gaussianWitnessKernel
      isMarkovKernel_gaussianWitnessKernel (1, 0)] at hm
    simpa [gaussianWitnessKernel_apply] using hm
  have h2 := (gaussianReal_ext_iff.mp h1).1
  norm_num at h2

/-- Every conditional distribution of `ProbabilityTheory.gaussianWitnessKernel` belongs to
`MeasureTheory.integrableProbaSet ℝ`. -/
theorem mem_integrableProbaSet_gaussianWitnessKernel (ω : ℝ × ℝ) :
    @Kernel.probabilityMeasure (ℝ × ℝ) ℝ _ (MeasurableSpace.comap Prod.fst inferInstance)
      gaussianWitnessKernel isMarkovKernel_gaussianWitnessKernel ω ∈ integrableProbaSet ℝ := by
  rw [mem_integrableProbaSet_iff]
  rw [@Kernel.probabilityMeasure_toMeasure (ℝ × ℝ) ℝ _
    (MeasurableSpace.comap Prod.fst inferInstance) gaussianWitnessKernel
    isMarkovKernel_gaussianWitnessKernel ω]
  rw [gaussianWitnessKernel_apply]
  exact (memLp_id_gaussianReal 1).integrable le_rfl

/-- The mean functional evaluated at `ProbabilityTheory.gaussianWitnessKernel` at `ω` equals
`ω.1`. -/
theorem meanFunctional_gaussianWitnessKernel (ω : ℝ × ℝ) :
    meanFunctional (@Kernel.probabilityMeasure (ℝ × ℝ) ℝ _
      (MeasurableSpace.comap Prod.fst inferInstance) gaussianWitnessKernel
      isMarkovKernel_gaussianWitnessKernel ω) = ω.1 := by
  rw [meanFunctional_apply]
  rw [@Kernel.probabilityMeasure_toMeasure (ℝ × ℝ) ℝ _
    (MeasurableSpace.comap Prod.fst inferInstance) gaussianWitnessKernel
    isMarkovKernel_gaussianWitnessKernel ω]
  rw [gaussianWitnessKernel_apply, integral_id_gaussianReal]

private lemma integrable_add_gaussian_prod :
    Integrable (fun p : ℝ × ℝ ↦ p.1 + p.2) ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have hid : Integrable id (gaussianReal 0 1) := (memLp_id_gaussianReal 1).integrable le_rfl
  have h1 : Integrable (Prod.fst : ℝ × ℝ → ℝ) ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    have hfst : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map Prod.fst = gaussianReal 0 1 :=
      Measure.fst_prod
    exact (integrable_map_measure measurable_id.aestronglyMeasurable
      measurable_fst.aemeasurable).1 (by rwa [hfst])
  have h2 : Integrable (Prod.snd : ℝ × ℝ → ℝ) ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    have hsnd : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map Prod.snd = gaussianReal 0 1 :=
      Measure.snd_prod
    exact (integrable_map_measure measurable_id.aestronglyMeasurable
      measurable_snd.aemeasurable).1 (by rwa [hsnd])
  exact h1.add h2

/-- Joint non-vacuity witness for the regular conditional probability and ideal forecast
framework: there exist a probability space `(Ω, mΩ, P)`, a sub-$\sigma$-algebra `mF ≤ mΩ`, an
integrable random variable `Y : Ω → ℝ`, and a regular conditional probability `κ` of `Y` given
`mF` whose conditional distributions everywhere belong to `integrableProbaSet ℝ`, take at least two
distinct values, and satisfy `(fun ω ↦ meanFunctional (κ.probabilityMeasure ω)) =ᵐ[P] P[Y | mF]`. -/
theorem exists_nontrivial_regularCondProb_witness :
    ∃ (Ω : Type) (mΩ mF : MeasurableSpace Ω) (_ : mF ≤ mΩ) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (Y : Ω → ℝ) (κ : @Kernel Ω ℝ mF _)
      (hκ : IsRegularCondProb mΩ mF P Y κ),
      @Integrable ℝ _ _ Ω mΩ Y P ∧
      (∀ ω, @Kernel.probabilityMeasure Ω ℝ _ mF κ hκ.1 ω ∈ integrableProbaSet ℝ) ∧
      (∃ ω₁ ω₂, @Kernel.probabilityMeasure Ω ℝ _ mF κ hκ.1 ω₁ ≠
        @Kernel.probabilityMeasure Ω ℝ _ mF κ hκ.1 ω₂) ∧
      (fun ω ↦ meanFunctional (@Kernel.probabilityMeasure Ω ℝ _ mF κ hκ.1 ω)) =ᵐ[P]
        condExp mF (m₀ := mΩ) P Y := by
  refine ⟨ℝ × ℝ, inferInstance, MeasurableSpace.comap Prod.fst inferInstance,
    measurable_fst.comap_le, (gaussianReal 0 1).prod (gaussianReal 0 1), inferInstance,
    (fun p ↦ p.1 + p.2), gaussianWitnessKernel, isRegularCondProb_gaussianWitnessKernel,
    integrable_add_gaussian_prod, mem_integrableProbaSet_gaussianWitnessKernel,
    ⟨(0, 0), (1, 0), gaussianWitnessKernel_zero_ne_one⟩,
    meanFunctional_regularCondProb_ae_eq_condExp measurable_fst.comap_le
      integrable_add_gaussian_prod isRegularCondProb_gaussianWitnessKernel⟩

end GaussianWitness

end Papers.arxiv_2203_08635
