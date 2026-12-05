module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jader E. Brasil, Elismar R. Oliveira,
   Rafael Rigão Souza, "Thermodynamic formalism for general iterated function systems with
   measures", arXiv:2211.04919, https://arxiv.org/abs/2211.04919. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Authors: Jader E. Brasil, Elismar R. Oliveira, Rafael Rigão Souza.
Title: "Thermodynamic formalism for general iterated function systems with measures",
arXiv:2211.04919 (arXiv:2211.04919v1), https://arxiv.org/abs/2211.04919.
Copyright © 2022 Jader E. Brasil, Elismar R. Oliveira, Rafael Rigão Souza.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Provided without warranties; see Section 5 (Disclaimer of Warranties and Limitation of
Liability) of CC BY 4.0. This Lean 4 module is an AI-generated formalization adapted from
the source preprint. No endorsement by the original authors is implied.
-/

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Papers.arxiv_2211_04919.TransferOperator
public import TauCeti.MeasureTheory.VectorMeasure.RegularSubmodule
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Markov Operator on Signed, Finite, and Probability Measures

Formalization of Definition 3.1 and carrier embeddings from Section 3 of
Jader E. Brasil, Elismar R. Oliveira, and Rafael Rigão Souza, *Thermodynamic formalism for general
iterated function systems with measures* (`arXiv:2211.04919v1`, https://arxiv.org/abs/2211.04919).

## Main declarations

- `signedMeasure_mem_regularSubmodule`, `signedMeasureEquivRegular`, `measureToRegular`,
  `probToRegular`, `norm_probToRegular`, `toDual_measureToRegular_apply`: identification of
  `SignedMeasure X` with `MeasureTheory.VectorMeasure.regularSubmodule X ℝ` and measure
  embeddings.
- `ifsMarkovMeasure`, `integral_ifsMarkovMeasure`, `integral_iterate_ifsMarkovMeasure`,
  `ifsMarkovMeasure_real_univ`, `ifsMarkovProb`, `continuous_ifsMarkovProb`,
  `integral_ifsMarkovProb`: Markov action on positive and probability measures, duality with $B_q$,
  and weak$^*$-continuity.
- `ifsMarkovSigned`, `ifsMarkovOp`, `norm_ifsMarkovOp`, `integral_ifsMarkovOp`,
  `toDual_ifsMarkovOp_apply`, `existsUnique_ifsMarkovOp`: bounded linear Markov operator
  $\mathcal{L}_q$ on signed measures of regular variation, operator norm, duality, and uniqueness.

## Source correspondence

- `arXiv:2211.04919v1`, Section 3:
  - Carriers $\mathscr{M}_s(X)$ and $\mathscr{M}_1(X)$: `signedMeasure_mem_regularSubmodule`,
    `signedMeasureEquivRegular`, `measureToRegular`, `probToRegular`.
  - Definition 3.1 (Markov operator $\mathcal{L}_q$): `ifsMarkovMeasure`, `ifsMarkovProb`,
    `ifsMarkovSigned`, `ifsMarkovOp`, `norm_ifsMarkovOp`, `integral_ifsMarkovOp`,
    `existsUnique_ifsMarkovOp`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2211_04919

/-! ### 1. Signed-Measure Regularity & Total-Variation Carrier on Compact Metric Borel Spaces -/

section SignedMeasureCarrier

private lemma integral_lsmul_eq_integral_mul {X : Type*} [MeasurableSpace X]
    (s : SignedMeasure X) (f : X → ℝ) :
    (∫ᵛ x, f x ∂•s) = ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℝ; s] := by
  have hB : (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) =
      ContinuousLinearMap.mul ℝ ℝ := by ext; simp
  rw [hB]

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- On a compact metric Borel space $X$, every finite Borel signed measure has finite regular
variation and therefore belongs to `MeasureTheory.VectorMeasure.regularSubmodule X ℝ`. -/
theorem signedMeasure_mem_regularSubmodule (s : SignedMeasure X) :
    (s : VectorMeasure X ℝ) ∈ VectorMeasure.regularSubmodule X ℝ := by
  rw [VectorMeasure.mem_regularSubmodule]
  infer_instance

/-- Linear equivalence identifying `SignedMeasure X` on a compact metric Borel space $X$ with the
total-variation normed space `MeasureTheory.VectorMeasure.regularSubmodule X ℝ`. -/
noncomputable def signedMeasureEquivRegular :
    SignedMeasure X ≃ₗ[ℝ] VectorMeasure.regularSubmodule X ℝ where
  toFun s := ⟨s, signedMeasure_mem_regularSubmodule s⟩
  invFun μ := (μ : SignedMeasure X)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem signedMeasureEquivRegular_def (s : SignedMeasure X) :
    signedMeasureEquivRegular s = ⟨s, signedMeasure_mem_regularSubmodule s⟩ := by rfl

@[simp, grind =]
theorem coe_signedMeasureEquivRegular_apply (s : SignedMeasure X) :
    (signedMeasureEquivRegular s : SignedMeasure X) = s := by rfl

@[simp, grind =]
theorem signedMeasureEquivRegular_symm_apply (μ : VectorMeasure.regularSubmodule X ℝ) :
    signedMeasureEquivRegular.symm μ = (μ : SignedMeasure X) := by rfl

/-- Total-variation norm formula for `signedMeasureEquivRegular s`: $|s|(X)$. -/
theorem norm_signedMeasureEquivRegular (s : SignedMeasure X) :
    ‖signedMeasureEquivRegular s‖ = s.totalVariation.real Set.univ := by
  rw [VectorMeasure.regularSubmodule.norm_def, coe_signedMeasureEquivRegular_apply,
    SignedMeasure.totalVariation_eq_variation]

/-- Canonical embedding of a finite Borel measure $\mu$ on a compact metric space $X$ into
`MeasureTheory.VectorMeasure.regularSubmodule X ℝ`. -/
noncomputable def measureToRegular (μ : Measure X) [IsFiniteMeasure μ] :
    VectorMeasure.regularSubmodule X ℝ :=
  signedMeasureEquivRegular μ.toSignedMeasure

theorem measureToRegular_def (μ : Measure X) [IsFiniteMeasure μ] :
    measureToRegular μ = signedMeasureEquivRegular μ.toSignedMeasure := by rfl

@[simp, grind =]
theorem coe_measureToRegular (μ : Measure X) [IsFiniteMeasure μ] :
    (measureToRegular μ : SignedMeasure X) = μ.toSignedMeasure := by rfl

/-- `measureToRegular` is injective on finite Borel measures. -/
theorem measureToRegular_eq_iff {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    measureToRegular μ = measureToRegular ν ↔ μ = ν := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hs : μ.toSignedMeasure = ν.toSignedMeasure := by
    simpa using congrArg (signedMeasureEquivRegular (X := X)).symm h
  ext A hA
  have hreal : μ.real A = ν.real A := by
    simpa [Measure.toSignedMeasure_apply_measurable hA] using congr($hs A)
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ A), ← ENNReal.ofReal_toReal (measure_ne_top ν A)]
  exact congrArg ENNReal.ofReal hreal

@[simp, grind =]
theorem norm_measureToRegular (μ : Measure X) [IsFiniteMeasure μ] :
    ‖measureToRegular μ‖ = μ.real Set.univ := by
  rw [VectorMeasure.regularSubmodule.norm_def, coe_measureToRegular,
    Measure.variation_toSignedMeasure]

@[grind =]
theorem toDual_measureToRegular_apply (μ : Measure X) [IsFiniteMeasure μ] (f : C(X, ℝ)) :
    VectorMeasure.regularSubmodule.toDual X ℝ (measureToRegular μ) f = ∫ x, f x ∂μ := by
  rw [VectorMeasure.regularSubmodule.toDual_apply, coe_measureToRegular,
    VectorMeasure.integral_mul_toSignedMeasure]

@[grind =]
theorem integral_coe_measureToRegular (μ : Measure X) [IsFiniteMeasure μ] (f : X → ℝ) :
    (∫ᵛ x, f x ∂•(measureToRegular μ : SignedMeasure X)) = ∫ x, f x ∂μ := by
  rw [integral_lsmul_eq_integral_mul, coe_measureToRegular,
    VectorMeasure.integral_mul_toSignedMeasure]

/-- Canonical embedding of $\nu \in \mathscr{M}_1(X)$ into `regularSubmodule X ℝ`. -/
noncomputable def probToRegular (ν : ProbabilityMeasure X) : VectorMeasure.regularSubmodule X ℝ :=
  measureToRegular (ν : Measure X)

theorem probToRegular_def (ν : ProbabilityMeasure X) :
    probToRegular ν = measureToRegular (ν : Measure X) := by rfl

@[simp, grind =]
theorem coe_probToRegular (ν : ProbabilityMeasure X) :
    (probToRegular ν : SignedMeasure X) = (ν : Measure X).toSignedMeasure := by rfl

/-- Injectivity of `probToRegular` on Borel probability measures. -/
theorem probToRegular_injective : Function.Injective (probToRegular (X := X)) :=
  fun _ _ h ↦ ProbabilityMeasure.toMeasure_injective (measureToRegular_eq_iff.mp h)

@[simp, grind =]
theorem norm_probToRegular (ν : ProbabilityMeasure X) : ‖probToRegular ν‖ = 1 := by
  rw [probToRegular_def, norm_measureToRegular, probReal_univ]

@[grind =]
theorem toDual_probToRegular_apply (ν : ProbabilityMeasure X) (f : C(X, ℝ)) :
    VectorMeasure.regularSubmodule.toDual X ℝ (probToRegular ν) f = ∫ x, f x ∂(ν : Measure X) :=
  toDual_measureToRegular_apply (ν : Measure X) f

@[grind =]
theorem integral_coe_probToRegular (ν : ProbabilityMeasure X) (f : X → ℝ) :
    (∫ᵛ x, f x ∂•(probToRegular ν : SignedMeasure X)) = ∫ x, f x ∂(ν : Measure X) :=
  integral_coe_measureToRegular (ν : Measure X) f

end SignedMeasureCarrier

/-! ### 2. Markov Operator on Positive, Probability, and Signed Measures -/

section MarkovMeasureBasic

variable {Θ X : Type*} [TopologicalSpace Θ] [MeasurableSpace Θ]
  [TopologicalSpace X] [MeasurableSpace X] {τ : Θ → X → X} {q : X → Measure Θ}

/-- Action of the Markov operator associated to an `IFSm` $(\tau, q)$ on positive Borel measures
$\mu$ on $X$, pushing $\mu \otimes_m q$ forward along $(x, \theta) \mapsto \tau_\theta(x)$. -/
noncomputable def ifsMarkovMeasure (hR : IsMeasuredIFS τ q) (μ : Measure X) : Measure X :=
  (μ ⊗ₘ hR.kernel).map (fun p : X × Θ ↦ τ p.2 p.1)

theorem ifsMarkovMeasure_def (hR : IsMeasuredIFS τ q) (μ : Measure X) :
    ifsMarkovMeasure hR μ = (μ ⊗ₘ hR.kernel).map (fun p : X × Θ ↦ τ p.2 p.1) := by rfl

/-- For any finite Borel measure $\mu$ on $X$, `ifsMarkovMeasure hR μ` is a finite Borel measure. -/
instance instIsFiniteMeasureIfsMarkovMeasure (hR : IsMeasuredIFS τ q) (μ : Measure X)
    [IsFiniteMeasure μ] : IsFiniteMeasure (ifsMarkovMeasure hR μ) := by
  rw [ifsMarkovMeasure_def]
  infer_instance

@[simp, grind =]
theorem ifsMarkovMeasure_zero (hR : IsMeasuredIFS τ q) :
    ifsMarkovMeasure hR 0 = 0 := by
  simp [ifsMarkovMeasure_def]

/-- For a normalized `IFSm`, `ifsMarkovMeasure` preserves probability measures. -/
theorem IsNormalizedMeasuredIFS.isProbabilityMeasure_ifsMarkovMeasure
    (hR : IsNormalizedMeasuredIFS τ q) (μ : Measure X) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (ifsMarkovMeasure hR.isMeasuredIFS μ) := by
  have : IsMarkovKernel hR.isMeasuredIFS.kernel := hR.isMarkovKernel
  rw [ifsMarkovMeasure_def]
  infer_instance

/-- Probability Markov operator $\mathcal{L}_q : \mathscr{M}_1(X) \to \mathscr{M}_1(X)$ for a
normalized `IFSm`, describing one-step distribution evolution $Z_{j+1} = \tau_{\theta_j}(Z_j)$
with $\theta_j \sim q_{Z_j}$. -/
noncomputable def ifsMarkovProb (hR : IsNormalizedMeasuredIFS τ q)
    (μ : ProbabilityMeasure X) : ProbabilityMeasure X :=
  ⟨ifsMarkovMeasure hR.isMeasuredIFS (μ : Measure X),
    hR.isProbabilityMeasure_ifsMarkovMeasure (μ : Measure X)⟩

theorem ifsMarkovProb_def (hR : IsNormalizedMeasuredIFS τ q) (μ : ProbabilityMeasure X) :
    ifsMarkovProb hR μ =
      ⟨ifsMarkovMeasure hR.isMeasuredIFS (μ : Measure X),
        hR.isProbabilityMeasure_ifsMarkovMeasure (μ : Measure X)⟩ := by rfl

@[simp, grind =]
theorem coe_ifsMarkovProb (hR : IsNormalizedMeasuredIFS τ q) (μ : ProbabilityMeasure X) :
    (ifsMarkovProb hR μ : Measure X) = ifsMarkovMeasure hR.isMeasuredIFS (μ : Measure X) := by rfl

@[simp, grind =]
theorem coe_iterate_ifsMarkovProb (hR : IsNormalizedMeasuredIFS τ q) (N : ℕ)
    (μ : ProbabilityMeasure X) :
    (((ifsMarkovProb hR)^[N] μ : ProbabilityMeasure X) : Measure X) =
      (ifsMarkovMeasure hR.isMeasuredIFS)^[N] (μ : Measure X) := by
  induction N generalizing μ with
  | zero => rfl
  | succ N ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, coe_ifsMarkovProb]

end MarkovMeasureBasic

section MarkovMeasureMeasurable

variable {Θ X : Type*} [TopologicalSpace Θ] [MeasurableSpace Θ]
  [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace (Θ × X)] [BorelSpace X]
  {τ : Θ → X → X} {q : X → Measure Θ}

/-- Evaluation of `ifsMarkovMeasure hR μ` on a measurable set $A \subseteq X$:
$\mathcal{L}_q(\mu)(A) = \int_X q_x(\{\theta \in \Theta : \tau_\theta(x) \in A\}) \, d\mu(x)$. -/
theorem ifsMarkovMeasure_apply (hR : IsMeasuredIFS τ q) (μ : Measure X) [SFinite μ] {A : Set X}
    (hA : MeasurableSet A) :
    ifsMarkovMeasure hR μ A = ∫⁻ x, q x {θ : Θ | τ θ x ∈ A} ∂μ := by
  have hmeas : Measurable (fun p : X × Θ ↦ τ p.2 p.1) :=
    hR.isContinuousIFS.measurable_uncurry_swap
  rw [ifsMarkovMeasure_def, Measure.map_apply hmeas hA, Measure.compProd_apply (hmeas hA)]
  simp_rw [hR.kernel_apply]
  rfl

/-- Additivity of `ifsMarkovMeasure` on s-finite measures. -/
theorem ifsMarkovMeasure_add (hR : IsMeasuredIFS τ q) (μ ν : Measure X) [SFinite μ] [SFinite ν] :
    ifsMarkovMeasure hR (μ + ν) = ifsMarkovMeasure hR μ + ifsMarkovMeasure hR ν := by
  rw [ifsMarkovMeasure_def, ifsMarkovMeasure_def, ifsMarkovMeasure_def, Measure.compProd_add_left,
    Measure.map_add _ _ hR.isContinuousIFS.measurable_uncurry_swap]

/-- Compatibility of `ifsMarkovMeasure` with `ℝ≥0∞`-scalar multiplication on s-finite measures. -/
theorem ifsMarkovMeasure_smul (hR : IsMeasuredIFS τ q) (c : ℝ≥0∞) (μ : Measure X) [SFinite μ] :
    ifsMarkovMeasure hR (c • μ) = c • ifsMarkovMeasure hR μ := by
  rw [ifsMarkovMeasure_def, ifsMarkovMeasure_def, Measure.compProd_smul_left,
    Measure.map_smul _ hR.isContinuousIFS.measurable_uncurry_swap.aemeasurable]

end MarkovMeasureMeasurable

section MarkovOperatorCompact

variable {Θ X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  {τ : Θ → X → X} {q : X → Measure Θ}

/-- Duality identity between `ifsMarkovMeasure` and `ifsTransferOp` on finite Borel measures:
$\int_X f \, d[\mathcal{L}_q(\mu)] = \int_X (B_q f) \, d\mu$ for all $f \in C(X, \mathbb{R})$. -/
theorem integral_ifsMarkovMeasure (hR : IsMeasuredIFS τ q) (μ : Measure X) [IsFiniteMeasure μ]
    (f : C(X, ℝ)) :
    ∫ x, f x ∂ifsMarkovMeasure hR μ = ∫ x, ifsTransferOp hR f x ∂μ := by
  have hφ_cont : Continuous (fun p : X × Θ ↦ τ p.2 p.1) :=
    hR.isContinuousIFS.continuous_uncurry.comp continuous_swap
  have hint : Integrable (fun p : X × Θ ↦ f (τ p.2 p.1)) (μ ⊗ₘ hR.kernel) :=
    (f.continuous.comp hφ_cont).integrable_of_compactSpace
  rw [ifsMarkovMeasure_def,
    integral_map hφ_cont.measurable.aemeasurable f.continuous.aestronglyMeasurable,
    Measure.integral_compProd hint]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [hR.kernel_apply, ← ifsTransferOp_apply]

/-- Iterated duality identity: $\int_X f \, d[\mathcal{L}_q^N(\mu)] = \int_X (B_q^N f) \, d\mu$. -/
theorem integral_iterate_ifsMarkovMeasure (hR : IsMeasuredIFS τ q) (N : ℕ) (μ : Measure X)
    [IsFiniteMeasure μ] (f : C(X, ℝ)) :
    ∫ x, f x ∂((ifsMarkovMeasure hR)^[N] μ) = ∫ x, ((ifsTransferOp hR ^ N) f) x ∂μ := by
  induction N generalizing μ with
  | zero => simp
  | succ N ih =>
    rw [Function.iterate_succ_apply, ih (ifsMarkovMeasure hR μ), integral_ifsMarkovMeasure]
    have hpow : (ifsTransferOp hR ^ (N + 1)) f =
        ifsTransferOp hR ((ifsTransferOp hR ^ N) f) := by
      rw [pow_succ', mul_apply_eq_comp]
    simp_rw [hpow]

/-- Real total mass formula for `ifsMarkovMeasure`:
$\mathcal{L}_q(\mu)(X) = \int_X q_x(\Theta) \, d\mu(x)$. -/
theorem ifsMarkovMeasure_real_univ (hR : IsMeasuredIFS τ q) (μ : Measure X) [IsFiniteMeasure μ] :
    (ifsMarkovMeasure hR μ).real Set.univ = ∫ x, (q x).real Set.univ ∂μ := by
  calc
    (ifsMarkovMeasure hR μ).real Set.univ
      = ∫ x, (1 : C(X, ℝ)) x ∂ifsMarkovMeasure hR μ := by simp [integral_const]
    _ = ∫ x, ifsTransferOp hR 1 x ∂μ := integral_ifsMarkovMeasure hR μ 1
    _ = ∫ x, (q x).real Set.univ ∂μ := by simp_rw [ifsTransferOp_one_apply]

private lemma ifsMarkovMeasure_real_univ_le_supMass_mul (hR : IsMeasuredIFS τ q) (μ : Measure X)
    [IsFiniteMeasure μ] :
    (ifsMarkovMeasure hR μ).real Set.univ ≤ supMass q * μ.real Set.univ := by
  rw [ifsMarkovMeasure_real_univ]
  calc
    ∫ x, (q x).real Set.univ ∂μ ≤ ∫ _, supMass q ∂μ :=
      integral_mono hR.continuous_mass.integrable_of_compactSpace (integrable_const _)
        fun x ↦ hR.mass_le_supMass x
    _ = supMass q * μ.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]

/-- Integral duality identity for `ifsMarkovProb` on probability measures:
$\int_X f \, d[\mathcal{L}_q(\mu)] = \int_X (B_q f) \, d\mu$ for all $f \in C(X, \mathbb{R})$. -/
@[grind =]
theorem integral_ifsMarkovProb (hR : IsNormalizedMeasuredIFS τ q) (μ : ProbabilityMeasure X)
    (f : C(X, ℝ)) :
    ∫ x, f x ∂(ifsMarkovProb hR μ : Measure X) =
      ∫ x, ifsTransferOp hR.isMeasuredIFS f x ∂(μ : Measure X) := by
  rw [coe_ifsMarkovProb, integral_ifsMarkovMeasure]

/-- Iterated integral formula for $(`ifsMarkovProb hR`)^{[N]}$. -/
theorem integral_iterate_ifsMarkovProb (hR : IsNormalizedMeasuredIFS τ q) (N : ℕ)
    (μ : ProbabilityMeasure X) (f : C(X, ℝ)) :
    ∫ x, f x ∂(((ifsMarkovProb hR)^[N] μ : ProbabilityMeasure X) : Measure X) =
      ∫ x, ((ifsTransferOp hR.isMeasuredIFS ^ N) f) x ∂(μ : Measure X) := by
  rw [coe_iterate_ifsMarkovProb, integral_iterate_ifsMarkovMeasure]

/-- Weak$^*$-continuity of the probability Markov operator `ifsMarkovProb` on
`ProbabilityMeasure X`. -/
theorem continuous_ifsMarkovProb (hR : IsNormalizedMeasuredIFS τ q) :
    Continuous (ifsMarkovProb hR) := by
  refine ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral.mpr fun f ↦ ?_
  simp_rw [integral_ifsMarkovProb]
  exact ProbabilityMeasure.continuous_integral_continuousMap (ifsTransferOp hR.isMeasuredIFS f)

private noncomputable def ifsMarkovSignedFun (hR : IsMeasuredIFS τ q) (s : SignedMeasure X) :
    SignedMeasure X :=
  (ifsMarkovMeasure hR s.toJordanDecomposition.posPart).toSignedMeasure -
    (ifsMarkovMeasure hR s.toJordanDecomposition.negPart).toSignedMeasure

private lemma integral_mul_ifsMarkovSignedFun (hR : IsMeasuredIFS τ q) (s : SignedMeasure X)
    (f : C(X, ℝ)) :
    (∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℝ; ifsMarkovSignedFun hR s]) =
      ∫ᵛ x, ifsTransferOp hR f x ∂[ContinuousLinearMap.mul ℝ ℝ; s] := by
  rw [ifsMarkovSignedFun,
    VectorMeasure.integral_mul_toSignedMeasure_sub
      (f.integrable (ifsMarkovMeasure hR s.toJordanDecomposition.posPart))
      (f.integrable (ifsMarkovMeasure hR s.toJordanDecomposition.negPart)),
    integral_ifsMarkovMeasure, integral_ifsMarkovMeasure,
    ← VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart s
      ((ifsTransferOp hR f).integrable s.variation)]

/-- Real-linear Markov operator on `SignedMeasure X` defined via Jordan decomposition. -/
noncomputable def ifsMarkovSigned (hR : IsMeasuredIFS τ q) :
    SignedMeasure X →ₗ[ℝ] SignedMeasure X where
  toFun := ifsMarkovSignedFun hR
  map_add' s₁ s₂ := VectorMeasure.ext_of_integral_eq_on_continuousMap fun f ↦ by
    rw [integral_mul_ifsMarkovSignedFun,
      VectorMeasure.integral_add_vectorMeasure ((ifsTransferOp hR f).integrable s₁.variation)
        ((ifsTransferOp hR f).integrable s₂.variation),
      ← integral_mul_ifsMarkovSignedFun, ← integral_mul_ifsMarkovSignedFun,
      ← VectorMeasure.integral_add_vectorMeasure
        (f.integrable (ifsMarkovSignedFun hR s₁).variation)
        (f.integrable (ifsMarkovSignedFun hR s₂).variation)]
  map_smul' _ _ := VectorMeasure.ext_of_integral_eq_on_continuousMap fun _ ↦ by
    simp [integral_mul_ifsMarkovSignedFun]

theorem ifsMarkovSigned_def (hR : IsMeasuredIFS τ q) (s : SignedMeasure X) :
    ifsMarkovSigned hR s =
      (ifsMarkovMeasure hR s.toJordanDecomposition.posPart).toSignedMeasure -
        (ifsMarkovMeasure hR s.toJordanDecomposition.negPart).toSignedMeasure := by rfl

/-- Duality identity $\int_X f \, d[\mathcal{L}_q(s)] = \int_X (B_q f) \, ds$. -/
theorem integral_ifsMarkovSigned (hR : IsMeasuredIFS τ q) (s : SignedMeasure X) (f : C(X, ℝ)) :
    (∫ᵛ x, f x ∂•ifsMarkovSigned hR s) = ∫ᵛ x, ifsTransferOp hR f x ∂•s := by
  rw [integral_lsmul_eq_integral_mul, integral_lsmul_eq_integral_mul]
  exact integral_mul_ifsMarkovSignedFun hR s f

@[simp, grind =]
theorem ifsMarkovSigned_toSignedMeasure (hR : IsMeasuredIFS τ q) (μ : Measure X)
    [IsFiniteMeasure μ] :
    ifsMarkovSigned hR μ.toSignedMeasure = (ifsMarkovMeasure hR μ).toSignedMeasure :=
  VectorMeasure.ext_of_integral_eq_on_continuousMap fun f ↦ by
    rw [← integral_lsmul_eq_integral_mul, integral_ifsMarkovSigned, integral_lsmul_eq_integral_mul,
      VectorMeasure.integral_mul_toSignedMeasure, VectorMeasure.integral_mul_toSignedMeasure,
      integral_ifsMarkovMeasure]

private lemma norm_ifsMarkovSigned_le (hR : IsMeasuredIFS τ q)
    (μ : VectorMeasure.regularSubmodule X ℝ) :
    ‖signedMeasureEquivRegular (ifsMarkovSigned hR (μ : SignedMeasure X))‖ ≤ supMass q * ‖μ‖ := by
  set s : SignedMeasure X := (μ : SignedMeasure X)
  set u : Measure X := ifsMarkovMeasure hR s.toJordanDecomposition.posPart
  set v : Measure X := ifsMarkovMeasure hR s.toJordanDecomposition.negPart
  have hvar : (ifsMarkovSigned hR s).variation ≤ u + v := by
    rw [ifsMarkovSigned_def]; exact VectorMeasure.variation_sub_le.trans_eq (by simp [u, v])
  calc
    ‖signedMeasureEquivRegular (ifsMarkovSigned hR s)‖
      = (ifsMarkovSigned hR s).variation.real Set.univ := by
          rw [VectorMeasure.regularSubmodule.norm_def, coe_signedMeasureEquivRegular_apply]
    _ ≤ (u + v).real Set.univ := ENNReal.toReal_mono (measure_ne_top _ _) (hvar Set.univ)
    _ = u.real Set.univ + v.real Set.univ := measureReal_add_apply
    _ ≤ supMass q * s.toJordanDecomposition.posPart.real Set.univ +
          supMass q * s.toJordanDecomposition.negPart.real Set.univ :=
          add_le_add (ifsMarkovMeasure_real_univ_le_supMass_mul hR _)
            (ifsMarkovMeasure_real_univ_le_supMass_mul hR _)
    _ = supMass q * s.totalVariation.real Set.univ := by
          rw [← mul_add, SignedMeasure.totalVariation, measureReal_add_apply]
    _ = supMass q * ‖μ‖ := by
          rw [SignedMeasure.totalVariation_eq_variation, VectorMeasure.regularSubmodule.norm_def]

/-- Bounded linear Markov operator $\mathcal{L}_q$ on `VectorMeasure.regularSubmodule X ℝ`. -/
noncomputable def ifsMarkovOp (hR : IsMeasuredIFS τ q) :
    VectorMeasure.regularSubmodule X ℝ →L[ℝ] VectorMeasure.regularSubmodule X ℝ :=
  LinearMap.mkContinuous
    (signedMeasureEquivRegular.toLinearMap.comp
      ((ifsMarkovSigned hR).comp signedMeasureEquivRegular.symm.toLinearMap))
    (supMass q) (norm_ifsMarkovSigned_le hR)

theorem toLinearMap_ifsMarkovOp (hR : IsMeasuredIFS τ q) :
    (ifsMarkovOp hR).toLinearMap =
      signedMeasureEquivRegular.toLinearMap.comp
        ((ifsMarkovSigned hR).comp signedMeasureEquivRegular.symm.toLinearMap) := by rfl

@[simp, grind =]
theorem coe_ifsMarkovOp_apply (hR : IsMeasuredIFS τ q)
    (μ : VectorMeasure.regularSubmodule X ℝ) :
    (ifsMarkovOp hR μ : SignedMeasure X) = ifsMarkovSigned hR (μ : SignedMeasure X) := by rfl

@[simp, grind =]
theorem ifsMarkovOp_signedMeasureEquivRegular (hR : IsMeasuredIFS τ q) (s : SignedMeasure X) :
    ifsMarkovOp hR (signedMeasureEquivRegular s) =
      signedMeasureEquivRegular (ifsMarkovSigned hR s) := by rfl

@[simp, grind =]
theorem ifsMarkovOp_measureToRegular (hR : IsMeasuredIFS τ q) (μ : Measure X)
    [IsFiniteMeasure μ] :
    ifsMarkovOp hR (measureToRegular μ) = measureToRegular (ifsMarkovMeasure hR μ) := by
  apply Subtype.ext
  rw [coe_ifsMarkovOp_apply, coe_measureToRegular, coe_measureToRegular,
    ifsMarkovSigned_toSignedMeasure]

@[grind =]
theorem ifsMarkovOp_probToRegular_of_normalized (hR : IsNormalizedMeasuredIFS τ q)
    (ν : ProbabilityMeasure X) :
    ifsMarkovOp hR.isMeasuredIFS (probToRegular ν) = probToRegular (ifsMarkovProb hR ν) := by
  apply Subtype.ext
  rw [coe_ifsMarkovOp_apply, coe_probToRegular, coe_probToRegular,
    ifsMarkovSigned_toSignedMeasure]
  ext A hA; simp [Measure.toSignedMeasure_apply_measurable hA, coe_ifsMarkovProb]

/-- Duality identity $\int_X f \, d[\mathcal{L}_q(\mu)] = \int_X (B_q f) \, d\mu$ for
`ifsMarkovOp`. -/
theorem integral_ifsMarkovOp (hR : IsMeasuredIFS τ q)
    (μ : VectorMeasure.regularSubmodule X ℝ) (f : C(X, ℝ)) :
    (∫ᵛ x, f x ∂•(ifsMarkovOp hR μ : SignedMeasure X)) =
      ∫ᵛ x, ifsTransferOp hR f x ∂•(μ : SignedMeasure X) := by
  rw [coe_ifsMarkovOp_apply, integral_ifsMarkovSigned]

/-- Iterated duality identity for `ifsMarkovOp ^ N` and `ifsTransferOp ^ N`. -/
theorem integral_ifsMarkovOp_pow (hR : IsMeasuredIFS τ q) (N : ℕ)
    (μ : VectorMeasure.regularSubmodule X ℝ) (f : C(X, ℝ)) :
    (∫ᵛ x, f x ∂•(((ifsMarkovOp hR ^ N) μ) : SignedMeasure X)) =
      ∫ᵛ x, ((ifsTransferOp hR ^ N) f) x ∂•(μ : SignedMeasure X) := by
  induction N generalizing μ with
  | zero => simp
  | succ N ih =>
    have hL : (ifsMarkovOp hR ^ (N + 1)) μ = (ifsMarkovOp hR ^ N) (ifsMarkovOp hR μ) := by
      rw [pow_succ, mul_apply_eq_comp]
    have hB : (ifsTransferOp hR ^ (N + 1)) f = ifsTransferOp hR ((ifsTransferOp hR ^ N) f) := by
      rw [pow_succ', mul_apply_eq_comp]
    rw [hL, ih (ifsMarkovOp hR μ), integral_ifsMarkovOp, ← hB]

/-- Transpose action of `ifsMarkovOp` under `regularSubmodule.toDual`. -/
theorem toDual_ifsMarkovOp_apply (hR : IsMeasuredIFS τ q)
    (μ : VectorMeasure.regularSubmodule X ℝ) (f : C(X, ℝ)) :
    VectorMeasure.regularSubmodule.toDual X ℝ (ifsMarkovOp hR μ) f =
      VectorMeasure.regularSubmodule.toDual X ℝ μ (ifsTransferOp hR f) := by
  rw [VectorMeasure.regularSubmodule.toDual_apply, VectorMeasure.regularSubmodule.toDual_apply,
    ← integral_lsmul_eq_integral_mul, ← integral_lsmul_eq_integral_mul, integral_ifsMarkovOp]

/-- Existence and uniqueness of the bounded linear Markov operator $\mathcal{L}_q$ satisfying
$\int_X f \, d[\mathcal{L}_q(\mu)] = \int_X (B_q f) \, d\mu$ on $C(X, \mathbb{R})$. -/
theorem existsUnique_ifsMarkovOp (hR : IsMeasuredIFS τ q) :
    ∃! L : VectorMeasure.regularSubmodule X ℝ →L[ℝ] VectorMeasure.regularSubmodule X ℝ,
      ∀ (μ : VectorMeasure.regularSubmodule X ℝ) (f : C(X, ℝ)),
        (∫ᵛ x, f x ∂•(L μ : SignedMeasure X)) =
          ∫ᵛ x, ifsTransferOp hR f x ∂•(μ : SignedMeasure X) := by
  refine ⟨ifsMarkovOp hR, integral_ifsMarkovOp hR, fun L hL ↦ ?_⟩
  ext1 μ; apply VectorMeasure.regularSubmodule.toDual_injective; ext f
  rw [VectorMeasure.regularSubmodule.toDual_apply, VectorMeasure.regularSubmodule.toDual_apply,
    ← integral_lsmul_eq_integral_mul, ← integral_lsmul_eq_integral_mul, hL μ f,
    integral_ifsMarkovOp]

/-- Exact operator norm $\|\mathcal{L}_q\| = \sup_{x \in X} q_x(\Theta)$. -/
theorem norm_ifsMarkovOp (hR : IsMeasuredIFS τ q) : ‖ifsMarkovOp hR‖ = supMass q := by
  refine le_antisymm ?_ ?_
  · unfold ifsMarkovOp; exact LinearMap.mkContinuous_norm_le _ hR.supMass_nonneg _
  rw [supMass_def]
  refine csSup_le (hR.univ_nonempty.image _) ?_
  rintro _ ⟨x, -, rfl⟩
  let δ : VectorMeasure.regularSubmodule X ℝ := VectorMeasure.regularSubmodule.dirac x
  have heval : (q x).real Set.univ =
      VectorMeasure.regularSubmodule.toDual X ℝ (ifsMarkovOp hR δ) 1 := by
    rw [toDual_ifsMarkovOp_apply, VectorMeasure.regularSubmodule.toDual_dirac_apply,
      ifsTransferOp_one_apply]
  have h1_le : ‖(1 : C(X, ℝ))‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).mpr fun _ ↦ by simp
  calc
    (q x).real Set.univ
      ≤ ‖VectorMeasure.regularSubmodule.toDual X ℝ (ifsMarkovOp hR δ) 1‖ :=
          heval ▸ Real.le_norm_self _
    _ ≤ ‖VectorMeasure.regularSubmodule.toDual X ℝ (ifsMarkovOp hR δ)‖ * ‖(1 : C(X, ℝ))‖ :=
          (VectorMeasure.regularSubmodule.toDual X ℝ (ifsMarkovOp hR δ)).le_opNorm 1
    _ ≤ ‖ifsMarkovOp hR δ‖ * 1 :=
          mul_le_mul (VectorMeasure.regularSubmodule.norm_toDual_le _) h1_le
            (norm_nonneg _) (norm_nonneg _)
    _ ≤ ‖ifsMarkovOp hR‖ * ‖δ‖ := by rw [mul_one]; exact (ifsMarkovOp hR).le_opNorm δ
    _ = ‖ifsMarkovOp hR‖ := by rw [VectorMeasure.regularSubmodule.norm_dirac, mul_one]

/-- For a normalized `IFSm`, $\|\mathcal{L}_q\| = 1$. -/
@[grind =]
theorem norm_ifsMarkovOp_of_normalized (hR : IsNormalizedMeasuredIFS τ q) :
    ‖ifsMarkovOp hR.isMeasuredIFS‖ = 1 := by rw [norm_ifsMarkovOp, hR.supMass_eq_one]

end MarkovOperatorCompact

end Papers.arxiv_2211_04919
