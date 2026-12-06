module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johanna Ziegel, David Ginsbourger, Lutz
   Dümbgen, "Characteristic kernels on Hilbert spaces, Banach spaces, and on sets of measures",
   arXiv:2206.07588 (v1), https://arxiv.org/abs/2206.07588. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import PaperLib.Analysis.CompletelyMonotone.Schoenberg
public import PaperLib.NumericalAnalysis.Approximation.Kernel
public import TauCeti.Analysis.CompletelyMonotone.Laplace.Representation
public import TauCeti.Analysis.PositiveDefinite.Kernel.MeanEmbedding

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Preliminaries on Kernel Mean Embeddings, Kernel Scores, and Characteristic Kernels

This module formalizes Section 2 of Ziegel, Ginsbourger, and Dümbgen
(arXiv:2206.07588v1):

- **Spaces of finite signed measures**: Jordan decomposition parts `posPart`, `negPart`,
  total-variation majorant `totalVarMeasure`, signed integrals `signedIntegral` and
  `signedDoubleIntegral`, zero-total-mass signed measures $\mathcal{M}_0(X)$
  (`isZeroTotalMass`), and finite signed Radon measures $\mathcal{M}^*(X)$
  (`IsRadonSignedMeasure`).
- **Kernel mean embeddings, kernel scores, and MMD**: Pettis/RKHS inner-product identities, the
  proper kernel scoring rule
  `kernelScore`, and maximum mean discrepancy `mmd`.
- **Integrally strictly positive definite and characteristic kernels** (`Definition 2.1`):
  `IsIntegrallyStrictlyPosDef` and `IsCharacteristicKernel`, plus their equivalence on
  $\mathcal{M}_0(X)$ for bounded measurable kernels (`isCharacteristicKernel_iff_ispd_zeroMass`).
- **Kernel mixture lemma**: `signedDoubleIntegral_integralKernel`,
  `isIntegrallyStrictlyPosDef_integralKernel`, and `isCharacteristicKernel_integralKernel`.
- **Radial Laplace kernel profiles $\Phi_\infty$ and $\Phi_\infty^+$**:
  `IsLaplaceKernelProfile` and `IsStrictLaplaceKernelProfile`.
-/

public section

open MeasureTheory Set Filter
open scoped ComplexOrder ENNReal NNReal InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2206_07588

/-! ### Finite signed measures and signed integrals -/

section SignedMeasures

variable {X : Type*} [MeasurableSpace X]

/-- Positive part $\mu_+$ of a finite signed measure $\mu$ via its Jordan decomposition. -/
@[expose, nolint defsWithUnderscore]
noncomputable def posPart (μ : SignedMeasure X) : Measure X :=
  μ.toJordanDecomposition.posPart

/-- Negative part $\mu_-$ of a finite signed measure $\mu$ via its Jordan decomposition. -/
@[expose, nolint defsWithUnderscore]
noncomputable def negPart (μ : SignedMeasure X) : Measure X :=
  μ.toJordanDecomposition.negPart

instance instIsFiniteMeasurePosPart (μ : SignedMeasure X) : IsFiniteMeasure (posPart μ) :=
  μ.toJordanDecomposition.posPart_finite

instance instIsFiniteMeasureNegPart (μ : SignedMeasure X) : IsFiniteMeasure (negPart μ) :=
  μ.toJordanDecomposition.negPart_finite

/-- Total variation majorant $|\mu| = \mu_+ + \mu_-$ of a finite signed measure $\mu$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def totalVarMeasure (μ : SignedMeasure X) : Measure X :=
  posPart μ + negPart μ

instance instIsFiniteMeasureTotalVarMeasure (μ : SignedMeasure X) :
    IsFiniteMeasure (totalVarMeasure μ) := by
  unfold totalVarMeasure
  infer_instance

theorem posPart_le_totalVarMeasure (μ : SignedMeasure X) : posPart μ ≤ totalVarMeasure μ :=
  Measure.le_add_right le_rfl

theorem negPart_le_totalVarMeasure (μ : SignedMeasure X) : negPart μ ≤ totalVarMeasure μ :=
  Measure.le_add_left le_rfl

/-- Jordan decomposition identity $\mu = \mu_+ - \mu_-$. -/
theorem toSignedMeasure_posPart_sub_negPart (μ : SignedMeasure X) :
    (posPart μ).toSignedMeasure - (negPart μ).toSignedMeasure = μ :=
  μ.toSignedMeasure_toJordanDecomposition

private theorem eq_of_toSignedMeasure_eq {P Q : Measure X} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (h : P.toSignedMeasure = Q.toSignedMeasure) : P = Q := by
  ext s hs
  have happly : P.toSignedMeasure s = Q.toSignedMeasure s := congrFun (congrArg DFunLike.coe h) s
  rw [Measure.toSignedMeasure_apply_measurable hs, Measure.toSignedMeasure_apply_measurable hs]
    at happly
  unfold Measure.real at happly
  rw [ENNReal.toReal_eq_toReal_iff] at happly
  rcases happly with h1 | ⟨_, h2⟩ | ⟨h1, _⟩
  · exact h1
  · exact absurd h2 (measure_ne_top Q s)
  · exact absurd h1 (measure_ne_top P s)

/-- A finite signed measure $\mu$ vanishes iff its Jordan parts coincide ($\mu_+ = \mu_-$). -/
theorem eq_zero_iff_posPart_eq_negPart (μ : SignedMeasure X) :
    μ = 0 ↔ posPart μ = negPart μ := by
  constructor
  · intro hμ
    have hsub : (posPart μ).toSignedMeasure - (negPart μ).toSignedMeasure = 0 := by
      rw [toSignedMeasure_posPart_sub_negPart, hμ]
    exact eq_of_toSignedMeasure_eq (sub_eq_zero.mp hsub)
  · intro heq
    rw [← toSignedMeasure_posPart_sub_negPart μ]
    ext s hs
    simp [heq]

/-- Difference of two finite measures as a finite signed measure. -/
@[expose, nolint defsWithUnderscore]
noncomputable def signedDiff (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    SignedMeasure X :=
  P.toSignedMeasure - Q.toSignedMeasure

@[simp] theorem signedDiff_apply (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (s : Set X) :
    signedDiff P Q s = P.toSignedMeasure s - Q.toSignedMeasure s := rfl

theorem signedDiff_eq_zero_iff (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    signedDiff P Q = 0 ↔ P = Q := by
  simp only [signedDiff, sub_eq_zero]
  exact ⟨eq_of_toSignedMeasure_eq, fun h ↦ h ▸ rfl⟩

theorem signedDiff_measure_eq (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    P + negPart (signedDiff P Q) = Q + posPart (signedDiff P Q) := by
  apply eq_of_toSignedMeasure_eq
  have h1 : P.toSignedMeasure - Q.toSignedMeasure =
      (posPart (signedDiff P Q)).toSignedMeasure - (negPart (signedDiff P Q)).toSignedMeasure :=
    (toSignedMeasure_posPart_sub_negPart (signedDiff P Q)).symm
  rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add]
  rw [sub_eq_sub_iff_add_eq_add] at h1
  exact h1.trans (add_comm _ _)

theorem posPart_signedDiff_le (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    posPart (signedDiff P Q) ≤ P := by
  set μ := signedDiff P Q
  obtain ⟨s, hs, hpos_s, hneg_sc⟩ := μ.toJordanDecomposition.mutuallySingular
  refine Measure.le_iff.mpr fun t _ ↦ ?_
  have hdecomp : posPart μ t = posPart μ (t ∩ s) + posPart μ (t \ s) :=
    (measure_inter_add_sdiff t hs).symm
  have hpos_zero : posPart μ (t ∩ s) = 0 :=
    measure_mono_null inter_subset_right hpos_s
  have hneg_zero : negPart μ (t \ s) = 0 :=
    measure_mono_null (fun _ h ↦ h.2) hneg_sc
  have h1 : posPart μ (t \ s) ≤ (Q + posPart μ) (t \ s) := by simp
  rw [← signedDiff_measure_eq P Q, add_apply, hneg_zero, add_zero] at h1
  rw [hdecomp, hpos_zero, zero_add]
  exact h1.trans (measure_mono sdiff_subset)

theorem negPart_signedDiff_le (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    negPart (signedDiff P Q) ≤ Q := by
  set μ := signedDiff P Q
  obtain ⟨s, hs, hpos_s, hneg_sc⟩ := μ.toJordanDecomposition.mutuallySingular
  refine Measure.le_iff.mpr fun t _ ↦ ?_
  have hdecomp : negPart μ t = negPart μ (t ∩ s) + negPart μ (t \ s) :=
    (measure_inter_add_sdiff t hs).symm
  have hpos_zero : posPart μ (t ∩ s) = 0 :=
    measure_mono_null inter_subset_right hpos_s
  have hneg_zero : negPart μ (t \ s) = 0 :=
    measure_mono_null (fun _ h ↦ h.2) hneg_sc
  have h1 : negPart μ (t ∩ s) ≤ (P + negPart μ) (t ∩ s) := by simp
  rw [signedDiff_measure_eq P Q, add_apply, hpos_zero, add_zero] at h1
  rw [hdecomp, hneg_zero, add_zero]
  exact h1.trans (measure_mono inter_subset_left)

/-- Signed integral $\int_X f \, d\mu = \int_X f \, d\mu_+ - \int_X f \, d\mu_-$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def signedIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : SignedMeasure X) (f : X → E) : E :=
  ∫ x, f x ∂posPart μ - ∫ x, f x ∂negPart μ

/-- Definitional unfolding of `signedIntegral`. -/
theorem signedIntegral_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : SignedMeasure X) (f : X → E) :
    signedIntegral μ f = ∫ x, f x ∂posPart μ - ∫ x, f x ∂negPart μ := rfl

/-- Iterated double signed integral $\int_X \int_X k(x, y) \, d\mu(y) \, d\mu(x)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def signedDoubleIntegral (μ : SignedMeasure X) (k : X → X → ℝ) : ℝ :=
  signedIntegral μ (fun x ↦ signedIntegral μ (fun y ↦ k x y))

/-- Definitional unfolding of `signedDoubleIntegral`. -/
theorem signedDoubleIntegral_def (μ : SignedMeasure X) (k : X → X → ℝ) :
    signedDoubleIntegral μ k = signedIntegral μ (fun x ↦ signedIntegral μ (fun y ↦ k x y)) := rfl

@[simp]
theorem signedIntegral_zero_measure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : X → E) : signedIntegral (0 : SignedMeasure X) f = 0 := by
  have h : posPart (0 : SignedMeasure X) = negPart (0 : SignedMeasure X) :=
    (eq_zero_iff_posPart_eq_negPart 0).mp rfl
  simp [signedIntegral, h]

@[simp]
theorem signedDoubleIntegral_zero_measure (k : X → X → ℝ) :
    signedDoubleIntegral (0 : SignedMeasure X) k = 0 := by
  simp [signedDoubleIntegral]

theorem signedIntegral_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : SignedMeasure X) (f : X → E) :
    signedIntegral μ (-f) = -signedIntegral μ f := by
  simp [signedIntegral, integral_neg, sub_eq_add_neg, add_comm]

theorem signedIntegral_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : SignedMeasure X) {f g : X → E}
    (hf : Integrable f (totalVarMeasure μ)) (hg : Integrable g (totalVarMeasure μ)) :
    signedIntegral μ (f - g) = signedIntegral μ f - signedIntegral μ g := by
  have hf' := integrable_add_measure.mp hf
  have hg' := integrable_add_measure.mp hg
  simp only [signedIntegral, Pi.sub_apply, integral_sub hf'.1 hg'.1, integral_sub hf'.2 hg'.2]
  abel

theorem signedDoubleIntegral_eq_four_integrals (μ : SignedMeasure X) {k : X → X → ℝ}
    (hk_prod : Integrable (Function.uncurry k) ((totalVarMeasure μ).prod (totalVarMeasure μ))) :
    signedDoubleIntegral μ k =
      ((∫ x, ∫ y, k x y ∂posPart μ ∂posPart μ) - (∫ x, ∫ y, k x y ∂negPart μ ∂posPart μ)) -
      ((∫ x, ∫ y, k x y ∂posPart μ ∂negPart μ) - (∫ x, ∫ y, k x y ∂negPart μ ∂negPart μ)) := by
  have hp_le : posPart μ ≤ totalVarMeasure μ := posPart_le_totalVarMeasure μ
  have hn_le : negPart μ ≤ totalVarMeasure μ := negPart_le_totalVarMeasure μ
  have hpp : Integrable (Function.uncurry k) ((posPart μ).prod (posPart μ)) :=
    hk_prod.mono_measure (Measure.prod_mono hp_le hp_le)
  have hpn : Integrable (Function.uncurry k) ((posPart μ).prod (negPart μ)) :=
    hk_prod.mono_measure (Measure.prod_mono hp_le hn_le)
  have hnp : Integrable (Function.uncurry k) ((negPart μ).prod (posPart μ)) :=
    hk_prod.mono_measure (Measure.prod_mono hn_le hp_le)
  have hnn : Integrable (Function.uncurry k) ((negPart μ).prod (negPart μ)) :=
    hk_prod.mono_measure (Measure.prod_mono hn_le hn_le)
  unfold signedDoubleIntegral signedIntegral
  congr 1
  · exact integral_sub hpp.integral_prod_left hpn.integral_prod_left
  · exact integral_sub hnp.integral_prod_left hnn.integral_prod_left

theorem signedIntegral_signedDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] {f : X → E}
    (hP : Integrable f P) (hQ : Integrable f Q) :
    signedIntegral (signedDiff P Q) f = ∫ x, f x ∂P - ∫ x, f x ∂Q := by
  set μ := signedDiff P Q
  have hpos : Integrable f (posPart μ) := hP.mono_measure (posPart_signedDiff_le P Q)
  have hneg : Integrable f (negPart μ) := hQ.mono_measure (negPart_signedDiff_le P Q)
  have hmeas := signedDiff_measure_eq P Q
  have hsum : ∫ x, f x ∂(P + negPart μ) = ∫ x, f x ∂(Q + posPart μ) := by rw [hmeas]
  rw [integral_add_measure hP hneg, integral_add_measure hQ hpos] at hsum
  unfold signedIntegral
  exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm (∫ x, f x ∂posPart μ), ← hsum, add_comm])

theorem signedDoubleIntegral_signedDiff
    (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] {k : X → X → ℝ}
    (hk_prod : Integrable (Function.uncurry k) ((P + Q).prod (P + Q)))
    (hk_sect : ∀ x, Integrable (k x) (P + Q)) :
    signedDoubleIntegral (signedDiff P Q) k =
      (∫ x, ∫ y, k x y ∂P ∂P) - (∫ x, ∫ y, k x y ∂Q ∂P) -
      ((∫ x, ∫ y, k x y ∂P ∂Q) - (∫ x, ∫ y, k x y ∂Q ∂Q)) := by
  have hint_x (x : X) :
      signedIntegral (signedDiff P Q) (fun y ↦ k x y) =
        ∫ y, k x y ∂P - ∫ y, k x y ∂Q := by
    have hs := integrable_add_measure.mp (hk_sect x)
    exact signedIntegral_signedDiff P Q hs.1 hs.2
  have hP_le : P ≤ P + Q := Measure.le_add_right le_rfl
  have hQ_le : Q ≤ P + Q := Measure.le_add_left le_rfl
  have hPP : Integrable (Function.uncurry k) (P.prod P) :=
    hk_prod.mono_measure (Measure.prod_mono hP_le hP_le)
  have hPQ : Integrable (Function.uncurry k) (P.prod Q) :=
    hk_prod.mono_measure (Measure.prod_mono hP_le hQ_le)
  have hQP : Integrable (Function.uncurry k) (Q.prod P) :=
    hk_prod.mono_measure (Measure.prod_mono hQ_le hP_le)
  have hQQ : Integrable (Function.uncurry k) (Q.prod Q) :=
    hk_prod.mono_measure (Measure.prod_mono hQ_le hQ_le)
  have h1 : Integrable (fun x ↦ signedIntegral (signedDiff P Q) (fun y ↦ k x y)) P := by
    simp_rw [hint_x]
    exact hPP.integral_prod_left.sub hPQ.integral_prod_left
  have h2 : Integrable (fun x ↦ signedIntegral (signedDiff P Q) (fun y ↦ k x y)) Q := by
    simp_rw [hint_x]
    exact hQP.integral_prod_left.sub hQQ.integral_prod_left
  unfold signedDoubleIntegral
  rw [signedIntegral_signedDiff P Q h1 h2]
  have hsubP : (∫ x, signedIntegral (signedDiff P Q) (fun y ↦ k x y) ∂P) =
      (∫ x, ∫ y, k x y ∂P ∂P) - ∫ x, ∫ y, k x y ∂Q ∂P := by
    simp_rw [hint_x]
    exact integral_sub hPP.integral_prod_left hPQ.integral_prod_left
  have hsubQ : (∫ x, signedIntegral (signedDiff P Q) (fun y ↦ k x y) ∂Q) =
      (∫ x, ∫ y, k x y ∂P ∂Q) - ∫ x, ∫ y, k x y ∂Q ∂Q := by
    simp_rw [hint_x]
    exact integral_sub hQP.integral_prod_left hQQ.integral_prod_left
  rw [hsubP, hsubQ]

/-- Zero-total-mass predicate $\mathcal{M}_0(X) := \{\mu \in \mathcal{M}(X) \mid \mu(X) = 0\}$. -/
@[expose, nolint defsWithUnderscore]
def isZeroTotalMass (μ : SignedMeasure X) : Prop :=
  μ Set.univ = 0

theorem isZeroTotalMass_iff_posPart_eq_negPart_univ (μ : SignedMeasure X) :
    isZeroTotalMass μ ↔ posPart μ Set.univ = negPart μ Set.univ := by
  conv_lhs =>
    rw [isZeroTotalMass, ← toSignedMeasure_posPart_sub_negPart μ,
      sub_apply, Measure.toSignedMeasure_apply_measurable MeasurableSet.univ,
      Measure.toSignedMeasure_apply_measurable MeasurableSet.univ, sub_eq_zero]
  unfold Measure.real
  rw [ENNReal.toReal_eq_toReal_iff]
  simp [measure_ne_top]

theorem isZeroTotalMass_signedDiff_of_prob (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    isZeroTotalMass (signedDiff P Q) := by
  rw [isZeroTotalMass, signedDiff, sub_apply,
    Measure.toSignedMeasure_apply_measurable MeasurableSet.univ,
    Measure.toSignedMeasure_apply_measurable MeasurableSet.univ]
  simp

/-- Finite signed Radon measure predicate $\mathcal{M}^*(X)$: both Jordan parts are inner regular
with respect to compact sets. -/
@[expose, nolint defsWithUnderscore]
def IsRadonSignedMeasure [TopologicalSpace X] (μ : SignedMeasure X) : Prop :=
  (posPart μ).InnerRegular ∧ (negPart μ).InnerRegular

/-- Ulam's theorem: on a Polish Borel space, every finite signed measure is Radon. -/
theorem isRadonSignedMeasure_of_polish [TopologicalSpace X] [PolishSpace X] [BorelSpace X]
    (μ : SignedMeasure X) : IsRadonSignedMeasure μ :=
  ⟨inferInstance, inferInstance⟩

end SignedMeasures

/-! ### Reproducing kernel Hilbert spaces, kernel mean embeddings, kernel scores, and MMD -/

section KernelMeanEmbeddings

variable {X : Type*} [MeasurableSpace X]

/-- Kernel mean embedding $\Phi_k(\mu) = \int_X \Phi_k(x)\,d\mu_+(x) - \int_X \Phi_k(x)\,d\mu_-(x)$
of a finite signed measure $\mu$ into the Kolmogorov RKHS of a real positive-semidefinite kernel
$k : X \to X \to \mathbb{R}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def signedKernelMeanEmbedding {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    (μ : SignedMeasure X) : hk.KolmogorovSpace :=
  hk.kernelMeanEmbedding (posPart μ) - hk.kernelMeanEmbedding (negPart μ)

/-- Definitional unfolding of `signedKernelMeanEmbedding`. -/
theorem signedKernelMeanEmbedding_def {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    (μ : SignedMeasure X) :
    signedKernelMeanEmbedding hk μ =
      hk.kernelMeanEmbedding (posPart μ) - hk.kernelMeanEmbedding (negPart μ) := rfl

/-- Pettis integral characterization of `signedKernelMeanEmbedding`. -/
theorem inner_signedKernelMeanEmbedding {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    {μ : SignedMeasure X} (hInt : Integrable hk.kolmogorovFeature (totalVarMeasure μ))
    (w : hk.KolmogorovSpace) :
    ⟪w, signedKernelMeanEmbedding hk μ⟫_ℝ =
      signedIntegral μ (fun x ↦ ⟪w, hk.kolmogorovFeature x⟫_ℝ) := by
  have hparts := integrable_add_measure.mp hInt
  unfold signedKernelMeanEmbedding signedIntegral
  rw [inner_sub_right, hk.kernelMeanEmbedding_def, hk.kernelMeanEmbedding_def,
    ← integral_inner hparts.1, ← integral_inner hparts.2]

/-- Pettis integral identity in an arbitrary real `RKHS ℝ H X ℝ`. -/
theorem inner_rkhs_signedEmbedding {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] {μ : SignedMeasure X}
    (hInt : Integrable (fun x ↦ RKHS.kerFun H x 1) (totalVarMeasure μ)) (w : H) :
    ⟪w, (∫ x, RKHS.kerFun H x 1 ∂posPart μ) - (∫ x, RKHS.kerFun H x 1 ∂negPart μ)⟫_ℝ =
      signedIntegral μ (fun x ↦ w x) := by
  have hparts := integrable_add_measure.mp hInt
  rw [inner_sub_right, ← integral_inner hparts.1, ← integral_inner hparts.2]
  simp [signedIntegral]

private theorem inner_kernelMeanEmbedding_symm {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    {m₁ m₂ : Measure X}
    (hm₁ : Integrable hk.kolmogorovFeature m₁) (hm₂ : Integrable hk.kolmogorovFeature m₂) :
    ⟪hk.kernelMeanEmbedding m₁, hk.kernelMeanEmbedding m₂⟫_ℝ =
      ∫ y, ∫ x, k y x ∂m₂ ∂m₁ := by
  have h : ⟪hk.kernelMeanEmbedding m₂, hk.kernelMeanEmbedding m₁⟫_ℝ =
      ∫ y, ∫ x, k x y ∂m₂ ∂m₁ :=
    hk.inner_kernelMeanEmbedding hm₂ hm₁
  rw [real_inner_comm] at h
  rw [h]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simpa using hk.isHermitian.apply y x

/-- RKHS squared norm formula:
$\|\Phi_k(\mu)\|_{H_k}^2 = \int_X \int_X k(x, x')\,d\mu(x')\,d\mu(x)$. -/
theorem norm_signedKernelMeanEmbedding_sq {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    {μ : SignedMeasure X} (hInt : Integrable hk.kolmogorovFeature (totalVarMeasure μ)) :
    ‖signedKernelMeanEmbedding hk μ‖ ^ 2 = signedDoubleIntegral μ k := by
  have hparts := integrable_add_measure.mp hInt
  unfold signedKernelMeanEmbedding signedDoubleIntegral signedIntegral
  rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    inner_kernelMeanEmbedding_symm hk hparts.1 hparts.1,
    inner_kernelMeanEmbedding_symm hk hparts.1 hparts.2,
    inner_kernelMeanEmbedding_symm hk hparts.2 hparts.2]
  have h1 : Integrable (fun x ↦ ∫ y, k x y ∂posPart μ) (posPart μ) := by
    have h := hparts.1.inner_const (𝕜 := ℝ) (hk.kernelMeanEmbedding (posPart μ))
    have heq : (fun x ↦ ⟪hk.kolmogorovFeature x, hk.kernelMeanEmbedding (posPart μ)⟫_ℝ) =
        fun x ↦ ∫ y, k x y ∂posPart μ :=
      funext fun x ↦ hk.inner_kolmogorovFeature_kernelMeanEmbedding hparts.1 x
    rwa [heq] at h
  have h2 : Integrable (fun x ↦ ∫ y, k x y ∂negPart μ) (posPart μ) := by
    have h := hparts.1.inner_const (𝕜 := ℝ) (hk.kernelMeanEmbedding (negPart μ))
    have heq : (fun x ↦ ⟪hk.kolmogorovFeature x, hk.kernelMeanEmbedding (negPart μ)⟫_ℝ) =
        fun x ↦ ∫ y, k x y ∂negPart μ :=
      funext fun x ↦ hk.inner_kolmogorovFeature_kernelMeanEmbedding hparts.2 x
    rwa [heq] at h
  have h3 : Integrable (fun x ↦ ∫ y, k x y ∂posPart μ) (negPart μ) := by
    have h := hparts.2.inner_const (𝕜 := ℝ) (hk.kernelMeanEmbedding (posPart μ))
    have heq : (fun x ↦ ⟪hk.kolmogorovFeature x, hk.kernelMeanEmbedding (posPart μ)⟫_ℝ) =
        fun x ↦ ∫ y, k x y ∂posPart μ :=
      funext fun x ↦ hk.inner_kolmogorovFeature_kernelMeanEmbedding hparts.1 x
    rwa [heq] at h
  have h4 : Integrable (fun x ↦ ∫ y, k x y ∂negPart μ) (negPart μ) := by
    have h := hparts.2.inner_const (𝕜 := ℝ) (hk.kernelMeanEmbedding (negPart μ))
    have heq : (fun x ↦ ⟪hk.kolmogorovFeature x, hk.kernelMeanEmbedding (negPart μ)⟫_ℝ) =
        fun x ↦ ∫ y, k x y ∂negPart μ :=
      funext fun x ↦ hk.inner_kolmogorovFeature_kernelMeanEmbedding hparts.2 x
    rwa [heq] at h
  have hsub1 : (∫ x, (∫ y, k x y ∂posPart μ) - (∫ y, k x y ∂negPart μ) ∂posPart μ) =
      (∫ x, ∫ y, k x y ∂posPart μ ∂posPart μ) - ∫ x, ∫ y, k x y ∂negPart μ ∂posPart μ :=
    integral_sub h1 h2
  have hsub2 : (∫ x, (∫ y, k x y ∂posPart μ) - (∫ y, k x y ∂negPart μ) ∂negPart μ) =
      (∫ x, ∫ y, k x y ∂posPart μ ∂negPart μ) - ∫ x, ∫ y, k x y ∂negPart μ ∂negPart μ :=
    integral_sub h3 h4
  have hcross :
      (∫ x, ∫ y, k x y ∂negPart μ ∂posPart μ) = ∫ x, ∫ y, k x y ∂posPart μ ∂negPart μ := by
    have hA := inner_kernelMeanEmbedding_symm hk hparts.2 hparts.1
    have hB := inner_kernelMeanEmbedding_symm hk hparts.1 hparts.2
    rw [real_inner_comm] at hA
    exact hB.symm.trans hA
  rw [hsub1, hsub2, hcross]
  ring

/-- Kernel scoring rule:
$S_k(P, x) = -\int_X k(\omega, x)\,dP(\omega) + \frac{1}{2}\int_X\int_X k(\omega, \omega')\,
dP(\omega)\,dP(\omega') + \frac{1}{2}k(x, x)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def kernelScore (k : X → X → ℝ) (P : Measure X) (x : X) : ℝ :=
  -(∫ ω, k ω x ∂P) + (1 / 2 : ℝ) * (∫ ω, ∫ ω', k ω ω' ∂P ∂P) + (1 / 2 : ℝ) * k x x

/-- Expected kernel score $S_k(Q, P) = \int_X S_k(Q, x)\,dP(x)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def expectedKernelScore (k : X → X → ℝ) (Q P : Measure X) : ℝ :=
  ∫ x, kernelScore k Q x ∂P

/-- Divergence identity:
$S_k(Q, P) - S_k(P, P) = \frac{1}{2} \|\Phi_k(P) - \Phi_k(Q)\|_{H_k}^2$. -/
theorem expectedKernelScore_sub_self {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : Integrable hk.kolmogorovFeature P) (hQ : Integrable hk.kolmogorovFeature Q)
    (hdiagP : Integrable (fun x ↦ k x x) P)
    (hcross : Integrable (fun x ↦ ∫ ω, k ω x ∂Q) P)
    (hselfP : Integrable (fun x ↦ ∫ ω, k ω x ∂P) P) :
    expectedKernelScore k Q P - expectedKernelScore k P P =
      (1 / 2 : ℝ) * ‖hk.kernelMeanEmbedding P - hk.kernelMeanEmbedding Q‖ ^ 2 := by
  have h_eq (R : Measure X) [IsProbabilityMeasure R]
      (hR_int : Integrable (fun x ↦ ∫ ω, k ω x ∂R) P) :
      expectedKernelScore k R P =
        -(∫ x, ∫ ω, k ω x ∂R ∂P) +
        (1 / 2 : ℝ) * (∫ ω, ∫ ω', k ω ω' ∂R ∂R) +
        (1 / 2 : ℝ) * (∫ x, k x x ∂P) := by
    unfold expectedKernelScore kernelScore
    have h1 : Integrable (fun x ↦ -(∫ ω, k ω x ∂R) +
        (1 / 2 : ℝ) * (∫ ω, ∫ ω', k ω ω' ∂R ∂R)) P :=
      hR_int.neg.add (integrable_const _)
    rw [integral_add h1 (hdiagP.const_mul _)]
    have h2 : (∫ x, (-(∫ ω, k ω x ∂R) + (1 / 2 : ℝ) * (∫ ω, ∫ ω', k ω ω' ∂R ∂R)) ∂P) =
        -(∫ x, ∫ ω, k ω x ∂R ∂P) + (1 / 2 : ℝ) * (∫ ω, ∫ ω', k ω ω' ∂R ∂R) := by
      have hneg : (∫ x, -(∫ ω, k ω x ∂R) ∂P) = -∫ x, ∫ ω, k ω x ∂R ∂P :=
        integral_neg (fun x ↦ ∫ ω, k ω x ∂R)
      rw [integral_add (f := fun x ↦ -(∫ ω, k ω x ∂R))
        (g := fun _ ↦ (1 / 2 : ℝ) * (∫ ω, ∫ ω', k ω ω' ∂R ∂R))
        hR_int.neg (integrable_const _), hneg, integral_const]
      simp
    rw [h2, integral_const_mul]
  rw [h_eq Q hcross, h_eq P hselfP, hk.norm_kernelMeanEmbedding_sub_sq hP hQ]
  have hsymm : (∫ x, ∫ ω, k ω x ∂Q ∂P) = ∫ y, ∫ x, k x y ∂P ∂Q := by
    rw [← hk.inner_kernelMeanEmbedding hQ hP, ← hk.inner_kernelMeanEmbedding hP hQ, real_inner_comm]
  have hsymmP : (∫ ω, ∫ ω', k ω ω' ∂P ∂P) = ∫ y, ∫ x, k x y ∂P ∂P := by
    rw [← hk.inner_kernelMeanEmbedding hP hP, ← inner_kernelMeanEmbedding_symm hk hP hP]
  have hsymmQ : (∫ ω, ∫ ω', k ω ω' ∂Q ∂Q) = ∫ y, ∫ x, k x y ∂Q ∂Q := by
    rw [← hk.inner_kernelMeanEmbedding hQ hQ, ← inner_kernelMeanEmbedding_symm hk hQ hQ]
  rw [hsymm, hsymmP, hsymmQ]
  ring

/-- Properness of the kernel scoring rule: $S_k(P, P) \le S_k(Q, P)$. -/
theorem expectedKernelScore_self_le {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : Integrable hk.kolmogorovFeature P) (hQ : Integrable hk.kolmogorovFeature Q)
    (hdiagP : Integrable (fun x ↦ k x x) P)
    (hcross : Integrable (fun x ↦ ∫ ω, k ω x ∂Q) P)
    (hselfP : Integrable (fun x ↦ ∫ ω, k ω x ∂P) P) :
    expectedKernelScore k P P ≤ expectedKernelScore k Q P := by
  have h := expectedKernelScore_sub_self hk hP hQ hdiagP hcross hselfP
  have hnn : 0 ≤ (1 / 2 : ℝ) * ‖hk.kernelMeanEmbedding P - hk.kernelMeanEmbedding Q‖ ^ 2 := by
    positivity
  linarith

/-- Nonnegativity of the kernel scoring rule $S_k(P, x) \ge 0$. -/
theorem kernelScore_nonneg {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    {P : Measure X}
    (hP : Integrable hk.kolmogorovFeature P) (x : X) :
    0 ≤ kernelScore k P x := by
  have hnn : 0 ≤ (1 / 2 : ℝ) * ‖hk.kernelMeanEmbedding P - hk.kolmogorovFeature x‖ ^ 2 := by
    positivity
  rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    hk.inner_kernelMeanEmbedding hP hP, hk.inner_kolmogorovFeature (𝕜 := ℝ),
    real_inner_comm, hk.inner_kolmogorovFeature_kernelMeanEmbedding hP] at hnn
  have hsymm : (∫ y, ∫ z, k z y ∂P ∂P) = ∫ ω, ∫ ω', k ω ω' ∂P ∂P := by
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    symm
    simpa using hk.isHermitian.apply z y
  have hsect : (∫ y, k x y ∂P) = ∫ ω, k ω x ∂P := by
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simpa using hk.isHermitian.apply y x
  unfold kernelScore
  linarith

/-- Squared maximum mean discrepancy $\gamma_k(P, Q)^2 = 2(S_k(Q, P) - S_k(P, P))$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def mmdSq (k : X → X → ℝ) (P Q : Measure X) : ℝ :=
  2 * (expectedKernelScore k Q P - expectedKernelScore k P P)

/-- Maximum mean discrepancy $\gamma_k(P, Q) = \sqrt{2(S_k(Q, P) - S_k(P, P))}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def mmd (k : X → X → ℝ) (P Q : Measure X) : ℝ :=
  Real.sqrt (mmdSq k P Q)

theorem mmdSq_eq_norm_sq {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : Integrable hk.kolmogorovFeature P) (hQ : Integrable hk.kolmogorovFeature Q)
    (hdiagP : Integrable (fun x ↦ k x x) P)
    (hcross : Integrable (fun x ↦ ∫ ω, k ω x ∂Q) P)
    (hselfP : Integrable (fun x ↦ ∫ ω, k ω x ∂P) P) :
    mmdSq k P Q = ‖hk.kernelMeanEmbedding P - hk.kernelMeanEmbedding Q‖ ^ 2 := by
  unfold mmdSq
  rw [expectedKernelScore_sub_self hk hP hQ hdiagP hcross hselfP]
  ring

theorem mmd_eq_norm {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : Integrable hk.kolmogorovFeature P) (hQ : Integrable hk.kolmogorovFeature Q)
    (hdiagP : Integrable (fun x ↦ k x x) P)
    (hcross : Integrable (fun x ↦ ∫ ω, k ω x ∂Q) P)
    (hselfP : Integrable (fun x ↦ ∫ ω, k ω x ∂P) P) :
    mmd k P Q = ‖hk.kernelMeanEmbedding P - hk.kernelMeanEmbedding Q‖ := by
  unfold mmd
  rw [mmdSq_eq_norm_sq hk hP hQ hdiagP hcross hselfP, Real.sqrt_sq (norm_nonneg _)]

end KernelMeanEmbeddings

/-! ### Definition 2.1: Integrally strictly positive definite and characteristic kernels -/

section ISPDAndCharacteristic

variable {X : Type*} [MeasurableSpace X]

/-- Domain $\mathcal{M}^k(X) := \{\mu \in \mathcal{M}(X) \mid \int_X \sqrt{k(x,x)}\,d|\mu|(x)
< \infty\}$ of finite signed measures for which the kernel mean embedding is defined. -/
@[expose, nolint defsWithUnderscore]
def KernelIntegrableMeasures (k : X → X → ℝ) : Set (SignedMeasure X) :=
  {μ | Integrable (fun x ↦ Real.sqrt (max 0 (k x x))) (totalVarMeasure μ)}

/-- Domain $\mathcal{M}_1^k(X) := \mathcal{M}^k(X) \cap \mathcal{M}_1(X)$ of probability measures
with finite $\sqrt{k(x,x)}$ moment. -/
@[expose, nolint defsWithUnderscore]
def KernelIntegrableProbMeasures (k : X → X → ℝ) : Set (Measure X) :=
  {P | IsProbabilityMeasure P ∧ Integrable (fun x ↦ Real.sqrt (max 0 (k x x))) P}

/-- For a bounded measurable kernel $k$, $\mathcal{M}^k(X) = \mathcal{M}(X)$. -/
theorem kernelIntegrableMeasures_eq_univ_of_bounded {k : X → X → ℝ}
    (hmeas : Measurable (fun x ↦ k x x)) {C : ℝ} (hbdd : ∀ x, k x x ≤ C) :
    KernelIntegrableMeasures k = Set.univ := by
  ext μ
  simp only [KernelIntegrableMeasures, mem_ofPred_eq, mem_univ, iff_true]
  refine Integrable.of_bound ?_ (Real.sqrt (max 0 C)) (ae_of_all _ fun x ↦ ?_)
  · exact (Real.continuous_sqrt.measurable.comp (measurable_const.max hmeas)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (max_le_max_left 0 (hbdd x))

/-- **Definition 2.1**: A measurable kernel $k$ on $X$ is *integrally strictly positive definite*
(ISPD) with respect to $\mathcal{M} \subseteq \mathcal{M}^k(X)$ if
$\|\mu\|_{H_k}^2 = \int_X \int_X k(x, x')\,d\mu(x')\,d\mu(x) > 0$ for all
$\mu \in \mathcal{M} \setminus \{0\}$. -/
@[expose, nolint defsWithUnderscore]
def IsIntegrallyStrictlyPosDef (k : X → X → ℝ) (ℳ : Set (SignedMeasure X)) : Prop :=
  ∀ μ ∈ ℳ, μ ≠ 0 → 0 < signedDoubleIntegral μ k

/-- Equivalent formulation of `IsIntegrallyStrictlyPosDef` in terms of the Kolmogorov RKHS norm
$\|\Phi_k(\mu)\|_{H_k}^2 > 0$. -/
theorem isIntegrallyStrictlyPosDef_iff_norm_pos {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    {ℳ : Set (SignedMeasure X)}
    (hInt : ∀ μ ∈ ℳ, Integrable hk.kolmogorovFeature (totalVarMeasure μ)) :
    IsIntegrallyStrictlyPosDef k ℳ ↔
      ∀ μ ∈ ℳ, μ ≠ 0 → 0 < ‖signedKernelMeanEmbedding hk μ‖ ^ 2 := by
  refine ⟨fun h μ hμ hne ↦ ?_, fun h μ hμ hne ↦ ?_⟩
  · rw [norm_signedKernelMeanEmbedding_sq hk (hInt μ hμ)]
    exact h μ hμ hne
  · rw [← norm_signedKernelMeanEmbedding_sq hk (hInt μ hμ)]
    exact h μ hμ hne

/-- A positive-semidefinite kernel $k$ on $X$ is *characteristic* if its kernel mean embedding
$\Phi_k$ restricted to $\mathcal{M}_1^k(X)$ is injective. -/
@[expose, nolint defsWithUnderscore]
def IsCharacteristicKernel {k : X → X → ℝ} (hk : Matrix.PosSemidef k) : Prop :=
  ∀ P ∈ KernelIntegrableProbMeasures k, ∀ Q ∈ KernelIntegrableProbMeasures k,
    hk.kernelMeanEmbedding P = hk.kernelMeanEmbedding Q → P = Q

/-- For a bounded measurable kernel $k$, $k$ is characteristic if and only if $k$ is integrally
strictly positive definite with respect to $\mathcal{M}_0(X)$
(Steinwart & Ziegel 2021, Proposition 2.2). -/
theorem isCharacteristicKernel_iff_ispd_zeroMass {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    (hmeas : Measurable (Function.uncurry k)) {C : ℝ} (hC : 0 ≤ C)
    (hbdd : ∀ x y, |k x y| ≤ C)
    (hfeat_int : ∀ (ν : Measure X) [IsFiniteMeasure ν], Integrable hk.kolmogorovFeature ν) :
    IsCharacteristicKernel hk ↔ IsIntegrallyStrictlyPosDef k {μ | isZeroTotalMass μ} := by
  constructor
  · intro hchar μ hzero hne
    rw [← norm_signedKernelMeanEmbedding_sq hk (hfeat_int (totalVarMeasure μ))]
    refine sq_pos_of_ne_zero fun hnorm ↦ hne ?_
    have hkme : hk.kernelMeanEmbedding (posPart μ) = hk.kernelMeanEmbedding (negPart μ) :=
      sub_eq_zero.mp (norm_eq_zero.mp hnorm)
    have hmass : posPart μ Set.univ = negPart μ Set.univ :=
      (isZeroTotalMass_iff_posPart_eq_negPart_univ μ).mp hzero
    by_cases h0 : posPart μ Set.univ = 0
    · have hp0 : posPart μ = 0 := Measure.measure_univ_eq_zero.mp h0
      have hn0 : negPart μ = 0 := Measure.measure_univ_eq_zero.mp (hmass.symm.trans h0)
      exact (eq_zero_iff_posPart_eq_negPart μ).mpr (hp0.trans hn0.symm)
    · set c : ℝ≥0∞ := posPart μ Set.univ
      have hc_ne0 : c ≠ 0 := h0
      have hc_top : c ≠ ⊤ := measure_ne_top _ _
      let P : Measure X := c⁻¹ • posPart μ
      let Q : Measure X := c⁻¹ • negPart μ
      have hP_prob : IsProbabilityMeasure P := ⟨by
        rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hc_ne0 hc_top]⟩
      have hQ_prob : IsProbabilityMeasure Q := ⟨by
        rw [smul_apply, smul_eq_mul, ← hmass, ENNReal.inv_mul_cancel hc_ne0 hc_top]⟩
      have hPQ_kme : hk.kernelMeanEmbedding P = hk.kernelMeanEmbedding Q := by
        simp [P, Q, hkme]
      have hsqrt_bdd (R : Measure X) [IsFiniteMeasure R] :
          Integrable (fun x ↦ Real.sqrt (max 0 (k x x))) R := by
        refine Integrable.of_bound ?_ (Real.sqrt C) (ae_of_all _ fun x ↦ ?_)
        · exact (Real.continuous_sqrt.measurable.comp (measurable_const.max
            (hmeas.comp (measurable_id.prodMk measurable_id)))).aestronglyMeasurable
        · rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
          exact Real.sqrt_le_sqrt (max_le hC ((le_abs_self _).trans (hbdd x x)))
      have hPQ : P = Q :=
        hchar P ⟨hP_prob, hsqrt_bdd P⟩ Q ⟨hQ_prob, hsqrt_bdd Q⟩ hPQ_kme
      have heq_parts : posPart μ = negPart μ := by
        have hsmul : c • P = c • Q := congrArg (c • ·) hPQ
        simpa [P, Q, smul_smul, ENNReal.mul_inv_cancel hc_ne0 hc_top] using hsmul
      exact (eq_zero_iff_posPart_eq_negPart μ).mpr heq_parts
  · intro hispd P hP Q hQ hkme
    have := hP.1
    have := hQ.1
    by_contra hne
    have hdiff_ne : signedDiff P Q ≠ 0 := fun h ↦ hne ((signedDiff_eq_zero_iff P Q).mp h)
    have hpos := hispd (signedDiff P Q) (isZeroTotalMass_signedDiff_of_prob P Q) hdiff_ne
    have htot := hfeat_int (totalVarMeasure (signedDiff P Q))
    rw [← norm_signedKernelMeanEmbedding_sq hk htot] at hpos
    have h_embed_zero : signedKernelMeanEmbedding hk (signedDiff P Q) = 0 := by
      apply ext_inner_left ℝ fun w ↦ ?_
      rw [inner_zero_right, inner_signedKernelMeanEmbedding hk htot]
      rw [signedIntegral_signedDiff P Q ((hfeat_int P).const_inner w) ((hfeat_int Q).const_inner w)]
      rw [integral_inner (hfeat_int P), integral_inner (hfeat_int Q),
        ← hk.kernelMeanEmbedding_def, ← hk.kernelMeanEmbedding_def, hkme, sub_self]
    simp [h_embed_zero] at hpos

end ISPDAndCharacteristic

/-! ### Lemma 2.1: Convex mixture of kernels -/

section MixtureLemma

variable {X : Type*} [MeasurableSpace X]

/-- **Lemma 2.1 (norm identity)**:
For a finite measure $\nu$ on $\mathbb{R}$ and a jointly measurable, uniformly bounded family
$(k_\theta)_{\theta \in \mathbb{R}}$ of kernels on $X$, the integrated kernel
$k(x, y) := \int_\mathbb{R} k_\theta(x, y)\,d\nu(\theta)$ satisfies
$\|\mu\|_{H}^2 = \int_\mathbb{R} \|\mu\|_{H_\theta}^2\,d\nu(\theta)$ for every
$\mu \in \mathcal{M}(X)$. -/
theorem signedDoubleIntegral_integralKernel
    (ν : Measure ℝ) [IsFiniteMeasure ν]
    {k : ℝ → X → X → ℝ}
    (hmeas : Measurable (fun p : ℝ × X × X ↦ k p.1 p.2.1 p.2.2))
    {C : ℝ} (hbdd : ∀ θ x y, |k θ x y| ≤ C)
    (μ : SignedMeasure X) :
    signedDoubleIntegral μ (fun x y ↦ ∫ θ, k θ x y ∂ν) =
      ∫ θ, signedDoubleIntegral μ (k θ) ∂ν := by
  have hint_xθ (m : Measure X) [IsFiniteMeasure m] (x : X) :
      Integrable (fun p : ℝ × X ↦ k p.1 x p.2) (ν.prod m) :=
    Integrable.of_bound
      ((hmeas.comp
        (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).aestronglyMeasurable)
      C (ae_of_all _ fun p ↦ hbdd p.1 x p.2)
  have hint_inner (m : Measure X) [IsFiniteMeasure m] (x : X) :
      (∫ y, ∫ θ, k θ x y ∂ν ∂m) = ∫ θ, ∫ y, k θ x y ∂m ∂ν :=
    (integral_integral_swap (hint_xθ m x)).symm
  have hint_curried (m₁ m₂ : Measure X) [IsFiniteMeasure m₁] [IsFiniteMeasure m₂] :
      Integrable (fun q : (ℝ × X) × X ↦ k q.1.1 q.1.2 q.2) ((ν.prod m₁).prod m₂) := by
    have hm : Measurable (fun q : (ℝ × X) × X ↦ k q.1.1 q.1.2 q.2) :=
      hmeas.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
    exact Integrable.of_bound hm.aestronglyMeasurable C
      (ae_of_all _ fun q ↦ hbdd q.1.1 q.1.2 q.2)
  have hint_m_x (m₁ m₂ : Measure X) [IsFiniteMeasure m₁] [IsFiniteMeasure m₂] :
      Integrable (fun p : ℝ × X ↦ ∫ y, k p.1 p.2 y ∂m₂) (ν.prod m₁) :=
    (hint_curried m₁ m₂).integral_prod_left
  have hint_double (m₁ m₂ : Measure X) [IsFiniteMeasure m₁] [IsFiniteMeasure m₂] :
      (∫ x, ∫ y, ∫ θ, k θ x y ∂ν ∂m₂ ∂m₁) = ∫ θ, ∫ x, ∫ y, k θ x y ∂m₂ ∂m₁ ∂ν := by
    simp_rw [hint_inner m₂]
    exact (integral_integral_swap (hint_m_x m₁ m₂)).symm
  have hint_θ_double (m₁ m₂ : Measure X) [IsFiniteMeasure m₁] [IsFiniteMeasure m₂] :
      Integrable (fun θ ↦ ∫ x, ∫ y, k θ x y ∂m₂ ∂m₁) ν :=
    (hint_m_x m₁ m₂).integral_prod_left
  have hk_int_prod :
      Integrable (Function.uncurry (fun x y ↦ ∫ θ, k θ x y ∂ν))
        ((totalVarMeasure μ).prod (totalVarMeasure μ)) := by
    have hcur : Integrable (fun q : (X × X) × ℝ ↦ k q.2 q.1.1 q.1.2)
        (((totalVarMeasure μ).prod (totalVarMeasure μ)).prod ν) := by
      have hm : Measurable (fun q : (X × X) × ℝ ↦ k q.2 q.1.1 q.1.2) :=
        hmeas.comp (measurable_snd.prodMk measurable_fst)
      exact Integrable.of_bound hm.aestronglyMeasurable C
        (ae_of_all _ fun q ↦ hbdd q.2 q.1.1 q.1.2)
    exact hcur.integral_prod_left
  have hkθ_prod (θ : ℝ) :
      Integrable (Function.uncurry (k θ)) ((totalVarMeasure μ).prod (totalVarMeasure μ)) := by
    have hm : Measurable (Function.uncurry (k θ)) :=
      hmeas.comp (measurable_const.prodMk measurable_id)
    exact Integrable.of_bound hm.aestronglyMeasurable C
      (ae_of_all _ fun p ↦ hbdd θ p.1 p.2)
  rw [signedDoubleIntegral_eq_four_integrals μ hk_int_prod]
  simp_rw [signedDoubleIntegral_eq_four_integrals μ (hkθ_prod _)]
  have h1 := hint_θ_double (posPart μ) (posPart μ)
  have h2 := hint_θ_double (posPart μ) (negPart μ)
  have h3 := hint_θ_double (negPart μ) (posPart μ)
  have h4 := hint_θ_double (negPart μ) (negPart μ)
  have h12 : Integrable
      (fun θ ↦ ∫ x, ∫ y, k θ x y ∂posPart μ ∂posPart μ - ∫ x, ∫ y, k θ x y ∂negPart μ ∂posPart μ)
      ν := h1.sub h2
  have h34 : Integrable
      (fun θ ↦ ∫ x, ∫ y, k θ x y ∂posPart μ ∂negPart μ - ∫ x, ∫ y, k θ x y ∂negPart μ ∂negPart μ)
      ν := h3.sub h4
  rw [hint_double (posPart μ) (posPart μ), hint_double (posPart μ) (negPart μ),
    hint_double (negPart μ) (posPart μ), hint_double (negPart μ) (negPart μ),
    ← integral_sub h1 h2, ← integral_sub h3 h4, ← integral_sub h12 h34]

private theorem integrable_finset_sum_real {α : Type*} (ν : Measure ℝ) (s : Finset α)
    (f : α → ℝ → ℝ) (hf : ∀ a ∈ s, Integrable (f a) ν) :
    Integrable (fun θ ↦ ∑ a ∈ s, f a θ) ν := by
  classical
  induction s using Finset.induction_on with
  | empty => exact integrable_zero _ _ _
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private theorem finset_sum_integral_eq {α : Type*} (ν : Measure ℝ) (s : Finset α)
    (f : α → ℝ → ℝ) (hf : ∀ a ∈ s, Integrable (f a) ν) :
    (∑ a ∈ s, ∫ θ, f a θ ∂ν) = ∫ θ, ∑ a ∈ s, f a θ ∂ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hf_s : ∀ b ∈ s, Integrable (f b) ν := fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    simp_rw [Finset.sum_insert ha]
    rw [ih hf_s, ← integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_real ν s f hf_s)]

/-- Positive semidefiniteness of the mixture kernel
$k(x, y) = \int_\mathbb{R} k_\theta(x, y)\,d\nu(\theta)$. -/
theorem posSemidef_integralKernel
    (ν : Measure ℝ) [IsFiniteMeasure ν]
    {k : ℝ → X → X → ℝ}
    (hmeas : Measurable (fun p : ℝ × X × X ↦ k p.1 p.2.1 p.2.2))
    {C : ℝ} (hbdd : ∀ θ x y, |k θ x y| ≤ C)
    (hpsd : ∀ θ, Matrix.PosSemidef (k θ)) :
    Matrix.PosSemidef (fun x y ↦ ∫ θ, k θ x y ∂ν) := by
  have hint (x y : X) : Integrable (fun θ ↦ k θ x y) ν :=
    Integrable.of_bound
      ((hmeas.comp
        (measurable_id.prodMk (measurable_const.prodMk measurable_const))).aestronglyMeasurable)
      C (ae_of_all _ fun θ ↦ hbdd θ x y)
  refine TauCeti.posSemidef_iff_finite_sum.mpr ⟨fun x y ↦ ?_, fun {ι : Type} _ v c ↦ ?_⟩
  · simp only [RCLike.star_def, conj_trivial]
    exact integral_congr_ae (ae_of_all _ fun θ ↦ (hpsd θ).isHermitian.apply y x)
  · simp only [RCLike.star_def, conj_trivial]
    have hsum_eq :
        (∑ i : ι, ∑ j : ι, c i * (∫ θ, k θ (v i) (v j) ∂ν) * c j) =
          ∫ θ, ∑ i : ι, ∑ j : ι, c i * k θ (v i) (v j) * c j ∂ν := by
      simp_rw [← integral_const_mul, ← integral_mul_const]
      have hinner_int (i : ι) :
          Integrable (fun θ ↦ ∑ j : ι, c i * k θ (v i) (v j) * c j) ν :=
        integrable_finset_sum_real ν Finset.univ
          (fun j θ ↦ c i * k θ (v i) (v j) * c j)
          (fun j _ ↦ ((hint (v i) (v j)).const_mul _).mul_const _)
      conv_lhs =>
        arg 2
        ext i
        rw [finset_sum_integral_eq ν Finset.univ
          (fun j θ ↦ c i * k θ (v i) (v j) * c j)
          (fun j _ ↦ ((hint (v i) (v j)).const_mul _).mul_const _)]
      rw [finset_sum_integral_eq ν Finset.univ
        (fun i θ ↦ ∑ j : ι, c i * k θ (v i) (v j) * c j) fun i _ ↦ hinner_int i]
    rw [hsum_eq]
    refine integral_nonneg fun θ ↦ ?_
    have hθ := (TauCeti.posSemidef_iff_finite_sum.mp (hpsd θ)).2 v c
    simpa [RCLike.star_def, conj_trivial] using hθ

/-- **Lemma 2.1 (ISPD inheritance)**:
If there is a set $A \subseteq \mathbb{R}$ with $\nu(A) > 0$ such that $k_\theta$ is integrally
strictly positive definite with respect to $\mathcal{M} \subseteq \mathcal{M}(X)$ for all
$\theta \in A$, then $k = \int_\mathbb{R} k_\theta\,d\nu(\theta)$ is integrally strictly positive
definite with respect to $\mathcal{M}$. -/
theorem isIntegrallyStrictlyPosDef_integralKernel
    (ν : Measure ℝ) [IsFiniteMeasure ν]
    {k : ℝ → X → X → ℝ}
    (hmeas : Measurable (fun p : ℝ × X × X ↦ k p.1 p.2.1 p.2.2))
    {C : ℝ} (hbdd : ∀ θ x y, |k θ x y| ≤ C)
    (hnonneg_energy : ∀ (θ : ℝ) (μ : SignedMeasure X), 0 ≤ signedDoubleIntegral μ (k θ))
    {ℳ : Set (SignedMeasure X)} {A : Set ℝ} (hνA : 0 < ν A)
    (hispd : ∀ θ ∈ A, IsIntegrallyStrictlyPosDef (k θ) ℳ) :
    IsIntegrallyStrictlyPosDef (fun x y ↦ ∫ θ, k θ x y ∂ν) ℳ := by
  intro μ hμ hne
  rw [signedDoubleIntegral_integralKernel ν hmeas hbdd μ]
  have hint_curried (m₁ m₂ : Measure X) [IsFiniteMeasure m₁] [IsFiniteMeasure m₂] :
      Integrable (fun q : (ℝ × X) × X ↦ k q.1.1 q.1.2 q.2) ((ν.prod m₁).prod m₂) := by
    have hm : Measurable (fun q : (ℝ × X) × X ↦ k q.1.1 q.1.2 q.2) :=
      hmeas.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
    exact Integrable.of_bound hm.aestronglyMeasurable C
      (ae_of_all _ fun q ↦ hbdd q.1.1 q.1.2 q.2)
  have hint_prod (m₁ m₂ : Measure X) [IsFiniteMeasure m₁] [IsFiniteMeasure m₂] :
      Integrable (fun θ ↦ ∫ x, ∫ y, k θ x y ∂m₂ ∂m₁) ν :=
    (hint_curried m₁ m₂).integral_prod_left.integral_prod_left
  have hkθ_prod (θ : ℝ) :
      Integrable (Function.uncurry (k θ)) ((totalVarMeasure μ).prod (totalVarMeasure μ)) := by
    have hm : Measurable (Function.uncurry (k θ)) :=
      hmeas.comp (measurable_const.prodMk measurable_id)
    exact Integrable.of_bound hm.aestronglyMeasurable C
      (ae_of_all _ fun p ↦ hbdd θ p.1 p.2)
  have hint_θ : Integrable (fun θ ↦ signedDoubleIntegral μ (k θ)) ν := by
    simp_rw [signedDoubleIntegral_eq_four_integrals μ (hkθ_prod _)]
    exact ((hint_prod (posPart μ) (posPart μ)).sub (hint_prod (posPart μ) (negPart μ))).sub
      ((hint_prod (negPart μ) (posPart μ)).sub (hint_prod (negPart μ) (negPart μ)))
  have h_le : (∫ θ in A, signedDoubleIntegral μ (k θ) ∂ν) ≤
      ∫ θ, signedDoubleIntegral μ (k θ) ∂ν :=
    setIntegral_le_integral hint_θ (ae_of_all _ fun θ ↦ hnonneg_energy θ μ)
  have h_set_pos : 0 < ∫ θ in A, signedDoubleIntegral μ (k θ) ∂ν := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun θ ↦ hnonneg_energy θ μ) hint_θ.integrableOn]
    have hsub : A ⊆ Function.support (fun θ ↦ signedDoubleIntegral μ (k θ)) ∩ A :=
      fun θ hθ ↦ ⟨ne_of_gt (hispd θ hθ μ hμ hne), hθ⟩
    exact lt_of_lt_of_le hνA (measure_mono hsub)
  exact lt_of_lt_of_le h_set_pos h_le

/-- **Lemma 2.1 (injective KME corollary)**:
If $\nu \ne 0$ and every $k_\theta$ has an injective kernel mean embedding on $\mathcal{M}(X)$,
then so does $k = \int_\mathbb{R} k_\theta\,d\nu(\theta)$. -/
theorem isIntegrallyStrictlyPosDef_univ_integralKernel
    (ν : Measure ℝ) [IsFiniteMeasure ν] (hν_ne : ν Set.univ ≠ 0)
    {k : ℝ → X → X → ℝ}
    (hmeas : Measurable (fun p : ℝ × X × X ↦ k p.1 p.2.1 p.2.2))
    {C : ℝ} (hbdd : ∀ θ x y, |k θ x y| ≤ C)
    (hnonneg_energy : ∀ (θ : ℝ) (μ : SignedMeasure X), 0 ≤ signedDoubleIntegral μ (k θ))
    (hispd : ∀ θ : ℝ, IsIntegrallyStrictlyPosDef (k θ) Set.univ) :
    IsIntegrallyStrictlyPosDef (fun x y ↦ ∫ θ, k θ x y ∂ν) Set.univ :=
  isIntegrallyStrictlyPosDef_integralKernel ν hmeas hbdd hnonneg_energy
    (pos_iff_ne_zero.mpr hν_ne) (fun θ _ ↦ hispd θ)

/-- **Lemma 2.1 (characteristic kernel corollary)**:
If $\nu \ne 0$ and every $k_\theta$ is characteristic, then
$k = \int_\mathbb{R} k_\theta\,d\nu(\theta)$ is characteristic. -/
theorem isCharacteristicKernel_integralKernel
    (ν : Measure ℝ) [IsFiniteMeasure ν] (hν_ne : ν Set.univ ≠ 0)
    {k : ℝ → X → X → ℝ}
    (hmeas : Measurable (fun p : ℝ × X × X ↦ k p.1 p.2.1 p.2.2))
    {C : ℝ} (hC : 0 ≤ C) (hbdd : ∀ θ x y, |k θ x y| ≤ C)
    (hpsd : ∀ θ : ℝ, Matrix.PosSemidef (k θ))
    (hfeat_int_θ : ∀ (θ : ℝ) (m : Measure X) [IsFiniteMeasure m],
      Integrable (hpsd θ).kolmogorovFeature m)
    (hfeat_int : ∀ (m : Measure X) [IsFiniteMeasure m],
      Integrable (posSemidef_integralKernel ν hmeas hbdd hpsd).kolmogorovFeature m)
    (hchar : ∀ θ : ℝ, IsCharacteristicKernel (hpsd θ)) :
    IsCharacteristicKernel (posSemidef_integralKernel ν hmeas hbdd hpsd) := by
  have hk_meas : Measurable (Function.uncurry fun x y ↦ ∫ θ, k θ x y ∂ν) := by
    have hm : StronglyMeasurable (fun q : (X × X) × ℝ ↦ k q.2 q.1.1 q.1.2) :=
      (hmeas.comp (measurable_snd.prodMk measurable_fst)).stronglyMeasurable
    exact hm.integral_prod_right'.measurable
  have hk_bdd : ∀ x y : X, |∫ θ, k θ x y ∂ν| ≤ C * ν.real Set.univ := by
    intro x y
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le_const
      (ae_of_all _ fun θ ↦ by rw [Real.norm_eq_abs]; exact hbdd θ x y)).trans_eq (by ring)
  rw [isCharacteristicKernel_iff_ispd_zeroMass
    (posSemidef_integralKernel ν hmeas hbdd hpsd) hk_meas (by positivity) hk_bdd hfeat_int]
  refine isIntegrallyStrictlyPosDef_integralKernel ν hmeas hbdd
    (fun θ μ ↦ ?_) (pos_iff_ne_zero.mpr hν_ne) (fun θ _ ↦ ?_)
  · rw [← norm_signedKernelMeanEmbedding_sq (hpsd θ) (hfeat_int_θ θ (totalVarMeasure μ))]
    exact sq_nonneg _
  · exact (isCharacteristicKernel_iff_ispd_zeroMass (hpsd θ)
      (hmeas.comp (measurable_const.prodMk measurable_id)) hC (hbdd θ) (hfeat_int_θ θ)).mp (hchar θ)

end MixtureLemma

/-! ### Classes $\Phi_\infty$ and $\Phi_\infty^+$ -/

section LaplaceKernelProfiles

/-- Class $\Phi_\infty$: functions $\varphi : \mathbb{R} \to \mathbb{R}$
agreeing on $[0, \infty)$ with the Laplace transform
$\varphi(t) = \int_{[0, \infty)} e^{-x t}\,d\nu(x)$ of a finite Borel measure $\nu$ on
$[0, \infty)$. -/
@[expose, nolint defsWithUnderscore]
def IsLaplaceKernelProfile (φ : ℝ → ℝ) : Prop :=
  ∃ ν : Measure ℝ≥0, IsFiniteMeasure ν ∧ ∀ t : ℝ, 0 ≤ t → φ t = TauCeti.laplaceTransform ν t

/-- Class $\Phi_\infty^+$: functions $\varphi \in \Phi_\infty$ whose
representing measure $\nu$ on $[0, \infty)$ is not concentrated at $\{0\}$
($\nu((0, \infty)) \ne 0$). -/
@[expose, nolint defsWithUnderscore]
def IsStrictLaplaceKernelProfile (φ : ℝ → ℝ) : Prop :=
  ∃ ν : Measure ℝ≥0, IsFiniteMeasure ν ∧ ν (Set.Ioi 0) ≠ 0 ∧
    ∀ t : ℝ, 0 ≤ t → φ t = TauCeti.laplaceTransform ν t

theorem IsStrictLaplaceKernelProfile.toIsLaplaceKernelProfile {φ : ℝ → ℝ}
    (hφ : IsStrictLaplaceKernelProfile φ) : IsLaplaceKernelProfile φ :=
  let ⟨ν, hfin, _, heq⟩ := hφ
  ⟨ν, hfin, heq⟩

/-- Every $\varphi \in \Phi_\infty$ is nonnegative on $[0, \infty)$ and bounded by $\varphi(0)$. -/
theorem IsLaplaceKernelProfile.nonneg_and_le_zero {φ : ℝ → ℝ} (hφ : IsLaplaceKernelProfile φ)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ φ t ∧ φ t ≤ φ 0 := by
  obtain ⟨ν, hfin, heq⟩ := hφ
  rw [heq t ht, heq 0 le_rfl]
  refine ⟨TauCeti.laplaceTransform_nonneg ν t, ?_⟩
  rw [TauCeti.laplaceTransform_apply, TauCeti.laplaceTransform_zero]
  have hint : Integrable (fun x : ℝ≥0 ↦ Real.exp (-(t * (x : ℝ)))) ν := by
    refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (by nlinarith [x.coe_nonneg])
  calc ∫ x : ℝ≥0, Real.exp (-(t * (x : ℝ))) ∂ν
    _ ≤ ∫ _ : ℝ≥0, (1 : ℝ) ∂ν := by
      refine integral_mono hint (integrable_const 1) fun x ↦ ?_
      exact Real.exp_le_one_iff.mpr (by nlinarith [x.coe_nonneg])
    _ = ν.real Set.univ := by simp [Measure.real]

/-- Every $\varphi \in \Phi_\infty$ is continuous on $[0, \infty)$. -/
theorem IsLaplaceKernelProfile.continuousOn {φ : ℝ → ℝ} (hφ : IsLaplaceKernelProfile φ) :
    ContinuousOn φ (Set.Ici 0) := by
  obtain ⟨ν, hfin, heq⟩ := hφ
  refine ContinuousOn.congr ?_ (fun t ht ↦ heq t ht)
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun t : Set.Ici (0 : ℝ) ↦ TauCeti.laplaceTransform ν t.1)
  simp_rw [TauCeti.laplaceTransform_apply]
  refine continuous_iff_seqContinuous.mpr fun u t hut ↦ ?_
  refine tendsto_integral_of_dominated_convergence (fun _ : ℝ≥0 ↦ (1 : ℝ)) ?_
    (integrable_const 1) ?_ ?_
  · exact fun n ↦
      (by fun_prop : Continuous fun x : ℝ≥0 ↦ Real.exp (-((u n).1 * (x : ℝ)))).aestronglyMeasurable
  · refine fun n ↦ ae_of_all _ fun x ↦ ?_
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (by nlinarith [Set.mem_Ici.mp (u n).2, x.coe_nonneg])
  · refine ae_of_all _ fun x ↦ ?_
    have hcont : Continuous (fun s : Set.Ici (0 : ℝ) ↦ Real.exp (-(s.1 * (x : ℝ)))) := by
      fun_prop
    exact hcont.continuousAt.tendsto.comp hut

/-- Composition of $\varphi \in \Phi_\infty$ with any nonnegative measurable conditionally
negative-definite kernel $K : X \to X \to \mathbb{R}$ is positive semidefinite
(Schoenberg's theorem). -/
theorem IsLaplaceKernelProfile.posSemidef_comp {X : Type*} [MeasurableSpace X] {φ : ℝ → ℝ}
    (hφ : IsLaplaceKernelProfile φ) {K : X → X → ℝ}
    (hK_meas : Measurable (Function.uncurry K))
    (hK_nonneg : ∀ x y, 0 ≤ K x y) (hK_cnd : TauCeti.IsConditionallyNegDef K) :
    Matrix.PosSemidef (fun x y ↦ φ (K x y)) := by
  obtain ⟨ν, hfin, heq⟩ := hφ
  let νℝ : Measure ℝ := ν.map (fun x : ℝ≥0 ↦ (x : ℝ))
  have hνℝ_fin : IsFiniteMeasure νℝ := Measure.isFiniteMeasure_map ν (fun x : ℝ≥0 ↦ (x : ℝ))
  have hcongr : (fun x y ↦ φ (K x y)) =
      fun x y ↦ ∫ θ : ℝ, (if 0 ≤ θ then Real.exp (-(θ * K x y)) else 0) ∂νℝ := by
    ext x y
    rw [heq (K x y) (hK_nonneg x y), TauCeti.laplaceTransform_apply]
    have hm : AEStronglyMeasurable (fun θ : ℝ ↦ if 0 ≤ θ then Real.exp (-(θ * K x y)) else 0) νℝ :=
      (Measurable.ite measurableSet_Ici (by fun_prop) measurable_const).aestronglyMeasurable
    have hcoe_meas : AEMeasurable (fun x : ℝ≥0 ↦ (x : ℝ)) ν :=
      (by fun_prop : Continuous (fun x : ℝ≥0 ↦ (x : ℝ))).measurable.aemeasurable
    rw [integral_map hcoe_meas hm]
    refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
    simp [θ.coe_nonneg, mul_comm]
  rw [hcongr]
  have hmeas : Measurable (fun p : ℝ × X × X ↦
      if 0 ≤ p.1 then Real.exp (-(p.1 * K p.2.1 p.2.2)) else 0) :=
    Measurable.ite (measurable_fst measurableSet_Ici)
      (Real.measurable_exp.comp (measurable_fst.mul (hK_meas.comp measurable_snd)).neg)
      measurable_const
  refine posSemidef_integralKernel νℝ hmeas (C := 1) ?_ fun θ ↦ ?_
  · intro θ x y
    split_ifs with hθ
    · rw [abs_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [hK_nonneg x y])
    · simp
  · split_ifs with hθ
    · exact TauCeti.isConditionallyNegDef_iff_posSemidef_real_exp_nonneg.mp hK_cnd θ hθ
    · exact Matrix.PosSemidef.zero

end LaplaceKernelProfiles

end Papers.arxiv_2206_07588
