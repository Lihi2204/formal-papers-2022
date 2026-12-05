module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arindam Mitra, "Quantifying unsharpness of
   observables in an outcome-independent way", arXiv:2201.02578 (v1),
   https://arxiv.org/abs/2201.02578, DOI: https://doi.org/10.1007/s10773-022-05219-2. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.QuantumInstrument
public import PaperLib.LinearAlgebra.TraceNorm.DaySo

/-!
# Core Definitions for Outcome-Independent Unsharpness Measures

This module formalizes the core definitions and foundational operator identities from Arindam
Mitra, *"Quantifying unsharpness of observables in an outcome-independent way"*
(`arXiv:2201.02578v1`):
1. The $E$-matrix $E^{\mathcal{A}} = \sum_i A_i^2$, Lüders repeatability probability
   $\mathcal{P}^L(\rho; \mathcal{A})$, state-dependent Lüders unsharpness
   $\mathcal{E}^L(\rho; \mathcal{A})$, worst-case Lüders unsharpness $\mathcal{E}^L(\mathcal{A})$,
   and state-averaged Lüders unsharpness $\mathcal{E}'^L(\mathcal{A})$ (Section 3.1).
2. General compatible-instrument repeatability $\mathcal{Q}(\rho; \mathcal{A}; \mathcal{I})$,
   the $X$-matrix $\mathcal{X}^{\mathcal{A}} = \sum_i \|A_i\| A_i$, instrument-independent
   unsharpness $\mathcal{E}(\rho; \mathcal{A})$, $\mathcal{E}(\mathcal{A})$, and
   $\mathcal{E}'(\mathcal{A})$ (Section 4.1).
3. White-noise fuzzification $\mathcal{A}^\lambda$ with $A^\lambda_i = \lambda A_i +
   \frac{1-\lambda}{n_{\mathcal{A}}}\mathbb{I}$ and the monotonicity quantities
   $x^{\mathcal{A}}_{\min}$, $\Sigma^{\mathcal{A}}_1$, $\Sigma^{\mathcal{A}}_2$,
   $\Sigma'^{\mathcal{A}}_1$, and $\Sigma'^{\mathcal{A}}_2$ (Sections 3.2 and 4.2).
4. Liu–Luo uncertainty operators $K^{\mathcal{A}}_\alpha$, $K^{\mathcal{A}}_{\alpha^2}$,
   $N^{\mathcal{A}}_\alpha$, uncertainty functional $F_\rho(\mathcal{A}, \alpha)$, and
   outcome-independent uncertainty matrix $F_\rho(\mathcal{A})$ (Sections 2.4 and 3.3).
5. Diagonal operators `diagOp` on `EuclideanSpace ℂ (Fin d)` for concrete finite-dimensional
   witnesses and counterexamples.

## Main declarations

- `Papers.arxiv_2201_02578.eMatrix`, `Papers.arxiv_2201_02578.ludersRepeatProb`,
  `Papers.arxiv_2201_02578.ludersUnsharpnessState`, `Papers.arxiv_2201_02578.ludersUnsharpness`,
  `Papers.arxiv_2201_02578.ludersUnsharpnessAvg`: Section 3.1 Lüders unsharpness definitions.
- `Papers.arxiv_2201_02578.xMatrix`, `Papers.arxiv_2201_02578.instRepeatProb`,
  `Papers.arxiv_2201_02578.unsharpnessState`, `Papers.arxiv_2201_02578.unsharpness`,
  `Papers.arxiv_2201_02578.unsharpnessAvg`: Section 4.1 instrument-independent definitions.
- `Papers.arxiv_2201_02578.whiteNoisePOVM`, `Papers.arxiv_2201_02578.xMin`,
  `Papers.arxiv_2201_02578.sigma1`, `Papers.arxiv_2201_02578.sigma2`,
  `Papers.arxiv_2201_02578.sigmaPrime1`, `Papers.arxiv_2201_02578.sigmaPrime2`: white-noise
  fuzzification and Section 4.2 monotonicity parameters.
- `Papers.arxiv_2201_02578.outcomeOp`, `Papers.arxiv_2201_02578.noiseOp`,
  `Papers.arxiv_2201_02578.uncertaintyFunc`, `Papers.arxiv_2201_02578.uncertaintyMatrix`,
  `Papers.arxiv_2201_02578.avgUncertaintyMatrix`: Section 2.4 and 3.3 uncertainty definitions.

## Source correspondence

- `unsharpness_of-observables_v3.tex`:
  - Section 2.4 (, Eqs. (1)–(4)): `outcomeOp`, `outcomeSqOp`, `noiseOp`,
    `uncertaintyFunc`, `uncertaintyMatrix`, `avgUncertaintyMatrix`, `entrywiseL1Unsharpness`
  - Section 3.1 (, Eqs. (5)–(12)): `eMatrix`, `ludersRepeatProb`,
    `ludersUnsharpnessState`, `ludersUnsharpness`, `ludersUnsharpnessAvg`
  - Section 3.2 (, Theorem 1): `whiteNoisePOVM`, `isPOVM_whiteNoisePOVM`
  - Section 4.1 (, Eqs. (21)–(32)): `instRepeatProb`,
    `instUnsharpnessStateI`, `xMatrix`, `maxRepeatProb`, `unsharpnessState`, `unsharpness`,
    `unsharpnessAvg`
  - Section 4.2 (, Theorems 3–4): `xMin`, `sigma1`, `sigma2`, `sigmaPrime1`,
    `sigmaPrime2`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_02578

open QuantumInformation
open scoped InnerProductSpace ComplexOrder

section LudersDefinitions

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The $E$-matrix $E^{\mathcal{A}} = \sum_i A_i^2$ of an observable
$\mathcal{A} = \{A_i\}_{i \in \iota}$ (Section 3.1, Eq. (5)). -/
noncomputable def eMatrix (A : ι → (H →ₗ[ℂ] H)) : H →ₗ[ℂ] H :=
  ∑ i, A i * A i

/-- Definitional expansion of `eMatrix`. -/
lemma eMatrix_def (A : ι → (H →ₗ[ℂ] H)) :
    eMatrix A = ∑ i, A i * A i := by
  rfl

/-- Evaluation of `eMatrix` on a vector $x \in H$. -/
@[simp]
lemma eMatrix_apply (A : ι → (H →ₗ[ℂ] H)) (x : H) :
    eMatrix A x = ∑ i, A i (A i x) := by
  simp [eMatrix]

/-- Average outcome-repeatability probability $\mathcal{P}^L(\rho; \mathcal{A}) =
\mathrm{Re}\,\mathrm{Tr}(\rho E^{\mathcal{A}})$ under successive Lüders measurements of
$\mathcal{A}$ on state $\rho$ (Section 3.1, Eq. (5)). -/
noncomputable def ludersRepeatProb (ρ : H →ₗ[ℂ] H) (A : ι → (H →ₗ[ℂ] H)) : ℝ :=
  (LinearMap.trace ℂ H (ρ * eMatrix A)).re

/-- Definitional expansion of `ludersRepeatProb`. -/
lemma ludersRepeatProb_def (ρ : H →ₗ[ℂ] H) (A : ι → (H →ₗ[ℂ] H)) :
    ludersRepeatProb ρ A = (LinearMap.trace ℂ H (ρ * eMatrix A)).re := by
  rfl

/-- State-dependent Lüders unsharpness $\mathcal{E}^L(\rho; \mathcal{A}) =
1 - \mathcal{P}^L(\rho; \mathcal{A})$ (Section 3.1, Eq. (6)). -/
noncomputable def ludersUnsharpnessState (ρ : H →ₗ[ℂ] H) (A : ι → (H →ₗ[ℂ] H)) : ℝ :=
  1 - ludersRepeatProb ρ A

/-- Definitional expansion of `ludersUnsharpnessState`. -/
lemma ludersUnsharpnessState_def (ρ : H →ₗ[ℂ] H) (A : ι → (H →ₗ[ℂ] H)) :
    ludersUnsharpnessState ρ A = 1 - ludersRepeatProb ρ A := by
  rfl

/-- For any density operator $\rho$, $\mathcal{E}^L(\rho; \mathcal{A}) =
\mathrm{Re}\,\mathrm{Tr}(\rho (1 - E^{\mathcal{A}}))$. -/
theorem ludersUnsharpnessState_eq_re_trace {ρ : H →ₗ[ℂ] H} (hρ : IsDensityOperator ρ)
    (A : ι → (H →ₗ[ℂ] H)) :
    ludersUnsharpnessState ρ A = (LinearMap.trace ℂ H (ρ * (1 - eMatrix A))).re := by
  rw [ludersUnsharpnessState_def, ludersRepeatProb_def, mul_sub, mul_one, map_sub,
    Complex.sub_re, hρ.trace_eq_one, Complex.one_re]

/-- Lüders instrument-based unsharpness measure $\mathcal{E}^L(\mathcal{A}) =
\|\mathbb{I} - E^{\mathcal{A}}\|$ (Section 3.1, Eq. (8)). -/
noncomputable def ludersUnsharpness [FiniteDimensional ℂ H] (A : ι → (H →ₗ[ℂ] H)) : ℝ :=
  ‖(1 - eMatrix A).toContinuousLinearMap‖

/-- Definitional expansion of `ludersUnsharpness`. -/
lemma ludersUnsharpness_def [FiniteDimensional ℂ H] (A : ι → (H →ₗ[ℂ] H)) :
    ludersUnsharpness A = ‖(1 - eMatrix A).toContinuousLinearMap‖ := by
  rfl

/-- State-averaged Lüders unsharpness measure $\mathcal{E}'^L(\mathcal{A}) =
\mathcal{E}^L(\frac{\mathbb{I}}{d}; \mathcal{A})$ (Section 3.1, Eq. (12)). -/
noncomputable def ludersUnsharpnessAvg (A : ι → (H →ₗ[ℂ] H)) : ℝ :=
  ludersUnsharpnessState (maximallyMixedState H) A

/-- Definitional expansion of `ludersUnsharpnessAvg`. -/
lemma ludersUnsharpnessAvg_def (A : ι → (H →ₗ[ℂ] H)) :
    ludersUnsharpnessAvg A = ludersUnsharpnessState (maximallyMixedState H) A := by
  rfl

/-- Equivalent trace expansion $\mathcal{E}'^L(\mathcal{A}) =
1 - \frac{1}{d}\mathrm{Re}\,\mathrm{Tr}(E^{\mathcal{A}})$. -/
theorem ludersUnsharpnessAvg_eq_one_sub (A : ι → (H →ₗ[ℂ] H)) :
    ludersUnsharpnessAvg A =
      1 - (LinearMap.trace ℂ H (eMatrix A)).re / (Module.finrank ℂ H : ℝ) := by
  rw [ludersUnsharpnessAvg_def, ludersUnsharpnessState_def, ludersRepeatProb_def,
    re_trace_maximallyMixedState_mul]

variable [FiniteDimensional ℂ H]

/-- For any POVM $\mathcal{A}$, its $E$-matrix $E^{\mathcal{A}} = \sum_i A_i^2$ is positive. -/
theorem eMatrix_isPositive {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) :
    (eMatrix A).IsPositive :=
  LinearMap.isPositive_sum _ fun i _ ↦ (hA.isPositive i).sq_isPositive

/-- For any POVM $\mathcal{A}$, $E^{\mathcal{A}} \le 1$ in the Loewner order. -/
theorem eMatrix_le_one {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) :
    eMatrix A ≤ 1 := by
  rw [LinearMap.le_def, ← hA.sum_eq_one, eMatrix_def, ← Finset.sum_sub_distrib]
  exact LinearMap.isPositive_sum _ fun i _ ↦ hA.sq_le_self i

/-- On a nontrivial space of dimension $d = \dim_{\mathbb{C}} H$,
$\mathcal{E}'^L(\mathcal{A}) = \frac{1}{d}\mathrm{Re}\,\mathrm{Tr}(1 - E^{\mathcal{A}})$. -/
theorem ludersUnsharpnessAvg_eq_re_trace [Nontrivial H] (A : ι → (H →ₗ[ℂ] H)) :
    ludersUnsharpnessAvg A =
      (LinearMap.trace ℂ H (1 - eMatrix A)).re / (Module.finrank ℂ H : ℝ) := by
  rw [ludersUnsharpnessAvg_def,
    ludersUnsharpnessState_eq_re_trace isDensityOperator_maximallyMixedState,
    re_trace_maximallyMixedState_mul]

end LudersDefinitions

section InstrumentIndependentDefinitions

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Average outcome-repeatability probability $\mathcal{Q}(\rho; \mathcal{A}; \mathcal{I}) =
\sum_i \mathrm{Re}\,\mathrm{Tr}(\Phi_i(\rho) A_i)$ for successive measurements of $\mathcal{A}$
using instrument $\mathcal{I} = \{\Phi_i\}$ on state $\rho$ (Section 4.1, Eq. (21)). -/
noncomputable def instRepeatProb (ρ : H →ₗ[ℂ] H) (A : ι → (H →ₗ[ℂ] H))
    (I : ι → (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) : ℝ :=
  ∑ i, (LinearMap.trace ℂ H (I i ρ * A i)).re

/-- Definitional expansion of `instRepeatProb`. -/
lemma instRepeatProb_def (ρ : H →ₗ[ℂ] H) (A : ι → (H →ₗ[ℂ] H))
    (I : ι → (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) :
    instRepeatProb ρ A I = ∑ i, (LinearMap.trace ℂ H (I i ρ * A i)).re := by
  rfl

/-- Average outcome non-repeatability probability $\mathcal{E}(\rho; \mathcal{A}; \mathcal{I}) =
1 - \mathcal{Q}(\rho; \mathcal{A}; \mathcal{I})$ (Section 4.1, Eq. (23)). -/
noncomputable def instUnsharpnessStateI (ρ : H →ₗ[ℂ] H) (A : ι → (H →ₗ[ℂ] H))
    (I : ι → (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) : ℝ :=
  1 - instRepeatProb ρ A I

/-- Definitional expansion of `instUnsharpnessStateI`. -/
lemma instUnsharpnessStateI_def (ρ : H →ₗ[ℂ] H) (A : ι → (H →ₗ[ℂ] H))
    (I : ι → (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) :
    instUnsharpnessStateI ρ A I = 1 - instRepeatProb ρ A I := by
  rfl

variable [FiniteDimensional ℂ H]

/-- The $X$-matrix $\mathcal{X}^{\mathcal{A}} = \sum_i \|A_i\| A_i$ of an observable
$\mathcal{A} = \{A_i\}_{i \in \iota}$ (Section 4.1, Eq. (21)). -/
noncomputable def xMatrix (A : ι → (H →ₗ[ℂ] H)) : H →ₗ[ℂ] H :=
  ∑ i, (‖(A i).toContinuousLinearMap‖ : ℂ) • A i

/-- Definitional expansion of `xMatrix`. -/
lemma xMatrix_def (A : ι → (H →ₗ[ℂ] H)) :
    xMatrix A = ∑ i, (‖(A i).toContinuousLinearMap‖ : ℂ) • A i := by
  rfl

/-- Evaluation of `xMatrix` on a vector $x \in H$. -/
@[simp]
lemma xMatrix_apply (A : ι → (H →ₗ[ℂ] H)) (x : H) :
    xMatrix A x = ∑ i, (‖(A i).toContinuousLinearMap‖ : ℂ) • A i x := by
  simp [xMatrix]

/-- For any POVM $\mathcal{A}$, its $X$-matrix $\mathcal{X}^{\mathcal{A}}$ is positive. -/
theorem xMatrix_isPositive {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) :
    (xMatrix A).IsPositive := by
  refine LinearMap.isPositive_sum _ fun i _ ↦ ?_
  have hnn : (0 : ℂ) ≤ (‖(A i).toContinuousLinearMap‖ : ℂ) :=
    Complex.nonneg_iff.mpr ⟨norm_nonneg _, rfl⟩
  exact (hA.isPositive i).smul_of_nonneg hnn

/-- For any POVM $\mathcal{A}$, $E^{\mathcal{A}} \le \mathcal{X}^{\mathcal{A}}$ in the Loewner
order. -/
theorem eMatrix_le_xMatrix {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) :
    eMatrix A ≤ xMatrix A := by
  rw [LinearMap.le_def, xMatrix_def, eMatrix_def, ← Finset.sum_sub_distrib]
  exact LinearMap.isPositive_sum _ fun i _ ↦ (hA.isPositive i).sq_le_opNorm_smul_self

/-- For any POVM $\mathcal{A}$, $\mathcal{X}^{\mathcal{A}} \le 1$ in the Loewner order. -/
theorem xMatrix_le_one {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) :
    xMatrix A ≤ 1 := by
  rw [LinearMap.le_def, ← hA.sum_eq_one, xMatrix_def, ← Finset.sum_sub_distrib]
  refine LinearMap.isPositive_sum _ fun i _ ↦ ?_
  have hone : A i - (‖(A i).toContinuousLinearMap‖ : ℂ) • A i =
      ((1 - ‖(A i).toContinuousLinearMap‖ : ℝ) : ℂ) • A i := by
    ext x
    simp [sub_smul]
  rw [hone]
  have hnn : (0 : ℂ) ≤ ((1 - ‖(A i).toContinuousLinearMap‖ : ℝ) : ℂ) :=
    Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr (hA.opNorm_le_one i), rfl⟩
  exact (hA.isPositive i).smul_of_nonneg hnn

/-- Optimal repeatability probability $\mathcal{Q}(\rho; \mathcal{A}) =
\mathrm{Re}\,\mathrm{Tr}(\rho \mathcal{X}^{\mathcal{A}})$ across all $\mathcal{A}$-compatible
instruments (Section 4.1, Eq. (26)). -/
noncomputable def maxRepeatProb (ρ : H →ₗ[ℂ] H) (A : ι → (H →ₗ[ℂ] H)) : ℝ :=
  (LinearMap.trace ℂ H (ρ * xMatrix A)).re

/-- Definitional expansion of `maxRepeatProb`. -/
lemma maxRepeatProb_def (ρ : H →ₗ[ℂ] H) (A : ι → (H →ₗ[ℂ] H)) :
    maxRepeatProb ρ A = (LinearMap.trace ℂ H (ρ * xMatrix A)).re := by
  rfl

/-- State-dependent instrument-independent unsharpness $\mathcal{E}(\rho; \mathcal{A}) =
1 - \mathcal{Q}(\rho; \mathcal{A})$ (Section 4.1, Eq. (27)). -/
noncomputable def unsharpnessState (ρ : H →ₗ[ℂ] H) (A : ι → (H →ₗ[ℂ] H)) : ℝ :=
  1 - maxRepeatProb ρ A

/-- Definitional expansion of `unsharpnessState`. -/
lemma unsharpnessState_def (ρ : H →ₗ[ℂ] H) (A : ι → (H →ₗ[ℂ] H)) :
    unsharpnessState ρ A = 1 - maxRepeatProb ρ A := by
  rfl

/-- For any density operator $\rho$, $\mathcal{E}(\rho; \mathcal{A}) =
\mathrm{Re}\,\mathrm{Tr}(\rho (1 - \mathcal{X}^{\mathcal{A}}))$. -/
theorem unsharpnessState_eq_re_trace {ρ : H →ₗ[ℂ] H} (hρ : IsDensityOperator ρ)
    (A : ι → (H →ₗ[ℂ] H)) :
    unsharpnessState ρ A = (LinearMap.trace ℂ H (ρ * (1 - xMatrix A))).re := by
  rw [unsharpnessState_def, maxRepeatProb_def, mul_sub, mul_one, map_sub,
    Complex.sub_re, hρ.trace_eq_one, Complex.one_re]

/-- Instrument-independent unsharpness measure $\mathcal{E}(\mathcal{A}) =
\|\mathbb{I} - \mathcal{X}^{\mathcal{A}}\|$ (Section 4.1, Eq. (30)). -/
noncomputable def unsharpness (A : ι → (H →ₗ[ℂ] H)) : ℝ :=
  ‖(1 - xMatrix A).toContinuousLinearMap‖

/-- Definitional expansion of `unsharpness`. -/
lemma unsharpness_def (A : ι → (H →ₗ[ℂ] H)) :
    unsharpness A = ‖(1 - xMatrix A).toContinuousLinearMap‖ := by
  rfl

/-- State-averaged instrument-independent unsharpness measure $\mathcal{E}'(\mathcal{A}) =
\mathcal{E}(\frac{\mathbb{I}}{d}; \mathcal{A})$ (Section 4.1, Eq. (32)). -/
noncomputable def unsharpnessAvg (A : ι → (H →ₗ[ℂ] H)) : ℝ :=
  unsharpnessState (maximallyMixedState H) A

/-- Definitional expansion of `unsharpnessAvg`. -/
lemma unsharpnessAvg_def (A : ι → (H →ₗ[ℂ] H)) :
    unsharpnessAvg A = unsharpnessState (maximallyMixedState H) A := by
  rfl

/-- On a nontrivial space of dimension $d = \dim_{\mathbb{C}} H$,
$\mathcal{E}'(\mathcal{A}) = \frac{1}{d}\mathrm{Re}\,\mathrm{Tr}(1 - \mathcal{X}^{\mathcal{A}})$. -/
theorem unsharpnessAvg_eq_re_trace [Nontrivial H] (A : ι → (H →ₗ[ℂ] H)) :
    unsharpnessAvg A =
      (LinearMap.trace ℂ H (1 - xMatrix A)).re / (Module.finrank ℂ H : ℝ) := by
  rw [unsharpnessAvg_def,
    unsharpnessState_eq_re_trace isDensityOperator_maximallyMixedState,
    re_trace_maximallyMixedState_mul]

/-- Equivalent trace expansion $\mathcal{E}'(\mathcal{A}) =
1 - \frac{1}{d}\mathrm{Re}\,\mathrm{Tr}(\mathcal{X}^{\mathcal{A}})$. -/
theorem unsharpnessAvg_eq_one_sub (A : ι → (H →ₗ[ℂ] H)) :
    unsharpnessAvg A =
      1 - (LinearMap.trace ℂ H (xMatrix A)).re / (Module.finrank ℂ H : ℝ) := by
  rw [unsharpnessAvg_def, unsharpnessState_def, maxRepeatProb_def,
    re_trace_maximallyMixedState_mul]

end InstrumentIndependentDefinitions

section WhiteNoiseAndSigma

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- White-noise fuzzified observable $\mathcal{A}^\lambda$ with effects
$A^\lambda_i = \lambda A_i + \frac{1 - \lambda}{n_{\mathcal{A}}}\mathbb{I}$
(Section 3.2, Theorem 1). -/
noncomputable def whiteNoisePOVM (lam : ℝ) (A : ι → (H →ₗ[ℂ] H)) : ι → (H →ₗ[ℂ] H) :=
  fun i ↦ (lam : ℂ) • A i + (((1 - lam) / (Fintype.card ι : ℝ) : ℝ) : ℂ) • 1

/-- Definitional expansion of `whiteNoisePOVM`. -/
lemma whiteNoisePOVM_def (lam : ℝ) (A : ι → (H →ₗ[ℂ] H)) :
    whiteNoisePOVM lam A =
      fun i ↦ (lam : ℂ) • A i + (((1 - lam) / (Fintype.card ι : ℝ) : ℝ) : ℂ) • 1 := by
  rfl

/-- Outcome-wise evaluation of `whiteNoisePOVM`. -/
@[simp]
lemma whiteNoisePOVM_apply (lam : ℝ) (A : ι → (H →ₗ[ℂ] H)) (i : ι) :
    whiteNoisePOVM lam A i =
      (lam : ℂ) • A i + (((1 - lam) / (Fintype.card ι : ℝ) : ℝ) : ℂ) • 1 := by
  rfl

/-- For any POVM $\mathcal{A}$ on a nontrivial Hilbert space and $\lambda \in [0, 1]$, the
white-noise fuzzification $\mathcal{A}^\lambda$ is a POVM. -/
theorem isPOVM_whiteNoisePOVM [Nontrivial H] {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) :
    IsOperatorPOVM (whiteNoisePOVM lam A) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) :=
    Nat.cast_pos.mpr hA.card_pos_of_nontrivial
  refine ⟨fun i ↦ ?_, ?_⟩
  · have hc1 : (0 : ℂ) ≤ (lam : ℂ) := Complex.nonneg_iff.mpr ⟨hlam0, rfl⟩
    have hc2 : (0 : ℂ) ≤ (((1 - lam) / (Fintype.card ι : ℝ) : ℝ) : ℂ) :=
      Complex.nonneg_iff.mpr ⟨div_nonneg (sub_nonneg.mpr hlam1) hcard_pos.le, rfl⟩
    exact ((hA.isPositive i).smul_of_nonneg hc1).add (LinearMap.isPositive_one.smul_of_nonneg hc2)
  · simp only [whiteNoisePOVM_apply, Finset.sum_add_distrib, ← Finset.smul_sum, hA.sum_eq_one,
      Finset.sum_const, Finset.card_univ]
    ext x
    simp only [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self]
    rw [← Nat.cast_smul_eq_nsmul ℂ (Fintype.card ι), smul_smul, ← add_smul]
    have hcoeff :
        (lam : ℂ) + (((1 - lam) / (Fintype.card ι : ℝ) : ℝ) : ℂ) * (Fintype.card ι : ℂ) = 1 := by
      have hne : (Fintype.card ι : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr hA.card_pos_of_nontrivial.ne'
      push_cast
      field_simp [hne]
      ring
    rw [hcoeff, one_smul]

variable [FiniteDimensional ℂ H]

/-- Lowest eigenvalue $x^{\mathcal{A}}_{\min}$ of $\mathcal{X}^{\mathcal{A}}$ on a nontrivial
Hilbert space (Section 4.2, Theorem 3). -/
noncomputable def xMin [Nontrivial H] {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) : ℝ :=
  (xMatrix_isPositive hA).isSymmetric.minEigenvalue

/-- Definitional expansion of `xMin`. -/
lemma xMin_def [Nontrivial H] {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) :
    xMin hA = (xMatrix_isPositive hA).isSymmetric.minEigenvalue := by
  rfl

/-- Parameter $\Sigma^{\mathcal{A}}_1 = x^{\mathcal{A}}_{\min} - \frac{1}{n_{\mathcal{A}}}$
governing white-noise monotonicity of $\mathcal{E}$ (Section 4.2, Theorem 3). -/
noncomputable def sigma1 [Nontrivial H] {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) : ℝ :=
  xMin hA - 1 / (Fintype.card ι : ℝ)

/-- Definitional expansion of `sigma1`. -/
lemma sigma1_def [Nontrivial H] {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) :
    sigma1 hA = xMin hA - 1 / (Fintype.card ι : ℝ) := by
  rfl

/-- Parameter $\Sigma^{\mathcal{A}}_2 = \frac{\sum_i \|A_i\|}{n_{\mathcal{A}}} -
x^{\mathcal{A}}_{\min}$ governing white-noise monotonicity of $\mathcal{E}$
(Section 4.2, Theorem 3). -/
noncomputable def sigma2 [Nontrivial H] {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) : ℝ :=
  (∑ i, ‖(A i).toContinuousLinearMap‖) / (Fintype.card ι : ℝ) - xMin hA

/-- Definitional expansion of `sigma2`. -/
lemma sigma2_def [Nontrivial H] {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) :
    sigma2 hA = (∑ i, ‖(A i).toContinuousLinearMap‖) / (Fintype.card ι : ℝ) - xMin hA := by
  rfl

/-- Parameter $\Sigma'^{\mathcal{A}}_1 =
\frac{1}{d}\mathrm{Re}\,\mathrm{Tr}(\mathcal{X}^{\mathcal{A}}) - \frac{1}{n_{\mathcal{A}}}$
governing white-noise monotonicity of $\mathcal{E}'$ (Section 4.2, Theorem 4). -/
noncomputable def sigmaPrime1 (A : ι → (H →ₗ[ℂ] H)) : ℝ :=
  (LinearMap.trace ℂ H (xMatrix A)).re / (Module.finrank ℂ H : ℝ) - 1 / (Fintype.card ι : ℝ)

/-- Definitional expansion of `sigmaPrime1`. -/
lemma sigmaPrime1_def (A : ι → (H →ₗ[ℂ] H)) :
    sigmaPrime1 A =
      (LinearMap.trace ℂ H (xMatrix A)).re / (Module.finrank ℂ H : ℝ) -
        1 / (Fintype.card ι : ℝ) := by
  rfl

/-- Parameter $\Sigma'^{\mathcal{A}}_2 = \frac{\sum_i \|A_i\|}{n_{\mathcal{A}}} -
\frac{1}{d}\mathrm{Re}\,\mathrm{Tr}(\mathcal{X}^{\mathcal{A}})$ governing white-noise
monotonicity of $\mathcal{E}'$ (Section 4.2, Theorem 4). -/
noncomputable def sigmaPrime2 (A : ι → (H →ₗ[ℂ] H)) : ℝ :=
  (∑ i, ‖(A i).toContinuousLinearMap‖) / (Fintype.card ι : ℝ) -
    (LinearMap.trace ℂ H (xMatrix A)).re / (Module.finrank ℂ H : ℝ)

/-- Definitional expansion of `sigmaPrime2`. -/
lemma sigmaPrime2_def (A : ι → (H →ₗ[ℂ] H)) :
    sigmaPrime2 A =
      (∑ i, ‖(A i).toContinuousLinearMap‖) / (Fintype.card ι : ℝ) -
        (LinearMap.trace ℂ H (xMatrix A)).re / (Module.finrank ℂ H : ℝ) := by
  rfl

end WhiteNoiseAndSigma

section UncertaintyDefinitions

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Outcome-independent uncertainty matrix $F_\rho(\mathcal{A}) \in
\mathrm{Mat}_{\iota \times \iota}(\mathbb{R})$ with entries
$[F_\rho(\mathcal{A})]_{ij} = \delta_{ij}\mathrm{Re}\,\mathrm{Tr}(\rho A_i) -
\mathrm{Re}\,\mathrm{Tr}(\rho\,\frac{A_i A_j + A_j A_i}{2})$ (Section 2.4, Eq. (3)). -/
noncomputable def uncertaintyMatrix [DecidableEq ι] (ρ : H →ₗ[ℂ] H) (A : ι → (H →ₗ[ℂ] H)) :
    Matrix ι ι ℝ :=
  fun i j ↦
    (if i = j then (LinearMap.trace ℂ H (ρ * A i)).re else 0) -
      (LinearMap.trace ℂ H (ρ * ((2 : ℂ)⁻¹ • (A i * A j + A j * A i)))).re

/-- Definitional expansion of `uncertaintyMatrix`. -/
lemma uncertaintyMatrix_def [DecidableEq ι] (ρ : H →ₗ[ℂ] H) (A : ι → (H →ₗ[ℂ] H)) :
    uncertaintyMatrix ρ A =
      fun i j ↦
        (if i = j then (LinearMap.trace ℂ H (ρ * A i)).re else 0) -
          (LinearMap.trace ℂ H (ρ * ((2 : ℂ)⁻¹ • (A i * A j + A j * A i)))).re := by
  rfl

/-- Matrix-entry evaluation of `uncertaintyMatrix`. -/
@[simp]
lemma uncertaintyMatrix_apply [DecidableEq ι] (ρ : H →ₗ[ℂ] H) (A : ι → (H →ₗ[ℂ] H)) (i j : ι) :
    uncertaintyMatrix ρ A i j =
      (if i = j then (LinearMap.trace ℂ H (ρ * A i)).re else 0) -
        (LinearMap.trace ℂ H (ρ * ((2 : ℂ)⁻¹ • (A i * A j + A j * A i)))).re := by
  rfl

/-- State-averaged uncertainty matrix $\mathcal{F}(\mathcal{A}) = F_{\mathbb{I}/d}(\mathcal{A})$
(Section 2.4). -/
noncomputable def avgUncertaintyMatrix [DecidableEq ι] (A : ι → (H →ₗ[ℂ] H)) : Matrix ι ι ℝ :=
  uncertaintyMatrix (maximallyMixedState H) A

/-- Definitional expansion of `avgUncertaintyMatrix`. -/
lemma avgUncertaintyMatrix_def [DecidableEq ι] (A : ι → (H →ₗ[ℂ] H)) :
    avgUncertaintyMatrix A = uncertaintyMatrix (maximallyMixedState H) A := by
  rfl

variable [Fintype ι]

/-- Outcome-weighted operator $K^{\mathcal{A}}_\alpha = \sum_i \alpha_i A_i$ associated with
outcome value vector $\alpha : \iota \to \mathbb{R}$ (Section 2.4). -/
noncomputable def outcomeOp (A : ι → (H →ₗ[ℂ] H)) (α : ι → ℝ) : H →ₗ[ℂ] H :=
  ∑ i, (α i : ℂ) • A i

/-- Definitional expansion of `outcomeOp`. -/
lemma outcomeOp_def (A : ι → (H →ₗ[ℂ] H)) (α : ι → ℝ) :
    outcomeOp A α = ∑ i, (α i : ℂ) • A i := by
  rfl

/-- Evaluation of `outcomeOp` on a vector $x \in H$. -/
@[simp]
lemma outcomeOp_apply (A : ι → (H →ₗ[ℂ] H)) (α : ι → ℝ) (x : H) :
    outcomeOp A α x = ∑ i, (α i : ℂ) • A i x := by
  simp [outcomeOp]

/-- Squared-outcome operator $K^{\mathcal{A}}_{\alpha^2} = \sum_i \alpha_i^2 A_i$ (Section 2.4). -/
noncomputable def outcomeSqOp (A : ι → (H →ₗ[ℂ] H)) (α : ι → ℝ) : H →ₗ[ℂ] H :=
  ∑ i, ((α i ^ 2 : ℝ) : ℂ) • A i

/-- Definitional expansion of `outcomeSqOp`. -/
lemma outcomeSqOp_def (A : ι → (H →ₗ[ℂ] H)) (α : ι → ℝ) :
    outcomeSqOp A α = ∑ i, ((α i ^ 2 : ℝ) : ℂ) • A i := by
  rfl

/-- Evaluation of `outcomeSqOp` on a vector $x \in H$. -/
@[simp]
lemma outcomeSqOp_apply (A : ι → (H →ₗ[ℂ] H)) (α : ι → ℝ) (x : H) :
    outcomeSqOp A α x = ∑ i, ((α i ^ 2 : ℝ) : ℂ) • A i x := by
  simp [outcomeSqOp]

/-- Liu–Luo noise operator $N^{\mathcal{A}}_\alpha = K^{\mathcal{A}}_{\alpha^2} -
(K^{\mathcal{A}}_\alpha)^2$ (Section 2.4). -/
noncomputable def noiseOp (A : ι → (H →ₗ[ℂ] H)) (α : ι → ℝ) : H →ₗ[ℂ] H :=
  outcomeSqOp A α - outcomeOp A α * outcomeOp A α

/-- Definitional expansion of `noiseOp`. -/
lemma noiseOp_def (A : ι → (H →ₗ[ℂ] H)) (α : ι → ℝ) :
    noiseOp A α = outcomeSqOp A α - outcomeOp A α * outcomeOp A α := by
  rfl

/-- Evaluation of `noiseOp` on a vector $x \in H$. -/
@[simp]
lemma noiseOp_apply (A : ι → (H →ₗ[ℂ] H)) (α : ι → ℝ) (x : H) :
    noiseOp A α x = outcomeSqOp A α x - outcomeOp A α (outcomeOp A α x) := by
  simp [noiseOp, mul_apply_eq_comp]

/-- State-and-value uncertainty functional $F_\rho(\mathcal{A}, \alpha) =
\mathrm{Re}\,\mathrm{Tr}(\rho N^{\mathcal{A}}_\alpha)$ (Section 2.4, Eq. (1)). -/
noncomputable def uncertaintyFunc (ρ : H →ₗ[ℂ] H) (A : ι → (H →ₗ[ℂ] H)) (α : ι → ℝ) : ℝ :=
  (LinearMap.trace ℂ H (ρ * noiseOp A α)).re

/-- Definitional expansion of `uncertaintyFunc`. -/
lemma uncertaintyFunc_def (ρ : H →ₗ[ℂ] H) (A : ι → (H →ₗ[ℂ] H)) (α : ι → ℝ) :
    uncertaintyFunc ρ A α = (LinearMap.trace ℂ H (ρ * noiseOp A α)).re := by
  rfl

/-- Entrywise $\ell^1$ uncertainty unsharpness measure
$f(\mathcal{A}) = \sum_{i,j} |[\mathcal{F}(\mathcal{A})]_{ij}|$ (Section 2.4, Eq. (4)). -/
noncomputable def entrywiseL1Unsharpness [DecidableEq ι] (A : ι → (H →ₗ[ℂ] H)) : ℝ :=
  ∑ i, ∑ j, |avgUncertaintyMatrix A i j|

/-- Definitional expansion of `entrywiseL1Unsharpness`. -/
lemma entrywiseL1Unsharpness_def [DecidableEq ι] (A : ι → (H →ₗ[ℂ] H)) :
    entrywiseL1Unsharpness A = ∑ i, ∑ j, |avgUncertaintyMatrix A i j| := by
  rfl

end UncertaintyDefinitions

section DiagonalOperators

private def stdCoordVec {d : ℕ} (k₀ : Fin d) : EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 fun k ↦ if k = k₀ then (1 : ℂ) else 0

@[simp]
private lemma stdCoordVec_ofLp {d : ℕ} (k₀ k : Fin d) :
    (stdCoordVec k₀).ofLp k = if k = k₀ then (1 : ℂ) else 0 :=
  rfl

private lemma norm_stdCoordVec {d : ℕ} (k₀ : Fin d) : ‖stdCoordVec k₀‖ = 1 := by
  have hsq : ‖stdCoordVec k₀‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single k₀]
    · simp
    · intro k _ hk
      simp [hk]
    · intro hk₀
      exact absurd (Finset.mem_univ k₀) hk₀
  nlinarith [norm_nonneg (stdCoordVec k₀)]

/-- Diagonal linear operator on
$\mathbb{C}^d = \mathrm{EuclideanSpace}\,\mathbb{C}\,(\mathrm{Fin}\,d)$
with real diagonal weights $w : \mathrm{Fin}\,d \to \mathbb{R}$. -/
noncomputable def diagOp {d : ℕ} (w : Fin d → ℝ) :
    EuclideanSpace ℂ (Fin d) →ₗ[ℂ] EuclideanSpace ℂ (Fin d) where
  toFun x := WithLp.toLp 2 fun k ↦ (w k : ℂ) * x.ofLp k
  map_add' x y := by
    ext k
    simp [mul_add]
  map_smul' c x := by
    ext k
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- Coordinate evaluation of `diagOp`. -/
@[simp]
lemma diagOp_apply {d : ℕ} (w : Fin d → ℝ) (x : EuclideanSpace ℂ (Fin d)) (k : Fin d) :
    (diagOp w x).ofLp k = (w k : ℂ) * x.ofLp k := by
  rfl

/-- Zero weights give the zero operator. -/
@[simp]
lemma diagOp_zero {d : ℕ} : diagOp (fun _ : Fin d ↦ (0 : ℝ)) = 0 := by
  ext x k
  simp

/-- Constant unit weights give the identity operator. -/
@[simp]
lemma diagOp_one {d : ℕ} : diagOp (fun _ : Fin d ↦ (1 : ℝ)) = 1 := by
  ext x k
  simp

/-- Addition of diagonal operators adds weights pointwise. -/
@[simp]
lemma diagOp_add {d : ℕ} (w₁ w₂ : Fin d → ℝ) :
    diagOp w₁ + diagOp w₂ = diagOp (fun k ↦ w₁ k + w₂ k) := by
  ext x k
  simp [add_mul]

/-- Subtraction of diagonal operators subtracts weights pointwise. -/
@[simp]
lemma diagOp_sub {d : ℕ} (w₁ w₂ : Fin d → ℝ) :
    diagOp w₁ - diagOp w₂ = diagOp (fun k ↦ w₁ k - w₂ k) := by
  ext x k
  simp [sub_mul]

/-- Real scalar multiplication `(c : ℝ) • diagOp w` scales weights pointwise. -/
@[simp]
lemma diagOp_smul {d : ℕ} (c : ℝ) (w : Fin d → ℝ) :
    c • diagOp w = diagOp (fun k ↦ c * w k) := by
  ext x k
  simp [Complex.real_smul, mul_assoc]

/-- Complex-cast real scalar multiplication `(c : ℂ) • diagOp w` scales weights pointwise. -/
lemma diagOp_smul_real {d : ℕ} (c : ℝ) (w : Fin d → ℝ) :
    (c : ℂ) • diagOp w = diagOp (fun k ↦ c * w k) := by
  ext x k
  simp [mul_assoc]

/-- Product of diagonal operators multiplies weights pointwise. -/
@[simp]
lemma diagOp_mul {d : ℕ} (w₁ w₂ : Fin d → ℝ) :
    diagOp w₁ * diagOp w₂ = diagOp (fun k ↦ w₁ k * w₂ k) := by
  ext x k
  simp [mul_apply_eq_comp, mul_assoc]

/-- A real diagonal operator `diagOp w` is positive if and only if all weights $w_k$ are
nonnegative. -/
theorem diagOp_isPositive_iff {d : ℕ} (w : Fin d → ℝ) :
    (diagOp w).IsPositive ↔ ∀ k : Fin d, 0 ≤ w k := by
  refine ⟨fun h k₀ ↦ ?_, fun hw ↦ ⟨fun x y ↦ ?_, fun x ↦ ?_⟩⟩
  · have hre := h.re_inner_nonneg_left (stdCoordVec k₀)
    rw [PiLp.inner_apply, Finset.sum_eq_single k₀] at hre
    · simp only [RCLike.re_to_complex, RCLike.inner_apply, diagOp_apply, stdCoordVec_ofLp,
        ↓reduceIte, mul_one, one_mul] at hre
      exact hre
    · intro k _ hk
      simp [hk]
    · intro hk₀
      exact absurd (Finset.mem_univ k₀) hk₀
  · rw [PiLp.inner_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [diagOp_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    ring
  · rw [PiLp.inner_apply, map_sum]
    refine Finset.sum_nonneg fun k _ ↦ ?_
    have hterm :
        RCLike.re ⟪(diagOp w x).ofLp k, x.ofLp k⟫_ℂ = w k * Complex.normSq (x.ofLp k) := by
      simp only [diagOp_apply, RCLike.re_to_complex, RCLike.inner_apply, map_mul,
        Complex.conj_ofReal]
      have hmul :
          x.ofLp k * ((w k : ℂ) * (starRingEnd ℂ) (x.ofLp k)) =
            (w k : ℂ) * ((starRingEnd ℂ) (x.ofLp k) * x.ofLp k) := by
        ring
      rw [hmul, ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact hterm ▸ mul_nonneg (hw k) (Complex.normSq_nonneg _)

/-- Algebraic trace of `diagOp w` equals $\sum_k w_k$. -/
theorem trace_diagOp {d : ℕ} (w : Fin d → ℝ) :
    LinearMap.trace ℂ (EuclideanSpace ℂ (Fin d)) (diagOp w) = ∑ k : Fin d, (w k : ℂ) := by
  let b := EuclideanSpace.basisFun (Fin d) ℂ
  rw [LinearMap.trace_eq_sum_inner (diagOp w) b]
  refine Finset.sum_congr rfl fun k₀ _ ↦ ?_
  have hb : b k₀ = stdCoordVec k₀ := by
    ext k
    simp [b, EuclideanSpace.basisFun_apply, eq_comm]
  rw [hb, PiLp.inner_apply, Finset.sum_eq_single k₀]
  · simp
  · intro k _ hk
    simp [hk]
  · intro hk₀
    exact absurd (Finset.mem_univ k₀) hk₀

/-- For nonnegative weights $w : \mathrm{Fin}\,d \to \mathbb{R}$ and an index $k_0$ maximizing $w$,
the operator norm of `diagOp w` equals $w_{k_0}$. -/
theorem opNorm_diagOp_eq_of_nonneg {d : ℕ} {w : Fin d → ℝ} (hw : ∀ k, 0 ≤ w k) (k₀ : Fin d)
    (hmax : ∀ k, w k ≤ w k₀) :
    ‖(diagOp w).toContinuousLinearMap‖ = w k₀ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (hw k₀) fun x ↦ ?_
    refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (hw k₀) (norm_nonneg x)) ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    change ‖(w k : ℂ) * x.ofLp k‖ ^ 2 ≤ w k₀ ^ 2 * ‖x.ofLp k‖ ^ 2
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw k), mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hw k) (hmax k) 2) (sq_nonneg _)
  · let e := stdCoordVec k₀
    have he_norm : ‖e‖ = 1 := norm_stdCoordVec k₀
    have happly : ‖(diagOp w).toContinuousLinearMap e‖ = w k₀ := by
      have h1 : (diagOp w).toContinuousLinearMap e = (w k₀ : ℂ) • e := by
        ext k
        simp only [LinearMap.coe_toContinuousLinearMap', diagOp_apply, WithLp.ofLp_smul,
          Pi.smul_apply, smul_eq_mul, e, stdCoordVec_ofLp]
        split_ifs with h
        · subst h; ring
        · ring
      rw [h1, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hw k₀), he_norm, mul_one]
    have hle := (diagOp w).toContinuousLinearMap.le_opNorm e
    rwa [happly, he_norm, mul_one] at hle

/-- For nonnegative weights $w : \mathrm{Fin}\,d \to \mathbb{R}$ on a nonempty `Fin d` and an index
$k_0$ minimizing $w$, the minimum eigenvalue of `diagOp w` equals $w_{k_0}$. -/
theorem minEigenvalue_diagOp_eq_of_nonneg {d : ℕ} [NeZero d] {w : Fin d → ℝ}
    (hw : ∀ k, 0 ≤ w k) (hw1 : ∀ k, w k ≤ 1) (k₀ : Fin d) (hmin : ∀ k, w k₀ ≤ w k) :
    ((diagOp_isPositive_iff w).mpr hw).isSymmetric.minEigenvalue = w k₀ := by
  have hpos : (diagOp w).IsPositive := (diagOp_isPositive_iff w).mpr hw
  have hle1 : diagOp w ≤ 1 := by
    rw [LinearMap.le_def, ← diagOp_one, diagOp_sub, diagOp_isPositive_iff]
    exact fun k ↦ sub_nonneg.mpr (hw1 k)
  have hop := hpos.opNorm_one_sub_eq_one_sub_minEigenvalue hle1
  have hsub : (1 : EuclideanSpace ℂ (Fin d) →ₗ[ℂ] EuclideanSpace ℂ (Fin d)) - diagOp w =
      diagOp (fun k ↦ 1 - w k) := by
    rw [← diagOp_one, diagOp_sub]
  have hop2 : ‖(diagOp (fun k ↦ 1 - w k)).toContinuousLinearMap‖ = 1 - w k₀ :=
    opNorm_diagOp_eq_of_nonneg (fun k ↦ sub_nonneg.mpr (hw1 k)) k₀ (fun k ↦ by linarith [hmin k])
  rw [hsub, hop2] at hop
  linarith

end DiagonalOperators

end Papers.arxiv_2201_02578
