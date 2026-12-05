module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tina Mai, Siu Wun Cheung, Jun Sur Richard
   Park, "Constraint Energy Minimizing Generalized Multiscale Finite Element Method for
   multi-continuum Richards equations", arXiv:2205.11294 (v1), https://arxiv.org/abs/2205.11294,
   DOI: https://doi.org/10.1016/j.jcp.2023.111915. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_11294.CemLocalForms
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# CEM-GMsFEM Sample-Weighted Bilinear Forms, Spectral Basis, and Quadrature

Formalizes sample-weighted Monte Carlo energy and mass bilinear forms $A_Q^{(j)}, R^{(j)}, A_Q,
R$ (`\eqref{lbi}`, `\eqref{biAS}`), coarse-grid partition additivity, coercivity, the
finite-dimensional local generalized spectral basis
(`\eqref{eq:spectral_prob}`--`\eqref{normalize}`), steady-state and composite trapezoidal sample
weights, the repaired $\tau$-scaled trapezoidal quadrature identity, and a genuine-carrier
counterexample to unscaled `\eqref{lag}` (`arXiv:2205.11294v1`, Section 4.2) under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2205_11294.sampleLocalEnergyForm`,
  `Papers.arxiv_2205_11294.sampleLocalMassForm`,
  `Papers.arxiv_2205_11294.sampleLocalMassH1Form`,
  `Papers.arxiv_2205_11294.sampleGlobalEnergyForm`,
  `Papers.arxiv_2205_11294.sampleGlobalMassForm`: sample-weighted local and global bilinear
  forms $A_Q^{(j)}, R^{(j)}, A_Q, R$.
- `Papers.arxiv_2205_11294.sampleGlobalEnergyForm_eq_sum_local`,
  `Papers.arxiv_2205_11294.sampleGlobalMassForm_eq_sum_local`,
  `Papers.arxiv_2205_11294.isCoercive_sampleLocalMassForm`,
  `Papers.arxiv_2205_11294.isCoercive_sampleGlobalMassForm`,
  `Papers.arxiv_2205_11294.isCoercive_sampleGlobalEnergyForm`: partition additivity, symmetry,
  and coercivity of sample-weighted forms.
- `Papers.arxiv_2205_11294.IsLocalSpectralEigenpair`,
  `Papers.arxiv_2205_11294.exists_localSpectralBasis`: local generalized spectral eigenproblem
  and existence of an $R^{(j)}$-orthonormal eigenbasis on finite-dimensional subspaces $S_j$.
- `Papers.arxiv_2205_11294.steadySampleWeight`,
  `Papers.arxiv_2205_11294.trapezoidalSampleWeight`,
  `Papers.arxiv_2205_11294.piecewiseLinearTimeInterp`,
  `Papers.arxiv_2205_11294.tau_mul_sum_trapezoidal_eq_integral`,
  `Papers.arxiv_2205_11294.tau_mul_sampleLocalForms_trapezoidal_eq_integral`,
  `Papers.arxiv_2205_11294.isLocalSpectralEigenpair_scale_weights_iff`,
  `Papers.arxiv_2205_11294.exists_counterexample_unscaled_trapezoidal_lag`: sample sources,
  repaired $\tau$-scaled trapezoidal quadrature, weight-scaling invariance, and counterexample.

## Source correspondence

- `CEM_Multicontinuum_Richards_Eqs.tex` (`arXiv:2205.11294v1`):
  - Section 4.2 (, `\eqref{lbi}`, `\eqref{eq:spectral_prob}`--`\eqref{normalize}`,
    `\eqref{biAS}`, `\eqref{seconds}`, `\eqref{lag}`, lines 879--976): sample-weighted bilinear
    forms, local generalized spectral eigenproblem, steady/trapezoidal sample sources, and
    time-step scaling.

## Formalization notes

- `Papers/arxiv_2205_11294/README.md` (`## Formalization Notes`): missing time-step factor
  $\tau = T/S$ in `\eqref{lag}`, repaired in `tau_mul_sum_trapezoidal_eq_integral` and witnessed
  by `exists_counterexample_unscaled_trapezoidal_lag`.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_11294

open Bornology MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

private def weightedSumBilinear {ι X Y : Type*} [Fintype ι] [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (w : ι → ℝ) (F : ι → X →L[ℝ] Y →L[ℝ] ℝ) : X →L[ℝ] Y →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun p ↦
        { toFun := fun v ↦ ∑ b : ι, w b * F b p v
          map_add' := fun v₁ v₂ ↦ (Finset.sum_congr rfl fun b _ ↦ by
            rw [map_add, mul_add]).trans Finset.sum_add_distrib
          map_smul' := fun c v ↦ (Finset.sum_congr rfl fun b _ ↦ by
            simp only [map_smul, smul_eq_mul, RingHom.id_apply, mul_left_comm]).trans
            (Finset.mul_sum _ _ _).symm }
      map_add' := fun p₁ p₂ ↦ LinearMap.ext fun v ↦ (Finset.sum_congr rfl fun b _ ↦ by
        rw [(F b).map_add₂, mul_add]).trans Finset.sum_add_distrib
      map_smul' := fun c p ↦ LinearMap.ext fun v ↦ (Finset.sum_congr rfl fun b _ ↦ by
        simp only [(F b).map_smul₂, smul_eq_mul, RingHom.id_apply, mul_left_comm]).trans
        (Finset.mul_sum _ _ _).symm }
    (∑ b : ι, |w b| * ‖F b‖) fun p v ↦ (norm_sum_le Finset.univ _).trans <| by
      rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_le_sum fun b _ ↦ ?_
      rw [norm_mul, Real.norm_eq_abs, mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_assoc ‖F b‖ ‖p‖ ‖v‖ ▸ (F b).le_opNorm₂ p v)
        (abs_nonneg _)

@[simp]
private theorem weightedSumBilinear_apply {ι X Y : Type*} [Fintype ι] [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (w : ι → ℝ) (F : ι → X →L[ℝ] Y →L[ℝ] ℝ) (p : X) (v : Y) :
    weightedSumBilinear w F p v = ∑ b : ι, w b * F b p v := rfl

/-! ### 4. Sample-Weighted Forms and Finite-Dimensional Local Spectral Basis -/

section SampleFormsAndSpectralBasis

variable {d N B : ℕ} {a b : Fin d → ℝ}
variable {κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {κ_min κ_max : ℝ}
variable {Q : Fin N → Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ} {β_min β_max : ℝ}

private theorem localCoupledWeightForm_eq_l2 (hκ : IsConductivityFamily κ κ_min κ_max)
    (G : CartesianBoxGrid d a b) (j : G.CellIndex)
    (u p v : LocalContinuumSpace N (G.cellBox j)) :
    localCoupledWeightForm hκ G j u p v =
      localCoupledWeightL2Form hκ G j u
        (localMultiContinuumValueL p) (localMultiContinuumValueL v) := by
  rw [localCoupledWeightForm_apply, localCoupledWeightL2Form_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [localSpectralWeightForm_apply, localMultiContinuumValueL_apply,
    localMultiContinuumValueL_apply]

/-- Local sample-weighted energy form $A_Q^{(j)}(\mathbf{p}, \mathbf{v})$ (`\eqref{lbi}`). -/
def sampleLocalEnergyForm (hκ : IsConductivityFamily κ κ_min κ_max)
    (hQ : IsExchangeFamily Q β_min β_max) (G : CartesianBoxGrid d a b) (j : G.CellIndex)
    (samples : Fin B → MultiContinuumSpace N (FiniteElement.openBox a b)) (weights : Fin B → ℝ) :
    LocalContinuumSpace N (G.cellBox j) →L[ℝ] LocalContinuumSpace N (G.cellBox j) →L[ℝ] ℝ :=
  weightedSumBilinear weights fun s ↦
    localCoupledForm hκ hQ G j (restrictMultiContinuumL (G.cellBox_le_openBox j) (samples s))

/-- Evaluation of `sampleLocalEnergyForm`. -/
@[simp, grind =]
theorem sampleLocalEnergyForm_apply (hκ : IsConductivityFamily κ κ_min κ_max)
    (hQ : IsExchangeFamily Q β_min β_max) (G : CartesianBoxGrid d a b) (j : G.CellIndex)
    (samples : Fin B → MultiContinuumSpace N (FiniteElement.openBox a b)) (weights : Fin B → ℝ)
    (p v : LocalContinuumSpace N (G.cellBox j)) :
    sampleLocalEnergyForm hκ hQ G j samples weights p v = ∑ s : Fin B, weights s *
      localCoupledForm hκ hQ G j
        (restrictMultiContinuumL (G.cellBox_le_openBox j) (samples s)) p v := by
  delta sampleLocalEnergyForm; simp

/-- Local sample-weighted mass form $R^{(j)}$ on `MultiContinuumL2 N (G.cellBox j)`
(`\eqref{lbi}`). -/
def sampleLocalMassForm (hκ : IsConductivityFamily κ κ_min κ_max)
    (G : CartesianBoxGrid d a b) (j : G.CellIndex)
    (samples : Fin B → MultiContinuumSpace N (FiniteElement.openBox a b)) (weights : Fin B → ℝ) :
    MultiContinuumL2 N (G.cellBox j) →L[ℝ] MultiContinuumL2 N (G.cellBox j) →L[ℝ] ℝ :=
  weightedSumBilinear weights fun s ↦
    localCoupledWeightL2Form hκ G j (restrictMultiContinuumL (G.cellBox_le_openBox j) (samples s))

/-- Evaluation of `sampleLocalMassForm`. -/
@[simp, grind =]
theorem sampleLocalMassForm_apply (hκ : IsConductivityFamily κ κ_min κ_max)
    (G : CartesianBoxGrid d a b) (j : G.CellIndex)
    (samples : Fin B → MultiContinuumSpace N (FiniteElement.openBox a b)) (weights : Fin B → ℝ)
    (p v : MultiContinuumL2 N (G.cellBox j)) :
    sampleLocalMassForm hκ G j samples weights p v = ∑ s : Fin B, weights s *
      localCoupledWeightL2Form hκ G j
        (restrictMultiContinuumL (G.cellBox_le_openBox j) (samples s)) p v := by
  delta sampleLocalMassForm; simp

/-- Pullback of `sampleLocalMassForm` along `localMultiContinuumValueL` to $\mathbf{V}(K_j)$. -/
def sampleLocalMassH1Form (hκ : IsConductivityFamily κ κ_min κ_max)
    (G : CartesianBoxGrid d a b) (j : G.CellIndex)
    (samples : Fin B → MultiContinuumSpace N (FiniteElement.openBox a b)) (weights : Fin B → ℝ) :
    LocalContinuumSpace N (G.cellBox j) →L[ℝ] LocalContinuumSpace N (G.cellBox j) →L[ℝ] ℝ :=
  (sampleLocalMassForm hκ G j samples weights).bilinearComp
    localMultiContinuumValueL localMultiContinuumValueL

/-- Evaluation of `sampleLocalMassH1Form`. -/
@[simp, grind =]
theorem sampleLocalMassH1Form_apply (hκ : IsConductivityFamily κ κ_min κ_max)
    (G : CartesianBoxGrid d a b) (j : G.CellIndex)
    (samples : Fin B → MultiContinuumSpace N (FiniteElement.openBox a b)) (weights : Fin B → ℝ)
    (p v : LocalContinuumSpace N (G.cellBox j)) :
    sampleLocalMassH1Form hκ G j samples weights p v = ∑ s : Fin B, weights s *
      localCoupledWeightForm hκ G j
        (restrictMultiContinuumL (G.cellBox_le_openBox j) (samples s)) p v := by
  delta sampleLocalMassH1Form
  rw [ContinuousLinearMap.bilinearComp_apply, sampleLocalMassForm_apply]
  refine Finset.sum_congr rfl fun s _ ↦ congrArg (weights s * ·) ?_
  exact (localCoupledWeightForm_eq_l2 hκ G j _ p v).symm

/-- Global sample-weighted energy form $A_Q$ on `MultiContinuumSpace N (FiniteElement.openBox a b)`
(`\eqref{biAS}`). -/
def sampleGlobalEnergyForm (hκ : IsConductivityFamily κ κ_min κ_max)
    (hQ : IsExchangeFamily Q β_min β_max)
    (samples : Fin B → MultiContinuumSpace N (FiniteElement.openBox a b)) (weights : Fin B → ℝ) :
    MultiContinuumSpace N (FiniteElement.openBox a b) →L[ℝ]
      MultiContinuumSpace N (FiniteElement.openBox a b) →L[ℝ] ℝ :=
  weightedSumBilinear weights fun s ↦
    coupledRichardsForm hκ hQ (FiniteElement.openBox a b) (samples s)

/-- Evaluation of `sampleGlobalEnergyForm`. -/
@[simp, grind =]
theorem sampleGlobalEnergyForm_apply (hκ : IsConductivityFamily κ κ_min κ_max)
    (hQ : IsExchangeFamily Q β_min β_max)
    (samples : Fin B → MultiContinuumSpace N (FiniteElement.openBox a b)) (weights : Fin B → ℝ)
    (p v : MultiContinuumSpace N (FiniteElement.openBox a b)) :
    sampleGlobalEnergyForm hκ hQ samples weights p v = ∑ s : Fin B, weights s *
      coupledRichardsForm hκ hQ (FiniteElement.openBox a b) (samples s) p v := by
  delta sampleGlobalEnergyForm; simp

/-- Global sample-weighted mass form $R$ on `MultiContinuumL2 N (FiniteElement.openBox a b)`
(`\eqref{biAS}`). -/
def sampleGlobalMassForm (hκ : IsConductivityFamily κ κ_min κ_max)
    (G : CartesianBoxGrid d a b)
    (samples : Fin B → MultiContinuumSpace N (FiniteElement.openBox a b)) (weights : Fin B → ℝ) :
    MultiContinuumL2 N (FiniteElement.openBox a b) →L[ℝ]
      MultiContinuumL2 N (FiniteElement.openBox a b) →L[ℝ] ℝ :=
  weightedSumBilinear weights fun s ↦ globalCoupledWeightL2Form hκ G (samples s)

/-- Evaluation of `sampleGlobalMassForm`. -/
@[simp, grind =]
theorem sampleGlobalMassForm_apply (hκ : IsConductivityFamily κ κ_min κ_max)
    (G : CartesianBoxGrid d a b)
    (samples : Fin B → MultiContinuumSpace N (FiniteElement.openBox a b)) (weights : Fin B → ℝ)
    (p v : MultiContinuumL2 N (FiniteElement.openBox a b)) :
    sampleGlobalMassForm hκ G samples weights p v =
      ∑ s : Fin B, weights s * globalCoupledWeightL2Form hκ G (samples s) p v := by
  delta sampleGlobalMassForm; simp

/-- Coarse-grid partition additivity $A_Q = \sum_{j=1}^{N_c} A_Q^{(j)}$ (`\eqref{biAS}`). -/
theorem sampleGlobalEnergyForm_eq_sum_local (hκ : IsConductivityFamily κ κ_min κ_max)
    (hQ : IsExchangeFamily Q β_min β_max) (G : CartesianBoxGrid d a b)
    (samples : Fin B → MultiContinuumSpace N (FiniteElement.openBox a b)) (weights : Fin B → ℝ)
    (p v : MultiContinuumSpace N (FiniteElement.openBox a b)) :
    sampleGlobalEnergyForm hκ hQ samples weights p v = ∑ j : G.CellIndex,
      sampleLocalEnergyForm hκ hQ G j samples weights
        (restrictMultiContinuumL (G.cellBox_le_openBox j) p)
        (restrictMultiContinuumL (G.cellBox_le_openBox j) v) := by
  simp only [sampleGlobalEnergyForm_apply, sampleLocalEnergyForm_apply,
    ← sum_localCoupledForm_restrict_eq_coupledRichardsForm hκ hQ G _ p v, Finset.mul_sum]
  exact Finset.sum_comm

/-- Coarse-grid partition additivity $R = \sum_{j=1}^{N_c} R^{(j)}$ (`\eqref{biAS}`). -/
theorem sampleGlobalMassForm_eq_sum_local (hκ : IsConductivityFamily κ κ_min κ_max)
    (G : CartesianBoxGrid d a b)
    (samples : Fin B → MultiContinuumSpace N (FiniteElement.openBox a b)) (weights : Fin B → ℝ)
    (p v : MultiContinuumL2 N (FiniteElement.openBox a b)) :
    sampleGlobalMassForm hκ G samples weights p v = ∑ j : G.CellIndex,
      sampleLocalMassForm hκ G j samples weights
        (restrictMultiContinuumL2L (G.cellBox_le_openBox j) p)
        (restrictMultiContinuumL2L (G.cellBox_le_openBox j) v) := by
  simp only [sampleGlobalMassForm_apply, sampleLocalMassForm_apply,
    ← sum_localCoupledWeightL2Form_restrict_eq_globalCoupledWeightL2Form hκ G _ p v,
    Finset.mul_sum]
  exact Finset.sum_comm

/-- Symmetry of `sampleLocalMassForm`. -/
theorem sampleLocalMassForm_symm (hκ : IsConductivityFamily κ κ_min κ_max)
    (G : CartesianBoxGrid d a b) (j : G.CellIndex)
    (samples : Fin B → MultiContinuumSpace N (FiniteElement.openBox a b)) (weights : Fin B → ℝ)
    (p v : MultiContinuumL2 N (G.cellBox j)) :
    sampleLocalMassForm hκ G j samples weights p v =
      sampleLocalMassForm hκ G j samples weights v p := by
  simp only [sampleLocalMassForm_apply]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [localCoupledWeightL2Form_symm]

/-- Symmetry of `sampleGlobalMassForm`. -/
theorem sampleGlobalMassForm_symm (hκ : IsConductivityFamily κ κ_min κ_max)
    (G : CartesianBoxGrid d a b)
    (samples : Fin B → MultiContinuumSpace N (FiniteElement.openBox a b)) (weights : Fin B → ℝ)
    (p v : MultiContinuumL2 N (FiniteElement.openBox a b)) :
    sampleGlobalMassForm hκ G samples weights p v =
      sampleGlobalMassForm hκ G samples weights v p := by
  simp only [sampleGlobalMassForm_apply]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [globalCoupledWeightL2Form_symm]

/-- Strict coercivity of `sampleLocalMassForm` on $[L^2(K_j)]^N$ ($d > 0$, $B > 0$). -/
theorem isCoercive_sampleLocalMassForm (hd : 0 < d) (hB : 0 < B)
    (hκ : IsConductivityFamily κ κ_min κ_max) (G : CartesianBoxGrid d a b) (j : G.CellIndex)
    (samples : Fin B → MultiContinuumSpace N (FiniteElement.openBox a b))
    {weights : Fin B → ℝ} (hw : ∀ s, 0 < weights s) :
    IsCoercive (sampleLocalMassForm hκ G j samples weights) := by
  have hw_pos : 0 < ∑ s : Fin B, weights s :=
    Finset.sum_pos (fun s _ ↦ hw s) ⟨⟨0, hB⟩, Finset.mem_univ _⟩
  refine ⟨(∑ s : Fin B, weights s) * (κ_min * coarseGradLowerBound G),
    mul_pos hw_pos (mul_pos hκ.pos (coarseGradLowerBound_pos hd G)), fun v ↦ ?_⟩
  rw [show (∑ s : Fin B, weights s) * (κ_min * coarseGradLowerBound G) * ‖v‖ * ‖v‖ =
    ∑ s : Fin B, weights s * (κ_min * coarseGradLowerBound G * ‖v‖ ^ 2) by
      rw [← Finset.sum_mul]; ring, sampleLocalMassForm_apply]
  exact Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
    (localCoupledWeightL2Form_self_ge hd hκ G j _ v) (hw s).le

/-- Strict coercivity of `sampleGlobalMassForm` on $[L^2(\Omega)]^N$ ($d > 0$, $B > 0$). -/
theorem isCoercive_sampleGlobalMassForm (hd : 0 < d) (hB : 0 < B)
    (hκ : IsConductivityFamily κ κ_min κ_max) (G : CartesianBoxGrid d a b)
    (samples : Fin B → MultiContinuumSpace N (FiniteElement.openBox a b))
    {weights : Fin B → ℝ} (hw : ∀ s, 0 < weights s) :
    IsCoercive (sampleGlobalMassForm hκ G samples weights) := by
  have hw_pos : 0 < ∑ s : Fin B, weights s :=
    Finset.sum_pos (fun s _ ↦ hw s) ⟨⟨0, hB⟩, Finset.mem_univ _⟩
  refine ⟨(∑ s : Fin B, weights s) * (κ_min * coarseGradLowerBound G),
    mul_pos hw_pos (mul_pos hκ.pos (coarseGradLowerBound_pos hd G)), fun v ↦ ?_⟩
  rw [show (∑ s : Fin B, weights s) * (κ_min * coarseGradLowerBound G) * ‖v‖ * ‖v‖ =
    ∑ s : Fin B, weights s * (κ_min * coarseGradLowerBound G * ‖v‖ ^ 2) by
      rw [← Finset.sum_mul]; ring, sampleGlobalMassForm_apply]
  exact Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
    (globalCoupledWeightL2Form_self_ge hd hκ G (samples s) v) (hw s).le

/-- Symmetry of `sampleLocalEnergyForm` under `IsSymmetricExchange Q`. -/
theorem sampleLocalEnergyForm_symm (hκ : IsConductivityFamily κ κ_min κ_max)
    (hQ : IsExchangeFamily Q β_min β_max) (hQ_symm : IsSymmetricExchange Q)
    (G : CartesianBoxGrid d a b) (j : G.CellIndex)
    (samples : Fin B → MultiContinuumSpace N (FiniteElement.openBox a b)) (weights : Fin B → ℝ)
    (p v : LocalContinuumSpace N (G.cellBox j)) :
    sampleLocalEnergyForm hκ hQ G j samples weights p v =
      sampleLocalEnergyForm hκ hQ G j samples weights v p := by
  simp only [sampleLocalEnergyForm_apply]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [localCoupledForm_symm hκ hQ hQ_symm]

/-- Symmetry of `sampleGlobalEnergyForm` under `IsSymmetricExchange Q`. -/
theorem sampleGlobalEnergyForm_symm (hκ : IsConductivityFamily κ κ_min κ_max)
    (hQ : IsExchangeFamily Q β_min β_max) (hQ_symm : IsSymmetricExchange Q)
    (samples : Fin B → MultiContinuumSpace N (FiniteElement.openBox a b)) (weights : Fin B → ℝ)
    (p v : MultiContinuumSpace N (FiniteElement.openBox a b)) :
    sampleGlobalEnergyForm hκ hQ samples weights p v =
      sampleGlobalEnergyForm hκ hQ samples weights v p := by
  simp only [sampleGlobalEnergyForm_apply]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [coupledRichardsForm_symm hκ hQ hQ_symm]

/-- Strict coercivity of `sampleGlobalEnergyForm` under `IsSymmetricExchange Q` ($d > 0$, $B > 0$).
-/
theorem isCoercive_sampleGlobalEnergyForm (hd : 0 < d) (hB : 0 < B)
    (hκ : IsConductivityFamily κ κ_min κ_max) (hQ : IsExchangeFamily Q β_min β_max)
    (hQ_symm : IsSymmetricExchange Q) (hab : ∀ r : Fin d, a r ≤ b r)
    (samples : Fin B → MultiContinuumSpace N (FiniteElement.openBox a b))
    {weights : Fin B → ℝ} (hw : ∀ s, 0 < weights s) :
    IsCoercive (sampleGlobalEnergyForm hκ hQ samples weights) := by
  let r0 : Fin d := ⟨0, hd⟩
  have hw_pos : 0 < ∑ s : Fin B, weights s :=
    Finset.sum_pos (fun s _ ↦ hw s) ⟨⟨0, hB⟩, Finset.mem_univ _⟩
  have hden : 0 < (b r0 - a r0) ^ 2 + 1 := by positivity
  have hslab : ∀ x ∈ (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin d))),
      x r0 ∈ Icc (a r0) (b r0) := fun x hx ↦ by
    have h := (FiniteElement.mem_openBox_iff.mp hx) r0; exact ⟨h.1.le, h.2.le⟩
  refine ⟨(∑ s : Fin B, weights s) * (κ_min / ((b r0 - a r0) ^ 2 + 1)),
    mul_pos hw_pos (div_pos hκ.pos hden), fun p ↦ ?_⟩
  rw [show (∑ s : Fin B, weights s) * (κ_min / ((b r0 - a r0) ^ 2 + 1)) * ‖p‖ * ‖p‖ =
    ∑ s : Fin B, weights s * (κ_min / ((b r0 - a r0) ^ 2 + 1) * ‖p‖ * ‖p‖) by
      rw [← Finset.sum_mul]; ring, sampleGlobalEnergyForm_apply]
  refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left ?_ (hw s).le
  have hpoinc := norm_multiContinuumValueL_sq_le_of_subset_slab (hab r0) hslab p
  refine (?_ : κ_min / ((b r0 - a r0) ^ 2 + 1) * ‖p‖ * ‖p‖ ≤ _).trans
    (coupledRichardsForm_self_ge_gradNormSq hκ hQ hQ_symm
      (FiniteElement.openBox a b) (samples s) p)
  rw [show κ_min / ((b r0 - a r0) ^ 2 + 1) * ‖p‖ * ‖p‖ =
    (κ_min * ‖p‖ ^ 2) / ((b r0 - a r0) ^ 2 + 1) by ring,
    div_le_iff₀ hden, norm_multiContinuumSpace_sq p]
  nlinarith [hκ.pos, hpoinc]

/-- Local generalized spectral eigenpair predicate (`\eqref{eq:spectral_prob}`--`\eqref{normalize}`)
on a local space `S_j ≤ LocalContinuumSpace N (G.cellBox j)`. -/
def IsLocalSpectralEigenpair (hκ : IsConductivityFamily κ κ_min κ_max)
    (hQ : IsExchangeFamily Q β_min β_max) (G : CartesianBoxGrid d a b) (j : G.CellIndex)
    (samples : Fin B → MultiContinuumSpace N (FiniteElement.openBox a b)) (weights : Fin B → ℝ)
    (S_j : Submodule ℝ (LocalContinuumSpace N (G.cellBox j)))
    (μ : ℝ) (φ : LocalContinuumSpace N (G.cellBox j)) : Prop :=
  φ ∈ S_j ∧ sampleLocalMassH1Form hκ G j samples weights φ φ = 1 ∧
    ∀ v ∈ S_j, sampleLocalEnergyForm hκ hQ G j samples weights φ v =
      μ * sampleLocalMassH1Form hκ G j samples weights φ v

/-- Unfolding characterization of `IsLocalSpectralEigenpair`. -/
@[simp, grind =]
theorem isLocalSpectralEigenpair_iff (hκ : IsConductivityFamily κ κ_min κ_max)
    (hQ : IsExchangeFamily Q β_min β_max) (G : CartesianBoxGrid d a b) (j : G.CellIndex)
    (samples : Fin B → MultiContinuumSpace N (FiniteElement.openBox a b)) (weights : Fin B → ℝ)
    (S_j : Submodule ℝ (LocalContinuumSpace N (G.cellBox j)))
    (μ : ℝ) (φ : LocalContinuumSpace N (G.cellBox j)) :
    IsLocalSpectralEigenpair hκ hQ G j samples weights S_j μ φ ↔
      φ ∈ S_j ∧ sampleLocalMassH1Form hκ G j samples weights φ φ = 1 ∧
        ∀ v ∈ S_j, sampleLocalEnergyForm hκ hQ G j samples weights φ v =
          μ * sampleLocalMassH1Form hκ G j samples weights φ v := Iff.rfl

private theorem exists_generalized_eigenbasis {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (A R : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hA_symm : ∀ x y, A x y = A y x) (hA_nonneg : ∀ x, 0 ≤ A x x)
    (hR_symm : ∀ x y, R x y = R y x) (hR_pos : ∀ x, x ≠ 0 → 0 < R x x) :
    ∃ (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V) (eigval : Fin (Module.finrank ℝ V) → ℝ),
      Monotone eigval ∧ (∀ k, 0 ≤ eigval k) ∧
      (∀ k l, R (b k) (b l) = if k = l then 1 else 0) ∧
      (∀ k v, A (b k) v = eigval k * R (b k) v) := by
  let core : InnerProductSpace.Core ℝ V :=
    { inner := fun x y ↦ R x y
      conj_inner_symm := fun x y ↦ by simp [hR_symm]
      re_inner_nonneg := fun x ↦ by
        by_cases hx : x = 0
        · subst hx; simp
        · exact (hR_pos x hx).le
      definite := fun x hx ↦ by by_contra hne; linarith [hR_pos x hne]
      add_left := fun x y z ↦ by simp
      smul_left := fun x y r ↦ by simp }
  let _ : NormedAddCommGroup V := @InnerProductSpace.Core.toNormedAddCommGroup ℝ V _ _ _ core
  let _ : InnerProductSpace ℝ V := InnerProductSpace.ofCore core.toCore
  obtain ⟨T, hT_inner⟩ : ∃ T : V →ₗ[ℝ] V, ∀ x y, ⟪T x, y⟫_ℝ = A x y :=
    ⟨{ toFun := fun x ↦
         (InnerProductSpace.toDual ℝ V).symm (LinearMap.toContinuousLinearMap (A x))
       map_add' := fun x₁ x₂ ↦ by simp [map_add]
       map_smul' := fun c x ↦ by simp [map_smul] },
     fun _ _ ↦ InnerProductSpace.toDual_symm_apply⟩
  have hT_symm : T.IsSymmetric := fun x y ↦ by rw [hT_inner, real_inner_comm, hT_inner, hA_symm]
  let eb := hT_symm.eigenvectorBasis rfl
  let eigval : Fin (Module.finrank ℝ V) → ℝ := fun k ↦ hT_symm.eigenvalues rfl k.rev
  let b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V := eb.toBasis.reindex Fin.revPerm
  have hb (k) : b k = eb k.rev := by simp [b, Fin.revPerm]
  have hinner (x y : V) : ⟪x, y⟫_ℝ = R x y := rfl
  have hortho (k l) : R (b k) (b l) = if k = l then 1 else 0 := by
    have h := (orthonormal_iff_ite.mp eb.orthonormal) k.rev l.rev
    rw [hinner] at h; simp only [Fin.rev_inj] at h; rwa [hb, hb]
  have heig (k v) : A (b k) v = eigval k * R (b k) v := by
    have h := congrArg (fun z ↦ ⟪z, v⟫_ℝ) (hT_symm.apply_eigenvectorBasis rfl k.rev)
    rw [hT_inner, real_inner_smul_left, hinner] at h
    simpa [hb, eb, eigval] using h
  refine ⟨b, eigval, fun k l hkl ↦ hT_symm.eigenvalues_antitone rfl (Fin.rev_le_rev.mpr hkl),
    fun k ↦ ?_, hortho, heig⟩
  have h1 := heig k (b k); have h2 : R (b k) (b k) = 1 := by simpa using hortho k k
  linarith [hA_nonneg (b k), show A (b k) (b k) = eigval k by rw [h1, h2, mul_one]]

private def restrictBilinToSub {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (S : Submodule ℝ V) (F : V →L[ℝ] V →L[ℝ] ℝ) : S →ₗ[ℝ] S →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y ↦ F x.1 y.1) (fun x₁ x₂ y ↦ F.map_add₂ x₁.1 x₂.1 y.1)
    (fun c x y ↦ F.map_smul₂ c x.1 y.1) (fun x y₁ y₂ ↦ map_add (F x.1) y₁.1 y₂.1)
    (fun c x y ↦ map_smul (F x.1) c y.1)

@[simp]
private theorem restrictBilinToSub_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (S : Submodule ℝ V) (F : V →L[ℝ] V →L[ℝ] ℝ) (x y : S) :
    restrictBilinToSub S F x y = F x.1 y.1 := rfl

private theorem sampleLocalMassH1Form_eq_l2 (hκ : IsConductivityFamily κ κ_min κ_max)
    (G : CartesianBoxGrid d a b) (j : G.CellIndex)
    (samples : Fin B → MultiContinuumSpace N (FiniteElement.openBox a b)) (weights : Fin B → ℝ)
    (u v : LocalContinuumSpace N (G.cellBox j)) :
    sampleLocalMassH1Form hκ G j samples weights u v =
      sampleLocalMassForm hκ G j samples weights
        (localMultiContinuumValueL u) (localMultiContinuumValueL v) := by
  refine (sampleLocalMassH1Form_apply hκ G j samples weights u v).trans ?_
  refine (Finset.sum_congr rfl fun s _ ↦ congrArg (weights s * ·)
    (localCoupledWeightForm_eq_l2 hκ G j _ u v)).trans ?_
  exact (sampleLocalMassForm_apply hκ G j samples weights
    (localMultiContinuumValueL u) (localMultiContinuumValueL v)).symm

private theorem sampleLocalMassH1Form_symm (hκ : IsConductivityFamily κ κ_min κ_max)
    (G : CartesianBoxGrid d a b) (j : G.CellIndex)
    (samples : Fin B → MultiContinuumSpace N (FiniteElement.openBox a b)) (weights : Fin B → ℝ)
    (u v : LocalContinuumSpace N (G.cellBox j)) :
    sampleLocalMassH1Form hκ G j samples weights u v =
      sampleLocalMassH1Form hκ G j samples weights v u :=
  (sampleLocalMassH1Form_eq_l2 hκ G j samples weights u v).trans
    ((sampleLocalMassForm_symm hκ G j samples weights _ _).trans
      (sampleLocalMassH1Form_eq_l2 hκ G j samples weights v u).symm)

private theorem sampleLocalEnergyForm_nonneg (hκ : IsConductivityFamily κ κ_min κ_max)
    (hQ : IsExchangeFamily Q β_min β_max) (hQ_symm : IsSymmetricExchange Q)
    (G : CartesianBoxGrid d a b) (j : G.CellIndex)
    (samples : Fin B → MultiContinuumSpace N (FiniteElement.openBox a b))
    {weights : Fin B → ℝ} (hw : ∀ s, 0 < weights s)
    (u : LocalContinuumSpace N (G.cellBox j)) :
    0 ≤ sampleLocalEnergyForm hκ hQ G j samples weights u u := by
  refine (Finset.sum_nonneg fun s _ ↦ mul_nonneg (hw s).le
    ((mul_nonneg hκ.pos.le (localContinuumGradNormSq_nonneg u)).trans
      (localCoupledForm_self_ge_gradNormSq hκ hQ hQ_symm G j _ u))).trans_eq
    (sampleLocalEnergyForm_apply hκ hQ G j samples weights u u).symm

private theorem sampleLocalMassH1Form_pos (hκ : IsConductivityFamily κ κ_min κ_max)
    (G : CartesianBoxGrid d a b) (j : G.CellIndex)
    (samples : Fin B → MultiContinuumSpace N (FiniteElement.openBox a b)) (weights : Fin B → ℝ)
    {cR : ℝ} (hcR_pos : 0 < cR)
    (hcR : ∀ v : MultiContinuumL2 N (G.cellBox j),
      cR * ‖v‖ * ‖v‖ ≤ sampleLocalMassForm hκ G j samples weights v v)
    {u : LocalContinuumSpace N (G.cellBox j)} (hu : u ≠ 0) :
    0 < sampleLocalMassH1Form hκ G j samples weights u u := by
  have hne : localMultiContinuumValueL u ≠ 0 := fun h0 ↦
    hu (localMultiContinuumValueL_injective (h0.trans (map_zero _).symm))
  exact ((mul_pos (mul_pos hcR_pos (norm_pos_iff.mpr hne)) (norm_pos_iff.mpr hne)).trans_le
    (hcR (localMultiContinuumValueL u))).trans_eq
    (sampleLocalMassH1Form_eq_l2 hκ G j samples weights u u).symm

private theorem exists_localSpectralBasis_aux {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A R : V →L[ℝ] V →L[ℝ] ℝ)
    (hA_symm : ∀ x y, A x y = A y x) (hA_nn : ∀ x, 0 ≤ A x x)
    (hR_symm : ∀ x y, R x y = R y x) (hR_pos : ∀ x, x ≠ 0 → 0 < R x x)
    (S : Submodule ℝ V) [FiniteDimensional ℝ S] :
    ∃ (b : Module.Basis (Fin (Module.finrank ℝ S)) ℝ S)
      (eigval : Fin (Module.finrank ℝ S) → ℝ),
      Monotone eigval ∧ (∀ k, 0 ≤ eigval k) ∧
      (∀ k l, R (b k).1 (b l).1 = if k = l then 1 else 0) ∧
      (∀ k, (b k).1 ∈ S ∧ R (b k).1 (b k).1 = 1 ∧
        ∀ v ∈ S, A (b k).1 v = eigval k * R (b k).1 v) := by
  refine Exists.elim (exists_generalized_eigenbasis (V := ↥S)
      (restrictBilinToSub S A) (restrictBilinToSub S R)
      (fun x y ↦ hA_symm x.1 y.1) (fun x ↦ hA_nn x.1)
      (fun x y ↦ hR_symm x.1 y.1) (fun x hx ↦ hR_pos x.1 (Subtype.coe_ne_coe.mpr hx)))
    fun b hb ↦ Exists.elim hb fun eigval ⟨hmono, hnn, hortho, heig⟩ ↦ ?_
  have hortho' (k l : Fin (Module.finrank ℝ ↥S)) :
      R (b k).1 (b l).1 = if k = l then 1 else 0 :=
    (restrictBilinToSub_apply S R (b k) (b l)).symm.trans (hortho k l)
  refine ⟨b, eigval, hmono, hnn, hortho', fun k ↦ ⟨(b k).2,
    (hortho' k k).trans (ite_eq_left_iff.mpr fun h ↦ absurd rfl h), fun v hv ↦ ?_⟩⟩
  exact (restrictBilinToSub_apply S A (b k) ⟨v, hv⟩).symm.trans
    ((heig k ⟨v, hv⟩).trans (congrArg (eigval k * ·)
      (restrictBilinToSub_apply S R (b k) ⟨v, hv⟩)))

/-- Finite-dimensional local spectral theorem: on any finite-dimensional subspace `S_j ≤ V(K_j)`,
there exists an $R^{(j)}$-orthonormal basis of `S_j` consisting of generalized eigenfunctions with
nondecreasing nonnegative eigenvalues (`\eqref{eq:spectral_prob}`--`\eqref{normalize}`). -/
theorem exists_localSpectralBasis (hd : 0 < d) (hB : 0 < B)
    (hκ : IsConductivityFamily κ κ_min κ_max) (hQ : IsExchangeFamily Q β_min β_max)
    (hQ_symm : IsSymmetricExchange Q) (G : CartesianBoxGrid d a b) (j : G.CellIndex)
    (samples : Fin B → MultiContinuumSpace N (FiniteElement.openBox a b))
    {weights : Fin B → ℝ} (hw : ∀ s, 0 < weights s)
    (S_j : Submodule ℝ (LocalContinuumSpace N (G.cellBox j))) [FiniteDimensional ℝ S_j] :
    ∃ (b : Module.Basis (Fin (Module.finrank ℝ S_j)) ℝ S_j)
      (eigval : Fin (Module.finrank ℝ S_j) → ℝ),
      Monotone eigval ∧ (∀ k, 0 ≤ eigval k) ∧
      (∀ k l, sampleLocalMassH1Form hκ G j samples weights (b k).1 (b l).1 =
        if k = l then 1 else 0) ∧
      (∀ k, IsLocalSpectralEigenpair hκ hQ G j samples weights S_j (eigval k) (b k).1) := by
  have hco := isCoercive_sampleLocalMassForm hd hB hκ G j samples hw
  rcases hco with ⟨cR, hcR_pos, hcR⟩
  exact exists_localSpectralBasis_aux
    (sampleLocalEnergyForm hκ hQ G j samples weights)
    (sampleLocalMassH1Form hκ G j samples weights)
    (sampleLocalEnergyForm_symm hκ hQ hQ_symm G j samples weights)
    (sampleLocalEnergyForm_nonneg hκ hQ hQ_symm G j samples hw)
    (sampleLocalMassH1Form_symm hκ G j samples weights)
    (fun _ hx ↦ sampleLocalMassH1Form_pos hκ G j samples weights hcR_pos hcR hx)
    S_j

end SampleFormsAndSpectralBasis

/-! ### 5. Sample Sources, Trapezoidal Quadrature Repair, and Counterexample -/

section SampleQuadratureAndCounterexample

/-- Unit weight `w_1 = 1` for the single-realization steady-state sample source. -/
def steadySampleWeight : Fin 1 → ℝ := fun _ ↦ 1

/-- Definitional unfolding of `steadySampleWeight`. -/
theorem steadySampleWeight_def : steadySampleWeight = fun _ ↦ 1 := by rfl

/-- Evaluation of `steadySampleWeight` and positivity. -/
@[simp, grind =]
theorem steadySampleWeight_apply (b : Fin 1) : steadySampleWeight b = 1 := by rfl

/-- Strict positivity of `steadySampleWeight`. -/
theorem steadySampleWeight_pos (b : Fin 1) : 0 < steadySampleWeight b := by simp

/-- Composite trapezoidal weights ($1/2$ at endpoints, $1$ at interior nodes) for $S + 1$ time
samples (`\eqref{seconds}`). -/
def trapezoidalSampleWeight (S : ℕ) (b : Fin (S + 1)) : ℝ :=
  if (b : ℕ) = 0 ∨ (b : ℕ) = S then (1 / 2 : ℝ) else 1

/-- Definitional unfolding of `trapezoidalSampleWeight`. -/
theorem trapezoidalSampleWeight_def (S : ℕ) (b : Fin (S + 1)) :
    trapezoidalSampleWeight S b = if (b : ℕ) = 0 ∨ (b : ℕ) = S then (1 / 2 : ℝ) else 1 := by rfl

/-- Evaluation of `trapezoidalSampleWeight`. -/
@[simp, grind =]
theorem trapezoidalSampleWeight_apply (S : ℕ) (b : Fin (S + 1)) :
    trapezoidalSampleWeight S b = if (b : ℕ) = 0 ∨ (b : ℕ) = S then (1 / 2 : ℝ) else 1 := by rfl

/-- Strict positivity of `trapezoidalSampleWeight`. -/
theorem trapezoidalSampleWeight_pos (S : ℕ) (b : Fin (S + 1)) :
    0 < trapezoidalSampleWeight S b := by
  rw [trapezoidalSampleWeight_apply]; split_ifs <;> norm_num

/-- Total sum $\sum_{b=0}^S w_b = S$ of `trapezoidalSampleWeight` for $S > 0$. -/
theorem sum_trapezoidalSampleWeight {S : ℕ} (hS : 0 < S) :
    ∑ b : Fin (S + 1), trapezoidalSampleWeight S b = (S : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hS.ne'
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  have hmid : ∑ k : Fin m, trapezoidalSampleWeight (m + 1) k.succ.castSucc = ∑ _k : Fin m, 1 :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [trapezoidalSampleWeight_apply]
      refine ite_eq_right_iff.mpr fun h ↦ ?_
      rcases h with h0 | htop
      · simp at h0
      · simp only [Fin.val_castSucc, Fin.val_succ, Nat.add_right_cancel_iff] at htop
        exact absurd htop k.isLt.ne
  rw [hmid]; simp [trapezoidalSampleWeight_apply]; ring

/-- Piecewise linear temporal Lagrange interpolation of `{u_nodes s}_{s=0}^S` on `[0, T]` with
uniform step $\tau = T / S$. -/
def piecewiseLinearTimeInterp {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : ℝ) (S : ℕ) (u_nodes : Fin (S + 1) → E) (t : ℝ) : E :=
  let τ := T / (S : ℝ)
  (∑ b : Fin (S + 1), if t = (b : ℝ) * τ then u_nodes b else 0) +
    ∑ s : Fin S, if t ∈ Ioo ((s : ℝ) * τ) (((s : ℕ) + 1 : ℝ) * τ) then
      (1 - (t - (s : ℝ) * τ) / τ) • u_nodes s.castSucc +
        ((t - (s : ℝ) * τ) / τ) • u_nodes s.succ
    else 0

/-- Definitional unfolding of `piecewiseLinearTimeInterp`. -/
theorem piecewiseLinearTimeInterp_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : ℝ) (S : ℕ) (u_nodes : Fin (S + 1) → E) (t : ℝ) :
    piecewiseLinearTimeInterp T S u_nodes t =
      let τ := T / (S : ℝ)
      (∑ b : Fin (S + 1), if t = (b : ℝ) * τ then u_nodes b else 0) +
        ∑ s : Fin S, if t ∈ Ioo ((s : ℝ) * τ) (((s : ℕ) + 1 : ℝ) * τ) then
          (1 - (t - (s : ℝ) * τ) / τ) • u_nodes s.castSucc +
            ((t - (s : ℝ) * τ) / τ) • u_nodes s.succ
        else 0 := by rfl

/-- Nodal exactness of `piecewiseLinearTimeInterp` at every temporal knot $b \tau$. -/
@[simp, grind =]
theorem piecewiseLinearTimeInterp_node {E : Type*} [AddCommGroup E] [Module ℝ E]
    {T : ℝ} (hT : 0 < T) {S : ℕ} (hS : 0 < S) (u_nodes : Fin (S + 1) → E) (b : Fin (S + 1)) :
    piecewiseLinearTimeInterp T S u_nodes ((b : ℝ) * (T / (S : ℝ))) = u_nodes b := by
  have hτ : 0 < T / (S : ℝ) := div_pos hT (Nat.cast_pos.mpr hS)
  rw [piecewiseLinearTimeInterp_def]; dsimp only
  rw [Finset.sum_eq_single b (fun b' _ hb' ↦ ite_eq_right_iff.mpr fun h ↦ absurd
      (Fin.ext (Nat.cast_injective (mul_right_cancel₀ hτ.ne' h.symm))) hb')
      (fun hb ↦ absurd (Finset.mem_univ b) hb),
    Finset.sum_eq_zero fun s _ ↦ ite_eq_right_iff.mpr fun hs ↦ by
      have h1 : ((s : ℕ) : ℝ) < (b : ℕ) := (mul_lt_mul_iff_left₀ hτ).mp hs.1
      have h2 : ((b : ℕ) : ℝ) < ((s : ℕ) + 1 : ℕ) := by
        simpa [Nat.cast_add, Nat.cast_one] using (mul_lt_mul_iff_left₀ hτ).mp hs.2
      exact absurd (Nat.cast_lt.mp h2) (by have := Nat.cast_lt.mp h1; omega)]
  simp

/-- Exact affine formula for `piecewiseLinearTimeInterp` on each closed cell $[s\tau, (s+1)\tau]$.
-/
theorem piecewiseLinearTimeInterp_eq_on_Icc {E : Type*} [AddCommGroup E] [Module ℝ E]
    {T : ℝ} (hT : 0 < T) {S : ℕ} (hS : 0 < S) (u_nodes : Fin (S + 1) → E)
    (s : Fin S) {t : ℝ}
    (ht : t ∈ Icc ((s : ℝ) * (T / (S : ℝ))) (((s : ℕ) + 1 : ℝ) * (T / (S : ℝ)))) :
    piecewiseLinearTimeInterp T S u_nodes t =
      (1 - (t - (s : ℝ) * (T / (S : ℝ))) / (T / (S : ℝ))) • u_nodes s.castSucc +
        ((t - (s : ℝ) * (T / (S : ℝ))) / (T / (S : ℝ))) • u_nodes s.succ := by
  have hτ : 0 < T / (S : ℝ) := div_pos hT (Nat.cast_pos.mpr hS)
  rcases eq_or_lt_of_le ht.1 with rfl | hgt
  · simpa using piecewiseLinearTimeInterp_node hT hS u_nodes s.castSucc
  · rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · have h1 : (((s : ℕ) + 1 : ℝ) * (T / (S : ℝ)) - (s : ℝ) * (T / (S : ℝ))) /
          (T / (S : ℝ)) = 1 := by
        rw [show ((s : ℕ) + 1 : ℝ) * (T / (S : ℝ)) - (s : ℝ) * (T / (S : ℝ)) =
          T / (S : ℝ) by ring, div_self hτ.ne']
      simpa [Fin.val_succ, Nat.cast_add, Nat.cast_one, h1] using
        piecewiseLinearTimeInterp_node hT hS u_nodes s.succ
    · rw [piecewiseLinearTimeInterp_def]; dsimp only
      rw [Finset.sum_eq_zero fun b _ ↦ ite_eq_right_iff.mpr fun hb ↦ by
          rw [hb] at hgt hlt
          have h1 := Nat.cast_lt.mp ((mul_lt_mul_iff_left₀ hτ).mp hgt)
          have h2 : (b : ℕ) < (s : ℕ) + 1 := Nat.cast_lt.mp (by
            simpa [Nat.cast_add, Nat.cast_one] using (mul_lt_mul_iff_left₀ hτ).mp hlt)
          omega, zero_add, Finset.sum_eq_single s]
      · exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hgt, hlt⟩ h
      · intro s' _ hs'; refine ite_eq_right_iff.mpr fun hs'' ↦ False.elim ?_
        rcases lt_trichotomy s' s with h1 | rfl | h2
        · have hle : ((s' : ℕ) + 1 : ℝ) ≤ (s : ℕ) := by exact_mod_cast Nat.succ_le_of_lt h1
          linarith [mul_le_mul_of_nonneg_right hle hτ.le, hs''.2, hgt]
        · exact hs' rfl
        · have hle : ((s : ℕ) + 1 : ℝ) ≤ (s' : ℕ) := by exact_mod_cast Nat.succ_le_of_lt h2
          linarith [mul_le_mul_of_nonneg_right hle hτ.le, hlt, hs''.1]
      · intro hs; exact absurd (Finset.mem_univ s) hs

private theorem sum_trapezoidal_pairs {S : ℕ} (hS : 0 < S) (τ : ℝ) (y : Fin (S + 1) → ℝ) :
    ∑ s : Fin S, (τ / 2) * (y s.castSucc + y s.succ) =
      τ * ∑ b : Fin (S + 1), trapezoidalSampleWeight S b * y b := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hS.ne'
  induction m with
  | zero => rw [Fin.sum_univ_one, Fin.sum_univ_two]; simp [trapezoidalSampleWeight_apply]; ring
  | succ m ih =>
    rw [Fin.sum_univ_castSucc (n := m + 1)]
    have hprev := ih (Nat.succ_pos m) (fun b ↦ y b.castSucc)
    have hlhs : (∑ i : Fin (m + 1), (τ / 2) * (y i.castSucc.castSucc + y i.castSucc.succ)) =
        ∑ s : Fin (m + 1), (τ / 2) * (y s.castSucc.castSucc + y s.succ.castSucc) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Fin.castSucc_succ]
    rw [hlhs, hprev, Fin.sum_univ_castSucc (n := m + 2),
      Fin.sum_univ_castSucc (n := m + 1)
        (fun b ↦ trapezoidalSampleWeight (m + 1) b * y b.castSucc),
      Fin.sum_univ_castSucc (n := m + 1)
        (fun b ↦ trapezoidalSampleWeight (m + 2) b.castSucc * y b.castSucc)]
    have hmid : ∑ i : Fin (m + 1), trapezoidalSampleWeight (m + 2) i.castSucc.castSucc *
        y i.castSucc.castSucc =
      ∑ i : Fin (m + 1), trapezoidalSampleWeight (m + 1) i.castSucc * y i.castSucc.castSucc :=
      Finset.sum_congr rfl fun i _ ↦ by
        simp [trapezoidalSampleWeight_apply, ne_of_lt i.isLt, show (i : ℕ) ≠ m + 2 by omega]
    have hw : trapezoidalSampleWeight (m + 2) (Fin.last (m + 1)).castSucc = 1 := by
      rw [trapezoidalSampleWeight_apply]; exact ite_eq_right_iff.mpr fun h ↦ by simp at h
    have hlast : (Fin.last (m + 1)).succ = Fin.last (m + 2) := Fin.succ_last (m + 1)
    rw [hmid, hw, hlast]
    simp only [trapezoidalSampleWeight_apply, Fin.val_last, or_true, ↓reduceIte]
    ring

/-- Repaired composite trapezoidal quadrature identity: multiplying the trapezoidal sum by the
time-step size $\tau = T / S$ equals the exact time integral of `Φ ∘ piecewiseLinearTimeInterp`
for any affine functional `Φ` (fixing the missing $\tau$ factor in `\eqref{lag}`). -/
theorem tau_mul_sum_trapezoidal_eq_integral {E : Type*} [AddCommGroup E] [Module ℝ E]
    {T : ℝ} (hT : 0 < T) {S : ℕ} (hS : 0 < S) (u_nodes : Fin (S + 1) → E)
    {Φ : E → ℝ} (hΦ : ∀ x y : E, ∀ θ : ℝ, Φ ((1 - θ) • x + θ • y) = (1 - θ) * Φ x + θ * Φ y) :
    (T / (S : ℝ)) * ∑ b : Fin (S + 1), trapezoidalSampleWeight S b * Φ (u_nodes b) =
      ∫ t in (0 : ℝ)..T, Φ (piecewiseLinearTimeInterp T S u_nodes t) := by
  let τ := T / (S : ℝ)
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hτ : 0 < τ := div_pos hT hS_pos
  let f (t : ℝ) : ℝ := Φ (piecewiseLinearTimeInterp T S u_nodes t)
  have hcell (s : Fin S) :
      IntervalIntegrable f volume ((s : ℝ) * τ) (((s : ℕ) + 1 : ℝ) * τ) ∧
        (∫ t in ((s : ℝ) * τ)..(((s : ℕ) + 1 : ℝ) * τ), f t) =
          (τ / 2) * (Φ (u_nodes s.castSucc) + Φ (u_nodes s.succ)) := by
    let c0 := Φ (u_nodes s.castSucc)
    let c1 := (Φ (u_nodes s.succ) - Φ (u_nodes s.castSucc)) / τ
    let g (t : ℝ) : ℝ := c0 + c1 * (t - (s : ℝ) * τ)
    let F (t : ℝ) : ℝ :=
      c0 * (t - (s : ℝ) * τ) + (c1 / 2) * ((t - (s : ℝ) * τ) * (t - (s : ℝ) * τ))
    have hle : (s : ℝ) * τ ≤ ((s : ℕ) + 1 : ℝ) * τ :=
      mul_le_mul_of_nonneg_right (by linarith) hτ.le
    have hfg : EqOn f g (uIcc ((s : ℝ) * τ) (((s : ℕ) + 1 : ℝ) * τ)) := by
      rw [uIcc_of_le hle]; intro t ht
      dsimp only [f, g, c0, c1]
      rw [piecewiseLinearTimeInterp_eq_on_Icc hT hS u_nodes s ht, hΦ]
      change (1 - (t - (s : ℝ) * τ) / τ) * Φ (u_nodes s.castSucc) +
        ((t - (s : ℝ) * τ) / τ) * Φ (u_nodes s.succ) = _
      rw [div_eq_mul_inv, div_eq_mul_inv]; ring
    have hg_int : IntervalIntegrable g volume ((s : ℝ) * τ) (((s : ℕ) + 1 : ℝ) * τ) :=
      (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
        ).intervalIntegrable _ _
    have hderiv (t : ℝ) : HasDerivAt F (g t) t := by
      have hd := (hasDerivAt_id t).sub_const ((s : ℝ) * τ)
      refine ((hd.const_mul c0).add ((hd.mul hd).const_mul (c1 / 2))).congr_deriv ?_
      dsimp only [g, id_eq]; ring
    refine ⟨hg_int.congr (hfg.symm.mono uIoc_subset_uIcc), ?_⟩
    rw [intervalIntegral.integral_congr hfg,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t) hg_int]
    dsimp only [F, c0, c1]
    rw [show ((s : ℕ) + 1 : ℝ) * τ - (s : ℝ) * τ = τ by ring, sub_self]
    have h1 : (Φ (u_nodes s.succ) - Φ (u_nodes s.castSucc)) / τ / 2 * (τ * τ) =
        (τ / 2) * (Φ (u_nodes s.succ) - Φ (u_nodes s.castSucc)) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      linear_combination
        (Φ (u_nodes s.succ) - Φ (u_nodes s.castSucc)) * (τ / 2) * inv_mul_cancel₀ hτ.ne'
    linarith
  have hadj := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun k : ℕ ↦ (k : ℝ) * τ) (n := S) (μ := volume) (f := f) fun k hk ↦ by
      simpa [Nat.cast_add, Nat.cast_one] using (hcell ⟨k, hk⟩).1
  rw [Nat.cast_zero, zero_mul, show (S : ℝ) * τ = T from mul_div_cancel₀ T hS_pos.ne'] at hadj
  have hrange : (∑ k ∈ Finset.range S, ∫ t in ((k : ℝ) * τ)..(((k + 1 : ℕ) : ℝ) * τ), f t) =
      ∑ s : Fin S, (τ / 2) * (Φ (u_nodes s.castSucc) + Φ (u_nodes s.succ)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun s _ ↦ by simpa [Nat.cast_add, Nat.cast_one] using (hcell s).2
  rw [← hadj, hrange, ← sum_trapezoidal_pairs hS τ (fun b ↦ Φ (u_nodes b))]

/-- Specialization of repaired `\eqref{lag}` to state-affine local energy and mass forms. -/
theorem tau_mul_sampleLocalForms_trapezoidal_eq_integral {d N S : ℕ} {a b : Fin d → ℝ}
    {κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {κ_min κ_max : ℝ}
    {Q : Fin N → Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ} {β_min β_max : ℝ}
    (hκ : IsConductivityFamily κ κ_min κ_max) (hQ : IsExchangeFamily Q β_min β_max)
    (G : CartesianBoxGrid d a b) (j : G.CellIndex) {T : ℝ} (hT : 0 < T) (hS : 0 < S)
    (u_nodes : Fin (S + 1) → MultiContinuumSpace N (FiniteElement.openBox a b))
    (p v : LocalContinuumSpace N (G.cellBox j))
    (ha_aff : ∀ x y θ, localCoupledForm hκ hQ G j
      (restrictMultiContinuumL (G.cellBox_le_openBox j) ((1 - θ) • x + θ • y)) p v =
      (1 - θ) * localCoupledForm hκ hQ G j
        (restrictMultiContinuumL (G.cellBox_le_openBox j) x) p v +
      θ * localCoupledForm hκ hQ G j
        (restrictMultiContinuumL (G.cellBox_le_openBox j) y) p v)
    (hr_aff : ∀ x y θ, localCoupledWeightForm hκ G j
      (restrictMultiContinuumL (G.cellBox_le_openBox j) ((1 - θ) • x + θ • y)) p v =
      (1 - θ) * localCoupledWeightForm hκ G j
        (restrictMultiContinuumL (G.cellBox_le_openBox j) x) p v +
      θ * localCoupledWeightForm hκ G j
        (restrictMultiContinuumL (G.cellBox_le_openBox j) y) p v) :
    (T / (S : ℝ)) * sampleLocalEnergyForm hκ hQ G j u_nodes (trapezoidalSampleWeight S) p v =
        (∫ t in (0 : ℝ)..T, localCoupledForm hκ hQ G j
          (restrictMultiContinuumL (G.cellBox_le_openBox j)
            (piecewiseLinearTimeInterp T S u_nodes t)) p v) ∧
      (T / (S : ℝ)) * sampleLocalMassH1Form hκ G j u_nodes (trapezoidalSampleWeight S) p v =
        (∫ t in (0 : ℝ)..T, localCoupledWeightForm hκ G j
          (restrictMultiContinuumL (G.cellBox_le_openBox j)
            (piecewiseLinearTimeInterp T S u_nodes t)) p v) := by
  constructor
  · simpa [sampleLocalEnergyForm_apply] using
      tau_mul_sum_trapezoidal_eq_integral hT hS u_nodes
        (Φ := fun x ↦ localCoupledForm hκ hQ G j
          (restrictMultiContinuumL (G.cellBox_le_openBox j) x) p v) ha_aff
  · simpa [sampleLocalMassH1Form_apply] using
      tau_mul_sum_trapezoidal_eq_integral hT hS u_nodes
        (Φ := fun x ↦ localCoupledWeightForm hκ G j
          (restrictMultiContinuumL (G.cellBox_le_openBox j) x) p v) hr_aff

private theorem bilin_smul_left {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (c : ℝ) (x y : V) : B (c • x) y = c * B x y := by
  rw [B.map_smul, smul_apply, smul_eq_mul]

private theorem bilin_smul_right {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (c : ℝ) (x y : V) : B x (c • y) = c * B x y := by
  rw [(B x).map_smul, smul_eq_mul]

private theorem isLocalSpectralEigenpair_scale_aux {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (A_w A R_w R : V →L[ℝ] V →L[ℝ] ℝ)
    (S : Submodule ℝ V) {τ : ℝ} (hτ : 0 < τ) (μ : ℝ) (φ : V)
    (hA : ∀ u v, A_w u v = τ * A u v) (hR : ∀ u v, R_w u v = τ * R u v) :
    (((Real.sqrt τ)⁻¹ • φ) ∈ S ∧ R_w ((Real.sqrt τ)⁻¹ • φ) ((Real.sqrt τ)⁻¹ • φ) = 1 ∧
      ∀ v ∈ S, A_w ((Real.sqrt τ)⁻¹ • φ) v = μ * R_w ((Real.sqrt τ)⁻¹ • φ) v) ↔
    (φ ∈ S ∧ R φ φ = 1 ∧ ∀ v ∈ S, A φ v = μ * R φ v) := by
  have hsq : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
  have h1 : τ * ((Real.sqrt τ)⁻¹ * (Real.sqrt τ)⁻¹) = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt hτ.le, mul_inv_cancel₀ hτ.ne']
  have hR_self : R_w ((Real.sqrt τ)⁻¹ • φ) ((Real.sqrt τ)⁻¹ • φ) = R φ φ := by
    rw [hR, bilin_smul_left, bilin_smul_right]
    have hmul : τ * ((Real.sqrt τ)⁻¹ * ((Real.sqrt τ)⁻¹ * R φ φ)) =
        (τ * ((Real.sqrt τ)⁻¹ * (Real.sqrt τ)⁻¹)) * R φ φ := by ring
    rw [hmul, h1, one_mul]
  have hA_sc (v : V) : A_w ((Real.sqrt τ)⁻¹ • φ) v = (τ * (Real.sqrt τ)⁻¹) * A φ v := by
    rw [hA, bilin_smul_left, ← mul_assoc]
  have hR_sc (v : V) : R_w ((Real.sqrt τ)⁻¹ • φ) v = (τ * (Real.sqrt τ)⁻¹) * R φ v := by
    rw [hR, bilin_smul_left, ← mul_assoc]
  rw [Submodule.smul_mem_iff _ (inv_ne_zero hsq), hR_self]
  constructor <;> rintro ⟨hmem, hnorm, heig⟩
  · refine ⟨hmem, hnorm, fun v hv ↦ ?_⟩
    have hv' := heig v hv
    rw [hA_sc, hR_sc, mul_left_comm μ] at hv'
    exact mul_left_cancel₀ (mul_ne_zero hτ.ne' (inv_ne_zero hsq)) hv'
  · exact ⟨hmem, hnorm, fun v hv ↦ by rw [hA_sc, hR_sc, heig v hv, mul_left_comm]⟩

/-- Scaling sample weights by $\tau > 0$ preserves every local spectral eigenvalue $\mu$ while
rescaling normalized eigenfunctions by $(\sqrt{\tau})^{-1}$. -/
theorem isLocalSpectralEigenpair_scale_weights_iff {d N B : ℕ} {a b : Fin d → ℝ}
    {κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {κ_min κ_max : ℝ}
    {Q : Fin N → Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ} {β_min β_max : ℝ}
    (hκ : IsConductivityFamily κ κ_min κ_max) (hQ : IsExchangeFamily Q β_min β_max)
    (G : CartesianBoxGrid d a b) (j : G.CellIndex)
    (samples : Fin B → MultiContinuumSpace N (FiniteElement.openBox a b)) (weights : Fin B → ℝ)
    (S_j : Submodule ℝ (LocalContinuumSpace N (G.cellBox j)))
    {τ : ℝ} (hτ : 0 < τ) (μ : ℝ) (φ : LocalContinuumSpace N (G.cellBox j)) :
    IsLocalSpectralEigenpair hκ hQ G j samples (fun s ↦ τ * weights s) S_j μ
        ((Real.sqrt τ)⁻¹ • φ) ↔
      IsLocalSpectralEigenpair hκ hQ G j samples weights S_j μ φ := by
  have hE_scale (u v) : sampleLocalEnergyForm hκ hQ G j samples (fun s ↦ τ * weights s) u v =
      τ * sampleLocalEnergyForm hκ hQ G j samples weights u v :=
    (sampleLocalEnergyForm_apply hκ hQ G j samples (fun s ↦ τ * weights s) u v).trans
      (((Finset.sum_congr rfl fun s _ ↦ mul_assoc τ (weights s) _).trans
        (Finset.mul_sum Finset.univ _ τ).symm).trans
        (congrArg (τ * ·) (sampleLocalEnergyForm_apply hκ hQ G j samples weights u v).symm))
  have hM_scale (u v) : sampleLocalMassH1Form hκ G j samples (fun s ↦ τ * weights s) u v =
      τ * sampleLocalMassH1Form hκ G j samples weights u v :=
    (sampleLocalMassH1Form_apply hκ G j samples (fun s ↦ τ * weights s) u v).trans
      (((Finset.sum_congr rfl fun s _ ↦ mul_assoc τ (weights s) _).trans
        (Finset.mul_sum Finset.univ _ τ).symm).trans
        (congrArg (τ * ·) (sampleLocalMassH1Form_apply hκ G j samples weights u v).symm))
  rw [isLocalSpectralEigenpair_iff, isLocalSpectralEigenpair_iff]
  exact isLocalSpectralEigenpair_scale_aux _ _ _ _ S_j hτ μ φ hE_scale hM_scale

private theorem exists_nonzero_w1p0_cellBox (G : CartesianBoxGrid 2 (0 : Fin 2 → ℝ) 1) :
    ∃ w : TauCeti.W1p0 volume (G.cellBox G.originCell) 2,
      TauCeti.W1p.value (w : TauCeti.W1p volume (G.cellBox G.originCell) 2) ≠ 0 :=
  TauCeti.W1p0.exists_value_ne_zero (Omega := G.cellBox G.originCell) (p := 2)
    (G.cellBox_nonempty G.originCell)

private theorem twenty_mul_ne_two_mul {x : ℝ} (hx : 0 < x) : (20 : ℝ) * x ≠ 2 * x := by
  linarith

private theorem exists_nonzero_local_grad_pos (G : CartesianBoxGrid 2 (0 : Fin 2 → ℝ) 1) :
    ∃ p : LocalContinuumSpace 1 (G.cellBox G.originCell),
      localMultiContinuumValueL p ≠ 0 ∧ 0 < localContinuumGradNormSq p := by
  refine Exists.elim (exists_nonzero_w1p0_cellBox G) fun w0 hw0 ↦ ?_
  let p0 : MultiContinuumSpace 1 (G.cellBox G.originCell) := WithLp.toLp 2 fun _ ↦ w0
  let p : LocalContinuumSpace 1 (G.cellBox G.originCell) :=
    WithLp.toLp 2 fun _ ↦ (w0 : TauCeti.W1p volume (G.cellBox G.originCell) 2)
  have hp_val_ne : multiContinuumValueL 1 (G.cellBox G.originCell) p0 ≠ 0 := fun h0 ↦
    hw0 (by simpa [p0] using congrArg (fun v ↦ v 0) h0)
  have hp_loc_ne : localMultiContinuumValueL p ≠ 0 := fun h0 ↦
    hw0 (by simpa [p] using congrArg (fun v ↦ v 0) h0)
  have hslab : ∀ x ∈ (G.cellBox G.originCell : Set (EuclideanSpace ℝ (Fin 2))),
      x 0 ∈ Icc (0 : ℝ) 1 := fun x hx ↦ by
    have h := (FiniteElement.mem_openBox_iff.mp (G.cellBox_le_openBox G.originCell hx)) 0
    exact ⟨h.1.le, h.2.le⟩
  have hpoinc := norm_multiContinuumValueL_sq_le_of_subset_slab zero_le_one hslab p0
  have hv_pos : 0 < ‖multiContinuumValueL 1 (G.cellBox G.originCell) p0‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hp_val_ne)
  have hgrad_eq : multiContinuumGradNormSq p0 = localContinuumGradNormSq p := by
    rw [multiContinuumGradNormSq_def, localContinuumGradNormSq_def]
  exact ⟨p, hp_loc_ne, by linarith⟩

private theorem constOne_isConductivityFamily
    {κ : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} (hκ_eq : ∀ i x u, κ i x u = 1) :
    IsConductivityFamily κ 1 1 :=
  isConductivityFamily_iff.mpr ⟨zero_lt_one,
    fun i ↦ (show Function.uncurry (κ i) = fun _ ↦ 1 from
      funext fun p ↦ hκ_eq i p.1 p.2) ▸ measurable_const,
    fun i x u ↦ by rw [hκ_eq i x u]; exact ⟨le_rfl, le_rfl⟩⟩

private theorem constOne_isExchangeFamily
    {Q : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ}
    (hQ_eq : ∀ i j x u v, Q i j x u v = 1) : IsExchangeFamily Q 1 1 :=
  isExchangeFamily_iff.mpr ⟨zero_lt_one,
    fun i j ↦ (show (fun p : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦ Q i j p.1 p.2.1 p.2.2) =
      fun _ ↦ 1 from funext fun p ↦ hQ_eq i j p.1 p.2.1 p.2.2) ▸ measurable_const,
    fun i j x u v ↦ by rw [hQ_eq i j x u v]; exact ⟨le_rfl, le_rfl⟩⟩

private theorem constOne_isSymmetricExchange
    {Q : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ}
    (hQ_eq : ∀ i j x u v, Q i j x u v = 1) : IsSymmetricExchange Q :=
  isSymmetricExchange_iff.mpr fun i j x u v ↦ (hQ_eq i j x u v).trans (hQ_eq j i x v u).symm

private theorem constOne_ha_pos {G : CartesianBoxGrid 2 (0 : Fin 2 → ℝ) 1}
    {κ : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    {Q : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ}
    (hκ : IsConductivityFamily κ 1 1) (hQ : IsExchangeFamily Q 1 1)
    (hQ_symm : IsSymmetricExchange Q) (p : LocalContinuumSpace 1 (G.cellBox G.originCell))
    (hgrad_pos : 0 < localContinuumGradNormSq p) :
    0 < localCoupledForm hκ hQ G G.originCell 0 p p :=
  (one_mul (localContinuumGradNormSq p) ▸ hgrad_pos).trans_le
    (localCoupledForm_self_ge_gradNormSq hκ hQ hQ_symm G G.originCell 0 p)

private theorem constOne_hr_pos {G : CartesianBoxGrid 2 (0 : Fin 2 → ℝ) 1}
    {κ : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (hκ : IsConductivityFamily κ 1 1) (p : LocalContinuumSpace 1 (G.cellBox G.originCell))
    (hp_loc_ne : localMultiContinuumValueL p ≠ 0) :
    0 < localCoupledWeightForm hκ G G.originCell 0 p p := by
  rw [localCoupledWeightForm_eq_l2]
  exact (mul_pos (mul_pos zero_lt_one (coarseGradLowerBound_pos (by decide) G))
    (sq_pos_of_pos (norm_pos_iff.mpr hp_loc_ne))).trans_le
    (localCoupledWeightL2Form_self_ge (by decide) hκ G G.originCell 0
      (localMultiContinuumValueL p))

private theorem constOne_ha_const {G : CartesianBoxGrid 2 (0 : Fin 2 → ℝ) 1}
    {κ : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    {Q : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ}
    (hκ : IsConductivityFamily κ 1 1) (hQ : IsExchangeFamily Q 1 1)
    (p : LocalContinuumSpace 1 (G.cellBox G.originCell))
    (hκ_eq : ∀ i x u, κ i x u = 1) (hQ_eq : ∀ i j x u v, Q i j x u v = 1)
    (u : LocalContinuumSpace 1 (G.cellBox G.originCell)) :
    localCoupledForm hκ hQ G G.originCell u p p =
      localCoupledForm hκ hQ G G.originCell 0 p p :=
  (localCoupledForm_apply hκ hQ G G.originCell u p p).trans
    ((Finset.sum_congr rfl fun i _ ↦ congrArg₂ (· + ·)
      ((localDiffusionForm_apply hκ G G.originCell i (u i) (p i) (p i)).trans
        ((integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp only [hκ_eq])).trans
          (localDiffusionForm_apply hκ G G.originCell i 0 (p i) (p i)).symm))
      ((localExchangeForm_apply hQ G G.originCell i u p (p i)).trans
        ((Finset.sum_congr rfl fun _ _ ↦ integral_congr_ae
          (Filter.Eventually.of_forall fun _ ↦ by simp only [hQ_eq])).trans
          (localExchangeForm_apply hQ G G.originCell i 0 p (p i)).symm))).trans
      (localCoupledForm_apply hκ hQ G G.originCell 0 p p).symm)

private theorem constOne_hr_const {G : CartesianBoxGrid 2 (0 : Fin 2 → ℝ) 1}
    {κ : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (hκ : IsConductivityFamily κ 1 1)
    (p : LocalContinuumSpace 1 (G.cellBox G.originCell))
    (hκ_eq : ∀ i x u, κ i x u = 1)
    (u : LocalContinuumSpace 1 (G.cellBox G.originCell)) :
    localCoupledWeightForm hκ G G.originCell u p p =
      localCoupledWeightForm hκ G G.originCell 0 p p := by
  refine (localCoupledWeightForm_apply hκ G G.originCell u p p).trans
    ((Finset.sum_congr rfl fun i _ ↦ ?_).trans
      (localCoupledWeightForm_apply hκ G G.originCell 0 p p).symm)
  refine (localSpectralWeightForm_apply hκ G G.originCell i (u i) (p i) (p i)).trans
    ((integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ ?_)).trans
      (localSpectralWeightForm_apply hκ G G.originCell i 0 (p i) (p i)).symm)
  simp only [tildeConductivity_apply, hκ_eq]

private theorem sum_trapezoidal_const_eq {f : Fin 21 → ℝ} {c : ℝ} (hf : ∀ s, f s = c) :
    (∑ s : Fin 21, trapezoidalSampleWeight 20 s * f s) = (20 : ℝ) * c := by
  have hsum : (∑ s : Fin 21, trapezoidalSampleWeight 20 s * f s) =
      ∑ s : Fin 21, trapezoidalSampleWeight 20 s * c :=
    Finset.sum_congr rfl fun s _ ↦ congrArg (trapezoidalSampleWeight 20 s * ·) (hf s)
  have h20 : ∑ s : Fin 21, trapezoidalSampleWeight 20 s = (20 : ℝ) :=
    (sum_trapezoidalSampleWeight (by decide : 0 < 20)).trans (by norm_num)
  rw [hsum, ← Finset.sum_mul, h20]

private theorem integral_zero_two_const_eq {g : ℝ → ℝ} {c : ℝ} (hg : ∀ t, g t = c) :
    (∫ t in (0 : ℝ)..2, g t) = (2 : ℝ) * c := by
  have hcongr : (∫ t in (0 : ℝ)..2, g t) = ∫ _ in (0 : ℝ)..2, c :=
    intervalIntegral.integral_congr fun t _ ↦ hg t
  have hconst : (∫ _ in (0 : ℝ)..2, c) = ((2 : ℝ) - 0) • c :=
    intervalIntegral.integral_const c
  rw [hcongr, hconst, sub_zero, smul_eq_mul]

private theorem counterexample_of_const_pos (G : CartesianBoxGrid 2 (0 : Fin 2 → ℝ) 1)
    {κ : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    {Q : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ}
    (hκ : IsConductivityFamily κ 1 1) (hQ : IsExchangeFamily Q 1 1)
    (p : LocalContinuumSpace 1 (G.cellBox G.originCell))
    (ha_pos : 0 < localCoupledForm hκ hQ G G.originCell 0 p p)
    (hr_pos : 0 < localCoupledWeightForm hκ G G.originCell 0 p p)
    (ha_const : ∀ u, localCoupledForm hκ hQ G G.originCell u p p =
      localCoupledForm hκ hQ G G.originCell 0 p p)
    (hr_const : ∀ u, localCoupledWeightForm hκ G G.originCell u p p =
      localCoupledWeightForm hκ G G.originCell 0 p p) :
    sampleLocalEnergyForm hκ hQ G G.originCell (fun _ ↦ 0) (trapezoidalSampleWeight 20) p p ≠
        (∫ t in (0 : ℝ)..2, localCoupledForm hκ hQ G G.originCell
          (restrictMultiContinuumL (G.cellBox_le_openBox G.originCell)
            (piecewiseLinearTimeInterp 2 20 (fun _ ↦ 0) t)) p p) ∧
      sampleLocalMassH1Form hκ G G.originCell (fun _ ↦ 0) (trapezoidalSampleWeight 20) p p ≠
        (∫ t in (0 : ℝ)..2, localCoupledWeightForm hκ G G.originCell
          (restrictMultiContinuumL (G.cellBox_le_openBox G.originCell)
            (piecewiseLinearTimeInterp 2 20 (fun _ ↦ 0) t)) p p) :=
  have ha_lhs : sampleLocalEnergyForm hκ hQ G G.originCell (fun _ ↦ 0)
      (trapezoidalSampleWeight 20) p p =
      (20 : ℝ) * localCoupledForm hκ hQ G G.originCell 0 p p :=
    (sampleLocalEnergyForm_apply hκ hQ G G.originCell (fun _ ↦ 0)
      (trapezoidalSampleWeight 20) p p).trans (sum_trapezoidal_const_eq fun _ ↦ ha_const _)
  have ha_rhs : (∫ t in (0 : ℝ)..2, localCoupledForm hκ hQ G G.originCell
      (restrictMultiContinuumL (G.cellBox_le_openBox G.originCell)
        (piecewiseLinearTimeInterp 2 20 (fun _ ↦ 0) t)) p p) =
      (2 : ℝ) * localCoupledForm hκ hQ G G.originCell 0 p p :=
    integral_zero_two_const_eq fun _ ↦ ha_const _
  have hr_lhs : sampleLocalMassH1Form hκ G G.originCell (fun _ ↦ 0)
      (trapezoidalSampleWeight 20) p p =
      (20 : ℝ) * localCoupledWeightForm hκ G G.originCell 0 p p :=
    (sampleLocalMassH1Form_apply hκ G G.originCell (fun _ ↦ 0)
      (trapezoidalSampleWeight 20) p p).trans (sum_trapezoidal_const_eq fun _ ↦ hr_const _)
  have hr_rhs : (∫ t in (0 : ℝ)..2, localCoupledWeightForm hκ G G.originCell
      (restrictMultiContinuumL (G.cellBox_le_openBox G.originCell)
        (piecewiseLinearTimeInterp 2 20 (fun _ ↦ 0) t)) p p) =
      (2 : ℝ) * localCoupledWeightForm hκ G G.originCell 0 p p :=
    integral_zero_two_const_eq fun _ ↦ hr_const _
  ⟨fun h ↦ twenty_mul_ne_two_mul ha_pos ((ha_lhs.symm.trans h).trans ha_rhs),
    fun h ↦ twenty_mul_ne_two_mul hr_pos ((hr_lhs.symm.trans h).trans hr_rhs)⟩

private theorem counterexample_unscaled_trapezoidal_lag_of_grid
    (G : CartesianBoxGrid 2 (0 : Fin 2 → ℝ) 1)
    (κ : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (Q : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ)
    (hκ_eq : ∀ i x u, κ i x u = 1) (hQ_eq : ∀ i j x u v, Q i j x u v = 1) :
    ∃ (hκ : IsConductivityFamily κ 1 1) (hQ : IsExchangeFamily Q 1 1)
      (_ : IsSymmetricExchange Q)
      (u_nodes : Fin 21 → MultiContinuumSpace 1 (FiniteElement.openBox (0 : Fin 2 → ℝ) 1))
      (p : LocalContinuumSpace 1 (G.cellBox G.originCell)),
      sampleLocalEnergyForm hκ hQ G G.originCell u_nodes (trapezoidalSampleWeight 20) p p ≠
        (∫ t in (0 : ℝ)..2, localCoupledForm hκ hQ G G.originCell
          (restrictMultiContinuumL (G.cellBox_le_openBox G.originCell)
            (piecewiseLinearTimeInterp 2 20 u_nodes t)) p p) ∧
      sampleLocalMassH1Form hκ G G.originCell u_nodes (trapezoidalSampleWeight 20) p p ≠
        (∫ t in (0 : ℝ)..2, localCoupledWeightForm hκ G G.originCell
          (restrictMultiContinuumL (G.cellBox_le_openBox G.originCell)
            (piecewiseLinearTimeInterp 2 20 u_nodes t)) p p) :=
  let hκ := constOne_isConductivityFamily hκ_eq
  let hQ := constOne_isExchangeFamily hQ_eq
  let hQ_symm := constOne_isSymmetricExchange hQ_eq
  Exists.elim (exists_nonzero_local_grad_pos G) fun p hp ↦
    ⟨hκ, hQ, hQ_symm, fun _ ↦ 0, p,
      counterexample_of_const_pos G hκ hQ p
        (constOne_ha_pos hκ hQ hQ_symm p hp.2)
        (constOne_hr_pos hκ p hp.1)
        (constOne_ha_const hκ hQ p hκ_eq hQ_eq)
        (constOne_hr_const hκ p hκ_eq)⟩

/-- Genuine-carrier counterexample to unscaled `\eqref{lag}` on the benchmark domain
$\Omega = (0, 1)^2$ with $4 \times 4$ coarse grid, $S = 20$, $T = 2$ ($\tau = 1/10$), and unit
coefficients $\varkappa = 1, Q = 1$. -/
theorem exists_counterexample_unscaled_trapezoidal_lag :
    let hab : ∀ r : Fin 2, (0 : Fin 2 → ℝ) r < (1 : Fin 2 → ℝ) r := fun _ ↦ zero_lt_one
    let G := uniformCartesianBoxGrid hab (fun _ : Fin 2 ↦ 4) (fun _ ↦ by decide)
    let κ : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun _ _ _ ↦ 1
    let Q : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ := fun _ _ _ _ _ ↦ 1
    ∃ (hκ : IsConductivityFamily κ 1 1) (hQ : IsExchangeFamily Q 1 1)
      (_ : IsSymmetricExchange Q)
      (u_nodes : Fin 21 → MultiContinuumSpace 1 (FiniteElement.openBox (0 : Fin 2 → ℝ) 1))
      (p : LocalContinuumSpace 1 (G.cellBox G.originCell)),
      sampleLocalEnergyForm hκ hQ G G.originCell u_nodes (trapezoidalSampleWeight 20) p p ≠
        (∫ t in (0 : ℝ)..2, localCoupledForm hκ hQ G G.originCell
          (restrictMultiContinuumL (G.cellBox_le_openBox G.originCell)
            (piecewiseLinearTimeInterp 2 20 u_nodes t)) p p) ∧
      sampleLocalMassH1Form hκ G G.originCell u_nodes (trapezoidalSampleWeight 20) p p ≠
        (∫ t in (0 : ℝ)..2, localCoupledWeightForm hκ G G.originCell
          (restrictMultiContinuumL (G.cellBox_le_openBox G.originCell)
            (piecewiseLinearTimeInterp 2 20 u_nodes t)) p p) := by
  intro hab G κ Q
  exact counterexample_unscaled_trapezoidal_lag_of_grid G κ Q
    (fun _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl)

end SampleQuadratureAndCounterexample

end Papers.arxiv_2205_11294
