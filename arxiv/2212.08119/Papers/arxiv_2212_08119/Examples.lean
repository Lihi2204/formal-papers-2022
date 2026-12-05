module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sachin Shivakumar, Amritam Das, and Matthew M. Peet, "Representation of linear PDEs with spatial
integral terms as Partial Integral Equations", arXiv:2212.08119 (v1),
https://arxiv.org/abs/2212.08119. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2212_08119.Stability
public import Papers.arxiv_2212_08119.Separability
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Physical PDE Instantiations (`arXiv:2212.08119v1`)

This module instantiates the PDE-to-PIE equivalence, $[\Pi_3]$ operator membership, and LPI
stability framework on concrete systems from Shivakumar, Das, and Peet (`arXiv:2212.08119v1`),
including the McKendrick population dynamics PDE, an unconditional scalar ODE stability model, and
the closed-loop reaction-diffusion boundary observer PDE.

## Main declarations

- **McKendrick population dynamics PDE**: `mckendrickB`, `mckendrickBI`,
  `mckendrickBoundaryParams`, `mckendrickBoundaryParams_biL2_eq`,
  `mckendrick_boundaryTMatrix_entry`, `isAdmissibleBC_mckendrick`, `mckendrickDynamicsParams`,
  `isThreePIOp_mckendrick_piTOp`, `isThreePIOp_mckendrick_piAOp`,
  `mckendrick_pdeSolution_iff_pieSolution`, `mckendrick_expStable_iff`,
  `mckendrick_not_regularExpStablePDE`, `mckendrick_not_expStablePIE`,
  `mckendrick_classicalExpStable_iff`.
- **Scalar ODE stability instantiation**: `scalarOdeBoundaryParams`, `isAdmissibleBC_scalarOde`,
  `scalarOdeDynamicsParams`, `scalarOde_H_posDef`, `scalarOde_lpi_stability`.
- **Reaction-diffusion boundary observer PDE**: `rdObserverB`, `rdObserverBoundaryParams`,
  `isAdmissibleBC_rdObserver`, `rdObserverDynamicsParams`, `isSeparableKernel_rdObserverA1`,
  `isSeparableKernel_rdObserverA2`, `isThreePIOp_rdObserver_piAOp`,
  `rdObserver_pdeSolution_iff_pieSolution`, `rdObserver_expStable_iff`,
  `rdObserver_not_regularExpStablePDE`, `rdObserver_not_expStablePIE`,
  `rdObserver_classicalExpStable_iff`, `rdObserver_ftc_identity`.

## Source correspondence

- `integral_representation_acc2023.tex` (`arXiv:2212.08119v1`):
  - Section VII.A: McKendrick age-structured population dynamics PDE on
    $[0, 1]$ with integral birth law $x(t, 0) = \int_0^1 (1 - s)s\,x(t, s)\,ds$.
  - Section VII.B: closed-loop observer for an unstable
    reaction-diffusion PDE on $[0, 1]$, including the boundary derivative integral identity.
  - Section VI (`\label{thm:equivalence}`, Theorem 1; `\label{thm:stability_equivalence}`,
    Theorem 5; `\label{thm:LPI_stability}`, Theorem 6): equivalence and LPI stability criteria.

## Formalization notes

- Because $0 < 1$ and $n_{\mathbf{x}} > 0$ ($1$ and $2$), the literal almost-everywhere stability
  equivalences `mckendrick_expStable_iff` and `rdObserver_expStable_iff` are vacuously
  `False ↔ False` via the 1-point spike at `t = 1` (`mckendrick_not_regularExpStablePDE`,
  `mckendrick_not_expStablePIE`, `rdObserver_not_regularExpStablePDE`,
  `rdObserver_not_expStablePIE`), whereas `mckendrick_classicalExpStable_iff` and
  `rdObserver_classicalExpStable_iff` are the non-vacuous classical counterparts (see
  `Papers/arxiv_2212_08119/README.md`, `## Formalization Notes`).
- In Section VII.B, the boundary integral identity `rdObserver_ftc_identity` uses the Neumann left
  condition $\partial_s x(t, 0) = 0$ from Section I (`\label{sec:Introduction}`, Example 2) rather
  than the homogeneous Dirichlet conditions in Section VII.B (documented with an explicit mismatch
  witness in `Counterexamples.lean` and `Papers/arxiv_2212_08119/README.md`,
  `## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2212_08119

open MeasureTheory

/-- Matrix entry evaluation of the inverse `matrixToEuclideanCLM.symm L` via standard basis
vectors. -/
theorem matrixToEuclideanCLM_symm_entry {p q : ℕ}
    (L : EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (i : Fin p) (j : Fin q) :
    matrixToEuclideanCLM.symm L i j = (L (EuclideanSpace.single j 1)) i := by
  have hL : matrixToEuclideanCLM (matrixToEuclideanCLM.symm L) (EuclideanSpace.single j 1) =
      L (EuclideanSpace.single j 1) := by
    rw [LinearEquiv.apply_symm_apply]
  have hi := congrArg (fun v : EuclideanSpace ℝ (Fin p) ↦ v i) hL
  rw [← hi, matrixToEuclideanCLM_apply, Matrix.mulVec, dotProduct]
  simp

/-- Vanishing of the integral term in `boundaryTCLM` when `Gb.BI = IntervalLinfty.const 0 1 0`. -/
theorem integral_const_zero_BI_shiftT {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams 0 1 n₀ n₁ n₂ nBC)
    (hBI : Gb.BI = IntervalLinfty.const 0 1 0) :
    (∫ s in (0 : ℝ)..1, (Gb.BI s).comp
      ((matrixToEuclideanCLM (liftU2Matrix n₀ n₁ n₂)).comp
        (matrixToEuclideanCLM (shiftTMatrix n₁ n₂ (s - 0))))) = 0 := by
  have hcongr : (∫ s in (0 : ℝ)..1, (Gb.BI s).comp
      ((matrixToEuclideanCLM (liftU2Matrix n₀ n₁ n₂)).comp
        (matrixToEuclideanCLM (shiftTMatrix n₁ n₂ (s - 0))))) =
      ∫ _s in (0 : ℝ)..1, (0 : EuclideanSpace ℝ (Fin (nsDim n₁ n₂)) →L[ℝ]
        EuclideanSpace ℝ (Fin nBC)) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [IntervalLinfty.coeFn_const 0 1
      (0 : EuclideanSpace ℝ (Fin (xdDim n₀ n₁ n₂)) →L[ℝ] EuclideanSpace ℝ (Fin nBC))] with s hs
    rw [hBI, hs]
    simp
  rw [hcongr, intervalIntegral.integral_zero]

/-- Coordinate evaluation of the first block inclusion into `Fin (1 + 0 + 0)`. -/
theorem euclidIncl30_zero_apply (v : EuclideanSpace ℝ (Fin 1)) :
    (euclidIncl30 (m₀ := 1) (m₁ := 0) (m₂ := 0) v).ofLp 0 = v.ofLp 0 := by
  have h0 : (0 : Fin (1 + 0 + 0)) = Fin.castAdd 0 (Fin.castAdd 0 (0 : Fin 1)) := rfl
  change euclidIncl30 (m₀ := 1) (m₁ := 0) (m₂ := 0) v 0 = v 0
  conv_lhs => rw [h0, ← euclidProj30_apply, euclidProj30_euclidIncl30]

/-- Three-block decomposition of the standard basis vector `EuclideanSpace.single 0 1` in
dimension `nsDim 1 0`. -/
theorem euclidIncl30_single_one :
    euclidIncl30 (m₀ := 1) (m₁ := 0) (m₂ := 0) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) +
      euclidIncl31 (m₀ := 1) (m₁ := 0) (m₂ := 0) 0 +
      euclidIncl32 (m₀ := 1) (m₁ := 0) (m₂ := 0) 0 =
      EuclideanSpace.single (0 : Fin (nsDim 1 0)) (1 : ℝ) := by
  ext i
  fin_cases i
  simp only [map_zero, add_zero, PiLp.ofLp_single, Fin.isValue]
  change (euclidIncl30 (m₀ := 1) (m₁ := 0) (m₂ := 0)
    (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).ofLp 0 = 1
  rw [euclidIncl30_zero_apply]
  simp

private lemma volterra_zero_integral {a b u v : ℝ} {p q : ℕ}
    (huv : u ≤ v) (hsub : Set.Ioo u v ⊆ Set.Ioo a b) (s : ℝ) (w : IntervalL2 a b q)
    (h0s : ∀ᵐ θ ∂volume.restrict (Set.Ioo a b),
      (0 : IntervalLinfty2 a b p q) (s, θ) = 0) :
    ∫ θ in u..v, (0 : IntervalLinfty2 a b p q) (s, θ) (w θ) = 0 := by
  have hint : ∫ θ in u..v, (0 : IntervalLinfty2 a b p q) (s, θ) (w θ) =
      ∫ _θ in u..v, (0 : EuclideanSpace ℝ (Fin p)) := by
    rw [intervalIntegral.integral_of_le huv, intervalIntegral.integral_of_le huv,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
      (ae_restrict_of_ae_restrict_of_subset hsub h0s)] with θ hθ hmemθ
    rw [hθ hmemθ]
    simp
  rw [hint, intervalIntegral.integral_zero]

/-- Reduction of a 3-PI operator with zero integral kernels to pointwise multiplication. -/
theorem threePIOp_zero_kernels {a b : ℝ} {p q : ℕ} (R₀ : IntervalLinfty a b p q) :
    threePIOp R₀ 0 0 = IntervalLinfty.mulCLM R₀ := by
  apply ContinuousLinearMap.ext
  intro v
  apply Lp.ext_iff.mpr
  let μ : Measure ℝ := volume.restrict (Set.Ioo a b)
  have hfin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have h0 := Measure.ae_ae_of_ae_prod
    (Lp.coeFn_zero (EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin p)) ⊤ (μ.prod μ))
  filter_upwards [coeFn_threePIOp R₀ 0 0 v, IntervalLinfty.coeFn_mulCLM R₀ v,
    h0, ae_restrict_mem measurableSet_Ioo] with s hs hm h0s hmem
  rw [hs, hm, volterra_zero_integral hmem.1.le (Set.Ioo_subset_Ioo le_rfl hmem.2.le) s v h0s,
    volterra_zero_integral hmem.2.le (Set.Ioo_subset_Ioo hmem.1.le le_rfl) s v h0s,
    add_zero, add_zero]

/-! ### McKendrick population dynamics PDE -/

/-- Boundary matrix $B = \begin{bmatrix} 1 & 0 \end{bmatrix} \in \mathbb{R}^{1 \times 2}$ for
the McKendrick age-structured population model $x(t, 0) = \int_0^1 (1 - s)s\,x(t, s)\,ds$. -/
def mckendrickB : Matrix (Fin 1) (Fin (xbDim 1 0)) ℝ :=
  block1x2 (1 : Matrix (Fin 1) (Fin (nsDim 1 0)) ℝ) (0 : Matrix (Fin 1) (Fin (nsDim 1 0)) ℝ)

/-- Unfolding identity for `mckendrickB`. -/
theorem mckendrickB_def :
    mckendrickB =
      block1x2 (1 : Matrix (Fin 1) (Fin (nsDim 1 0)) ℝ)
        (0 : Matrix (Fin 1) (Fin (nsDim 1 0)) ℝ) := by
  unfold mckendrickB
  rfl

/-- Continuity on $[0, 1]$ of the McKendrick boundary weight map $s \mapsto [(1-s)s\;\; 0]$. -/
theorem continuousOn_mckendrickBIMap :
    ContinuousOn
      (fun s : ℝ ↦ matrixToEuclideanCLM
        (block1x2 (((1 - s) * s) • (1 : Matrix (Fin 1) (Fin (nxDim 0 1 0)) ℝ))
          (0 : Matrix (Fin 1) (Fin (nsDim 1 0)) ℝ)))
      (Set.Icc 0 1) := by
  have hcont : Continuous (fun s : ℝ ↦
      block1x2 (((1 - s) * s) • (1 : Matrix (Fin 1) (Fin (nxDim 0 1 0)) ℝ))
        (0 : Matrix (Fin 1) (Fin (nsDim 1 0)) ℝ)) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    rcases finSumFinEquiv.surjective j with ⟨j₁ | j₂, rfl⟩
    · simp only [block1x2_def, Matrix.of_apply, Equiv.symm_apply_apply, Sum.elim_inl,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      fun_prop
    · simp only [block1x2_def, Matrix.of_apply, Equiv.symm_apply_apply, Sum.elim_inr,
        Matrix.zero_apply]
      exact continuous_const
  exact ((matrixToEuclideanCLM (p := 1)
    (q := xdDim 0 1 0)).toLinearMap.continuous_of_finiteDimensional.comp hcont).continuousOn

/-- Boundary integral kernel $B_I(s) = \begin{bmatrix} (1 - s)s & 0 \end{bmatrix} \in
\mathbb{R}^{1 \times 2}$ for the McKendrick population model. -/
def mckendrickBI : IntervalLinfty 0 1 1 (xdDim 0 1 0) :=
  IntervalLinfty.ofContinuousOn
    (fun s ↦ matrixToEuclideanCLM
      (block1x2 (((1 - s) * s) • (1 : Matrix (Fin 1) (Fin (nxDim 0 1 0)) ℝ))
        (0 : Matrix (Fin 1) (Fin (nsDim 1 0)) ℝ)))
    continuousOn_mckendrickBIMap

/-- Unfolding identity for `mckendrickBI`. -/
theorem mckendrickBI_def :
    mckendrickBI =
      IntervalLinfty.ofContinuousOn
        (fun s ↦ matrixToEuclideanCLM
          (block1x2 (((1 - s) * s) • (1 : Matrix (Fin 1) (Fin (nxDim 0 1 0)) ℝ))
            (0 : Matrix (Fin 1) (Fin (nsDim 1 0)) ℝ)))
        continuousOn_mckendrickBIMap := by
  unfold mckendrickBI
  rfl

/-- Boundary parameters $\{n, \mathbf{G}_b\}$ for the McKendrick population dynamics PDE on
$[0, 1]$ with $n = (0, 1, 0)$ and $n_{BC} = 1$. -/
def mckendrickBoundaryParams : BoundaryParams 0 1 0 1 0 1 where
  B := mckendrickB
  BI := mckendrickBI

/-- Projection identity for `mckendrickBoundaryParams.B`. -/
theorem mckendrickBoundaryParams_B : mckendrickBoundaryParams.B = mckendrickB := by
  rw [mckendrickBoundaryParams]

/-- Projection identity for `mckendrickBoundaryParams.BI`. -/
theorem mckendrickBoundaryParams_BI : mckendrickBoundaryParams.BI = mckendrickBI := by
  rw [mckendrickBoundaryParams]

/-- Explicit identification of the McKendrick boundary weight $B_I$ in the ambient space
$L_2^{1 \times 2}[0, 1]$. -/
theorem mckendrickBoundaryParams_biL2_eq :
    mckendrickBoundaryParams.biL2 =
      IntervalL2Matrix.ofContinuousOn
        (fun s ↦ matrixToEuclideanCLM
          (block1x2 (((1 - s) * s) • (1 : Matrix (Fin 1) (Fin (nxDim 0 1 0)) ℝ))
            (0 : Matrix (Fin 1) (Fin (nsDim 1 0)) ℝ)))
        continuousOn_mckendrickBIMap := by
  rw [BoundaryParams.biL2_def]
  apply Lp.ext_iff.mpr
  filter_upwards [IntervalLinfty.coeFn_toL2Matrix 0 1 mckendrickBoundaryParams.BI,
    IntervalLinfty.coeFn_ofContinuousOn _ continuousOn_mckendrickBIMap,
    IntervalL2Matrix.coeFn_ofContinuousOn _ continuousOn_mckendrickBIMap] with s h1 h2 h3
  rw [h1, mckendrickBoundaryParams, mckendrickBI, h2, h3]

/-- Exact entry evaluation $B_T = \begin{bmatrix} 5/6 \end{bmatrix}$ for the McKendrick
population dynamics PDE. -/
theorem mckendrick_boundaryTMatrix_entry :
    boundaryTMatrix 0 1 mckendrickBoundaryParams 0 0 = 5 / 6 := by
  have h00 : boundaryTMatrix 0 1 mckendrickBoundaryParams 0 0 =
      boundaryTCLM mckendrickBoundaryParams (EuclideanSpace.single 0 1) 0 := by
    rw [boundaryTMatrix_def, matrixToEuclideanCLM_symm_entry]
  rw [h00, boundaryTCLM_def, sub_apply, ContinuousLinearMap.comp_apply]
  have hB_term : matrixToEuclideanCLM mckendrickBoundaryParams.B
      (matrixToEuclideanCLM (block2x1 (shiftTMatrix 1 0 0) (shiftTMatrix 1 0 (1 - 0)))
        (EuclideanSpace.single 0 1)) 0 = 1 := by
    change (matrixToEuclideanCLM (block1x2 (1 : Matrix (Fin 1) (Fin (nsDim 1 0)) ℝ) 0)
      (matrixToEuclideanCLM (block2x1 (shiftTMatrix 1 0 0) (shiftTMatrix 1 0 (1 - 0)))
        (EuclideanSpace.single 0 1))) 0 = 1
    rw [matrixToEuclideanCLM_block2x1_apply, matrixToEuclideanCLM_block1x2_apply,
      matrixToEuclideanCLM_one_apply, matrixToEuclideanCLM_zero_apply, add_zero,
      ← euclidIncl30_single_one, shiftT_apply_split3]
    simp only [smul_zero, add_zero, map_zero]
    change (euclidIncl30 (m₀ := 1) (m₁ := 0) (m₂ := 0)
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).ofLp 0 = 1
    rw [euclidIncl30_zero_apply]
    simp
  have hBI_term : (∫ s in (0 : ℝ)..1, (mckendrickBoundaryParams.BI s).comp
      ((matrixToEuclideanCLM (liftU2Matrix 0 1 0)).comp
        (matrixToEuclideanCLM (shiftTMatrix 1 0 (s - 0)))))
      (EuclideanSpace.single 0 1) 0 = 1 / 6 := by
    let v : EuclideanSpace ℝ (Fin (nsDim 1 0)) := EuclideanSpace.single 0 1
    let L1 : (EuclideanSpace ℝ (Fin (nsDim 1 0)) →L[ℝ] EuclideanSpace ℝ (Fin 1)) →L[ℝ]
        EuclideanSpace ℝ (Fin 1) :=
      ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 1)) v
    let L2 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := euclidCoordCLM (0 : Fin 1)
    have hbi := intervalIntegrable_BI_comp_shiftT zero_le_one mckendrickBoundaryParams
    have hproj0 : (∫ s in (0 : ℝ)..1, (mckendrickBoundaryParams.BI s).comp
        ((matrixToEuclideanCLM (liftU2Matrix 0 1 0)).comp
          (matrixToEuclideanCLM (shiftTMatrix 1 0 (s - 0))))) v 0 =
        ∫ s in (0 : ℝ)..1,
          ((mckendrickBoundaryParams.BI s)
            ((matrixToEuclideanCLM (liftU2Matrix 0 1 0))
              ((matrixToEuclideanCLM (shiftTMatrix 1 0 (s - 0))) v))) 0 := by
      have hcomm : L2 (L1 (∫ s in (0 : ℝ)..1, (mckendrickBoundaryParams.BI s).comp
          ((matrixToEuclideanCLM (liftU2Matrix 0 1 0)).comp
            (matrixToEuclideanCLM (shiftTMatrix 1 0 (s - 0)))))) =
          ∫ s in (0 : ℝ)..1, L2 (L1 ((mckendrickBoundaryParams.BI s).comp
            ((matrixToEuclideanCLM (liftU2Matrix 0 1 0)).comp
              (matrixToEuclideanCLM (shiftTMatrix 1 0 (s - 0)))))) := by
        rw [← L1.intervalIntegral_comp_comm hbi,
          ← L2.intervalIntegral_comp_comm ⟨L1.integrable_comp hbi.1, L1.integrable_comp hbi.2⟩]
      simpa only [L2, L1, euclidCoordCLM_apply, ContinuousLinearMap.apply_apply,
        ContinuousLinearMap.comp_apply] using hcomm
    have hproj0' : (∫ s in (0 : ℝ)..1, (mckendrickBoundaryParams.BI s).comp
        ((matrixToEuclideanCLM (liftU2Matrix 0 1 0)).comp
          (matrixToEuclideanCLM (shiftTMatrix 1 0 (s - 0)))))
        (EuclideanSpace.single 0 1) 0 =
        ∫ s in (0 : ℝ)..1,
          ((mckendrickBoundaryParams.BI s)
            ((matrixToEuclideanCLM (liftU2Matrix 0 1 0))
              ((matrixToEuclideanCLM (shiftTMatrix 1 0 (s - 0))) v))) 0 := hproj0
    rw [hproj0']
    have hcongr : ∫ s in (0 : ℝ)..1,
        ((mckendrickBoundaryParams.BI s)
          ((matrixToEuclideanCLM (liftU2Matrix 0 1 0))
            ((matrixToEuclideanCLM (shiftTMatrix 1 0 (s - 0))) v))) 0 =
        ∫ s in (0 : ℝ)..1, (s - s ^ 2) := by
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [IntervalLinfty.coeFn_ofContinuousOn _ continuousOn_mckendrickBIMap] with
        s hs
      rw [mckendrickBoundaryParams, mckendrickBI, hs]
      dsimp only [v]
      rw [← euclidIncl30_single_one, shiftT_apply_split3]
      simp only [smul_zero, add_zero]
      rw [liftU2_apply_split3, matrixToEuclideanCLM_block1x2_apply,
        matrixToEuclideanCLM_zero_apply, add_zero]
      have hs1 : matrixToEuclideanCLM
          (((1 - s) * s) • (1 : Matrix (Fin 1) (Fin (nxDim 0 1 0)) ℝ))
          (euclidIncl31 (m₀ := 0) (m₂ := 0) (EuclideanSpace.single 0 1) +
            euclidIncl32 (m₀ := 0) (m₁ := 1) 0) 0 =
          (1 - s) * s := by
        have hidx : (0 : Fin (0 + 1 + 0)) = Fin.castAdd 0 (Fin.natAdd 0 (0 : Fin 1)) := rfl
        have he1 : (euclidIncl31 (m₀ := 0) (m₂ := 0)
            (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).ofLp 0 = (1 : ℝ) := by
          change euclidIncl31 (m₀ := 0) (m₂ := 0)
            (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 1
          rw [hidx, ← euclidProj31_apply, euclidProj31_euclidIncl31]
          simp
        rw [map_zero, add_zero, matrixToEuclideanCLM_apply, Matrix.smul_mulVec,
          Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, he1, mul_one]
      rw [hs1]
      ring
    rw [hcongr, intervalIntegral.integral_sub (continuous_id'.intervalIntegrable 0 1)
        ((continuous_pow 2).intervalIntegrable 0 1), integral_id, integral_pow]
    norm_num
  rw [PiLp.sub_apply, hB_term, hBI_term]
  norm_num

/-- Admissibility of the McKendrick population dynamics boundary condition:
$\det(B_T) = 5/6 \ne 0$. -/
theorem isAdmissibleBC_mckendrick : IsAdmissibleBC 0 1 mckendrickBoundaryParams := by
  rw [isAdmissibleBC_iff_det]
  refine ⟨rfl, ?_⟩
  dsimp only
  change (boundaryTMatrix 0 1 mckendrickBoundaryParams : Matrix (Fin 1) (Fin 1) ℝ).det ≠ 0
  rw [Matrix.det_fin_one, mckendrick_boundaryTMatrix_entry]
  norm_num

/-- Dynamics parameters $\{A_0, A_1, A_2\}$ for the McKendrick population dynamics PDE
$\dot{x}(t, s) = -\partial_s x(t, s) + c\,x(t, s)$ on $[0, 1]$. -/
def mckendrickDynamicsParams (c : ℝ) : PDEDynamicsParams 0 1 0 1 0 where
  A0 := IntervalLinfty.const 0 1
    (matrixToEuclideanCLM
      (block1x2 (c • (1 : Matrix (Fin 1) (Fin (nxDim 0 1 0)) ℝ))
        (-(1 : Matrix (Fin 1) (Fin (nsDim 1 0)) ℝ))))
  A1 := 0
  A2 := 0

/-- Projection identity for `(mckendrickDynamicsParams c).A0`. -/
theorem mckendrickDynamicsParams_A0 (c : ℝ) :
    (mckendrickDynamicsParams c).A0 =
      IntervalLinfty.const 0 1
        (matrixToEuclideanCLM
          (block1x2 (c • (1 : Matrix (Fin 1) (Fin (nxDim 0 1 0)) ℝ))
            (-(1 : Matrix (Fin 1) (Fin (nsDim 1 0)) ℝ)))) := by
  rw [mckendrickDynamicsParams]

/-- Projection identity for `(mckendrickDynamicsParams c).A1`. -/
theorem mckendrickDynamicsParams_A1 (c : ℝ) : (mckendrickDynamicsParams c).A1 = 0 := by
  rw [mckendrickDynamicsParams]

/-- Projection identity for `(mckendrickDynamicsParams c).A2`. -/
theorem mckendrickDynamicsParams_A2 (c : ℝ) : (mckendrickDynamicsParams c).A2 = 0 := by
  rw [mckendrickDynamicsParams]

/-- The McKendrick state-reconstruction operator $\mathcal{T}$ belongs to $[\Pi_3]_{1, 1}$. -/
theorem isThreePIOp_mckendrick_piTOp :
    IsThreePIOp (piTOp 0 1 mckendrickBoundaryParams) :=
  isThreePIOp_piTOp 0 1 mckendrickBoundaryParams

/-- The McKendrick PIE generator $\mathcal{A}$ belongs to $[\Pi_3]_{1, 1}$. -/
theorem isThreePIOp_mckendrick_piAOp (c : ℝ) :
    IsThreePIOp (piAOp 0 1 mckendrickBoundaryParams (mckendrickDynamicsParams c)) :=
  isThreePIOp_piAOp 0 1 mckendrickBoundaryParams (mckendrickDynamicsParams c)
    isSeparableKernel_zero isSeparableKernel_zero

/-- PDE-to-PIE solution equivalence for the McKendrick population dynamics PDE. -/
theorem mckendrick_pdeSolution_iff_pieSolution (c : ℝ)
    {x0 : SobolevState 0 1 0 1 0} (hx0 : inPDEDomain mckendrickBoundaryParams x0)
    {x : ℝ → SobolevState 0 1 0 1 0} :
    SatisfiesRegularPDE mckendrickBoundaryParams (mckendrickDynamicsParams c) x0 x ↔
      (∀ t : ℝ, 0 ≤ t → inPDEDomain mckendrickBoundaryParams (x t)) ∧
      SatisfiesPIE (piTOp 0 1 mckendrickBoundaryParams)
        (piAOp 0 1 mckendrickBoundaryParams (mckendrickDynamicsParams c))
        (SobolevState.diffOp x0) (fun t ↦ SobolevState.diffOp (x t)) :=
  pdeSolution_iff_pieSolution 0 1 zero_lt_one isAdmissibleBC_mckendrick
    (mckendrickDynamicsParams c) hx0

/-- Equivalence of PDE and PIE exponential stability for the McKendrick population dynamics PDE.

Because `0 < 1` and `0 < nxDim 0 1 0` (with `isAdmissibleBC_mckendrick`), both sides
`IsRegularExpStablePDE` and `IsExpStablePIE` are universally `False` via the 1-point spike at
`t = 1` (`mckendrick_not_regularExpStablePDE`, `mckendrick_not_expStablePIE`), making this
equivalence `False ↔ False`; `mckendrick_classicalExpStable_iff` is the non-vacuous classical
counterpart. -/
theorem mckendrick_expStable_iff (c : ℝ) :
    IsRegularExpStablePDE mckendrickBoundaryParams (mckendrickDynamicsParams c) ↔
      IsExpStablePIE (piTOp 0 1 mckendrickBoundaryParams)
        (piAOp 0 1 mckendrickBoundaryParams (mckendrickDynamicsParams c)) :=
  expStablePDE_iff_expStablePIE 0 1 zero_lt_one isAdmissibleBC_mckendrick
    (mckendrickDynamicsParams c)

/-- Universal 1-point spike refutation of literal almost-everywhere regular PDE exponential
stability for the McKendrick population dynamics PDE. -/
theorem mckendrick_not_regularExpStablePDE (c : ℝ) :
    ¬ IsRegularExpStablePDE mckendrickBoundaryParams (mckendrickDynamicsParams c) :=
  not_isRegularExpStablePDE_of_pos_dim 0 1 zero_lt_one isAdmissibleBC_mckendrick
    (mckendrickDynamicsParams c) (by norm_num : (0 : ℕ) < 0 + 1 + 0)

/-- Universal 1-point spike refutation of literal almost-everywhere PIE exponential stability
for the McKendrick population dynamics PDE. -/
theorem mckendrick_not_expStablePIE (c : ℝ) :
    ¬ IsExpStablePIE (piTOp 0 1 mckendrickBoundaryParams)
      (piAOp 0 1 mckendrickBoundaryParams (mckendrickDynamicsParams c)) :=
  not_isExpStablePIE_of_pos_dim 0 1 zero_lt_one (piTOp 0 1 mckendrickBoundaryParams)
    (piAOp 0 1 mckendrickBoundaryParams (mckendrickDynamicsParams c))
    (by norm_num : (0 : ℕ) < 0 + 1 + 0)

/-- Classical-solution equivalence of PDE and PIE exponential stability for the McKendrick
population dynamics PDE. -/
theorem mckendrick_classicalExpStable_iff (c : ℝ) :
    IsClassicalRegularExpStablePDE mckendrickBoundaryParams (mckendrickDynamicsParams c) ↔
      IsClassicalExpStablePIE (piTOp 0 1 mckendrickBoundaryParams)
        (piAOp 0 1 mckendrickBoundaryParams (mckendrickDynamicsParams c)) :=
  classicalExpStablePDE_iff_classicalExpStablePIE 0 1 zero_lt_one isAdmissibleBC_mckendrick
    (mckendrickDynamicsParams c)

/-! ### Scalar ODE stability instantiation -/

/-- Empty boundary parameters $\{n, \mathbf{G}_b\}$ on $[0, 1]$ for the pure-ODE case
$n = (1, 0, 0)$ and $n_{BC} = 0$. -/
def scalarOdeBoundaryParams : BoundaryParams 0 1 1 0 0 0 where
  B := 0
  BI := IntervalLinfty.const 0 1 0

/-- Admissibility of `scalarOdeBoundaryParams` ($n_{BC} = n_S = 0$, $\det(I_0) = 1 \ne 0$). -/
theorem isAdmissibleBC_scalarOde : IsAdmissibleBC 0 1 scalarOdeBoundaryParams := by
  rw [isAdmissibleBC_iff_det]
  refine ⟨rfl, ?_⟩
  simp [Matrix.det_isEmpty]

/-- Dynamics parameters $\{A_0, A_1, A_2\}$ for the scalar ODE $\dot{x}(t, s) = -x(t, s)$ on
$[0, 1]$ with $n = (1, 0, 0)$. -/
def scalarOdeDynamicsParams : PDEDynamicsParams 0 1 1 0 0 where
  A0 := IntervalLinfty.const 0 1
    (matrixToEuclideanCLM
      (block1x2 (-(1 : Matrix (Fin 1) (Fin (nxDim 1 0 0)) ℝ))
        (0 : Matrix (Fin 1) (Fin (nsDim 0 0)) ℝ)))
  A1 := 0
  A2 := 0

/-- Projection identity for `scalarOdeDynamicsParams.A0`. -/
theorem scalarOdeDynamicsParams_A0 :
    scalarOdeDynamicsParams.A0 =
      IntervalLinfty.const 0 1
        (matrixToEuclideanCLM
          (block1x2 (-(1 : Matrix (Fin 1) (Fin (nxDim 1 0 0)) ℝ))
            (0 : Matrix (Fin 1) (Fin (nsDim 0 0)) ℝ))) := by
  rw [scalarOdeDynamicsParams]

/-- Projection identity for `scalarOdeDynamicsParams.A1`. -/
theorem scalarOdeDynamicsParams_A1 : scalarOdeDynamicsParams.A1 = 0 := by
  rw [scalarOdeDynamicsParams]

/-- Projection identity for `scalarOdeDynamicsParams.A2`. -/
theorem scalarOdeDynamicsParams_A2 : scalarOdeDynamicsParams.A2 = 0 := by
  rw [scalarOdeDynamicsParams]

private lemma scalarOde_piTOp_eq_id :
    piTOp 0 1 scalarOdeBoundaryParams = ContinuousLinearMap.id ℝ (IntervalL2 0 1 1) := by
  apply ContinuousLinearMap.ext
  intro xf
  rw [← toL2_piState 0 1 zero_lt_one scalarOdeBoundaryParams xf]
  let y := piState 0 1 zero_lt_one scalarOdeBoundaryParams xf
  have hx1 : y.x1 = 0 := by ext i; exact Fin.elim0 i
  have hx2 : y.x2 = 0 := by ext i; exact Fin.elim0 i
  have hx0 : y.x0 = IntervalL2.proj30 xf := by simp [y, piState_def]
  have hy : SobolevState.toL2 y = IntervalL2.incl30 (IntervalL2.proj30 xf) := by
    rw [SobolevState.toL2_def, hx1, hx2, hx0, IntervalH1.value_zero, IntervalH2.value_zero]
    simp only [map_zero, add_zero]
  rw [hy, ContinuousLinearMap.id_apply]
  apply Lp.ext_iff.mpr
  filter_upwards [IntervalL2.coeFn_incl30 (IntervalL2.proj30 xf),
    IntervalL2.coeFn_proj30 xf] with s h1 h2
  rw [h1, h2]
  ext i; fin_cases i
  change (euclidIncl30 (m₀ := 1) (m₁ := 0) (m₂ := 0) (euclidProj30 (xf s))).ofLp 0 =
    (xf s).ofLp 0
  rw [euclidIncl30_zero_apply]
  change (euclidProj30 (m₀ := 1) (m₁ := 0) (m₂ := 0) (xf s)) 0 = (xf s) 0
  rw [euclidProj30_apply]
  rfl

private lemma scalarOde_piAOp_eq_neg_id :
    piAOp 0 1 scalarOdeBoundaryParams scalarOdeDynamicsParams =
      -(ContinuousLinearMap.id ℝ (IntervalL2 0 1 1)) := by
  apply ContinuousLinearMap.ext
  intro xf
  rw [← pdeRHS_piState_eq_piAOp 0 1 zero_lt_one scalarOdeBoundaryParams scalarOdeDynamicsParams xf,
    pdeRHS_def, scalarOdeDynamicsParams, threePIOp_zero_kernels, IntervalLinfty.mulCLM_const]
  let y := piState 0 1 zero_lt_one scalarOdeBoundaryParams xf
  have hy_toL2 : SobolevState.toL2 y = xf := by
    rw [toL2_piState 0 1 zero_lt_one scalarOdeBoundaryParams xf, scalarOde_piTOp_eq_id]
    rfl
  apply Lp.ext_iff.mpr
  let M := matrixToEuclideanCLM
    (block1x2 (-(1 : Matrix (Fin 1) (Fin (nxDim 1 0 0)) ℝ))
      (0 : Matrix (Fin 1) (Fin (nsDim 0 0)) ℝ))
  let d0 : IntervalL2 0 1 (nsDim 0 0) :=
    IntervalL2.incl30 (IntervalH1.deriv y.x1) +
      IntervalL2.incl31 (IntervalH2.deriv y.x2) +
      IntervalL2.incl32 (IntervalH2.deriv2 y.x2)
  filter_upwards [M.coeFn_compLpL (SobolevState.allDerivs y),
    Lp.coeFn_neg xf,
    IntervalL2.coeFn_inclLeft (SobolevState.toL2 y),
    IntervalL2.coeFn_inclRight d0,
    Lp.coeFn_add (IntervalL2.inclLeft (SobolevState.toL2 y)) _] with
    s hM hneg hil hir hadd
  have hall_s : SobolevState.allDerivs y s = euclidInclLeft (xf s) + euclidInclRight (d0 s) := by
    rw [SobolevState.allDerivs_def, hadd, Pi.add_apply, hil, hir, hy_toL2]
  rw [hM, neg_apply, ContinuousLinearMap.id_apply, hneg, Pi.neg_apply, hall_s]
  have hr_eq : d0 s = 0 := by
    ext i; exact Fin.elim0 i
  rw [hr_eq, map_zero, ← map_zero (euclidInclRight (m₁ := nxDim 1 0 0)),
    show M = matrixToEuclideanCLM (block1x2 (-(1 : Matrix (Fin 1) (Fin (nxDim 1 0 0)) ℝ))
      (0 : Matrix (Fin 1) (Fin (nsDim 0 0)) ℝ)) from rfl,
    matrixToEuclideanCLM_block1x2_apply, matrixToEuclideanCLM_zero_apply, add_zero]
  ext i; fin_cases i
  simp

/-- Positive definiteness $H = 2 I \in [\Pi_3]_{1, 1}^+$ of the scalar ODE Lyapunov operator. -/
theorem scalarOde_H_posDef :
    IsPosDefThreePIOp ((2 : ℝ) • ContinuousLinearMap.id ℝ (IntervalL2 0 1 1)) := by
  rw [isPosDefThreePIOp_iff]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [isThreePIOp_iff]
    refine ⟨IntervalLinfty.const 0 1 ((2 : ℝ) • ContinuousLinearMap.id ℝ _),
      0, 0, isSeparableKernel_zero, isSeparableKernel_zero, ?_⟩
    rw [threePIOp_zero_kernels, IntervalLinfty.mulCLM_const]
    apply ContinuousLinearMap.ext
    intro v
    apply Lp.ext_iff.mpr
    filter_upwards [((2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).coeFn_compLpL v,
      Lp.coeFn_smul (2 : ℝ) v] with s h1 h2
    rw [smul_apply, ContinuousLinearMap.id_apply, h2, h1]
    rfl
  · rw [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    exact mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr hx))

/-- Unconditional classical Sobolev exponential stability of the scalar ODE $\dot{x} = -x$
proved via `lpi_stability_ode` with $R = I$ and $H = 2 I$ (certified in $[\Pi_3]_{1, 1}^+$ by
`isPosDefThreePIOp_id` and `scalarOde_H_posDef`). -/
theorem scalarOde_lpi_stability :
    IsClassicalExpStablePDE scalarOdeBoundaryParams scalarOdeDynamicsParams := by
  let R : IntervalL2 0 1 1 →L[ℝ] IntervalL2 0 1 1 := ContinuousLinearMap.id ℝ _
  let H : IntervalL2 0 1 1 →L[ℝ] IntervalL2 0 1 1 := (2 : ℝ) • ContinuousLinearMap.id ℝ _
  have hLyap : H =
      -((piTOp 0 1 scalarOdeBoundaryParams).adjoint.comp
          (R.comp (piAOp 0 1 scalarOdeBoundaryParams scalarOdeDynamicsParams)) +
        (piAOp 0 1 scalarOdeBoundaryParams scalarOdeDynamicsParams).adjoint.comp
          (R.comp (piTOp 0 1 scalarOdeBoundaryParams))) := by
    rw [scalarOde_piTOp_eq_id, scalarOde_piAOp_eq_neg_id]
    apply ContinuousLinearMap.ext
    intro v
    simp [H, R, ContinuousLinearMap.adjoint_id, two_smul]
  exact lpi_stability_ode 0 1 zero_lt_one isAdmissibleBC_scalarOde
    scalarOdeDynamicsParams zero_lt_one (by norm_num : (0 : ℝ) < 2) R H
    (fun y ↦ by rw [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, one_mul])
    (fun xf ↦ by
      rw [scalarOde_piTOp_eq_id, ContinuousLinearMap.id_apply, smul_apply,
        ContinuousLinearMap.id_apply, real_inner_smul_right, real_inner_self_eq_norm_sq])
    hLyap

/-! ### Observer-based control of a reaction-diffusion PDE -/

/-- Boundary matrix $B = \begin{bmatrix} I_2 & 0 & 0 & 0 \\ 0 & 0 & I_2 & 0 \end{bmatrix} \in
\mathbb{R}^{4 \times 8}$ encoding $x(t, 0) = \hat{x}(t, 0) = x(t, 1) = \hat{x}(t, 1) = 0$ for the
closed-loop reaction-diffusion observer. -/
def rdObserverB : Matrix (Fin (2 + 2)) (Fin (xbDim 0 2)) ℝ :=
  block2x2 (block1x2 (1 : Matrix (Fin 2) (Fin (0 + 2)) ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ))
    (0 : Matrix (Fin 2) (Fin (nsDim 0 2)) ℝ)
    (0 : Matrix (Fin 2) (Fin (nsDim 0 2)) ℝ)
    (block1x2 (1 : Matrix (Fin 2) (Fin (0 + 2)) ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ))

/-- Unfolding identity for `rdObserverB`. -/
theorem rdObserverB_def :
    rdObserverB =
      block2x2 (block1x2 (1 : Matrix (Fin 2) (Fin (0 + 2)) ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ))
        (0 : Matrix (Fin 2) (Fin (nsDim 0 2)) ℝ)
        (0 : Matrix (Fin 2) (Fin (nsDim 0 2)) ℝ)
        (block1x2 (1 : Matrix (Fin 2) (Fin (0 + 2)) ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  unfold rdObserverB
  rfl

/-- Boundary parameters $\{n, \mathbf{G}_b\}$ for the coupled plant-observer reaction-diffusion
system on $[0, 1]$ with $n = (0, 0, 2)$ and $n_{BC} = 4$. -/
def rdObserverBoundaryParams : BoundaryParams 0 1 0 0 2 4 where
  B := rdObserverB
  BI := IntervalLinfty.const 0 1 0

/-- Projection identity for `rdObserverBoundaryParams.B`. -/
theorem rdObserverBoundaryParams_B : rdObserverBoundaryParams.B = rdObserverB := by
  rw [rdObserverBoundaryParams]

/-- Projection identity for `rdObserverBoundaryParams.BI`. -/
theorem rdObserverBoundaryParams_BI :
    rdObserverBoundaryParams.BI = IntervalLinfty.const 0 1 0 := by
  rw [rdObserverBoundaryParams]

private lemma block2x2_eq_reindex_fromBlocks {m₁ m₂ k₁ k₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin k₁) ℝ) (B : Matrix (Fin m₁) (Fin k₂) ℝ)
    (C : Matrix (Fin m₂) (Fin k₁) ℝ) (D : Matrix (Fin m₂) (Fin k₂) ℝ) :
    block2x2 A B C D =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A B C D) := by
  ext i j
  rcases finSumFinEquiv.surjective i with ⟨i₁ | i₂, rfl⟩ <;>
    rcases finSumFinEquiv.surjective j with ⟨j₁ | j₂, rfl⟩ <;>
    simp [block2x2_def, block2x1_def, block1x2_def]

private lemma euclidInclLeft_zero_add_two (u : EuclideanSpace ℝ (Fin 0))
    (v : EuclideanSpace ℝ (Fin 2)) :
    euclidInclLeft u + euclidInclRight v = v := by
  have hu : u = 0 := by ext i; exact Fin.elim0 i
  rw [hu, map_zero, zero_add]
  ext i
  fin_cases i
  · change (euclidInclRight (m₁ := 0) (m₂ := 2) v) (Fin.natAdd 0 0) = v 0
    rw [euclidInclRight_apply_natAdd]
  · change (euclidInclRight (m₁ := 0) (m₂ := 2) v) (Fin.natAdd 0 1) = v 1
    rw [euclidInclRight_apply_natAdd]

/-- Admissibility of the reaction-diffusion observer Dirichlet boundary conditions:
$B_T = \begin{bmatrix} I_2 & 0 \\ I_2 & I_2 \end{bmatrix}$ has $\det(B_T) = 1 \ne 0$. -/
theorem isAdmissibleBC_rdObserver : IsAdmissibleBC 0 1 rdObserverBoundaryParams := by
  rw [isAdmissibleBC_iff_det]
  refine ⟨rfl, ?_⟩
  have hBI_zero : (∫ s in (0 : ℝ)..1, (rdObserverBoundaryParams.BI s).comp
      ((matrixToEuclideanCLM (liftU2Matrix 0 0 2)).comp
        (matrixToEuclideanCLM (shiftTMatrix 0 2 (s - 0))))) = 0 :=
    integral_const_zero_BI_shiftT rdObserverBoundaryParams rfl
  let target : Matrix (Fin (2 + 2)) (Fin (nsDim 0 2)) ℝ :=
    block2x2 (1 : Matrix (Fin 2) (Fin (0 + 2)) ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ)
      (1 : Matrix (Fin 2) (Fin (0 + 2)) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hTCLM : boundaryTCLM rdObserverBoundaryParams = matrixToEuclideanCLM target := by
    apply ContinuousLinearMap.ext
    intro v
    rw [boundaryTCLM_def, hBI_zero, sub_zero, ContinuousLinearMap.comp_apply]
    have hv : euclidIncl30 (euclidProj30 v) + euclidIncl31 (euclidProj31 v) +
        euclidIncl32 (euclidProj32 v) = v := euclidIncl3_proj3_sum v
    conv_lhs => rw [← hv]
    have hB_act : ∀ (x y : EuclideanSpace ℝ (Fin (nsDim 0 2))),
        matrixToEuclideanCLM rdObserverBoundaryParams.B (euclidInclLeft x + euclidInclRight y) =
          euclidInclLeft (matrixToEuclideanCLM
            (block1x2 (1 : Matrix (Fin 2) (Fin (0 + 2)) ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ)) x) +
          euclidInclRight (matrixToEuclideanCLM
            (block1x2 (1 : Matrix (Fin 2) (Fin (0 + 2)) ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ)) y) := by
      intro x y
      change matrixToEuclideanCLM (block2x2
          (block1x2 (1 : Matrix (Fin 2) (Fin (0 + 2)) ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ))
          (0 : Matrix (Fin 2) (Fin (nsDim 0 2)) ℝ)
          (0 : Matrix (Fin 2) (Fin (nsDim 0 2)) ℝ)
          (block1x2 (1 : Matrix (Fin 2) (Fin (0 + 2)) ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ)))
        (euclidInclLeft x + euclidInclRight y) = _
      rw [matrixToEuclideanCLM_block2x2_apply, matrixToEuclideanCLM_zero_apply,
        matrixToEuclideanCLM_zero_apply, add_zero, zero_add (matrixToEuclideanCLM _ y)]
    rw [matrixToEuclideanCLM_block2x1_apply, shiftT_apply_split3, shiftT_apply_split3,
      sub_zero, one_smul, zero_smul, add_zero, hB_act]
    have hproj1 : matrixToEuclideanCLM
        (block1x2 (1 : Matrix (Fin 2) (Fin (0 + 2)) ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ))
        (euclidIncl30 (euclidProj30 v) + euclidIncl31 (euclidProj31 v) +
          euclidIncl32 (euclidProj32 v)) = euclidProj31 v := by
      rw [euclidIncl30_def, euclidIncl31_def, euclidIncl32_def, ← map_add,
        matrixToEuclideanCLM_block1x2_apply, matrixToEuclideanCLM_zero_apply, add_zero,
        matrixToEuclideanCLM_one_apply]
      exact euclidInclLeft_zero_add_two _ _
    have hproj2 : matrixToEuclideanCLM
        (block1x2 (1 : Matrix (Fin 2) (Fin (0 + 2)) ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ))
        (euclidIncl30 (euclidProj30 v) + euclidIncl31 (euclidProj31 v + euclidProj32 v) +
          euclidIncl32 (euclidProj32 v)) = euclidProj31 v + euclidProj32 v := by
      rw [euclidIncl30_def, euclidIncl31_def, euclidIncl32_def, ← map_add,
        matrixToEuclideanCLM_block1x2_apply, matrixToEuclideanCLM_zero_apply, add_zero,
        matrixToEuclideanCLM_one_apply]
      exact euclidInclLeft_zero_add_two _ _
    rw [hproj1, hproj2]
    conv_rhs => rw [← hv, euclidIncl30_def, euclidIncl31_def, euclidIncl32_def, ← map_add]
    dsimp only [target]
    rw [matrixToEuclideanCLM_block2x2_apply]
    have h2 : matrixToEuclideanCLM (1 : Matrix (Fin 2) (Fin (0 + 2)) ℝ)
        (euclidInclLeft (euclidProj30 v) + euclidInclRight (euclidProj31 v)) =
        euclidProj31 v := by
      rw [matrixToEuclideanCLM_one_apply]
      exact euclidInclLeft_zero_add_two _ _
    rw [h2, matrixToEuclideanCLM_zero_apply, matrixToEuclideanCLM_one_apply, add_zero]
  have hBT : boundaryTMatrix 0 1 rdObserverBoundaryParams = target := by
    rw [boundaryTMatrix_def, hTCLM, LinearEquiv.symm_apply_apply]
  dsimp only
  change (boundaryTMatrix 0 1 rdObserverBoundaryParams :
    Matrix (Fin (2 + 2)) (Fin (2 + 2)) ℝ).det ≠ 0
  rw [hBT]
  dsimp only [target]
  rw [block2x2_eq_reindex_fromBlocks, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_one, one_mul]
  exact one_ne_zero

private def rdObserverKernelMatrix (l_poly : ℝ → ℝ) (s : ℝ) :
    Matrix (Fin (nxDim 0 0 2)) (Fin (xdDim 0 0 2)) ℝ :=
  block1x2 (0 : Matrix (Fin 2) (Fin (nxDim 0 0 2)) ℝ)
    (block1x2 (0 : Matrix (Fin 2) (Fin 2) ℝ)
      (Matrix.of ![![(0 : ℝ), 0], ![l_poly s, -l_poly s]]))

private lemma rdObserverKernelMatrix_continuous_fun {l_poly : ℝ → ℝ} (hl : Continuous l_poly) :
    Continuous (rdObserverKernelMatrix l_poly) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  rcases finSumFinEquiv.surjective j with ⟨j₁ | j₂, rfl⟩
  · simp only [rdObserverKernelMatrix, block1x2_def, Matrix.of_apply, Equiv.symm_apply_apply,
      Sum.elim_inl, Matrix.zero_apply]
    exact continuous_const
  · rcases finSumFinEquiv.surjective j₂ with ⟨j2a | j2b, rfl⟩
    · simp only [rdObserverKernelMatrix, block1x2_def, Matrix.of_apply, Equiv.symm_apply_apply,
        Sum.elim_inr, Sum.elim_inl, Matrix.zero_apply]
      exact continuous_const
    · simp only [rdObserverKernelMatrix, block1x2_def, Matrix.of_apply, Equiv.symm_apply_apply,
        Sum.elim_inr]
      fin_cases i <;> fin_cases j2b
      · exact continuous_const
      · exact continuous_const
      · exact hl
      · exact hl.neg

private lemma continuousOn_rdObserverKernel {l_poly : ℝ → ℝ} (hl : Continuous l_poly) :
    ContinuousOn (fun z : ℝ × ℝ ↦ rdObserverKernelMatrix l_poly z.1)
      (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
  ((rdObserverKernelMatrix_continuous_fun hl).comp continuous_fst).continuousOn

/-- Dynamics parameters $\{A_0, A_1, A_2\}$ for the closed-loop reaction-diffusion observer PDE
with instability parameter $\lambda \in \mathbb{R}$ and continuous polynomial observer gain
$l_n : \mathbb{R} \to \mathbb{R}$. -/
def rdObserverDynamicsParams (lam : ℝ) (l_poly : ℝ → ℝ) (hl : Continuous l_poly) :
    PDEDynamicsParams 0 1 0 0 2 where
  A0 := IntervalLinfty.const 0 1
    (matrixToEuclideanCLM
      (block1x2 (lam • (1 : Matrix (Fin 2) (Fin (nxDim 0 0 2)) ℝ))
        (block1x2 (0 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ))))
  A1 := IntervalLinfty2.ofContinuousOn (fun s _θ ↦ rdObserverKernelMatrix l_poly s)
    (continuousOn_rdObserverKernel hl)
  A2 := IntervalLinfty2.ofContinuousOn (fun s _θ ↦ rdObserverKernelMatrix l_poly s)
    (continuousOn_rdObserverKernel hl)

private lemma rdObserverKernelMatrix_continuous {l_poly : ℝ → ℝ} (hl : Continuous l_poly) :
    ContinuousOn (rdObserverKernelMatrix l_poly) (Set.Icc 0 1) :=
  (rdObserverKernelMatrix_continuous_fun hl).continuousOn

/-- Separability of the lower Volterra kernel $A_1$ of the reaction-diffusion observer PDE. -/
theorem isSeparableKernel_rdObserverA1 (lam : ℝ) (l_poly : ℝ → ℝ) (hl : Continuous l_poly) :
    IsSeparableKernel (rdObserverDynamicsParams lam l_poly hl).A1 := by
  let Ixd : Matrix (Fin (xdDim 0 0 2)) (Fin (xdDim 0 0 2)) ℝ := 1
  have hsep := isSeparableKernel_prodContinuousOn (a := 0) (b := 1)
    (rdObserverKernelMatrix l_poly) (fun _ ↦ Ixd)
    (rdObserverKernelMatrix_continuous hl) continuousOn_const
  have hcont_prod := continuousOn_matrix_prod (a := 0) (b := 1)
    (rdObserverKernelMatrix l_poly) (fun _ ↦ Ixd)
    (rdObserverKernelMatrix_continuous hl) continuousOn_const
  have heq : (rdObserverDynamicsParams lam l_poly hl).A1 =
      IntervalLinfty2.ofContinuousOn (fun s θ ↦ rdObserverKernelMatrix l_poly s * Ixd)
        hcont_prod := by
    apply Lp.ext_iff.mpr
    filter_upwards [IntervalLinfty2.coeFn_ofContinuousOn (a := 0) (b := 1)
        (fun s _θ ↦ rdObserverKernelMatrix l_poly s) (continuousOn_rdObserverKernel hl),
      IntervalLinfty2.coeFn_ofContinuousOn (a := 0) (b := 1)
        (fun s θ ↦ rdObserverKernelMatrix l_poly s * Ixd) hcont_prod] with z h1 h2
    change IntervalLinfty2.ofContinuousOn (a := 0) (b := 1)
        (fun s _θ ↦ rdObserverKernelMatrix l_poly s) (continuousOn_rdObserverKernel hl) z = _
    rw [h1, h2, Matrix.mul_one]
  rwa [heq]

/-- Separability of the upper Volterra kernel $A_2$ of the reaction-diffusion observer PDE. -/
theorem isSeparableKernel_rdObserverA2 (lam : ℝ) (l_poly : ℝ → ℝ) (hl : Continuous l_poly) :
    IsSeparableKernel (rdObserverDynamicsParams lam l_poly hl).A2 :=
  isSeparableKernel_rdObserverA1 lam l_poly hl

/-- Membership of the reaction-diffusion observer PIE generator $\mathcal{A}$ in
$[\Pi_3]_{2, 2}$. -/
theorem isThreePIOp_rdObserver_piAOp (lam : ℝ) (l_poly : ℝ → ℝ) (hl : Continuous l_poly) :
    IsThreePIOp (piAOp 0 1 rdObserverBoundaryParams (rdObserverDynamicsParams lam l_poly hl)) :=
  isThreePIOp_piAOp 0 1 rdObserverBoundaryParams (rdObserverDynamicsParams lam l_poly hl)
    (isSeparableKernel_rdObserverA1 lam l_poly hl)
    (isSeparableKernel_rdObserverA2 lam l_poly hl)

/-- PDE-to-PIE solution equivalence for the reaction-diffusion boundary observer PDE. -/
theorem rdObserver_pdeSolution_iff_pieSolution (lam : ℝ) (l_poly : ℝ → ℝ)
    (hl : Continuous l_poly) {x0 : SobolevState 0 1 0 0 2}
    (hx0 : inPDEDomain rdObserverBoundaryParams x0) {x : ℝ → SobolevState 0 1 0 0 2} :
    SatisfiesRegularPDE rdObserverBoundaryParams (rdObserverDynamicsParams lam l_poly hl) x0 x ↔
      (∀ t : ℝ, 0 ≤ t → inPDEDomain rdObserverBoundaryParams (x t)) ∧
      SatisfiesPIE (piTOp 0 1 rdObserverBoundaryParams)
        (piAOp 0 1 rdObserverBoundaryParams (rdObserverDynamicsParams lam l_poly hl))
        (SobolevState.diffOp x0) (fun t ↦ SobolevState.diffOp (x t)) :=
  pdeSolution_iff_pieSolution 0 1 zero_lt_one isAdmissibleBC_rdObserver
    (rdObserverDynamicsParams lam l_poly hl) hx0

/-- Equivalence of PDE and PIE exponential stability for the reaction-diffusion observer PDE.

Because `0 < 1` and `0 < nxDim 0 0 2` (with `isAdmissibleBC_rdObserver`), both sides
`IsRegularExpStablePDE` and `IsExpStablePIE` are universally `False` via the 1-point spike at
`t = 1` (`rdObserver_not_regularExpStablePDE`, `rdObserver_not_expStablePIE`), making this
equivalence `False ↔ False`; `rdObserver_classicalExpStable_iff` is the non-vacuous classical
counterpart. -/
theorem rdObserver_expStable_iff (lam : ℝ) (l_poly : ℝ → ℝ) (hl : Continuous l_poly) :
    IsRegularExpStablePDE rdObserverBoundaryParams (rdObserverDynamicsParams lam l_poly hl) ↔
      IsExpStablePIE (piTOp 0 1 rdObserverBoundaryParams)
        (piAOp 0 1 rdObserverBoundaryParams (rdObserverDynamicsParams lam l_poly hl)) :=
  expStablePDE_iff_expStablePIE 0 1 zero_lt_one isAdmissibleBC_rdObserver
    (rdObserverDynamicsParams lam l_poly hl)

/-- Universal 1-point spike refutation of literal almost-everywhere regular PDE exponential
stability for the reaction-diffusion boundary observer PDE. -/
theorem rdObserver_not_regularExpStablePDE (lam : ℝ) (l_poly : ℝ → ℝ) (hl : Continuous l_poly) :
    ¬ IsRegularExpStablePDE rdObserverBoundaryParams (rdObserverDynamicsParams lam l_poly hl) :=
  not_isRegularExpStablePDE_of_pos_dim 0 1 zero_lt_one isAdmissibleBC_rdObserver
    (rdObserverDynamicsParams lam l_poly hl) (by norm_num : (0 : ℕ) < 0 + 0 + 2)

/-- Universal 1-point spike refutation of literal almost-everywhere PIE exponential stability
for the reaction-diffusion boundary observer PDE. -/
theorem rdObserver_not_expStablePIE (lam : ℝ) (l_poly : ℝ → ℝ) (hl : Continuous l_poly) :
    ¬ IsExpStablePIE (piTOp 0 1 rdObserverBoundaryParams)
      (piAOp 0 1 rdObserverBoundaryParams (rdObserverDynamicsParams lam l_poly hl)) :=
  not_isExpStablePIE_of_pos_dim 0 1 zero_lt_one (piTOp 0 1 rdObserverBoundaryParams)
    (piAOp 0 1 rdObserverBoundaryParams (rdObserverDynamicsParams lam l_poly hl))
    (by norm_num : (0 : ℕ) < 0 + 0 + 2)

/-- Classical-solution equivalence of PDE and PIE exponential stability for the reaction-diffusion
boundary observer PDE. -/
theorem rdObserver_classicalExpStable_iff (lam : ℝ) (l_poly : ℝ → ℝ) (hl : Continuous l_poly) :
    IsClassicalRegularExpStablePDE rdObserverBoundaryParams
        (rdObserverDynamicsParams lam l_poly hl) ↔
      IsClassicalExpStablePIE (piTOp 0 1 rdObserverBoundaryParams)
        (piAOp 0 1 rdObserverBoundaryParams (rdObserverDynamicsParams lam l_poly hl)) :=
  classicalExpStablePDE_iff_classicalExpStablePIE 0 1 zero_lt_one isAdmissibleBC_rdObserver
    (rdObserverDynamicsParams lam l_poly hl)

/-- Fundamental Theorem of Calculus measurement identity on $W_2^2[0, 1]$ under a left Neumann
condition $\partial_s \mathbf{x}_2(0) = 0$:
$\partial_s \mathbf{x}_2(1) = \int_0^1 \partial_s^2 \mathbf{x}_2(s)\,ds$. -/
theorem rdObserver_ftc_identity (x : SobolevState 0 1 0 0 2)
    (h_neumann_zero : IntervalH2.derivEvalLeft x.x2 = 0) :
    IntervalH2.derivEvalRight x.x2 = ∫ s in (0 : ℝ)..1, IntervalH2.deriv2 x.x2 s := by
  rw [IntervalH2.derivEvalRight_def, IntervalH1.evalRight_eq_evalLeft_add_integral zero_le_one,
    ← IntervalH2.derivEvalLeft_def, h_neumann_zero, zero_add, IntervalH2.deriv_derivH1]

end Papers.arxiv_2212_08119
