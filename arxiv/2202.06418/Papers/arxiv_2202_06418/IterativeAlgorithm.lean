module

/- Source paper attribution (adapted work):
   Adapted from: Evangelos F. Magirou, Paraskevas Vassalos, and Nikolaos Barakitis,
   "On a Boundary Updating Method for the Scalar Stefan Problem", arXiv:2202.06418,
   https://arxiv.org/abs/2202.06418. Copyright (c) 2022 Evangelos F. Magirou, Paraskevas
   Vassalos, and Nikolaos Barakitis, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the preprint; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2202_06418.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Modified Iterative Boundary-Updating Algorithm (`arXiv:2202.06418v1`, Section 3)

Monotonicity and order-reversal theory of the boundary-updating operator $\mathcal{R}$ for Fixed
Boundary Neumann and Dirichlet problems, the convex-combination operator $\mathcal{P}^\alpha$,
half-averaged sandwich bounds around a Stefan equilibrium, uniform-norm contraction bounds and
min-max weight optimization, composite trapezoidal discretization for the Boundary Immobilization
Method, and curved-interface analytical PDE witnesses for Magirou, Vassalos, and Barakitis
(`arXiv:2202.06418v1`, Section 3).

## Main declarations

* **Neumann nonnegativity, comparison, reversal, and operator continuity**:
  `Papers.arxiv_2202_06418.nonneg_of_isFixedBoundaryNeumannSol`,
  `Papers.arxiv_2202_06418.le_of_isFixedBoundaryNeumannSol_le`,
  `Papers.arxiv_2202_06418.neumann_reversal`,
  `Papers.arxiv_2202_06418.continuousOn_stefanUpdateOf`,
  `Papers.arxiv_2202_06418.continuousOn_neumannUpdateOp`,
  `Papers.arxiv_2202_06418.continuousOn_dirichletUpdateOp`.
* **Modified operator $\mathcal{P}^\alpha$ and half-averaged sandwich inequalities**:
  `Papers.arxiv_2202_06418.modifiedOp`, `Papers.arxiv_2202_06418.modifiedOp_one`,
  `Papers.arxiv_2202_06418.modifiedOp_zero`,
  `Papers.arxiv_2202_06418.modifiedOp_fixedPoint_iff`,
  `Papers.arxiv_2202_06418.halfAveraged_sandwich_of_le`,
  `Papers.arxiv_2202_06418.halfAveraged_sandwich_of_ge`.
* **Uniform supremum norm and contraction bounds**:
  `Papers.arxiv_2202_06418.intervalSupNorm`, `Papers.arxiv_2202_06418.intervalSupNorm_nonneg`,
  `Papers.arxiv_2202_06418.abs_apply_le_intervalSupNorm`,
  `Papers.arxiv_2202_06418.intervalSupNorm_le_of_forall`,
  `Papers.arxiv_2202_06418.intervalSupNorm_sub_comm`,
  `Papers.arxiv_2202_06418.modifiedOp_contraction_of_reversal`,
  `Papers.arxiv_2202_06418.minmax_max_mul_sub_eq`,
  `Papers.arxiv_2202_06418.modifiedOp_optimal_contraction_of_reversal`.
* **Dirichlet boundary-derivative comparison, reversal, and PDE contraction corollaries**:
  `Papers.arxiv_2202_06418.nonneg_of_isFixedBoundaryDirichletSol`,
  `Papers.arxiv_2202_06418.le_of_isFixedBoundaryDirichletSol_le`,
  `Papers.arxiv_2202_06418.dirichlet_deriv_zero_nonpos`,
  `Papers.arxiv_2202_06418.dirichlet_deriv_zero_mono`,
  `Papers.arxiv_2202_06418.dirichlet_reversal`,
  `Papers.arxiv_2202_06418.neumannModifiedOp_contraction`,
  `Papers.arxiv_2202_06418.dirichletModifiedOp_contraction`.
* **Boundary Immobilization trapezoidal update rule**:
  `Papers.arxiv_2202_06418.trapzIntegral`, `Papers.arxiv_2202_06418.bimTrapzUpdate`,
  `Papers.arxiv_2202_06418.bimInwardTrapzUpdate`,
  `Papers.arxiv_2202_06418.bimInwardTrapzUpdate_eq_bimTrapzUpdate_neg`,
  `Papers.arxiv_2202_06418.bimInwardTrapzUpdate_antitone`.
* **Curved-interface analytical PDE witnesses**:
  `Papers.arxiv_2202_06418.neumannPerturbedU₁`,
  `Papers.arxiv_2202_06418.neumannPerturbedU₁_def`,
  `Papers.arxiv_2202_06418.neumannPerturbedS₁`,
  `Papers.arxiv_2202_06418.neumannPerturbedS₁_def`,
  `Papers.arxiv_2202_06418.isStefanBoundary_neumannPerturbedS₁`,
  `Papers.arxiv_2202_06418.neumannPerturbedS₁_lt_exactStefanS`,
  `Papers.arxiv_2202_06418.isFixedBoundaryNeumannSol_neumannPerturbedU₁`,
  `Papers.arxiv_2202_06418.hasHeatDivergenceFlux_neumannPerturbedU₁`,
  `Papers.arxiv_2202_06418.neumann_reversal_and_sandwich_witness`,
  `Papers.arxiv_2202_06418.dirichletPerturbedU₁`,
  `Papers.arxiv_2202_06418.dirichletPerturbedU₁_def`,
  `Papers.arxiv_2202_06418.dirichletPerturbedS₁`,
  `Papers.arxiv_2202_06418.dirichletPerturbedS₁_def`,
  `Papers.arxiv_2202_06418.isStefanBoundary_dirichletPerturbedS₁`,
  `Papers.arxiv_2202_06418.dirichletPerturbedS₁_lt_exactStefanS`,
  `Papers.arxiv_2202_06418.isFixedBoundaryDirichletSol_dirichletPerturbedU₁`,
  `Papers.arxiv_2202_06418.hasHeatDivergenceFlux_dirichletPerturbedU₁`,
  `Papers.arxiv_2202_06418.dirichlet_reversal_and_deriv_witness`.

## Source correspondence

Corresponds to Section 3 (, lines 147–289) of
`StefanVer3a.tex` (`arXiv:2202.06418v1`):

*  and  (Neumann reversal lemma):
  `nonneg_of_isFixedBoundaryNeumannSol`, `le_of_isFixedBoundaryNeumannSol_le`,
  `neumann_reversal`, `neumann_reversal_and_sandwich_witness`.
*  and half-averaged sandwich proposition (lines 173–197):
  `modifiedOp`, `modifiedOp_fixedPoint_iff`, `halfAveraged_sandwich_of_le`,
  `halfAveraged_sandwich_of_ge`.
*  (uniform-norm contraction and min-max weight):
  `intervalSupNorm`, `modifiedOp_contraction_of_reversal`, `minmax_max_mul_sub_eq`,
  `modifiedOp_optimal_contraction_of_reversal`, `neumannModifiedOp_contraction`,
  `dirichletModifiedOp_contraction`.
* Dirichlet wall-flux sign, , and Dirichlet reversal proposition
  (lines 227–254): `nonneg_of_isFixedBoundaryDirichletSol`,
  `le_of_isFixedBoundaryDirichletSol_le`, `dirichlet_deriv_zero_nonpos`,
  `dirichlet_deriv_zero_mono`, `dirichlet_reversal`, `dirichlet_reversal_and_deriv_witness`.
* Section 3.1 pseudocode (lines 257–289): `trapzIntegral`, `bimTrapzUpdate`,
  `bimInwardTrapzUpdate`, `bimInwardTrapzUpdate_eq_bimTrapzUpdate_neg`,
  `bimInwardTrapzUpdate_antitone`.

## Formalization Notes

Statement discrepancies and formalization notes for `arXiv:2202.06418v1` Section 3:

1. **Neumann comparison without $\epsilon$-continuity (, lines 157–162)**:
   The proof of  perturbs $-U_x^{s_1, \epsilon}(0, t) = h(t) + \epsilon$, assumes
   continuity of the solution map as $\epsilon \to 0$ (with $\Delta^\epsilon$ written with opposite
   sign on line 157), and has a typographical minus sign $\mathcal{R}(s_1) \ge -\mathcal{R}(s_2)$
   on line 162. Here `le_of_isFixedBoundaryNeumannSol_le` establishes $U_1 \le U_2$ on
   `movingHeatSlab s₁ T` directly from
   `MovingBoundaryHeat.le_of_movingHeat_neumann_comparison` under $0 \le h$ on $(0, T)$, with no
   auxiliary $\epsilon$-continuity assumption.
2. **Upper-domination sandwich chain (line 184)**:
   For $s \ge s^*$, line 184 writes
   $s - s^* \ge \frac{s - s^*}{2} \le s^* - \mathcal{P}^{1/2}(s) \ge \frac{\mathcal{R}(s) - s^*}{2}
   \ge \mathcal{R}(s) - s^*$, flipping the middle sign and inequality; `halfAveraged_sandwich_of_ge`
   formalizes the corresponding monotone chain
   $\mathcal{R}(s) - s^* \le \frac{\mathcal{R}(s) - s^*}{2} \le \mathcal{P}^{1/2}(s) - s^* \le
   \frac{s - s^*}{2} \le s - s^*$.
3. **Uniform norm notation and nonnegativity of $\gamma$ (, line 198)**:
   Line 198 writes $\|s_1 - s_2\| \equiv \min_t |s_1(t) - s_2(t)|$, whereas lines 214–218 evaluate
   the norm as $\max_t |\cdot|$; `intervalSupNorm` formalizes $\sup_{t \in [0, T]} |f(t)|$, and
   `modifiedOp_optimal_contraction_of_reversal` records $0 \le \gamma$ so $\gamma + 1 > 0$.
4. **Standing nonnegativity of Dirichlet data (, line 235)**:
   The proof of  uses $U^{s_2}(s_1(t), t) \ge 0$, which relies on the
   Section 2 standing assumption $g(t) \ge 0$ on $[0, T]$; `dirichlet_deriv_zero_mono` includes
   `∀ t ∈ Set.Icc 0 T, 0 ≤ g t` explicitly.
5. **Trapezoidal update sign convention in Section 3.1 (line 277)**:
   Line 277 writes `s1(i) = -trapz(h_vec(1:i))dt - trapz(F(:,i))s(i)dx`, matching literal
   $U_x(0, t) = h(t)$ in , whereas inward heating $-U_x(0, t) = h(t) \ge 0$
   in  yields a positive leading term; both `bimTrapzUpdate` and
   `bimInwardTrapzUpdate` are formalized together with their sign-flip equivalence.
-/

@[expose] public section

namespace Papers.arxiv_2202_06418

open scoped Topology
open MovingBoundaryHeat

/-! ### 1. Neumann nonnegativity, comparison, reversal, and operator continuity -/

section NeumannReversal

private lemma spatial_integral_le_of_le_and_nonneg {T : ℝ} {s₁ s₂ : ℝ → ℝ} {U₁ U₂ : ℝ → ℝ → ℝ}
    (hs₁ : IsStefanBoundary T s₁) (hs_le : ∀ τ ∈ Set.Icc 0 T, s₁ τ ≤ s₂ τ)
    (hU₁_cont : ContinuousOn (Function.uncurry U₁) (movingHeatSlab s₁ T))
    (hU₂_cont : ContinuousOn (Function.uncurry U₂) (movingHeatSlab s₂ T))
    (hle : ∀ ⦃x τ⦄, (x, τ) ∈ movingHeatSlab s₁ T → U₁ x τ ≤ U₂ x τ)
    (hnonneg : ∀ ⦃x τ⦄, (x, τ) ∈ movingHeatSlab s₂ T → 0 ≤ U₂ x τ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ∫ x in (0 : ℝ)..(s₁ t), U₁ x t ≤ ∫ x in (0 : ℝ)..(s₂ t), U₂ x t := by
  have hs₁_nonneg : 0 ≤ s₁ t := hs₁.nonneg_on_Icc ht
  have hs₁₂ : s₁ t ≤ s₂ t := hs_le t ht
  have hslice₁ : ContinuousOn (fun x ↦ U₁ x t) (Set.Icc 0 (s₁ t)) :=
    hU₁_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx ↦ mem_movingHeatSlab_iff.mpr ⟨ht.1, ht.2, hx.1, hx.2⟩
  have hslice₂ : ContinuousOn (fun x ↦ U₂ x t) (Set.Icc 0 (s₂ t)) :=
    hU₂_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx ↦ mem_movingHeatSlab_iff.mpr ⟨ht.1, ht.2, hx.1, hx.2⟩
  have hint₁ : IntervalIntegrable (fun x ↦ U₁ x t) MeasureTheory.volume 0 (s₁ t) :=
    hslice₁.intervalIntegrable_of_Icc hs₁_nonneg
  have hint₂_left : IntervalIntegrable (fun x ↦ U₂ x t) MeasureTheory.volume 0 (s₁ t) :=
    (hslice₂.mono (Set.Icc_subset_Icc_right hs₁₂)).intervalIntegrable_of_Icc hs₁_nonneg
  have hint₂_right : IntervalIntegrable (fun x ↦ U₂ x t) MeasureTheory.volume (s₁ t) (s₂ t) :=
    (hslice₂.mono (Set.Icc_subset_Icc_left hs₁_nonneg)).intervalIntegrable_of_Icc hs₁₂
  rw [← intervalIntegral.integral_add_adjacent_intervals hint₂_left hint₂_right]
  have hmono : ∫ x in (0 : ℝ)..(s₁ t), U₁ x t ≤ ∫ x in (0 : ℝ)..(s₁ t), U₂ x t :=
    intervalIntegral.integral_mono_on hs₁_nonneg hint₁ hint₂_left
      fun x hx ↦ hle (mem_movingHeatSlab_iff.mpr ⟨ht.1, ht.2, hx.1, hx.2⟩)
  have htail : 0 ≤ ∫ x in (s₁ t)..(s₂ t), U₂ x t :=
    intervalIntegral.integral_nonneg hs₁₂ fun x hx ↦
      hnonneg (mem_movingHeatSlab_iff.mpr ⟨ht.1, ht.2, hs₁_nonneg.trans hx.1, hx.2⟩)
  linarith

/-- Nonnegativity of Fixed Boundary Neumann solutions: if `s` is an admissible Stefan boundary on
`[0, T]` and `U` solves the Fixed Boundary Neumann problem with nonnegative inward heat flux
`0 ≤ h` on `(0, T)`, then `0 ≤ U` throughout `movingHeatSlab s T`. -/
theorem nonneg_of_isFixedBoundaryNeumannSol {T : ℝ} {s h : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (hs : IsStefanBoundary T s) (hU : IsFixedBoundaryNeumannSol T s h U)
    (hh : ∀ t ∈ Set.Ioo 0 T, 0 ≤ h t) :
    ∀ ⦃x t⦄, (x, t) ∈ movingHeatSlab s T → 0 ≤ U x t :=
  ge_of_movingHeat_neumann_supersolution hs.continuousOn hU.heatSol.continuousOn
    (fun _ _ hp ↦ hU.heatSol.differentiableAt_time hp)
    (fun _ _ hp ↦ hU.heatSol.contDiffAt_space hp)
    (fun _ _ hp ↦ (hU.heatSol.heat_eq hp).ge)
    (fun t ht hst ↦ ⟨-h t, hU.hasDerivWithinAt_zero ⟨ht.1, ht.2.le⟩ hst,
      neg_nonpos.mpr (hh t ht)⟩)
    (fun _ _ hp ↦ (hU.heatSol.at_rightBottomBoundary hs.at_zero hp).ge)

/-- Domain-monotonicity comparison for Fixed Boundary Neumann solutions: if `s₁ ≤ s₂` on `[0, T]`
are admissible Stefan boundaries and `U₁, U₂` solve the Fixed Boundary Neumann problem on `s₁, s₂`
with common nonnegative inward flux `0 ≤ h` on `(0, T)`, then `U₁ ≤ U₂` throughout
`movingHeatSlab s₁ T`. -/
theorem le_of_isFixedBoundaryNeumannSol_le {T : ℝ} {s₁ s₂ h : ℝ → ℝ} {U₁ U₂ : ℝ → ℝ → ℝ}
    (hs₁ : IsStefanBoundary T s₁) (hs₂ : IsStefanBoundary T s₂)
    (hs_le : ∀ t ∈ Set.Icc 0 T, s₁ t ≤ s₂ t)
    (hU₁ : IsFixedBoundaryNeumannSol T s₁ h U₁)
    (hU₂ : IsFixedBoundaryNeumannSol T s₂ h U₂)
    (hh : ∀ t ∈ Set.Ioo 0 T, 0 ≤ h t) :
    ∀ ⦃x t⦄, (x, t) ∈ movingHeatSlab s₁ T → U₁ x t ≤ U₂ x t := by
  have hopen : movingHeatOpen s₁ T ⊆ movingHeatOpen s₂ T :=
    movingHeatOpen_mono fun t ht ↦ hs_le t ⟨ht.1.le, ht.2.le⟩
  have hslab : movingHeatSlab s₁ T ⊆ movingHeatSlab s₂ T := movingHeatSlab_mono hs_le
  have hU₂_nonneg := nonneg_of_isFixedBoundaryNeumannSol hs₂ hU₂ hh
  refine le_of_movingHeat_neumann_comparison hs₁.continuousOn hU₁.heatSol.continuousOn
    (hU₂.heatSol.continuousOn.mono hslab)
    (fun _ _ hp ↦ hU₁.heatSol.differentiableAt_time hp)
    (fun _ _ hp ↦ hU₂.heatSol.differentiableAt_time (hopen hp))
    (fun _ _ hp ↦ hU₁.heatSol.contDiffAt_space hp)
    (fun _ _ hp ↦ hU₂.heatSol.contDiffAt_space (hopen hp))
    (fun _ _ hp ↦ by
      rw [hU₁.heatSol.heat_eq hp, hU₂.heatSol.heat_eq (hopen hp), sub_self, sub_self])
    (fun t ht hst₁ ↦ ?_) (fun x t hp ↦ ?_)
  · have ht_Ioc : t ∈ Set.Ioc 0 T := ⟨ht.1, ht.2.le⟩
    have hst₂ : 0 < s₂ t := hs₂.pos_on_Ioc ht_Ioc
    exact ⟨-h t, -h t, hU₁.hasDerivWithinAt_zero ht_Ioc hst₁,
      (hU₂.hasDerivWithinAt_zero ht_Ioc hst₂).mono
        (Set.Icc_subset_Icc_right (hs_le t ⟨ht.1.le, ht.2.le⟩)), le_rfl⟩
  · rw [hU₁.heatSol.at_rightBottomBoundary hs₁.at_zero hp]
    exact hU₂_nonneg (hslab (movingHeatRightBottomBoundary_subset_movingHeatBoundary s₁ T hp).1)

/-- Order-reversal property of the Neumann boundary-updating operator: for admissible Stefan
boundaries `s₁ ≤ s₂` on `[0, T]` whose Fixed Boundary Neumann solutions `U₁, U₂` satisfy
`HasHeatDivergenceFlux` with nonnegative inward flux `0 ≤ h` on `(0, T)`, both `stefanUpdateOf` and
`neumannUpdateOp T h` reverse order at every `t ∈ [0, T]`. -/
theorem neumann_reversal {T : ℝ} {s₁ s₂ h : ℝ → ℝ} {U₁ U₂ : ℝ → ℝ → ℝ}
    (hs₁ : IsStefanBoundary T s₁) (hs₂ : IsStefanBoundary T s₂)
    (hs_le : ∀ t ∈ Set.Icc 0 T, s₁ t ≤ s₂ t)
    (hU₁ : IsFixedBoundaryNeumannSol T s₁ h U₁)
    (hU₂ : IsFixedBoundaryNeumannSol T s₂ h U₂)
    (hflux₁ : HasHeatDivergenceFlux T s₁ U₁)
    (hflux₂ : HasHeatDivergenceFlux T s₂ U₂)
    (hh : ∀ t ∈ Set.Ioo 0 T, 0 ≤ h t) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    stefanUpdateOf s₂ U₂ t ≤ stefanUpdateOf s₁ U₁ t ∧
      neumannUpdateOp T h s₂ t ≤ neumannUpdateOp T h s₁ t := by
  have hint_le := spatial_integral_le_of_le_and_nonneg hs₁ hs_le hU₁.heatSol.continuousOn
    hU₂.heatSol.continuousOn (le_of_isFixedBoundaryNeumannSol_le hs₁ hs₂ hs_le hU₁ hU₂ hh)
    (nonneg_of_isFixedBoundaryNeumannSol hs₂ hU₂ hh) ht
  have hrev : stefanUpdateOf s₂ U₂ t ≤ stefanUpdateOf s₁ U₁ t := by
    rw [stefanUpdateOf_eq_modRTransformNeumann hs₁ hU₁ hflux₁ ht,
      stefanUpdateOf_eq_modRTransformNeumann hs₂ hU₂ hflux₂ ht]
    linarith
  refine ⟨hrev, ?_⟩
  rwa [neumannUpdateOp_eq_of_sol hs₁ hU₁ ht, neumannUpdateOp_eq_of_sol hs₂ hU₂ ht]

/-- Continuity on `[0, T]` of `stefanUpdateOf s U` when `s` is an admissible Stefan boundary and
`U` satisfies `HasHeatDivergenceFlux T s U`. -/
theorem continuousOn_stefanUpdateOf {T : ℝ} {s : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (hs : IsStefanBoundary T s) (hflux : HasHeatDivergenceFlux T s U) :
    ContinuousOn (stefanUpdateOf s U) (Set.Icc 0 T) := by
  have hint : IntervalIntegrable (boundaryFluxAt s U) MeasureTheory.volume 0 T :=
    (hflux.intervalIntegrable_right ⟨hs.pos_T.le, le_rfl⟩).neg.congr
      fun z _ ↦ (boundaryFluxAt_def s U z).symm
  have hint_Ioc : MeasureTheory.IntegrableOn (boundaryFluxAt s U) (Set.Ioc 0 T)
      MeasureTheory.volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.pos_T.le).mp hint
  have hint_uIcc : MeasureTheory.IntegrableOn (boundaryFluxAt s U) (Set.uIcc 0 T)
      MeasureTheory.volume := by
    rw [Set.uIcc_of_le hs.pos_T.le]
    exact hint_Ioc.congr_set_ae MeasureTheory.Ioc_ae_eq_Icc.symm
  have hprim := intervalIntegral.continuousOn_primitive_interval hint_uIcc
  rwa [Set.uIcc_of_le hs.pos_T.le] at hprim

/-- Continuity on `[0, T]` of `neumannUpdateOp T h s` when `s` is an admissible Stefan boundary
admitting a Fixed Boundary Neumann solution `U` with `HasHeatDivergenceFlux T s U`. -/
theorem continuousOn_neumannUpdateOp {T : ℝ} {s h : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (hs : IsStefanBoundary T s) (hU : IsFixedBoundaryNeumannSol T s h U)
    (hflux : HasHeatDivergenceFlux T s U) :
    ContinuousOn (neumannUpdateOp T h s) (Set.Icc 0 T) :=
  (continuousOn_stefanUpdateOf hs hflux).congr fun _ ht ↦ neumannUpdateOp_eq_of_sol hs hU ht

/-- Continuity on `[0, T]` of `dirichletUpdateOp T g s` when `s` is an admissible Stefan boundary
admitting a Fixed Boundary Dirichlet solution `U` with `HasHeatDivergenceFlux T s U`. -/
theorem continuousOn_dirichletUpdateOp {T : ℝ} {s g : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (hs : IsStefanBoundary T s) (hU : IsFixedBoundaryDirichletSol T s g U)
    (hflux : HasHeatDivergenceFlux T s U) :
    ContinuousOn (dirichletUpdateOp T g s) (Set.Icc 0 T) :=
  (continuousOn_stefanUpdateOf hs hflux).congr fun _ ht ↦ dirichletUpdateOp_eq_of_sol hs hU ht

end NeumannReversal

/-! ### 2. Modified operator `P^α` and half-averaged sandwich inequalities -/

section ModifiedOperator

/-- Convex-combination boundary-updating operator `P^α(s)(t) = α * R(s)(t) + (1 - α) * s(t)`
averaging an underlying boundary-updating operator `R` with the identity at weight `α`. -/
def modifiedOp (α : ℝ) (R : (ℝ → ℝ) → ℝ → ℝ) (s : ℝ → ℝ) (t : ℝ) : ℝ :=
  α * R s t + (1 - α) * s t

theorem modifiedOp_def (α : ℝ) (R : (ℝ → ℝ) → ℝ → ℝ) (s : ℝ → ℝ) (t : ℝ) :
    modifiedOp α R s t = α * R s t + (1 - α) * s t := rfl

@[simp, grind =]
theorem modifiedOp_apply (α : ℝ) (R : (ℝ → ℝ) → ℝ → ℝ) (s : ℝ → ℝ) (t : ℝ) :
    modifiedOp α R s t = α * R s t + (1 - α) * s t := rfl

/-- At unit weight `α = 1`, `modifiedOp 1 R` reduces to the unaveraged operator `R`. -/
theorem modifiedOp_one (R : (ℝ → ℝ) → ℝ → ℝ) (s : ℝ → ℝ) (t : ℝ) :
    modifiedOp 1 R s t = R s t := by
  simp

/-- At zero weight `α = 0`, `modifiedOp 0 R` reduces to the identity on `s`. -/
theorem modifiedOp_zero (R : (ℝ → ℝ) → ℝ → ℝ) (s : ℝ → ℝ) (t : ℝ) :
    modifiedOp 0 R s t = s t := by
  simp

/-- Pointwise fixed-point equivalence between `modifiedOp α R` and `R` for any nonzero weight
`α ≠ 0`. -/
theorem modifiedOp_fixedPoint_iff {α : ℝ} (hα : α ≠ 0) {R : (ℝ → ℝ) → ℝ → ℝ} {s : ℝ → ℝ}
    {t : ℝ} : modifiedOp α R s t = s t ↔ R s t = s t := by
  rw [modifiedOp_apply]
  constructor <;> intro h
  · have hmul : α * (R s t - s t) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h0 | hsub
    · exact False.elim (hα h0)
    · linarith
  · rw [h]
    ring

/-- Half-averaged sandwich inequalities when `s ≤ sStar` on `[0, T]`: if `(sStar, UStar)` solves
the Neumann Stefan problem with `β ≡ 1` and `(s, U)` solves the Fixed Boundary Neumann problem for
nonnegative inward flux `0 ≤ h` on `(0, T)`, then `modifiedOp (1 / 2) (neumannUpdateOp T h) s`
is sandwiched between `(s + sStar) / 2` and `(neumannUpdateOp T h s + sStar) / 2` on `[0, T]`. -/
theorem halfAveraged_sandwich_of_le {T : ℝ} {h sStar s : ℝ → ℝ} {UStar U : ℝ → ℝ → ℝ}
    (hStar : IsStefanNeumannSol T (fun _ ↦ 1) h sStar UStar)
    (hfluxStar : HasHeatDivergenceFlux T sStar UStar)
    (hs : IsStefanBoundary T s) (hU : IsFixedBoundaryNeumannSol T s h U)
    (hflux : HasHeatDivergenceFlux T s U)
    (hh : ∀ t ∈ Set.Ioo 0 T, 0 ≤ h t)
    (hle : ∀ t ∈ Set.Icc 0 T, s t ≤ sStar t)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    s t - sStar t ≤ (s t - sStar t) / 2 ∧
      (s t - sStar t) / 2 ≤ modifiedOp (1 / 2) (neumannUpdateOp T h) s t - sStar t ∧
      modifiedOp (1 / 2) (neumannUpdateOp T h) s t - sStar t ≤
        (neumannUpdateOp T h s t - sStar t) / 2 ∧
      (neumannUpdateOp T h s t - sStar t) / 2 ≤ neumannUpdateOp T h s t - sStar t := by
  have hfp : neumannUpdateOp T h sStar t = sStar t := by
    rw [neumannUpdateOp_eq_of_sol hStar.boundary hStar.fixedSol ht]
    exact fixedPoint_of_isStefanNeumannSol_one hStar ht
      (hfluxStar.intervalIntegrable_right ht).neg
  have hrev : sStar t ≤ neumannUpdateOp T h s t := by
    rw [← hfp]
    exact (neumann_reversal hs hStar.boundary hle hU hStar.fixedSol hflux hfluxStar hh ht).2
  have hst : s t ≤ sStar t := hle t ht
  rw [modifiedOp_apply]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Mirror half-averaged sandwich inequalities when `sStar ≤ s` on `[0, T]`: under the same PDE
hypotheses with `sStar ≤ s` on `[0, T]`, `modifiedOp (1 / 2) (neumannUpdateOp T h) s - sStar` is
sandwiched between `(neumannUpdateOp T h s - sStar) / 2` and `(s - sStar) / 2` on `[0, T]`. -/
theorem halfAveraged_sandwich_of_ge {T : ℝ} {h sStar s : ℝ → ℝ} {UStar U : ℝ → ℝ → ℝ}
    (hStar : IsStefanNeumannSol T (fun _ ↦ 1) h sStar UStar)
    (hfluxStar : HasHeatDivergenceFlux T sStar UStar)
    (hs : IsStefanBoundary T s) (hU : IsFixedBoundaryNeumannSol T s h U)
    (hflux : HasHeatDivergenceFlux T s U)
    (hh : ∀ t ∈ Set.Ioo 0 T, 0 ≤ h t)
    (hge : ∀ t ∈ Set.Icc 0 T, sStar t ≤ s t)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    neumannUpdateOp T h s t - sStar t ≤ (neumannUpdateOp T h s t - sStar t) / 2 ∧
      (neumannUpdateOp T h s t - sStar t) / 2 ≤
        modifiedOp (1 / 2) (neumannUpdateOp T h) s t - sStar t ∧
      modifiedOp (1 / 2) (neumannUpdateOp T h) s t - sStar t ≤ (s t - sStar t) / 2 ∧
      (s t - sStar t) / 2 ≤ s t - sStar t := by
  have hfp : neumannUpdateOp T h sStar t = sStar t := by
    rw [neumannUpdateOp_eq_of_sol hStar.boundary hStar.fixedSol ht]
    exact fixedPoint_of_isStefanNeumannSol_one hStar ht
      (hfluxStar.intervalIntegrable_right ht).neg
  have hrev : neumannUpdateOp T h s t ≤ sStar t := by
    rw [← hfp]
    exact (neumann_reversal hStar.boundary hs hge hStar.fixedSol hU hfluxStar hflux hh ht).2
  have hst : sStar t ≤ s t := hge t ht
  rw [modifiedOp_apply]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end ModifiedOperator

/-! ### 3. Uniform supremum norm and contraction bounds -/

section ContractionBound

/-- Uniform supremum norm `sup_{t ∈ [0, T]} |f(t)|` of `f : ℝ → ℝ` over `[0, T]`. -/
noncomputable def intervalSupNorm (T : ℝ) (f : ℝ → ℝ) : ℝ :=
  sSup ((fun t ↦ |f t|) '' Set.Icc 0 T)

theorem intervalSupNorm_def (T : ℝ) (f : ℝ → ℝ) :
    intervalSupNorm T f = sSup ((fun t ↦ |f t|) '' Set.Icc 0 T) := rfl

/-- Nonnegativity of `intervalSupNorm T f`. -/
theorem intervalSupNorm_nonneg (T : ℝ) (f : ℝ → ℝ) : 0 ≤ intervalSupNorm T f := by
  rw [intervalSupNorm_def]
  exact Real.sSup_nonneg fun _ ⟨t, _, h⟩ ↦ h ▸ abs_nonneg (f t)

/-- Pointwise upper bound `|f t| ≤ intervalSupNorm T f` for a continuous function `f` on `[0, T]`
at any `t ∈ [0, T]`. -/
theorem abs_apply_le_intervalSupNorm {T : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) : |f t| ≤ intervalSupNorm T f := by
  rw [intervalSupNorm_def]
  have hbdd : BddAbove ((fun τ ↦ |f τ|) '' Set.Icc 0 T) :=
    (isCompact_Icc.image_of_continuousOn (continuous_abs.comp_continuousOn hf)).bddAbove
  exact le_csSup hbdd ⟨t, ht, rfl⟩

/-- Least-upper-bound principle for `intervalSupNorm T f` when `0 ≤ T`: if `|f t| ≤ C` for every
`t ∈ [0, T]`, then `intervalSupNorm T f ≤ C`. -/
theorem intervalSupNorm_le_of_forall {T C : ℝ} {f : ℝ → ℝ} (hT : 0 ≤ T)
    (h : ∀ t ∈ Set.Icc 0 T, |f t| ≤ C) : intervalSupNorm T f ≤ C := by
  rw [intervalSupNorm_def]
  refine csSup_le ⟨|f 0|, 0, ⟨le_rfl, hT⟩, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  exact h t ht

/-- Symmetry of `intervalSupNorm` on differences `f - g` and `g - f`. -/
theorem intervalSupNorm_sub_comm (T : ℝ) (f g : ℝ → ℝ) :
    intervalSupNorm T (fun t ↦ f t - g t) = intervalSupNorm T (fun t ↦ g t - f t) := by
  simp only [intervalSupNorm_def, abs_sub_comm]

/-- Uniform-norm contraction bound for `modifiedOp α R` under order reversal: if `s₁ ≤ s₂` and
`R s₂ ≤ R s₁` on `[0, T]` (`0 ≤ T`) with continuous profiles and Lipschitz bound
`‖R s₁ - R s₂‖ ≤ γ ‖s₁ - s₂‖`, then for every `α ∈ [0, 1]`,
`‖P^α(s₁) - P^α(s₂)‖ ≤ max (α * γ) (1 - α) * ‖s₁ - s₂‖`. -/
theorem modifiedOp_contraction_of_reversal {T γ α : ℝ} {R : (ℝ → ℝ) → ℝ → ℝ} {s₁ s₂ : ℝ → ℝ}
    (hT : 0 ≤ T) (hs₁ : ContinuousOn s₁ (Set.Icc 0 T)) (hs₂ : ContinuousOn s₂ (Set.Icc 0 T))
    (hRs₁ : ContinuousOn (R s₁) (Set.Icc 0 T)) (hRs₂ : ContinuousOn (R s₂) (Set.Icc 0 T))
    (hle : ∀ t ∈ Set.Icc 0 T, s₁ t ≤ s₂ t) (hrev : ∀ t ∈ Set.Icc 0 T, R s₂ t ≤ R s₁ t)
    (hlip : intervalSupNorm T (fun t ↦ R s₁ t - R s₂ t) ≤
      γ * intervalSupNorm T (fun t ↦ s₁ t - s₂ t))
    (hα : α ∈ Set.Icc 0 1) :
    intervalSupNorm T (fun t ↦ modifiedOp α R s₁ t - modifiedOp α R s₂ t) ≤
      max (α * γ) (1 - α) * intervalSupNorm T (fun t ↦ s₁ t - s₂ t) := by
  refine intervalSupNorm_le_of_forall hT fun t ht ↦ ?_
  have hs_le : s₁ t - s₂ t ≤ 0 := sub_nonpos.mpr (hle t ht)
  have hR_ge : 0 ≤ R s₁ t - R s₂ t := sub_nonneg.mpr (hrev t ht)
  have hα0 : 0 ≤ α := hα.1
  have hα1 : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
  have hnorm_s : 0 ≤ intervalSupNorm T (fun τ ↦ s₁ τ - s₂ τ) := intervalSupNorm_nonneg _ _
  have hpt_s : s₂ t - s₁ t ≤ intervalSupNorm T (fun τ ↦ s₁ τ - s₂ τ) := by
    have habs := abs_apply_le_intervalSupNorm (hs₁.sub hs₂) ht
    have hle_abs : s₂ t - s₁ t ≤ |s₁ t - s₂ t| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    exact hle_abs.trans habs
  have hpt_R : R s₁ t - R s₂ t ≤ γ * intervalSupNorm T (fun τ ↦ s₁ τ - s₂ τ) := by
    have habs := abs_apply_le_intervalSupNorm (hRs₁.sub hRs₂) ht
    exact ((le_abs_self _).trans habs).trans hlip
  rw [modifiedOp_apply, modifiedOp_apply, abs_le]
  constructor
  · have hlow : -(max (α * γ) (1 - α) * intervalSupNorm T (fun τ ↦ s₁ τ - s₂ τ)) ≤
        -(1 - α) * (s₂ t - s₁ t) := by
      have h1 : (1 - α) * (s₂ t - s₁ t) ≤
          (1 - α) * intervalSupNorm T (fun τ ↦ s₁ τ - s₂ τ) :=
        mul_le_mul_of_nonneg_left hpt_s hα1
      have h2 : (1 - α) * intervalSupNorm T (fun τ ↦ s₁ τ - s₂ τ) ≤
          max (α * γ) (1 - α) * intervalSupNorm T (fun τ ↦ s₁ τ - s₂ τ) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hnorm_s
      linarith
    have hmid : -(1 - α) * (s₂ t - s₁ t) ≤
        (α * R s₁ t + (1 - α) * s₁ t) - (α * R s₂ t + (1 - α) * s₂ t) := by
      have hmul : 0 ≤ α * (R s₁ t - R s₂ t) := mul_nonneg hα0 hR_ge
      linarith
    exact hlow.trans hmid
  · have hup : (α * R s₁ t + (1 - α) * s₁ t) - (α * R s₂ t + (1 - α) * s₂ t) ≤
        α * (R s₁ t - R s₂ t) := by
      have hmul : (1 - α) * (s₁ t - s₂ t) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα1 hs_le
      linarith
    have h1 : α * (R s₁ t - R s₂ t) ≤ (α * γ) * intervalSupNorm T (fun τ ↦ s₁ τ - s₂ τ) := by
      have hm := mul_le_mul_of_nonneg_left hpt_R hα0
      linarith
    have h2 : (α * γ) * intervalSupNorm T (fun τ ↦ s₁ τ - s₂ τ) ≤
        max (α * γ) (1 - α) * intervalSupNorm T (fun τ ↦ s₁ τ - s₂ τ) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hnorm_s
    exact hup.trans (h1.trans h2)

/-- Exact min-max optimization of `max (α * γ) (1 - α)` over `α ∈ [0, 1]` for `0 ≤ γ`: every
`α ∈ [0, 1]` satisfies `γ / (γ + 1) ≤ max (α * γ) (1 - α)`, with equality attained at
`α = 1 / (γ + 1)`. -/
theorem minmax_max_mul_sub_eq {γ : ℝ} (hγ : 0 ≤ γ) :
    (∀ α ∈ Set.Icc (0 : ℝ) 1, γ / (γ + 1) ≤ max (α * γ) (1 - α)) ∧
      max ((1 / (γ + 1)) * γ) (1 - 1 / (γ + 1)) = γ / (γ + 1) := by
  have hγ1 : 0 < γ + 1 := by linarith
  refine ⟨fun α _ ↦ ?_, ?_⟩
  · rw [div_le_iff₀ hγ1]
    have h1 : α * γ ≤ max (α * γ) (1 - α) := le_max_left _ _
    have h2 : 1 - α ≤ max (α * γ) (1 - α) := le_max_right _ _
    have h3 : γ * (1 - α) ≤ γ * max (α * γ) (1 - α) := mul_le_mul_of_nonneg_left h2 hγ
    linarith
  · have hleft : (1 / (γ + 1)) * γ = γ / (γ + 1) := by ring
    have hright : 1 - 1 / (γ + 1) = γ / (γ + 1) := by
      field_simp [hγ1.ne']
      ring
    rw [hleft, hright, max_self]

/-- Optimal-weight contraction bound at `α = 1 / (γ + 1)` under order reversal and `0 ≤ γ`:
`‖P^{1/(γ+1)}(s₁) - P^{1/(γ+1)}(s₂)‖ ≤ (γ / (γ + 1)) ‖s₁ - s₂‖ ≤ ‖s₁ - s₂‖`. -/
theorem modifiedOp_optimal_contraction_of_reversal {T γ : ℝ} {R : (ℝ → ℝ) → ℝ → ℝ}
    {s₁ s₂ : ℝ → ℝ} (hT : 0 ≤ T)
    (hs₁ : ContinuousOn s₁ (Set.Icc 0 T)) (hs₂ : ContinuousOn s₂ (Set.Icc 0 T))
    (hRs₁ : ContinuousOn (R s₁) (Set.Icc 0 T)) (hRs₂ : ContinuousOn (R s₂) (Set.Icc 0 T))
    (hle : ∀ t ∈ Set.Icc 0 T, s₁ t ≤ s₂ t) (hrev : ∀ t ∈ Set.Icc 0 T, R s₂ t ≤ R s₁ t)
    (hγ : 0 ≤ γ)
    (hlip : intervalSupNorm T (fun t ↦ R s₁ t - R s₂ t) ≤
      γ * intervalSupNorm T (fun t ↦ s₁ t - s₂ t)) :
    intervalSupNorm T (fun t ↦
        modifiedOp (1 / (γ + 1)) R s₁ t - modifiedOp (1 / (γ + 1)) R s₂ t) ≤
      (γ / (γ + 1)) * intervalSupNorm T (fun t ↦ s₁ t - s₂ t) ∧
    (γ / (γ + 1)) * intervalSupNorm T (fun t ↦ s₁ t - s₂ t) ≤
      intervalSupNorm T (fun t ↦ s₁ t - s₂ t) := by
  have hγ1 : 0 < γ + 1 := by linarith
  have hα_mem : 1 / (γ + 1) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hγ1).mpr (by linarith)⟩
  have hbound := modifiedOp_contraction_of_reversal hT hs₁ hs₂ hRs₁ hRs₂ hle hrev hlip hα_mem
  rw [(minmax_max_mul_sub_eq hγ).2] at hbound
  refine ⟨hbound, ?_⟩
  have hfrac : γ / (γ + 1) ≤ 1 := (div_le_one hγ1).mpr (by linarith)
  simpa using mul_le_mul_of_nonneg_right hfrac (intervalSupNorm_nonneg T fun t ↦ s₁ t - s₂ t)

end ContractionBound

/-! ### 4. Dirichlet wall-flux sign, derivative monotonicity, reversal, and PDE contractions -/

section DirichletReversal

/-- Nonnegativity of Fixed Boundary Dirichlet solutions: if `s` is an admissible Stefan boundary
on `[0, T]` and `U` solves the Fixed Boundary Dirichlet problem with `0 ≤ g` on `[0, T]`, then
`0 ≤ U` throughout `movingHeatSlab s T`. -/
theorem nonneg_of_isFixedBoundaryDirichletSol {T : ℝ} {s g : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (hs : IsStefanBoundary T s) (hU : IsFixedBoundaryDirichletSol T s g U)
    (hg : ∀ t ∈ Set.Icc 0 T, 0 ≤ g t) :
    ∀ ⦃x t⦄, (x, t) ∈ movingHeatSlab s T → 0 ≤ U x t := by
  refine ge_of_movingHeat_supersolution hs.continuousOn hU.heatSol.continuousOn
    (fun _ _ hp ↦ hU.heatSol.differentiableAt_time hp)
    (fun _ _ hp ↦ hU.heatSol.contDiffAt_space hp)
    (fun _ _ hp ↦ (hU.heatSol.heat_eq hp).ge) ?_
  intro x t hp
  rw [mem_movingHeatBoundary_iff] at hp
  rcases hp with ⟨ht0, htT, hx0, hxs, ht_eq | hx_eq | hxs_eq⟩
  · dsimp only at ht0 htT hx0 hxs ht_eq
    rw [ht_eq] at hxs ⊢
    rw [le_antisymm (hxs.trans hs.at_zero.le) hx0, hU.heatSol.at_origin]
  · dsimp only at ht0 htT hx_eq
    rw [hx_eq, hU.at_left ⟨ht0, htT⟩]
    exact hg t ⟨ht0, htT⟩
  · dsimp only at ht0 htT hxs_eq
    rw [hxs_eq, hU.heatSol.at_interface ⟨ht0, htT⟩]

/-- Domain-monotonicity comparison for Fixed Boundary Dirichlet solutions: if `s₁ ≤ s₂` on
`[0, T]` are admissible Stefan boundaries and `U₁, U₂` solve the Fixed Boundary Dirichlet problem
on `s₁, s₂` with common nonnegative wall temperature `0 ≤ g` on `[0, T]`, then `U₁ ≤ U₂`
throughout `movingHeatSlab s₁ T`. -/
theorem le_of_isFixedBoundaryDirichletSol_le {T : ℝ} {s₁ s₂ g : ℝ → ℝ} {U₁ U₂ : ℝ → ℝ → ℝ}
    (hs₁ : IsStefanBoundary T s₁) (hs₂ : IsStefanBoundary T s₂)
    (hs_le : ∀ t ∈ Set.Icc 0 T, s₁ t ≤ s₂ t)
    (hU₁ : IsFixedBoundaryDirichletSol T s₁ g U₁)
    (hU₂ : IsFixedBoundaryDirichletSol T s₂ g U₂)
    (hg : ∀ t ∈ Set.Icc 0 T, 0 ≤ g t) :
    ∀ ⦃x t⦄, (x, t) ∈ movingHeatSlab s₁ T → U₁ x t ≤ U₂ x t := by
  have hopen : movingHeatOpen s₁ T ⊆ movingHeatOpen s₂ T :=
    movingHeatOpen_mono fun t ht ↦ hs_le t ⟨ht.1.le, ht.2.le⟩
  have hslab : movingHeatSlab s₁ T ⊆ movingHeatSlab s₂ T := movingHeatSlab_mono hs_le
  have hU₂_nonneg := nonneg_of_isFixedBoundaryDirichletSol hs₂ hU₂ hg
  refine le_of_movingHeat_comparison hs₁.continuousOn hU₁.heatSol.continuousOn
    (hU₂.heatSol.continuousOn.mono hslab)
    (fun _ _ hp ↦ hU₁.heatSol.differentiableAt_time hp)
    (fun _ _ hp ↦ hU₂.heatSol.differentiableAt_time (hopen hp))
    (fun _ _ hp ↦ hU₁.heatSol.contDiffAt_space hp)
    (fun _ _ hp ↦ hU₂.heatSol.contDiffAt_space (hopen hp))
    (fun _ _ hp ↦ by
      rw [hU₁.heatSol.heat_eq hp, hU₂.heatSol.heat_eq (hopen hp), sub_self, sub_self]) ?_
  intro x t hp
  have hp_slab : (x, t) ∈ movingHeatSlab s₂ T :=
    hslab (movingHeatBoundary_subset_movingHeatSlab s₁ T hp)
  rw [mem_movingHeatBoundary_iff] at hp
  rcases hp with ⟨ht0, htT, hx0, hxs, ht_eq | hx_eq | hxs_eq⟩
  · dsimp only at ht0 htT hx0 hxs ht_eq
    rw [ht_eq] at hxs ⊢
    rw [le_antisymm (hxs.trans hs₁.at_zero.le) hx0, hU₁.heatSol.at_origin, hU₂.heatSol.at_origin]
  · dsimp only at ht0 htT hx_eq
    rw [hx_eq, hU₁.at_left ⟨ht0, htT⟩, hU₂.at_left ⟨ht0, htT⟩]
  · dsimp only at ht0 htT hxs_eq
    have hnonneg : 0 ≤ U₂ x t := hU₂_nonneg hp_slab
    rw [hxs_eq] at hnonneg ⊢
    rwa [hU₁.heatSol.at_interface ⟨ht0, htT⟩]

/-- Nonpositivity of the left-wall spatial derivative for Fixed Boundary Dirichlet solutions: if
`g` is nonnegative and nondecreasing on `[0, T]`, then `U_x(0, t) ≤ 0` for every `t ∈ (0, T]`. -/
theorem dirichlet_deriv_zero_nonpos {T : ℝ} {s g : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (hs : IsStefanBoundary T s) (hU : IsFixedBoundaryDirichletSol T s g U)
    (hg_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ g t) (hg_mono : MonotoneOn g (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Ioc 0 T) :
    derivWithin (fun y ↦ U y t) (Set.Icc 0 (s t)) 0 ≤ 0 := by
  have hst : 0 < s t := hs.pos_on_Ioc ht
  have ht_Icc : t ∈ Set.Icc 0 T := ⟨ht.1.le, ht.2⟩
  have hopen_t : movingHeatOpen s t ⊆ movingHeatOpen s T :=
    fun _ hp ↦ ⟨hp.1, hp.2.1.trans_le ht.2, hp.2.2⟩
  have hslab_t : movingHeatSlab s t ⊆ movingHeatSlab s T := movingHeatSlab_mono_time ht.2
  have hmax : ∀ ⦃x τ⦄, (x, τ) ∈ movingHeatSlab s t → U x τ ≤ g t := by
    refine le_of_movingHeat_subsolution
      (hs.continuousOn.mono (Set.Icc_subset_Icc_right ht.2))
      (hU.heatSol.continuousOn.mono hslab_t)
      (fun _ _ hp ↦ hU.heatSol.differentiableAt_time (hopen_t hp))
      (fun _ _ hp ↦ hU.heatSol.contDiffAt_space (hopen_t hp))
      (fun _ _ hp ↦ (hU.heatSol.heat_eq (hopen_t hp)).le) ?_
    intro x τ hp
    rw [mem_movingHeatBoundary_iff] at hp
    rcases hp with ⟨hτ0, hτt, hx0, hxs, hτ_eq | hx_eq | hxs_eq⟩
    · dsimp only at hτ0 hτt hx0 hxs hτ_eq
      rw [hτ_eq] at hxs ⊢
      rw [le_antisymm (hxs.trans hs.at_zero.le) hx0, hU.heatSol.at_origin]
      exact hg_nonneg t ht_Icc
    · dsimp only at hτ0 hτt hx_eq
      rw [hx_eq, hU.at_left ⟨hτ0, hτt.trans ht.2⟩]
      exact hg_mono ⟨hτ0, hτt.trans ht.2⟩ ht_Icc hτt
    · dsimp only at hτ0 hτt hxs_eq
      rw [hxs_eq, hU.heatSol.at_interface ⟨hτ0, hτt.trans ht.2⟩]
      exact hg_nonneg t ht_Icc
  refine hasDerivWithinAt_zero_nonpos_of_le_on_Icc hst (fun y hy ↦ ?_)
    (hU.heatSol.hasDerivWithinAt_zero_of_mem_Ioc ht hst)
  rw [hU.at_left ht_Icc]
  exact hmax (mem_movingHeatSlab_iff.mpr ⟨ht.1.le, le_rfl, hy.1, hy.2⟩)

/-- Left-wall spatial-derivative monotonicity for Fixed Boundary Dirichlet solutions: if
`s₁ ≤ s₂` on `[0, T]` are admissible Stefan boundaries and `U₁, U₂` solve the Fixed Boundary
Dirichlet problem with common nonnegative wall temperature `0 ≤ g` on `[0, T]`, then `U₁ ≤ U₂` on
`movingHeatSlab s₁ T` and `U₁_x(0, t) ≤ U₂_x(0, t)` for every `t ∈ (0, T]`. -/
theorem dirichlet_deriv_zero_mono {T : ℝ} {s₁ s₂ g : ℝ → ℝ} {U₁ U₂ : ℝ → ℝ → ℝ}
    (hs₁ : IsStefanBoundary T s₁) (hs₂ : IsStefanBoundary T s₂)
    (hs_le : ∀ t ∈ Set.Icc 0 T, s₁ t ≤ s₂ t)
    (hU₁ : IsFixedBoundaryDirichletSol T s₁ g U₁)
    (hU₂ : IsFixedBoundaryDirichletSol T s₂ g U₂)
    (hg : ∀ t ∈ Set.Icc 0 T, 0 ≤ g t) :
    (∀ ⦃x t⦄, (x, t) ∈ movingHeatSlab s₁ T → U₁ x t ≤ U₂ x t) ∧
      ∀ t ∈ Set.Ioc 0 T,
        derivWithin (fun y ↦ U₁ y t) (Set.Icc 0 (s₁ t)) 0 ≤
          derivWithin (fun y ↦ U₂ y t) (Set.Icc 0 (s₂ t)) 0 := by
  have hcomp := le_of_isFixedBoundaryDirichletSol_le hs₁ hs₂ hs_le hU₁ hU₂ hg
  refine ⟨hcomp, fun t ht ↦ ?_⟩
  have ht_Icc : t ∈ Set.Icc 0 T := ⟨ht.1.le, ht.2⟩
  have hst₁ : 0 < s₁ t := hs₁.pos_on_Ioc ht
  have hst₂ : 0 < s₂ t := hs₂.pos_on_Ioc ht
  exact hasDerivWithinAt_zero_le_of_le_on_Icc hst₁
    ((hU₁.at_left ht_Icc).trans (hU₂.at_left ht_Icc).symm)
    (fun x hx ↦ hcomp (mem_movingHeatSlab_iff.mpr ⟨ht.1.le, ht.2, hx.1, hx.2⟩))
    (hU₁.heatSol.hasDerivWithinAt_zero_of_mem_Ioc ht hst₁)
    ((hU₂.heatSol.hasDerivWithinAt_zero_of_mem_Ioc ht hst₂).mono
      (Set.Icc_subset_Icc_right (hs_le t ht_Icc)))

/-- Order-reversal property of the Dirichlet boundary-updating operator: for admissible Stefan
boundaries `s₁ ≤ s₂` on `[0, T]` whose Fixed Boundary Dirichlet solutions `U₁, U₂` satisfy
`HasHeatDivergenceFlux` with nonnegative wall temperature `0 ≤ g` on `[0, T]`, both
`stefanUpdateOf` and `dirichletUpdateOp T g` reverse order at every `t ∈ [0, T]`. -/
theorem dirichlet_reversal {T : ℝ} {s₁ s₂ g : ℝ → ℝ} {U₁ U₂ : ℝ → ℝ → ℝ}
    (hs₁ : IsStefanBoundary T s₁) (hs₂ : IsStefanBoundary T s₂)
    (hs_le : ∀ t ∈ Set.Icc 0 T, s₁ t ≤ s₂ t)
    (hU₁ : IsFixedBoundaryDirichletSol T s₁ g U₁)
    (hU₂ : IsFixedBoundaryDirichletSol T s₂ g U₂)
    (hflux₁ : HasHeatDivergenceFlux T s₁ U₁)
    (hflux₂ : HasHeatDivergenceFlux T s₂ U₂)
    (hg : ∀ t ∈ Set.Icc 0 T, 0 ≤ g t) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    stefanUpdateOf s₂ U₂ t ≤ stefanUpdateOf s₁ U₁ t ∧
      dirichletUpdateOp T g s₂ t ≤ dirichletUpdateOp T g s₁ t := by
  obtain ⟨hcomp, hderiv_mono⟩ := dirichlet_deriv_zero_mono hs₁ hs₂ hs_le hU₁ hU₂ hg
  have hwall_le :
      (∫ z in (0 : ℝ)..t, derivWithin (fun y ↦ U₁ y z) (Set.Icc 0 (s₁ z)) 0) ≤
        ∫ z in (0 : ℝ)..t, derivWithin (fun y ↦ U₂ y z) (Set.Icc 0 (s₂ z)) 0 := by
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
    exact MeasureTheory.setIntegral_mono_on
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp (hflux₁.intervalIntegrable_left ht))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp (hflux₂.intervalIntegrable_left ht))
      measurableSet_Ioc fun z hz ↦ hderiv_mono z ⟨hz.1, hz.2.trans ht.2⟩
  have hspat_le := spatial_integral_le_of_le_and_nonneg hs₁ hs_le hU₁.heatSol.continuousOn
    hU₂.heatSol.continuousOn hcomp (nonneg_of_isFixedBoundaryDirichletSol hs₂ hU₂ hg) ht
  have hrev : stefanUpdateOf s₂ U₂ t ≤ stefanUpdateOf s₁ U₁ t := by
    rw [stefanUpdateOf_eq_modRTransform hs₁ hU₁.heatSol hflux₁ ht,
      stefanUpdateOf_eq_modRTransform hs₂ hU₂.heatSol hflux₂ ht]
    linarith
  refine ⟨hrev, ?_⟩
  rwa [dirichletUpdateOp_eq_of_sol hs₁ hU₁ ht, dirichletUpdateOp_eq_of_sol hs₂ hU₂ ht]

/-- Instantiated uniform-norm contraction bound for the modified Neumann operator
`modifiedOp α (neumannUpdateOp T h)`, discharging both order reversal and operator continuity from
the Fixed Boundary Neumann PDE hypotheses. -/
theorem neumannModifiedOp_contraction {T γ : ℝ} {s₁ s₂ h : ℝ → ℝ} {U₁ U₂ : ℝ → ℝ → ℝ}
    (hs₁ : IsStefanBoundary T s₁) (hs₂ : IsStefanBoundary T s₂)
    (hs_le : ∀ t ∈ Set.Icc 0 T, s₁ t ≤ s₂ t)
    (hU₁ : IsFixedBoundaryNeumannSol T s₁ h U₁)
    (hU₂ : IsFixedBoundaryNeumannSol T s₂ h U₂)
    (hflux₁ : HasHeatDivergenceFlux T s₁ U₁)
    (hflux₂ : HasHeatDivergenceFlux T s₂ U₂)
    (hh : ∀ t ∈ Set.Ioo 0 T, 0 ≤ h t) (hγ : 0 ≤ γ)
    (hlip : intervalSupNorm T (fun t ↦ neumannUpdateOp T h s₁ t - neumannUpdateOp T h s₂ t) ≤
      γ * intervalSupNorm T (fun t ↦ s₁ t - s₂ t)) :
    (∀ α ∈ Set.Icc (0 : ℝ) 1,
      intervalSupNorm T (fun t ↦
          modifiedOp α (neumannUpdateOp T h) s₁ t -
            modifiedOp α (neumannUpdateOp T h) s₂ t) ≤
        max (α * γ) (1 - α) * intervalSupNorm T (fun t ↦ s₁ t - s₂ t)) ∧
    intervalSupNorm T (fun t ↦
        modifiedOp (1 / (γ + 1)) (neumannUpdateOp T h) s₁ t -
          modifiedOp (1 / (γ + 1)) (neumannUpdateOp T h) s₂ t) ≤
      (γ / (γ + 1)) * intervalSupNorm T (fun t ↦ s₁ t - s₂ t) ∧
    (γ / (γ + 1)) * intervalSupNorm T (fun t ↦ s₁ t - s₂ t) ≤
      intervalSupNorm T (fun t ↦ s₁ t - s₂ t) := by
  have hRs₁ := continuousOn_neumannUpdateOp hs₁ hU₁ hflux₁
  have hRs₂ := continuousOn_neumannUpdateOp hs₂ hU₂ hflux₂
  have hrev : ∀ t ∈ Set.Icc 0 T, neumannUpdateOp T h s₂ t ≤ neumannUpdateOp T h s₁ t :=
    fun _ ht ↦ (neumann_reversal hs₁ hs₂ hs_le hU₁ hU₂ hflux₁ hflux₂ hh ht).2
  exact ⟨fun _ hα ↦ modifiedOp_contraction_of_reversal hs₁.pos_T.le hs₁.continuousOn
      hs₂.continuousOn hRs₁ hRs₂ hs_le hrev hlip hα,
    modifiedOp_optimal_contraction_of_reversal hs₁.pos_T.le hs₁.continuousOn hs₂.continuousOn
      hRs₁ hRs₂ hs_le hrev hγ hlip⟩

/-- Instantiated uniform-norm contraction bound for the modified Dirichlet operator
`modifiedOp α (dirichletUpdateOp T g)`, discharging both order reversal and operator continuity
from the Fixed Boundary Dirichlet PDE hypotheses. -/
theorem dirichletModifiedOp_contraction {T γ : ℝ} {s₁ s₂ g : ℝ → ℝ} {U₁ U₂ : ℝ → ℝ → ℝ}
    (hs₁ : IsStefanBoundary T s₁) (hs₂ : IsStefanBoundary T s₂)
    (hs_le : ∀ t ∈ Set.Icc 0 T, s₁ t ≤ s₂ t)
    (hU₁ : IsFixedBoundaryDirichletSol T s₁ g U₁)
    (hU₂ : IsFixedBoundaryDirichletSol T s₂ g U₂)
    (hflux₁ : HasHeatDivergenceFlux T s₁ U₁)
    (hflux₂ : HasHeatDivergenceFlux T s₂ U₂)
    (hg : ∀ t ∈ Set.Icc 0 T, 0 ≤ g t) (hγ : 0 ≤ γ)
    (hlip : intervalSupNorm T (fun t ↦ dirichletUpdateOp T g s₁ t - dirichletUpdateOp T g s₂ t) ≤
      γ * intervalSupNorm T (fun t ↦ s₁ t - s₂ t)) :
    (∀ α ∈ Set.Icc (0 : ℝ) 1,
      intervalSupNorm T (fun t ↦
          modifiedOp α (dirichletUpdateOp T g) s₁ t -
            modifiedOp α (dirichletUpdateOp T g) s₂ t) ≤
        max (α * γ) (1 - α) * intervalSupNorm T (fun t ↦ s₁ t - s₂ t)) ∧
    intervalSupNorm T (fun t ↦
        modifiedOp (1 / (γ + 1)) (dirichletUpdateOp T g) s₁ t -
          modifiedOp (1 / (γ + 1)) (dirichletUpdateOp T g) s₂ t) ≤
      (γ / (γ + 1)) * intervalSupNorm T (fun t ↦ s₁ t - s₂ t) ∧
    (γ / (γ + 1)) * intervalSupNorm T (fun t ↦ s₁ t - s₂ t) ≤
      intervalSupNorm T (fun t ↦ s₁ t - s₂ t) := by
  have hRs₁ := continuousOn_dirichletUpdateOp hs₁ hU₁ hflux₁
  have hRs₂ := continuousOn_dirichletUpdateOp hs₂ hU₂ hflux₂
  have hrev : ∀ t ∈ Set.Icc 0 T, dirichletUpdateOp T g s₂ t ≤ dirichletUpdateOp T g s₁ t :=
    fun _ ht ↦ (dirichlet_reversal hs₁ hs₂ hs_le hU₁ hU₂ hflux₁ hflux₂ hg ht).2
  exact ⟨fun _ hα ↦ modifiedOp_contraction_of_reversal hs₁.pos_T.le hs₁.continuousOn
      hs₂.continuousOn hRs₁ hRs₂ hs_le hrev hlip hα,
    modifiedOp_optimal_contraction_of_reversal hs₁.pos_T.le hs₁.continuousOn hs₂.continuousOn
      hRs₁ hRs₂ hs_le hrev hγ hlip⟩

end DirichletReversal

/-! ### 5. Boundary Immobilization composite trapezoidal update rule -/

section TrapezoidalUpdate

/-- Unit-spacing composite trapezoidal quadrature sum `∑_{j=0}^{n-1} (v_j + v_{j+1}) / 2` over `n`
subintervals with nodal values `v 0, …, v n`. -/
noncomputable def trapzIntegral (n : ℕ) (v : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, (v j + v (j + 1)) / 2

theorem trapzIntegral_def (n : ℕ) (v : ℕ → ℝ) :
    trapzIntegral n v = ∑ j ∈ Finset.range n, (v j + v (j + 1)) / 2 := rfl

@[simp, grind =]
theorem trapzIntegral_zero (v : ℕ → ℝ) : trapzIntegral 0 v = 0 := by
  simp [trapzIntegral_def]

/-- One-step recurrence for `trapzIntegral` over `n + 1` subintervals. -/
theorem trapzIntegral_succ (n : ℕ) (v : ℕ → ℝ) :
    trapzIntegral (n + 1) v = trapzIntegral n v + (v n + v (n + 1)) / 2 :=
  Finset.sum_range_succ _ n

/-- Exactness of `trapzIntegral` on constant sequences. -/
theorem trapzIntegral_const (n : ℕ) (c : ℝ) : trapzIntegral n (fun _ ↦ c) = n * c := by
  rw [trapzIntegral_def]
  simp

/-- Additivity of `trapzIntegral` in the nodal sequence. -/
theorem trapzIntegral_add (n : ℕ) (u v : ℕ → ℝ) :
    trapzIntegral n (fun j ↦ u j + v j) = trapzIntegral n u + trapzIntegral n v := by
  rw [trapzIntegral_def, trapzIntegral_def, trapzIntegral_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Scalar homogeneity of `trapzIntegral`. -/
theorem trapzIntegral_const_mul (n : ℕ) (c : ℝ) (v : ℕ → ℝ) :
    trapzIntegral n (fun j ↦ c * v j) = c * trapzIntegral n v := by
  rw [trapzIntegral_def, trapzIntegral_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Negation equivariance of `trapzIntegral`. -/
theorem trapzIntegral_neg (n : ℕ) (v : ℕ → ℝ) :
    trapzIntegral n (fun j ↦ -v j) = -trapzIntegral n v := by
  simpa using trapzIntegral_const_mul n (-1) v

/-- Nonnegativity of `trapzIntegral n v` when `v j ≥ 0` for all `j ≤ n`. -/
theorem trapzIntegral_nonneg {n : ℕ} {v : ℕ → ℝ} (hv : ∀ j ≤ n, 0 ≤ v j) :
    0 ≤ trapzIntegral n v := by
  rw [trapzIntegral_def]
  refine Finset.sum_nonneg fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  exact div_nonneg (add_nonneg (hv j ( Nat.le_of_lt hj)) (hv (j + 1) hj)) two_pos.le

/-- Monotonicity of `trapzIntegral n` with respect to pointwise order on `{0, …, n}`. -/
theorem trapzIntegral_mono {n : ℕ} {u v : ℕ → ℝ} (h : ∀ j ≤ n, u j ≤ v j) :
    trapzIntegral n u ≤ trapzIntegral n v := by
  rw [trapzIntegral_def, trapzIntegral_def]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have h1 := h j (Nat.le_of_lt hj)
  have h2 := h (j + 1) hj
  linarith

/-- Discrete Boundary Immobilization trapezoidal boundary update
`-dt * trapzIntegral i hVec - dx * sVec i * trapzIntegral N (fun j ↦ F j i)` matching the literal
Neumann convention `U_x(0, t) = h(t)` in the discrete divergence transform. -/
noncomputable def bimTrapzUpdate (N : ℕ) (dx dt : ℝ) (hVec sVec : ℕ → ℝ) (F : ℕ → ℕ → ℝ)
    (i : ℕ) : ℝ :=
  -dt * trapzIntegral i hVec - dx * sVec i * trapzIntegral N (fun j ↦ F j i)

theorem bimTrapzUpdate_def (N : ℕ) (dx dt : ℝ) (hVec sVec : ℕ → ℝ) (F : ℕ → ℕ → ℝ) (i : ℕ) :
    bimTrapzUpdate N dx dt hVec sVec F i =
      -dt * trapzIntegral i hVec - dx * sVec i * trapzIntegral N (fun j ↦ F j i) := rfl

@[simp, grind =]
theorem bimTrapzUpdate_apply (N : ℕ) (dx dt : ℝ) (hVec sVec : ℕ → ℝ) (F : ℕ → ℕ → ℝ) (i : ℕ) :
    bimTrapzUpdate N dx dt hVec sVec F i =
      -dt * trapzIntegral i hVec - dx * sVec i * trapzIntegral N (fun j ↦ F j i) := rfl

/-- Preservation of `s(0) = 0` under `bimTrapzUpdate`: if `sVec 0 = 0`, then
`bimTrapzUpdate N dx dt hVec sVec F 0 = 0`. -/
theorem bimTrapzUpdate_zero_of_zero {N : ℕ} {dx dt : ℝ} {hVec sVec : ℕ → ℝ} {F : ℕ → ℕ → ℝ}
    (hs0 : sVec 0 = 0) : bimTrapzUpdate N dx dt hVec sVec F 0 = 0 := by
  simp [hs0]

/-- Physical inward-flux Boundary Immobilization trapezoidal boundary update
`dt * trapzIntegral i hVec - dx * sVec i * trapzIntegral N (fun j ↦ F j i)` discretizing
`(∫₀^{t_i} h(z) dz) - s(t_i) ∫₀¹ F(ξ, t_i) dξ` under `-U_x(0, t) = h(t)`. -/
noncomputable def bimInwardTrapzUpdate (N : ℕ) (dx dt : ℝ) (hVec sVec : ℕ → ℝ)
    (F : ℕ → ℕ → ℝ) (i : ℕ) : ℝ :=
  dt * trapzIntegral i hVec - dx * sVec i * trapzIntegral N (fun j ↦ F j i)

theorem bimInwardTrapzUpdate_def (N : ℕ) (dx dt : ℝ) (hVec sVec : ℕ → ℝ) (F : ℕ → ℕ → ℝ)
    (i : ℕ) :
    bimInwardTrapzUpdate N dx dt hVec sVec F i =
      dt * trapzIntegral i hVec - dx * sVec i * trapzIntegral N (fun j ↦ F j i) := rfl

@[simp, grind =]
theorem bimInwardTrapzUpdate_apply (N : ℕ) (dx dt : ℝ) (hVec sVec : ℕ → ℝ) (F : ℕ → ℕ → ℝ)
    (i : ℕ) :
    bimInwardTrapzUpdate N dx dt hVec sVec F i =
      dt * trapzIntegral i hVec - dx * sVec i * trapzIntegral N (fun j ↦ F j i) := rfl

/-- Sign-flip equivalence between the inward-flux trapezoidal update `bimInwardTrapzUpdate` and
the literal pseudocode formula `bimTrapzUpdate` applied to `-hVec`. -/
theorem bimInwardTrapzUpdate_eq_bimTrapzUpdate_neg (N : ℕ) (dx dt : ℝ) (hVec sVec : ℕ → ℝ)
    (F : ℕ → ℕ → ℝ) (i : ℕ) :
    bimInwardTrapzUpdate N dx dt hVec sVec F i =
      bimTrapzUpdate N dx dt (fun k ↦ -hVec k) sVec F i := by
  rw [bimInwardTrapzUpdate_apply, bimTrapzUpdate_apply, trapzIntegral_neg]
  ring

/-- Preservation of `s(0) = 0` under `bimInwardTrapzUpdate`: if `sVec 0 = 0`, then
`bimInwardTrapzUpdate N dx dt hVec sVec F 0 = 0`. -/
theorem bimInwardTrapzUpdate_zero_of_zero {N : ℕ} {dx dt : ℝ} {hVec sVec : ℕ → ℝ}
    {F : ℕ → ℕ → ℝ} (hs0 : sVec 0 = 0) : bimInwardTrapzUpdate N dx dt hVec sVec F 0 = 0 := by
  simp [hs0]

/-- Discrete order-reversal property of `bimInwardTrapzUpdate`: when `0 ≤ dx`, `0 ≤ s₁ i ≤ s₂ i`,
and `0 ≤ F₁ j i ≤ F₂ j i` for all spatial nodes `j ≤ N`, the updated boundary satisfies
`bimInwardTrapzUpdate N dx dt hVec s₂ F₂ i ≤ bimInwardTrapzUpdate N dx dt hVec s₁ F₁ i`. -/
theorem bimInwardTrapzUpdate_antitone {N i : ℕ} {dx dt : ℝ} {hVec s₁ s₂ : ℕ → ℝ}
    {F₁ F₂ : ℕ → ℕ → ℝ} (hdx : 0 ≤ dx) (hs₁ : 0 ≤ s₁ i) (hs_le : s₁ i ≤ s₂ i)
    (hF₁ : ∀ j ≤ N, 0 ≤ F₁ j i) (hF_le : ∀ j ≤ N, F₁ j i ≤ F₂ j i) :
    bimInwardTrapzUpdate N dx dt hVec s₂ F₂ i ≤ bimInwardTrapzUpdate N dx dt hVec s₁ F₁ i := by
  have hI₁_nonneg : 0 ≤ trapzIntegral N (fun j ↦ F₁ j i) := trapzIntegral_nonneg hF₁
  have hI_le : trapzIntegral N (fun j ↦ F₁ j i) ≤ trapzIntegral N (fun j ↦ F₂ j i) :=
    trapzIntegral_mono hF_le
  have hprod : dx * s₁ i * trapzIntegral N (fun j ↦ F₁ j i) ≤
      dx * s₂ i * trapzIntegral N (fun j ↦ F₂ j i) := by
    have hdx1 : 0 ≤ dx * s₁ i := mul_nonneg hdx hs₁
    have hdx_le : dx * s₁ i ≤ dx * s₂ i := mul_le_mul_of_nonneg_left hs_le hdx
    exact mul_le_mul hdx_le hI_le hI₁_nonneg (hdx1.trans hdx_le)
  rw [bimInwardTrapzUpdate_apply, bimInwardTrapzUpdate_apply]
  linarith

end TrapezoidalUpdate

/-! ### 6. Curved-interface analytical PDE witnesses for Neumann and Dirichlet reversal -/

section PDEWitnesses

/-- Analytical solution `U₁(x, t) = exp(t - x) - 1 - (1 / 2) * (exp t * cosh x - 1)` of the
one-dimensional heat equation having the same inward Neumann flux `h(t) = exp t` at `x = 0` as
`exactStefanU`, vanishing along the curved interface `neumannPerturbedS₁`. -/
noncomputable def neumannPerturbedU₁ (x t : ℝ) : ℝ :=
  Real.exp (t - x) - 1 - (1 / 2 : ℝ) * (Real.exp t * Real.cosh x - 1)

theorem neumannPerturbedU₁_def (x t : ℝ) :
    neumannPerturbedU₁ x t =
      Real.exp (t - x) - 1 - (1 / 2 : ℝ) * (Real.exp t * Real.cosh x - 1) := rfl

@[simp, grind =]
theorem neumannPerturbedU₁_apply (x t : ℝ) :
    neumannPerturbedU₁ x t =
      Real.exp (t - x) - 1 - (1 / 2 : ℝ) * (Real.exp t * Real.cosh x - 1) := rfl

/-- Curved moving interface `s₁(t) = log(-exp(-t) + sqrt(exp(-2 * t) + 3))` strictly below
`exactStefanS(t) = t` on `(0, 1]` along which `neumannPerturbedU₁` vanishes identically. -/
noncomputable def neumannPerturbedS₁ (t : ℝ) : ℝ :=
  Real.log (-Real.exp (-t) + Real.sqrt (Real.exp (-2 * t) + 3))

theorem neumannPerturbedS₁_def (t : ℝ) :
    neumannPerturbedS₁ t =
      Real.log (-Real.exp (-t) + Real.sqrt (Real.exp (-2 * t) + 3)) := rfl

@[simp, grind =]
theorem neumannPerturbedS₁_apply (t : ℝ) :
    neumannPerturbedS₁ t =
      Real.log (-Real.exp (-t) + Real.sqrt (Real.exp (-2 * t) + 3)) := rfl

private lemma exp_neg_two_mul (t : ℝ) : Real.exp (-2 * t) = Real.exp (-t) ^ 2 := by
  rw [sq, ← Real.exp_add]
  ring_nf

private lemma neumannPerturbed_arg_pos (t : ℝ) :
    0 < -Real.exp (-t) + Real.sqrt (Real.exp (-2 * t) + 3) := by
  have ha_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have hlt : Real.exp (-t) ^ 2 < Real.exp (-2 * t) + 3 := by
    rw [exp_neg_two_mul]
    linarith
  have hsqrt : Real.exp (-t) < Real.sqrt (Real.exp (-2 * t) + 3) := by
    rw [← Real.sqrt_sq ha_pos.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt
  linarith

private lemma neumannPerturbed_quad (t : ℝ) :
    let w := -Real.exp (-t) + Real.sqrt (Real.exp (-2 * t) + 3)
    w ^ 2 + 2 * Real.exp (-t) * w - 3 = 0 := by
  intro w
  have hrad_nonneg : 0 ≤ Real.exp (-2 * t) + 3 := by positivity
  have hsq : (w + Real.exp (-t)) ^ 2 = Real.exp (-2 * t) + 3 := by
    have hw : w + Real.exp (-t) = Real.sqrt (Real.exp (-2 * t) + 3) := by
      dsimp only [w]
      ring
    rw [hw, Real.sq_sqrt hrad_nonneg]
  calc
    w ^ 2 + 2 * Real.exp (-t) * w - 3
      = (w + Real.exp (-t)) ^ 2 - Real.exp (-t) ^ 2 - 3 := by ring
    _ = (Real.exp (-2 * t) + 3) - Real.exp (-2 * t) - 3 := by rw [hsq, exp_neg_two_mul]
    _ = 0 := by ring

/-- Strict bounds `0 < neumannPerturbedS₁ t < exactStefanS t` for all `t ∈ (0, 1]`. -/
theorem neumannPerturbedS₁_lt_exactStefanS {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    0 < neumannPerturbedS₁ t ∧ neumannPerturbedS₁ t < exactStefanS t := by
  have ha_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have ha_lt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht.1)
  have het_gt : 1 < Real.exp (2 * t) := Real.one_lt_exp_iff.mpr (by linarith [ht.1])
  have hw_pos := neumannPerturbed_arg_pos t
  constructor
  · rw [neumannPerturbedS₁_apply]
    refine Real.log_pos ?_
    have hlt_sq : (Real.exp (-t) + 1) ^ 2 < Real.exp (-2 * t) + 3 := by
      rw [exp_neg_two_mul]
      nlinarith
    have hsqrt : Real.exp (-t) + 1 < Real.sqrt (Real.exp (-2 * t) + 3) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.exp (-t) + 1)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt_sq
    linarith
  · rw [neumannPerturbedS₁_apply, exactStefanS_apply, Real.log_lt_iff_lt_exp hw_pos]
    have hprod1 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
    have hprod2 : Real.exp t ^ 2 = Real.exp (2 * t) := by rw [sq, ← Real.exp_add]; ring_nf
    have hlt_sq : Real.exp (-2 * t) + 3 < (Real.exp t + Real.exp (-t)) ^ 2 := by
      calc
        Real.exp (-2 * t) + 3 < Real.exp (-t) ^ 2 + 2 + Real.exp (2 * t) := by
          rw [exp_neg_two_mul]
          linarith
        _ = Real.exp (2 * t) + 2 * (Real.exp t * Real.exp (-t)) + Real.exp (-t) ^ 2 := by
          rw [hprod1]
          ring
        _ = (Real.exp t + Real.exp (-t)) ^ 2 := by
          rw [add_sq, hprod2]
          ring
    have hsqrt : Real.sqrt (Real.exp (-2 * t) + 3) < Real.exp t + Real.exp (-t) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.exp t + Real.exp (-t))]
      exact Real.sqrt_lt_sqrt (by positivity) hlt_sq
    linarith

/-- `neumannPerturbedS₁` is an admissible Stefan boundary on `[0, 1]`. -/
theorem isStefanBoundary_neumannPerturbedS₁ : IsStefanBoundary 1 neumannPerturbedS₁ := by
  have hcd : ContDiff ℝ 1 neumannPerturbedS₁ := by
    change ContDiff ℝ 1 (fun t : ℝ ↦ Real.log (-Real.exp (-t) + Real.sqrt (Real.exp (-2 * t) + 3)))
    refine ContDiff.log ?_ fun t ↦ (neumannPerturbed_arg_pos t).ne'
    refine ContDiff.add (by fun_prop) (ContDiff.sqrt (by fun_prop) fun t ↦ ?_)
    positivity
  refine ⟨zero_lt_one, ?_, hcd.continuous.continuousOn,
    fun _ ht ↦ (neumannPerturbedS₁_lt_exactStefanS ht).1, hcd.contDiffOn⟩
  have hrad : Real.exp (-2 * (0 : ℝ)) + 3 = 2 ^ 2 := by
    simp only [mul_zero, Real.exp_zero]
    norm_num
  rw [neumannPerturbedS₁_apply, hrad, Real.sqrt_sq (by norm_num), neg_zero, Real.exp_zero]
  norm_num

private lemma hasDerivAt_neumannPerturbedU₁_space (x t : ℝ) :
    HasDerivAt (fun y ↦ neumannPerturbedU₁ y t)
      (-Real.exp (t - x) - (1 / 2 : ℝ) * Real.exp t * Real.sinh x) x := by
  have h1 : HasDerivAt (fun y ↦ Real.exp (t - y) - 1) (-Real.exp (t - x)) x := by
    have hsub : HasDerivAt (fun y ↦ t - y) (-1) x := by
      simpa using (hasDerivAt_const x t).fun_sub (hasDerivAt_id x)
    simpa using hsub.exp.sub_const (1 : ℝ)
  have h2 : HasDerivAt (fun y ↦ (1 / 2 : ℝ) * (Real.exp t * Real.cosh y - 1))
      ((1 / 2 : ℝ) * Real.exp t * Real.sinh x) x := by
    have hc : HasDerivAt (fun y ↦ Real.exp t * Real.cosh y - 1)
        (Real.exp t * Real.sinh x) x :=
      ((Real.hasDerivAt_cosh x).const_mul (Real.exp t)).sub_const 1
    simpa [mul_assoc] using hc.const_mul (1 / 2 : ℝ)
  exact h1.fun_sub h2

private lemma deriv_deriv_neumannPerturbedU₁_space (x t : ℝ) :
    deriv (fun y ↦ deriv (fun z ↦ neumannPerturbedU₁ z t) y) x =
      Real.exp (t - x) - (1 / 2 : ℝ) * Real.exp t * Real.cosh x := by
  have hd1 : (fun y ↦ deriv (fun z ↦ neumannPerturbedU₁ z t) y) =
      fun y ↦ -Real.exp (t - y) - (1 / 2 : ℝ) * Real.exp t * Real.sinh y :=
    funext fun y ↦ (hasDerivAt_neumannPerturbedU₁_space y t).deriv
  have hd2 : HasDerivAt
      (fun y ↦ -Real.exp (t - y) - (1 / 2 : ℝ) * Real.exp t * Real.sinh y)
      (Real.exp (t - x) - (1 / 2 : ℝ) * Real.exp t * Real.cosh x) x := by
    have hsub : HasDerivAt (fun y ↦ t - y) (-1) x := by
      simpa using (hasDerivAt_const x t).fun_sub (hasDerivAt_id x)
    have he : HasDerivAt (fun y ↦ -Real.exp (t - y)) (Real.exp (t - x)) x := by
      simpa using hsub.exp.fun_neg
    have hs : HasDerivAt (fun y ↦ (1 / 2 : ℝ) * Real.exp t * Real.sinh y)
        ((1 / 2 : ℝ) * Real.exp t * Real.cosh x) x := by
      simpa [mul_assoc] using (Real.hasDerivAt_sinh x).const_mul ((1 / 2 : ℝ) * Real.exp t)
    exact he.fun_sub hs
  rw [hd1, hd2.deriv]

private lemma derivWithin_neumannPerturbedU₁_Icc {t x : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (hx : x ∈ Set.Icc 0 (neumannPerturbedS₁ t)) :
    derivWithin (fun y ↦ neumannPerturbedU₁ y t) (Set.Icc 0 (neumannPerturbedS₁ t)) x =
      -Real.exp (t - x) - (1 / 2 : ℝ) * Real.exp t * Real.sinh x := by
  have hst := (neumannPerturbedS₁_lt_exactStefanS ht).1
  exact (hasDerivAt_neumannPerturbedU₁_space x t).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc hst x hx)

/-- `neumannPerturbedU₁` solves the Fixed Boundary Neumann problem on `neumannPerturbedS₁` over
`[0, 1]` with inward flux `Real.exp`. -/
theorem isFixedBoundaryNeumannSol_neumannPerturbedU₁ :
    IsFixedBoundaryNeumannSol 1 neumannPerturbedS₁ Real.exp neumannPerturbedU₁ := by
  refine ⟨⟨?_, by simp, fun t _ ↦ ?_, ?_, ?_⟩, fun t ht ↦ ?_⟩
  · have huc : Continuous (Function.uncurry neumannPerturbedU₁) := by
      change Continuous (fun p : ℝ × ℝ ↦
        Real.exp (p.2 - p.1) - 1 - (1 / 2 : ℝ) * (Real.exp p.2 * Real.cosh p.1 - 1))
      fun_prop
    exact huc.continuousOn
  · let w := -Real.exp (-t) + Real.sqrt (Real.exp (-2 * t) + 3)
    have hw_pos : 0 < w := neumannPerturbed_arg_pos t
    have hquad : w ^ 2 + 2 * Real.exp (-t) * w - 3 = 0 := neumannPerturbed_quad t
    have hexp_s : Real.exp (neumannPerturbedS₁ t) = w := Real.exp_log hw_pos
    have hexp_neg_s : Real.exp (-neumannPerturbedS₁ t) = w⁻¹ := by
      rw [Real.exp_neg, hexp_s]
    have hexp_sub : Real.exp (t - neumannPerturbedS₁ t) = Real.exp t * w⁻¹ := by
      rw [sub_eq_add_neg, Real.exp_add, hexp_neg_s]
    have hprod : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
    rw [neumannPerturbedU₁_apply, Real.cosh_eq, hexp_sub, hexp_s, hexp_neg_s]
    have hw_ne : w ≠ 0 := hw_pos.ne'
    calc
      Real.exp t * w⁻¹ - 1 - 1 / 2 * (Real.exp t * ((w + w⁻¹) / 2) - 1)
        = -(Real.exp t * (w ^ 2 - 3) + 2 * w) / (4 * w) := by
            field_simp [hw_ne]
            ring
      _ = -(Real.exp t * (w ^ 2 + 2 * Real.exp (-t) * w - 3)) / (4 * w) := by
            have hlin : Real.exp t * (w ^ 2 + 2 * Real.exp (-t) * w - 3) =
                Real.exp t * (w ^ 2 - 3) + 2 * w := by
              calc
                Real.exp t * (w ^ 2 + 2 * Real.exp (-t) * w - 3)
                  = Real.exp t * (w ^ 2 - 3) + 2 * (Real.exp t * Real.exp (-t)) * w := by ring
                _ = Real.exp t * (w ^ 2 - 3) + 2 * w := by rw [hprod]; ring
            rw [hlin]
      _ = 0 := by simp [hquad]
  · intro x t _
    have hdt : HasDerivAt (fun τ ↦ neumannPerturbedU₁ x τ)
        (Real.exp (t - x) - (1 / 2 : ℝ) * Real.exp t * Real.cosh x) t := by
      have h1 : HasDerivAt (fun τ ↦ Real.exp (τ - x) - 1) (Real.exp (t - x)) t := by
        have hsub : HasDerivAt (fun τ ↦ τ - x) 1 t := by
          simpa using (hasDerivAt_id t).sub_const x
        simpa using hsub.exp.sub_const (1 : ℝ)
      have h2 : HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * (Real.exp τ * Real.cosh x - 1))
          ((1 / 2 : ℝ) * Real.exp t * Real.cosh x) t := by
        have he : HasDerivAt (fun τ ↦ Real.exp τ * Real.cosh x - 1)
            (Real.exp t * Real.cosh x) t :=
          ((Real.hasDerivAt_exp t).mul_const (Real.cosh x)).sub_const 1
        simpa [mul_assoc] using he.const_mul (1 / 2 : ℝ)
      exact h1.fun_sub h2
    have hcd : ContDiff ℝ 2 (fun y ↦ neumannPerturbedU₁ y t) := by
      change ContDiff ℝ 2 (fun y ↦
        Real.exp (t - y) - 1 - (1 / 2 : ℝ) * (Real.exp t * Real.cosh y - 1))
      fun_prop
    exact ⟨hdt.differentiableAt, hcd.contDiffAt,
      by rw [deriv_deriv_neumannPerturbedU₁_space, hdt.deriv]⟩
  · intro t ht
    refine ⟨fun x _ ↦
      (hasDerivAt_neumannPerturbedU₁_space x t).differentiableAt.differentiableWithinAt, ?_⟩
    have hcongr : Set.EqOn
        (fun x ↦ derivWithin (fun y ↦ neumannPerturbedU₁ y t) (Set.Icc 0 (neumannPerturbedS₁ t)) x)
        (fun x ↦ -Real.exp (t - x) - (1 / 2 : ℝ) * Real.exp t * Real.sinh x)
        (Set.Icc 0 (neumannPerturbedS₁ t)) :=
      fun _ hx ↦ derivWithin_neumannPerturbedU₁_Icc ht hx
    exact (Continuous.continuousOn (by fun_prop)).congr hcongr
  · have hdu := derivWithin_neumannPerturbedU₁_Icc ht
      ⟨le_rfl, (neumannPerturbedS₁_lt_exactStefanS ht).1.le⟩
    rw [hdu]
    simp

/-- Divergence-flux regularity holds for `(neumannPerturbedS₁, neumannPerturbedU₁)` on `[0, 1]`. -/
theorem hasHeatDivergenceFlux_neumannPerturbedU₁ :
    HasHeatDivergenceFlux 1 neumannPerturbedS₁ neumannPerturbedU₁ := by
  refine ⟨⟨fun x t ↦ Real.exp (t - x) - (1 / 2 : ℝ) * Real.exp t * Real.cosh x, ?_,
    fun x t _ ↦ (deriv_deriv_neumannPerturbedU₁_space x t).symm⟩, fun t ht ↦ ⟨?_, ?_⟩⟩
  · have huc : Continuous (Function.uncurry fun x t : ℝ ↦
        Real.exp (t - x) - (1 / 2 : ℝ) * Real.exp t * Real.cosh x) := by
      change Continuous (fun p : ℝ × ℝ ↦
        Real.exp (p.2 - p.1) - (1 / 2 : ℝ) * Real.exp p.2 * Real.cosh p.1)
      fun_prop
    exact huc.continuousOn
  · have hs_cont : ContinuousOn neumannPerturbedS₁ (Set.Icc 0 t) :=
      isStefanBoundary_neumannPerturbedS₁.continuousOn.mono (Set.Icc_subset_Icc_right ht.2)
    have hcont : ContinuousOn
        (fun z ↦ -Real.exp (z - neumannPerturbedS₁ z) -
          (1 / 2 : ℝ) * Real.exp z * Real.sinh (neumannPerturbedS₁ z)) (Set.Icc 0 t) :=
      ((Real.continuous_exp.comp_continuousOn (continuousOn_id.sub hs_cont)).neg).sub
        (((continuousOn_const.mul (Real.continuous_exp.comp_continuousOn continuousOn_id))).mul
          (Real.continuous_sinh.comp_continuousOn hs_cont))
    refine (hcont.intervalIntegrable_of_Icc ht.1).congr fun z hz ↦ ?_
    rw [Set.uIoc_of_le ht.1] at hz
    have hz_Ioc : z ∈ Set.Ioc (0 : ℝ) 1 := ⟨hz.1, hz.2.trans ht.2⟩
    exact (derivWithin_neumannPerturbedU₁_Icc hz_Ioc
      ⟨(neumannPerturbedS₁_lt_exactStefanS hz_Ioc).1.le, le_rfl⟩).symm
  · have hcont : ContinuousOn (fun z ↦ -Real.exp z) (Set.Icc 0 t) := by fun_prop
    refine (hcont.intervalIntegrable_of_Icc ht.1).congr fun z hz ↦ ?_
    rw [Set.uIoc_of_le ht.1] at hz
    have hz_Ioc : z ∈ Set.Ioc (0 : ℝ) 1 := ⟨hz.1, hz.2.trans ht.2⟩
    have hdu := derivWithin_neumannPerturbedU₁_Icc hz_Ioc
      ⟨le_rfl, (neumannPerturbedS₁_lt_exactStefanS hz_Ioc).1.le⟩
    simp only [sub_zero, Real.sinh_zero, mul_zero] at hdu
    exact hdu.symm

/-- Concrete intended-domain PDE witness for `neumann_reversal` and `halfAveraged_sandwich_of_le`
comparing the curved interface `(neumannPerturbedS₁, neumannPerturbedU₁)` against the exact Stefan
solution `(exactStefanS, exactStefanU)` on `[0, 1]` with inward flux `h = Real.exp`. -/
theorem neumann_reversal_and_sandwich_witness :
    (∀ t ∈ Set.Ioc (0 : ℝ) 1,
      0 < neumannPerturbedS₁ t ∧ neumannPerturbedS₁ t < exactStefanS t) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      exactStefanS t ≤ neumannUpdateOp 1 Real.exp neumannPerturbedS₁ t ∧
      neumannPerturbedS₁ t - exactStefanS t ≤ (neumannPerturbedS₁ t - exactStefanS t) / 2 ∧
      (neumannPerturbedS₁ t - exactStefanS t) / 2 ≤
        modifiedOp (1 / 2) (neumannUpdateOp 1 Real.exp) neumannPerturbedS₁ t - exactStefanS t ∧
      modifiedOp (1 / 2) (neumannUpdateOp 1 Real.exp) neumannPerturbedS₁ t - exactStefanS t ≤
        (neumannUpdateOp 1 Real.exp neumannPerturbedS₁ t - exactStefanS t) / 2) := by
  have hStar := isStefanNeumannSol_exactStefan zero_lt_one
  have hfluxStar := hasHeatDivergenceFlux_exactStefan 1
  have hs₁ := isStefanBoundary_neumannPerturbedS₁
  have hU₁ := isFixedBoundaryNeumannSol_neumannPerturbedU₁
  have hflux₁ := hasHeatDivergenceFlux_neumannPerturbedU₁
  have hs_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, neumannPerturbedS₁ t ≤ exactStefanS t := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [hs₁.at_zero, hStar.boundary.at_zero]
    · exact (neumannPerturbedS₁_lt_exactStefanS ⟨ht_pos, ht.2⟩).2.le
  have hh : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ Real.exp t := fun t _ ↦ (Real.exp_pos t).le
  refine ⟨fun _ ht ↦ neumannPerturbedS₁_lt_exactStefanS ht, fun t ht ↦ ?_⟩
  have hrev := (neumann_reversal hs₁ hStar.boundary hs_le hU₁ hStar.fixedSol hflux₁ hfluxStar
    hh ht).2
  rw [neumannUpdateOp_exactStefan zero_lt_one ht] at hrev
  have hsand := halfAveraged_sandwich_of_le hStar hfluxStar hs₁ hU₁ hflux₁ hh hs_le ht
  exact ⟨hrev, hsand.1, hsand.2.1, hsand.2.2.1⟩

/-- Analytical solution `U₁^D(x, t) = exp(t - x) - 1 - (1 / 2) * exp t * sinh x` of the
one-dimensional heat equation having the same Dirichlet wall temperature `g(t) = exp t - 1` at
`x = 0` as `exactStefanU`, vanishing along the curved interface `dirichletPerturbedS₁`. -/
noncomputable def dirichletPerturbedU₁ (x t : ℝ) : ℝ :=
  Real.exp (t - x) - 1 - (1 / 2 : ℝ) * Real.exp t * Real.sinh x

theorem dirichletPerturbedU₁_def (x t : ℝ) :
    dirichletPerturbedU₁ x t =
      Real.exp (t - x) - 1 - (1 / 2 : ℝ) * Real.exp t * Real.sinh x := rfl

@[simp, grind =]
theorem dirichletPerturbedU₁_apply (x t : ℝ) :
    dirichletPerturbedU₁ x t =
      Real.exp (t - x) - 1 - (1 / 2 : ℝ) * Real.exp t * Real.sinh x := rfl

/-- Curved moving interface `s₁^D(t) = log(-2 * exp(-t) + sqrt(4 * exp(-2 * t) + 5))` strictly
below `exactStefanS(t) = t` on `(0, 1]` along which `dirichletPerturbedU₁` vanishes identically. -/
noncomputable def dirichletPerturbedS₁ (t : ℝ) : ℝ :=
  Real.log (-2 * Real.exp (-t) + Real.sqrt (4 * Real.exp (-2 * t) + 5))

theorem dirichletPerturbedS₁_def (t : ℝ) :
    dirichletPerturbedS₁ t =
      Real.log (-2 * Real.exp (-t) + Real.sqrt (4 * Real.exp (-2 * t) + 5)) := rfl

@[simp, grind =]
theorem dirichletPerturbedS₁_apply (t : ℝ) :
    dirichletPerturbedS₁ t =
      Real.log (-2 * Real.exp (-t) + Real.sqrt (4 * Real.exp (-2 * t) + 5)) := rfl

private lemma dirichletPerturbed_arg_pos (t : ℝ) :
    0 < -2 * Real.exp (-t) + Real.sqrt (4 * Real.exp (-2 * t) + 5) := by
  have ha_pos : 0 < 2 * Real.exp (-t) := by positivity
  have hlt : (2 * Real.exp (-t)) ^ 2 < 4 * Real.exp (-2 * t) + 5 := by
    rw [mul_pow, exp_neg_two_mul]
    linarith
  have hsqrt : 2 * Real.exp (-t) < Real.sqrt (4 * Real.exp (-2 * t) + 5) := by
    rw [← Real.sqrt_sq ha_pos.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt
  linarith

private lemma dirichletPerturbed_quad (t : ℝ) :
    let v := -2 * Real.exp (-t) + Real.sqrt (4 * Real.exp (-2 * t) + 5)
    v ^ 2 + 4 * Real.exp (-t) * v - 5 = 0 := by
  intro v
  have hrad_nonneg : 0 ≤ 4 * Real.exp (-2 * t) + 5 := by positivity
  have hsq : (v + 2 * Real.exp (-t)) ^ 2 = 4 * Real.exp (-2 * t) + 5 := by
    have hv : v + 2 * Real.exp (-t) = Real.sqrt (4 * Real.exp (-2 * t) + 5) := by
      dsimp only [v]
      ring
    rw [hv, Real.sq_sqrt hrad_nonneg]
  calc
    v ^ 2 + 4 * Real.exp (-t) * v - 5
      = (v + 2 * Real.exp (-t)) ^ 2 - 4 * Real.exp (-t) ^ 2 - 5 := by ring
    _ = (4 * Real.exp (-2 * t) + 5) - 4 * Real.exp (-2 * t) - 5 := by rw [hsq, exp_neg_two_mul]
    _ = 0 := by ring

/-- Strict bounds `0 < dirichletPerturbedS₁ t < exactStefanS t` for all `t ∈ (0, 1]`. -/
theorem dirichletPerturbedS₁_lt_exactStefanS {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    0 < dirichletPerturbedS₁ t ∧ dirichletPerturbedS₁ t < exactStefanS t := by
  have ha_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have ha_lt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht.1)
  have het_gt : 1 < Real.exp (2 * t) := Real.one_lt_exp_iff.mpr (by linarith [ht.1])
  have hv_pos := dirichletPerturbed_arg_pos t
  constructor
  · rw [dirichletPerturbedS₁_apply]
    refine Real.log_pos ?_
    have hlt_sq : (2 * Real.exp (-t) + 1) ^ 2 < 4 * Real.exp (-2 * t) + 5 := by
      rw [exp_neg_two_mul]
      nlinarith
    have hsqrt : 2 * Real.exp (-t) + 1 < Real.sqrt (4 * Real.exp (-2 * t) + 5) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.exp (-t) + 1)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt_sq
    linarith
  · rw [dirichletPerturbedS₁_apply, exactStefanS_apply, Real.log_lt_iff_lt_exp hv_pos]
    have hprod1 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
    have hprod2 : Real.exp t ^ 2 = Real.exp (2 * t) := by rw [sq, ← Real.exp_add]; ring_nf
    have hlt_sq : 4 * Real.exp (-2 * t) + 5 < (Real.exp t + 2 * Real.exp (-t)) ^ 2 := by
      calc
        4 * Real.exp (-2 * t) + 5 < 4 * Real.exp (-t) ^ 2 + 4 + Real.exp (2 * t) := by
          rw [exp_neg_two_mul]
          linarith
        _ = (Real.exp t + 2 * Real.exp (-t)) ^ 2 := by
          rw [add_sq, hprod2]
          calc
            4 * Real.exp (-t) ^ 2 + 4 + Real.exp (2 * t)
              = Real.exp (2 * t) + 4 * (Real.exp t * Real.exp (-t)) +
                  (2 * Real.exp (-t)) ^ 2 := by rw [hprod1]; ring
            _ = Real.exp (2 * t) + 2 * Real.exp t * (2 * Real.exp (-t)) +
                  (2 * Real.exp (-t)) ^ 2 := by ring
    have hsqrt : Real.sqrt (4 * Real.exp (-2 * t) + 5) < Real.exp t + 2 * Real.exp (-t) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.exp t + 2 * Real.exp (-t))]
      exact Real.sqrt_lt_sqrt (by positivity) hlt_sq
    linarith

/-- `dirichletPerturbedS₁` is an admissible Stefan boundary on `[0, 1]`. -/
theorem isStefanBoundary_dirichletPerturbedS₁ : IsStefanBoundary 1 dirichletPerturbedS₁ := by
  have hcd : ContDiff ℝ 1 dirichletPerturbedS₁ := by
    change ContDiff ℝ 1 (fun t : ℝ ↦
      Real.log (-2 * Real.exp (-t) + Real.sqrt (4 * Real.exp (-2 * t) + 5)))
    refine ContDiff.log ?_ fun t ↦ (dirichletPerturbed_arg_pos t).ne'
    refine ContDiff.add (by fun_prop) (ContDiff.sqrt (by fun_prop) fun t ↦ ?_)
    positivity
  refine ⟨zero_lt_one, ?_, hcd.continuous.continuousOn,
    fun _ ht ↦ (dirichletPerturbedS₁_lt_exactStefanS ht).1, hcd.contDiffOn⟩
  have hrad : 4 * Real.exp (-2 * (0 : ℝ)) + 5 = 3 ^ 2 := by
    simp only [mul_zero, Real.exp_zero]
    norm_num
  rw [dirichletPerturbedS₁_apply, hrad, Real.sqrt_sq (by norm_num), neg_zero, Real.exp_zero]
  norm_num

private lemma hasDerivAt_dirichletPerturbedU₁_space (x t : ℝ) :
    HasDerivAt (fun y ↦ dirichletPerturbedU₁ y t)
      (-Real.exp (t - x) - (1 / 2 : ℝ) * Real.exp t * Real.cosh x) x := by
  have h1 : HasDerivAt (fun y ↦ Real.exp (t - y) - 1) (-Real.exp (t - x)) x := by
    have hsub : HasDerivAt (fun y ↦ t - y) (-1) x := by
      simpa using (hasDerivAt_const x t).fun_sub (hasDerivAt_id x)
    simpa using hsub.exp.sub_const (1 : ℝ)
  have h2 : HasDerivAt (fun y ↦ (1 / 2 : ℝ) * Real.exp t * Real.sinh y)
      ((1 / 2 : ℝ) * Real.exp t * Real.cosh x) x := by
    simpa [mul_assoc] using (Real.hasDerivAt_sinh x).const_mul ((1 / 2 : ℝ) * Real.exp t)
  exact h1.fun_sub h2

private lemma deriv_deriv_dirichletPerturbedU₁_space (x t : ℝ) :
    deriv (fun y ↦ deriv (fun z ↦ dirichletPerturbedU₁ z t) y) x =
      Real.exp (t - x) - (1 / 2 : ℝ) * Real.exp t * Real.sinh x := by
  have hd1 : (fun y ↦ deriv (fun z ↦ dirichletPerturbedU₁ z t) y) =
      fun y ↦ -Real.exp (t - y) - (1 / 2 : ℝ) * Real.exp t * Real.cosh y :=
    funext fun y ↦ (hasDerivAt_dirichletPerturbedU₁_space y t).deriv
  have hd2 : HasDerivAt
      (fun y ↦ -Real.exp (t - y) - (1 / 2 : ℝ) * Real.exp t * Real.cosh y)
      (Real.exp (t - x) - (1 / 2 : ℝ) * Real.exp t * Real.sinh x) x := by
    have hsub : HasDerivAt (fun y ↦ t - y) (-1) x := by
      simpa using (hasDerivAt_const x t).fun_sub (hasDerivAt_id x)
    have he : HasDerivAt (fun y ↦ -Real.exp (t - y)) (Real.exp (t - x)) x := by
      simpa using hsub.exp.fun_neg
    have hc : HasDerivAt (fun y ↦ (1 / 2 : ℝ) * Real.exp t * Real.cosh y)
        ((1 / 2 : ℝ) * Real.exp t * Real.sinh x) x := by
      simpa [mul_assoc] using (Real.hasDerivAt_cosh x).const_mul ((1 / 2 : ℝ) * Real.exp t)
    exact he.fun_sub hc
  rw [hd1, hd2.deriv]

private lemma derivWithin_dirichletPerturbedU₁_Icc {t x : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (hx : x ∈ Set.Icc 0 (dirichletPerturbedS₁ t)) :
    derivWithin (fun y ↦ dirichletPerturbedU₁ y t) (Set.Icc 0 (dirichletPerturbedS₁ t)) x =
      -Real.exp (t - x) - (1 / 2 : ℝ) * Real.exp t * Real.cosh x := by
  have hst := (dirichletPerturbedS₁_lt_exactStefanS ht).1
  exact (hasDerivAt_dirichletPerturbedU₁_space x t).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc hst x hx)

/-- `dirichletPerturbedU₁` solves the Fixed Boundary Dirichlet problem on `dirichletPerturbedS₁`
over `[0, 1]` with wall temperature `g(τ) = Real.exp τ - 1`. -/
theorem isFixedBoundaryDirichletSol_dirichletPerturbedU₁ :
    IsFixedBoundaryDirichletSol 1 dirichletPerturbedS₁ (fun τ ↦ Real.exp τ - 1)
      dirichletPerturbedU₁ := by
  refine ⟨⟨?_, by simp, fun t _ ↦ ?_, ?_, ?_⟩, fun t _ ↦ by simp⟩
  · have huc : Continuous (Function.uncurry dirichletPerturbedU₁) := by
      change Continuous (fun p : ℝ × ℝ ↦
        Real.exp (p.2 - p.1) - 1 - (1 / 2 : ℝ) * Real.exp p.2 * Real.sinh p.1)
      fun_prop
    exact huc.continuousOn
  · let v := -2 * Real.exp (-t) + Real.sqrt (4 * Real.exp (-2 * t) + 5)
    have hv_pos : 0 < v := dirichletPerturbed_arg_pos t
    have hquad : v ^ 2 + 4 * Real.exp (-t) * v - 5 = 0 := dirichletPerturbed_quad t
    have hexp_s : Real.exp (dirichletPerturbedS₁ t) = v := Real.exp_log hv_pos
    have hexp_neg_s : Real.exp (-dirichletPerturbedS₁ t) = v⁻¹ := by
      rw [Real.exp_neg, hexp_s]
    have hexp_sub : Real.exp (t - dirichletPerturbedS₁ t) = Real.exp t * v⁻¹ := by
      rw [sub_eq_add_neg, Real.exp_add, hexp_neg_s]
    have hprod : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
    rw [dirichletPerturbedU₁_apply, Real.sinh_eq, hexp_sub, hexp_s, hexp_neg_s]
    have hv_ne : v ≠ 0 := hv_pos.ne'
    calc
      Real.exp t * v⁻¹ - 1 - 1 / 2 * Real.exp t * ((v - v⁻¹) / 2)
        = -(Real.exp t * (v ^ 2 - 5) + 4 * v) / (4 * v) := by
            field_simp [hv_ne]
            ring
      _ = -(Real.exp t * (v ^ 2 + 4 * Real.exp (-t) * v - 5)) / (4 * v) := by
            have hlin : Real.exp t * (v ^ 2 + 4 * Real.exp (-t) * v - 5) =
                Real.exp t * (v ^ 2 - 5) + 4 * v := by
              calc
                Real.exp t * (v ^ 2 + 4 * Real.exp (-t) * v - 5)
                  = Real.exp t * (v ^ 2 - 5) + 4 * (Real.exp t * Real.exp (-t)) * v := by ring
                _ = Real.exp t * (v ^ 2 - 5) + 4 * v := by rw [hprod]; ring
            rw [hlin]
      _ = 0 := by simp [hquad]
  · intro x t _
    have hdt : HasDerivAt (fun τ ↦ dirichletPerturbedU₁ x τ)
        (Real.exp (t - x) - (1 / 2 : ℝ) * Real.exp t * Real.sinh x) t := by
      have h1 : HasDerivAt (fun τ ↦ Real.exp (τ - x) - 1) (Real.exp (t - x)) t := by
        have hsub : HasDerivAt (fun τ ↦ τ - x) 1 t := by
          simpa using (hasDerivAt_id t).sub_const x
        simpa using hsub.exp.sub_const (1 : ℝ)
      have h2 : HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * Real.exp τ * Real.sinh x)
          ((1 / 2 : ℝ) * Real.exp t * Real.sinh x) t := by
        have he := (Real.hasDerivAt_exp t).const_mul (1 / 2 : ℝ)
        simpa [mul_assoc] using he.mul_const (Real.sinh x)
      exact h1.fun_sub h2
    have hcd : ContDiff ℝ 2 (fun y ↦ dirichletPerturbedU₁ y t) := by
      change ContDiff ℝ 2 (fun y ↦
        Real.exp (t - y) - 1 - (1 / 2 : ℝ) * Real.exp t * Real.sinh y)
      fun_prop
    exact ⟨hdt.differentiableAt, hcd.contDiffAt,
      by rw [deriv_deriv_dirichletPerturbedU₁_space, hdt.deriv]⟩
  · intro t ht
    refine ⟨fun x _ ↦
      (hasDerivAt_dirichletPerturbedU₁_space x t).differentiableAt.differentiableWithinAt, ?_⟩
    have hcongr : Set.EqOn
        (fun x ↦ derivWithin (fun y ↦ dirichletPerturbedU₁ y t)
          (Set.Icc 0 (dirichletPerturbedS₁ t)) x)
        (fun x ↦ -Real.exp (t - x) - (1 / 2 : ℝ) * Real.exp t * Real.cosh x)
        (Set.Icc 0 (dirichletPerturbedS₁ t)) :=
      fun _ hx ↦ derivWithin_dirichletPerturbedU₁_Icc ht hx
    exact (Continuous.continuousOn (by fun_prop)).congr hcongr

/-- Divergence-flux regularity holds for `(dirichletPerturbedS₁, dirichletPerturbedU₁)` on
`[0, 1]`. -/
theorem hasHeatDivergenceFlux_dirichletPerturbedU₁ :
    HasHeatDivergenceFlux 1 dirichletPerturbedS₁ dirichletPerturbedU₁ := by
  refine ⟨⟨fun x t ↦ Real.exp (t - x) - (1 / 2 : ℝ) * Real.exp t * Real.sinh x, ?_,
    fun x t _ ↦ (deriv_deriv_dirichletPerturbedU₁_space x t).symm⟩, fun t ht ↦ ⟨?_, ?_⟩⟩
  · have huc : Continuous (Function.uncurry fun x t : ℝ ↦
        Real.exp (t - x) - (1 / 2 : ℝ) * Real.exp t * Real.sinh x) := by
      change Continuous (fun p : ℝ × ℝ ↦
        Real.exp (p.2 - p.1) - (1 / 2 : ℝ) * Real.exp p.2 * Real.sinh p.1)
      fun_prop
    exact huc.continuousOn
  · have hs_cont : ContinuousOn dirichletPerturbedS₁ (Set.Icc 0 t) :=
      isStefanBoundary_dirichletPerturbedS₁.continuousOn.mono (Set.Icc_subset_Icc_right ht.2)
    have hcont : ContinuousOn
        (fun z ↦ -Real.exp (z - dirichletPerturbedS₁ z) -
          (1 / 2 : ℝ) * Real.exp z * Real.cosh (dirichletPerturbedS₁ z)) (Set.Icc 0 t) :=
      ((Real.continuous_exp.comp_continuousOn (continuousOn_id.sub hs_cont)).neg).sub
        (((continuousOn_const.mul (Real.continuous_exp.comp_continuousOn continuousOn_id))).mul
          (Real.continuous_cosh.comp_continuousOn hs_cont))
    refine (hcont.intervalIntegrable_of_Icc ht.1).congr fun z hz ↦ ?_
    rw [Set.uIoc_of_le ht.1] at hz
    have hz_Ioc : z ∈ Set.Ioc (0 : ℝ) 1 := ⟨hz.1, hz.2.trans ht.2⟩
    exact (derivWithin_dirichletPerturbedU₁_Icc hz_Ioc
      ⟨(dirichletPerturbedS₁_lt_exactStefanS hz_Ioc).1.le, le_rfl⟩).symm
  · have hcont : ContinuousOn (fun z ↦ -(3 / 2 : ℝ) * Real.exp z) (Set.Icc 0 t) := by fun_prop
    refine (hcont.intervalIntegrable_of_Icc ht.1).congr fun z hz ↦ ?_
    rw [Set.uIoc_of_le ht.1] at hz
    have hz_Ioc : z ∈ Set.Ioc (0 : ℝ) 1 := ⟨hz.1, hz.2.trans ht.2⟩
    have hdu := derivWithin_dirichletPerturbedU₁_Icc hz_Ioc
      ⟨le_rfl, (dirichletPerturbedS₁_lt_exactStefanS hz_Ioc).1.le⟩
    rw [hdu, sub_zero, Real.cosh_zero]
    ring

/-- Concrete intended-domain PDE witness instantiating `dirichlet_deriv_zero_nonpos`,
`dirichlet_deriv_zero_mono`, and `dirichlet_reversal` on the curved interface
`(dirichletPerturbedS₁, dirichletPerturbedU₁)` versus `(exactStefanS, exactStefanU)` on `[0, 1]`
with wall temperature `g(τ) = Real.exp τ - 1`. -/
theorem dirichlet_reversal_and_deriv_witness :
    (∀ t ∈ Set.Ioc (0 : ℝ) 1,
      0 < dirichletPerturbedS₁ t ∧ dirichletPerturbedS₁ t < exactStefanS t ∧
      derivWithin (fun y ↦ dirichletPerturbedU₁ y t) (Set.Icc 0 (dirichletPerturbedS₁ t)) 0 ≤
        derivWithin (fun y ↦ exactStefanU y t) (Set.Icc 0 (exactStefanS t)) 0 ∧
      derivWithin (fun y ↦ exactStefanU y t) (Set.Icc 0 (exactStefanS t)) 0 ≤ 0) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      exactStefanS t ≤
        dirichletUpdateOp 1 (fun τ ↦ Real.exp τ - 1) dirichletPerturbedS₁ t) := by
  have hStar := isStefanDirichletSol_exactStefan zero_lt_one
  have hfluxStar := hasHeatDivergenceFlux_exactStefan 1
  have hs₁ := isStefanBoundary_dirichletPerturbedS₁
  have hU₁ := isFixedBoundaryDirichletSol_dirichletPerturbedU₁
  have hflux₁ := hasHeatDivergenceFlux_dirichletPerturbedU₁
  have hs_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, dirichletPerturbedS₁ t ≤ exactStefanS t := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [hs₁.at_zero, hStar.boundary.at_zero]
    · exact (dirichletPerturbedS₁_lt_exactStefanS ⟨ht_pos, ht.2⟩).2.le
  have hg_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ Real.exp t - 1 :=
    fun _ ht ↦ sub_nonneg.mpr (Real.one_le_exp ht.1)
  have hg_mono : MonotoneOn (fun τ ↦ Real.exp τ - 1) (Set.Icc 0 1) :=
    fun _ _ _ _ hab ↦ sub_le_sub_right (Real.exp_le_exp.mpr hab) 1
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hlt := dirichletPerturbedS₁_lt_exactStefanS ht
    refine ⟨hlt.1, hlt.2,
      (dirichlet_deriv_zero_mono hs₁ hStar.boundary hs_le hU₁ hStar.fixedSol hg_nonneg).2 t ht,
      dirichlet_deriv_zero_nonpos hStar.boundary hStar.fixedSol hg_nonneg hg_mono ht⟩
  · have hrev := (dirichlet_reversal hs₁ hStar.boundary hs_le hU₁ hStar.fixedSol hflux₁
      hfluxStar hg_nonneg ht).2
    rwa [dirichletUpdateOp_exactStefan zero_lt_one ht] at hrev

end PDEWitnesses

end Papers.arxiv_2202_06418
