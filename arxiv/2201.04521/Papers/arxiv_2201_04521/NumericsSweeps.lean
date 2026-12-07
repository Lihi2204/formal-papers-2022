module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mallory E. Gaspard, Alexander Vladimirsky,
   "Optimal Driving Under Traffic Signal Uncertainty", arXiv:2201.04521,
   https://arxiv.org/abs/2201.04521. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SemiLagrangian.Bilinear
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2201_04521.NumericsGrid

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal Driving Under Traffic Signal Uncertainty: Stage 2–3 SL Sweeps & Tracing

Formalizes the Stage-2 time-dependent semi-Lagrangian Bellman operator `stage2SLStep`,
$L^\infty$-nonexpansiveness, adaptive red-phase cut-cell criterion, boundary formulas
`redBoundaryFormula` and `yellowBoundaryFormula`, two-pass yellow merger `yellowTwoPassSL`,
Stage-3 sequential backward SL sweeps with distribution-reuse independence, and deterministic 3D
trilinear feedback control tracing from Sections 4.2–4.3 (`numerics.tex:85–145`) of Mallory E.
Gaspard and Alexander Vladimirsky, *"Optimal Driving Under Traffic Signal Uncertainty"*
(`arXiv:2201.04521`, CC BY 4.0).

## Main declarations

* `Papers.arxiv_2201_04521.gridSpatialInterp`, `slNodeUpdate`, `stage2SLStep`,
  `phiAlpha_slFoot_eq`, `dAlpha_slFoot_le_iff`, `exists_adaptive_red_step_pos`,
  `redBoundaryFormula`, `yellowBoundaryFormula`, `yellowTwoPassSL`.
* `Papers.arxiv_2201_04521.stage3CondProb`, `stage3SLSweep`, `stage3SLSweep_congr_deltaGrid`,
  `trilinearCellInterp`, `gridTrilinearInterp`, `detTracedFeedback`.

## Source correspondence

* `numerics.tex` lines 85–145 (`eqn:sl_tHJB`).

## Formalization Notes

None in this module. All proofs use standard Lean axioms.
-/

public section
noncomputable section
namespace Papers.arxiv_2201_04521
open Filter MeasureTheory Metric NumericalAnalysis Set Topology

/-! ### Stage 2 Time-Dependent Semi-Lagrangian Operator, Cut-Cells & Two-Pass Yellow Scheme -/

section Stage2TimeDependent

private lemma toNat_min_le (N : ℕ) (k : ℤ) : Int.toNat (min k (N : ℤ)) ≤ N := by omega
private lemma toNat_min_coe {N i : ℕ} (hi : i ≤ N) : Int.toNat (min (i : ℤ) (N : ℤ)) = i := by
  omega

/-- Spatial 2D Cartesian bilinear grid interpolant on $[d^*, \bar{d}] \times [0, \bar{v}]$ clamped
outside $\{0, \dots, N_d\} \times \{0, \dots, N_v\}$. -/
def gridSpatialInterp {S : TrafficSignal} (G : SLGrid S) (U : ℕ → ℕ → ℝ) (x : StateVec) : ℝ :=
  bilinearGridInterp G.dd G.dv
    (fun p ↦ U (Int.toNat (min p.1 (G.Nd : ℤ))) (Int.toNat (min p.2 (G.Nv : ℤ))))
    (dCoord x - S.dStar) (vCoord x)

lemma gridSpatialInterp_def {S : TrafficSignal} (G : SLGrid S) (U : ℕ → ℕ → ℝ) (x : StateVec) :
    gridSpatialInterp G U x = bilinearGridInterp G.dd G.dv
      (fun p ↦ U (Int.toNat (min p.1 (G.Nd : ℤ))) (Int.toNat (min p.2 (G.Nv : ℤ))))
      (dCoord x - S.dStar) (vCoord x) := by have _ := G; rw [gridSpatialInterp]
@[simp, grind =] lemma gridSpatialInterp_apply {S : TrafficSignal} (G : SLGrid S)
    (U : ℕ → ℕ → ℝ) (x : StateVec) :
    gridSpatialInterp G U x = bilinearGridInterp G.dd G.dv
      (fun p ↦ U (Int.toNat (min p.1 (G.Nd : ℤ))) (Int.toNat (min p.2 (G.Nv : ℤ))))
      (dCoord x - S.dStar) (vCoord x) := by rw [gridSpatialInterp]

/-- Exact nodal reproduction `gridSpatialInterp G U (G.gridState i j) = U i j` on the grid. -/
theorem gridSpatialInterp_gridState {S : TrafficSignal} (G : SLGrid S) (U : ℕ → ℕ → ℝ)
    {i j : ℕ} (hi : i ≤ G.Nd) (hj : j ≤ G.Nv) :
    gridSpatialInterp G U (G.gridState i j) = U i j := by
  rw [gridSpatialInterp_def, SLGrid.gridState_apply, dCoord_stateVec, vCoord_stateVec,
    SLGrid.gridPos_def, SLGrid.gridVel_def, add_sub_cancel_left]
  have hx : (i : ℝ) * G.dd = NumericalAnalysis.uniformGridNode G.dd (i : ℤ) := by
    simp [NumericalAnalysis.uniformGridNode_apply]
  have hy : (j : ℝ) * G.dv = NumericalAnalysis.uniformGridNode G.dv (j : ℤ) := by
    simp [NumericalAnalysis.uniformGridNode_apply]
  rw [hx, hy, bilinearGridInterp_uniformGridNode G.dd_pos.ne' G.dv_pos.ne']
  dsimp only; rw [toNat_min_coe hi, toNat_min_coe hj]

theorem continuous_gridSpatialInterp {S : TrafficSignal} (G : SLGrid S) (U : ℕ → ℕ → ℝ) :
    Continuous (gridSpatialInterp G U) := by
  have hpair : Continuous (fun x : StateVec ↦ (dCoord x - S.dStar, vCoord x)) :=
    (continuous_dCoord.sub continuous_const).prodMk continuous_vCoord
  simpa only [Function.comp_def, ← gridSpatialInterp_def] using
    (continuous_bilinearGridInterp G.dd_pos G.dv_pos
      (fun p ↦ U (Int.toNat (min p.1 (G.Nd : ℤ))) (Int.toNat (min p.2 (G.Nv : ℤ))))).comp hpair

theorem gridSpatialInterp_mono {S : TrafficSignal} (G : SLGrid S) {U V : ℕ → ℕ → ℝ}
    (hUV : ∀ i ≤ G.Nd, ∀ j ≤ G.Nv, U i j ≤ V i j) (x : StateVec) :
    gridSpatialInterp G U x ≤ gridSpatialInterp G V x := by
  rw [gridSpatialInterp_def, gridSpatialInterp_def]
  exact bilinearGridInterp_mono G.dd G.dv
    (fun p ↦ hUV _ (toNat_min_le G.Nd p.1) _ (toNat_min_le G.Nv p.2)) _ _

theorem gridSpatialInterp_mem_Icc {S : TrafficSignal} (G : SLGrid S) {m M : ℝ} {U : ℕ → ℕ → ℝ}
    (hU : ∀ i ≤ G.Nd, ∀ j ≤ G.Nv, U i j ∈ Set.Icc m M) (x : StateVec) :
    gridSpatialInterp G U x ∈ Set.Icc m M := by
  rw [gridSpatialInterp_def]
  exact bilinearGridInterp_mem_Icc G.dd G.dv
    (fun p ↦ hU _ (toNat_min_le G.Nd p.1) _ (toNat_min_le G.Nv p.2)) _ _

theorem abs_gridSpatialInterp_sub_le {S : TrafficSignal} (G : SLGrid S) {C : ℝ}
    {U V : ℕ → ℕ → ℝ} (hUV : ∀ i ≤ G.Nd, ∀ j ≤ G.Nv, |U i j - V i j| ≤ C) (x : StateVec) :
    |gridSpatialInterp G U x - gridSpatialInterp G V x| ≤ C := by
  rw [gridSpatialInterp_def, gridSpatialInterp_def]
  exact abs_bilinearGridInterp_sub_le G.dd G.dv
    (fun p ↦ hUV _ (toNat_min_le G.Nd p.1) _ (toNat_min_le G.Nv p.2)) _ _

/-- Local single-node semi-Lagrangian Bellman update
$\min_{a \in A_{ij}} \{\tau K(\x_{ij}, a) + V(\tilde{\x}_{ij}^a)\}$. -/
def slNodeUpdate {S : TrafficSignal} (G : SLGrid S) (τ : ℝ) (V : StateVec → ℝ) (i j : ℕ) : ℝ :=
  sInf ((slControlObj S (G.gridState i j) τ V) '' G.gridControlSet j)

/-- Stage-2 backward semi-Lagrangian step with $\tau = \Delta t$ and target boundary $U_{0, j} = 0$.
-/
def stage2SLStep {S : TrafficSignal} (G : SLGrid S) (U_next : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  if i = 0 then 0 else slNodeUpdate G G.dt (gridSpatialInterp G U_next) i j

lemma slNodeUpdate_def {S : TrafficSignal} (G : SLGrid S) (τ : ℝ) (V : StateVec → ℝ) (i j : ℕ) :
    slNodeUpdate G τ V i j =
      sInf ((slControlObj S (G.gridState i j) τ V) '' G.gridControlSet j) := by
  have _ := G; rw [slNodeUpdate]
lemma stage2SLStep_def {S : TrafficSignal} (G : SLGrid S) (U_next : ℕ → ℕ → ℝ) (i j : ℕ) :
    stage2SLStep G U_next i j =
      if i = 0 then 0 else slNodeUpdate G G.dt (gridSpatialInterp G U_next) i j := by
  have _ := G; rw [stage2SLStep]
@[simp, grind =] lemma slNodeUpdate_apply {S : TrafficSignal} (G : SLGrid S) (τ : ℝ)
    (V : StateVec → ℝ) (i j : ℕ) :
    slNodeUpdate G τ V i j =
      sInf ((slControlObj S (G.gridState i j) τ V) '' G.gridControlSet j) := by rw [slNodeUpdate]
@[simp, grind =] lemma stage2SLStep_apply {S : TrafficSignal} (G : SLGrid S)
    (U_next : ℕ → ℕ → ℝ) (i j : ℕ) :
    stage2SLStep G U_next i j =
      if i = 0 then 0 else slNodeUpdate G G.dt (gridSpatialInterp G U_next) i j := by
  rw [stage2SLStep]

/-- Existence of an optimal control attaining `slNodeUpdate G τ V i j` whenever `V` is
continuous. -/
theorem exists_isLeast_slNodeUpdate {S : TrafficSignal} (G : SLGrid S) (τ : ℝ)
    {V : StateVec → ℝ} (hV : Continuous V) (i j : ℕ) :
    ∃ aStar ∈ G.gridControlSet j,
      IsLeast ((slControlObj S (G.gridState i j) τ V) '' G.gridControlSet j)
        (slControlObj S (G.gridState i j) τ V aStar) ∧
      slNodeUpdate G τ V i j = slControlObj S (G.gridState i j) τ V aStar := by
  have hc : Continuous (slControlObj S (G.gridState i j) τ V) := by
    rw [show slControlObj S (G.gridState i j) τ V = _ from
      funext (slControlObj_def S (G.gridState i j) τ V)]
    exact (continuous_const.mul ((continuous_runningCost S).comp
      (continuous_const.prodMk continuous_id))).add
      (hV.comp (continuous_slFoot.comp
        (continuous_const.prodMk (continuous_id.prodMk continuous_const))))
  obtain ⟨y, ⟨aStar, haStar, rfl⟩, hlb⟩ :=
    ((G.isCompact_gridControlSet j).image_of_continuousOn hc.continuousOn).exists_isLeast
      ((G.gridControlSet_nonempty j).image _)
  have his : IsLeast ((slControlObj S (G.gridState i j) τ V) '' G.gridControlSet j)
      (slControlObj S (G.gridState i j) τ V aStar) := ⟨⟨aStar, haStar, rfl⟩, hlb⟩
  exact ⟨aStar, haStar, his, by rw [slNodeUpdate_def, his.csInf_eq]⟩

theorem bddBelow_slControlObj_of_bddBelow {S : TrafficSignal} (G : SLGrid S) {τ : ℝ}
    (hτ : 0 ≤ τ) {V : StateVec → ℝ} {m : ℝ} {i j : ℕ}
    (hm : ∀ a ∈ G.gridControlSet j, m ≤ V (slFoot (G.gridState i j) a τ)) :
    BddBelow ((slControlObj S (G.gridState i j) τ V) '' G.gridControlSet j) := by
  refine ⟨m, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  rw [slControlObj_apply]
  linarith [mul_nonneg hτ (runningCost_nonneg S (G.gridState i j) a), hm a ha]

theorem slNodeUpdate_nonneg_of_nonneg {S : TrafficSignal} (G : SLGrid S) {τ : ℝ}
    (hτ : 0 ≤ τ) {V : StateVec → ℝ} {i j : ℕ}
    (hV : ∀ a ∈ G.gridControlSet j, 0 ≤ V (slFoot (G.gridState i j) a τ)) :
    0 ≤ slNodeUpdate G τ V i j := by
  rw [slNodeUpdate_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨a, ha, rfl⟩
  rw [slControlObj_apply]
  exact add_nonneg (mul_nonneg hτ (runningCost_nonneg S (G.gridState i j) a)) (hV a ha)

theorem slNodeUpdate_mono_of_bddBelow {S : TrafficSignal} (G : SLGrid S) (τ : ℝ)
    {V₁ V₂ : StateVec → ℝ} {i j : ℕ}
    (hbdd₁ : BddBelow ((slControlObj S (G.gridState i j) τ V₁) '' G.gridControlSet j))
    (hle : ∀ a ∈ G.gridControlSet j,
      V₁ (slFoot (G.gridState i j) a τ) ≤ V₂ (slFoot (G.gridState i j) a τ)) :
    slNodeUpdate G τ V₁ i j ≤ slNodeUpdate G τ V₂ i j := by
  rw [slNodeUpdate_def, slNodeUpdate_def]
  refine le_csInf ((G.gridControlSet_nonempty j).image _) ?_
  rintro _ ⟨a, ha, rfl⟩
  have hle' :
      slControlObj S (G.gridState i j) τ V₁ a ≤ slControlObj S (G.gridState i j) τ V₂ a := by
    simp only [slControlObj_apply]; linarith [hle a ha]
  exact (csInf_le hbdd₁ ⟨a, ha, rfl⟩).trans hle'

theorem abs_slNodeUpdate_sub_le_of_bddBelow {S : TrafficSignal} (G : SLGrid S) (τ : ℝ)
    {C : ℝ} {V₁ V₂ : StateVec → ℝ} {i j : ℕ}
    (hbdd₁ : BddBelow ((slControlObj S (G.gridState i j) τ V₁) '' G.gridControlSet j))
    (hbdd₂ : BddBelow ((slControlObj S (G.gridState i j) τ V₂) '' G.gridControlSet j))
    (hdiff : ∀ a ∈ G.gridControlSet j,
      |V₁ (slFoot (G.gridState i j) a τ) - V₂ (slFoot (G.gridState i j) a τ)| ≤ C) :
    |slNodeUpdate G τ V₁ i j - slNodeUpdate G τ V₂ i j| ≤ C := by
  have hstep : ∀ (W₁ W₂ : StateVec → ℝ),
      BddBelow ((slControlObj S (G.gridState i j) τ W₁) '' G.gridControlSet j) →
      (∀ a ∈ G.gridControlSet j,
        W₁ (slFoot (G.gridState i j) a τ) - W₂ (slFoot (G.gridState i j) a τ) ≤ C) →
      slNodeUpdate G τ W₁ i j - slNodeUpdate G τ W₂ i j ≤ C := by
    intro W₁ W₂ hbw hw
    rw [slNodeUpdate_def, slNodeUpdate_def]
    have hle : sInf ((slControlObj S (G.gridState i j) τ W₁) '' G.gridControlSet j) - C ≤
        sInf ((slControlObj S (G.gridState i j) τ W₂) '' G.gridControlSet j) := by
      refine le_csInf ((G.gridControlSet_nonempty j).image _) ?_
      rintro _ ⟨a, ha, rfl⟩
      have hcs := csInf_le hbw ⟨a, ha, rfl⟩
      have hwa := hw a ha
      simp only [slControlObj_apply] at hcs ⊢; linarith
    linarith
  have hlo := hstep V₂ V₁ hbdd₂ fun a ha ↦ (abs_le.mp (by rw [abs_sub_comm]; exact hdiff a ha)).2
  exact abs_le.mpr ⟨by linarith, hstep V₁ V₂ hbdd₁ fun a ha ↦ (abs_le.mp (hdiff a ha)).2⟩

theorem slNodeUpdate_mono {S : TrafficSignal} (G : SLGrid S) (τ : ℝ) {V₁ V₂ : StateVec → ℝ}
    (hV₁ : Continuous V₁) (hV₂ : Continuous V₂) (hle : ∀ x, V₁ x ≤ V₂ x) (i j : ℕ) :
    slNodeUpdate G τ V₁ i j ≤ slNodeUpdate G τ V₂ i j := by
  obtain ⟨_, _, his₁, heq₁⟩ := exists_isLeast_slNodeUpdate G τ hV₁ i j
  obtain ⟨a₂, ha₂, _, heq₂⟩ := exists_isLeast_slNodeUpdate G τ hV₂ i j
  rw [heq₁, heq₂]; have h1 := his₁.2 ⟨a₂, ha₂, rfl⟩
  simp only [slControlObj_apply] at h1 ⊢; linarith [hle (slFoot (G.gridState i j) a₂ τ)]

theorem abs_slNodeUpdate_sub_le {S : TrafficSignal} (G : SLGrid S) (τ : ℝ) {C : ℝ}
    {V₁ V₂ : StateVec → ℝ} (hV₁ : Continuous V₁) (hV₂ : Continuous V₂)
    (hdiff : ∀ x, |V₁ x - V₂ x| ≤ C) (i j : ℕ) :
    |slNodeUpdate G τ V₁ i j - slNodeUpdate G τ V₂ i j| ≤ C := by
  obtain ⟨a₁, ha₁, his₁, heq₁⟩ := exists_isLeast_slNodeUpdate G τ hV₁ i j
  obtain ⟨a₂, ha₂, his₂, heq₂⟩ := exists_isLeast_slNodeUpdate G τ hV₂ i j
  rw [heq₁, heq₂, abs_le]
  have h1 := his₁.2 ⟨a₂, ha₂, rfl⟩; have h2 := his₂.2 ⟨a₁, ha₁, rfl⟩
  have hd₁ := abs_le.mp (hdiff (slFoot (G.gridState i j) a₁ τ))
  have hd₂ := abs_le.mp (hdiff (slFoot (G.gridState i j) a₂ τ))
  simp only [slControlObj_apply] at h1 h2 ⊢; exact ⟨by linarith, by linarith⟩

/-- Monotonicity of the Stage-2 Bellman step `stage2SLStep`. -/
theorem stage2SLStep_mono {S : TrafficSignal} (G : SLGrid S) {U₁ U₂ : ℕ → ℕ → ℝ}
    (hle : ∀ i ≤ G.Nd, ∀ j ≤ G.Nv, U₁ i j ≤ U₂ i j) (i j : ℕ) :
    stage2SLStep G U₁ i j ≤ stage2SLStep G U₂ i j := by
  rw [stage2SLStep_def, stage2SLStep_def]; split_ifs
  · exact le_rfl
  · exact slNodeUpdate_mono G G.dt (continuous_gridSpatialInterp G U₁)
      (continuous_gridSpatialInterp G U₂) (gridSpatialInterp_mono G hle) i j

/-- Nonnegativity preservation of `stage2SLStep`. -/
theorem stage2SLStep_nonneg {S : TrafficSignal} (G : SLGrid S) {U : ℕ → ℕ → ℝ}
    (hU : ∀ i ≤ G.Nd, ∀ j ≤ G.Nv, 0 ≤ U i j) (i j : ℕ) :
    0 ≤ stage2SLStep G U i j := by
  rw [stage2SLStep_def]; split_ifs
  · exact le_rfl
  · obtain ⟨a, _, _, heq⟩ := exists_isLeast_slNodeUpdate G G.dt
      (continuous_gridSpatialInterp G U) i j
    rw [heq, slControlObj_apply]
    have h0 : gridSpatialInterp G (fun _ _ ↦ 0) (slFoot (G.gridState i j) a G.dt) = 0 := by
      rw [gridSpatialInterp_def]; exact bilinearGridInterp_const G.dd G.dv 0 _ _
    linarith [mul_nonneg G.dt_pos.le (runningCost_nonneg S (G.gridState i j) a),
      gridSpatialInterp_mono G hU (slFoot (G.gridState i j) a G.dt)]

/-- **$L^\infty$-Nonexpansiveness of `stage2SLStep`**: grid perturbations bounded by `C` on
`{0, ..., Nd} × {0, ..., Nv}` propagate with Lipschitz constant `1`. -/
theorem abs_stage2SLStep_sub_le {S : TrafficSignal} (G : SLGrid S) {C : ℝ}
    {U₁ U₂ : ℕ → ℕ → ℝ} (hdiff : ∀ i ≤ G.Nd, ∀ j ≤ G.Nv, |U₁ i j - U₂ i j| ≤ C) (i j : ℕ) :
    |stage2SLStep G U₁ i j - stage2SLStep G U₂ i j| ≤ C := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hdiff 0 (Nat.zero_le _) 0 (Nat.zero_le _))
  rw [stage2SLStep_def, stage2SLStep_def]; split_ifs
  · simpa using hC
  · exact abs_slNodeUpdate_sub_le G G.dt (continuous_gridSpatialInterp G U₁)
      (continuous_gridSpatialInterp G U₂) (abs_gridSpatialInterp_sub_le G hdiff) i j

/-- Exact quadratic evolution of the braking invariant $\Phi_\alpha$ along `slFoot x a τ`. -/
theorem phiAlpha_slFoot_eq (S : TrafficSignal) (x : StateVec) (a τ : ℝ) :
    phiAlpha S (slFoot x a τ) = phiAlpha S x - τ * vCoord x * (1 + a / S.alpha) -
      (τ ^ 2 / 2) * a * (1 + a / S.alpha) := by
  rw [phiAlpha_apply, phiAlpha_apply, dCoord_slFoot, vCoord_slFoot]; field_simp [S.alpha_pos.ne']
  ring

/-- **Adaptive Red-Phase Cut-Cell Step Criterion**: $\tilde{d}^a \ge d_\alpha(\tilde{v}^a)$ holds if
and only if $\Phi_\alpha(\x) - \tau v (1 + a/\alpha) - (\tau^2 / 2) a (1 + a/\alpha) \ge d_\ell$. -/
theorem dAlpha_slFoot_le_iff (S : TrafficSignal) (x : StateVec) (a τ : ℝ) :
    dAlpha S (vCoord (slFoot x a τ)) ≤ dCoord (slFoot x a τ) ↔
      S.dEll ≤ phiAlpha S x - τ * vCoord x * (1 + a / S.alpha) -
        (τ ^ 2 / 2) * a * (1 + a / S.alpha) := by
  rw [dAlpha_le_dCoord_iff_dEll_le_phiAlpha, phiAlpha_slFoot_eq]

/-- Full braking $a = -\alpha$ preserves $d \ge d_\alpha(v)$ identically for every step $\tau$. -/
theorem dAlpha_slFoot_neg_alpha (S : TrafficSignal) (x : StateVec) (τ : ℝ) :
    dAlpha S (vCoord (slFoot x (-S.alpha) τ)) ≤ dCoord (slFoot x (-S.alpha) τ) ↔
      dAlpha S (vCoord x) ≤ dCoord x := by
  rw [dAlpha_slFoot_le_iff, dAlpha_le_dCoord_iff_dEll_le_phiAlpha, neg_div,
    div_self S.alpha_pos.ne', add_neg_cancel, mul_zero, mul_zero, sub_zero, sub_zero]

/-- For every state strictly right of the stopping parabola ($d > d_\alpha(v)$,
$v \in [0, \bar{v}]$), there exists a positive adaptive cut-cell step $\tau \in (0, \Delta t]$
keeping $\tilde{d}^a \ge d_\alpha(\tilde{v}^a)$ across all $a \in [-\alpha, \beta]$ and
$s \in [0, \tau]$. -/
theorem exists_adaptive_red_step_pos {S : TrafficSignal} (G : SLGrid S) {x : StateVec}
    (hd : dAlpha S (vCoord x) < dCoord x) (hv : vCoord x ∈ Set.Icc 0 S.vBar) :
    ∃ τ ∈ Set.Ioc 0 G.dt, ∀ a ∈ controlSet S, ∀ s ∈ Set.Icc 0 τ,
      dAlpha S (vCoord (slFoot x a s)) ≤ dCoord (slFoot x a s) := by
  have hgap : 0 < phiAlpha S x - S.dEll := by
    rw [dAlpha_apply] at hd; rw [phiAlpha_apply]; linarith
  let M : ℝ := (S.vBar + (G.dt / 2) * S.beta) * (1 + S.beta / S.alpha)
  have hM_pos : 0 < M := by
    dsimp [M]; have := S.vBar_pos; have := G.dt_pos; have := S.beta_pos; have := S.alpha_pos
    positivity
  refine ⟨min G.dt ((phiAlpha S x - S.dEll) / M),
    ⟨lt_min G.dt_pos (div_pos hgap hM_pos), min_le_left _ _⟩, fun a ha s hs ↦ ?_⟩
  rw [dAlpha_slFoot_le_iff]; rcases mem_controlSet_iff.mp ha with ⟨ha_lo, ha_hi⟩
  have hfac_nn : 0 ≤ 1 + a / S.alpha := by
    have : -1 ≤ a / S.alpha := by rw [le_div_iff₀ S.alpha_pos]; linarith
    linarith
  have hfac_le : 1 + a / S.alpha ≤ 1 + S.beta / S.alpha :=
    add_le_add_right (div_le_div_of_nonneg_right ha_hi S.alpha_pos.le) 1
  have hs_dt : s ≤ G.dt := hs.2.trans (min_le_left _ _)
  have hs_M : s * M ≤ phiAlpha S x - S.dEll :=
    (le_div_iff₀ hM_pos).mp (hs.2.trans (min_le_right _ _))
  have ht1 : s * vCoord x * (1 + a / S.alpha) ≤ s * S.vBar * (1 + S.beta / S.alpha) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv.2 hs.1) hfac_nn).trans
      (mul_le_mul_of_nonneg_left hfac_le (mul_nonneg hs.1 S.vBar_pos.le))
  have ha_le : (s ^ 2 / 2) * a ≤ s * ((G.dt / 2) * S.beta) := by
    calc (s ^ 2 / 2) * a ≤ (s ^ 2 / 2) * S.beta :=
          mul_le_mul_of_nonneg_left ha_hi (by positivity)
      _ = s * ((s / 2) * S.beta) := by ring
      _ ≤ s * ((G.dt / 2) * S.beta) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) S.beta_pos.le) hs.1
  have ht2 : (s ^ 2 / 2) * a * (1 + a / S.alpha) ≤
      s * ((G.dt / 2) * S.beta) * (1 + S.beta / S.alpha) :=
    (mul_le_mul_of_nonneg_right ha_le hfac_nn).trans (mul_le_mul_of_nonneg_left hfac_le
      (mul_nonneg hs.1 (mul_nonneg (half_pos G.dt_pos).le S.beta_pos.le)))
  have hsum : s * S.vBar * (1 + S.beta / S.alpha) +
      s * ((G.dt / 2) * S.beta) * (1 + S.beta / S.alpha) = s * M := by dsimp [M]; ring
  linarith

/-- Parabolic cut-cell boundary value $C_\alpha(v, t)$ evaluated using terminal interpolant `Q_int`.
-/
def redBoundaryFormula (S : TrafficSignal) (tY : ℝ) (Q_int : StateVec → ℝ) (v t : ℝ) : ℝ :=
  min (v / S.alpha) (tG S tY - t) * S.c2 * S.alpha ^ 2 + S.c3 * (tG S tY - t) +
    Q_int (odeTraj t (stateVec (dAlpha S v) v) (brakingControl S t v) (tG S tY))

/-- Yellow piecewise cut-cell boundary value $C_\beta(v, t)$ evaluated using red-entry interpolant
`UR_int`. -/
def yellowBoundaryFormula (S : TrafficSignal) (tY : ℝ) (UR_int : StateVec → ℝ) (v t : ℝ) : ℝ :=
  (S.c1 * S.beta + S.c2 * S.beta ^ 2) * sHatBeta S tY v t + S.c3 * sR S tY t +
    UR_int (odeTraj t (stateVec (dBeta S tY v t) v) (yellowAccelControl S tY t v) (tR S tY))

lemma redBoundaryFormula_def (S : TrafficSignal) (tY : ℝ) (Q_int : StateVec → ℝ) (v t : ℝ) :
    redBoundaryFormula S tY Q_int v t =
      min (v / S.alpha) (tG S tY - t) * S.c2 * S.alpha ^ 2 + S.c3 * (tG S tY - t) +
        Q_int (odeTraj t (stateVec (dAlpha S v) v) (brakingControl S t v) (tG S tY)) := by
  have _ := S; rw [redBoundaryFormula]
lemma yellowBoundaryFormula_def (S : TrafficSignal) (tY : ℝ) (UR_int : StateVec → ℝ) (v t : ℝ) :
    yellowBoundaryFormula S tY UR_int v t =
      (S.c1 * S.beta + S.c2 * S.beta ^ 2) * sHatBeta S tY v t + S.c3 * sR S tY t +
        UR_int (odeTraj t (stateVec (dBeta S tY v t) v) (yellowAccelControl S tY t v)
          (tR S tY)) := by
  have _ := S; rw [yellowBoundaryFormula]

/-- Two-pass yellow-phase semi-Lagrangian grid merger combining Pass 1 (red-waiting SL on
$d \ge d_\alpha(v)$) and Pass 2 (yellow-crossing SL on $d \le d_\beta(v, t)$). -/
def yellowTwoPassSL {S : TrafficSignal} (G : SLGrid S) (tY t : ℝ)
    (pass1 pass2 : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  if dAlpha S (G.gridVel j) ≤ G.gridPos i then
    if G.gridPos i ≤ dBeta S tY (G.gridVel j) t then min (pass1 i j) (pass2 i j) else pass1 i j
  else pass2 i j

lemma yellowTwoPassSL_def {S : TrafficSignal} (G : SLGrid S) (tY t : ℝ)
    (pass1 pass2 : ℕ → ℕ → ℝ) (i j : ℕ) :
    yellowTwoPassSL G tY t pass1 pass2 i j =
      if dAlpha S (G.gridVel j) ≤ G.gridPos i then
        if G.gridPos i ≤ dBeta S tY (G.gridVel j) t then min (pass1 i j) (pass2 i j) else pass1 i j
      else pass2 i j := by
  have _ := G; rw [yellowTwoPassSL]

theorem yellowTwoPassSL_eq_min_of_overlap {S : TrafficSignal} (G : SLGrid S) (tY t : ℝ)
    (pass1 pass2 : ℕ → ℕ → ℝ) {i j : ℕ} (hα : dAlpha S (G.gridVel j) ≤ G.gridPos i)
    (hβ : G.gridPos i ≤ dBeta S tY (G.gridVel j) t) :
    yellowTwoPassSL G tY t pass1 pass2 i j = min (pass1 i j) (pass2 i j) := by
  rw [yellowTwoPassSL_def G, ite_eq_left_iff.mpr fun h ↦ absurd hα h,
    ite_eq_left_iff.mpr fun h ↦ absurd hβ h]
theorem yellowTwoPassSL_eq_pass1_of_gt_dBeta {S : TrafficSignal} (G : SLGrid S) (tY t : ℝ)
    (pass1 pass2 : ℕ → ℕ → ℝ) {i j : ℕ} (hα : dAlpha S (G.gridVel j) ≤ G.gridPos i)
    (hβ : dBeta S tY (G.gridVel j) t < G.gridPos i) :
    yellowTwoPassSL G tY t pass1 pass2 i j = pass1 i j := by
  rw [yellowTwoPassSL_def G, ite_eq_left_iff.mpr fun h ↦ absurd hα h,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hβ)]
theorem yellowTwoPassSL_eq_pass2_of_lt_dAlpha {S : TrafficSignal} (G : SLGrid S) (tY t : ℝ)
    (pass1 pass2 : ℕ → ℕ → ℝ) {i j : ℕ} (hα : G.gridPos i < dAlpha S (G.gridVel j)) :
    yellowTwoPassSL G tY t pass1 pass2 i j = pass2 i j := by
  rw [yellowTwoPassSL_def G, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hα)]

theorem yellowTwoPassSL_mono {S : TrafficSignal} (G : SLGrid S) (tY t : ℝ)
    {p₁ q₁ p₂ q₂ : ℕ → ℕ → ℝ} {i j : ℕ} (h1 : p₁ i j ≤ q₁ i j) (h2 : p₂ i j ≤ q₂ i j) :
    yellowTwoPassSL G tY t p₁ p₂ i j ≤ yellowTwoPassSL G tY t q₁ q₂ i j := by
  rw [yellowTwoPassSL_def G, yellowTwoPassSL_def G]; split_ifs
  · exact min_le_min h1 h2
  · exact h1
  · exact h2
theorem abs_yellowTwoPassSL_sub_le {S : TrafficSignal} (G : SLGrid S) (tY t : ℝ) {C : ℝ}
    {p₁ q₁ p₂ q₂ : ℕ → ℕ → ℝ} {i j : ℕ}
    (h1 : |p₁ i j - q₁ i j| ≤ C) (h2 : |p₂ i j - q₂ i j| ≤ C) :
    |yellowTwoPassSL G tY t p₁ p₂ i j - yellowTwoPassSL G tY t q₁ q₂ i j| ≤ C := by
  rw [yellowTwoPassSL_def, yellowTwoPassSL_def]; split_ifs
  · rw [abs_le]; rcases abs_le.mp h1 with ⟨l1, u1⟩; rcases abs_le.mp h2 with ⟨l2, u2⟩
    have hlo : min (q₁ i j - C) (q₂ i j - C) ≤ min (p₁ i j) (p₂ i j) :=
      min_le_min (by linarith) (by linarith)
    have hhi : min (p₁ i j) (p₂ i j) ≤ min (q₁ i j + C) (q₂ i j + C) :=
      min_le_min (by linarith) (by linarith)
    exact ⟨by linarith [min_sub_sub_right (q₁ i j) (q₂ i j) C],
      by linarith [min_add_add_right (q₁ i j) (q₂ i j) C]⟩
  · exact h1
  · exact h2

end Stage2TimeDependent

/-! ### Stage 3 Sequential Backward SL Sweep & Trilinear Trajectory Tracing -/

section Stage3AndTrajectoryTracing

/-- Conditional yellow-switching probability $\hat{p}_m = p_m / \sum_{l \ge m} p_l$ on `Fin n`. -/
def stage3CondProb {n : ℕ} (pmf : PMF (Fin n)) (m : Fin n) : ℝ :=
  (pmf m).toReal / ∑ l : Fin n with m ≤ l, (pmf l).toReal
lemma stage3CondProb_def {n : ℕ} (pmf : PMF (Fin n)) (m : Fin n) :
    stage3CondProb pmf m = (pmf m).toReal / ∑ l : Fin n with m ≤ l, (pmf l).toReal := by
  rw [stage3CondProb]
@[simp, grind =] lemma stage3CondProb_apply {n : ℕ} (pmf : PMF (Fin n)) (m : Fin n) :
    stage3CondProb pmf m = (pmf m).toReal / ∑ l : Fin n with m ≤ l, (pmf l).toReal := by
  rw [stage3CondProb]

theorem stage3CondProb_mem_Icc {n : ℕ} (pmf : PMF (Fin n)) (m : Fin n) :
    stage3CondProb pmf m ∈ Set.Icc 0 1 := by
  rw [stage3CondProb_def]; let tail := ∑ l : Fin n with m ≤ l, (pmf l).toReal
  have hm_le : (pmf m).toReal ≤ tail :=
    Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) (by simp)
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg.trans hm_le) with hzero | hpos
  · change (pmf m).toReal / tail ∈ Set.Icc 0 1; rw [← hzero, div_zero]; exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨div_nonneg ENNReal.toReal_nonneg hpos.le, (div_le_one hpos).mpr hm_le⟩

theorem stage3CondProb_last_eq_one {n : ℕ} [NeZero n] (pmf : PMF (Fin n))
    (hpos : 0 < (pmf ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩).toReal) :
    stage3CondProb pmf ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ = 1 := by
  let last : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  change stage3CondProb pmf last = 1; rw [stage3CondProb_def]
  have hfilt : ({l : Fin n | last ≤ l} : Finset (Fin n)) = {last} := by
    ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun h ↦ Fin.ext ?_, fun h ↦ by rw [h]⟩
    exact le_antisymm (Nat.le_sub_one_of_lt l.isLt) (by simpa [last, Fin.le_iff_val_le_val] using h)
  rw [hfilt, Finset.sum_singleton, div_self hpos.ne']

private def stage3SweepAux {S : TrafficSignal} (G : SLGrid S) {n : ℕ}
    (steps : Fin n → ℕ) (pmf : PMF (Fin n)) (deltaGrid : ℕ → ℕ → ℝ) : ℕ → ℕ → ℕ → ℕ → ℝ
  | 0, k => (stage2SLStep G)^[k] deltaGrid
  | r + 1, k =>
    if hr : r + 1 < n then
      let m : Fin n := ⟨n - 1 - (r + 1), by omega⟩
      let mNext : Fin n := ⟨n - 1 - r, by omega⟩
      let pHat := stage3CondProb pmf m
      let wNext := stage3SweepAux G steps pmf deltaGrid r (steps mNext)
      (stage2SLStep G)^[k] (fun i j ↦ pHat * deltaGrid i j + (1 - pHat) * wNext i j)
    else (stage2SLStep G)^[k] deltaGrid

/-- Stage-3 sequential backward semi-Lagrangian grid sweep across `m : Fin n` (`k` steps). -/
def stage3SLSweep {S : TrafficSignal} (G : SLGrid S) {n : ℕ} (steps : Fin n → ℕ)
    (pmf : PMF (Fin n)) (deltaGrid : ℕ → ℕ → ℝ) (m : Fin n) (k : ℕ) : ℕ → ℕ → ℝ :=
  stage3SweepAux G steps pmf deltaGrid (n - 1 - m.val) k
/-- Terminal Stage-3 grid slice at switching time $T_m$ (`k = 0`). -/
def stage3TerminalGrid {S : TrafficSignal} (G : SLGrid S) {n : ℕ} (steps : Fin n → ℕ)
    (pmf : PMF (Fin n)) (deltaGrid : ℕ → ℕ → ℝ) (m : Fin n) : ℕ → ℕ → ℝ :=
  stage3SLSweep G steps pmf deltaGrid m 0
lemma stage3TerminalGrid_def {S : TrafficSignal} (G : SLGrid S) {n : ℕ} (steps : Fin n → ℕ)
    (pmf : PMF (Fin n)) (deltaGrid : ℕ → ℕ → ℝ) (m : Fin n) :
    stage3TerminalGrid G steps pmf deltaGrid m = stage3SLSweep G steps pmf deltaGrid m 0 := by
  have _ := G; rw [stage3TerminalGrid]

theorem stage3SLSweep_succ {S : TrafficSignal} (G : SLGrid S) {n : ℕ} (steps : Fin n → ℕ)
    (pmf : PMF (Fin n)) (deltaGrid : ℕ → ℕ → ℝ) (m : Fin n) (k : ℕ) :
    stage3SLSweep G steps pmf deltaGrid m (k + 1) =
      stage2SLStep G (stage3SLSweep G steps pmf deltaGrid m k) := by
  have _ := G; rw [stage3SLSweep, stage3SLSweep]
  cases rem : n - 1 - m.val with
  | zero => simp [stage3SweepAux, Function.iterate_succ_apply']
  | succ r => simp only [stage3SweepAux]; split_ifs <;> simp [Function.iterate_succ_apply']

theorem stage3SLSweep_last_zero {S : TrafficSignal} (G : SLGrid S) {n : ℕ} [NeZero n]
    (steps : Fin n → ℕ) (pmf : PMF (Fin n)) (deltaGrid : ℕ → ℕ → ℝ) :
    stage3SLSweep G steps pmf deltaGrid ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ 0 =
      deltaGrid := by
  rw [stage3SLSweep]; change stage3SweepAux G steps pmf deltaGrid (n - 1 - (n - 1)) 0 = deltaGrid
  rw [Nat.sub_self]; rfl

theorem stage3SLSweep_terminal_of_lt {S : TrafficSignal} (G : SLGrid S) {n : ℕ}
    (steps : Fin n → ℕ) (pmf : PMF (Fin n)) (deltaGrid : ℕ → ℕ → ℝ) (m : Fin n)
    (h : m.val + 1 < n) : stage3SLSweep G steps pmf deltaGrid m 0 =
      fun i j ↦ stage3CondProb pmf m * deltaGrid i j + (1 - stage3CondProb pmf m) *
        stage3SLSweep G steps pmf deltaGrid ⟨m.val + 1, h⟩ (steps ⟨m.val + 1, h⟩) i j := by
  rw [stage3SLSweep, stage3SLSweep]; have hm_lt : m.val < n := m.isLt; let r := n - 1 - (m.val + 1)
  have hrem : n - 1 - m.val = r + 1 := by omega
  have hr_lt : r + 1 < n := by omega
  have hm_eq : (⟨n - 1 - (r + 1), by omega⟩ : Fin n) = m := Fin.ext (by dsimp [r]; omega)
  have hnext_eq : (⟨n - 1 - r, by omega⟩ : Fin n) = ⟨m.val + 1, h⟩ := Fin.ext (by dsimp [r]; omega)
  rw [hrem, stage3SweepAux, dite_eq_left_of_eq_true (eq_true hr_lt)]
  simp only [Function.iterate_zero_apply, hm_eq, hnext_eq]; rfl

private lemma stage3SweepAux_rel {S : TrafficSignal} (G : SLGrid S) {n : ℕ}
    (steps : Fin n → ℕ) (pmf : PMF (Fin n)) {d₁ d₂ : ℕ → ℕ → ℝ} {P : ℝ → ℝ → Prop}
    (hd : ∀ i ≤ G.Nd, ∀ j ≤ G.Nv, P (d₁ i j) (d₂ i j))
    (hstep : ∀ {U₁ U₂ : ℕ → ℕ → ℝ}, (∀ i ≤ G.Nd, ∀ j ≤ G.Nv, P (U₁ i j) (U₂ i j)) →
      ∀ i ≤ G.Nd, ∀ j ≤ G.Nv, P (stage2SLStep G U₁ i j) (stage2SLStep G U₂ i j))
    (hconv : ∀ w ∈ Set.Icc 0 1, ∀ a₁ a₂ b₁ b₂ : ℝ,
      P a₁ a₂ → P b₁ b₂ → P (w * a₁ + (1 - w) * b₁) (w * a₂ + (1 - w) * b₂)) :
    ∀ (rem k : ℕ), ∀ i ≤ G.Nd, ∀ j ≤ G.Nv,
      P (stage3SweepAux G steps pmf d₁ rem k i j) (stage3SweepAux G steps pmf d₂ rem k i j) := by
  have hit : ∀ (k : ℕ) {U₁ U₂ : ℕ → ℕ → ℝ},
      (∀ i ≤ G.Nd, ∀ j ≤ G.Nv, P (U₁ i j) (U₂ i j)) → ∀ i ≤ G.Nd, ∀ j ≤ G.Nv,
        P (((stage2SLStep G)^[k] U₁) i j) (((stage2SLStep G)^[k] U₂) i j) := by
    intro k; induction k with
    | zero => intro _ _ h; exact h
    | succ k ihk =>
      intro U₁ U₂ h i hi j hj
      simp only [Function.iterate_succ_apply']; exact hstep (ihk h) i hi j hj
  intro rem; induction rem with
  | zero => intro k; exact hit k hd
  | succ r ih =>
    intro k; simp only [stage3SweepAux]; split_ifs with hr
    · exact hit k fun i hi j hj ↦ hconv _ (stage3CondProb_mem_Icc pmf _) _ _ _ _
        (hd i hi j hj) (ih _ i hi j hj)
    · exact hit k hd

/-- **$L^\infty$ Stability of Stage-3 Sequential SL Sweep**: terminal `deltaGrid` differences
bounded by `C` on `{0, ..., Nd} × {0, ..., Nv}` propagate with factor `1`. -/
theorem abs_stage3SLSweep_sub_le {S : TrafficSignal} (G : SLGrid S) {n : ℕ}
    (steps : Fin n → ℕ) (pmf : PMF (Fin n)) {C : ℝ} {d₁ d₂ : ℕ → ℕ → ℝ}
    (hd : ∀ i ≤ G.Nd, ∀ j ≤ G.Nv, |d₁ i j - d₂ i j| ≤ C) (m : Fin n) (k : ℕ) :
    ∀ i ≤ G.Nd, ∀ j ≤ G.Nv,
      |stage3SLSweep G steps pmf d₁ m k i j - stage3SLSweep G steps pmf d₂ m k i j| ≤ C := by
  rw [stage3SLSweep, stage3SLSweep]
  refine stage3SweepAux_rel G steps pmf (P := fun x y ↦ |x - y| ≤ C) hd
    (fun h i _ j _ ↦ abs_stage2SLStep_sub_le G h i j) (fun w hw a₁ a₂ b₁ b₂ ha hb ↦ ?_) _ k
  calc |(w * a₁ + (1 - w) * b₁) - (w * a₂ + (1 - w) * b₂)|
      = |w * (a₁ - a₂) + (1 - w) * (b₁ - b₂)| := by ring_nf
    _ ≤ |w * (a₁ - a₂)| + |(1 - w) * (b₁ - b₂)| := abs_add_le _ _
    _ = w * |a₁ - a₂| + (1 - w) * |b₁ - b₂| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hw.1, abs_of_nonneg (sub_nonneg.mpr hw.2)]
    _ ≤ w * C + (1 - w) * C := add_le_add (mul_le_mul_of_nonneg_left ha hw.1)
        (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hw.2))
    _ = C := by ring

/-- **Stage-3 Distribution-Reuse Independence**: `stage3SLSweep` depends on Stages 1 and 2 solely
through `deltaGrid` on `{0, ..., Nd} × {0, ..., Nv}`, allowing arbitrary re-solves across `pmf`. -/
theorem stage3SLSweep_congr_deltaGrid {S : TrafficSignal} (G : SLGrid S) {n : ℕ}
    (steps : Fin n → ℕ) (pmf : PMF (Fin n)) {d₁ d₂ : ℕ → ℕ → ℝ}
    (hd : ∀ i ≤ G.Nd, ∀ j ≤ G.Nv, d₁ i j = d₂ i j) (m : Fin n) (k : ℕ)
    {i j : ℕ} (hi : i ≤ G.Nd) (hj : j ≤ G.Nv) :
    stage3SLSweep G steps pmf d₁ m k i j = stage3SLSweep G steps pmf d₂ m k i j := by
  have h0 : |stage3SLSweep G steps pmf d₁ m k i j - stage3SLSweep G steps pmf d₂ m k i j| ≤ 0 :=
    abs_stage3SLSweep_sub_le G steps pmf (C := 0)
      (fun i' hi' j' hj' ↦ by rw [hd i' hi' j' hj', sub_self, abs_zero]) m k i hi j hj
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)

/-- Monotonicity of `stage3SLSweep` with respect to the terminal grid `deltaGrid`. -/
theorem stage3SLSweep_mono {S : TrafficSignal} (G : SLGrid S) {n : ℕ}
    (steps : Fin n → ℕ) (pmf : PMF (Fin n)) {d₁ d₂ : ℕ → ℕ → ℝ}
    (hd : ∀ i ≤ G.Nd, ∀ j ≤ G.Nv, d₁ i j ≤ d₂ i j) (m : Fin n) (k : ℕ) :
    ∀ i ≤ G.Nd, ∀ j ≤ G.Nv,
      stage3SLSweep G steps pmf d₁ m k i j ≤ stage3SLSweep G steps pmf d₂ m k i j := by
  rw [stage3SLSweep, stage3SLSweep]
  exact stage3SweepAux_rel G steps pmf (P := (· ≤ ·)) hd
    (fun h i _ j _ ↦ stage2SLStep_mono G h i j)
    (fun _ hw _ _ _ _ ha hb ↦ add_le_add (mul_le_mul_of_nonneg_left ha hw.1)
      (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hw.2))) _ k
/-- Nonnegativity of `stage3SLSweep` whenever `deltaGrid` is nonnegative on the grid. -/
theorem stage3SLSweep_nonneg {S : TrafficSignal} (G : SLGrid S) {n : ℕ}
    (steps : Fin n → ℕ) (pmf : PMF (Fin n)) {d : ℕ → ℕ → ℝ}
    (hd : ∀ i ≤ G.Nd, ∀ j ≤ G.Nv, 0 ≤ d i j) (m : Fin n) (k : ℕ) :
    ∀ i ≤ G.Nd, ∀ j ≤ G.Nv, 0 ≤ stage3SLSweep G steps pmf d m k i j := by
  rw [stage3SLSweep]
  exact stage3SweepAux_rel G steps pmf (d₁ := d) (d₂ := d) (P := fun x _ ↦ 0 ≤ x) hd
    (fun h i _ j _ ↦ stage2SLStep_nonneg G h i j)
    (fun _ hw _ _ _ _ ha hb ↦ add_nonneg (mul_nonneg hw.1 ha)
      (mul_nonneg (sub_nonneg.mpr hw.2) hb)) _ k

/-- Three-dimensional rectangular trilinear cell interpolator on
`[d₀, d₁] × [v₀, v₁] × [t₀, t₁]`, formed by linear interpolation in `t` between bilinear slices. -/
def trilinearCellInterp (d₀ d₁ v₀ v₁ t₀ t₁
    c₀₀₀ c₁₀₀ c₀₁₀ c₁₁₀ c₀₀₁ c₁₀₁ c₀₁₁ c₁₁₁ d v t : ℝ) : ℝ :=
  linearCellInterp t₀ t₁ (bilinearCellInterp d₀ d₁ v₀ v₁ c₀₀₀ c₁₀₀ c₀₁₀ c₁₁₀ d v)
    (bilinearCellInterp d₀ d₁ v₀ v₁ c₀₀₁ c₁₀₁ c₀₁₁ c₁₁₁ d v) t
lemma trilinearCellInterp_def (d₀ d₁ v₀ v₁ t₀ t₁
    c₀₀₀ c₁₀₀ c₀₁₀ c₁₁₀ c₀₀₁ c₁₀₁ c₀₁₁ c₁₁₁ d v t : ℝ) :
    trilinearCellInterp d₀ d₁ v₀ v₁ t₀ t₁ c₀₀₀ c₁₀₀ c₀₁₀ c₁₁₀ c₀₀₁ c₁₀₁ c₀₁₁ c₁₁₁ d v t =
      linearCellInterp t₀ t₁ (bilinearCellInterp d₀ d₁ v₀ v₁ c₀₀₀ c₁₀₀ c₀₁₀ c₁₁₀ d v)
        (bilinearCellInterp d₀ d₁ v₀ v₁ c₀₀₁ c₁₀₁ c₀₁₁ c₁₁₁ d v) t := by rw [trilinearCellInterp]

/-- Interval preservation `[m, M]` for `trilinearCellInterp` on `[d₀, d₁] × [v₀, v₁] × [t₀, t₁]`. -/
theorem trilinearCellInterp_mem_Icc {d₀ d₁ v₀ v₁ t₀ t₁ d v t m M : ℝ}
    (hd01 : d₀ < d₁) (hv01 : v₀ < v₁) (ht01 : t₀ < t₁)
    (hd : d ∈ Set.Icc d₀ d₁) (hv : v ∈ Set.Icc v₀ v₁) (ht : t ∈ Set.Icc t₀ t₁)
    {c₀₀₀ c₁₀₀ c₀₁₀ c₁₁₀ c₀₀₁ c₁₀₁ c₀₁₁ c₁₁₁ : ℝ}
    (h000 : c₀₀₀ ∈ Set.Icc m M) (h100 : c₁₀₀ ∈ Set.Icc m M)
    (h010 : c₀₁₀ ∈ Set.Icc m M) (h110 : c₁₁₀ ∈ Set.Icc m M)
    (h001 : c₀₀₁ ∈ Set.Icc m M) (h101 : c₁₀₁ ∈ Set.Icc m M)
    (h011 : c₀₁₁ ∈ Set.Icc m M) (h111 : c₁₁₁ ∈ Set.Icc m M) :
    trilinearCellInterp d₀ d₁ v₀ v₁ t₀ t₁
      c₀₀₀ c₁₀₀ c₀₁₀ c₁₁₀ c₀₀₁ c₁₀₁ c₀₁₁ c₁₁₁ d v t ∈ Set.Icc m M := by
  rw [trilinearCellInterp_def, linearCellInterp_apply]
  have hb₀ := bilinearCellInterp_mem_Icc hd01 hv01 hd hv h000 h100 h010 h110
  have hb₁ := bilinearCellInterp_mem_Icc hd01 hv01 hd hv h001 h101 h011 h111
  have hθ_nn : 0 ≤ (t - t₀) / (t₁ - t₀) := div_nonneg (sub_nonneg.mpr ht.1) (sub_pos.mpr ht01).le
  have hθ_le : (t - t₀) / (t₁ - t₀) ≤ 1 :=
    (div_le_one (sub_pos.mpr ht01)).mpr (sub_le_sub_right ht.2 t₀)
  exact ⟨by nlinarith [hb₀.1, hb₁.1], by nlinarith [hb₀.2, hb₁.2]⟩

/-- Discrete minimum/maximum bounds for `trilinearCellInterp` across all 8 cell corners. -/
theorem trilinearCellInterp_mem_min_max {d₀ d₁ v₀ v₁ t₀ t₁ d v t : ℝ}
    (hd01 : d₀ < d₁) (hv01 : v₀ < v₁) (ht01 : t₀ < t₁)
    (hd : d ∈ Set.Icc d₀ d₁) (hv : v ∈ Set.Icc v₀ v₁) (ht : t ∈ Set.Icc t₀ t₁)
    (c₀₀₀ c₁₀₀ c₀₁₀ c₁₁₀ c₀₀₁ c₁₀₁ c₀₁₁ c₁₁₁ : ℝ) :
    let m := min (min (min c₀₀₀ c₁₀₀) (min c₀₁₀ c₁₁₀)) (min (min c₀₀₁ c₁₀₁) (min c₀₁₁ c₁₁₁))
    let M := max (max (max c₀₀₀ c₁₀₀) (max c₀₁₀ c₁₁₀)) (max (max c₀₀₁ c₁₀₁) (max c₀₁₁ c₁₁₁))
    trilinearCellInterp d₀ d₁ v₀ v₁ t₀ t₁
      c₀₀₀ c₁₀₀ c₀₁₀ c₁₁₀ c₀₀₁ c₁₀₁ c₀₁₁ c₁₁₁ d v t ∈ Set.Icc m M := by
  intro m M
  exact trilinearCellInterp_mem_Icc hd01 hv01 ht01 hd hv ht
    ⟨by grind, by grind⟩ ⟨by grind, by grind⟩ ⟨by grind, by grind⟩ ⟨by grind, by grind⟩
    ⟨by grind, by grind⟩ ⟨by grind, by grind⟩ ⟨by grind, by grind⟩ ⟨by grind, by grind⟩

/-- Control-box invariance of `trilinearCellInterp` on `controlSet S = [-α, β]`. -/
theorem trilinearCellInterp_mem_controlSet (S : TrafficSignal) {d₀ d₁ v₀ v₁ t₀ t₁ d v t : ℝ}
    (hd01 : d₀ < d₁) (hv01 : v₀ < v₁) (ht01 : t₀ < t₁)
    (hd : d ∈ Set.Icc d₀ d₁) (hv : v ∈ Set.Icc v₀ v₁) (ht : t ∈ Set.Icc t₀ t₁)
    {c₀₀₀ c₁₀₀ c₀₁₀ c₁₁₀ c₀₀₁ c₁₀₁ c₀₁₁ c₁₁₁ : ℝ}
    (h000 : c₀₀₀ ∈ controlSet S) (h100 : c₁₀₀ ∈ controlSet S)
    (h010 : c₀₁₀ ∈ controlSet S) (h110 : c₁₁₀ ∈ controlSet S)
    (h001 : c₀₀₁ ∈ controlSet S) (h101 : c₁₀₁ ∈ controlSet S)
    (h011 : c₀₁₁ ∈ controlSet S) (h111 : c₁₁₁ ∈ controlSet S) :
    trilinearCellInterp d₀ d₁ v₀ v₁ t₀ t₁
      c₀₀₀ c₁₀₀ c₀₁₀ c₁₁₀ c₀₀₁ c₁₀₁ c₀₁₁ c₁₁₁ d v t ∈ controlSet S := by
  rw [mem_controlSet_iff (S := S)] at h000 h100 h010 h110 h001 h101 h011 h111 ⊢
  exact trilinearCellInterp_mem_Icc hd01 hv01 ht01 hd hv ht
    h000 h100 h010 h110 h001 h101 h011 h111

/-- Cartesian $(d, v, t)$ trilinear grid interpolator recovering stored nodal controls
$A_{ij}^k$. -/
def gridTrilinearInterp {S : TrafficSignal} (G : SLGrid S) (t₀ : ℝ) (A : ℕ → ℕ → ℕ → ℝ)
    (x : StateVec) (t : ℝ) : ℝ :=
  linearGridInterp G.dt
    (fun k ↦ gridSpatialInterp G (fun i j ↦ A i j (Int.toNat (min k (G.Nt : ℤ)))) x) (t - t₀)
lemma gridTrilinearInterp_def {S : TrafficSignal} (G : SLGrid S) (t₀ : ℝ) (A : ℕ → ℕ → ℕ → ℝ)
    (x : StateVec) (t : ℝ) :
    gridTrilinearInterp G t₀ A x t = linearGridInterp G.dt
      (fun k ↦ gridSpatialInterp G (fun i j ↦ A i j (Int.toNat (min k (G.Nt : ℤ)))) x)
      (t - t₀) := by have _ := G; rw [gridTrilinearInterp]
@[simp, grind =] lemma gridTrilinearInterp_apply {S : TrafficSignal} (G : SLGrid S) (t₀ : ℝ)
    (A : ℕ → ℕ → ℕ → ℝ) (x : StateVec) (t : ℝ) :
    gridTrilinearInterp G t₀ A x t = linearGridInterp G.dt
      (fun k ↦ gridSpatialInterp G (fun i j ↦ A i j (Int.toNat (min k (G.Nt : ℤ)))) x)
      (t - t₀) := by rw [gridTrilinearInterp]

/-- Exact nodal recovery `gridTrilinearInterp G t₀ A (G.gridState i j) (G.gridTime t₀ k) = A i j k`.
-/
theorem gridTrilinearInterp_gridNode {S : TrafficSignal} (G : SLGrid S) (t₀ : ℝ)
    (A : ℕ → ℕ → ℕ → ℝ) {i j k : ℕ} (hi : i ≤ G.Nd) (hj : j ≤ G.Nv) (hk : k ≤ G.Nt) :
    gridTrilinearInterp G t₀ A (G.gridState i j) (G.gridTime t₀ k) = A i j k := by
  rw [gridTrilinearInterp_def, SLGrid.gridTime_def, add_sub_cancel_left]
  have ht : (k : ℝ) * G.dt = NumericalAnalysis.uniformGridNode G.dt (k : ℤ) := by
    simp [NumericalAnalysis.uniformGridNode_apply]
  rw [ht, isNodalGridInterpolator_linearGridInterp G.dt_pos.ne', toNat_min_coe hk,
    gridSpatialInterp_gridState G _ hi hj]

theorem gridTrilinearInterp_mem_controlSet {S : TrafficSignal} (G : SLGrid S) (t₀ : ℝ)
    {A : ℕ → ℕ → ℕ → ℝ} (hA : ∀ i ≤ G.Nd, ∀ j ≤ G.Nv, ∀ k ≤ G.Nt, A i j k ∈ controlSet S)
    (x : StateVec) (t : ℝ) : gridTrilinearInterp G t₀ A x t ∈ controlSet S := by
  rw [mem_controlSet_iff, gridTrilinearInterp_def]
  exact linearGridInterp_mem_Icc G.dt
    (fun k ↦ gridSpatialInterp_mem_Icc G
      (fun i hi j hj ↦ mem_controlSet_iff.mp (hA i hi j hj _ (toNat_min_le G.Nt k))) x) (t - t₀)

private lemma measurable_gridTrilinearInterp_along {S : TrafficSignal} (G : SLGrid S) (t₀ : ℝ)
    (A : ℕ → ℕ → ℕ → ℝ) {y : ℝ → StateVec} (hy : Continuous y) :
    Measurable (fun s ↦ gridTrilinearInterp G t₀ A (y s) s) := by
  have hm_idx : Measurable (fun s : ℝ ↦ gridCellIndex G.dt (s - t₀)) := by
    rw [show (fun s : ℝ ↦ gridCellIndex G.dt (s - t₀)) = fun s ↦ Int.floor ((s - t₀) / G.dt) from
      funext fun s ↦ gridCellIndex_apply G.dt (s - t₀)]
    exact Int.floor_mono.measurable.comp ((measurable_id.sub_const t₀).div_const G.dt)
  have hm_loc : Measurable (fun s : ℝ ↦ gridLocalCoord G.dt (s - t₀)) := by
    have h1 : Measurable (fun s : ℝ ↦ ((gridCellIndex G.dt (s - t₀) : ℤ) : ℝ)) :=
      (measurable_of_countable _).comp hm_idx
    rw [show (fun s : ℝ ↦ gridLocalCoord G.dt (s - t₀)) =
      fun s ↦ (s - t₀) / G.dt - ((gridCellIndex G.dt (s - t₀) : ℤ) : ℝ) from
        funext fun s ↦ gridLocalCoord_apply G.dt (s - t₀)]
    exact ((measurable_id.sub_const t₀).div_const G.dt).sub h1
  have hm_slice : ∀ f : ℝ → ℤ, Measurable f →
      Measurable (fun s ↦ gridSpatialInterp G
        (fun i j ↦ A i j (Int.toNat (min (f s) (G.Nt : ℤ)))) (y s)) := by
    intro f hf
    have hF : Measurable (fun p : ℤ × ℝ ↦
        gridSpatialInterp G (fun i j ↦ A i j (Int.toNat (min p.1 (G.Nt : ℤ)))) (y p.2)) :=
      measurable_from_prod_countable_right fun k ↦ by
        simpa only [Function.comp_def] using
          ((continuous_gridSpatialInterp G
            (fun i j ↦ A i j (Int.toNat (min k (G.Nt : ℤ))))).comp hy).measurable
    simpa only [Function.comp_def, id_eq] using hF.comp (hf.prodMk measurable_id)
  rw [show (fun s ↦ gridTrilinearInterp G t₀ A (y s) s) = fun s ↦
    (1 - gridLocalCoord G.dt (s - t₀)) *
      gridSpatialInterp G
        (fun i j ↦ A i j (Int.toNat (min (gridCellIndex G.dt (s - t₀)) (G.Nt : ℤ)))) (y s) +
    gridLocalCoord G.dt (s - t₀) *
      gridSpatialInterp G
        (fun i j ↦ A i j (Int.toNat (min (gridCellIndex G.dt (s - t₀) + 1) (G.Nt : ℤ))))
          (y s) from funext fun s ↦ by rw [gridTrilinearInterp_def, linearGridInterp_apply]]
  exact ((measurable_const.sub hm_loc).mul (hm_slice _ hm_idx)).add
    (hm_loc.mul (hm_slice _ (hm_idx.add_const 1)))

/-- Deterministic trajectory-tracing feedback control following trilinear $(Y, R)$ controls before
$T_G$ and switching to stationary bilinear Phase-$G$ controls from $T_G$ onward. -/
def detTracedFeedback {S : TrafficSignal} (G : SLGrid S) (tY : ℝ)
    (A_YR : ℕ → ℕ → ℕ → ℝ) (A_G : ℕ → ℕ → ℝ) (y : ℝ → StateVec) (s : ℝ) : ℝ :=
  if s < tG S tY then gridTrilinearInterp G tY A_YR (y s) s else gridSpatialInterp G A_G (y s)

lemma detTracedFeedback_def {S : TrafficSignal} (G : SLGrid S) (tY : ℝ)
    (A_YR : ℕ → ℕ → ℕ → ℝ) (A_G : ℕ → ℕ → ℝ) (y : ℝ → StateVec) (s : ℝ) :
    detTracedFeedback G tY A_YR A_G y s =
      if s < tG S tY then gridTrilinearInterp G tY A_YR (y s) s
      else gridSpatialInterp G A_G (y s) := by have _ := G; rw [detTracedFeedback]

/-- Every stored grid policy with nodal controls in `controlSet S` induces a measurable,
`controlSet S`-valued deterministic traced feedback control along any continuous trajectory `y`. -/
theorem detTracedFeedback_admissible {S : TrafficSignal} (G : SLGrid S) (tY : ℝ)
    {A_YR : ℕ → ℕ → ℕ → ℝ} {A_G : ℕ → ℕ → ℝ}
    (hYR : ∀ i ≤ G.Nd, ∀ j ≤ G.Nv, ∀ k ≤ G.Nt, A_YR i j k ∈ controlSet S)
    (hG : ∀ i ≤ G.Nd, ∀ j ≤ G.Nv, A_G i j ∈ controlSet S)
    {y : ℝ → StateVec} (hy : Continuous y) :
    Measurable (detTracedFeedback G tY A_YR A_G y) ∧
      ∀ s, detTracedFeedback G tY A_YR A_G y s ∈ controlSet S := by
  have hmG : Measurable (fun s ↦ gridSpatialInterp G A_G (y s)) := by
    simpa only [Function.comp_def] using ((continuous_gridSpatialInterp G A_G).comp hy).measurable
  have hm : Measurable (detTracedFeedback G tY A_YR A_G y) := by
    rw [show detTracedFeedback G tY A_YR A_G y = _ from
      funext (detTracedFeedback_def G tY A_YR A_G y)]
    exact Measurable.ite (measurableSet_Iio (a := tG S tY))
      (measurable_gridTrilinearInterp_along G tY A_YR hy) hmG
  refine ⟨hm, fun s ↦ ?_⟩
  rw [detTracedFeedback_def]; split_ifs
  · exact gridTrilinearInterp_mem_controlSet G tY hYR (y s) s
  · rw [mem_controlSet_iff]
    exact gridSpatialInterp_mem_Icc G (fun i hi j hj ↦ mem_controlSet_iff.mp (hG i hi j hj)) (y s)

end Stage3AndTrajectoryTracing

end Papers.arxiv_2201_04521
