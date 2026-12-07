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

public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2201_04521.NumericsCutCells

import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal Driving Under Traffic Signal Uncertainty: Stage 2 Red / Pass-1 Cut-Cell Solver

Formalizes the Stage-2 Pass-1 / deterministic red-phase (`[T_R, T_G)`) semi-Lagrangian fixed-point
time-slice solver and backward temporal sweep from Section 4.2 (`numerics.tex:84–110`,
`eqn:sl_tHJB`) of Mallory E. Gaspard and Alexander Vladimirsky, *"Optimal Driving Under Traffic
Signal Uncertainty"* (`arXiv:2201.04521`, CC BY 4.0):

* Adaptive cut-cell step size `adaptiveRedStep`, preserving $d \ge d_\alpha(v)$ in Pass 1 / Phase
  $R$ whenever $d > d_\alpha(v)$ and $v \in [0, \bar{v}]$.
* Finite time-slice grid carrier `SliceGrid G` (`Fin (G.Nd + 1) × Fin (G.Nv + 1) → ℝ`) with
  embeddings `toGridFun` and `ofGridFun`.
* Contraction-mapping slice fixed-point operator `stage2RedSliceOp` combining
  `spaceTimeCutCellEval`, `gridRedCutInterp`, and `redBoundaryFormula`.
* Unique fixed-point slice solver `stage2RedSliceSolve` with sharp $\ell^\infty$-nonexpansiveness
  (constant $1$), monotonicity, nonnegativity, uncut-cell reduction, and backward temporal sweep
  `stage2RedSweep` starting from Stage-1 terminal condition $U^{N_t} = Q$.

## Main declarations

* `Papers.arxiv_2201_04521.adaptiveRedStep`, `adaptiveRedStep_feasible`,
  `adaptiveRedStep_eq_dtSlice_of_far`.
* `Papers.arxiv_2201_04521.SliceGrid`, `toGridFun`, `ofGridFun`, `stage2RedSliceOp`,
  `contractingWith_stage2RedSliceOp`, `stage2RedSliceSolve`, `abs_stage2RedSliceSolve_sub_le`,
  `stage2RedSliceSolve_eq_slNodeUpdate_of_uncut`, `stage2RedSweep`.

## Source correspondence

* `numerics.tex` lines 84–110 (`eqn:sl_tHJB`).

## Formalization Notes

None in this module. All proofs use standard Lean axioms.
-/

public section
noncomputable section
namespace Papers.arxiv_2201_04521
open Filter MeasureTheory Metric NumericalAnalysis Set Topology
open scoped NNReal

/-! ### Adaptive Red / Pass-1 Cut-Cell Timestep -/

section AdaptiveRedStep

/-- Adaptive red-phase / Pass-1 cut-cell step size $\tau \in (0, \Delta t_{\mathrm{slice}}]$
guaranteeing that $\tilde{d}^a \ge d_\alpha(\tilde{v}^a)$ across all $a \in [-\alpha, \beta]$ and
$s \in [0, \tau]$ whenever $d > d_\alpha(v)$ and $v \in [0, \bar{v}]$. -/
def adaptiveRedStep (S : TrafficSignal) (dtSlice : ℝ) (x : StateVec) : ℝ :=
  min dtSlice
    ((phiAlpha S x - S.dEll) / ((S.vBar + (dtSlice / 2) * S.beta) * (1 + S.beta / S.alpha)))

lemma adaptiveRedStep_def (S : TrafficSignal) (dtSlice : ℝ) (x : StateVec) :
    adaptiveRedStep S dtSlice x = min dtSlice
      ((phiAlpha S x - S.dEll) /
        ((S.vBar + (dtSlice / 2) * S.beta) * (1 + S.beta / S.alpha))) := by
  have _ := S; rw [adaptiveRedStep]

@[simp, grind =] lemma adaptiveRedStep_apply (S : TrafficSignal) (dtSlice : ℝ) (x : StateVec) :
    adaptiveRedStep S dtSlice x = min dtSlice
      ((phiAlpha S x - S.dEll) /
        ((S.vBar + (dtSlice / 2) * S.beta) * (1 + S.beta / S.alpha))) := by
  rw [adaptiveRedStep]

theorem adaptiveRedStep_mem_Ioc {S : TrafficSignal} {dtSlice : ℝ} (hdt : 0 < dtSlice)
    {x : StateVec} (hd : dAlpha S (vCoord x) < dCoord x) :
    adaptiveRedStep S dtSlice x ∈ Set.Ioc 0 dtSlice := by
  have hgap : 0 < phiAlpha S x - S.dEll := by
    rw [dAlpha_apply] at hd; rw [phiAlpha_apply]; linarith
  have hM_pos : 0 < (S.vBar + (dtSlice / 2) * S.beta) * (1 + S.beta / S.alpha) := by
    have := S.vBar_pos; have := S.beta_pos; have := S.alpha_pos; positivity
  rw [adaptiveRedStep_def]
  exact ⟨lt_min hdt (div_pos hgap hM_pos), min_le_left _ _⟩

theorem adaptiveRedStep_feasible {S : TrafficSignal} {dtSlice : ℝ} (hdt : 0 < dtSlice)
    {x : StateVec} (hd : dAlpha S (vCoord x) < dCoord x) (hv : vCoord x ∈ Set.Icc 0 S.vBar)
    {a : ℝ} (ha : a ∈ controlSet S) {s : ℝ} (hs : s ∈ Set.Icc 0 (adaptiveRedStep S dtSlice x)) :
    dAlpha S (vCoord (slFoot x a s)) ≤ dCoord (slFoot x a s) := by
  let M : ℝ := (S.vBar + (dtSlice / 2) * S.beta) * (1 + S.beta / S.alpha)
  have hM_pos : 0 < M := by
    dsimp [M]; have := S.vBar_pos; have := S.beta_pos; have := S.alpha_pos; positivity
  rw [dAlpha_slFoot_le_iff]
  rcases mem_controlSet_iff.mp ha with ⟨ha_lo, ha_hi⟩
  have hfac_nn : 0 ≤ 1 + a / S.alpha := by
    have : -1 ≤ a / S.alpha := by rw [le_div_iff₀ S.alpha_pos]; linarith
    linarith
  have hfac_le : 1 + a / S.alpha ≤ 1 + S.beta / S.alpha :=
    add_le_add_right (div_le_div_of_nonneg_right ha_hi S.alpha_pos.le) 1
  have hτ_le : adaptiveRedStep S dtSlice x ≤ dtSlice :=
    (adaptiveRedStep_mem_Ioc hdt hd).2
  have hs_dt : s ≤ dtSlice := hs.2.trans hτ_le
  have hs_M : s * M ≤ phiAlpha S x - S.dEll := by
    rw [adaptiveRedStep_def] at hs
    exact (le_div_iff₀ hM_pos).mp (hs.2.trans (min_le_right _ _))
  have ht1 : s * vCoord x * (1 + a / S.alpha) ≤ s * S.vBar * (1 + S.beta / S.alpha) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv.2 hs.1) hfac_nn).trans
      (mul_le_mul_of_nonneg_left hfac_le (mul_nonneg hs.1 S.vBar_pos.le))
  have ha_le : (s ^ 2 / 2) * a ≤ s * ((dtSlice / 2) * S.beta) := by
    calc (s ^ 2 / 2) * a ≤ (s ^ 2 / 2) * S.beta :=
          mul_le_mul_of_nonneg_left ha_hi (by positivity)
      _ = s * ((s / 2) * S.beta) := by ring
      _ ≤ s * ((dtSlice / 2) * S.beta) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) S.beta_pos.le) hs.1
  have ht2 : (s ^ 2 / 2) * a * (1 + a / S.alpha) ≤
      s * ((dtSlice / 2) * S.beta) * (1 + S.beta / S.alpha) :=
    (mul_le_mul_of_nonneg_right ha_le hfac_nn).trans (mul_le_mul_of_nonneg_left hfac_le
      (mul_nonneg hs.1 (mul_nonneg (half_pos hdt).le S.beta_pos.le)))
  have hsum : s * S.vBar * (1 + S.beta / S.alpha) +
      s * ((dtSlice / 2) * S.beta) * (1 + S.beta / S.alpha) = s * M := by dsimp [M]; ring
  linarith

theorem adaptiveRedStep_eq_dtSlice_of_far {S : TrafficSignal} {dtSlice : ℝ} (hdt : 0 < dtSlice)
    {x : StateVec}
    (hfar : (S.vBar + (dtSlice / 2) * S.beta) * (1 + S.beta / S.alpha) * dtSlice ≤
      phiAlpha S x - S.dEll) :
    adaptiveRedStep S dtSlice x = dtSlice := by
  have hM_pos : 0 < (S.vBar + (dtSlice / 2) * S.beta) * (1 + S.beta / S.alpha) := by
    have := S.vBar_pos; have := S.beta_pos; have := S.alpha_pos; positivity
  rw [adaptiveRedStep_def]
  exact min_eq_left ((le_div_iff₀ hM_pos).mpr (by linarith))

end AdaptiveRedStep

/-! ### Stage 2 Spatial-Slice Grid Carrier & Pass 1 (Red / Wait-for-Green) Fixed-Point Solver -/

section Stage2RedSolver

/-- Finite time-slice grid carrier `Fin (G.Nd + 1) × Fin (G.Nv + 1) → ℝ` equipped with the
complete $\ell^\infty$ metric (`dist U V = sup_{i, j} |U (i, j) - V (i, j)|`). -/
abbrev SliceGrid {S : TrafficSignal} (G : SLGrid S) : Type :=
  Fin (G.Nd + 1) × Fin (G.Nv + 1) → ℝ

/-- Embed a finite `SliceGrid G` into `ℕ → ℕ → ℝ` (zero outside `{0, ..., G.Nd} × {0, ..., G.Nv}`).
-/
def toGridFun {S : TrafficSignal} (G : SLGrid S) (U : SliceGrid G) (i j : ℕ) : ℝ :=
  if hi : i ≤ G.Nd then if hj : j ≤ G.Nv then U (⟨i, by omega⟩, ⟨j, by omega⟩) else 0 else 0

/-- Restrict a table `U : ℕ → ℕ → ℝ` to `SliceGrid G`. -/
def ofGridFun {S : TrafficSignal} (G : SLGrid S) (U : ℕ → ℕ → ℝ) : SliceGrid G :=
  fun p ↦ U p.1.val p.2.val

@[simp, grind =] lemma toGridFun_apply {S : TrafficSignal} (G : SLGrid S) (U : SliceGrid G)
    {i j : ℕ} (hi : i ≤ G.Nd) (hj : j ≤ G.Nv) :
    toGridFun G U i j = U (⟨i, by omega⟩, ⟨j, by omega⟩) := by
  rw [toGridFun, dite_eq_left hi, dite_eq_left hj]

@[simp, grind =] lemma ofGridFun_apply {S : TrafficSignal} (G : SLGrid S) (U : ℕ → ℕ → ℝ)
    (p : Fin (G.Nd + 1) × Fin (G.Nv + 1)) :
    ofGridFun G U p = U p.1.val p.2.val := by
  rw [ofGridFun]

lemma toGridFun_ofGridFun {S : TrafficSignal} (G : SLGrid S) (U : ℕ → ℕ → ℝ) {i j : ℕ}
    (hi : i ≤ G.Nd) (hj : j ≤ G.Nv) :
    toGridFun G (ofGridFun G U) i j = U i j := by
  have _ := G; simp [hi, hj]

lemma ofGridFun_toGridFun {S : TrafficSignal} (G : SLGrid S) (U : SliceGrid G) :
    ofGridFun G (toGridFun G U) = U := by
  ext ⟨i, j⟩
  simp [Nat.le_of_lt_succ i.isLt, Nat.le_of_lt_succ j.isLt]

lemma dCoord_gridState {S : TrafficSignal} (G : SLGrid S) (i j : ℕ) :
    dCoord (G.gridState i j) = G.gridPos i := by
  rw [SLGrid.gridState_apply G, dCoord_stateVec]

lemma vCoord_gridState {S : TrafficSignal} (G : SLGrid S) (i j : ℕ) :
    vCoord (G.gridState i j) = G.gridVel j := by
  rw [SLGrid.gridState_apply G, vCoord_stateVec]

lemma dist_sliceGrid_le_iff {S : TrafficSignal} (G : SLGrid S) {U V : SliceGrid G} {C : ℝ}
    (hC : 0 ≤ C) :
    dist U V ≤ C ↔ ∀ p, |U p - V p| ≤ C := by
  have _ := (U : SliceGrid G)
  simpa [Real.dist_eq] using (dist_pi_le_iff (f := U) (g := V) hC)

lemma dist_sliceGrid_le_iff_toGridFun {S : TrafficSignal} (G : SLGrid S) {U V : SliceGrid G}
    {C : ℝ} (hC : 0 ≤ C) :
    dist U V ≤ C ↔ ∀ i ≤ G.Nd, ∀ j ≤ G.Nv, |toGridFun G U i j - toGridFun G V i j| ≤ C := by
  rw [dist_sliceGrid_le_iff G hC]
  constructor
  · intro h i hi j hj; rw [toGridFun_apply G U hi hj, toGridFun_apply G V hi hj]; exact h _
  · intro h ⟨i, j⟩
    simpa [Nat.le_of_lt_succ i.isLt, Nat.le_of_lt_succ j.isLt] using
      h i.val (Nat.le_of_lt_succ i.isLt) j.val (Nat.le_of_lt_succ j.isLt)

private lemma redBoundaryFormula_bddBelow {S : TrafficSignal} (tY t dtSlice : ℝ)
    (ht : t + dtSlice ≤ tG S tY) (_hdt : 0 ≤ dtSlice) {Q_int : StateVec → ℝ}
    {m : ℝ} (hm : ∀ x, m ≤ Q_int x) :
    (∀ v ∈ Set.Icc 0 S.vBar, m ≤ redBoundaryFormula S tY Q_int v t) ∧
      (∀ v ∈ Set.Icc 0 S.vBar, m ≤ redBoundaryFormula S tY Q_int v (t + dtSlice)) := by
  have h1 : t ≤ tG S tY := by linarith
  have hge : ∀ s ≤ tG S tY, ∀ v ∈ Set.Icc 0 S.vBar, m ≤ redBoundaryFormula S tY Q_int v s := by
    intro s hs v hv
    rw [redBoundaryFormula_def]
    have ha : 0 ≤ min (v / S.alpha) (tG S tY - s) :=
      le_min (div_nonneg hv.1 S.alpha_pos.le) (sub_nonneg.mpr hs)
    have h2 : 0 ≤ min (v / S.alpha) (tG S tY - s) * S.c2 * S.alpha ^ 2 :=
      mul_nonneg (mul_nonneg ha S.c2_nonneg) (sq_nonneg S.alpha)
    have h3 : 0 ≤ S.c3 * (tG S tY - s) := mul_nonneg S.c3_nonneg (sub_nonneg.mpr hs)
    linarith [hm (odeTraj s (stateVec (dAlpha S v) v) (brakingControl S s v) (tG S tY))]
  exact ⟨hge t h1, hge (t + dtSlice) ht⟩

private lemma foot_mem_red {S : TrafficSignal} (G : SLGrid S) {dtSlice : ℝ} (hdt : 0 < dtSlice)
    (hdt_le : dtSlice ≤ G.dt) {i : Fin (G.Nd + 1)} {j : Fin (G.Nv + 1)}
    (hd : dAlpha S (G.gridVel j.val) < G.gridPos i.val)
    {a : ℝ} (ha : a ∈ G.gridControlSet j.val) :
    let τ := adaptiveRedStep S dtSlice (G.gridState i.val j.val)
    let foot := slFoot (G.gridState i.val j.val) a τ
    dCoord foot ∈ Set.Icc (G.gridPos 0) (G.gridPos G.Nd) ∧
      vCoord foot ∈ Set.Icc 0 S.vBar ∧ dAlpha S (vCoord foot) ≤ dCoord foot := by
  intro τ foot
  have hd_state : dAlpha S (vCoord (G.gridState i.val j.val)) <
      dCoord (G.gridState i.val j.val) := by
    rwa [dCoord_gridState, vCoord_gridState]
  have hτ_mem := adaptiveRedStep_mem_Ioc hdt hd_state
  have hi_pos : 1 ≤ i.val := by
    by_contra hlt
    have hi0 : i.val = 0 := by omega
    have hda := dEll_le_dAlpha S (G.gridVel j.val)
    rw [hi0, G.gridPos_zero] at hd
    linarith [S.dStar_lt_dEll]
  have hi_le : i.val ≤ G.Nd := Nat.le_of_lt_succ i.isLt
  have hj_le : j.val ≤ G.Nv := Nat.le_of_lt_succ j.isLt
  obtain ⟨hv_foot, _, hd_foot⟩ :=
    slFoot_cfl_bounds G i.val hj_le ha ⟨hτ_mem.1.le, hτ_mem.2.trans hdt_le⟩
  have hd0 : G.gridPos 0 ≤ G.gridPos i.val - G.dd := by
    rw [G.gridPos_zero, G.gridPos_def]
    have hi_r : (1 : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast hi_pos
    nlinarith [G.dd_pos]
  have hdi : G.gridPos i.val ≤ G.gridPos G.Nd := by
    rw [G.gridPos_def, G.gridPos_def]
    linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi_le) G.dd_pos.le]
  refine ⟨⟨hd0.trans hd_foot.1, hd_foot.2.trans hdi⟩, hv_foot, ?_⟩
  have hv_st : vCoord (G.gridState i.val j.val) ∈ Set.Icc 0 S.vBar := by
    rw [vCoord_gridState]; exact G.gridVel_mem_Icc hj_le
  exact adaptiveRedStep_feasible hdt hd_state hv_st
    (G.gridControlSet_subset_controlSet j.val ha) ⟨hτ_mem.1.le, le_rfl⟩

/-- Stage-2 Pass-1 / Red-phase time-slice Bellman operator `U_curr ↦ stage2RedSliceOp ... U_curr`:
assigns `redBoundaryFormula` on $d \le d_\alpha(v)$ and solves `eqn:sl_tHJB` on $d > d_\alpha(v)$
using `adaptiveRedStep`, `spaceTimeCutCellEval`, and `gridRedCutInterp`. -/
def stage2RedSliceOp {S : TrafficSignal} (G : SLGrid S) (tY dtSlice t : ℝ)
    (Q_int : StateVec → ℝ) (U_next U_curr : SliceGrid G) : SliceGrid G :=
  fun p ↦
    let i := p.1.val
    let j := p.2.val
    if G.gridPos i ≤ dAlpha S (G.gridVel j) then
      redBoundaryFormula S tY Q_int (G.gridVel j) t
    else
      let τ := adaptiveRedStep S dtSlice (G.gridState i j)
      let bCurr := fun v ↦ redBoundaryFormula S tY Q_int v t
      let bNext := fun v ↦ redBoundaryFormula S tY Q_int v (t + dtSlice)
      slNodeUpdate G τ
        (spaceTimeCutCellEval dtSlice τ
          (gridRedCutInterp G (toGridFun G U_curr) bCurr)
          (gridRedCutInterp G (toGridFun G U_next) bNext))
        i j

lemma stage2RedSliceOp_def {S : TrafficSignal} (G : SLGrid S) (tY dtSlice t : ℝ)
    (Q_int : StateVec → ℝ) (U_next U_curr : SliceGrid G)
    (p : Fin (G.Nd + 1) × Fin (G.Nv + 1)) :
    stage2RedSliceOp G tY dtSlice t Q_int U_next U_curr p =
      if G.gridPos p.1.val ≤ dAlpha S (G.gridVel p.2.val) then
        redBoundaryFormula S tY Q_int (G.gridVel p.2.val) t
      else
        let τ := adaptiveRedStep S dtSlice (G.gridState p.1.val p.2.val)
        let bCurr := fun v ↦ redBoundaryFormula S tY Q_int v t
        let bNext := fun v ↦ redBoundaryFormula S tY Q_int v (t + dtSlice)
        slNodeUpdate G τ
          (spaceTimeCutCellEval dtSlice τ
            (gridRedCutInterp G (toGridFun G U_curr) bCurr)
            (gridRedCutInterp G (toGridFun G U_next) bNext))
          p.1.val p.2.val := by
  rw [stage2RedSliceOp]

/-- Uniform contraction factor $K_{\mathrm{red}} = \max_{i,j} (1 - \tau_{ij} / \Delta t) < 1$
for `stage2RedSliceOp`. -/
def redSliceContractConst {S : TrafficSignal} (G : SLGrid S) (dtSlice : ℝ) : ℝ≥0 :=
  Finset.univ.sup fun p : Fin (G.Nd + 1) × Fin (G.Nv + 1) ↦
    Real.toNNReal
      (if dAlpha S (G.gridVel p.2.val) < G.gridPos p.1.val then
        1 - adaptiveRedStep S dtSlice (G.gridState p.1.val p.2.val) / dtSlice
      else 0)

theorem redSliceContractConst_lt_one {S : TrafficSignal} (G : SLGrid S) {dtSlice : ℝ}
    (hdt : 0 < dtSlice) : redSliceContractConst G dtSlice < 1 := by
  rw [redSliceContractConst, Finset.sup_lt_iff zero_lt_one]
  intro p _
  split_ifs with hd
  · have hd_st : dAlpha S (vCoord (G.gridState p.1.val p.2.val)) <
        dCoord (G.gridState p.1.val p.2.val) := by
      rwa [dCoord_gridState, vCoord_gridState]
    have hτ := adaptiveRedStep_mem_Ioc hdt hd_st
    have hnn : 0 ≤ 1 - adaptiveRedStep S dtSlice (G.gridState p.1.val p.2.val) / dtSlice :=
      sub_nonneg.mpr ((div_le_one hdt).mpr hτ.2)
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hnn, NNReal.coe_one]
    linarith [div_pos hτ.1 hdt]
  · simp

private lemma bddBelow_redSlice {S : TrafficSignal} (G : SLGrid S) (tY dtSlice t : ℝ)
    (hdt : 0 < dtSlice) (hdt_le : dtSlice ≤ G.dt) (ht : t + dtSlice ≤ tG S tY)
    {Q_int : StateVec → ℝ} {m : ℝ} (hm : ∀ x, m ≤ Q_int x)
    (U_next U_curr : SliceGrid G) {i : Fin (G.Nd + 1)} {j : Fin (G.Nv + 1)}
    (hd : dAlpha S (G.gridVel j.val) < G.gridPos i.val) :
    let τ := adaptiveRedStep S dtSlice (G.gridState i.val j.val)
    let bCurr := fun v ↦ redBoundaryFormula S tY Q_int v t
    let bNext := fun v ↦ redBoundaryFormula S tY Q_int v (t + dtSlice)
    BddBelow ((slControlObj S (G.gridState i.val j.val) τ
      (spaceTimeCutCellEval dtSlice τ
        (gridRedCutInterp G (toGridFun G U_curr) bCurr)
        (gridRedCutInterp G (toGridFun G U_next) bNext))) '' G.gridControlSet j.val) := by
  intro τ bCurr bNext
  let mC := Finset.univ.inf' Finset.univ_nonempty U_curr
  let mN := Finset.univ.inf' Finset.univ_nonempty U_next
  let m₀ := min m (min mC mN)
  obtain ⟨hbC, hbN⟩ := redBoundaryFormula_bddBelow tY t dtSlice ht hdt.le hm
  have hd_st : dAlpha S (vCoord (G.gridState i.val j.val)) <
      dCoord (G.gridState i.val j.val) := by
    rwa [dCoord_gridState, vCoord_gridState]
  have hτ_mem := adaptiveRedStep_mem_Ioc hdt hd_st
  refine bddBelow_slControlObj_of_bddBelow G hτ_mem.1.le (m := m₀) fun a ha ↦ ?_
  obtain ⟨hfd, hfv, hff⟩ := foot_mem_red G hdt hdt_le hd ha
  have hev : spaceTimeCutCellEval dtSlice τ (fun _ ↦ m₀) (fun _ ↦ m₀)
      (slFoot (G.gridState i.val j.val) a τ) = m₀ := by
    rw [spaceTimeCutCellEval_apply]; ring
  rw [← hev]
  refine spaceTimeCutCellEval_mono hdt ⟨hτ_mem.1.le, hτ_mem.2⟩ _ ?_ ?_
  · exact le_gridRedCutInterp G hfd hfv hff
      (fun i' hi' j' hj' _ ↦ by
        rw [toGridFun_apply G U_curr hi' hj']
        exact (min_le_right _ _).trans ((min_le_left _ _).trans
          (Finset.inf'_le U_curr (Finset.mem_univ _))))
      fun v hv ↦ (min_le_left _ _).trans (hbC v hv)
  · exact le_gridRedCutInterp G hfd hfv hff
      (fun i' hi' j' hj' _ ↦ by
        rw [toGridFun_apply G U_next hi' hj']
        exact (min_le_right _ _).trans ((min_le_right _ _).trans
          (Finset.inf'_le U_next (Finset.mem_univ _))))
      fun v hv ↦ (min_le_left _ _).trans (hbN v hv)

theorem contractingWith_stage2RedSliceOp {S : TrafficSignal} (G : SLGrid S) {tY dtSlice t : ℝ}
    (hdt : 0 < dtSlice) (hdt_le : dtSlice ≤ G.dt) (ht : t + dtSlice ≤ tG S tY)
    {Q_int : StateVec → ℝ} (hm : ∃ m, ∀ x, m ≤ Q_int x) (U_next : SliceGrid G) :
    ContractingWith (redSliceContractConst G dtSlice)
      (stage2RedSliceOp G tY dtSlice t Q_int U_next) := by
  obtain ⟨m, hm⟩ := hm
  refine ⟨redSliceContractConst_lt_one G hdt, ?_⟩
  rw [lipschitzWith_iff_dist_le_mul]
  intro U V
  refine (dist_sliceGrid_le_iff G
    (mul_nonneg (redSliceContractConst G dtSlice).2 dist_nonneg)).mpr fun ⟨i, j⟩ ↦ ?_
  rw [stage2RedSliceOp_def, stage2RedSliceOp_def]
  by_cases hd : G.gridPos i.val ≤ dAlpha S (G.gridVel j.val)
  · simp only [hd, ↓reduceIte, sub_self, abs_zero]
    exact mul_nonneg (redSliceContractConst G dtSlice).2 dist_nonneg
  · have hd_lt : dAlpha S (G.gridVel j.val) < G.gridPos i.val := not_le.mp hd
    simp only [hd, ↓reduceIte]
    let τ := adaptiveRedStep S dtSlice (G.gridState i.val j.val)
    have hd_st : dAlpha S (vCoord (G.gridState i.val j.val)) <
        dCoord (G.gridState i.val j.val) := by
      rwa [dCoord_gridState, vCoord_gridState]
    have hτ_mem := adaptiveRedStep_mem_Ioc hdt hd_st
    have hbddU := bddBelow_redSlice G tY dtSlice t hdt hdt_le ht hm U_next U hd_lt
    have hbddV := bddBelow_redSlice G tY dtSlice t hdt hdt_le ht hm U_next V hd_lt
    have hsub := abs_slNodeUpdate_sub_le_of_bddBelow G τ hbddU hbddV
      (C := (1 - τ / dtSlice) * dist U V) fun a ha ↦ ?_
    · have hκ_le : 1 - τ / dtSlice ≤ (redSliceContractConst G dtSlice : ℝ) := by
        have hle := Finset.le_sup (f := fun p : Fin (G.Nd + 1) × Fin (G.Nv + 1) ↦
          Real.toNNReal (if dAlpha S (G.gridVel p.2.val) < G.gridPos p.1.val then
            1 - adaptiveRedStep S dtSlice (G.gridState p.1.val p.2.val) / dtSlice else 0))
          (Finset.mem_univ (i, j))
        have hle_r : ((Real.toNNReal (if dAlpha S (G.gridVel j.val) < G.gridPos i.val then
            1 - τ / dtSlice else 0) : ℝ≥0) : ℝ) ≤ (redSliceContractConst G dtSlice : ℝ) := by
          exact_mod_cast hle
        have hτ_nn : 0 ≤ 1 - τ / dtSlice := sub_nonneg.mpr ((div_le_one hdt).mpr hτ_mem.2)
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hd_lt h, Real.coe_toNNReal _ hτ_nn] at hle_r
        exact hle_r
      exact hsub.trans (mul_le_mul_of_nonneg_right hκ_le dist_nonneg)
    · obtain ⟨hfd, hfv, hff⟩ := foot_mem_red G hdt hdt_le hd_lt ha
      let bCurr : ℝ → ℝ := fun v ↦ redBoundaryFormula S tY Q_int v t
      have hU := abs_gridRedCutInterp_sub_le G (b₁ := bCurr) (b₂ := bCurr) (C := dist U V)
        hfd hfv hff
        (fun i' hi' j' hj' _ ↦
          (dist_sliceGrid_le_iff_toGridFun G (U := U) (V := V) dist_nonneg).mp le_rfl i' hi' j' hj')
        (fun v _ ↦ by rw [sub_self, abs_zero]; exact dist_nonneg)
      have hN : |gridRedCutInterp G (toGridFun G U_next)
          (fun v ↦ redBoundaryFormula S tY Q_int v (t + dtSlice))
          (slFoot (G.gridState i.val j.val) a τ) -
        gridRedCutInterp G (toGridFun G U_next)
          (fun v ↦ redBoundaryFormula S tY Q_int v (t + dtSlice))
          (slFoot (G.gridState i.val j.val) a τ)| ≤ 0 := by rw [sub_self, abs_zero]
      have hEval := abs_spaceTimeCutCellEval_sub_le_weighted hdt ⟨hτ_mem.1.le, hτ_mem.2⟩
        (slFoot (G.gridState i.val j.val) a τ) hU hN
      rw [mul_zero, add_zero] at hEval
      exact hEval

/-- Unique fixed-point time-slice solution for Pass 1 / Red phase via `ContractingWith.fixedPoint`.
-/
def stage2RedSliceSolve {S : TrafficSignal} (G : SLGrid S) {tY dtSlice t : ℝ}
    (hdt : 0 < dtSlice) (hdt_le : dtSlice ≤ G.dt) (ht : t + dtSlice ≤ tG S tY)
    {Q_int : StateVec → ℝ} (hm : ∃ m, ∀ x, m ≤ Q_int x) (U_next : SliceGrid G) : SliceGrid G :=
  (contractingWith_stage2RedSliceOp G hdt hdt_le ht hm U_next).fixedPoint
    (stage2RedSliceOp G tY dtSlice t Q_int U_next)

theorem stage2RedSliceSolve_fixed {S : TrafficSignal} (G : SLGrid S) {tY dtSlice t : ℝ}
    (hdt : 0 < dtSlice) (hdt_le : dtSlice ≤ G.dt) (ht : t + dtSlice ≤ tG S tY)
    {Q_int : StateVec → ℝ} (hm : ∃ m, ∀ x, m ≤ Q_int x) (U_next : SliceGrid G) :
    stage2RedSliceOp G tY dtSlice t Q_int U_next
        (stage2RedSliceSolve G hdt hdt_le ht hm U_next) =
      stage2RedSliceSolve G hdt hdt_le ht hm U_next :=
  (contractingWith_stage2RedSliceOp G hdt hdt_le ht hm U_next).fixedPoint_isFixedPt

theorem stage2RedSliceSolve_unique {S : TrafficSignal} (G : SLGrid S) {tY dtSlice t : ℝ}
    (hdt : 0 < dtSlice) (hdt_le : dtSlice ≤ G.dt) (ht : t + dtSlice ≤ tG S tY)
    {Q_int : StateVec → ℝ} (hm : ∃ m, ∀ x, m ≤ Q_int x) (U_next U : SliceGrid G)
    (hU : stage2RedSliceOp G tY dtSlice t Q_int U_next U = U) :
    U = stage2RedSliceSolve G hdt hdt_le ht hm U_next :=
  (contractingWith_stage2RedSliceOp G hdt hdt_le ht hm U_next).fixedPoint_unique hU

theorem stage2RedSliceSolve_tendsto_iterate {S : TrafficSignal} (G : SLGrid S) {tY dtSlice t : ℝ}
    (hdt : 0 < dtSlice) (hdt_le : dtSlice ≤ G.dt) (ht : t + dtSlice ≤ tG S tY)
    {Q_int : StateVec → ℝ} (hm : ∃ m, ∀ x, m ≤ Q_int x) (U_next U₀ : SliceGrid G) :
    Tendsto (fun m ↦ (stage2RedSliceOp G tY dtSlice t Q_int U_next)^[m] U₀) atTop
      (𝓝 (stage2RedSliceSolve G hdt hdt_le ht hm U_next)) :=
  (contractingWith_stage2RedSliceOp G hdt hdt_le ht hm U_next).tendsto_iterate_fixedPoint U₀

private lemma stage2RedSliceOp_nonneg {S : TrafficSignal} (G : SLGrid S) {tY dtSlice t : ℝ}
    (hdt : 0 < dtSlice) (hdt_le : dtSlice ≤ G.dt) (ht : t + dtSlice ≤ tG S tY)
    {Q_int : StateVec → ℝ} (hQ : ∀ x, 0 ≤ Q_int x) {U_next U_curr : SliceGrid G}
    (hN : ∀ p, 0 ≤ U_next p) (hC : ∀ p, 0 ≤ U_curr p) (p : Fin (G.Nd + 1) × Fin (G.Nv + 1)) :
    0 ≤ stage2RedSliceOp G tY dtSlice t Q_int U_next U_curr p := by
  rw [stage2RedSliceOp_def]
  obtain ⟨hbC, hbN⟩ := redBoundaryFormula_bddBelow tY t dtSlice ht hdt.le hQ
  by_cases hd : G.gridPos p.1.val ≤ dAlpha S (G.gridVel p.2.val)
  · simp only [hd, ↓reduceIte]
    exact hbC (G.gridVel p.2.val) (G.gridVel_mem_Icc (Nat.le_of_lt_succ p.2.isLt))
  · have hd_lt : dAlpha S (G.gridVel p.2.val) < G.gridPos p.1.val := not_le.mp hd
    simp only [hd, ↓reduceIte]
    have hd_st : dAlpha S (vCoord (G.gridState p.1.val p.2.val)) <
        dCoord (G.gridState p.1.val p.2.val) := by
      rwa [dCoord_gridState, vCoord_gridState]
    have hτ := adaptiveRedStep_mem_Ioc hdt hd_st
    refine slNodeUpdate_nonneg_of_nonneg G hτ.1.le fun a ha ↦ ?_
    obtain ⟨hfd, hfv, hff⟩ := foot_mem_red G hdt hdt_le hd_lt ha
    refine spaceTimeCutCellEval_nonneg hdt ⟨hτ.1.le, hτ.2⟩ _ ?_ ?_
    · exact gridRedCutInterp_nonneg G hfd hfv hff
        (fun i hi j hj _ ↦ by rw [toGridFun_apply G U_curr hi hj]; exact hC _) hbC
    · exact gridRedCutInterp_nonneg G hfd hfv hff
        (fun i hi j hj _ ↦ by rw [toGridFun_apply G U_next hi hj]; exact hN _) hbN

private lemma stage2RedSliceOp_mono {S : TrafficSignal} (G : SLGrid S) {tY dtSlice t : ℝ}
    (hdt : 0 < dtSlice) (hdt_le : dtSlice ≤ G.dt) (ht : t + dtSlice ≤ tG S tY)
    {Q₁ Q₂ : StateVec → ℝ} (hm₁ : ∃ m, ∀ x, m ≤ Q₁ x) (hQ : ∀ x, Q₁ x ≤ Q₂ x)
    {N₁ N₂ C₁ C₂ : SliceGrid G} (hN : ∀ p, N₁ p ≤ N₂ p) (hC : ∀ p, C₁ p ≤ C₂ p)
    (p : Fin (G.Nd + 1) × Fin (G.Nv + 1)) :
    stage2RedSliceOp G tY dtSlice t Q₁ N₁ C₁ p ≤
      stage2RedSliceOp G tY dtSlice t Q₂ N₂ C₂ p := by
  rw [stage2RedSliceOp_def, stage2RedSliceOp_def]
  by_cases hd : G.gridPos p.1.val ≤ dAlpha S (G.gridVel p.2.val)
  · simp only [hd, ↓reduceIte]
    exact redBoundaryFormula_mono S tY (G.gridVel p.2.val) t hQ
  · have hd_lt : dAlpha S (G.gridVel p.2.val) < G.gridPos p.1.val := not_le.mp hd
    simp only [hd, ↓reduceIte]
    obtain ⟨m₁, hm₁⟩ := hm₁
    have hbdd₁ := bddBelow_redSlice G tY dtSlice t hdt hdt_le ht hm₁ N₁ C₁ hd_lt
    have hd_st : dAlpha S (vCoord (G.gridState p.1.val p.2.val)) <
        dCoord (G.gridState p.1.val p.2.val) := by
      rwa [dCoord_gridState, vCoord_gridState]
    have hτ := adaptiveRedStep_mem_Ioc hdt hd_st
    refine slNodeUpdate_mono_of_bddBelow G _ hbdd₁ fun a ha ↦ ?_
    obtain ⟨hfd, hfv, hff⟩ := foot_mem_red G hdt hdt_le hd_lt ha
    refine spaceTimeCutCellEval_mono hdt ⟨hτ.1.le, hτ.2⟩ _ ?_ ?_
    · exact gridRedCutInterp_mono G hfd hfv hff
        (fun i hi j hj _ ↦ by
          rw [toGridFun_apply G C₁ hi hj, toGridFun_apply G C₂ hi hj]; exact hC _)
        fun v _ ↦ redBoundaryFormula_mono S tY v t hQ
    · exact gridRedCutInterp_mono G hfd hfv hff
        (fun i hi j hj _ ↦ by
          rw [toGridFun_apply G N₁ hi hj, toGridFun_apply G N₂ hi hj]; exact hN _)
        fun v _ ↦ redBoundaryFormula_mono S tY v (t + dtSlice) hQ

private lemma abs_stage2RedSliceOp_sub_le {S : TrafficSignal} (G : SLGrid S) {tY dtSlice t C : ℝ}
    (hdt : 0 < dtSlice) (hdt_le : dtSlice ≤ G.dt) (ht : t + dtSlice ≤ tG S tY)
    {Q₁ Q₂ : StateVec → ℝ} (hm₁ : ∃ m, ∀ x, m ≤ Q₁ x) (hm₂ : ∃ m, ∀ x, m ≤ Q₂ x)
    (hQ : ∀ x, |Q₁ x - Q₂ x| ≤ C) {N₁ N₂ C₁ C₂ : SliceGrid G}
    (hN : ∀ p, |N₁ p - N₂ p| ≤ C) (hC : ∀ p, |C₁ p - C₂ p| ≤ C)
    (p : Fin (G.Nd + 1) × Fin (G.Nv + 1)) :
    |stage2RedSliceOp G tY dtSlice t Q₁ N₁ C₁ p -
        stage2RedSliceOp G tY dtSlice t Q₂ N₂ C₂ p| ≤ C := by
  rw [stage2RedSliceOp_def, stage2RedSliceOp_def]
  by_cases hd : G.gridPos p.1.val ≤ dAlpha S (G.gridVel p.2.val)
  · simp only [hd, ↓reduceIte]
    exact abs_redBoundaryFormula_sub_le S tY (G.gridVel p.2.val) t hQ
  · have hd_lt : dAlpha S (G.gridVel p.2.val) < G.gridPos p.1.val := not_le.mp hd
    simp only [hd, ↓reduceIte]
    obtain ⟨m₁, hm₁⟩ := hm₁
    obtain ⟨m₂, hm₂⟩ := hm₂
    have hbdd₁ := bddBelow_redSlice G tY dtSlice t hdt hdt_le ht hm₁ N₁ C₁ hd_lt
    have hbdd₂ := bddBelow_redSlice G tY dtSlice t hdt hdt_le ht hm₂ N₂ C₂ hd_lt
    have hd_st : dAlpha S (vCoord (G.gridState p.1.val p.2.val)) <
        dCoord (G.gridState p.1.val p.2.val) := by
      rwa [dCoord_gridState, vCoord_gridState]
    have hτ := adaptiveRedStep_mem_Ioc hdt hd_st
    refine abs_slNodeUpdate_sub_le_of_bddBelow G _ hbdd₁ hbdd₂ fun a ha ↦ ?_
    obtain ⟨hfd, hfv, hff⟩ := foot_mem_red G hdt hdt_le hd_lt ha
    refine abs_spaceTimeCutCellEval_sub_le hdt ⟨hτ.1.le, hτ.2⟩ _ ?_ ?_
    · exact abs_gridRedCutInterp_sub_le G hfd hfv hff
        (fun i hi j hj _ ↦ by
          rw [toGridFun_apply G C₁ hi hj, toGridFun_apply G C₂ hi hj]; exact hC _)
        fun v _ ↦ abs_redBoundaryFormula_sub_le S tY v t hQ
    · exact abs_gridRedCutInterp_sub_le G hfd hfv hff
        (fun i hi j hj _ ↦ by
          rw [toGridFun_apply G N₁ hi hj, toGridFun_apply G N₂ hi hj]; exact hN _)
        fun v _ ↦ abs_redBoundaryFormula_sub_le S tY v (t + dtSlice) hQ

theorem stage2RedSliceSolve_nonneg {S : TrafficSignal} (G : SLGrid S) {tY dtSlice t : ℝ}
    (hdt : 0 < dtSlice) (hdt_le : dtSlice ≤ G.dt) (ht : t + dtSlice ≤ tG S tY)
    {Q_int : StateVec → ℝ} (hQ : ∀ x, 0 ≤ Q_int x)
    {U_next : SliceGrid G} (hN : ∀ p, 0 ≤ U_next p) :
    ∀ p, 0 ≤ stage2RedSliceSolve G hdt hdt_le ht ⟨0, hQ⟩ U_next p := by
  have hit : ∀ m p, 0 ≤ ((stage2RedSliceOp G tY dtSlice t Q_int U_next)^[m] 0) p := by
    intro m; induction m with
    | zero => intro p; simp
    | succ k ih =>
      intro p
      rw [Function.iterate_succ_apply']
      exact stage2RedSliceOp_nonneg G hdt hdt_le ht hQ hN ih p
  intro p
  have htend := ((continuous_apply p).tendsto _).comp
    (stage2RedSliceSolve_tendsto_iterate G hdt hdt_le ht ⟨0, hQ⟩ U_next 0)
  exact ge_of_tendsto htend (Eventually.of_forall fun m ↦ hit m p)

theorem stage2RedSliceSolve_mono {S : TrafficSignal} (G : SLGrid S) {tY dtSlice t : ℝ}
    (hdt : 0 < dtSlice) (hdt_le : dtSlice ≤ G.dt) (ht : t + dtSlice ≤ tG S tY)
    {Q₁ Q₂ : StateVec → ℝ} (hm₁ : ∃ m, ∀ x, m ≤ Q₁ x) (hm₂ : ∃ m, ∀ x, m ≤ Q₂ x)
    (hQ : ∀ x, Q₁ x ≤ Q₂ x) {N₁ N₂ : SliceGrid G} (hN : ∀ p, N₁ p ≤ N₂ p) :
    ∀ p, stage2RedSliceSolve G hdt hdt_le ht hm₁ N₁ p ≤
      stage2RedSliceSolve G hdt hdt_le ht hm₂ N₂ p := by
  let S₂ := stage2RedSliceSolve G hdt hdt_le ht hm₂ N₂
  have hfix : stage2RedSliceOp G tY dtSlice t Q₂ N₂ S₂ = S₂ :=
    stage2RedSliceSolve_fixed G hdt hdt_le ht hm₂ N₂
  have hit : ∀ m p, ((stage2RedSliceOp G tY dtSlice t Q₁ N₁)^[m] S₂) p ≤ S₂ p := by
    intro m; induction m with
    | zero => intro p; simp [S₂]
    | succ k ih =>
      intro p
      rw [Function.iterate_succ_apply']
      calc stage2RedSliceOp G tY dtSlice t Q₁ N₁ ((stage2RedSliceOp G tY dtSlice t Q₁ N₁)^[k] S₂) p
          ≤ stage2RedSliceOp G tY dtSlice t Q₂ N₂ S₂ p :=
              stage2RedSliceOp_mono G hdt hdt_le ht hm₁ hQ hN ih p
        _ = S₂ p := by rw [hfix]
  intro p
  have htend := ((continuous_apply p).tendsto _).comp
    (stage2RedSliceSolve_tendsto_iterate G hdt hdt_le ht hm₁ N₁ S₂)
  exact le_of_tendsto htend (Eventually.of_forall fun m ↦ hit m p)

/-- **Sharp $\ell^\infty$ Stability of `stage2RedSliceSolve`** (Lipschitz constant $1$):
perturbations bounded by $C$ in both the terminal interpolant $Q_{\mathrm{int}}$ and the next
time slice $U_{\mathrm{next}}$ induce fixed-point perturbations bounded by $C$. -/
theorem abs_stage2RedSliceSolve_sub_le {S : TrafficSignal} (G : SLGrid S) {tY dtSlice t C : ℝ}
    (hdt : 0 < dtSlice) (hdt_le : dtSlice ≤ G.dt) (ht : t + dtSlice ≤ tG S tY)
    {Q₁ Q₂ : StateVec → ℝ} (hm₁ : ∃ m, ∀ x, m ≤ Q₁ x) (hm₂ : ∃ m, ∀ x, m ≤ Q₂ x)
    (hQ : ∀ x, |Q₁ x - Q₂ x| ≤ C) {N₁ N₂ : SliceGrid G} (hN : ∀ p, |N₁ p - N₂ p| ≤ C) :
    ∀ p, |stage2RedSliceSolve G hdt hdt_le ht hm₁ N₁ p -
        stage2RedSliceSolve G hdt hdt_le ht hm₂ N₂ p| ≤ C := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hQ (stateVec 0 0))
  have hit : ∀ m p,
      |((stage2RedSliceOp G tY dtSlice t Q₁ N₁)^[m] 0) p -
        ((stage2RedSliceOp G tY dtSlice t Q₂ N₂)^[m] 0) p| ≤ C := by
    intro m; induction m with
    | zero => intro p; simpa using hC
    | succ k ih =>
      intro p
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact abs_stage2RedSliceOp_sub_le G hdt hdt_le ht hm₁ hm₂ hQ hN ih p
  intro p
  have ht1 := ((continuous_apply p).tendsto _).comp
    (stage2RedSliceSolve_tendsto_iterate G hdt hdt_le ht hm₁ N₁ 0)
  have ht2 := ((continuous_apply p).tendsto _).comp
    (stage2RedSliceSolve_tendsto_iterate G hdt hdt_le ht hm₂ N₂ 0)
  exact le_of_tendsto ((ht1.sub ht2).abs) (Eventually.of_forall fun m ↦ hit m p)

/-- **Uncut-Cell Reduction of `stage2RedSliceSolve`**: at any node `(i, j)` strictly right of
$d = d_\alpha(v)$ where `adaptiveRedStep` takes the full step `dtSlice` and all characteristic feet
fall in uncut cells, `stage2RedSliceSolve` reduces identically to `slNodeUpdate` on the next
bilinear slice `gridSpatialInterp G (toGridFun G U_next)`. -/
theorem stage2RedSliceSolve_eq_slNodeUpdate_of_uncut {S : TrafficSignal} (G : SLGrid S)
    {tY dtSlice t : ℝ} (hdt : 0 < dtSlice) (hdt_le : dtSlice ≤ G.dt) (ht : t + dtSlice ≤ tG S tY)
    {Q_int : StateVec → ℝ} (hm : ∃ m, ∀ x, m ≤ Q_int x) (U_next : SliceGrid G)
    {i : Fin (G.Nd + 1)} {j : Fin (G.Nv + 1)}
    (hd : dAlpha S (G.gridVel j.val) < G.gridPos i.val)
    (hfar : adaptiveRedStep S dtSlice (G.gridState i.val j.val) = dtSlice)
    (huncut : ∀ a ∈ G.gridControlSet j.val,
      let foot := slFoot (G.gridState i.val j.val) a dtSlice
      dAlpha S (G.gridVel (G.cellIdxV (vCoord foot) + 1)) ≤ G.gridPos (G.cellIdxD (dCoord foot))) :
    stage2RedSliceSolve G hdt hdt_le ht hm U_next (i, j) =
      slNodeUpdate G dtSlice (gridSpatialInterp G (toGridFun G U_next)) i.val j.val := by
  rw [← stage2RedSliceSolve_fixed G hdt hdt_le ht hm U_next, stage2RedSliceOp_def,
    ite_eq_right_iff.mpr fun h ↦ absurd hd (not_lt.mpr h)]
  dsimp only
  rw [hfar, slNodeUpdate_def, slNodeUpdate_def]
  refine congrArg sInf (Set.image_congr fun a ha ↦ ?_)
  rw [slControlObj_apply, slControlObj_apply]
  congr 1
  have hstep := spaceTimeCutCellEval_dt hdt.ne'
    (gridRedCutInterp G (toGridFun G (stage2RedSliceSolve G hdt hdt_le ht hm U_next))
      (fun v ↦ redBoundaryFormula S tY Q_int v t))
    (gridRedCutInterp G (toGridFun G U_next)
      (fun v ↦ redBoundaryFormula S tY Q_int v (t + dtSlice)))
    (slFoot (G.gridState i.val j.val) a dtSlice)
  obtain ⟨hfd, hfv, _⟩ := foot_mem_red G hdt hdt_le hd ha
  rw [hfar] at hfd hfv
  rw [hstep, gridRedCutInterp_eq_gridSpatialInterp_of_uncut G (toGridFun G U_next) _ hfd hfv
    (huncut a ha)]

/-- Stage-2 Pass-1 / Red-phase backward temporal sweep starting from terminal grid `Q_grid` at
`tEnd ≤ tG S tY` and stepping backward `k` slices of size `dtSlice` (`numerics.tex:91, 99–110`).
-/
def stage2RedSweep {S : TrafficSignal} (G : SLGrid S) {tY dtSlice : ℝ}
    (hdt : 0 < dtSlice) (hdt_le : dtSlice ≤ G.dt) (tEnd : ℝ) (htEnd : tEnd ≤ tG S tY)
    (Q_grid : ℕ → ℕ → ℝ) {Q_int : StateVec → ℝ} (hm : ∃ m, ∀ x, m ≤ Q_int x) :
    ℕ → SliceGrid G
  | 0 => ofGridFun G Q_grid
  | k + 1 =>
    let t := tEnd - ((k + 1 : ℕ) : ℝ) * dtSlice
    have ht : t + dtSlice ≤ tG S tY := by
      have hk : 0 ≤ ((k : ℕ) : ℝ) * dtSlice := mul_nonneg (Nat.cast_nonneg k) hdt.le
      dsimp [t]; push_cast; linarith
    stage2RedSliceSolve G hdt hdt_le ht hm
      (stage2RedSweep G hdt hdt_le tEnd htEnd Q_grid hm k)

theorem stage2RedSweep_zero {S : TrafficSignal} (G : SLGrid S) {tY dtSlice : ℝ}
    (hdt : 0 < dtSlice) (hdt_le : dtSlice ≤ G.dt) (tEnd : ℝ) (htEnd : tEnd ≤ tG S tY)
    (Q_grid : ℕ → ℕ → ℝ) {Q_int : StateVec → ℝ} (hm : ∃ m, ∀ x, m ≤ Q_int x) :
    stage2RedSweep G hdt hdt_le tEnd htEnd Q_grid hm 0 = ofGridFun G Q_grid := by
  have _ := G; rw [stage2RedSweep]

theorem stage2RedSweep_succ {S : TrafficSignal} (G : SLGrid S) {tY dtSlice : ℝ}
    (hdt : 0 < dtSlice) (hdt_le : dtSlice ≤ G.dt) (tEnd : ℝ) (htEnd : tEnd ≤ tG S tY)
    (Q_grid : ℕ → ℕ → ℝ) {Q_int : StateVec → ℝ} (hm : ∃ m, ∀ x, m ≤ Q_int x) (k : ℕ) :
    stage2RedSweep G hdt hdt_le tEnd htEnd Q_grid hm (k + 1) =
      stage2RedSliceSolve G (tY := tY) (t := tEnd - ((k + 1 : ℕ) : ℝ) * dtSlice) hdt hdt_le
        (by
          have hk : 0 ≤ ((k : ℕ) : ℝ) * dtSlice := mul_nonneg (Nat.cast_nonneg k) hdt.le
          push_cast; linarith)
        hm (stage2RedSweep G hdt hdt_le tEnd htEnd Q_grid hm k) := by
  rw [stage2RedSweep]

theorem stage2RedSweep_nonneg {S : TrafficSignal} (G : SLGrid S) {tY dtSlice : ℝ}
    (hdt : 0 < dtSlice) (hdt_le : dtSlice ≤ G.dt) (tEnd : ℝ) (htEnd : tEnd ≤ tG S tY)
    {Q_grid : ℕ → ℕ → ℝ} (hQ_grid : ∀ i ≤ G.Nd, ∀ j ≤ G.Nv, 0 ≤ Q_grid i j)
    {Q_int : StateVec → ℝ} (hQ_int : ∀ x, 0 ≤ Q_int x) (k : ℕ) :
    ∀ p, 0 ≤ stage2RedSweep G hdt hdt_le tEnd htEnd Q_grid ⟨0, hQ_int⟩ k p := by
  induction k with
  | zero =>
    intro p; rw [stage2RedSweep_zero, ofGridFun_apply]
    exact hQ_grid p.1.val (Nat.le_of_lt_succ p.1.isLt) p.2.val (Nat.le_of_lt_succ p.2.isLt)
  | succ k ih =>
    intro p; rw [stage2RedSweep_succ]
    exact stage2RedSliceSolve_nonneg G hdt hdt_le _ hQ_int ih p

theorem stage2RedSweep_mono {S : TrafficSignal} (G : SLGrid S) {tY dtSlice : ℝ}
    (hdt : 0 < dtSlice) (hdt_le : dtSlice ≤ G.dt) (tEnd : ℝ) (htEnd : tEnd ≤ tG S tY)
    {Q_g1 Q_g2 : ℕ → ℕ → ℝ} (hQg : ∀ i ≤ G.Nd, ∀ j ≤ G.Nv, Q_g1 i j ≤ Q_g2 i j)
    {Q_i1 Q_i2 : StateVec → ℝ} (hm₁ : ∃ m, ∀ x, m ≤ Q_i1 x) (hm₂ : ∃ m, ∀ x, m ≤ Q_i2 x)
    (hQi : ∀ x, Q_i1 x ≤ Q_i2 x) (k : ℕ) :
    ∀ p, stage2RedSweep G hdt hdt_le tEnd htEnd Q_g1 hm₁ k p ≤
      stage2RedSweep G hdt hdt_le tEnd htEnd Q_g2 hm₂ k p := by
  induction k with
  | zero =>
    intro p; rw [stage2RedSweep_zero, stage2RedSweep_zero, ofGridFun_apply, ofGridFun_apply]
    exact hQg p.1.val (Nat.le_of_lt_succ p.1.isLt) p.2.val (Nat.le_of_lt_succ p.2.isLt)
  | succ k ih =>
    intro p; rw [stage2RedSweep_succ, stage2RedSweep_succ]
    exact stage2RedSliceSolve_mono G hdt hdt_le _ hm₁ hm₂ hQi ih p

theorem abs_stage2RedSweep_sub_le {S : TrafficSignal} (G : SLGrid S) {tY dtSlice C : ℝ}
    (hdt : 0 < dtSlice) (hdt_le : dtSlice ≤ G.dt) (tEnd : ℝ) (htEnd : tEnd ≤ tG S tY)
    {Q_g1 Q_g2 : ℕ → ℕ → ℝ} (hQg : ∀ i ≤ G.Nd, ∀ j ≤ G.Nv, |Q_g1 i j - Q_g2 i j| ≤ C)
    {Q_i1 Q_i2 : StateVec → ℝ} (hm₁ : ∃ m, ∀ x, m ≤ Q_i1 x) (hm₂ : ∃ m, ∀ x, m ≤ Q_i2 x)
    (hQi : ∀ x, |Q_i1 x - Q_i2 x| ≤ C) (k : ℕ) :
    ∀ p, |stage2RedSweep G hdt hdt_le tEnd htEnd Q_g1 hm₁ k p -
        stage2RedSweep G hdt hdt_le tEnd htEnd Q_g2 hm₂ k p| ≤ C := by
  induction k with
  | zero =>
    intro p; rw [stage2RedSweep_zero, stage2RedSweep_zero, ofGridFun_apply, ofGridFun_apply]
    exact hQg p.1.val (Nat.le_of_lt_succ p.1.isLt) p.2.val (Nat.le_of_lt_succ p.2.isLt)
  | succ k ih =>
    intro p; rw [stage2RedSweep_succ, stage2RedSweep_succ]
    exact abs_stage2RedSliceSolve_sub_le G hdt hdt_le _ hm₁ hm₂ hQi ih p

end Stage2RedSolver

end Papers.arxiv_2201_04521
