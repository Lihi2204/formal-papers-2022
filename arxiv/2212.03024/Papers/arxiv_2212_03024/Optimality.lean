module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizabeth Foster, Timothy McNamara,
   Amritanshu Pandey, Larry Pileggi, "Actionable Three-Phase Infeasibility Optimization with
   Varying Slack Sources", arXiv:2212.03024, https://arxiv.org/abs/2212.03024. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_03024.Equivalence
public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import PaperLib.Optimization.NonlinearProgramming.FritzJohn

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Topology.Compactness.Compact

/-!
# Global Existence, KKT Regularity, and Step Damping in Three-Phase Infeasibility Optimization

Global existence of voltage-bounded minimizers across TPIA-I, TPIA-PQ, and TPIA-GB, canonical
`Optimization.NonlinearProgram` KKT and LICQ regularity theory, perturbed first-order KKT
conditions for primal-dual interior-point (PDIP) solvers, and diode-inspired step-size damping
from `arXiv:2212.03024`, proved under standard Lean axioms.

This module develops:
- **Euclidean compactness and Weierstrass global minimum existence**: compactness of the
  Euclidean voltage-bounded TPIA-I feasible set (`isCompact_boundedTpiaIEuclideanSet`) under
  strictly positive lower voltage bounds `∀ m φ, 0 < bounds.vLower m φ`, yielding global minimum
  existence for voltage-bounded TPIA-I (`exists_globalMin_boundedTpiaI`) and transferring via the
  formulation equivalences to TPIA-PQ (`exists_globalMin_boundedTpiaPQ`) and TPIA-GB
  (`exists_globalMin_boundedTpiaGB`).
- **Canonical `Optimization.NonlinearProgram` formulation and Block-Triangular LICQ**: encoding
  voltage-bounded TPIA-I as `tpiaINLP` on product Euclidean space, proving exact feasibility
  correspondence (`tpiaINLP_isFeasible_iff`), smoothness (`contDiff_tpiaINLP_obj`,
  `contDiff_tpiaINLP_ineqCon`, `contDiffAt_tpiaINLP_eqCon`), block-triangular linear independence
  constraint qualification (`tpiaINLP_hasLICQ_of_isFeasible`) whenever
  `∀ m φ, 0 < bounds.vLower m φ ∧ bounds.vLower m φ < bounds.vUpper m φ`, and unique KKT
  multipliers at every local or global minimizer
  (`existsUnique_isKKTPoint_tpiaINLP_of_isLocalMinOn`,
  `existsUnique_isKKTPoint_tpiaINLP_of_globalMin`).
- **Perturbed KKT conditions for PDIP**: `IsPerturbedKKTPoint` for smooth nonlinear programs with
  barrier parameter `μBarrier`, exact reduction to `Optimization.NonlinearProgram.IsKKTPoint` at
  `μBarrier = 0` (`isPerturbedKKTPoint_zero_iff_isKKTPoint`), and the explicit KKT residual bound
  `P.kktResidual x μ lam ≤ (Fintype.card ιIneq : ℝ) * √μBarrier`
  (`kktResidual_le_of_isPerturbedKKTPoint`).
- **Diode-inspired step-size damping**: strict interior voltage annulus predicate
  `StrictlySatisfiesVoltageBounds` and existence of a positive damping threshold `tMax > 0`
  keeping `V + t • ΔV` inside the strict voltage annulus
  (`exists_step_damping_strictlySatisfiesVoltageBounds`), dual multipliers strictly positive
  (`exists_step_damping_pos_dual`), and both primal voltage and dual multipliers jointly strictly
  feasible (`exists_primal_dual_step_damping`) for all `t ∈ Set.Icc 0 tMax`.

## Main declarations

- Compactness and global existence:
  `Papers.arxiv_2212_03024.boundedTpiaIEuclideanSet`,
  `Papers.arxiv_2212_03024.isCompact_boundedTpiaIEuclideanSet`,
  `Papers.arxiv_2212_03024.exists_globalMin_boundedTpiaI`,
  `Papers.arxiv_2212_03024.exists_globalMin_boundedTpiaPQ`,
  `Papers.arxiv_2212_03024.exists_globalMin_boundedTpiaGB`
- Nonlinear program, LICQ, and KKT uniqueness:
  `Papers.arxiv_2212_03024.tpiaINLP`,
  `Papers.arxiv_2212_03024.tpiaINLP_isFeasible_iff`,
  `Papers.arxiv_2212_03024.tpiaINLP_hasLICQ_of_isFeasible`,
  `Papers.arxiv_2212_03024.existsUnique_isKKTPoint_tpiaINLP_of_isLocalMinOn`,
  `Papers.arxiv_2212_03024.existsUnique_isKKTPoint_tpiaINLP_of_globalMin`
- Perturbed PDIP KKT conditions:
  `Papers.arxiv_2212_03024.IsPerturbedKKTPoint`,
  `Papers.arxiv_2212_03024.isPerturbedKKTPoint_zero_iff_isKKTPoint`,
  `Papers.arxiv_2212_03024.kktResidual_le_of_isPerturbedKKTPoint`
- Diode-inspired step damping:
  `Papers.arxiv_2212_03024.StrictlySatisfiesVoltageBounds`,
  `Papers.arxiv_2212_03024.voltageMagSq_add_smul`,
  `Papers.arxiv_2212_03024.exists_step_damping_strictlySatisfiesVoltageBounds`,
  `Papers.arxiv_2212_03024.exists_step_damping_pos_dual`,
  `Papers.arxiv_2212_03024.exists_primal_dual_step_damping`

## Source correspondence

Corresponds to `conference_101719.tex` (`arXiv:2212.03024`):
- Section II-B: diode-inspired step-size damping keeping primal voltage
  updates inside the strict operational voltage annulus and dual multipliers strictly positive
  (`StrictlySatisfiesVoltageBounds`, `voltageMagSq_add_smul`,
  `exists_step_damping_strictlySatisfiesVoltageBounds`, `exists_step_damping_pos_dual`,
  `exists_primal_dual_step_damping`).
- Section III-F: operational voltage bounds, compactness of
  the voltage-bounded TPIA-I feasible set, and existence of global minimizers across TPIA-I,
  TPIA-PQ, and TPIA-GB (`boundedTpiaIEuclideanSet`, `isCompact_boundedTpiaIEuclideanSet`,
  `exists_globalMin_boundedTpiaI`, `exists_globalMin_boundedTpiaPQ`,
  `exists_globalMin_boundedTpiaGB`).
- Section III-G (`Optimization Solution Quality`): canonical nonlinear program formulation of
  voltage-bounded TPIA-I, block-triangular LICQ regularity, unique KKT multipliers at local and
  global minimizers, and perturbed first-order KKT conditions for PDIP (`tpiaINLP`,
  `tpiaINLP_isFeasible_iff`, `tpiaINLP_hasLICQ_of_isFeasible`,
  `existsUnique_isKKTPoint_tpiaINLP_of_isLocalMinOn`, `IsPerturbedKKTPoint`,
  `isPerturbedKKTPoint_zero_iff_isKKTPoint`, `kktResidual_le_of_isPerturbedKKTPoint`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology BigOperators ContDiff

namespace Papers.arxiv_2212_03024

/-! ### Private Euclidean coordinate functionals and smoothness lemmas -/

private abbrev BusPhaseIdx (n : ℕ) : Type := (Fin n × Phase) × Fin 2
private abbrev VoltageEucl (n : ℕ) : Type := EuclideanSpace ℝ (BusPhaseIdx n)
private abbrev SlackEucl (n : ℕ) : Type := EuclideanSpace ℝ (BusPhaseIdx n)
private abbrev StateEucl (n : ℕ) : Type := VoltageEucl n × SlackEucl n

private noncomputable def basisEucl {ι : Type*} [DecidableEq ι] (i : ι) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (Pi.single i (1 : ℝ))

private lemma basisEucl_apply {ι : Type*} [DecidableEq ι] (i j : ι) :
    basisEucl i j = if j = i then 1 else 0 := by
  simp [basisEucl]

private noncomputable def vCoordRe {n : ℕ} (m : Fin n) (φ : Phase) : StrongDual ℝ (VoltageEucl n) :=
  EuclideanSpace.proj (𝕜 := ℝ) ((m, φ), 0)

private noncomputable def vCoordIm {n : ℕ} (m : Fin n) (φ : Phase) : StrongDual ℝ (VoltageEucl n) :=
  EuclideanSpace.proj (𝕜 := ℝ) ((m, φ), 1)

private noncomputable def vStateRe {n : ℕ} (m : Fin n) (φ : Phase) : StrongDual ℝ (StateEucl n) :=
  (vCoordRe m φ).comp (ContinuousLinearMap.fst ℝ (VoltageEucl n) (SlackEucl n))

private noncomputable def vStateIm {n : ℕ} (m : Fin n) (φ : Phase) : StrongDual ℝ (StateEucl n) :=
  (vCoordIm m φ).comp (ContinuousLinearMap.fst ℝ (VoltageEucl n) (SlackEucl n))

private noncomputable def sStateRe {n : ℕ} (m : Fin n) (φ : Phase) : StrongDual ℝ (StateEucl n) :=
  (EuclideanSpace.proj (𝕜 := ℝ) ((m, φ), 0)).comp
    (ContinuousLinearMap.snd ℝ (VoltageEucl n) (SlackEucl n))

private noncomputable def sStateIm {n : ℕ} (m : Fin n) (φ : Phase) : StrongDual ℝ (StateEucl n) :=
  (EuclideanSpace.proj (𝕜 := ℝ) ((m, φ), 1)).comp
    (ContinuousLinearMap.snd ℝ (VoltageEucl n) (SlackEucl n))

private lemma vCoordRe_apply {n : ℕ} (m : Fin n) (φ : Phase) (v : VoltageEucl n) :
    vCoordRe m φ v = ((RectangularVoltage.equivEuclidean n).symm v).re m φ := rfl

private lemma vCoordIm_apply {n : ℕ} (m : Fin n) (φ : Phase) (v : VoltageEucl n) :
    vCoordIm m φ v = ((RectangularVoltage.equivEuclidean n).symm v).im m φ := rfl

private lemma vStateRe_apply {n : ℕ} (m : Fin n) (φ : Phase) (x : StateEucl n) :
    vStateRe m φ x = ((RectangularVoltage.equivEuclidean n).symm x.1).re m φ := rfl

private lemma vStateIm_apply {n : ℕ} (m : Fin n) (φ : Phase) (x : StateEucl n) :
    vStateIm m φ x = ((RectangularVoltage.equivEuclidean n).symm x.1).im m φ := rfl

private lemma sStateRe_apply {n : ℕ} (m : Fin n) (φ : Phase) (x : StateEucl n) :
    sStateRe m φ x = ((SlackCurrent.equivEuclidean n).symm x.2).iRe m φ := rfl

private lemma sStateIm_apply {n : ℕ} (m : Fin n) (φ : Phase) (x : StateEucl n) :
    sStateIm m φ x = ((SlackCurrent.equivEuclidean n).symm x.2).iIm m φ := rfl

private lemma contDiff_voltageMagSq_eucl {n : ℕ} (m : Fin n) (φ : Phase) :
    ContDiff ℝ 1 (fun v : VoltageEucl n ↦
      voltageMagSq ((RectangularVoltage.equivEuclidean n).symm v) m φ) := by
  have h :
      (fun v : VoltageEucl n ↦
        voltageMagSq ((RectangularVoltage.equivEuclidean n).symm v) m φ) =
      fun v ↦ (vCoordRe m φ v) ^ 2 + (vCoordIm m φ v) ^ 2 := by
    funext v; rfl
  rw [h]
  exact ((vCoordRe m φ).contDiff.pow 2).add ((vCoordIm m φ).contDiff.pow 2)

private lemma contDiff_linCurrentRe_eucl {n : ℕ} (net : ThreePhaseNetwork n)
    (m : Fin n) (φ : Phase) :
    ContDiff ℝ 1 (fun v : VoltageEucl n ↦
      linCurrentRe net ((RectangularVoltage.equivEuclidean n).symm v) m φ) := by
  have h :
      (fun v : VoltageEucl n ↦
        linCurrentRe net ((RectangularVoltage.equivEuclidean n).symm v) m φ) =
      fun v ↦
        (∑ q : Fin n × Phase, net.G (m, φ) q * vCoordRe q.1 q.2 v) -
          (∑ q : Fin n × Phase, net.B (m, φ) q * vCoordIm q.1 q.2 v) := by
    funext v
    simp only [linCurrentRe_def, Matrix.mulVec, dotProduct, vCoordRe_apply, vCoordIm_apply]
    rfl
  rw [h]
  refine ContDiff.sub ?_ ?_
  · exact ContDiff.sum fun q _ ↦ contDiff_const.mul (vCoordRe q.1 q.2).contDiff
  · exact ContDiff.sum fun q _ ↦ contDiff_const.mul (vCoordIm q.1 q.2).contDiff

private lemma contDiff_linCurrentIm_eucl {n : ℕ} (net : ThreePhaseNetwork n)
    (m : Fin n) (φ : Phase) :
    ContDiff ℝ 1 (fun v : VoltageEucl n ↦
      linCurrentIm net ((RectangularVoltage.equivEuclidean n).symm v) m φ) := by
  have h :
      (fun v : VoltageEucl n ↦
        linCurrentIm net ((RectangularVoltage.equivEuclidean n).symm v) m φ) =
      fun v ↦
        (∑ q : Fin n × Phase, net.B (m, φ) q * vCoordRe q.1 q.2 v) +
          (∑ q : Fin n × Phase, net.G (m, φ) q * vCoordIm q.1 q.2 v) := by
    funext v
    simp only [linCurrentIm_def, Matrix.mulVec, dotProduct, vCoordRe_apply, vCoordIm_apply]
    rfl
  rw [h]
  refine ContDiff.add ?_ ?_
  · exact ContDiff.sum fun q _ ↦ contDiff_const.mul (vCoordRe q.1 q.2).contDiff
  · exact ContDiff.sum fun q _ ↦ contDiff_const.mul (vCoordIm q.1 q.2).contDiff

private lemma contDiffAt_nlCurrentRe_eucl {n : ℕ} (net : ThreePhaseNetwork n)
    (m : Fin n) (φ : Phase) {v : VoltageEucl n}
    (hv : 0 < voltageMagSq ((RectangularVoltage.equivEuclidean n).symm v) m φ) :
    ContDiffAt ℝ 1 (fun u : VoltageEucl n ↦
      nlCurrentRe net.P net.Q ((RectangularVoltage.equivEuclidean n).symm u) m φ) v := by
  have h :
      (fun u : VoltageEucl n ↦
        nlCurrentRe net.P net.Q ((RectangularVoltage.equivEuclidean n).symm u) m φ) =
      fun u ↦
        (net.P m φ * vCoordRe m φ u + net.Q m φ * vCoordIm m φ u) /
          voltageMagSq ((RectangularVoltage.equivEuclidean n).symm u) m φ := by
    funext u; rfl
  rw [h]
  refine ContDiffAt.div ?_ (contDiff_voltageMagSq_eucl m φ).contDiffAt hv.ne'
  exact ((contDiff_const.mul (vCoordRe m φ).contDiff).add
    (contDiff_const.mul (vCoordIm m φ).contDiff)).contDiffAt

private lemma contDiffAt_nlCurrentIm_eucl {n : ℕ} (net : ThreePhaseNetwork n)
    (m : Fin n) (φ : Phase) {v : VoltageEucl n}
    (hv : 0 < voltageMagSq ((RectangularVoltage.equivEuclidean n).symm v) m φ) :
    ContDiffAt ℝ 1 (fun u : VoltageEucl n ↦
      nlCurrentIm net.P net.Q ((RectangularVoltage.equivEuclidean n).symm u) m φ) v := by
  have h :
      (fun u : VoltageEucl n ↦
        nlCurrentIm net.P net.Q ((RectangularVoltage.equivEuclidean n).symm u) m φ) =
      fun u ↦
        (net.P m φ * vCoordIm m φ u - net.Q m φ * vCoordRe m φ u) /
          voltageMagSq ((RectangularVoltage.equivEuclidean n).symm u) m φ := by
    funext u; rfl
  rw [h]
  refine ContDiffAt.div ?_ (contDiff_voltageMagSq_eucl m φ).contDiffAt hv.ne'
  exact ((contDiff_const.mul (vCoordIm m φ).contDiff).sub
    (contDiff_const.mul (vCoordRe m φ).contDiff)).contDiffAt

private lemma contDiffAt_kclMismatchRe_eucl {n : ℕ} (net : ThreePhaseNetwork n)
    (m : Fin n) (φ : Phase) {v : VoltageEucl n}
    (hv : 0 < voltageMagSq ((RectangularVoltage.equivEuclidean n).symm v) m φ) :
    ContDiffAt ℝ 1 (fun u : VoltageEucl n ↦
      kclMismatchRe net ((RectangularVoltage.equivEuclidean n).symm u) m φ) v :=
  (contDiff_linCurrentRe_eucl net m φ).contDiffAt.add (contDiffAt_nlCurrentRe_eucl net m φ hv)

private lemma contDiffAt_kclMismatchIm_eucl {n : ℕ} (net : ThreePhaseNetwork n)
    (m : Fin n) (φ : Phase) {v : VoltageEucl n}
    (hv : 0 < voltageMagSq ((RectangularVoltage.equivEuclidean n).symm v) m φ) :
    ContDiffAt ℝ 1 (fun u : VoltageEucl n ↦
      kclMismatchIm net ((RectangularVoltage.equivEuclidean n).symm u) m φ) v :=
  (contDiff_linCurrentIm_eucl net m φ).contDiffAt.add (contDiffAt_nlCurrentIm_eucl net m φ hv)

private noncomputable def uniqueSlackEucl {n : ℕ} (net : ThreePhaseNetwork n)
    (v : VoltageEucl n) : SlackEucl n :=
  SlackCurrent.equivEuclidean n
    (uniqueSlackCurrent net ((RectangularVoltage.equivEuclidean n).symm v))

private lemma continuousOn_uniqueSlackEucl {n : ℕ} (net : ThreePhaseNetwork n)
    {bounds : VoltageBounds n} (hLower : ∀ m φ, 0 < bounds.vLower m φ) :
    ContinuousOn (uniqueSlackEucl net)
      {v : VoltageEucl n |
        SatisfiesVoltageBounds bounds ((RectangularVoltage.equivEuclidean n).symm v)} := by
  intro v hv
  have hNonvanish : IsNonvanishingVoltage ((RectangularVoltage.equivEuclidean n).symm v) :=
    SatisfiesVoltageBounds.isNonvanishingVoltage hv hLower
  have hPi :
      ContinuousAt (fun u : VoltageEucl n ↦ WithLp.ofLp (uniqueSlackEucl net u)) v := by
    rw [continuousAt_pi]
    rintro ⟨⟨m, φ⟩, k⟩
    fin_cases k
    · exact (contDiffAt_kclMismatchRe_eucl net m φ (hNonvanish m φ)).continuousAt
    · exact (contDiffAt_kclMismatchIm_eucl net m φ (hNonvanish m φ)).continuousAt
  have hBack :
      ContinuousAt
        (fun u : VoltageEucl n ↦ WithLp.toLp 2 (WithLp.ofLp (uniqueSlackEucl net u))) v :=
    ((PiLp.continuous_toLp 2 (fun _ : BusPhaseIdx n ↦ ℝ)).continuousAt).comp hPi
  simpa using hBack.continuousWithinAt

/-! ### 1. Compactness and Weierstrass Global Minimum Existence -/

/-- Euclidean coordinate representation of the voltage-bounded TPIA-I feasible set. -/
def boundedTpiaIEuclideanSet {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) :
    Set (EuclideanSpace ℝ ((Fin n × Phase) × Fin 2) ×
      EuclideanSpace ℝ ((Fin n × Phase) × Fin 2)) :=
  {x | IsBoundedTpiaIFeasible net bounds
    ((RectangularVoltage.equivEuclidean n).symm x.1)
    ((SlackCurrent.equivEuclidean n).symm x.2)}

/-- Definitional unfolding of `boundedTpiaIEuclideanSet`. -/
lemma boundedTpiaIEuclideanSet_def {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) :
    boundedTpiaIEuclideanSet net bounds =
      {x | IsBoundedTpiaIFeasible net bounds
        ((RectangularVoltage.equivEuclidean n).symm x.1)
        ((SlackCurrent.equivEuclidean n).symm x.2)} := rfl

/-- Membership characterization for `boundedTpiaIEuclideanSet`. -/
@[simp, grind =]
lemma mem_boundedTpiaIEuclideanSet_iff {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n)
    (x : EuclideanSpace ℝ ((Fin n × Phase) × Fin 2) ×
      EuclideanSpace ℝ ((Fin n × Phase) × Fin 2)) :
    x ∈ boundedTpiaIEuclideanSet net bounds ↔
      IsBoundedTpiaIFeasible net bounds
        ((RectangularVoltage.equivEuclidean n).symm x.1)
        ((SlackCurrent.equivEuclidean n).symm x.2) := Iff.rfl

/-- Under strictly positive lower voltage bounds `∀ m φ, 0 < bounds.vLower m φ`, the Euclidean
voltage-bounded TPIA-I feasible set is compact. -/
theorem isCompact_boundedTpiaIEuclideanSet {n : ℕ} (net : ThreePhaseNetwork n)
    {bounds : VoltageBounds n} (hLower : ∀ m φ, 0 < bounds.vLower m φ) :
    IsCompact (boundedTpiaIEuclideanSet net bounds) := by
  let K : Set (VoltageEucl n) :=
    {v | SatisfiesVoltageBounds bounds ((RectangularVoltage.equivEuclidean n).symm v)}
  have hImage :
      boundedTpiaIEuclideanSet net bounds = (fun v ↦ (v, uniqueSlackEucl net v)) '' K := by
    ext ⟨v, w⟩
    simp only [mem_boundedTpiaIEuclideanSet_iff, isBoundedTpiaIFeasible_iff,
      isTpiaIFeasible_iff_eq_uniqueSlackCurrent, mem_image, Prod.mk.injEq, K]
    refine ⟨fun ⟨hb, _, hs⟩ ↦ ⟨v, hb, rfl, ?_⟩, ?_⟩
    · dsimp only [uniqueSlackEucl]
      rw [← hs, LinearEquiv.apply_symm_apply]
    · rintro ⟨u, hu, rfl, rfl⟩
      refine ⟨hu, SatisfiesVoltageBounds.isNonvanishingVoltage hu hLower, ?_⟩
      dsimp only [uniqueSlackEucl]
      exact LinearEquiv.symm_apply_apply _ _
  rw [hImage]
  exact (isCompact_voltageBoundedEuclideanSet bounds).image_of_continuousOn
    (continuousOn_id.prodMk (continuousOn_uniqueSlackEucl net hLower))

private lemma continuous_tpiaIObj_eucl {n : ℕ} (α : ℝ) :
    Continuous (fun x : EuclideanSpace ℝ ((Fin n × Phase) × Fin 2) ×
      EuclideanSpace ℝ ((Fin n × Phase) × Fin 2) ↦
      tpiaIObj α
        ((RectangularVoltage.equivEuclidean n).symm x.1)
        ((SlackCurrent.equivEuclidean n).symm x.2)) := by
  have hContDiff :
      ContDiff ℝ 1 (fun x : StateEucl n ↦
        tpiaIObj α
          ((RectangularVoltage.equivEuclidean n).symm x.1)
          ((SlackCurrent.equivEuclidean n).symm x.2)) := by
    have hEq :
        (fun x : StateEucl n ↦
          tpiaIObj α
            ((RectangularVoltage.equivEuclidean n).symm x.1)
            ((SlackCurrent.equivEuclidean n).symm x.2)) =
        fun x : StateEucl n ↦
          ∑ m : Fin n, ∑ φ : Phase,
            α * (((sStateRe m φ x) ^ 2 + (sStateIm m φ x) ^ 2) *
              ((vStateRe m φ x) ^ 2 + (vStateIm m φ x) ^ 2)) := by
      funext x; rfl
    rw [hEq]
    refine ContDiff.sum fun m _ ↦ ContDiff.sum fun φ _ ↦ ?_
    refine contDiff_const.mul (ContDiff.mul ?_ ?_)
    · exact ((sStateRe m φ).contDiff.pow 2).add ((sStateIm m φ).contDiff.pow 2)
    · exact ((vStateRe m φ).contDiff.pow 2).add ((vStateIm m φ).contDiff.pow 2)
  exact hContDiff.continuous

/-- **Weierstrass global minimum existence for voltage-bounded TPIA-I**: when all lower voltage
bounds are strictly positive and the feasible set is nonempty, `tpiaIObj α` attains a global
minimum on `boundedTpiaIFeasibleSet net bounds`. -/
theorem exists_globalMin_boundedTpiaI {n : ℕ} (net : ThreePhaseNetwork n)
    {bounds : VoltageBounds n} (hLower : ∀ m φ, 0 < bounds.vLower m φ)
    (α : ℝ) (hNe : (boundedTpiaIFeasibleSet net bounds).Nonempty) :
    ∃ p ∈ boundedTpiaIFeasibleSet net bounds,
      IsMinOn (fun q ↦ tpiaIObj α q.1 q.2) (boundedTpiaIFeasibleSet net bounds) p := by
  obtain ⟨p₀, hp₀⟩ := hNe
  have hNeEucl : (boundedTpiaIEuclideanSet net bounds).Nonempty := by
    refine ⟨(RectangularVoltage.equivEuclidean n p₀.1, SlackCurrent.equivEuclidean n p₀.2), ?_⟩
    rw [mem_boundedTpiaIEuclideanSet_iff,
      (RectangularVoltage.equivEuclidean n).symm_apply_apply p₀.1,
      (SlackCurrent.equivEuclidean n).symm_apply_apply p₀.2]
    exact hp₀
  obtain ⟨xMin, hxMin, hMinEucl⟩ :=
    (isCompact_boundedTpiaIEuclideanSet net hLower).exists_isMinOn hNeEucl
      (continuous_tpiaIObj_eucl α).continuousOn
  refine ⟨((RectangularVoltage.equivEuclidean n).symm xMin.1,
    (SlackCurrent.equivEuclidean n).symm xMin.2), hxMin, fun q hq ↦ ?_⟩
  have hqEucl :
      (RectangularVoltage.equivEuclidean n q.1, SlackCurrent.equivEuclidean n q.2) ∈
        boundedTpiaIEuclideanSet net bounds := by
    rw [mem_boundedTpiaIEuclideanSet_iff,
      (RectangularVoltage.equivEuclidean n).symm_apply_apply q.1,
      (SlackCurrent.equivEuclidean n).symm_apply_apply q.2]
    exact hq
  have hv :
      (RectangularVoltage.equivEuclidean n).symm
        ((RectangularVoltage.equivEuclidean n) q.1) = q.1 :=
    (RectangularVoltage.equivEuclidean n).symm_apply_apply q.1
  have hs :
      (SlackCurrent.equivEuclidean n).symm
        ((SlackCurrent.equivEuclidean n) q.2) = q.2 :=
    (SlackCurrent.equivEuclidean n).symm_apply_apply q.2
  exact le_trans ((isMinOn_iff.mp hMinEucl) _ hqEucl)
    (le_of_eq (congr_arg₂ (tpiaIObj α) hv hs))

/-- **Global minimum existence for voltage-bounded TPIA-PQ**: transferred from TPIA-I via
`boundedTpiaPQMinimizerEquivIOn`. -/
theorem exists_globalMin_boundedTpiaPQ {n : ℕ} (net : ThreePhaseNetwork n)
    {bounds : VoltageBounds n} (hLower : ∀ m φ, 0 < bounds.vLower m φ)
    (α : ℝ) (hNe : (boundedTpiaPQFeasibleSet net bounds).Nonempty) :
    ∃ p ∈ boundedTpiaPQFeasibleSet net bounds,
      IsMinOn (fun q ↦ tpiaPQObj α q.2) (boundedTpiaPQFeasibleSet net bounds) p := by
  have hNeI : (boundedTpiaIFeasibleSet net bounds).Nonempty :=
    (boundedTpiaIFeasibleSet_nonempty_iff_tpiaPQ net bounds).mpr hNe
  obtain ⟨pI, hpI, hMinI⟩ := exists_globalMin_boundedTpiaI net hLower α hNeI
  have hpIOn : pI ∈ boundedTpiaIFeasibleSetOn net bounds Set.univ := by
    simpa using hpI
  have hMinIOn :
      IsMinOn (fun q ↦ tpiaIObj α q.1 q.2) (boundedTpiaIFeasibleSetOn net bounds Set.univ) pI := by
    simpa using hMinI
  let pPQ := (boundedTpiaPQMinimizerEquivIOn net bounds Set.univ α).symm ⟨pI, hpIOn, hMinIOn⟩
  refine ⟨pPQ.1, ?_, ?_⟩
  · simpa using pPQ.2.1
  · simpa using pPQ.2.2

/-- **Global minimum existence for voltage-bounded TPIA-GB**: transferred from TPIA-PQ via
`boundedTpiaGBMinimizerEquivPQOn`. -/
theorem exists_globalMin_boundedTpiaGB {n : ℕ} (net : ThreePhaseNetwork n)
    {bounds : VoltageBounds n} (hLower : ∀ m φ, 0 < bounds.vLower m φ)
    (α : ℝ) (hNe : (boundedTpiaGBFeasibleSet net bounds).Nonempty) :
    ∃ p ∈ boundedTpiaGBFeasibleSet net bounds,
      IsMinOn (fun q ↦ tpiaGBObj α q.1 q.2) (boundedTpiaGBFeasibleSet net bounds) p := by
  have hNePQ : (boundedTpiaPQFeasibleSet net bounds).Nonempty :=
    (boundedTpiaGBFeasibleSet_nonempty_iff_tpiaPQ net bounds).mp hNe
  obtain ⟨pPQ, hpPQ, hMinPQ⟩ := exists_globalMin_boundedTpiaPQ net hLower α hNePQ
  have hpPQOn : pPQ ∈ boundedTpiaPQFeasibleSetOn net bounds Set.univ := by
    simpa using hpPQ
  have hMinPQOn :
      IsMinOn (fun q ↦ tpiaPQObj α q.2) (boundedTpiaPQFeasibleSetOn net bounds Set.univ) pPQ := by
    simpa using hMinPQ
  let pGB := (boundedTpiaGBMinimizerEquivPQOn net bounds Set.univ α).symm ⟨pPQ, hpPQOn, hMinPQOn⟩
  refine ⟨pGB.1, ?_, ?_⟩
  · simpa using pGB.2.1
  · simpa using pGB.2.2

/-! ### 2. Canonical `Optimization.NonlinearProgram` Formulation and Block-Triangular LICQ -/

/-- Canonical `Optimization.NonlinearProgram` encoding of voltage-bounded TPIA-I on
`EuclideanSpace ℝ ((Fin n × Phase) × Fin 2) × EuclideanSpace ℝ ((Fin n × Phase) × Fin 2)`, with
voltage coordinates `x.1`, slack current coordinates `x.2`, rectangular KCL equality constraints
`eqCon`, and lower/upper squared voltage magnitude inequality constraints `ineqCon`. -/
noncomputable def tpiaINLP {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (α : ℝ) :
    Optimization.NonlinearProgram
      (EuclideanSpace ℝ ((Fin n × Phase) × Fin 2) ×
        EuclideanSpace ℝ ((Fin n × Phase) × Fin 2))
      ((Fin n × Phase) × Fin 2)
      ((Fin n × Phase) × Fin 2) where
  obj x :=
    tpiaIObj α
      ((RectangularVoltage.equivEuclidean n).symm x.1)
      ((SlackCurrent.equivEuclidean n).symm x.2)
  eqCon i x :=
    let V := (RectangularVoltage.equivEuclidean n).symm x.1
    let s := (SlackCurrent.equivEuclidean n).symm x.2
    Fin.cases
      (kclMismatchRe net V i.1.1 i.1.2 - s.iRe i.1.1 i.1.2)
      (fun _ ↦ kclMismatchIm net V i.1.1 i.1.2 - s.iIm i.1.1 i.1.2)
      i.2
  ineqCon j x :=
    let V := (RectangularVoltage.equivEuclidean n).symm x.1
    Fin.cases
      (voltageMagSq V j.1.1 j.1.2 - (bounds.vLower j.1.1 j.1.2) ^ 2)
      (fun _ ↦ (bounds.vUpper j.1.1 j.1.2) ^ 2 - voltageMagSq V j.1.1 j.1.2)
      j.2

/-- Definitional unfolding of `tpiaINLP`. -/
lemma tpiaINLP_def {n : ℕ} (net : ThreePhaseNetwork n) (bounds : VoltageBounds n) (α : ℝ) :
    tpiaINLP net bounds α =
      { obj := fun x ↦
          tpiaIObj α
            ((RectangularVoltage.equivEuclidean n).symm x.1)
            ((SlackCurrent.equivEuclidean n).symm x.2)
        eqCon := fun i x ↦
          let V := (RectangularVoltage.equivEuclidean n).symm x.1
          let s := (SlackCurrent.equivEuclidean n).symm x.2
          Fin.cases
            (kclMismatchRe net V i.1.1 i.1.2 - s.iRe i.1.1 i.1.2)
            (fun _ ↦ kclMismatchIm net V i.1.1 i.1.2 - s.iIm i.1.1 i.1.2)
            i.2
        ineqCon := fun j x ↦
          let V := (RectangularVoltage.equivEuclidean n).symm x.1
          Fin.cases
            (voltageMagSq V j.1.1 j.1.2 - (bounds.vLower j.1.1 j.1.2) ^ 2)
            (fun _ ↦ (bounds.vUpper j.1.1 j.1.2) ^ 2 - voltageMagSq V j.1.1 j.1.2)
            j.2 } := rfl

/-- Objective evaluation of `tpiaINLP`. -/
@[simp, grind =]
lemma tpiaINLP_obj {n : ℕ} (net : ThreePhaseNetwork n) (bounds : VoltageBounds n) (α : ℝ)
    (x : EuclideanSpace ℝ ((Fin n × Phase) × Fin 2) ×
      EuclideanSpace ℝ ((Fin n × Phase) × Fin 2)) :
    (tpiaINLP net bounds α).obj x =
      tpiaIObj α
        ((RectangularVoltage.equivEuclidean n).symm x.1)
        ((SlackCurrent.equivEuclidean n).symm x.2) := rfl

/-- Real KCL equality constraint evaluation (`k = 0`) of `tpiaINLP`. -/
@[simp, grind =]
lemma tpiaINLP_eqCon_zero {n : ℕ} (net : ThreePhaseNetwork n) (bounds : VoltageBounds n) (α : ℝ)
    (m : Fin n) (φ : Phase)
    (x : EuclideanSpace ℝ ((Fin n × Phase) × Fin 2) ×
      EuclideanSpace ℝ ((Fin n × Phase) × Fin 2)) :
    (tpiaINLP net bounds α).eqCon ((m, φ), 0) x =
      kclMismatchRe net ((RectangularVoltage.equivEuclidean n).symm x.1) m φ -
        ((SlackCurrent.equivEuclidean n).symm x.2).iRe m φ := rfl

/-- Imaginary KCL equality constraint evaluation (`k = 1`) of `tpiaINLP`. -/
@[simp, grind =]
lemma tpiaINLP_eqCon_one {n : ℕ} (net : ThreePhaseNetwork n) (bounds : VoltageBounds n) (α : ℝ)
    (m : Fin n) (φ : Phase)
    (x : EuclideanSpace ℝ ((Fin n × Phase) × Fin 2) ×
      EuclideanSpace ℝ ((Fin n × Phase) × Fin 2)) :
    (tpiaINLP net bounds α).eqCon ((m, φ), 1) x =
      kclMismatchIm net ((RectangularVoltage.equivEuclidean n).symm x.1) m φ -
        ((SlackCurrent.equivEuclidean n).symm x.2).iIm m φ := rfl

/-- Lower squared voltage magnitude inequality evaluation (`k = 0`) of `tpiaINLP`. -/
@[simp, grind =]
lemma tpiaINLP_ineqCon_zero {n : ℕ} (net : ThreePhaseNetwork n) (bounds : VoltageBounds n) (α : ℝ)
    (m : Fin n) (φ : Phase)
    (x : EuclideanSpace ℝ ((Fin n × Phase) × Fin 2) ×
      EuclideanSpace ℝ ((Fin n × Phase) × Fin 2)) :
    (tpiaINLP net bounds α).ineqCon ((m, φ), 0) x =
      voltageMagSq ((RectangularVoltage.equivEuclidean n).symm x.1) m φ -
        (bounds.vLower m φ) ^ 2 := rfl

/-- Upper squared voltage magnitude inequality evaluation (`k = 1`) of `tpiaINLP`. -/
@[simp, grind =]
lemma tpiaINLP_ineqCon_one {n : ℕ} (net : ThreePhaseNetwork n) (bounds : VoltageBounds n) (α : ℝ)
    (m : Fin n) (φ : Phase)
    (x : EuclideanSpace ℝ ((Fin n × Phase) × Fin 2) ×
      EuclideanSpace ℝ ((Fin n × Phase) × Fin 2)) :
    (tpiaINLP net bounds α).ineqCon ((m, φ), 1) x =
      (bounds.vUpper m φ) ^ 2 -
        voltageMagSq ((RectangularVoltage.equivEuclidean n).symm x.1) m φ := rfl

/-- Under strictly positive lower voltage bounds `∀ m φ, 0 < bounds.vLower m φ`, feasibility of
`x` in `tpiaINLP net bounds α` is equivalent to `IsBoundedTpiaIFeasible` of the decoded voltage
and slack current profiles. -/
theorem tpiaINLP_isFeasible_iff {n : ℕ} (net : ThreePhaseNetwork n)
    {bounds : VoltageBounds n} (hLower : ∀ m φ, 0 < bounds.vLower m φ) (α : ℝ)
    (x : EuclideanSpace ℝ ((Fin n × Phase) × Fin 2) ×
      EuclideanSpace ℝ ((Fin n × Phase) × Fin 2)) :
    (tpiaINLP net bounds α).IsFeasible x ↔
      IsBoundedTpiaIFeasible net bounds
        ((RectangularVoltage.equivEuclidean n).symm x.1)
        ((SlackCurrent.equivEuclidean n).symm x.2) := by
  rw [Optimization.NonlinearProgram.isFeasible_iff, isBoundedTpiaIFeasible_iff,
    isTpiaIFeasible_iff, satisfiesSlackKCL_iff, satisfiesVoltageBounds_iff]
  refine ⟨fun ⟨heq, hineq⟩ ↦ ?_, fun ⟨hb, _, hkcl⟩ ↦ ⟨?_, ?_⟩⟩
  · have hb : SatisfiesVoltageBounds bounds ((RectangularVoltage.equivEuclidean n).symm x.1) := by
      intro m φ
      have h0 := hineq ((m, φ), 0)
      have h1 := hineq ((m, φ), 1)
      rw [tpiaINLP_ineqCon_zero, sub_nonneg] at h0
      rw [tpiaINLP_ineqCon_one, sub_nonneg] at h1
      exact ⟨h0, h1⟩
    refine ⟨hb, hb.isNonvanishingVoltage hLower, fun m φ ↦ ?_⟩
    exact ⟨heq ((m, φ), 0), heq ((m, φ), 1)⟩
  · rintro ⟨⟨m, φ⟩, k⟩
    fin_cases k
    · exact (hkcl m φ).1
    · exact (hkcl m φ).2
  · rintro ⟨⟨m, φ⟩, k⟩
    fin_cases k
    · exact sub_nonneg.mpr (hb m φ).1
    · exact sub_nonneg.mpr (hb m φ).2

/-- The feasible set of `tpiaINLP net bounds α` coincides with `boundedTpiaIEuclideanSet net bounds`
when `∀ m φ, 0 < bounds.vLower m φ`. -/
theorem tpiaINLP_feasibleSet_eq {n : ℕ} (net : ThreePhaseNetwork n)
    {bounds : VoltageBounds n} (hLower : ∀ m φ, 0 < bounds.vLower m φ) (α : ℝ) :
    (tpiaINLP net bounds α).feasibleSet = boundedTpiaIEuclideanSet net bounds := by
  ext x
  exact tpiaINLP_isFeasible_iff net hLower α x

/-- The objective of `tpiaINLP` is globally continuously differentiable (`C^1`). -/
theorem contDiff_tpiaINLP_obj {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (α : ℝ) :
    ContDiff ℝ 1 (tpiaINLP net bounds α).obj := by
  have h :
      (tpiaINLP net bounds α).obj =
      fun x : StateEucl n ↦
        ∑ m : Fin n, ∑ φ : Phase,
          α * (((sStateRe m φ x) ^ 2 + (sStateIm m φ x) ^ 2) *
            ((vStateRe m φ x) ^ 2 + (vStateIm m φ x) ^ 2)) := by
    funext x; rfl
  rw [h]
  refine ContDiff.sum fun m _ ↦ ContDiff.sum fun φ _ ↦ ?_
  refine contDiff_const.mul (ContDiff.mul ?_ ?_)
  · exact ((sStateRe m φ).contDiff.pow 2).add ((sStateIm m φ).contDiff.pow 2)
  · exact ((vStateRe m φ).contDiff.pow 2).add ((vStateIm m φ).contDiff.pow 2)

/-- Every inequality constraint of `tpiaINLP` is globally continuously differentiable (`C^1`). -/
theorem contDiff_tpiaINLP_ineqCon {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (α : ℝ) (j : (Fin n × Phase) × Fin 2) :
    ContDiff ℝ 1 ((tpiaINLP net bounds α).ineqCon j) := by
  rcases j with ⟨⟨m, φ⟩, k⟩
  have hmag :
      ContDiff ℝ 1 (fun x : StateEucl n ↦
        voltageMagSq ((RectangularVoltage.equivEuclidean n).symm x.1) m φ) :=
    (contDiff_voltageMagSq_eucl m φ).comp
      (ContinuousLinearMap.fst ℝ (VoltageEucl n) (SlackEucl n)).contDiff
  fin_cases k
  · exact hmag.sub contDiff_const
  · exact contDiff_const.sub hmag

/-- Every equality constraint of `tpiaINLP` is continuously differentiable (`C^1`) at every state
`x` with nonvanishing voltage profile. -/
theorem contDiffAt_tpiaINLP_eqCon {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (α : ℝ) (i : (Fin n × Phase) × Fin 2)
    {x : EuclideanSpace ℝ ((Fin n × Phase) × Fin 2) ×
      EuclideanSpace ℝ ((Fin n × Phase) × Fin 2)}
    (hV : IsNonvanishingVoltage ((RectangularVoltage.equivEuclidean n).symm x.1)) :
    ContDiffAt ℝ 1 ((tpiaINLP net bounds α).eqCon i) x := by
  rcases i with ⟨⟨m, φ⟩, k⟩
  have hfst : ContDiffAt ℝ 1 (ContinuousLinearMap.fst ℝ (VoltageEucl n) (SlackEucl n)) x :=
    (ContinuousLinearMap.fst ℝ (VoltageEucl n) (SlackEucl n)).contDiff.contDiffAt
  fin_cases k
  · exact ((contDiffAt_kclMismatchRe_eucl net m φ (hV m φ)).comp x hfst).sub
      (sStateRe m φ).contDiff.contDiffAt
  · exact ((contDiffAt_kclMismatchIm_eucl net m φ (hV m φ)).comp x hfst).sub
      (sStateIm m φ).contDiff.contDiffAt

private noncomputable def dVoltageMagSq {n : ℕ} (x : StateEucl n)
    (m : Fin n) (φ : Phase) : StrongDual ℝ (StateEucl n) :=
  (2 * vStateRe m φ x) • vStateRe m φ + (2 * vStateIm m φ x) • vStateIm m φ

private lemma hasFDerivAt_voltageMagSq_state {n : ℕ} (x : StateEucl n)
    (m : Fin n) (φ : Phase) :
    HasFDerivAt
      (fun y : StateEucl n ↦ voltageMagSq ((RectangularVoltage.equivEuclidean n).symm y.1) m φ)
      (dVoltageMagSq x m φ) x := by
  have hre :
      HasFDerivAt (fun y : StateEucl n ↦ (vStateRe m φ y) ^ 2)
        ((2 * vStateRe m φ x) • vStateRe m φ) x := by
    simpa [pow_one, mul_comm] using (vStateRe m φ).hasFDerivAt.pow 2
  have him :
      HasFDerivAt (fun y : StateEucl n ↦ (vStateIm m φ y) ^ 2)
        ((2 * vStateIm m φ x) • vStateIm m φ) x := by
    simpa [pow_one, mul_comm] using (vStateIm m φ).hasFDerivAt.pow 2
  have hsum :
      (fun y : StateEucl n ↦ voltageMagSq ((RectangularVoltage.equivEuclidean n).symm y.1) m φ) =
      fun y ↦ (vStateRe m φ y) ^ 2 + (vStateIm m φ y) ^ 2 := by
    funext y; rfl
  rw [hsum]
  exact hre.add him

private lemma fderiv_tpiaINLP_ineqCon_zero {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (α : ℝ) (x : StateEucl n) (m : Fin n) (φ : Phase) :
    fderiv ℝ ((tpiaINLP net bounds α).ineqCon ((m, φ), 0)) x = dVoltageMagSq x m φ :=
  ((hasFDerivAt_voltageMagSq_state x m φ).sub_const ((bounds.vLower m φ) ^ 2)).fderiv

private lemma fderiv_tpiaINLP_ineqCon_one {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (α : ℝ) (x : StateEucl n) (m : Fin n) (φ : Phase) :
    fderiv ℝ ((tpiaINLP net bounds α).ineqCon ((m, φ), 1)) x = -dVoltageMagSq x m φ :=
  (((hasFDerivAt_voltageMagSq_state x m φ).const_sub ((bounds.vUpper m φ) ^ 2))).fderiv

private lemma fderiv_tpiaINLP_eqCon_zero_slack {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (α : ℝ) {x : StateEucl n}
    (hV : IsNonvanishingVoltage ((RectangularVoltage.equivEuclidean n).symm x.1))
    (m : Fin n) (φ : Phase) (δw : SlackEucl n) :
    fderiv ℝ ((tpiaINLP net bounds α).eqCon ((m, φ), 0)) x (0, δw) = -δw ((m, φ), 0) := by
  have hkcl :
      DifferentiableAt ℝ
        (fun u : VoltageEucl n ↦
          kclMismatchRe net ((RectangularVoltage.equivEuclidean n).symm u) m φ) x.1 :=
    (contDiffAt_kclMismatchRe_eucl net m φ (hV m φ)).differentiableAt one_ne_zero
  have hf :
      HasFDerivAt ((tpiaINLP net bounds α).eqCon ((m, φ), 0))
        ((fderiv ℝ
          (fun u : VoltageEucl n ↦
            kclMismatchRe net ((RectangularVoltage.equivEuclidean n).symm u) m φ) x.1).comp
          (ContinuousLinearMap.fst ℝ (VoltageEucl n) (SlackEucl n)) - sStateRe m φ) x :=
    (hkcl.hasFDerivAt.comp x
      (ContinuousLinearMap.fst ℝ (VoltageEucl n) (SlackEucl n)).hasFDerivAt).sub
      (sStateRe m φ).hasFDerivAt
  rw [hf.fderiv]
  simp [sStateRe]

private lemma fderiv_tpiaINLP_eqCon_one_slack {n : ℕ} (net : ThreePhaseNetwork n)
    (bounds : VoltageBounds n) (α : ℝ) {x : StateEucl n}
    (hV : IsNonvanishingVoltage ((RectangularVoltage.equivEuclidean n).symm x.1))
    (m : Fin n) (φ : Phase) (δw : SlackEucl n) :
    fderiv ℝ ((tpiaINLP net bounds α).eqCon ((m, φ), 1)) x (0, δw) = -δw ((m, φ), 1) := by
  have hkcl :
      DifferentiableAt ℝ
        (fun u : VoltageEucl n ↦
          kclMismatchIm net ((RectangularVoltage.equivEuclidean n).symm u) m φ) x.1 :=
    (contDiffAt_kclMismatchIm_eucl net m φ (hV m φ)).differentiableAt one_ne_zero
  have hf :
      HasFDerivAt ((tpiaINLP net bounds α).eqCon ((m, φ), 1))
        ((fderiv ℝ
          (fun u : VoltageEucl n ↦
            kclMismatchIm net ((RectangularVoltage.equivEuclidean n).symm u) m φ) x.1).comp
          (ContinuousLinearMap.fst ℝ (VoltageEucl n) (SlackEucl n)) - sStateIm m φ) x :=
    (hkcl.hasFDerivAt.comp x
      (ContinuousLinearMap.fst ℝ (VoltageEucl n) (SlackEucl n)).hasFDerivAt).sub
      (sStateIm m φ).hasFDerivAt
  rw [hf.fderiv]
  simp [sStateIm]

private lemma dVoltageMagSq_apply_slack {n : ℕ} (x : StateEucl n)
    (m : Fin n) (φ : Phase) (δw : SlackEucl n) :
    dVoltageMagSq x m φ (0, δw) = 0 := by
  simp [dVoltageMagSq, vStateRe, vStateIm]

private lemma dVoltageMagSq_apply_voltage {n : ℕ} (x : StateEucl n)
    (m : Fin n) (φ : Phase) (δv : VoltageEucl n) :
    dVoltageMagSq x m φ (δv, 0) =
      2 * (x.1 ((m, φ), 0) * δv ((m, φ), 0) + x.1 ((m, φ), 1) * δv ((m, φ), 1)) := by
  have h1 : vStateRe m φ x = x.1 ((m, φ), 0) := rfl
  have h2 : vStateIm m φ x = x.1 ((m, φ), 1) := rfl
  have h3 : vStateRe m φ (δv, 0) = δv ((m, φ), 0) := rfl
  have h4 : vStateIm m φ (δv, 0) = δv ((m, φ), 1) := rfl
  simp only [dVoltageMagSq, add_apply, smul_apply, h1, h2, h3, h4, smul_eq_mul]
  ring

/-- **Block-Triangular LICQ for `tpiaINLP`**: whenever `0 < bounds.vLower m φ < bounds.vUpper m φ`
at every bus and phase, every feasible point `x` of `tpiaINLP net bounds α` satisfies the linear
independence constraint qualification `(tpiaINLP net bounds α).HasLICQ x`. -/
theorem tpiaINLP_hasLICQ_of_isFeasible {n : ℕ} (net : ThreePhaseNetwork n)
    {bounds : VoltageBounds n}
    (hBounds : ∀ m φ, 0 < bounds.vLower m φ ∧ bounds.vLower m φ < bounds.vUpper m φ)
    (α : ℝ)
    {x : EuclideanSpace ℝ ((Fin n × Phase) × Fin 2) ×
      EuclideanSpace ℝ ((Fin n × Phase) × Fin 2)}
    (hx : (tpiaINLP net bounds α).IsFeasible x) :
    (tpiaINLP net bounds α).HasLICQ x := by
  have hLower : ∀ m φ, 0 < bounds.vLower m φ := fun m φ ↦ (hBounds m φ).1
  have hFeasI := (tpiaINLP_isFeasible_iff net hLower α x).mp hx
  have hNonvanish : IsNonvanishingVoltage ((RectangularVoltage.equivEuclidean n).symm x.1) :=
    hFeasI.2.1
  rw [(tpiaINLP net bounds α).hasLICQ_iff_forall_sum_eq_zero x]
  intro μ lam hlamInact hsum
  have hμ : μ = 0 := by
    funext i₀
    let δw : SlackEucl n := basisEucl i₀
    have heval := congr_arg (fun L : StrongDual ℝ (StateEucl n) ↦ L (0, δw)) hsum
    simp only [add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, zero_apply,
      smul_eq_mul] at heval
    have hIneqZero :
        ∑ j : BusPhaseIdx n,
          lam j * fderiv ℝ ((tpiaINLP net bounds α).ineqCon j) x (0, δw) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rcases j with ⟨⟨m, φ⟩, k⟩
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one]
      · rw [fderiv_tpiaINLP_ineqCon_zero, dVoltageMagSq_apply_slack, mul_zero]
      · rw [fderiv_tpiaINLP_ineqCon_one, neg_apply, dVoltageMagSq_apply_slack, neg_zero, mul_zero]
    have hEqSum :
        ∑ i : BusPhaseIdx n,
          μ i * fderiv ℝ ((tpiaINLP net bounds α).eqCon i) x (0, δw) = -μ i₀ := by
      have hterm :
          ∀ i : BusPhaseIdx n,
            μ i * fderiv ℝ ((tpiaINLP net bounds α).eqCon i) x (0, δw) =
              if i = i₀ then -μ i₀ else 0 := by
        rintro ⟨⟨m, φ⟩, k⟩
        fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one]
        · rw [fderiv_tpiaINLP_eqCon_zero_slack net bounds α hNonvanish m φ δw]
          simp only [δw, basisEucl_apply]
          split_ifs with h <;> simp [h]
        · rw [fderiv_tpiaINLP_eqCon_one_slack net bounds α hNonvanish m φ δw]
          simp only [δw, basisEucl_apply]
          split_ifs with h <;> simp [h]
      simp [hterm]
    rw [hEqSum, hIneqZero, add_zero, neg_eq_zero] at heval
    exact heval
  refine ⟨hμ, funext fun j₀ ↦ ?_⟩
  rcases j₀ with ⟨⟨m₀, φ₀⟩, k₀⟩
  have hsumIneq :
      ∑ j : BusPhaseIdx n, lam j • fderiv ℝ ((tpiaINLP net bounds α).ineqCon j) x = 0 := by
    simpa [hμ] using hsum
  let δv : VoltageEucl n :=
    x.1 ((m₀, φ₀), 0) • basisEucl ((m₀, φ₀), 0) +
      x.1 ((m₀, φ₀), 1) • basisEucl ((m₀, φ₀), 1)
  have hδv0 : δv ((m₀, φ₀), 0) = x.1 ((m₀, φ₀), 0) := by
    simp [δv, basisEucl_apply]
  have hδv1 : δv ((m₀, φ₀), 1) = x.1 ((m₀, φ₀), 1) := by
    simp [δv, basisEucl_apply]
  have hδvNe : ∀ p : Fin n × Phase, p ≠ (m₀, φ₀) →
      δv (p, 0) = 0 ∧ δv (p, 1) = 0 := by
    intro p hp
    have h0 : (p, (0 : Fin 2)) ≠ ((m₀, φ₀), 0) := fun h ↦ hp (Prod.mk.inj h).1
    have h1 : (p, (1 : Fin 2)) ≠ ((m₀, φ₀), 1) := fun h ↦ hp (Prod.mk.inj h).1
    simp [δv, basisEucl_apply, h0, h1]
  have hevalV := congr_arg (fun L : StrongDual ℝ (StateEucl n) ↦ L (δv, 0)) hsumIneq
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, zero_apply, smul_eq_mul] at hevalV
  rw [Fintype.sum_prod_type] at hevalV
  have hpairSum :
      ∀ p : Fin n × Phase,
        (∑ k : Fin 2, lam (p, k) * fderiv ℝ ((tpiaINLP net bounds α).ineqCon (p, k)) x (δv, 0)) =
          if p = (m₀, φ₀) then
            (lam ((m₀, φ₀), 0) - lam ((m₀, φ₀), 1)) *
              (2 * voltageMagSq ((RectangularVoltage.equivEuclidean n).symm x.1) m₀ φ₀)
          else 0 := by
    intro p
    rw [Fin.sum_univ_two, fderiv_tpiaINLP_ineqCon_zero, fderiv_tpiaINLP_ineqCon_one,
      neg_apply, dVoltageMagSq_apply_voltage]
    split_ifs with hp
    · subst hp
      rw [hδv0, hδv1, voltageMagSq_def, RectangularVoltage.equivEuclidean_symm_re,
        RectangularVoltage.equivEuclidean_symm_im]
      ring
    · obtain ⟨h0, h1⟩ := hδvNe p hp
      rw [h0, h1]
      ring
  have hVpos : 0 < voltageMagSq ((RectangularVoltage.equivEuclidean n).symm x.1) m₀ φ₀ :=
    hNonvanish m₀ φ₀
  simp only [hpairSum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_eq_zero,
    two_ne_zero, hVpos.ne', or_self, or_false] at hevalV
  have hEqLam : lam ((m₀, φ₀), 0) = lam ((m₀, φ₀), 1) := sub_eq_zero.mp hevalV
  have hBoundsSq : (bounds.vLower m₀ φ₀) ^ 2 < (bounds.vUpper m₀ φ₀) ^ 2 :=
    (sq_lt_sq₀ (hBounds m₀ φ₀).1.le ((hBounds m₀ φ₀).1.trans (hBounds m₀ φ₀).2).le).mpr
      (hBounds m₀ φ₀).2
  have hNotBothActive :
      ((m₀, φ₀), 0) ∉ (tpiaINLP net bounds α).activeSet x ∨
        ((m₀, φ₀), 1) ∉ (tpiaINLP net bounds α).activeSet x := by
    by_cases h0 : ((m₀, φ₀), 0) ∈ (tpiaINLP net bounds α).activeSet x
    · right
      rw [Optimization.NonlinearProgram.mem_activeSet_iff, tpiaINLP_ineqCon_zero, sub_eq_zero] at h0
      rw [Optimization.NonlinearProgram.mem_activeSet_iff, tpiaINLP_ineqCon_one, sub_eq_zero, h0]
      linarith
    · exact Or.inl h0
  rcases hNotBothActive with hInact0 | hInact1
  · have h0 := hlamInact ((m₀, φ₀), 0) hInact0
    fin_cases k₀
    · exact h0
    · exact hEqLam.symm.trans h0
  · have h1 := hlamInact ((m₀, φ₀), 1) hInact1
    fin_cases k₀
    · exact hEqLam.trans h1
    · exact h1

/-- **Unique KKT multipliers at any local minimizer of `tpiaINLP`**: when
`0 < bounds.vLower m φ < bounds.vUpper m φ` everywhere, any local minimizer `x` of
`tpiaINLP net bounds α` on its feasible set admits unique KKT multipliers `(μ, lam)`. -/
theorem existsUnique_isKKTPoint_tpiaINLP_of_isLocalMinOn {n : ℕ}
    (net : ThreePhaseNetwork n) {bounds : VoltageBounds n}
    (hBounds : ∀ m φ, 0 < bounds.vLower m φ ∧ bounds.vLower m φ < bounds.vUpper m φ)
    (α : ℝ)
    {x : EuclideanSpace ℝ ((Fin n × Phase) × Fin 2) ×
      EuclideanSpace ℝ ((Fin n × Phase) × Fin 2)}
    (hx : (tpiaINLP net bounds α).IsFeasible x)
    (hmin : IsLocalMinOn (tpiaINLP net bounds α).obj (tpiaINLP net bounds α).feasibleSet x) :
    ∃! p : (((Fin n × Phase) × Fin 2) → ℝ) × (((Fin n × Phase) × Fin 2) → ℝ),
      (tpiaINLP net bounds α).IsKKTPoint x p.1 p.2 := by
  have hLower : ∀ m φ, 0 < bounds.vLower m φ := fun m φ ↦ (hBounds m φ).1
  have hNonvanish : IsNonvanishingVoltage ((RectangularVoltage.equivEuclidean n).symm x.1) :=
    ((tpiaINLP_isFeasible_iff net hLower α x).mp hx).2.1
  exact (tpiaINLP net bounds α).existsUnique_isKKTPoint_of_isLocalMinOn_contDiffAt_hasLICQ
    hx hmin
    ((contDiff_tpiaINLP_obj net bounds α).differentiable one_ne_zero x)
    (fun i ↦ contDiffAt_tpiaINLP_eqCon net bounds α i hNonvanish)
    (fun j ↦ (contDiff_tpiaINLP_ineqCon net bounds α j).contDiffAt)
    (tpiaINLP_hasLICQ_of_isFeasible net hBounds α hx)

/-- **Existence of a global minimizer with unique KKT multipliers for `tpiaINLP`**: whenever
`0 < bounds.vLower m φ < bounds.vUpper m φ` everywhere and the voltage-bounded TPIA-I feasible set
is nonempty, `tpiaINLP net bounds α` possesses a global minimizer `x` together with unique KKT
multipliers `(μ, lam)`. -/
theorem existsUnique_isKKTPoint_tpiaINLP_of_globalMin {n : ℕ}
    (net : ThreePhaseNetwork n) {bounds : VoltageBounds n}
    (hBounds : ∀ m φ, 0 < bounds.vLower m φ ∧ bounds.vLower m φ < bounds.vUpper m φ)
    (α : ℝ) (hNe : (boundedTpiaIFeasibleSet net bounds).Nonempty) :
    ∃ x ∈ (tpiaINLP net bounds α).feasibleSet,
      IsMinOn (tpiaINLP net bounds α).obj (tpiaINLP net bounds α).feasibleSet x ∧
        ∃! p : (((Fin n × Phase) × Fin 2) → ℝ) × (((Fin n × Phase) × Fin 2) → ℝ),
          (tpiaINLP net bounds α).IsKKTPoint x p.1 p.2 := by
  have hLower : ∀ m φ, 0 < bounds.vLower m φ := fun m φ ↦ (hBounds m φ).1
  obtain ⟨pMin, hpMin, hMin⟩ := exists_globalMin_boundedTpiaI net hLower α hNe
  let x : StateEucl n :=
    (RectangularVoltage.equivEuclidean n pMin.1, SlackCurrent.equivEuclidean n pMin.2)
  have hx : (tpiaINLP net bounds α).IsFeasible x := by
    rw [tpiaINLP_isFeasible_iff net hLower α]
    dsimp only [x]
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    exact hpMin
  have hminX : IsMinOn (tpiaINLP net bounds α).obj (tpiaINLP net bounds α).feasibleSet x := by
    intro y hy
    have hyI :
        ((RectangularVoltage.equivEuclidean n).symm y.1,
          (SlackCurrent.equivEuclidean n).symm y.2) ∈ boundedTpiaIFeasibleSet net bounds :=
      (tpiaINLP_isFeasible_iff net hLower α y).mp hy
    have hle := hMin hyI
    dsimp only [x, tpiaINLP_obj]
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    exact hle
  exact ⟨x, hx, hminX,
    existsUnique_isKKTPoint_tpiaINLP_of_isLocalMinOn net hBounds α hx hminX.isLocalMinOn⟩

/-! ### 3. Perturbed First-Order KKT Conditions for PDIP -/

/-- Perturbed primal-dual first-order Karush–Kuhn–Tucker conditions with barrier parameter
`μBarrier` for primal-dual interior-point (PDIP) solvers (Section III-G): primal equality
feasibility, primal inequality feasibility, nonnegative inequality multipliers, perturbed
complementarity `lam j * ineqCon j x = μBarrier`, and Lagrangian stationarity. -/
def IsPerturbedKKTPoint {E ιEq ιIneq : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ιEq] [Fintype ιIneq]
    (P : Optimization.NonlinearProgram E ιEq ιIneq) (x : E)
    (μ : ιEq → ℝ) (lam : ιIneq → ℝ) (μBarrier : ℝ) : Prop :=
  (∀ i, P.eqCon i x = 0) ∧ (∀ j, 0 ≤ P.ineqCon j x) ∧ (∀ j, 0 ≤ lam j) ∧
    (∀ j, lam j * P.ineqCon j x = μBarrier) ∧
    fderiv ℝ P.obj x - (∑ i, μ i • fderiv ℝ (P.eqCon i) x) -
      (∑ j, lam j • fderiv ℝ (P.ineqCon j) x) = 0

/-- Definitional unfolding of `IsPerturbedKKTPoint`. -/
lemma isPerturbedKKTPoint_def {E ιEq ιIneq : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ιEq] [Fintype ιIneq]
    (P : Optimization.NonlinearProgram E ιEq ιIneq) (x : E)
    (μ : ιEq → ℝ) (lam : ιIneq → ℝ) (μBarrier : ℝ) :
    IsPerturbedKKTPoint P x μ lam μBarrier =
      ((∀ i, P.eqCon i x = 0) ∧ (∀ j, 0 ≤ P.ineqCon j x) ∧ (∀ j, 0 ≤ lam j) ∧
        (∀ j, lam j * P.ineqCon j x = μBarrier) ∧
        fderiv ℝ P.obj x - (∑ i, μ i • fderiv ℝ (P.eqCon i) x) -
          (∑ j, lam j • fderiv ℝ (P.ineqCon j) x) = 0) := rfl

/-- Characterization of `IsPerturbedKKTPoint`. -/
@[simp, grind =]
lemma isPerturbedKKTPoint_iff {E ιEq ιIneq : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ιEq] [Fintype ιIneq]
    (P : Optimization.NonlinearProgram E ιEq ιIneq) (x : E)
    (μ : ιEq → ℝ) (lam : ιIneq → ℝ) (μBarrier : ℝ) :
    IsPerturbedKKTPoint P x μ lam μBarrier ↔
      (∀ i, P.eqCon i x = 0) ∧ (∀ j, 0 ≤ P.ineqCon j x) ∧ (∀ j, 0 ≤ lam j) ∧
        (∀ j, lam j * P.ineqCon j x = μBarrier) ∧
        fderiv ℝ P.obj x - (∑ i, μ i • fderiv ℝ (P.eqCon i) x) -
          (∑ j, lam j • fderiv ℝ (P.ineqCon j) x) = 0 := Iff.rfl

/-- At barrier parameter `μBarrier = 0`, `IsPerturbedKKTPoint` coincides with exact
`Optimization.NonlinearProgram.IsKKTPoint`. -/
theorem isPerturbedKKTPoint_zero_iff_isKKTPoint {E ιEq ιIneq : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ιEq] [Fintype ιIneq]
    (P : Optimization.NonlinearProgram E ιEq ιIneq) (x : E)
    (μ : ιEq → ℝ) (lam : ιIneq → ℝ) :
    IsPerturbedKKTPoint P x μ lam 0 ↔ P.IsKKTPoint x μ lam := by
  rw [isPerturbedKKTPoint_iff, Optimization.NonlinearProgram.isKKTPoint_iff,
    Optimization.NonlinearProgram.isFeasible_iff]
  tauto

/-- **KKT residual bound for perturbed PDIP solutions**: at any perturbed KKT point with barrier
parameter `0 ≤ μBarrier`, the natural KKT residual satisfies
`P.kktResidual x μ lam ≤ (Fintype.card ιIneq : ℝ) * √μBarrier`. -/
theorem kktResidual_le_of_isPerturbedKKTPoint {E ιEq ιIneq : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ιEq] [Fintype ιIneq]
    (P : Optimization.NonlinearProgram E ιEq ιIneq) {x : E}
    {μ : ιEq → ℝ} {lam : ιIneq → ℝ} {μBarrier : ℝ}
    (_hμ : 0 ≤ μBarrier) (hp : IsPerturbedKKTPoint P x μ lam μBarrier) :
    P.kktResidual x μ lam ≤ (Fintype.card ιIneq : ℝ) * √μBarrier := by
  obtain ⟨heq, hineq, hlam, hcompl, hstat⟩ := hp
  rw [P.kktResidual_def, hstat, norm_zero, zero_add]
  have heqSum : (∑ i : ιEq, |P.eqCon i x|) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [heq i, abs_zero]
  rw [heqSum, zero_add]
  have hterm : ∀ j : ιIneq, |min (lam j) (P.ineqCon j x)| ≤ √μBarrier := fun j ↦ by
    have hminNonneg : 0 ≤ min (lam j) (P.ineqCon j x) := le_min (hlam j) (hineq j)
    rw [abs_of_nonneg hminNonneg]
    refine Real.le_sqrt_of_sq_le ?_
    calc
      (min (lam j) (P.ineqCon j x)) ^ 2
        = min (lam j) (P.ineqCon j x) * min (lam j) (P.ineqCon j x) := sq _
      _ ≤ lam j * P.ineqCon j x :=
        mul_le_mul (min_le_left _ _) (min_le_right _ _) hminNonneg (hlam j)
      _ = μBarrier := hcompl j
  calc
    (∑ j : ιIneq, |min (lam j) (P.ineqCon j x)|)
      ≤ ∑ _ : ιIneq, √μBarrier := Finset.sum_le_sum fun j _ ↦ hterm j
    _ = (Fintype.card ιIneq : ℝ) * √μBarrier := by simp

/-! ### 4. Diode-Inspired Step-Size Damping -/

/-- Strict interior voltage magnitude bounds requiring
`(bounds.vLower m φ)^2 < voltageMagSq V m φ < (bounds.vUpper m φ)^2` at every bus `m` and
phase `φ`. -/
def StrictlySatisfiesVoltageBounds {n : ℕ} (bounds : VoltageBounds n)
    (V : RectangularVoltage n) : Prop :=
  ∀ (m : Fin n) (φ : Phase),
    (bounds.vLower m φ) ^ 2 < voltageMagSq V m φ ∧
      voltageMagSq V m φ < (bounds.vUpper m φ) ^ 2

/-- Definitional unfolding of `StrictlySatisfiesVoltageBounds`. -/
lemma strictlySatisfiesVoltageBounds_def {n : ℕ} (bounds : VoltageBounds n)
    (V : RectangularVoltage n) :
    StrictlySatisfiesVoltageBounds bounds V =
      ∀ (m : Fin n) (φ : Phase),
        (bounds.vLower m φ) ^ 2 < voltageMagSq V m φ ∧
          voltageMagSq V m φ < (bounds.vUpper m φ) ^ 2 := rfl

/-- Pointwise characterization of `StrictlySatisfiesVoltageBounds`. -/
@[simp, grind =]
lemma strictlySatisfiesVoltageBounds_iff {n : ℕ} (bounds : VoltageBounds n)
    (V : RectangularVoltage n) :
    StrictlySatisfiesVoltageBounds bounds V ↔
      ∀ (m : Fin n) (φ : Phase),
        (bounds.vLower m φ) ^ 2 < voltageMagSq V m φ ∧
          voltageMagSq V m φ < (bounds.vUpper m φ) ^ 2 := Iff.rfl

/-- Any voltage profile satisfying `StrictlySatisfiesVoltageBounds` satisfies
`SatisfiesVoltageBounds`. -/
theorem StrictlySatisfiesVoltageBounds.satisfiesVoltageBounds {n : ℕ}
    {bounds : VoltageBounds n} {V : RectangularVoltage n}
    (hV : StrictlySatisfiesVoltageBounds bounds V) :
    SatisfiesVoltageBounds bounds V :=
  fun m φ ↦ ⟨(hV m φ).1.le, (hV m φ).2.le⟩

/-- Quadratic expansion of `voltageMagSq (V + t • ΔV) m φ` along a rectangular voltage update
direction `ΔV`. -/
theorem voltageMagSq_add_smul {n : ℕ} (V ΔV : RectangularVoltage n) (t : ℝ)
    (m : Fin n) (φ : Phase) :
    voltageMagSq (V + t • ΔV) m φ =
      voltageMagSq V m φ +
        2 * t * (V.re m φ * ΔV.re m φ + V.im m φ * ΔV.im m φ) +
        t ^ 2 * voltageMagSq ΔV m φ := by
  simp only [voltageMagSq_def, RectangularVoltage.add_re, RectangularVoltage.add_im,
    RectangularVoltage.smul_re, RectangularVoltage.smul_im, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

/-- **Diode-inspired step-size damping (Section II-B)**: when `V` lies strictly inside the
operational voltage annulus `StrictlySatisfiesVoltageBounds bounds V`, for every rectangular
voltage search direction `ΔV` there exists a positive maximum step size `tMax > 0` such that
`V + t • ΔV` remains strictly inside the voltage annulus (and hence satisfies
`SatisfiesVoltageBounds bounds`) for all `t ∈ Set.Icc 0 tMax`. -/
theorem exists_step_damping_strictlySatisfiesVoltageBounds {n : ℕ}
    (bounds : VoltageBounds n) {V : RectangularVoltage n}
    (hV : StrictlySatisfiesVoltageBounds bounds V) (ΔV : RectangularVoltage n) :
    ∃ tMax : ℝ, 0 < tMax ∧
      ∀ t ∈ Set.Icc (0 : ℝ) tMax,
        StrictlySatisfiesVoltageBounds bounds (V + t • ΔV) ∧
          SatisfiesVoltageBounds bounds (V + t • ΔV) := by
  classical
  have hStep :
      ∀ p : Fin n × Phase,
        ∃ r : ℝ, 0 < r ∧
          ∀ t : ℝ, |t| < r →
            (bounds.vLower p.1 p.2) ^ 2 < voltageMagSq (V + t • ΔV) p.1 p.2 ∧
              voltageMagSq (V + t • ΔV) p.1 p.2 < (bounds.vUpper p.1 p.2) ^ 2 := by
    intro ⟨m, φ⟩
    let g : ℝ → ℝ := fun t ↦ voltageMagSq (V + t • ΔV) m φ
    have hgCont : Continuous g := by
      have hgEq :
          g = fun t ↦
            voltageMagSq V m φ +
              2 * t * (V.re m φ * ΔV.re m φ + V.im m φ * ΔV.im m φ) +
              t ^ 2 * voltageMagSq ΔV m φ :=
        funext fun t ↦ voltageMagSq_add_smul V ΔV t m φ
      rw [hgEq]
      exact (continuous_const.add ((continuous_const.mul continuous_id).mul continuous_const)).add
        ((continuous_id.pow 2).mul continuous_const)
    have hg0 : g 0 ∈ Set.Ioo ((bounds.vLower m φ) ^ 2) ((bounds.vUpper m φ) ^ 2) := by
      simpa [g] using hV m φ
    have hev :
        ∀ᶠ t in 𝓝 (0 : ℝ),
          g t ∈ Set.Ioo ((bounds.vLower m φ) ^ 2) ((bounds.vUpper m φ) ^ 2) :=
      hgCont.continuousAt.eventually (isOpen_Ioo.mem_nhds hg0)
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨r, hrPos, hr⟩ := hev
    exact ⟨r, hrPos, fun t ht ↦ hr (by simpa [Real.dist_eq] using ht)⟩
  choose r hrPos hr using hStep
  let S : Finset ℝ := insert 1 (Finset.univ.image r)
  have hSNe : S.Nonempty := ⟨1, Finset.mem_insert_self 1 _⟩
  have hSPos : ∀ x ∈ S, 0 < x := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxIm
    · exact zero_lt_one
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hxIm
      exact hrPos p
  refine ⟨S.min' hSNe / 2, half_pos (hSPos _ (Finset.min'_mem S hSNe)), fun t ht ↦ ?_⟩
  have hStrict : StrictlySatisfiesVoltageBounds bounds (V + t • ΔV) := by
    intro m φ
    have hrMem : r (m, φ) ∈ S :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(m, φ), Finset.mem_univ _, rfl⟩)
    have hminLe : S.min' hSNe ≤ r (m, φ) := Finset.min'_le S _ hrMem
    have htAbs : |t| < r (m, φ) := by
      rw [abs_of_nonneg ht.1]
      linarith [ht.2, hSPos _ (Finset.min'_mem S hSNe)]
    exact hr (m, φ) t htAbs
  exact ⟨hStrict, hStrict.satisfiesVoltageBounds⟩

/-- **Dual-multiplier positivity step-size damping**: when all dual multipliers `lam j`
associated with inequality constraints are strictly positive (`∀ j, 0 < lam j`), for every dual
update direction `Δlam` there exists a positive maximum step size `tMax > 0` such that
`0 < lam j + t * Δlam j` holds for all `t ∈ Set.Icc 0 tMax` and every `j`. -/
theorem exists_step_damping_pos_dual {ιIneq : Type*} [Finite ιIneq]
    {lam : ιIneq → ℝ} (hlam : ∀ j, 0 < lam j) (Δlam : ιIneq → ℝ) :
    ∃ tMax : ℝ, 0 < tMax ∧
      ∀ t ∈ Set.Icc (0 : ℝ) tMax, ∀ j, 0 < lam j + t * Δlam j := by
  cases nonempty_fintype ιIneq
  let r : ιIneq → ℝ := fun j ↦ lam j / (|Δlam j| + 1)
  have hrPos : ∀ j, 0 < r j := fun j ↦ div_pos (hlam j) (by positivity)
  let S : Finset ℝ := insert 1 (Finset.univ.image r)
  have hSNe : S.Nonempty := ⟨1, Finset.mem_insert_self 1 _⟩
  have hSPos : ∀ x ∈ S, 0 < x := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxIm
    · exact zero_lt_one
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxIm
      exact hrPos j
  refine ⟨S.min' hSNe / 2, half_pos (hSPos _ (Finset.min'_mem S hSNe)), fun t ht j ↦ ?_⟩
  have hrMem : r j ∈ S :=
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
  have hminLe : S.min' hSNe ≤ r j := Finset.min'_le S _ hrMem
  have htLt : t < lam j / (|Δlam j| + 1) := by
    linarith [ht.2, hSPos _ (Finset.min'_mem S hSNe)]
  have hDenPos : 0 < |Δlam j| + 1 := by positivity
  have hMul : t * (|Δlam j| + 1) < lam j := (lt_div_iff₀ hDenPos).mp htLt
  have hNegLe : -Δlam j ≤ |Δlam j| + 1 :=
    le_trans (neg_le_abs _) (le_add_of_nonneg_right zero_le_one)
  have hTerm : t * (-Δlam j) ≤ t * (|Δlam j| + 1) :=
    mul_le_mul_of_nonneg_left hNegLe ht.1
  linarith

/-- **Joint primal-dual diode-inspired step-size damping**: when `V` lies strictly inside the
operational voltage annulus `StrictlySatisfiesVoltageBounds bounds V` and all inequality dual
multipliers satisfy `0 < lam j`, for any primal-dual search direction `(ΔV, Δlam)` there exists
a common positive maximum step size `tMax > 0` keeping `V + t • ΔV` strictly inside the voltage
annulus (and hence satisfying `SatisfiesVoltageBounds bounds`) and keeping all dual multipliers
`lam j + t * Δlam j` strictly positive for all `t ∈ Set.Icc 0 tMax`. -/
theorem exists_primal_dual_step_damping {n : ℕ} {ιIneq : Type*} [Finite ιIneq]
    (bounds : VoltageBounds n) {V : RectangularVoltage n}
    (hV : StrictlySatisfiesVoltageBounds bounds V) (ΔV : RectangularVoltage n)
    {lam : ιIneq → ℝ} (hlam : ∀ j, 0 < lam j) (Δlam : ιIneq → ℝ) :
    ∃ tMax : ℝ, 0 < tMax ∧
      ∀ t ∈ Set.Icc (0 : ℝ) tMax,
        StrictlySatisfiesVoltageBounds bounds (V + t • ΔV) ∧
          SatisfiesVoltageBounds bounds (V + t • ΔV) ∧
          ∀ j, 0 < lam j + t * Δlam j := by
  obtain ⟨tV, htVPos, htV⟩ := exists_step_damping_strictlySatisfiesVoltageBounds bounds hV ΔV
  obtain ⟨tLam, htLamPos, htLam⟩ := exists_step_damping_pos_dual hlam Δlam
  refine ⟨min tV tLam, lt_min htVPos htLamPos, fun t ht ↦ ?_⟩
  have htVMem : t ∈ Set.Icc (0 : ℝ) tV := ⟨ht.1, le_trans ht.2 (min_le_left tV tLam)⟩
  have htLamMem : t ∈ Set.Icc (0 : ℝ) tLam := ⟨ht.1, le_trans ht.2 (min_le_right tV tLam)⟩
  obtain ⟨hStrict, hSat⟩ := htV t htVMem
  exact ⟨hStrict, hSat, htLam t htLamMem⟩

end Papers.arxiv_2212_03024
