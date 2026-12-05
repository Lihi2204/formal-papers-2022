module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rémi Abgrall, Pratik Rai, Florent Renac, "A
   discontinuous Galerkin spectral element method for a nonconservative compressible
   multicomponent flow model", arXiv:2203.11184, https://arxiv.org/abs/2203.11184, DOI:
   https://doi.org/10.1016/j.jcp.2022.111693. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_11184.PseudoEquilibrium
public import Papers.arxiv_2203_11184.HLLCPositivity
public import Papers.arxiv_2203_11184.SGEntropyConvexity

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6.2: Fully Discrete DGSEM Conservative and Convex-Combination Decompositions

Formalization of the conservative cell-average decomposition and pure-phase convex-combination
representation for the fully discrete DGSEM scheme (`th:properties_discr_DGSEM`, eqs. (65)–(67))
from Section 6.2 of Abgrall, Rai, Renac (`arXiv:2203.11184`) under standard Lean axioms:
- Boundary intermediate updated states (`dgsemBoundaryUpdateStateOfSpeeds`,
  `dgsemBoundaryUpdateState`, `main.tex:1594–1596`) and wave-speed-parameterized CFL conditions
  (`dgsemCFL_AOfSpeeds`, `dgsemCFL_BOfSpeeds`).
- Conservative cell-average decomposition (`dgsem_cellAverage_conserv_decomp_of_speeds`,
  `dgsem_cellAverage_conserv_decomp`) and boundary convex-combination representation
  (`dgsemBoundaryUpdateStateOfSpeeds_eq_convexComb`, `dgsemBoundaryUpdateState_eq_convexComb`).
- Pure-phase full cell-average convex-combination representation
  (`dgsem_cellAverage_eq_convexComb_purePhase_of_speeds`,
  `dgsem_cellAverage_eq_convexComb_purePhase`).

Theorem 3 (`th:properties_discr_DGSEM`), the repaired multicomponent theorem, Shu–Osher SSP-RK3
preservation, and the joint non-vacuity witness are proved in `FullyDiscreteDGSEMProps.lean`.
-/

public section

namespace Papers.arxiv_2203_11184

noncomputable section

open Filter Topology NumericalAnalysis.SummationByParts

/-! ### 1. Conservative Cell-Average Decomposition and Boundary Convex Combination -/

/-- Boundary intermediate updated state `u_b(x_e^k)` in the conservative cell-average
decomposition (`main.tex:1594–1596`) with explicit wave speeds `(sL, sR)`. -/
def dgsemBoundaryUpdateStateOfSpeeds {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ) (JEdge : QuadEdge → Fin (P + 1) → ℝ)
    (nEdge : QuadEdge → Fin (P + 1) → Fin d → ℝ) (dt : ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → Fin (d + 4) → ℝ)
    (uPlus : QuadEdge → Fin (P + 1) → Fin (d + 4) → ℝ)
    (uStar : Fin (d + 4) → ℝ) (lamStar : ℝ)
    (sL sR : QuadEdge → Fin (P + 1) → ℝ) (e : QuadEdge) (k : Fin (P + 1)) :
    Fin (d + 4) → ℝ :=
  let ij := edgeNode P e k
  let uMinus := edgeState P U e k
  uMinus -
    (dt * w k * JEdge e k / (boundaryNodeWeight w ij.1 ij.2 * jac ij.1 ij.2)) •
      ((physFluxDot uMinus (nEdge e k) +
          dHLLCMinusOfSpeeds uMinus (uPlus e k) (nEdge e k) (sL e k) (sR e k)) -
        rusanovFlux lamStar uStar uMinus (nEdge e k))

/-- Boundary intermediate updated state `u_b(x_e^k)` (`main.tex:1594–1596`) evaluated with the
Section 5.4.4 wave speed estimates `hllcWaveSpeedLeft` and `hllcWaveSpeedRight`. -/
def dgsemBoundaryUpdateState {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ) (JEdge : QuadEdge → Fin (P + 1) → ℝ)
    (nEdge : QuadEdge → Fin (P + 1) → Fin d → ℝ) (dt : ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → Fin (d + 4) → ℝ)
    (uPlus : QuadEdge → Fin (P + 1) → Fin (d + 4) → ℝ)
    (uStar : Fin (d + 4) → ℝ) (lamStar : ℝ) (e : QuadEdge) (k : Fin (P + 1)) :
    Fin (d + 4) → ℝ :=
  dgsemBoundaryUpdateStateOfSpeeds w jac JEdge nEdge dt U uPlus uStar lamStar
    (fun e' k' => hllcWaveSpeedLeft (edgeState P U e' k') (uPlus e' k') (nEdge e' k'))
    (fun e' k' => hllcWaveSpeedRight (edgeState P U e' k') (uPlus e' k') (nEdge e' k')) e k

lemma dgsemBoundaryUpdateStateOfSpeeds_def {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ) (JEdge : QuadEdge → Fin (P + 1) → ℝ)
    (nEdge : QuadEdge → Fin (P + 1) → Fin d → ℝ) (dt : ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → Fin (d + 4) → ℝ)
    (uPlus : QuadEdge → Fin (P + 1) → Fin (d + 4) → ℝ)
    (uStar : Fin (d + 4) → ℝ) (lamStar : ℝ)
    (sL sR : QuadEdge → Fin (P + 1) → ℝ) :
    dgsemBoundaryUpdateStateOfSpeeds w jac JEdge nEdge dt U uPlus uStar lamStar sL sR =
      fun e k =>
        let ij := edgeNode P e k
        let uMinus := edgeState P U e k
        uMinus -
          (dt * w k * JEdge e k / (boundaryNodeWeight w ij.1 ij.2 * jac ij.1 ij.2)) •
            ((physFluxDot uMinus (nEdge e k) +
                dHLLCMinusOfSpeeds uMinus (uPlus e k) (nEdge e k) (sL e k) (sR e k)) -
              rusanovFlux lamStar uStar uMinus (nEdge e k)) := by rfl

@[simp]
lemma dgsemBoundaryUpdateStateOfSpeeds_apply {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ) (JEdge : QuadEdge → Fin (P + 1) → ℝ)
    (nEdge : QuadEdge → Fin (P + 1) → Fin d → ℝ) (dt : ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → Fin (d + 4) → ℝ)
    (uPlus : QuadEdge → Fin (P + 1) → Fin (d + 4) → ℝ)
    (uStar : Fin (d + 4) → ℝ) (lamStar : ℝ)
    (sL sR : QuadEdge → Fin (P + 1) → ℝ) (e : QuadEdge) (k : Fin (P + 1)) :
    dgsemBoundaryUpdateStateOfSpeeds w jac JEdge nEdge dt U uPlus uStar lamStar sL sR e k =
      let ij := edgeNode P e k
      let uMinus := edgeState P U e k
      uMinus -
        (dt * w k * JEdge e k / (boundaryNodeWeight w ij.1 ij.2 * jac ij.1 ij.2)) •
          ((physFluxDot uMinus (nEdge e k) +
              dHLLCMinusOfSpeeds uMinus (uPlus e k) (nEdge e k) (sL e k) (sR e k)) -
            rusanovFlux lamStar uStar uMinus (nEdge e k)) := by rfl

lemma dgsemBoundaryUpdateState_eq_ofSpeeds {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ) (JEdge : QuadEdge → Fin (P + 1) → ℝ)
    (nEdge : QuadEdge → Fin (P + 1) → Fin d → ℝ) (dt : ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → Fin (d + 4) → ℝ)
    (uPlus : QuadEdge → Fin (P + 1) → Fin (d + 4) → ℝ)
    (uStar : Fin (d + 4) → ℝ) (lamStar : ℝ) (e : QuadEdge) (k : Fin (P + 1)) :
    dgsemBoundaryUpdateState w jac JEdge nEdge dt U uPlus uStar lamStar e k =
      dgsemBoundaryUpdateStateOfSpeeds w jac JEdge nEdge dt U uPlus uStar lamStar
        (fun e' k' => hllcWaveSpeedLeft (edgeState P U e' k') (uPlus e' k') (nEdge e' k'))
        (fun e' k' => hllcWaveSpeedRight (edgeState P U e' k') (uPlus e' k')
          (nEdge e' k')) e k := by
  rfl

/-- Generalized first CFL condition (eq. (67a)) with explicit interface wave speeds `(sL, sR)`. -/
def dgsemCFL_AOfSpeeds {P d : ℕ} (w : Fin (P + 1) → ℝ) (jac : Fin (P + 1) → Fin (P + 1) → ℝ)
    (JEdge : QuadEdge → Fin (P + 1) → ℝ) (_nEdge : QuadEdge → Fin (P + 1) → Fin d → ℝ)
    (_U : Fin (P + 1) → Fin (P + 1) → Fin (d + 4) → ℝ)
    (_uPlus : QuadEdge → Fin (P + 1) → Fin (d + 4) → ℝ)
    (wJacPlus : QuadEdge → Fin (P + 1) → ℝ) (lamStar : ℝ) (lamStarPlus : QuadEdge → ℝ)
    (sL sR : QuadEdge → Fin (P + 1) → ℝ) (dt : ℝ) : Prop :=
  ∀ e : QuadEdge, ∀ k : Fin (P + 1),
    let ij := edgeNode P e k
    let wJacMin := min (boundaryNodeWeight w ij.1 ij.2 * jac ij.1 ij.2) (wJacPlus e k)
    let lamMax := max (max |sL e k| |sR e k|) (max lamStar (lamStarPlus e))
    dt * (w k * JEdge e k / wJacMin) * lamMax ≤ 1 / 2

/-- Generalized second CFL condition (eq. (67b)) with explicit interface wave speeds `(sL, sR)`. -/
def dgsemCFL_BOfSpeeds {P d : ℕ} (w : Fin (P + 1) → ℝ) (jac : Fin (P + 1) → Fin (P + 1) → ℝ)
    (metricXi metricEta : Fin (P + 1) → Fin (P + 1) → Fin d → ℝ)
    (JEdge : QuadEdge → Fin (P + 1) → ℝ) (nEdge : QuadEdge → Fin (P + 1) → Fin d → ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → Fin (d + 4) → ℝ)
    (uPlus : QuadEdge → Fin (P + 1) → Fin (d + 4) → ℝ)
    (sL sR : QuadEdge → Fin (P + 1) → ℝ) (dt : ℝ) : Prop :=
  ∀ i j : Fin (P + 1), dt * (∑ k : Fin (P + 1),
    (w k * (w j * gllDiffMatrix P k i * (velocity (U k j) ⬝ᵥ normalAvgXi metricXi i k j) +
      w i * gllDiffMatrix P k j * (velocity (U i k) ⬝ᵥ normalAvgEta metricEta i j k) -
      ∑ e : QuadEdge, phiEdge P e i j k * JEdge e k *
        min (hllcStarSpeed (edgeState P U e k) (uPlus e k) (nEdge e k) (sL e k) (sR e k)) 0)) /
    (w i * w j * jac i j)) ≤ 1

lemma dgsemCFL_AOfSpeeds_def {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ) (JEdge : QuadEdge → Fin (P + 1) → ℝ)
    (nEdge : QuadEdge → Fin (P + 1) → Fin d → ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → Fin (d + 4) → ℝ)
    (uPlus : QuadEdge → Fin (P + 1) → Fin (d + 4) → ℝ)
    (wJacPlus : QuadEdge → Fin (P + 1) → ℝ) (lamStar : ℝ) (lamStarPlus : QuadEdge → ℝ)
    (sL sR : QuadEdge → Fin (P + 1) → ℝ) (dt : ℝ) :
    dgsemCFL_AOfSpeeds w jac JEdge nEdge U uPlus wJacPlus lamStar lamStarPlus sL sR dt ↔
      ∀ e : QuadEdge, ∀ k : Fin (P + 1),
        let ij := edgeNode P e k
        let wJacMin := min (boundaryNodeWeight w ij.1 ij.2 * jac ij.1 ij.2) (wJacPlus e k)
        let lamMax := max (max |sL e k| |sR e k|) (max lamStar (lamStarPlus e))
        dt * (w k * JEdge e k / wJacMin) * lamMax ≤ 1 / 2 := by rfl

lemma dgsemCFL_BOfSpeeds_def {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ)
    (metricXi metricEta : Fin (P + 1) → Fin (P + 1) → Fin d → ℝ)
    (JEdge : QuadEdge → Fin (P + 1) → ℝ) (nEdge : QuadEdge → Fin (P + 1) → Fin d → ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → Fin (d + 4) → ℝ)
    (uPlus : QuadEdge → Fin (P + 1) → Fin (d + 4) → ℝ)
    (sL sR : QuadEdge → Fin (P + 1) → ℝ) (dt : ℝ) :
    dgsemCFL_BOfSpeeds w jac metricXi metricEta JEdge nEdge U uPlus sL sR dt ↔
      ∀ i j : Fin (P + 1), dt * (∑ k : Fin (P + 1),
        (w k * (w j * gllDiffMatrix P k i * (velocity (U k j) ⬝ᵥ normalAvgXi metricXi i k j) +
          w i * gllDiffMatrix P k j * (velocity (U i k) ⬝ᵥ normalAvgEta metricEta i j k) -
          ∑ e : QuadEdge, phiEdge P e i j k * JEdge e k *
            min (hllcStarSpeed (edgeState P U e k) (uPlus e k) (nEdge e k) (sL e k) (sR e k)) 0)) /
        (w i * w j * jac i j)) ≤ 1 := by rfl

lemma dgsemCFL_A_eq_ofSpeeds {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ) (JEdge : QuadEdge → Fin (P + 1) → ℝ)
    (nEdge : QuadEdge → Fin (P + 1) → Fin d → ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → Fin (d + 4) → ℝ)
    (uPlus : QuadEdge → Fin (P + 1) → Fin (d + 4) → ℝ)
    (wJacPlus : QuadEdge → Fin (P + 1) → ℝ) (lamStar : ℝ) (lamStarPlus : QuadEdge → ℝ)
    (dt : ℝ) :
    dgsemCFL_A w jac JEdge nEdge U uPlus wJacPlus lamStar lamStarPlus dt =
      dgsemCFL_AOfSpeeds w jac JEdge nEdge U uPlus wJacPlus lamStar lamStarPlus
        (fun e k => hllcWaveSpeedLeft (edgeState P U e k) (uPlus e k) (nEdge e k))
        (fun e k => hllcWaveSpeedRight (edgeState P U e k) (uPlus e k) (nEdge e k)) dt :=
  propext (dgsemCFL_A_def w jac JEdge nEdge U uPlus wJacPlus lamStar lamStarPlus dt)

lemma dgsemCFL_B_eq_ofSpeeds {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ)
    (metricXi metricEta : Fin (P + 1) → Fin (P + 1) → Fin d → ℝ)
    (JEdge : QuadEdge → Fin (P + 1) → ℝ) (nEdge : QuadEdge → Fin (P + 1) → Fin d → ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → Fin (d + 4) → ℝ)
    (uPlus : QuadEdge → Fin (P + 1) → Fin (d + 4) → ℝ) (dt : ℝ) :
    dgsemCFL_B w jac metricXi metricEta JEdge nEdge U uPlus dt =
      dgsemCFL_BOfSpeeds w jac metricXi metricEta JEdge nEdge U uPlus
        (fun e k => hllcWaveSpeedLeft (edgeState P U e k) (uPlus e k) (nEdge e k))
        (fun e k => hllcWaveSpeedRight (edgeState P U e k) (uPlus e k) (nEdge e k)) dt :=
  propext (dgsemCFL_B_def w jac metricXi metricEta JEdge nEdge U uPlus dt)

private lemma boundaryNodeWeight_edgeNode_pos {P : ℕ} {w : Fin (P + 1) → ℝ}
    {jac : Fin (P + 1) → Fin (P + 1) → ℝ}
    (hw : ∀ i : Fin (P + 1), 0 < w i) (hjac : ∀ i j : Fin (P + 1), 0 < jac i j)
    (e : QuadEdge) (k : Fin (P + 1)) :
    0 < boundaryNodeWeight w (edgeNode P e k).1 (edgeNode P e k).2 *
      jac (edgeNode P e k).1 (edgeNode P e k).2 := by
  have hOr : ((edgeNode P e k).1 = 0 ∨ (edgeNode P e k).1 = Fin.last P) ∨
      ((edgeNode P e k).2 = 0 ∨ (edgeNode P e k).2 = Fin.last P) := by
    rcases e with _ | _ | _ | _ <;> simp [edgeNode_xiNeg, edgeNode_xiPos,
      edgeNode_etaNeg, edgeNode_etaPos]
  have hwBnd : 0 < boundaryNodeWeight w (edgeNode P e k).1 (edgeNode P e k).2 := by
    rw [boundaryNodeWeight_apply]
    split_ifs
    · exact half_pos (mul_pos (hw _) (hw _))
    · exact mul_pos (hw _) (hw _)
  exact mul_pos hwBnd (hjac _ _)

private lemma dgsem_cellAverage_linear_decomp {P d : ℕ} (hP : 1 ≤ P)
    {w : Fin (P + 1) → ℝ} {jac : Fin (P + 1) → Fin (P + 1) → ℝ}
    (hw : ∀ i : Fin (P + 1), 0 < w i) (hjac : ∀ i j : Fin (P + 1), 0 < jac i j)
    (hSBP : ∀ k l : Fin (P + 1), w k * gllDiffMatrix P k l + w l * gllDiffMatrix P l k =
      (if k = Fin.last P ∧ l = Fin.last P then 1 else 0) - (if k = 0 ∧ l = 0 then 1 else 0))
    (hVol dVolMinus dVolPlus :
      (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → Fin (d + 4) → ℝ)
    (cMinus cPlus :
      (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → Matrix (Fin (d + 4)) (Fin (d + 4)) ℝ)
    (metricXi metricEta : Fin (P + 1) → Fin (P + 1) → Fin d → ℝ)
    (JEdge : QuadEdge → Fin (P + 1) → ℝ) (nEdge : QuadEdge → Fin (P + 1) → Fin d → ℝ)
    (hLink : EdgeMetricLink metricXi metricEta JEdge nEdge)
    (hMet20 : ∀ i j : Fin (P + 1), ∑ k : Fin (P + 1),
      (gllDiffMatrix P i k • metricXi k j + gllDiffMatrix P j k • metricEta i k) = 0)
    {Ω : Set (Fin (d + 4) → ℝ)}
    (hConsVol : ConsistentFluctuations Ω hVol dVolMinus dVolPlus)
    (hStruct : StructuralMatrixCondition Ω dVolMinus dVolPlus cMinus cPlus)
    {dt : ℝ} (hdt : dt ≠ 0) (U Unext : Fin (P + 1) → Fin (P + 1) → Fin (d + 4) → ℝ)
    (uPlus : QuadEdge → Fin (P + 1) → Fin (d + 4) → ℝ)
    (hU : ∀ i j : Fin (P + 1), U i j ∈ Ω)
    (uStar : Fin (d + 4) → ℝ) (lamStar : ℝ)
    (hPseudo : IsPseudoEquilibrium w JEdge nEdge U uStar lamStar)
    (sL sR : QuadEdge → Fin (P + 1) → ℝ)
    (dBndMinus : (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → Fin (d + 4) → ℝ)
    (hdBnd : ∀ e : QuadEdge, ∀ k : Fin (P + 1),
      dBndMinus (edgeState P U e k) (uPlus e k) (nEdge e k) =
        dHLLCMinusOfSpeeds (edgeState P U e k) (uPlus e k) (nEdge e k) (sL e k) (sR e k))
    (hDisc : dgsemFullyDiscrete w jac hVol dVolMinus dVolPlus
      (fun uMinus _ n => physFluxDot uMinus n) dBndMinus metricXi metricEta JEdge nEdge
      dt U Unext uPlus)
    (Y : (Fin (d + 4) → ℝ) → ℝ) (hYadd : ∀ u v, Y (u + v) = Y u + Y v)
    (hYsmul : ∀ c u, Y (c • u) = c * Y u)
    (hYmk : ∀ a b : ℝ, Y (mkState (0 : ℝ) (0 : Fin d → ℝ) 0 a b) = 0) :
    Y (cellAverage w jac Unext) =
      (∑ i : Fin (P + 1), ∑ j : Fin (P + 1),
        if 0 < i.1 ∧ i.1 < P ∧ 0 < j.1 ∧ j.1 < P then
          (w i * w j * jac i j / elementVolume w jac) * Y (U i j)
        else 0) +
      ∑ e : QuadEdge, ∑ k : Fin (P + 1),
        (boundaryNodeWeight w (edgeNode P e k).1 (edgeNode P e k).2 *
          jac (edgeNode P e k).1 (edgeNode P e k).2 / elementVolume w jac) *
          Y (dgsemBoundaryUpdateStateOfSpeeds w jac JEdge nEdge dt U uPlus uStar lamStar
            sL sR e k) := by
  have hVolPos : 0 < elementVolume w jac := elementVolume_pos hw hjac
  have hVolNe : elementVolume w jac ≠ 0 := hVolPos.ne'
  have hYsub : ∀ u v, Y (u - v) = Y u - Y v := fun u v => by
    have h := hYadd (u - v) v; rw [sub_add_cancel] at h; linarith
  have hYsum : ∀ {ι : Type} (s : Finset ι) (f : ι → Fin (d + 4) → ℝ),
      Y (∑ x ∈ s, f x) = ∑ x ∈ s, Y (f x) := fun s f => by
    induction s using Finset.cons_induction with
    | empty => simpa using hYsmul 0 0
    | cons a s _ ih => rw [Finset.sum_cons, hYadd, ih, Finset.sum_cons]
  have hSemi : dgsemSemiDiscrete w jac hVol dVolMinus dVolPlus
      (fun uMinus _ n => physFluxDot uMinus n) dBndMinus metricXi metricEta JEdge nEdge
      (fun _ => U) (fun _ i j => (1 / dt) • (Unext i j - U i j)) (fun _ => uPlus) 0 := by
    rw [dgsemSemiDiscrete_def]; intro i j
    have hD := (dgsemFullyDiscrete_def _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hDisc i j
    rwa [smul_smul, show (w i * w j * jac i j) * (1 / dt) = w i * w j * jac i j / dt by ring]
  have hAvgSemi := thm_dgsem_cell_averaged_scheme hP w jac hSBP hVolNe hVol dVolMinus dVolPlus
    (fun uMinus _ n => physFluxDot uMinus n) dBndMinus cMinus cPlus metricXi metricEta JEdge nEdge
    hLink hMet20 hConsVol hStruct (fun _ => U) (fun _ i j => (1 / dt) • (Unext i j - U i j))
    (fun _ => uPlus) 0 hSemi hU
  have hAvgY := congrArg Y hAvgSemi
  rw [hYadd, hYadd, show Y 0 = 0 by simpa using hYsmul 0 0, hYsmul] at hAvgY
  have hCellSub : cellAverage w jac (fun i j => (1 / dt) • (Unext i j - U i j)) =
      (1 / dt) • (cellAverage w jac Unext - cellAverage w jac U) := by
    rw [cellAverage_apply, cellAverage_apply, cellAverage_apply, ← Finset.sum_sub_distrib,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [smul_sub, smul_smul]; rw [mul_comm (1 / dt)]
  rw [hCellSub, hYsmul, hYsub] at hAvgY
  have hVolZero : Y (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
      (w i * w j) • (gllDiffMatrix P i k •
        ((nonconsMatrix (U i j) (normalAvgXi metricXi i k j)).mulVec (U k j)) +
        gllDiffMatrix P j k •
        ((nonconsMatrix (U i j) (normalAvgEta metricEta i j k)).mulVec (U i k)))) = 0 := by
    rw [hYsum]; refine Finset.sum_eq_zero fun i _ => ?_
    rw [hYsum]; refine Finset.sum_eq_zero fun j _ => ?_
    rw [hYsum]; refine Finset.sum_eq_zero fun k _ => ?_
    rw [hYsmul, hYadd, hYsmul, hYsmul, nonconsMatrix_mulVec, nonconsMatrix_mulVec, hYmk, hYmk]
    simp only [mul_zero, add_zero]
  rw [hVolZero, add_zero] at hAvgY
  have hRusZero : (∑ e : QuadEdge, ∑ k : Fin (P + 1),
      (w k * JEdge e k) * Y (rusanovFlux lamStar uStar (edgeState P U e k) (nEdge e k))) = 0 := by
    have hP0 := congrArg Y ((IsPseudoEquilibrium_def w JEdge nEdge U uStar lamStar).mp hPseudo).2.1
    rw [hYsum] at hP0
    have hP1 : (∑ e : QuadEdge, Y (∑ k : Fin (P + 1),
        (w k * JEdge e k) • rusanovFlux lamStar uStar (edgeState P U e k) (nEdge e k))) =
        ∑ e : QuadEdge, ∑ k : Fin (P + 1),
          (w k * JEdge e k) * Y (rusanovFlux lamStar uStar (edgeState P U e k) (nEdge e k)) :=
      Finset.sum_congr rfl fun e _ => by
        rw [hYsum]; exact Finset.sum_congr rfl fun k _ => hYsmul _ _
    rw [← hP1, hP0, show Y 0 = 0 by simpa using hYsmul 0 0]
  have hBndY : Y (∑ e : QuadEdge, ∑ k : Fin (P + 1), (w k * JEdge e k) •
      (physFluxDot (edgeState P U e k) (nEdge e k) +
        dBndMinus (edgeState P U e k) (uPlus e k) (nEdge e k))) =
      ∑ e : QuadEdge, ∑ k : Fin (P + 1), (w k * JEdge e k) *
        Y ((physFluxDot (edgeState P U e k) (nEdge e k) +
          dHLLCMinusOfSpeeds (edgeState P U e k) (uPlus e k) (nEdge e k) (sL e k) (sR e k)) -
          rusanovFlux lamStar uStar (edgeState P U e k) (nEdge e k)) := by
    rw [hYsum]
    have h1 : (∑ e : QuadEdge, Y (∑ k : Fin (P + 1), (w k * JEdge e k) •
        (physFluxDot (edgeState P U e k) (nEdge e k) +
          dBndMinus (edgeState P U e k) (uPlus e k) (nEdge e k)))) =
        ∑ e : QuadEdge, ∑ k : Fin (P + 1), (w k * JEdge e k) *
          Y (physFluxDot (edgeState P U e k) (nEdge e k) +
            dHLLCMinusOfSpeeds (edgeState P U e k) (uPlus e k) (nEdge e k) (sL e k) (sR e k)) :=
      Finset.sum_congr rfl fun e _ => by
        rw [hYsum]; exact Finset.sum_congr rfl fun k _ => by rw [hYsmul, hdBnd e k]
    rw [h1, ← sub_zero (∑ e, ∑ k, _)]
    conv_lhs => rhs; rw [← hRusZero]
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_sub, ← hYsub]
  rw [hBndY] at hAvgY
  have hDecompU := congrArg Y (cellAverage_boundary_decomp hP w jac U)
  rw [hYadd] at hDecompU
  have hIntU : Y (∑ i : Fin (P + 1), ∑ j : Fin (P + 1),
      if 0 < i.1 ∧ i.1 < P ∧ 0 < j.1 ∧ j.1 < P then
        (w i * w j * jac i j / elementVolume w jac) • U i j else 0) =
      ∑ i : Fin (P + 1), ∑ j : Fin (P + 1),
        if 0 < i.1 ∧ i.1 < P ∧ 0 < j.1 ∧ j.1 < P then
          (w i * w j * jac i j / elementVolume w jac) * Y (U i j) else 0 := by
    rw [hYsum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [hYsum]; refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · exact hYsmul _ _
    · simpa using hYsmul 0 0
  have hEdgeU : Y (∑ e : QuadEdge, ∑ k : Fin (P + 1),
      (boundaryNodeWeight w (edgeNode P e k).1 (edgeNode P e k).2 *
        jac (edgeNode P e k).1 (edgeNode P e k).2 / elementVolume w jac) •
        edgeState P U e k) =
      ∑ e : QuadEdge, ∑ k : Fin (P + 1),
        (boundaryNodeWeight w (edgeNode P e k).1 (edgeNode P e k).2 *
          jac (edgeNode P e k).1 (edgeNode P e k).2 / elementVolume w jac) *
          Y (edgeState P U e k) := by
    rw [hYsum]; refine Finset.sum_congr rfl fun e _ => ?_
    rw [hYsum]; exact Finset.sum_congr rfl fun k _ => hYsmul _ _
  rw [hIntU, hEdgeU] at hDecompU
  have hUnextEq : Y (cellAverage w jac Unext) = Y (cellAverage w jac U) -
      (dt / elementVolume w jac) * ∑ e : QuadEdge, ∑ k : Fin (P + 1), (w k * JEdge e k) *
        Y ((physFluxDot (edgeState P U e k) (nEdge e k) +
          dHLLCMinusOfSpeeds (edgeState P U e k) (uPlus e k) (nEdge e k) (sL e k) (sR e k)) -
          rusanovFlux lamStar uStar (edgeState P U e k) (nEdge e k)) := by
    have hmul := congrArg ((dt / elementVolume w jac) * ·) hAvgY
    rw [mul_zero, mul_add] at hmul
    have hmul' : dt / elementVolume w jac * (elementVolume w jac * (1 / dt *
        (Y (cellAverage w jac Unext) - Y (cellAverage w jac U)))) =
        Y (cellAverage w jac Unext) - Y (cellAverage w jac U) := by field_simp [hdt, hVolNe]
    linarith
  rw [hUnextEq, hDecompU, add_sub_assoc]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [dgsemBoundaryUpdateStateOfSpeeds_apply]
  dsimp only
  conv_rhs => rw [hYsub, hYsmul]
  have hwb1 : boundaryNodeWeight w (edgeNode P e k).1 (edgeNode P e k).2 ≠ 0 :=
    left_ne_zero_of_mul (boundaryNodeWeight_edgeNode_pos hw hjac e k).ne'
  have hwb2 : jac (edgeNode P e k).1 (edgeNode P e k).2 ≠ 0 := (hjac _ _).ne'
  field_simp [hVolNe, hwb1, hwb2]

/-- Conservative cell-average decomposition (`main.tex:1594–1596`) for `density`, `momentum`, and
`totalEnergy` with explicit wave speeds `(sL, sR)`. -/
theorem dgsem_cellAverage_conserv_decomp_of_speeds {P d : ℕ} (hP : 1 ≤ P)
    {w : Fin (P + 1) → ℝ} {jac : Fin (P + 1) → Fin (P + 1) → ℝ}
    (hw : ∀ i : Fin (P + 1), 0 < w i) (hjac : ∀ i j : Fin (P + 1), 0 < jac i j)
    (hSBP : ∀ k l : Fin (P + 1), w k * gllDiffMatrix P k l + w l * gllDiffMatrix P l k =
      (if k = Fin.last P ∧ l = Fin.last P then 1 else 0) - (if k = 0 ∧ l = 0 then 1 else 0))
    (hVol dVolMinus dVolPlus :
      (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → Fin (d + 4) → ℝ)
    (cMinus cPlus :
      (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → Matrix (Fin (d + 4)) (Fin (d + 4)) ℝ)
    (metricXi metricEta : Fin (P + 1) → Fin (P + 1) → Fin d → ℝ)
    (JEdge : QuadEdge → Fin (P + 1) → ℝ) (nEdge : QuadEdge → Fin (P + 1) → Fin d → ℝ)
    (hLink : EdgeMetricLink metricXi metricEta JEdge nEdge)
    (hMet20 : ∀ i j : Fin (P + 1), ∑ k : Fin (P + 1),
      (gllDiffMatrix P i k • metricXi k j + gllDiffMatrix P j k • metricEta i k) = 0)
    {Ω : Set (Fin (d + 4) → ℝ)}
    (hConsVol : ConsistentFluctuations Ω hVol dVolMinus dVolPlus)
    (hStruct : StructuralMatrixCondition Ω dVolMinus dVolPlus cMinus cPlus)
    {dt : ℝ} (hdt : dt ≠ 0) (U Unext : Fin (P + 1) → Fin (P + 1) → Fin (d + 4) → ℝ)
    (uPlus : QuadEdge → Fin (P + 1) → Fin (d + 4) → ℝ)
    (hU : ∀ i j : Fin (P + 1), U i j ∈ Ω)
    (uStar : Fin (d + 4) → ℝ) (lamStar : ℝ)
    (hPseudo : IsPseudoEquilibrium w JEdge nEdge U uStar lamStar)
    (sL sR : QuadEdge → Fin (P + 1) → ℝ)
    (dBndMinus : (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → Fin (d + 4) → ℝ)
    (hdBnd : ∀ e : QuadEdge, ∀ k : Fin (P + 1),
      dBndMinus (edgeState P U e k) (uPlus e k) (nEdge e k) =
        dHLLCMinusOfSpeeds (edgeState P U e k) (uPlus e k) (nEdge e k) (sL e k) (sR e k))
    (hDisc : dgsemFullyDiscrete w jac hVol dVolMinus dVolPlus
      (fun uMinus _ n => physFluxDot uMinus n) dBndMinus metricXi metricEta JEdge nEdge
      dt U Unext uPlus) :
    let uBnd := dgsemBoundaryUpdateStateOfSpeeds w jac JEdge nEdge dt U uPlus uStar lamStar sL sR
    (density (cellAverage w jac Unext) =
      (∑ i : Fin (P + 1), ∑ j : Fin (P + 1),
        if 0 < i.1 ∧ i.1 < P ∧ 0 < j.1 ∧ j.1 < P then
          (w i * w j * jac i j / elementVolume w jac) * density (U i j) else 0) +
      ∑ e : QuadEdge, ∑ k : Fin (P + 1),
        (boundaryNodeWeight w (edgeNode P e k).1 (edgeNode P e k).2 *
          jac (edgeNode P e k).1 (edgeNode P e k).2 / elementVolume w jac) * density (uBnd e k)) ∧
    (∀ dir : Fin d, momentum (cellAverage w jac Unext) dir =
      (∑ i : Fin (P + 1), ∑ j : Fin (P + 1),
        if 0 < i.1 ∧ i.1 < P ∧ 0 < j.1 ∧ j.1 < P then
          (w i * w j * jac i j / elementVolume w jac) * momentum (U i j) dir else 0) +
      ∑ e : QuadEdge, ∑ k : Fin (P + 1),
        (boundaryNodeWeight w (edgeNode P e k).1 (edgeNode P e k).2 *
          jac (edgeNode P e k).1 (edgeNode P e k).2 / elementVolume w jac) *
          momentum (uBnd e k) dir) ∧
    (totalEnergy (cellAverage w jac Unext) =
      (∑ i : Fin (P + 1), ∑ j : Fin (P + 1),
        if 0 < i.1 ∧ i.1 < P ∧ 0 < j.1 ∧ j.1 < P then
          (w i * w j * jac i j / elementVolume w jac) * totalEnergy (U i j) else 0) +
      ∑ e : QuadEdge, ∑ k : Fin (P + 1),
        (boundaryNodeWeight w (edgeNode P e k).1 (edgeNode P e k).2 *
          jac (edgeNode P e k).1 (edgeNode P e k).2 / elementVolume w jac) *
          totalEnergy (uBnd e k)) := by
  dsimp only
  refine ⟨dgsem_cellAverage_linear_decomp hP hw hjac hSBP hVol dVolMinus dVolPlus cMinus cPlus
      metricXi metricEta JEdge nEdge hLink hMet20 hConsVol hStruct hdt U Unext uPlus hU uStar
      lamStar hPseudo sL sR dBndMinus hdBnd hDisc density density_add density_smul
      (fun a b => by simp),
    fun dir => dgsem_cellAverage_linear_decomp hP hw hjac hSBP hVol dVolMinus dVolPlus cMinus cPlus
      metricXi metricEta JEdge nEdge hLink hMet20 hConsVol hStruct hdt U Unext uPlus hU uStar
      lamStar hPseudo sL sR dBndMinus hdBnd hDisc (fun u => momentum u dir)
      (fun u v => momentum_add u v dir) (fun c u => momentum_smul c u dir)
      (fun a b => by simp),
    dgsem_cellAverage_linear_decomp hP hw hjac hSBP hVol dVolMinus dVolPlus cMinus cPlus
      metricXi metricEta JEdge nEdge hLink hMet20 hConsVol hStruct hdt U Unext uPlus hU uStar
      lamStar hPseudo sL sR dBndMinus hdBnd hDisc totalEnergy totalEnergy_add totalEnergy_smul
      (fun a b => by simp)⟩

/-- Conservative cell-average decomposition (`main.tex:1594–1596`) for `density`, `momentum`, and
`totalEnergy` using the Section 5.4.4 wave speed estimates `hllcWaveSpeedLeft` and
`hllcWaveSpeedRight`. -/
theorem dgsem_cellAverage_conserv_decomp {P d : ℕ} (hP : 1 ≤ P)
    {w : Fin (P + 1) → ℝ} {jac : Fin (P + 1) → Fin (P + 1) → ℝ}
    (hw : ∀ i : Fin (P + 1), 0 < w i) (hjac : ∀ i j : Fin (P + 1), 0 < jac i j)
    (hSBP : ∀ k l : Fin (P + 1), w k * gllDiffMatrix P k l + w l * gllDiffMatrix P l k =
      (if k = Fin.last P ∧ l = Fin.last P then 1 else 0) - (if k = 0 ∧ l = 0 then 1 else 0))
    (hVol dVolMinus dVolPlus :
      (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → Fin (d + 4) → ℝ)
    (cMinus cPlus :
      (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → Matrix (Fin (d + 4)) (Fin (d + 4)) ℝ)
    (metricXi metricEta : Fin (P + 1) → Fin (P + 1) → Fin d → ℝ)
    (JEdge : QuadEdge → Fin (P + 1) → ℝ) (nEdge : QuadEdge → Fin (P + 1) → Fin d → ℝ)
    (hLink : EdgeMetricLink metricXi metricEta JEdge nEdge)
    (hMet20 : ∀ i j : Fin (P + 1), ∑ k : Fin (P + 1),
      (gllDiffMatrix P i k • metricXi k j + gllDiffMatrix P j k • metricEta i k) = 0)
    {Ω : Set (Fin (d + 4) → ℝ)}
    (hConsVol : ConsistentFluctuations Ω hVol dVolMinus dVolPlus)
    (hStruct : StructuralMatrixCondition Ω dVolMinus dVolPlus cMinus cPlus)
    {dt : ℝ} (hdt : dt ≠ 0) (U Unext : Fin (P + 1) → Fin (P + 1) → Fin (d + 4) → ℝ)
    (uPlus : QuadEdge → Fin (P + 1) → Fin (d + 4) → ℝ)
    (hU : ∀ i j : Fin (P + 1), U i j ∈ Ω)
    (uStar : Fin (d + 4) → ℝ) (lamStar : ℝ)
    (hPseudo : IsPseudoEquilibrium w JEdge nEdge U uStar lamStar)
    (hDisc : dgsemFullyDiscrete w jac hVol dVolMinus dVolPlus
      (fun uMinus _ n => physFluxDot uMinus n) dHLLCMinus metricXi metricEta JEdge nEdge
      dt U Unext uPlus) :
    let uBnd := dgsemBoundaryUpdateState w jac JEdge nEdge dt U uPlus uStar lamStar
    (density (cellAverage w jac Unext) =
      (∑ i : Fin (P + 1), ∑ j : Fin (P + 1),
        if 0 < i.1 ∧ i.1 < P ∧ 0 < j.1 ∧ j.1 < P then
          (w i * w j * jac i j / elementVolume w jac) * density (U i j) else 0) +
      ∑ e : QuadEdge, ∑ k : Fin (P + 1),
        (boundaryNodeWeight w (edgeNode P e k).1 (edgeNode P e k).2 *
          jac (edgeNode P e k).1 (edgeNode P e k).2 / elementVolume w jac) * density (uBnd e k)) ∧
    (∀ dir : Fin d, momentum (cellAverage w jac Unext) dir =
      (∑ i : Fin (P + 1), ∑ j : Fin (P + 1),
        if 0 < i.1 ∧ i.1 < P ∧ 0 < j.1 ∧ j.1 < P then
          (w i * w j * jac i j / elementVolume w jac) * momentum (U i j) dir else 0) +
      ∑ e : QuadEdge, ∑ k : Fin (P + 1),
        (boundaryNodeWeight w (edgeNode P e k).1 (edgeNode P e k).2 *
          jac (edgeNode P e k).1 (edgeNode P e k).2 / elementVolume w jac) *
          momentum (uBnd e k) dir) ∧
    (totalEnergy (cellAverage w jac Unext) =
      (∑ i : Fin (P + 1), ∑ j : Fin (P + 1),
        if 0 < i.1 ∧ i.1 < P ∧ 0 < j.1 ∧ j.1 < P then
          (w i * w j * jac i j / elementVolume w jac) * totalEnergy (U i j) else 0) +
      ∑ e : QuadEdge, ∑ k : Fin (P + 1),
        (boundaryNodeWeight w (edgeNode P e k).1 (edgeNode P e k).2 *
          jac (edgeNode P e k).1 (edgeNode P e k).2 / elementVolume w jac) *
          totalEnergy (uBnd e k)) :=
  dgsem_cellAverage_conserv_decomp_of_speeds hP hw hjac hSBP hVol dVolMinus dVolPlus cMinus cPlus
    metricXi metricEta JEdge nEdge hLink hMet20 hConsVol hStruct hdt U Unext uPlus hU uStar
    lamStar hPseudo _ _ dHLLCMinus (fun _ _ => dHLLCMinus_def _ _ _) hDisc

private lemma rusanovFlux_second_eq_sub_rusanovMidState {d : ℕ} {lam : ℝ} (hlam : lam ≠ 0)
    (uStar uMinus : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    rusanovFlux lam uStar uMinus n =
      physFluxDot uMinus n + lam • (rusanovMidState lam uStar uMinus n - uMinus) := by
  ext c
  simp only [rusanovFlux_def, rusanovMidState_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]
  field_simp [hlam]; ring

private lemma half_sub_dHLLCMinus_comb {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ)
    {lam sL sR : ℝ} (hlam : 0 ≤ lam) (hρL : density uL ≠ 0) (hρR : density uR ≠ 0)
    (hsLs : sL < hllcStarSpeed uL uR n sL sR) (hssR : hllcStarSpeed uL uR n sL sR < sR)
    (hqL : hllcMassFluxLeft uL n sL ≠ 0) (hqR : hllcMassFluxRight uR n sR ≠ 0)
    (hqSum : hllcMassFluxLeft uL n sL + hllcMassFluxRight uR n sR ≠ 0)
    (hcfl : lam * |sL| ≤ 1 / 2) :
    ∃ b₁ b₂ b₃ b₄ : ℝ, 0 ≤ b₁ ∧ 0 ≤ b₂ ∧ 0 ≤ b₃ ∧ 0 ≤ b₄ ∧ b₁ + b₂ + b₃ + b₄ = 1 / 2 ∧
      (1 / 2 : ℝ) • uL - lam • dHLLCMinusOfSpeeds uL uR n sL sR =
        b₁ • uL + b₂ • hllcStarStateLeft uL uR n sL sR +
          b₃ • hllcStarStateRight uL uR n sL sR + b₄ • uR := by
  set sStar := hllcStarSpeed uL uR n sL sR
  have hcons := hllc_global_consistency_of_speeds uL uR n hρL hρR hsLs.ne' hssR.ne' hqL hqR hqSum
  dsimp only at hcons
  have hb₁ : 0 ≤ 1 / 2 + lam * min sL 0 := by
    linarith [mul_le_mul_of_nonneg_left
      (le_min (neg_abs_le sL) (neg_nonpos.mpr (abs_nonneg sL))) hlam]
  refine ⟨1 / 2 + lam * min sL 0, lam * (min sStar 0 - min sL 0),
    lam * (min sR 0 - min sStar 0), -(lam * min sR 0),
    hb₁, mul_nonneg hlam (sub_nonneg.mpr (min_le_min_right 0 hsLs.le)),
    mul_nonneg hlam (sub_nonneg.mpr (min_le_min_right 0 hssR.le)),
    neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hlam (min_le_right _ _)), by ring, ?_⟩
  rw [dHLLCMinusOfSpeeds_def]; dsimp only; rw [hllcFluxStarRight_def]
  split_ifs with h1 h2 h3
  · rw [min_eq_right h1.le, min_eq_right (lt_trans h1 hsLs).le,
      min_eq_right (lt_trans (lt_trans h1 hsLs) hssR).le]
    ext j; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]; ring
  · push Not at h1
    rw [min_eq_left h1, min_eq_right h2.le, min_eq_right (lt_trans h2 hssR).le]
    ext j; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  · push Not at h1 h2; rw [min_eq_left h1, min_eq_left h2, min_eq_right h3.le]
    ext j; have hj := congrFun hcons j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hj ⊢
    linear_combination -lam * hj
  · push Not at h1 h2 h3; rw [min_eq_left h1, min_eq_left h2, min_eq_left h3]
    ext j; have hj := congrFun hcons j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hj ⊢
    linear_combination -lam * hj

/-- Five-state convex combination representation of `dgsemBoundaryUpdateStateOfSpeeds`
(`main.tex:1594`) under CFL condition (67a) (`dgsemCFL_AOfSpeeds`). -/
theorem dgsemBoundaryUpdateStateOfSpeeds_eq_convexComb {P d : ℕ}
    {w : Fin (P + 1) → ℝ} {jac : Fin (P + 1) → Fin (P + 1) → ℝ}
    (hw : ∀ i : Fin (P + 1), 0 < w i) (hjac : ∀ i j : Fin (P + 1), 0 < jac i j)
    (JEdge : QuadEdge → Fin (P + 1) → ℝ) (nEdge : QuadEdge → Fin (P + 1) → Fin d → ℝ)
    (hJEdge : ∀ e : QuadEdge, ∀ k : Fin (P + 1), 0 ≤ JEdge e k)
    {dt : ℝ} (hdt : 0 ≤ dt) (U : Fin (P + 1) → Fin (P + 1) → Fin (d + 4) → ℝ)
    (uPlus : QuadEdge → Fin (P + 1) → Fin (d + 4) → ℝ)
    (wJacPlus : QuadEdge → Fin (P + 1) → ℝ)
    (hwJacPlus : ∀ e : QuadEdge, ∀ k : Fin (P + 1), 0 < wJacPlus e k)
    (uStar : Fin (d + 4) → ℝ) {lamStar : ℝ} (hlamStar : 0 < lamStar)
    (lamStarPlus : QuadEdge → ℝ) (sL sR : QuadEdge → Fin (P + 1) → ℝ)
    (hcfl : dgsemCFL_AOfSpeeds w jac JEdge nEdge U uPlus wJacPlus lamStar lamStarPlus sL sR dt)
    (e : QuadEdge) (k : Fin (P + 1))
    (hρM : density (edgeState P U e k) ≠ 0) (hρP : density (uPlus e k) ≠ 0)
    (hsLs : sL e k < hllcStarSpeed (edgeState P U e k) (uPlus e k) (nEdge e k) (sL e k) (sR e k))
    (hssR : hllcStarSpeed (edgeState P U e k) (uPlus e k) (nEdge e k) (sL e k) (sR e k) < sR e k)
    (hqL : hllcMassFluxLeft (edgeState P U e k) (nEdge e k) (sL e k) ≠ 0)
    (hqR : hllcMassFluxRight (uPlus e k) (nEdge e k) (sR e k) ≠ 0)
    (hqSum : hllcMassFluxLeft (edgeState P U e k) (nEdge e k) (sL e k) +
      hllcMassFluxRight (uPlus e k) (nEdge e k) (sR e k) ≠ 0) :
    let uMinus := edgeState P U e k
    let uStarL := hllcStarStateLeft uMinus (uPlus e k) (nEdge e k) (sL e k) (sR e k)
    let uStarR := hllcStarStateRight uMinus (uPlus e k) (nEdge e k) (sL e k) (sR e k)
    let uMid := rusanovMidState lamStar uStar uMinus (nEdge e k)
    ∃ α₁ α₂ α₃ α₄ α₅ : ℝ,
      0 ≤ α₁ ∧ 0 ≤ α₂ ∧ 0 ≤ α₃ ∧ 0 ≤ α₄ ∧ 0 ≤ α₅ ∧
      α₁ + α₂ + α₃ + α₄ + α₅ = 1 ∧
      dgsemBoundaryUpdateStateOfSpeeds w jac JEdge nEdge dt U uPlus uStar lamStar sL sR e k =
        α₁ • uMinus + α₂ • uStarL + α₃ • uStarR + α₄ • uPlus e k + α₅ • uMid := by
  dsimp only
  set ij := edgeNode P e k
  set uMinus := edgeState P U e k
  set wj := boundaryNodeWeight w ij.1 ij.2 * jac ij.1 ij.2
  have hwj : 0 < wj := boundaryNodeWeight_edgeNode_pos hw hjac e k
  set lam := dt * w k * JEdge e k / wj
  have hlam : 0 ≤ lam :=
    div_nonneg (mul_nonneg (mul_nonneg hdt (hw k).le) (hJEdge e k)) hwj.le
  set wJacMin := min wj (wJacPlus e k)
  have hwJacMinPos : 0 < wJacMin := lt_min hwj (hwJacPlus e k)
  have hlam_le : lam ≤ dt * (w k * JEdge e k / wJacMin) := by
    dsimp only [lam]
    rw [mul_assoc dt, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (mul_nonneg (hw k).le (hJEdge e k)) hwJacMinPos (min_le_left _ _))
      hdt
  set lamMax := max (max |sL e k| |sR e k|) (max lamStar (lamStarPlus e))
  have hsL_le : |sL e k| ≤ lamMax := le_trans (le_max_left _ _) (le_max_left _ _)
  have hlamStar_le : lamStar ≤ lamMax := le_trans (le_max_left _ _) (le_max_right _ _)
  have hlamMax_nn : 0 ≤ lamMax := le_trans (abs_nonneg _) hsL_le
  have hcfl_ek := hcfl e k
  dsimp only at hcfl_ek
  have hcfl_sL : lam * |sL e k| ≤ 1 / 2 := by
    calc lam * |sL e k| ≤ (dt * (w k * JEdge e k / wJacMin)) * lamMax :=
          mul_le_mul hlam_le hsL_le (abs_nonneg _) (mul_nonneg hdt (div_nonneg
            (mul_nonneg (hw k).le (hJEdge e k)) hwJacMinPos.le))
      _ ≤ 1 / 2 := hcfl_ek
  have hcfl_star : lam * lamStar ≤ 1 / 2 := by
    calc lam * lamStar ≤ (dt * (w k * JEdge e k / wJacMin)) * lamMax :=
          mul_le_mul hlam_le hlamStar_le hlamStar.le (mul_nonneg hdt (div_nonneg
            (mul_nonneg (hw k).le (hJEdge e k)) hwJacMinPos.le))
      _ ≤ 1 / 2 := hcfl_ek
  obtain ⟨b₁, b₂, b₃, b₄, hb₁, hb₂, hb₃, hb₄, hbSum, hbEq⟩ :=
    half_sub_dHLLCMinus_comb uMinus (uPlus e k) (nEdge e k) hlam hρM hρP hsLs hssR hqL hqR hqSum
      hcfl_sL
  refine ⟨b₁ + (1 / 2 - lam * lamStar), b₂, b₃, b₄, lam * lamStar,
    add_nonneg hb₁ (sub_nonneg.mpr hcfl_star), hb₂, hb₃, hb₄,
    mul_nonneg hlam hlamStar.le, by linarith, ?_⟩
  rw [dgsemBoundaryUpdateStateOfSpeeds_apply]
  dsimp only
  change uMinus - lam • ((physFluxDot uMinus (nEdge e k) +
      dHLLCMinusOfSpeeds uMinus (uPlus e k) (nEdge e k) (sL e k) (sR e k)) -
    rusanovFlux lamStar uStar uMinus (nEdge e k)) = _
  rw [rusanovFlux_second_eq_sub_rusanovMidState hlamStar.ne' uStar uMinus (nEdge e k)]
  ext c
  have hcB := congrFun hbEq c
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hcB ⊢
  linear_combination hcB

/-- Five-state convex combination representation of `dgsemBoundaryUpdateState` (`main.tex:1594`)
on admissible states under CFL condition (67a) (`dgsemCFL_A`). -/
theorem dgsemBoundaryUpdateState_eq_convexComb {P d : ℕ}
    {w : Fin (P + 1) → ℝ} {jac : Fin (P + 1) → Fin (P + 1) → ℝ}
    (hw : ∀ i : Fin (P + 1), 0 < w i) (hjac : ∀ i j : Fin (P + 1), 0 < jac i j)
    (JEdge : QuadEdge → Fin (P + 1) → ℝ) (nEdge : QuadEdge → Fin (P + 1) → Fin d → ℝ)
    (hJEdge : ∀ e : QuadEdge, ∀ k : Fin (P + 1), 0 ≤ JEdge e k)
    {dt : ℝ} (hdt : 0 ≤ dt) (U : Fin (P + 1) → Fin (P + 1) → Fin (d + 4) → ℝ)
    (uPlus : QuadEdge → Fin (P + 1) → Fin (d + 4) → ℝ)
    (wJacPlus : QuadEdge → Fin (P + 1) → ℝ)
    (hwJacPlus : ∀ e : QuadEdge, ∀ k : Fin (P + 1), 0 < wJacPlus e k)
    (uStar : Fin (d + 4) → ℝ) {lamStar : ℝ} (hlamStar : 0 < lamStar)
    (lamStarPlus : QuadEdge → ℝ)
    (hcfl : dgsemCFL_A w jac JEdge nEdge U uPlus wJacPlus lamStar lamStarPlus dt)
    (e : QuadEdge) (k : Fin (P + 1))
    (huM : Admissible (edgeState P U e k)) (huP : Admissible (uPlus e k)) :
    let uMinus := edgeState P U e k
    let sL := hllcWaveSpeedLeft uMinus (uPlus e k) (nEdge e k)
    let sR := hllcWaveSpeedRight uMinus (uPlus e k) (nEdge e k)
    let uStarL := hllcStarStateLeft uMinus (uPlus e k) (nEdge e k) sL sR
    let uStarR := hllcStarStateRight uMinus (uPlus e k) (nEdge e k) sL sR
    let uMid := rusanovMidState lamStar uStar uMinus (nEdge e k)
    ∃ α₁ α₂ α₃ α₄ α₅ : ℝ,
      0 ≤ α₁ ∧ 0 ≤ α₂ ∧ 0 ≤ α₃ ∧ 0 ≤ α₄ ∧ 0 ≤ α₅ ∧
      α₁ + α₂ + α₃ + α₄ + α₅ = 1 ∧
      dgsemBoundaryUpdateState w jac JEdge nEdge dt U uPlus uStar lamStar e k =
        α₁ • uMinus + α₂ • uStarL + α₃ • uStarR + α₄ • uPlus e k + α₅ • uMid := by
  dsimp only
  have hint := hllcStarSpeed_interlacing huM huP (nEdge e k)
  have hqL := hllcMassFluxLeft_pos huM huP (nEdge e k)
  have hqR := hllcMassFluxRight_pos huM huP (nEdge e k)
  exact dgsemBoundaryUpdateStateOfSpeeds_eq_convexComb hw hjac JEdge nEdge hJEdge hdt U uPlus
    wJacPlus hwJacPlus uStar hlamStar lamStarPlus _ _
    ((dgsemCFL_A_eq_ofSpeeds w jac JEdge nEdge U uPlus wJacPlus lamStar lamStarPlus dt) ▸ hcfl)
    e k huM.density_ne_zero huP.density_ne_zero hint.1 hint.2
    hqL.ne' hqR.ne' (add_pos hqL hqR).ne'

private lemma eosUpdate_weighted_sum {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ)
    (metricXi metricEta : Fin (P + 1) → Fin (P + 1) → Fin d → ℝ)
    (JEdge : QuadEdge → Fin (P + 1) → ℝ)
    (hMet20 : ∀ i j : Fin (P + 1), ∑ k : Fin (P + 1),
      (gllDiffMatrix P i k • metricXi k j + gllDiffMatrix P j k • metricEta i k) = 0)
    (U : Fin (P + 1) → Fin (P + 1) → Fin (d + 4) → ℝ) (bndS : QuadEdge → Fin (P + 1) → ℝ)
    (dt : ℝ) (f : Fin (P + 1) → Fin (P + 1) → ℝ) (g : QuadEdge → Fin (P + 1) → ℝ) :
    (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), (w i * w j * jac i j - dt * ∑ k : Fin (P + 1),
        w k * (w j * gllDiffMatrix P k i * (velocity (U k j) ⬝ᵥ normalAvgXi metricXi i k j) +
          w i * gllDiffMatrix P k j * (velocity (U i k) ⬝ᵥ normalAvgEta metricEta i j k) -
          ∑ e : QuadEdge, phiEdge P e i j k * JEdge e k * bndS e k)) * f i j) +
      (∑ e : QuadEdge, ∑ k : Fin (P + 1), -(dt * (w k * JEdge e k * bndS e k)) * g e k) =
    (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), (w i * w j * jac i j) * f i j) -
      dt * ((∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
        (w i * w j * gllDiffMatrix P i k *
            (velocity (U i j) ⬝ᵥ normalAvgXi metricXi i k j) * (f k j - f i j) +
          w i * w j * gllDiffMatrix P j k *
            (velocity (U i j) ⬝ᵥ normalAvgEta metricEta i j k) * (f i k - f i j))) +
        ∑ e : QuadEdge, ∑ k : Fin (P + 1),
          (w k * JEdge e k * bndS e k) * (g e k - f (edgeNode P e k).1 (edgeNode P e k).2)) := by
  have hMet33 := eq_metId4nor metricXi metricEta hMet20
  let xiT : Fin (P + 1) → Fin (P + 1) → Fin (P + 1) → ℝ := fun i j k =>
    w i * w j * gllDiffMatrix P i k * (velocity (U i j) ⬝ᵥ normalAvgXi metricXi i k j)
  let etaT : Fin (P + 1) → Fin (P + 1) → Fin (P + 1) → ℝ := fun i j k =>
    w i * w j * gllDiffMatrix P j k * (velocity (U i j) ⬝ᵥ normalAvgEta metricEta i j k)
  let bW : QuadEdge → Fin (P + 1) → ℝ := fun e k => w k * JEdge e k * bndS e k
  have hXiSwap : (∑ i, ∑ j, ∑ k, xiT k j i * f i j) = ∑ i, ∑ j, ∑ k, xiT i j k * f k j := by
    rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_; rw [Finset.sum_comm]
  have hEtaSwap : (∑ i, ∑ j, ∑ k, etaT i k j * f i j) = ∑ i, ∑ j, ∑ k, etaT i j k * f i k := by
    refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.sum_comm]
  have hDiagZero : (∑ i, ∑ j, ∑ k, xiT i j k * f i j) +
      (∑ i, ∑ j, ∑ k, etaT i j k * f i j) = 0 := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    have hF : ∀ k, xiT i j k * f i j + etaT i j k * f i j = (w i * w j * f i j) *
        (velocity (U i j) ⬝ᵥ (gllDiffMatrix P i k • normalAvgXi metricXi i k j +
          gllDiffMatrix P j k • normalAvgEta metricEta i j k)) := fun k => by
      dsimp only [xiT, etaT]; rw [dotProduct_add, dotProduct_smul, dotProduct_smul,
        smul_eq_mul, smul_eq_mul]; ring
    simp_rw [hF, ← Finset.mul_sum, ← dotProduct_sum, hMet33 i j, dotProduct_zero, mul_zero]
  have hPhi : (∑ i, ∑ j, ∑ k, (∑ e, phiEdge P e i j k * bW e k) * f i j) =
      ∑ e, ∑ k, bW e k * f (edgeNode P e k).1 (edgeNode P e k).2 := by
    simp_rw [Finset.sum_mul]
    rw [← sum_phiEdge (fun e k => bW e k * f (edgeNode P e k).1 (edgeNode P e k).2)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun k _ => ?_
    by_cases h : edgeNode P e k = (i, j)
    · have hp : phiEdge P e i j k = 1 := by simp [phiEdge_apply, h]
      rw [hp, one_mul, one_mul, h]
    · have hp : phiEdge P e i j k = 0 := by simp [phiEdge_apply, h]
      rw [hp, zero_mul, zero_mul, zero_mul]
  have hLhs : (∑ i, ∑ j, (w i * w j * jac i j - dt * ∑ k,
        w k * (w j * gllDiffMatrix P k i * (velocity (U k j) ⬝ᵥ normalAvgXi metricXi i k j) +
          w i * gllDiffMatrix P k j * (velocity (U i k) ⬝ᵥ normalAvgEta metricEta i j k) -
          ∑ e, phiEdge P e i j k * JEdge e k * bndS e k)) * f i j) =
      (∑ i, ∑ j, (w i * w j * jac i j) * f i j) -
        dt * ((∑ i, ∑ j, ∑ k, xiT k j i * f i j) + (∑ i, ∑ j, ∑ k, etaT i k j * f i j) -
          ∑ i, ∑ j, ∑ k, (∑ e, phiEdge P e i j k * bW e k) * f i j) := by
    have hIJ : ∀ i j, (w i * w j * jac i j - dt * ∑ k,
          w k * (w j * gllDiffMatrix P k i * (velocity (U k j) ⬝ᵥ normalAvgXi metricXi i k j) +
            w i * gllDiffMatrix P k j * (velocity (U i k) ⬝ᵥ normalAvgEta metricEta i j k) -
            ∑ e, phiEdge P e i j k * JEdge e k * bndS e k)) * f i j =
        (w i * w j * jac i j) * f i j -
          (dt * (∑ k, xiT k j i * f i j) + dt * (∑ k, etaT i k j * f i j) -
            dt * (∑ k, (∑ e, phiEdge P e i j k * bW e k) * f i j)) := fun i j => by
      rw [sub_mul]; conv_lhs => rhs; rw [mul_assoc, Finset.sum_mul]
      have hK : ∀ k, w k * (w j * gllDiffMatrix P k i *
            (velocity (U k j) ⬝ᵥ normalAvgXi metricXi i k j) +
            w i * gllDiffMatrix P k j * (velocity (U i k) ⬝ᵥ normalAvgEta metricEta i j k) -
            ∑ e, phiEdge P e i j k * JEdge e k * bndS e k) * f i j =
          xiT k j i * f i j + etaT i k j * f i j -
            (∑ e, phiEdge P e i j k * bW e k) * f i j := fun k => by
        dsimp only [xiT, etaT, bW]
        rw [mul_sub, Finset.mul_sum, sub_mul, mul_add, add_mul,
          normalAvgXi_swap, normalAvgEta_swap]
        congr 1; · ring
        · congr 1; refine Finset.sum_congr rfl fun e _ => by ring
      simp_rw [hK, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_sub, mul_add]
    simp_rw [hIJ, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  have hBnd : (∑ e, ∑ k, -(dt * bW e k) * g e k) = -(dt * ∑ e, ∑ k, bW e k * g e k) := by
    simp_rw [show ∀ e k, -(dt * bW e k) * g e k = -(dt * (bW e k * g e k)) from fun _ _ => by ring,
      Finset.sum_neg_distrib, ← Finset.mul_sum]
  have hRhs : (∑ i, ∑ j, ∑ k, (xiT i j k * (f k j - f i j) + etaT i j k * (f i k - f i j))) +
      ∑ e, ∑ k, bW e k * (g e k - f (edgeNode P e k).1 (edgeNode P e k).2) =
      ((∑ i, ∑ j, ∑ k, xiT i j k * f k j) - (∑ i, ∑ j, ∑ k, xiT i j k * f i j)) +
      ((∑ i, ∑ j, ∑ k, etaT i j k * f i k) - (∑ i, ∑ j, ∑ k, etaT i j k * f i j)) +
      ((∑ e, ∑ k, bW e k * g e k) -
        (∑ e, ∑ k, bW e k * f (edgeNode P e k).1 (edgeNode P e k).2)) := by
    simp_rw [mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  dsimp only [bW] at hLhs hBnd hRhs
  rw [hLhs, hBnd, hRhs, hXiSwap, hEtaSwap, hPhi]; linear_combination -dt * hDiagZero

private lemma eosUpdate_eval_linear_general {P d : ℕ}
    {w : Fin (P + 1) → ℝ} {jac : Fin (P + 1) → Fin (P + 1) → ℝ}
    (hw : ∀ i : Fin (P + 1), 0 < w i) (hjac : ∀ i j : Fin (P + 1), 0 < jac i j)
    (metricXi metricEta : Fin (P + 1) → Fin (P + 1) → Fin d → ℝ)
    (JEdge : QuadEdge → Fin (P + 1) → ℝ) (nEdge : QuadEdge → Fin (P + 1) → Fin d → ℝ)
    (hMet20 : ∀ i j : Fin (P + 1), ∑ k : Fin (P + 1),
      (gllDiffMatrix P i k • metricXi k j + gllDiffMatrix P j k • metricEta i k) = 0)
    (hVol dVolMinus dVolPlus hBnd dBndMinus :
      (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → Fin (d + 4) → ℝ)
    {dt : ℝ} (hdt : 0 < dt) (U Unext : Fin (P + 1) → Fin (P + 1) → Fin (d + 4) → ℝ)
    (uPlus : QuadEdge → Fin (P + 1) → Fin (d + 4) → ℝ)
    (sL sR : QuadEdge → Fin (P + 1) → ℝ)
    (hDisc : dgsemFullyDiscrete w jac hVol dVolMinus dVolPlus hBnd dBndMinus
      metricXi metricEta JEdge nEdge dt U Unext uPlus)
    (Y : (Fin (d + 4) → ℝ) → ℝ) (hYadd : ∀ u v, Y (u + v) = Y u + Y v)
    (hYsmul : ∀ c u, Y (c • u) = c * Y u)
    (hYvol : ∀ i j k : Fin (P + 1),
      Y (fluctTildeRed hVol dVolMinus dVolPlus (U i j) (U k j) (normalAvgXi metricXi i k j)) =
        (velocity (U i j) ⬝ᵥ normalAvgXi metricXi i k j) * (Y (U k j) - Y (U i j)) ∧
      Y (fluctTildeRed hVol dVolMinus dVolPlus (U i j) (U i k) (normalAvgEta metricEta i j k)) =
        (velocity (U i j) ⬝ᵥ normalAvgEta metricEta i j k) * (Y (U i k) - Y (U i j)))
    (hYbnd : ∀ e : QuadEdge, ∀ k : Fin (P + 1),
      Y (fluctMinus hBnd dBndMinus (edgeState P U e k) (uPlus e k) (nEdge e k)) =
        min (hllcStarSpeed (edgeState P U e k) (uPlus e k) (nEdge e k) (sL e k) (sR e k)) 0 *
          (Y (uPlus e k) - Y (edgeState P U e k))) :
    let bndS := fun e k =>
      min (hllcStarSpeed (edgeState P U e k) (uPlus e k) (nEdge e k) (sL e k) (sR e k)) 0
    let α := fun i j : Fin (P + 1) => (w i * w j * jac i j - dt * ∑ k : Fin (P + 1),
      w k * (w j * gllDiffMatrix P k i * (velocity (U k j) ⬝ᵥ normalAvgXi metricXi i k j) +
        w i * gllDiffMatrix P k j * (velocity (U i k) ⬝ᵥ normalAvgEta metricEta i j k) -
        ∑ e : QuadEdge, phiEdge P e i j k * JEdge e k * bndS e k)) / elementVolume w jac
    let β := fun (e : QuadEdge) (k : Fin (P + 1)) =>
      -(dt * (w k * JEdge e k * bndS e k)) / elementVolume w jac
    Y (cellAverage w jac Unext) =
      (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), α i j * Y (U i j)) +
      (∑ e : QuadEdge, ∑ k : Fin (P + 1), β e k * Y (uPlus e k)) := by
  dsimp only
  have hVolNe : elementVolume w jac ≠ 0 := (elementVolume_pos hw hjac).ne'
  have hMet33 := eq_metId4nor metricXi metricEta hMet20
  have hYsub : ∀ u v, Y (u - v) = Y u - Y v := fun u v => by
    have h := hYadd (u - v) v; rw [sub_add_cancel] at h; linarith
  have hYsum : ∀ {ι : Type} (s : Finset ι) (f : ι → Fin (d + 4) → ℝ),
      Y (∑ x ∈ s, f x) = ∑ x ∈ s, Y (f x) := fun s f => by
    induction s using Finset.cons_induction with
    | empty => simpa using hYsmul 0 0
    | cons a s _ ih => rw [Finset.sum_cons, hYadd, ih, Finset.sum_cons]
  let bndS : QuadEdge → Fin (P + 1) → ℝ := fun e k =>
    min (hllcStarSpeed (edgeState P U e k) (uPlus e k) (nEdge e k) (sL e k) (sR e k)) 0
  have hW := eosUpdate_weighted_sum w jac metricXi metricEta JEdge hMet20 U bndS dt
    (fun i j => Y (U i j)) (fun e k => Y (uPlus e k))
  have hRes : (∑ i, ∑ j, Y (dgsemSpatialResidual w hVol dVolMinus dVolPlus hBnd dBndMinus
        metricXi metricEta JEdge nEdge U uPlus i j)) =
      (∑ i, ∑ j, ∑ k,
        (w i * w j * gllDiffMatrix P i k *
            (velocity (U i j) ⬝ᵥ normalAvgXi metricXi i k j) * (Y (U k j) - Y (U i j)) +
          w i * w j * gllDiffMatrix P j k *
            (velocity (U i j) ⬝ᵥ normalAvgEta metricEta i j k) * (Y (U i k) - Y (U i j)))) +
      ∑ e, ∑ k, (w k * JEdge e k * bndS e k) * (Y (uPlus e k) - Y (edgeState P U e k)) := by
    have hNode : ∀ i j, Y (dgsemSpatialResidual w hVol dVolMinus dVolPlus hBnd dBndMinus
          metricXi metricEta JEdge nEdge U uPlus i j) =
        (∑ k, (w i * w j * gllDiffMatrix P i k *
            (velocity (U i j) ⬝ᵥ normalAvgXi metricXi i k j) * (Y (U k j) - Y (U i j)) +
          w i * w j * gllDiffMatrix P j k *
            (velocity (U i j) ⬝ᵥ normalAvgEta metricEta i j k) * (Y (U i k) - Y (U i j)))) +
        ∑ e, ∑ k, (phiEdge P e i j k * w k * JEdge e k) *
          Y (fluctMinus hBnd dBndMinus (U i j) (uPlus e k) (nEdge e k)) := fun i j => by
      rw [dgsemSpatialResidual_def, hYadd, hYsmul,
        dgsemVolumeFluctSum_eq_reduced hVol dVolMinus dVolPlus U
          (normalAvgXi metricXi) (normalAvgEta metricEta) hMet33 i j,
        dgsemVolumeFluctSumRed_def]
      congr 1
      · rw [hYsum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
        rw [hYadd, hYsmul, hYsmul, (hYvol i j k).1, (hYvol i j k).2]; ring
      · rw [hYsum]; refine Finset.sum_congr rfl fun e _ => ?_
        rw [hYsum]; exact Finset.sum_congr rfl fun k _ => hYsmul _ _
    simp_rw [hNode, Finset.sum_add_distrib]
    congr 1
    have hCongr : (∑ i, ∑ j, ∑ e, ∑ k, phiEdge P e i j k * w k * JEdge e k *
          Y (fluctMinus hBnd dBndMinus (U i j) (uPlus e k) (nEdge e k))) =
        ∑ i, ∑ j, ∑ e, ∑ k, phiEdge P e i j k *
          ((w k * JEdge e k * bndS e k) * (Y (uPlus e k) - Y (edgeState P U e k))) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun k _ => ?_
      by_cases h : edgeNode P e k = (i, j)
      · have hp : phiEdge P e i j k = 1 := by simp [phiEdge_apply, h]
        have hUeq : U i j = edgeState P U e k := by
          rw [edgeState_apply, congrArg Prod.fst h, congrArg Prod.snd h]
        rw [hp, hUeq, hYbnd e k]; dsimp only [bndS]; ring
      · have hp : phiEdge P e i j k = 0 := by simp [phiEdge_apply, h]
        rw [hp]; ring
    rw [hCongr, sum_phiEdge]
  have hStep : (∑ i, ∑ j, (w i * w j * jac i j) * Y (U i j)) -
        dt * ((∑ i, ∑ j, ∑ k,
          (w i * w j * gllDiffMatrix P i k *
              (velocity (U i j) ⬝ᵥ normalAvgXi metricXi i k j) * (Y (U k j) - Y (U i j)) +
            w i * w j * gllDiffMatrix P j k *
              (velocity (U i j) ⬝ᵥ normalAvgEta metricEta i j k) * (Y (U i k) - Y (U i j)))) +
        ∑ e, ∑ k, (w k * JEdge e k * bndS e k) * (Y (uPlus e k) - Y (edgeState P U e k))) =
      elementVolume w jac * Y (cellAverage w jac Unext) := by
    rw [← hRes, cellAverage_apply]; simp_rw [hYsum, hYsmul]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hd := congrArg Y ((dgsemFullyDiscrete_def _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hDisc i j)
    rw [hYadd, hYsmul, show Y 0 = 0 by simpa using hYsmul 0 0, hYsub] at hd
    have h1 : (w i * w j * jac i j / dt) * (Y (Unext i j) - Y (U i j)) =
        -Y (dgsemSpatialResidual w hVol dVolMinus dVolPlus hBnd dBndMinus
          metricXi metricEta JEdge nEdge U uPlus i j) := by linarith
    calc (w i * w j * jac i j) * Y (U i j) - dt * Y (dgsemSpatialResidual w hVol dVolMinus dVolPlus
            hBnd dBndMinus metricXi metricEta JEdge nEdge U uPlus i j)
        = (w i * w j * jac i j) * Y (Unext i j) - dt * ((w i * w j * jac i j / dt) *
            (Y (Unext i j) - Y (U i j)) + Y (dgsemSpatialResidual w hVol dVolMinus dVolPlus hBnd
              dBndMinus metricXi metricEta JEdge nEdge U uPlus i j)) := by
          field_simp [hdt.ne']; ring
      _ = elementVolume w jac * (w i * w j * jac i j / elementVolume w jac * Y (Unext i j)) := by
          rw [h1, neg_add_cancel, mul_zero, sub_zero, ← mul_assoc, mul_div_cancel₀ _ hVolNe]
  apply mul_left_cancel₀ hVolNe
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, ← add_div, mul_div_cancel₀ _ hVolNe]
  simp_rw [edgeState_apply] at hStep
  exact (hW.trans hStep).symm

private lemma eos_dHLLCMinusOfSpeeds_of_lt {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ)
    {sL sR : ℝ} (hsLs : sL < hllcStarSpeed uL uR n sL sR) :
    gammaParam (dHLLCMinusOfSpeeds uL uR n sL sR) =
        min (hllcStarSpeed uL uR n sL sR) 0 * (gammaParam uR - gammaParam uL) ∧
      piParam (dHLLCMinusOfSpeeds uL uR n sL sR) =
        min (hllcStarSpeed uL uR n sL sR) 0 * (piParam uR - piParam uL) := by
  rw [dHLLCMinusOfSpeeds_def]; dsimp only; rw [hllcFluxStarRight_def]
  split_ifs with h1 h2
  · rw [min_eq_right (lt_trans h1 hsLs).le]; simp
  · rw [min_eq_right h2.le]; simp
  · push Not at h2; rw [min_eq_left h2]; simp [gammaParam_physFluxDot, piParam_physFluxDot]
  · push Not at h2; rw [min_eq_left h2]; simp [gammaParam_physFluxDot, piParam_physFluxDot]

private lemma dgsem_eos_bounds_of_speeds {P d : ℕ}
    {w : Fin (P + 1) → ℝ} {jac : Fin (P + 1) → Fin (P + 1) → ℝ}
    (hw : ∀ i : Fin (P + 1), 0 < w i) (hjac : ∀ i j : Fin (P + 1), 0 < jac i j)
    (metricXi metricEta : Fin (P + 1) → Fin (P + 1) → Fin d → ℝ)
    (JEdge : QuadEdge → Fin (P + 1) → ℝ) (nEdge : QuadEdge → Fin (P + 1) → Fin d → ℝ)
    (hJEdge : ∀ e : QuadEdge, ∀ k : Fin (P + 1), 0 ≤ JEdge e k)
    (hMet20 : ∀ i j : Fin (P + 1), ∑ k : Fin (P + 1),
      (gllDiffMatrix P i k • metricXi k j + gllDiffMatrix P j k • metricEta i k) = 0)
    (hVol dVolMinus dVolPlus :
      (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → Fin (d + 4) → ℝ)
    {Ω : Set (Fin (d + 4) → ℝ)}
    (hEOSVol : ∀ uL ∈ Ω, ∀ uR ∈ Ω, ∀ n : Fin d → ℝ,
      gammaParam (fluctTildeRed hVol dVolMinus dVolPlus uL uR n) =
        (velocity uL ⬝ᵥ n) * (gammaParam uR - gammaParam uL) ∧
      piParam (fluctTildeRed hVol dVolMinus dVolPlus uL uR n) =
        (velocity uL ⬝ᵥ n) * (piParam uR - piParam uL))
    {dt mΓ MΓ mPi MPi : ℝ} (hdt : 0 < dt)
    (U Unext : Fin (P + 1) → Fin (P + 1) → Fin (d + 4) → ℝ)
    (uPlus : QuadEdge → Fin (P + 1) → Fin (d + 4) → ℝ)
    (hU : ∀ i j : Fin (P + 1), U i j ∈ Ω)
    (hNodeBnd : ∀ i j : Fin (P + 1), mΓ ≤ gammaParam (U i j) ∧ gammaParam (U i j) ≤ MΓ ∧
      mPi ≤ piParam (U i j) ∧ piParam (U i j) ≤ MPi)
    (hEdgeBnd : ∀ e : QuadEdge, ∀ k : Fin (P + 1),
      mΓ ≤ gammaParam (uPlus e k) ∧ gammaParam (uPlus e k) ≤ MΓ ∧
      mPi ≤ piParam (uPlus e k) ∧ piParam (uPlus e k) ≤ MPi)
    (sL sR : QuadEdge → Fin (P + 1) → ℝ)
    (dBndMinus : (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → Fin (d + 4) → ℝ)
    (hdBnd : ∀ e : QuadEdge, ∀ k : Fin (P + 1),
      dBndMinus (edgeState P U e k) (uPlus e k) (nEdge e k) =
        dHLLCMinusOfSpeeds (edgeState P U e k) (uPlus e k) (nEdge e k) (sL e k) (sR e k))
    (hsLs : ∀ e : QuadEdge, ∀ k : Fin (P + 1),
      sL e k < hllcStarSpeed (edgeState P U e k) (uPlus e k) (nEdge e k) (sL e k) (sR e k))
    (hcfl : dgsemCFL_BOfSpeeds w jac metricXi metricEta JEdge nEdge U uPlus sL sR dt)
    (hDisc : dgsemFullyDiscrete w jac hVol dVolMinus dVolPlus
      (fun uMinus _ n => physFluxDot uMinus n) dBndMinus metricXi metricEta JEdge nEdge
      dt U Unext uPlus) :
    mΓ ≤ gammaParam (cellAverage w jac Unext) ∧ gammaParam (cellAverage w jac Unext) ≤ MΓ ∧
    mPi ≤ piParam (cellAverage w jac Unext) ∧ piParam (cellAverage w jac Unext) ≤ MPi := by
  have hVolPos : 0 < elementVolume w jac := elementVolume_pos hw hjac
  have hVolNe : elementVolume w jac ≠ 0 := hVolPos.ne'
  let bndS : QuadEdge → Fin (P + 1) → ℝ := fun e k =>
    min (hllcStarSpeed (edgeState P U e k) (uPlus e k) (nEdge e k) (sL e k) (sR e k)) 0
  let α : Fin (P + 1) → Fin (P + 1) → ℝ := fun i j => (w i * w j * jac i j - dt * ∑ k,
    w k * (w j * gllDiffMatrix P k i * (velocity (U k j) ⬝ᵥ normalAvgXi metricXi i k j) +
      w i * gllDiffMatrix P k j * (velocity (U i k) ⬝ᵥ normalAvgEta metricEta i j k) -
      ∑ e, phiEdge P e i j k * JEdge e k * bndS e k)) / elementVolume w jac
  let β : QuadEdge → Fin (P + 1) → ℝ := fun e k =>
    -(dt * (w k * JEdge e k * bndS e k)) / elementVolume w jac
  have hα_nn : ∀ i j, 0 ≤ α i j := fun i j => by
    refine div_nonneg ?_ hVolPos.le
    have hm : 0 < w i * w j * jac i j := mul_pos (mul_pos (hw i) (hw j)) (hjac i j)
    have hc := hcfl i j
    rw [← Finset.sum_div, mul_div_assoc', div_le_one hm] at hc; linarith
  have hβ_nn : ∀ e k, 0 ≤ β e k := fun e k => by
    dsimp only [β, bndS]; rw [← mul_assoc]
    exact div_nonneg (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg hdt.le (mul_nonneg (hw k).le (hJEdge e k))) (min_le_right _ 0))) hVolPos.le
  have hSumOne : (∑ i, ∑ j, α i j) + (∑ e, ∑ k, β e k) = 1 := by
    have hW := eosUpdate_weighted_sum w jac metricXi metricEta JEdge hMet20 U bndS dt
      (fun _ _ => 1) (fun _ _ => 1)
    simp only [sub_self, mul_zero, Finset.sum_const_zero, add_zero, mul_one,
      ← elementVolume_apply, sub_zero] at hW
    simp_rw [α, β, ← Finset.sum_div, ← add_div]; rw [hW, div_self hVolNe]
  have hΓComb := eosUpdate_eval_linear_general hw hjac metricXi metricEta JEdge nEdge hMet20
    hVol dVolMinus dVolPlus (fun uMinus _ n => physFluxDot uMinus n) dBndMinus hdt U Unext uPlus
    sL sR hDisc gammaParam gammaParam_add gammaParam_smul
    (fun i j k => ⟨(hEOSVol (U i j) (hU i j) (U k j) (hU k j) _).1,
      (hEOSVol (U i j) (hU i j) (U i k) (hU i k) _).1⟩)
    (fun e k => by
      rw [fluctMinus_def, gammaParam_add, gammaParam_sub, gammaParam_physFluxDot, sub_self,
        zero_add, hdBnd e k]
      exact (eos_dHLLCMinusOfSpeeds_of_lt _ _ _ (hsLs e k)).1)
  have hPiComb := eosUpdate_eval_linear_general hw hjac metricXi metricEta JEdge nEdge hMet20
    hVol dVolMinus dVolPlus (fun uMinus _ n => physFluxDot uMinus n) dBndMinus hdt U Unext uPlus
    sL sR hDisc piParam piParam_add piParam_smul
    (fun i j k => ⟨(hEOSVol (U i j) (hU i j) (U k j) (hU k j) _).2,
      (hEOSVol (U i j) (hU i j) (U i k) (hU i k) _).2⟩)
    (fun e k => by
      rw [fluctMinus_def, piParam_add, piParam_sub, piParam_physFluxDot, sub_self, zero_add,
        hdBnd e k]
      exact (eos_dHLLCMinusOfSpeeds_of_lt _ _ _ (hsLs e k)).2)
  dsimp only at hΓComb hPiComb
  change gammaParam (cellAverage w jac Unext) =
    (∑ i, ∑ j, α i j * gammaParam (U i j)) + (∑ e, ∑ k, β e k * gammaParam (uPlus e k)) at hΓComb
  change piParam (cellAverage w jac Unext) =
    (∑ i, ∑ j, α i j * piParam (U i j)) + (∑ e, ∑ k, β e k * piParam (uPlus e k)) at hPiComb
  have hBnd : ∀ (f : Fin (P + 1) → Fin (P + 1) → ℝ) (g : QuadEdge → Fin (P + 1) → ℝ)
      {lo hi : ℝ}, (∀ i j, lo ≤ f i j ∧ f i j ≤ hi) → (∀ e k, lo ≤ g e k ∧ g e k ≤ hi) →
      lo ≤ (∑ i, ∑ j, α i j * f i j) + (∑ e, ∑ k, β e k * g e k) ∧
      (∑ i, ∑ j, α i j * f i j) + (∑ e, ∑ k, β e k * g e k) ≤ hi := by
    intro f g lo hi hf hg
    refine ⟨?_, ?_⟩
    · have h1 : (∑ i, ∑ j, α i j * lo) ≤ ∑ i, ∑ j, α i j * f i j :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hf i j).1 (hα_nn i j)
      have h2 : (∑ e, ∑ k, β e k * lo) ≤ ∑ e, ∑ k, β e k * g e k :=
        Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (hg e k).1 (hβ_nn e k)
      simp_rw [← Finset.sum_mul] at h1 h2
      have hAdd := add_le_add h1 h2; rwa [← add_mul, hSumOne, one_mul] at hAdd
    · have h1 : (∑ i, ∑ j, α i j * f i j) ≤ ∑ i, ∑ j, α i j * hi :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hf i j).2 (hα_nn i j)
      have h2 : (∑ e, ∑ k, β e k * g e k) ≤ ∑ e, ∑ k, β e k * hi :=
        Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (hg e k).2 (hβ_nn e k)
      simp_rw [← Finset.sum_mul] at h1 h2
      have hAdd := add_le_add h1 h2; rwa [← add_mul, hSumOne, one_mul] at hAdd
  have hΓB := hBnd (fun i j => gammaParam (U i j)) (fun e k => gammaParam (uPlus e k))
    (fun i j => ⟨(hNodeBnd i j).1, (hNodeBnd i j).2.1⟩)
    (fun e k => ⟨(hEdgeBnd e k).1, (hEdgeBnd e k).2.1⟩)
  have hPiB := hBnd (fun i j => piParam (U i j)) (fun e k => piParam (uPlus e k))
    (fun i j => ⟨(hNodeBnd i j).2.2.1, (hNodeBnd i j).2.2.2⟩)
    (fun e k => ⟨(hEdgeBnd e k).2.2.1, (hEdgeBnd e k).2.2.2⟩)
  exact ⟨hΓComb ▸ hΓB.1, hΓComb ▸ hΓB.2, hPiComb ▸ hPiB.1, hPiComb ▸ hPiB.2⟩

/-- Pure-phase cell-average convex-combination representation (`main.tex:1551, 1594`) with explicit
interface wave speeds `(sL, sR)`. -/
theorem dgsem_cellAverage_eq_convexComb_purePhase_of_speeds {P d : ℕ} (hP : 1 ≤ P)
    {w : Fin (P + 1) → ℝ} {jac : Fin (P + 1) → Fin (P + 1) → ℝ}
    (hw : ∀ i : Fin (P + 1), 0 < w i) (hjac : ∀ i j : Fin (P + 1), 0 < jac i j)
    (hSBP : ∀ k l : Fin (P + 1), w k * gllDiffMatrix P k l + w l * gllDiffMatrix P l k =
      (if k = Fin.last P ∧ l = Fin.last P then 1 else 0) - (if k = 0 ∧ l = 0 then 1 else 0))
    (hVol dVolMinus dVolPlus :
      (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → Fin (d + 4) → ℝ)
    (cMinus cPlus :
      (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → Matrix (Fin (d + 4)) (Fin (d + 4)) ℝ)
    (metricXi metricEta : Fin (P + 1) → Fin (P + 1) → Fin d → ℝ)
    (JEdge : QuadEdge → Fin (P + 1) → ℝ) (nEdge : QuadEdge → Fin (P + 1) → Fin d → ℝ)
    (hJEdge : ∀ e : QuadEdge, ∀ k : Fin (P + 1), 0 ≤ JEdge e k)
    (hLink : EdgeMetricLink metricXi metricEta JEdge nEdge)
    (hMet20 : ∀ i j : Fin (P + 1), ∑ k : Fin (P + 1),
      (gllDiffMatrix P i k • metricXi k j + gllDiffMatrix P j k • metricEta i k) = 0)
    (wJacPlus : QuadEdge → Fin (P + 1) → ℝ)
    (hwJacPlus : ∀ e : QuadEdge, ∀ k : Fin (P + 1), 0 < wJacPlus e k)
    {Γ₀ pi₀ : ℝ}
    (hConsVol : ConsistentFluctuations (purePhaseSet d Γ₀ pi₀) hVol dVolMinus dVolPlus)
    (hStruct : StructuralMatrixCondition (purePhaseSet d Γ₀ pi₀) dVolMinus dVolPlus cMinus cPlus)
    (hEOSVol : ∀ uL ∈ purePhaseSet d Γ₀ pi₀, ∀ uR ∈ purePhaseSet d Γ₀ pi₀, ∀ n : Fin d → ℝ,
      gammaParam (fluctTildeRed hVol dVolMinus dVolPlus uL uR n) =
        (velocity uL ⬝ᵥ n) * (gammaParam uR - gammaParam uL) ∧
      piParam (fluctTildeRed hVol dVolMinus dVolPlus uL uR n) =
        (velocity uL ⬝ᵥ n) * (piParam uR - piParam uL))
    {dt : ℝ} (hdt : 0 < dt) (U Unext : Fin (P + 1) → Fin (P + 1) → Fin (d + 4) → ℝ)
    (uPlus : QuadEdge → Fin (P + 1) → Fin (d + 4) → ℝ)
    (hU : ∀ i j : Fin (P + 1), U i j ∈ purePhaseSet d Γ₀ pi₀)
    (huPlus : ∀ e : QuadEdge, ∀ k : Fin (P + 1), uPlus e k ∈ purePhaseSet d Γ₀ pi₀)
    (uStar : Fin (d + 4) → ℝ) (lamStar : ℝ) (lamStarPlus : QuadEdge → ℝ)
    (huStar : uStar ∈ purePhaseSet d Γ₀ pi₀)
    (hPseudo : IsPseudoEquilibrium w JEdge nEdge U uStar lamStar)
    (sL sR : QuadEdge → Fin (P + 1) → ℝ)
    (dBndMinus : (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → Fin (d + 4) → ℝ)
    (hdBnd : ∀ e : QuadEdge, ∀ k : Fin (P + 1),
      dBndMinus (edgeState P U e k) (uPlus e k) (nEdge e k) =
        dHLLCMinusOfSpeeds (edgeState P U e k) (uPlus e k) (nEdge e k) (sL e k) (sR e k))
    (hStar : ∀ e : QuadEdge, ∀ k : Fin (P + 1),
      let uM := edgeState P U e k; let uP := uPlus e k; let n := nEdge e k
      let sStar := hllcStarSpeed uM uP n (sL e k) (sR e k)
      sL e k < sStar ∧ sStar < sR e k ∧
        0 < hllcMassFluxLeft uM n (sL e k) ∧ 0 < hllcMassFluxRight uP n (sR e k))
    (hcflA : dgsemCFL_AOfSpeeds w jac JEdge nEdge U uPlus wJacPlus lamStar lamStarPlus sL sR dt)
    (hcflB : dgsemCFL_BOfSpeeds w jac metricXi metricEta JEdge nEdge U uPlus sL sR dt)
    (hDisc : dgsemFullyDiscrete w jac hVol dVolMinus dVolPlus
      (fun uMinus _ n => physFluxDot uMinus n) dBndMinus metricXi metricEta JEdge nEdge
      dt U Unext uPlus) :
    ∃ (wInt : Fin (P + 1) → Fin (P + 1) → ℝ)
      (w₁ w₂ w₃ w₄ w₅ : QuadEdge → Fin (P + 1) → ℝ),
      (∀ i j, 0 ≤ wInt i j) ∧
      (∀ e k, 0 ≤ w₁ e k ∧ 0 ≤ w₂ e k ∧ 0 ≤ w₃ e k ∧ 0 ≤ w₄ e k ∧ 0 ≤ w₅ e k) ∧
      ((∑ i, ∑ j, wInt i j) +
        ∑ e, ∑ k, (w₁ e k + w₂ e k + w₃ e k + w₄ e k + w₅ e k) = 1) ∧
      cellAverage w jac Unext =
        (∑ i, ∑ j, wInt i j • U i j) +
        ∑ e, ∑ k,
          (w₁ e k • edgeState P U e k +
           w₂ e k • hllcStarStateLeft (edgeState P U e k) (uPlus e k) (nEdge e k) (sL e k)
             (sR e k) +
           w₃ e k • hllcStarStateRight (edgeState P U e k) (uPlus e k) (nEdge e k)
             (sL e k) (sR e k) +
           w₄ e k • uPlus e k +
           w₅ e k • rusanovMidState lamStar uStar (edgeState P U e k) (nEdge e k)) := by
  have hVolPos : 0 < elementVolume w jac := elementVolume_pos hw hjac
  have hVolNe : elementVolume w jac ≠ 0 := hVolPos.ne'
  have hConserv := dgsem_cellAverage_conserv_decomp_of_speeds hP hw hjac hSBP hVol dVolMinus
    dVolPlus cMinus cPlus metricXi metricEta JEdge nEdge hLink hMet20 hConsVol hStruct hdt.ne'
    U Unext uPlus hU uStar lamStar hPseudo sL sR dBndMinus hdBnd hDisc
  dsimp only at hConserv
  have hEOS := dgsem_eos_bounds_of_speeds hw hjac metricXi metricEta JEdge nEdge hJEdge hMet20
    hVol dVolMinus dVolPlus hEOSVol hdt U Unext uPlus hU
    (fun i j => by
      have hp := (mem_purePhaseSet_iff.1 (hU i j)).2
      exact ⟨hp.1.ge, hp.1.le, hp.2.ge, hp.2.le⟩)
    (fun e k => by
      have hp := (mem_purePhaseSet_iff.1 (huPlus e k)).2
      exact ⟨hp.1.ge, hp.1.le, hp.2.ge, hp.2.le⟩)
    sL sR dBndMinus hdBnd (fun e k => (hStar e k).1) hcflB hDisc
  have hΓAvg : gammaParam (cellAverage w jac Unext) = Γ₀ := le_antisymm hEOS.2.1 hEOS.1
  have hPiAvg : piParam (cellAverage w jac Unext) = pi₀ := le_antisymm hEOS.2.2.2 hEOS.2.2.1
  have hBndComb : ∀ e : QuadEdge, ∀ k : Fin (P + 1),
      ∃ α₁ α₂ α₃ α₄ α₅ : ℝ, 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ 0 ≤ α₃ ∧ 0 ≤ α₄ ∧ 0 ≤ α₅ ∧
        α₁ + α₂ + α₃ + α₄ + α₅ = 1 ∧
        dgsemBoundaryUpdateStateOfSpeeds w jac JEdge nEdge dt U uPlus uStar lamStar sL sR e k =
          α₁ • edgeState P U e k +
          α₂ • hllcStarStateLeft (edgeState P U e k) (uPlus e k) (nEdge e k) (sL e k) (sR e k) +
          α₃ • hllcStarStateRight (edgeState P U e k) (uPlus e k) (nEdge e k) (sL e k) (sR e k) +
          α₄ • uPlus e k +
          α₅ • rusanovMidState lamStar uStar (edgeState P U e k) (nEdge e k) := by
    intro e k
    have hρM :=
      (mem_purePhaseSet_iff.1 (hU (edgeNode P e k).1 (edgeNode P e k).2)).1.density_ne_zero
    have hρP := (mem_purePhaseSet_iff.1 (huPlus e k)).1.density_ne_zero
    rw [← edgeState_apply P U e k] at hρM
    have hs := hStar e k
    exact dgsemBoundaryUpdateStateOfSpeeds_eq_convexComb hw hjac JEdge nEdge hJEdge hdt.le U uPlus
      wJacPlus hwJacPlus uStar
      ((IsPseudoEquilibrium_def w JEdge nEdge U uStar lamStar).mp hPseudo).1
      lamStarPlus sL sR hcflA e k hρM hρP hs.1 hs.2.1
      hs.2.2.1.ne' hs.2.2.2.ne' (add_pos hs.2.2.1 hs.2.2.2).ne'
  choose α₁ α₂ α₃ α₄ α₅ hα₁ hα₂ hα₃ hα₄ hα₅ hαSum hBndEq using hBndComb
  let wInt : Fin (P + 1) → Fin (P + 1) → ℝ := fun i j =>
    if 0 < i.1 ∧ i.1 < P ∧ 0 < j.1 ∧ j.1 < P then w i * w j * jac i j / elementVolume w jac else 0
  let wb : QuadEdge → Fin (P + 1) → ℝ := fun e k =>
    boundaryNodeWeight w (edgeNode P e k).1 (edgeNode P e k).2 *
      jac (edgeNode P e k).1 (edgeNode P e k).2 / elementVolume w jac
  have hwb_nn : ∀ e k, 0 ≤ wb e k := fun e k =>
    div_nonneg (boundaryNodeWeight_edgeNode_pos hw hjac e k).le hVolPos.le
  have hwInt_nn : ∀ i j, 0 ≤ wInt i j := fun i j => by
    dsimp only [wInt]; split_ifs
    · exact div_nonneg (mul_nonneg (mul_nonneg (hw i).le (hw j).le) (hjac i j).le) hVolPos.le
    · exact le_rfl
  have hSum1 := cellAverage_boundary_decomp hP w jac (fun _ _ => (1 : ℝ))
  rw [cellAverage_const hVolNe (1 : ℝ)] at hSum1
  simp only [smul_eq_mul, edgeState_apply, mul_one] at hSum1
  have hTotalSum : (∑ i, ∑ j, wInt i j) + ∑ e, ∑ k,
      (wb e k * α₁ e k + wb e k * α₂ e k + wb e k * α₃ e k + wb e k * α₄ e k + wb e k * α₅ e k) =
      1 := by
    have hE : ∀ e k, wb e k * α₁ e k + wb e k * α₂ e k + wb e k * α₃ e k +
        wb e k * α₄ e k + wb e k * α₅ e k = wb e k := fun e k => by
      have hs := hαSum e k; linear_combination wb e k * hs
    simp_rw [hE]; exact hSum1.symm
  refine ⟨wInt, fun e k => wb e k * α₁ e k, fun e k => wb e k * α₂ e k,
    fun e k => wb e k * α₃ e k, fun e k => wb e k * α₄ e k, fun e k => wb e k * α₅ e k,
    hwInt_nn, fun e k => ⟨mul_nonneg (hwb_nn e k) (hα₁ e k), mul_nonneg (hwb_nn e k) (hα₂ e k),
      mul_nonneg (hwb_nn e k) (hα₃ e k), mul_nonneg (hwb_nn e k) (hα₄ e k),
      mul_nonneg (hwb_nn e k) (hα₅ e k)⟩, hTotalSum, ?_⟩
  set rhs := (∑ i, ∑ j, wInt i j • U i j) + ∑ e, ∑ k,
    ((wb e k * α₁ e k) • edgeState P U e k +
     (wb e k * α₂ e k) • hllcStarStateLeft (edgeState P U e k) (uPlus e k) (nEdge e k)
       (sL e k) (sR e k) +
     (wb e k * α₃ e k) • hllcStarStateRight (edgeState P U e k) (uPlus e k) (nEdge e k)
       (sL e k) (sR e k) +
     (wb e k * α₄ e k) • uPlus e k +
     (wb e k * α₅ e k) • rusanovMidState lamStar uStar (edgeState P U e k) (nEdge e k))
  have hRhsEq : rhs = (∑ i, ∑ j, wInt i j • U i j) + ∑ e, ∑ k, wb e k •
      dgsemBoundaryUpdateStateOfSpeeds w jac JEdge nEdge dt U uPlus uStar lamStar sL sR e k := by
    dsimp only [rhs]; congr 1; refine Finset.sum_congr rfl fun e _ => ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hBndEq e k]; simp only [smul_add, smul_smul]
  have hLinear : ∀ (Y : (Fin (d + 4) → ℝ) → ℝ),
      (∀ u v, Y (u + v) = Y u + Y v) → (∀ c u, Y (c • u) = c * Y u) →
      Y rhs = (∑ i, ∑ j, wInt i j * Y (U i j)) + ∑ e, ∑ k, wb e k *
        Y (dgsemBoundaryUpdateStateOfSpeeds w jac JEdge nEdge dt U uPlus uStar lamStar
          sL sR e k) := by
    intro Y hYa hYs
    have hYsum : ∀ {ι : Type} (s : Finset ι) (f : ι → Fin (d + 4) → ℝ),
        Y (∑ x ∈ s, f x) = ∑ x ∈ s, Y (f x) := fun s f => by
      induction s using Finset.cons_induction with
      | empty => simpa using hYs 0 0
      | cons a s _ ih => rw [Finset.sum_cons, hYa, ih, Finset.sum_cons]
    rw [hRhsEq, hYa, hYsum, hYsum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [hYsum]; exact Finset.sum_congr rfl fun j _ => hYs _ _
    · refine Finset.sum_congr rfl fun e _ => ?_
      rw [hYsum]; exact Finset.sum_congr rfl fun k _ => hYs _ _
  have hRhsEOS : ∀ (Y : (Fin (d + 4) → ℝ) → ℝ) (c : ℝ),
      (∀ u v, Y (u + v) = Y u + Y v) → (∀ r u, Y (r • u) = r * Y u) →
      (∀ i j, Y (U i j) = c) → (∀ e k, Y (uPlus e k) = c) → Y uStar = c →
      (∀ u n, Y (physFluxDot u n) = 0) →
      (∀ u₁ u₂ n s₁ s₂, Y (hllcStarStateLeft u₁ u₂ n s₁ s₂) = Y u₁) →
      (∀ u₁ u₂ n s₁ s₂, Y (hllcStarStateRight u₁ u₂ n s₁ s₂) = Y u₂) →
      Y rhs = c := by
    intro Y c hYa hYs hYU hYuP hYuS hYf hYsL hYsR
    have hYsum : ∀ {ι : Type} (s : Finset ι) (f : ι → Fin (d + 4) → ℝ),
        Y (∑ x ∈ s, f x) = ∑ x ∈ s, Y (f x) := fun s f => by
      induction s using Finset.cons_induction with
      | empty => simpa using hYs 0 0
      | cons a s _ ih => rw [Finset.sum_cons, hYa, ih, Finset.sum_cons]
    have hYsub : ∀ u v, Y (u - v) = Y u - Y v := fun u v => by
      have h := hYa (u - v) v; rw [sub_add_cancel] at h; linarith
    dsimp only [rhs]; rw [hYa]; simp_rw [hYsum]
    have h1 : (∑ i, ∑ j, Y (wInt i j • U i j)) = (∑ i, ∑ j, wInt i j) * c := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [hYs, hYU]
    have h2 : (∑ e, ∑ k, Y ((wb e k * α₁ e k) • edgeState P U e k +
        (wb e k * α₂ e k) • hllcStarStateLeft (edgeState P U e k) (uPlus e k) (nEdge e k)
          (sL e k) (sR e k) +
        (wb e k * α₃ e k) • hllcStarStateRight (edgeState P U e k) (uPlus e k) (nEdge e k)
          (sL e k) (sR e k) +
        (wb e k * α₄ e k) • uPlus e k +
        (wb e k * α₅ e k) • rusanovMidState lamStar uStar (edgeState P U e k) (nEdge e k))) =
        (∑ e, ∑ k, (wb e k * α₁ e k + wb e k * α₂ e k + wb e k * α₃ e k +
          wb e k * α₄ e k + wb e k * α₅ e k)) * c := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [hYa, hYa, hYa, hYa, hYs, hYs, hYs, hYs, hYs, hYsL, hYsR]
      have hEdgeC : Y (edgeState P U e k) = c := by rw [edgeState_apply]; exact hYU _ _
      have hMidC : Y (rusanovMidState lamStar uStar (edgeState P U e k) (nEdge e k)) = c := by
        rw [rusanovMidState_apply, hYsub, hYs, hYa, hYs, hYsub, hYf, hYf, sub_self, mul_zero,
          sub_zero, hYuS, hEdgeC]; ring
      rw [hEdgeC, hYuP, hMidC]; ring
    rw [h1, h2, ← add_mul, hTotalSum, one_mul]
  apply state_ext
  · rw [hConserv.1, hLinear density density_add density_smul]
    congr 1; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp only [wInt]; split_ifs <;> simp
  · ext dir; rw [hConserv.2.1 dir, hLinear (fun u => momentum u dir)
      (fun u v => momentum_add u v dir) (fun r u => momentum_smul r u dir)]
    congr 1; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp only [wInt]; split_ifs <;> simp
  · rw [hConserv.2.2, hLinear totalEnergy totalEnergy_add totalEnergy_smul]
    congr 1; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp only [wInt]; split_ifs <;> simp
  · rw [hΓAvg]
    exact (hRhsEOS gammaParam Γ₀ gammaParam_add gammaParam_smul
      (fun i j => (mem_purePhaseSet_iff.1 (hU i j)).2.1)
      (fun e k => (mem_purePhaseSet_iff.1 (huPlus e k)).2.1)
      (mem_purePhaseSet_iff.1 huStar).2.1 gammaParam_physFluxDot
      gammaParam_hllcStarStateLeft gammaParam_hllcStarStateRight).symm
  · rw [hPiAvg]
    exact (hRhsEOS piParam pi₀ piParam_add piParam_smul
      (fun i j => (mem_purePhaseSet_iff.1 (hU i j)).2.2)
      (fun e k => (mem_purePhaseSet_iff.1 (huPlus e k)).2.2)
      (mem_purePhaseSet_iff.1 huStar).2.2 piParam_physFluxDot
      piParam_hllcStarStateLeft piParam_hllcStarStateRight).symm

/-- Pure-phase cell-average convex-combination representation (`main.tex:1551, 1594`) using the
Section 5.4.4 wave speed estimates `hllcWaveSpeedLeft` and `hllcWaveSpeedRight`. -/
theorem dgsem_cellAverage_eq_convexComb_purePhase {P d : ℕ} (hP : 1 ≤ P)
    {w : Fin (P + 1) → ℝ} {jac : Fin (P + 1) → Fin (P + 1) → ℝ}
    (hw : ∀ i : Fin (P + 1), 0 < w i) (hjac : ∀ i j : Fin (P + 1), 0 < jac i j)
    (hSBP : ∀ k l : Fin (P + 1), w k * gllDiffMatrix P k l + w l * gllDiffMatrix P l k =
      (if k = Fin.last P ∧ l = Fin.last P then 1 else 0) - (if k = 0 ∧ l = 0 then 1 else 0))
    (hVol dVolMinus dVolPlus :
      (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → Fin (d + 4) → ℝ)
    (cMinus cPlus :
      (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → Matrix (Fin (d + 4)) (Fin (d + 4)) ℝ)
    (metricXi metricEta : Fin (P + 1) → Fin (P + 1) → Fin d → ℝ)
    (JEdge : QuadEdge → Fin (P + 1) → ℝ) (nEdge : QuadEdge → Fin (P + 1) → Fin d → ℝ)
    (hJEdge : ∀ e : QuadEdge, ∀ k : Fin (P + 1), 0 ≤ JEdge e k)
    (hLink : EdgeMetricLink metricXi metricEta JEdge nEdge)
    (hMet20 : ∀ i j : Fin (P + 1), ∑ k : Fin (P + 1),
      (gllDiffMatrix P i k • metricXi k j + gllDiffMatrix P j k • metricEta i k) = 0)
    (wJacPlus : QuadEdge → Fin (P + 1) → ℝ)
    (hwJacPlus : ∀ e : QuadEdge, ∀ k : Fin (P + 1), 0 < wJacPlus e k)
    {Γ₀ pi₀ : ℝ}
    (hConsVol : ConsistentFluctuations (purePhaseSet d Γ₀ pi₀) hVol dVolMinus dVolPlus)
    (hStruct : StructuralMatrixCondition (purePhaseSet d Γ₀ pi₀) dVolMinus dVolPlus cMinus cPlus)
    (hEOSVol : ∀ uL ∈ purePhaseSet d Γ₀ pi₀, ∀ uR ∈ purePhaseSet d Γ₀ pi₀, ∀ n : Fin d → ℝ,
      gammaParam (fluctTildeRed hVol dVolMinus dVolPlus uL uR n) =
        (velocity uL ⬝ᵥ n) * (gammaParam uR - gammaParam uL) ∧
      piParam (fluctTildeRed hVol dVolMinus dVolPlus uL uR n) =
        (velocity uL ⬝ᵥ n) * (piParam uR - piParam uL))
    {dt : ℝ} (hdt : 0 < dt) (U Unext : Fin (P + 1) → Fin (P + 1) → Fin (d + 4) → ℝ)
    (uPlus : QuadEdge → Fin (P + 1) → Fin (d + 4) → ℝ)
    (hU : ∀ i j : Fin (P + 1), U i j ∈ purePhaseSet d Γ₀ pi₀)
    (huPlus : ∀ e : QuadEdge, ∀ k : Fin (P + 1), uPlus e k ∈ purePhaseSet d Γ₀ pi₀)
    (uStar : Fin (d + 4) → ℝ) (lamStar : ℝ) (lamStarPlus : QuadEdge → ℝ)
    (huStar : uStar ∈ purePhaseSet d Γ₀ pi₀)
    (hPseudo : IsPseudoEquilibrium w JEdge nEdge U uStar lamStar)
    (hcflA : dgsemCFL_A w jac JEdge nEdge U uPlus wJacPlus lamStar lamStarPlus dt)
    (hcflB : dgsemCFL_B w jac metricXi metricEta JEdge nEdge U uPlus dt)
    (hDisc : dgsemFullyDiscrete w jac hVol dVolMinus dVolPlus
      (fun uMinus _ n => physFluxDot uMinus n) dHLLCMinus metricXi metricEta JEdge nEdge
      dt U Unext uPlus) :
    ∃ (wInt : Fin (P + 1) → Fin (P + 1) → ℝ)
      (w₁ w₂ w₃ w₄ w₅ : QuadEdge → Fin (P + 1) → ℝ),
      (∀ i j, 0 ≤ wInt i j) ∧
      (∀ e k, 0 ≤ w₁ e k ∧ 0 ≤ w₂ e k ∧ 0 ≤ w₃ e k ∧ 0 ≤ w₄ e k ∧ 0 ≤ w₅ e k) ∧
      ((∑ i, ∑ j, wInt i j) +
        ∑ e, ∑ k, (w₁ e k + w₂ e k + w₃ e k + w₄ e k + w₅ e k) = 1) ∧
      cellAverage w jac Unext =
        (∑ i, ∑ j, wInt i j • U i j) +
        ∑ e, ∑ k,
          let uM := edgeState P U e k
          let sL := hllcWaveSpeedLeft uM (uPlus e k) (nEdge e k)
          let sR := hllcWaveSpeedRight uM (uPlus e k) (nEdge e k)
          (w₁ e k • uM +
           w₂ e k • hllcStarStateLeft uM (uPlus e k) (nEdge e k) sL sR +
           w₃ e k • hllcStarStateRight uM (uPlus e k) (nEdge e k) sL sR +
           w₄ e k • uPlus e k +
           w₅ e k • rusanovMidState lamStar uStar uM (nEdge e k)) :=
  dgsem_cellAverage_eq_convexComb_purePhase_of_speeds hP hw hjac hSBP hVol dVolMinus dVolPlus
    cMinus cPlus metricXi metricEta JEdge nEdge hJEdge hLink hMet20 wJacPlus hwJacPlus
    hConsVol hStruct hEOSVol hdt U Unext uPlus hU huPlus uStar lamStar lamStarPlus huStar hPseudo
    _ _ dHLLCMinus (fun _ _ => dHLLCMinus_def _ _ _) (fun e k => by
      have huM := (mem_purePhaseSet_iff.1 (hU (edgeNode P e k).1 (edgeNode P e k).2)).1
      have huP := (mem_purePhaseSet_iff.1 (huPlus e k)).1
      rw [← edgeState_apply P U e k] at huM
      have hint := hllcStarSpeed_interlacing huM huP (nEdge e k)
      exact ⟨hint.1, hint.2, hllcMassFluxLeft_pos huM huP (nEdge e k),
        hllcMassFluxRight_pos huM huP (nEdge e k)⟩)
    ((dgsemCFL_A_eq_ofSpeeds w jac JEdge nEdge U uPlus wJacPlus lamStar lamStarPlus dt) ▸ hcflA)
    ((dgsemCFL_B_eq_ofSpeeds w jac metricXi metricEta JEdge nEdge U uPlus dt) ▸ hcflB) hDisc

end

end Papers.arxiv_2203_11184
