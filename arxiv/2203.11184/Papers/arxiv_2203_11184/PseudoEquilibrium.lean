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

public import Papers.arxiv_2203_11184.SemiDiscreteDGSEM
public import Papers.arxiv_2203_11184.HLLCSolver
public import Papers.arxiv_2203_11184.SGEntropyConvexity

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6.2: Fully Discrete DGSEM, Pseudo-Equilibrium States, and EOS Maximum Principles

Formalization of Section 6.2 (`sec: chap 5 Properties of the DGSEM scheme`, eqs. (78)–(80),
Theorem 6.1 `th:properties_discr_DGSEM`) of Abgrall, Rai, Renac (`arXiv:2203.11184`) under standard
Lean axioms: forward-Euler fully discrete DGSEM (`dgsemFullyDiscrete`, `dgsemEulerUpdate`), Rusanov
flux (`rusanovFlux`), Carlier–Renac pseudo-equilibrium (`IsPseudoEquilibrium`,
`pseudoEquilibrium_char`, `exists_pseudoEquilibrium_purePhase`,
`exists_pseudoEquilibrium_of_upper_pInf`, and counterexample
`not_exists_pseudoEquilibrium_admissible`), boundary quadrature weights (`boundaryNodeWeight`,
`cellAverage_boundary_decomp`), CFL conditions (80a)–(80b) (`dgsemCFL_A`, `dgsemCFL_B`), and
unconditional `(Γ, Π)` convex-combination and maximum principles
(`dgsem_eos_convexComb_and_max_principle`, `dgsem_eos_bounds_of_nodal_and_edge_bounds`).
-/

public section

namespace Papers.arxiv_2203_11184

noncomputable section

open Filter Topology NumericalAnalysis.SummationByParts

/-! ### Section 6.2.1: Fully Discrete Scheme (eq. (78)), Rusanov Flux, and Pseudo-Equilibrium -/

/-- Fully discrete forward-Euler DGSEM scheme (eq. (78), `eq:fully-discr_DGSEM`). -/
def dgsemFullyDiscrete {P d : ℕ} (w : Fin (P + 1) → ℝ) (jac : Fin (P + 1) → Fin (P + 1) → ℝ)
    (hVol dVolMinus dVolPlus hBnd dBndMinus :
      (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → Fin (d + 4) → ℝ)
    (metricXi metricEta : Fin (P + 1) → Fin (P + 1) → Fin d → ℝ)
    (JEdge : QuadEdge → Fin (P + 1) → ℝ) (nEdge : QuadEdge → Fin (P + 1) → Fin d → ℝ) (dt : ℝ)
    (U Unext : Fin (P + 1) → Fin (P + 1) → Fin (d + 4) → ℝ)
    (uPlus : QuadEdge → Fin (P + 1) → Fin (d + 4) → ℝ) : Prop :=
  ∀ i j : Fin (P + 1), (w i * w j * jac i j / dt) • (Unext i j - U i j) +
    dgsemSpatialResidual w hVol dVolMinus dVolPlus hBnd dBndMinus
      metricXi metricEta JEdge nEdge U uPlus i j = 0

lemma dgsemFullyDiscrete_def {P d : ℕ} (w : Fin (P + 1) → ℝ) (jac : Fin (P + 1) → Fin (P + 1) → ℝ)
    (hVol dVolMinus dVolPlus hBnd dBndMinus :
      (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → Fin (d + 4) → ℝ)
    (metricXi metricEta : Fin (P + 1) → Fin (P + 1) → Fin d → ℝ)
    (JEdge : QuadEdge → Fin (P + 1) → ℝ) (nEdge : QuadEdge → Fin (P + 1) → Fin d → ℝ) (dt : ℝ)
    (U Unext : Fin (P + 1) → Fin (P + 1) → Fin (d + 4) → ℝ)
    (uPlus : QuadEdge → Fin (P + 1) → Fin (d + 4) → ℝ) :
    dgsemFullyDiscrete w jac hVol dVolMinus dVolPlus hBnd dBndMinus metricXi metricEta JEdge nEdge
        dt U Unext uPlus =
      (∀ i j : Fin (P + 1), (w i * w j * jac i j / dt) • (Unext i j - U i j) +
        dgsemSpatialResidual w hVol dVolMinus dVolPlus hBnd dBndMinus metricXi metricEta JEdge nEdge
          U uPlus i j = 0) := by rfl

/-- Explicit forward-Euler nodal update `U^{ij,n+1}_κ` for eq. (78). -/
def dgsemEulerUpdate {P d : ℕ} (w : Fin (P + 1) → ℝ) (jac : Fin (P + 1) → Fin (P + 1) → ℝ)
    (hVol dVolMinus dVolPlus hBnd dBndMinus :
      (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → Fin (d + 4) → ℝ)
    (metricXi metricEta : Fin (P + 1) → Fin (P + 1) → Fin d → ℝ)
    (JEdge : QuadEdge → Fin (P + 1) → ℝ) (nEdge : QuadEdge → Fin (P + 1) → Fin d → ℝ) (dt : ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → Fin (d + 4) → ℝ)
    (uPlus : QuadEdge → Fin (P + 1) → Fin (d + 4) → ℝ) (i j : Fin (P + 1)) : Fin (d + 4) → ℝ :=
  U i j - (dt / (w i * w j * jac i j)) •
    dgsemSpatialResidual w hVol dVolMinus dVolPlus hBnd dBndMinus
      metricXi metricEta JEdge nEdge U uPlus i j

@[simp]
lemma dgsemEulerUpdate_apply {P d : ℕ} (w : Fin (P + 1) → ℝ) (jac : Fin (P + 1) → Fin (P + 1) → ℝ)
    (hVol dVolMinus dVolPlus hBnd dBndMinus :
      (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → Fin (d + 4) → ℝ)
    (metricXi metricEta : Fin (P + 1) → Fin (P + 1) → Fin d → ℝ)
    (JEdge : QuadEdge → Fin (P + 1) → ℝ) (nEdge : QuadEdge → Fin (P + 1) → Fin d → ℝ) (dt : ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → Fin (d + 4) → ℝ)
    (uPlus : QuadEdge → Fin (P + 1) → Fin (d + 4) → ℝ) (i j : Fin (P + 1)) :
    dgsemEulerUpdate w jac hVol dVolMinus dVolPlus hBnd dBndMinus metricXi metricEta JEdge nEdge dt
        U uPlus i j =
      U i j - (dt / (w i * w j * jac i j)) •
        dgsemSpatialResidual w hVol dVolMinus dVolPlus hBnd dBndMinus metricXi metricEta JEdge nEdge
          U uPlus i j := by rfl

/-- Equivalence of eq. (78) and `dgsemEulerUpdate` when `ω_i ω_j J^{ij}_κ ≠ 0` and `Δt ≠ 0`. -/
theorem dgsemFullyDiscrete_iff_eq_eulerUpdate {P d : ℕ}
    {w : Fin (P + 1) → ℝ} {jac : Fin (P + 1) → Fin (P + 1) → ℝ}
    (hMass : ∀ i j : Fin (P + 1), w i * w j * jac i j ≠ 0)
    (hVol dVolMinus dVolPlus hBnd dBndMinus :
      (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → Fin (d + 4) → ℝ)
    (metricXi metricEta : Fin (P + 1) → Fin (P + 1) → Fin d → ℝ)
    (JEdge : QuadEdge → Fin (P + 1) → ℝ) (nEdge : QuadEdge → Fin (P + 1) → Fin d → ℝ)
    {dt : ℝ} (hdt : dt ≠ 0) (U Unext : Fin (P + 1) → Fin (P + 1) → Fin (d + 4) → ℝ)
    (uPlus : QuadEdge → Fin (P + 1) → Fin (d + 4) → ℝ) :
    dgsemFullyDiscrete w jac hVol dVolMinus dVolPlus hBnd dBndMinus metricXi metricEta JEdge nEdge
        dt U Unext uPlus ↔
      Unext = dgsemEulerUpdate w jac hVol dVolMinus dVolPlus hBnd dBndMinus metricXi metricEta JEdge
        nEdge dt U uPlus := by
  rw [dgsemFullyDiscrete_def]; refine ⟨fun h => ?_, fun h => ?_⟩
  · ext i j c; have hc := congrFun (h i j) c
    set m := w i * w j * jac i j; have hm : m ≠ 0 := hMass i j
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul,
      dgsemEulerUpdate_apply] at hc ⊢
    change (m / dt) * (Unext i j c - U i j c) + _ = 0 at hc
    change Unext i j c = U i j c - (dt / m) * _; field_simp [hm, hdt] at hc ⊢; linarith
  · subst h; intro i j; ext c; set m := w i * w j * jac i j; have hm : m ≠ 0 := hMass i j
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul,
      dgsemEulerUpdate_apply]
    change (m / dt) * (U i j c - (dt / m) * _ - U i j c) + _ = 0; field_simp [hm, hdt]; ring

/-- Local Lax–Friedrichs (Rusanov) numerical flux (`main.tex:1547`). -/
def rusanovFlux {d : ℕ} (lam : ℝ) (uMinus uPlus : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    Fin (d + 4) → ℝ :=
  (1 / 2 : ℝ) • (physFluxDot uMinus n + physFluxDot uPlus n) - (lam / 2) • (uPlus - uMinus)

lemma rusanovFlux_def {d : ℕ} (lam : ℝ) (uMinus uPlus : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    rusanovFlux lam uMinus uPlus n = (1 / 2 : ℝ) • (physFluxDot uMinus n + physFluxDot uPlus n) -
      (lam / 2) • (uPlus - uMinus) := by rfl

@[simp]
lemma rusanovFlux_self {d : ℕ} (lam : ℝ) (u : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    rusanovFlux lam u u n = physFluxDot u n := by
  rw [rusanovFlux_def, sub_self, smul_zero, sub_zero, ← two_smul ℝ (physFluxDot u n), smul_smul]
  norm_num

/-- Rusanov flux-averaged intermediate state `1/2 (u^- + u^+) - 1/(2 λ) (f(u^+) - f(u^-))·n`. -/
def rusanovMidState {d : ℕ} (lam : ℝ) (uMinus uPlus : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    Fin (d + 4) → ℝ :=
  (1 / 2 : ℝ) • (uMinus + uPlus) - (1 / (2 * lam)) • (physFluxDot uPlus n - physFluxDot uMinus n)

@[simp]
lemma rusanovMidState_apply {d : ℕ} (lam : ℝ) (uMinus uPlus : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    rusanovMidState lam uMinus uPlus n = (1 / 2 : ℝ) • (uMinus + uPlus) -
      (1 / (2 * lam)) • (physFluxDot uPlus n - physFluxDot uMinus n) := by rfl

lemma rusanovFlux_eq_sub_rusanovMidState {d : ℕ} {lam : ℝ} (hlam : lam ≠ 0)
    (uMinus uPlus : Fin (d + 4) → ℝ) (n : Fin d → ℝ) : rusanovFlux lam uMinus uPlus n =
      physFluxDot uMinus n - lam • (rusanovMidState lam uMinus uPlus n - uMinus) := by
  ext c; simp only [rusanovFlux_def, rusanovMidState_apply, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]; field_simp [hlam]; ring

/-- Carlier–Renac pseudo-equilibrium state `(u^*_κ, λ^*_κ)` on element `κ` (eq. (79)). -/
def IsPseudoEquilibrium {P d : ℕ} (w : Fin (P + 1) → ℝ) (JEdge : QuadEdge → Fin (P + 1) → ℝ)
    (nEdge : QuadEdge → Fin (P + 1) → Fin d → ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → Fin (d + 4) → ℝ) (uStar : Fin (d + 4) → ℝ) (lamStar : ℝ) :
    Prop :=
  0 < lamStar ∧
    (∑ e : QuadEdge, ∑ k : Fin (P + 1),
      (w k * JEdge e k) • rusanovFlux lamStar uStar (edgeState P U e k) (nEdge e k) = 0) ∧
    (∀ e : QuadEdge, ∀ k : Fin (P + 1),
      |minWaveSpeed uStar (nEdge e k)| ≤ lamStar ∧ |maxWaveSpeed uStar (nEdge e k)| ≤ lamStar ∧
      |minWaveSpeed (edgeState P U e k) (nEdge e k)| ≤ lamStar ∧
      |maxWaveSpeed (edgeState P U e k) (nEdge e k)| ≤ lamStar)

lemma IsPseudoEquilibrium_def {P d : ℕ} (w : Fin (P + 1) → ℝ) (JEdge : QuadEdge → Fin (P + 1) → ℝ)
    (nEdge : QuadEdge → Fin (P + 1) → Fin d → ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → Fin (d + 4) → ℝ) (uStar : Fin (d + 4) → ℝ) (lamStar : ℝ) :
    IsPseudoEquilibrium w JEdge nEdge U uStar lamStar = (0 < lamStar ∧
      (∑ e : QuadEdge, ∑ k : Fin (P + 1),
        (w k * JEdge e k) • rusanovFlux lamStar uStar (edgeState P U e k) (nEdge e k) = 0) ∧
      (∀ e : QuadEdge, ∀ k : Fin (P + 1),
        |minWaveSpeed uStar (nEdge e k)| ≤ lamStar ∧ |maxWaveSpeed uStar (nEdge e k)| ≤ lamStar ∧
        |minWaveSpeed (edgeState P U e k) (nEdge e k)| ≤ lamStar ∧
        |maxWaveSpeed (edgeState P U e k) (nEdge e k)| ≤ lamStar)) := by rfl

lemma hllcWaveSpeed_order_left {d : ℕ} {uL uR : Fin (d + 4) → ℝ}
    (huL : Admissible uL) (huR : Admissible uR) (n : Fin d → ℝ) :
    hllcWaveSpeedLeft uL uR n ≤ minWaveSpeed uL n ∧ minWaveSpeed uL n < maxWaveSpeed uL n := by
  rw [minWaveSpeed_def, maxWaveSpeed_def, ← normalVel_def]
  exact ⟨hllcWaveSpeedLeft_le_minWaveSpeed huL huR n, by linarith [huL.soundSpeed_pos]⟩

lemma hllcWaveSpeed_order_right {d : ℕ} {uL uR : Fin (d + 4) → ℝ}
    (huL : Admissible uL) (huR : Admissible uR) (n : Fin d → ℝ) :
    minWaveSpeed uR n < maxWaveSpeed uR n ∧ maxWaveSpeed uR n ≤ hllcWaveSpeedRight uL uR n := by
  rw [minWaveSpeed_def, maxWaveSpeed_def, ← normalVel_def]
  exact ⟨by linarith [huR.soundSpeed_pos], maxWaveSpeed_le_hllcWaveSpeedRight huL huR n⟩

lemma abs_hllcStarSpeed_le_max {d : ℕ} {uL uR : Fin (d + 4) → ℝ}
    (huL : Admissible uL) (huR : Admissible uR) (n : Fin d → ℝ) :
    let sL := hllcWaveSpeedLeft uL uR n; let sR := hllcWaveSpeedRight uL uR n
    |hllcStarSpeed uL uR n sL sR| ≤ max |sL| |sR| := by
  dsimp only; have hint := hllcStarSpeed_interlacing huL huR n; rw [abs_le]
  exact ⟨by linarith [neg_abs_le (hllcWaveSpeedLeft uL uR n),
      le_max_left |hllcWaveSpeedLeft uL uR n| |hllcWaveSpeedRight uL uR n|],
    le_trans hint.2.le (le_trans (le_abs_self _) (le_max_right _ _))⟩

/-! ### Section 6.2.2: Boundary Geometric Conservation & Carlier–Renac Eq. (79) -/

private lemma sum_weight_mul_gllDiffMatrix_col {P : ℕ} (w : Fin (P + 1) → ℝ)
    (hSBP : ∀ k l : Fin (P + 1), w k * gllDiffMatrix P k l + w l * gllDiffMatrix P l k =
      (if k = Fin.last P ∧ l = Fin.last P then 1 else 0) - (if k = 0 ∧ l = 0 then 1 else 0))
    (k : Fin (P + 1)) : ∑ i : Fin (P + 1), w i * gllDiffMatrix P i k =
      (if k = Fin.last P then 1 else 0) - (if k = 0 then 1 else 0) := by
  have h1 : ∀ i, w i * gllDiffMatrix P i k = ((if i = Fin.last P ∧ k = Fin.last P then 1 else 0) -
      (if i = 0 ∧ k = 0 then 1 else 0)) - w k * gllDiffMatrix P k i :=
        fun i => by linarith [hSBP i k]
  simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_gllDiffMatrix_row, mul_zero, sub_zero]
  congr 1 <;> [by_cases hk : k = Fin.last P <;> simp [hk]; by_cases hk : k = 0 <;> simp [hk]]

private lemma sbp_line_sum {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (hSBP : ∀ k l : Fin (P + 1), w k * gllDiffMatrix P k l + w l * gllDiffMatrix P l k =
      (if k = Fin.last P ∧ l = Fin.last P then 1 else 0) - (if k = 0 ∧ l = 0 then 1 else 0))
    (M : Fin (P + 1) → Fin (P + 1) → Fin d → ℝ) :
    (∑ i, ∑ j, ∑ k, (w i * w j * gllDiffMatrix P i k) • M k j) =
      ∑ j, (w j • M (Fin.last P) j - w j • M 0 j) := by
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_; rw [Finset.sum_comm]
  have hIn : ∀ k, (∑ i, (w i * w j * gllDiffMatrix P i k) • M k j) =
      ((if k = Fin.last P then (1 : ℝ) else 0) - (if k = 0 then 1 else 0)) • (w j • M k j) :=
    fun k => by
      have hF : ∀ i, (w i * w j * gllDiffMatrix P i k) • M k j =
          (w i * gllDiffMatrix P i k) • (w j • M k j) := fun i => by rw [smul_smul]; ring_nf
      simp_rw [hF, ← Finset.sum_smul, sum_weight_mul_gllDiffMatrix_col w hSBP k]
  simp_rw [hIn, sub_smul, Finset.sum_sub_distrib]; simp

/-- Discrete boundary geometric conservation law `∑_{e,k} ω_k J_e^k n_e^k = 0`. -/
theorem sum_edge_weighted_normal_eq_zero {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (hSBP : ∀ k l : Fin (P + 1), w k * gllDiffMatrix P k l + w l * gllDiffMatrix P l k =
      (if k = Fin.last P ∧ l = Fin.last P then 1 else 0) - (if k = 0 ∧ l = 0 then 1 else 0))
    (metricXi metricEta : Fin (P + 1) → Fin (P + 1) → Fin d → ℝ)
    (JEdge : QuadEdge → Fin (P + 1) → ℝ) (nEdge : QuadEdge → Fin (P + 1) → Fin d → ℝ)
    (hLink : EdgeMetricLink metricXi metricEta JEdge nEdge)
    (hMet20 : ∀ i j : Fin (P + 1), ∑ k : Fin (P + 1),
      (gllDiffMatrix P i k • metricXi k j + gllDiffMatrix P j k • metricEta i k) = 0) :
    ∑ e : QuadEdge, ∑ k : Fin (P + 1), (w k * JEdge e k) • nEdge e k = 0 := by
  rcases hLink with ⟨hLinkXi, hLinkEta⟩
  have hTriple : (∑ i, ∑ j, ∑ k, (w i * w j) • (gllDiffMatrix P i k • metricXi k j +
      gllDiffMatrix P j k • metricEta i k)) = 0 := Finset.sum_eq_zero fun i _ =>
    Finset.sum_eq_zero fun j _ => by rw [← Finset.smul_sum, hMet20 i j, smul_zero]
  simp_rw [smul_add, Finset.sum_add_distrib, smul_smul] at hTriple
  have hXi : (∑ i, ∑ j, ∑ k, (w i * w j * gllDiffMatrix P i k) • metricXi k j) =
      ∑ j, ((w j * JEdge .xiPos j) • nEdge .xiPos j + (w j * JEdge .xiNeg j) • nEdge .xiNeg j) := by
    rw [sbp_line_sum w hSBP metricXi]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [(hLinkXi j).1, (hLinkXi j).2, smul_neg, sub_neg_eq_add, smul_smul, smul_smul]
  have hEta : (∑ i, ∑ j, ∑ k, (w i * w j * gllDiffMatrix P j k) • metricEta i k) =
      ∑ i, ((w i * JEdge .etaPos i) • nEdge .etaPos i +
        (w i * JEdge .etaNeg i) • nEdge .etaNeg i) := by
    have hSwap : (∑ i, ∑ j, ∑ k, (w i * w j * gllDiffMatrix P j k) • metricEta i k) =
        ∑ j, ∑ i, ∑ k, (w j * w i * gllDiffMatrix P j k) • metricEta i k := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by rw [mul_comm (w i)]
    rw [hSwap, sbp_line_sum w hSBP (fun k i => metricEta i k)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hLinkEta i).1, (hLinkEta i).2, smul_neg, sub_neg_eq_add, smul_smul, smul_smul]
  rw [hXi, hEta] at hTriple; rw [sum_quadEdge]
  simp_rw [Finset.sum_add_distrib] at hTriple ⊢; rw [← hTriple]; abel

/-- Boundary integral of a constant-state normal flux vanishes:
`∑_{e,k} ω_k J_e^k f(u) · n_e^k = 0`. -/
theorem sum_edge_physFluxDot_const_eq_zero {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (hSBP : ∀ k l : Fin (P + 1), w k * gllDiffMatrix P k l + w l * gllDiffMatrix P l k =
      (if k = Fin.last P ∧ l = Fin.last P then 1 else 0) - (if k = 0 ∧ l = 0 then 1 else 0))
    (metricXi metricEta : Fin (P + 1) → Fin (P + 1) → Fin d → ℝ)
    (JEdge : QuadEdge → Fin (P + 1) → ℝ) (nEdge : QuadEdge → Fin (P + 1) → Fin d → ℝ)
    (hLink : EdgeMetricLink metricXi metricEta JEdge nEdge)
    (hMet20 : ∀ i j : Fin (P + 1), ∑ k : Fin (P + 1),
      (gllDiffMatrix P i k • metricXi k j + gllDiffMatrix P j k • metricEta i k) = 0)
    (u : Fin (d + 4) → ℝ) :
    ∑ e : QuadEdge, ∑ k : Fin (P + 1), (w k * JEdge e k) • physFluxDot u (nEdge e k) = 0 := by
  have hNorm := sum_edge_weighted_normal_eq_zero w hSBP metricXi metricEta JEdge nEdge hLink hMet20
  ext c; simp only [physFluxDot_def, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
  have h1 : (∑ e, ∑ k, w k * JEdge e k * ∑ dir, nEdge e k dir * physFlux dir u c) =
      ∑ dir, (∑ e, ∑ k, w k * JEdge e k * nEdge e k dir) * physFlux dir u c := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_congr rfl fun e _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun dir _ => ?_; simp_rw [← mul_assoc, ← Finset.sum_mul]
  rw [h1]; exact Finset.sum_eq_zero fun dir _ => by
    have hDir := congrFun hNorm dir
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hDir; rw [hDir,
      zero_mul]

/-- Closed-form characterization of the Carlier–Renac pseudo-equilibrium equation (79). -/
theorem pseudoEquilibrium_char {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (hSBP : ∀ k l : Fin (P + 1), w k * gllDiffMatrix P k l + w l * gllDiffMatrix P l k =
      (if k = Fin.last P ∧ l = Fin.last P then 1 else 0) - (if k = 0 ∧ l = 0 then 1 else 0))
    (metricXi metricEta : Fin (P + 1) → Fin (P + 1) → Fin d → ℝ)
    (JEdge : QuadEdge → Fin (P + 1) → ℝ) (nEdge : QuadEdge → Fin (P + 1) → Fin d → ℝ)
    (hLink : EdgeMetricLink metricXi metricEta JEdge nEdge)
    (hMet20 : ∀ i j : Fin (P + 1), ∑ k : Fin (P + 1),
      (gllDiffMatrix P i k • metricXi k j + gllDiffMatrix P j k • metricEta i k) = 0)
    (hS : (∑ e : QuadEdge, ∑ k : Fin (P + 1), w k * JEdge e k) ≠ 0)
    (U : Fin (P + 1) → Fin (P + 1) → Fin (d + 4) → ℝ)
    (uStar : Fin (d + 4) → ℝ) {lamStar : ℝ} (hlam : lamStar ≠ 0) :
    (∑ e : QuadEdge, ∑ k : Fin (P + 1),
      (w k * JEdge e k) • rusanovFlux lamStar uStar (edgeState P U e k) (nEdge e k) = 0) ↔
      uStar = (1 / ∑ e : QuadEdge, ∑ k : Fin (P + 1), w k * JEdge e k) •
        ∑ e : QuadEdge, ∑ k : Fin (P + 1), (w k * JEdge e k) •
          (edgeState P U e k - (1 / lamStar) • physFluxDot (edgeState P U e k) (nEdge e k)) := by
  set S := ∑ e : QuadEdge, ∑ k : Fin (P + 1), w k * JEdge e k
  have hConst := sum_edge_physFluxDot_const_eq_zero w hSBP metricXi metricEta JEdge nEdge
    hLink hMet20 uStar
  have hSumEq : (∑ e, ∑ k, (w k * JEdge e k) •
      rusanovFlux lamStar uStar (edgeState P U e k) (nEdge e k)) =
      (S * lamStar / 2) • uStar - (lamStar / 2) • ∑ e, ∑ k, (w k * JEdge e k) •
        (edgeState P U e k - (1 / lamStar) • physFluxDot (edgeState P U e k) (nEdge e k)) := by
    ext c; have hcConst := congrFun hConst c
    simp only [rusanovFlux_def, Finset.sum_apply, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hcConst ⊢
    have hId : (∑ e, ∑ k, w k * JEdge e k * ((1 / 2 : ℝ) * (physFluxDot uStar (nEdge e k) c +
          physFluxDot (edgeState P U e k) (nEdge e k) c) -
          (lamStar / 2) * (edgeState P U e k c - uStar c))) =
        (1 / 2 : ℝ) * (∑ e, ∑ k, w k * JEdge e k * physFluxDot uStar (nEdge e k) c) +
        S * (lamStar / 2) * uStar c - (lamStar / 2) * (∑ e, ∑ k, w k * JEdge e k *
          (edgeState P U e k c -
            (1 / lamStar) * physFluxDot (edgeState P U e k) (nEdge e k) c)) := by
      simp_rw [S, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun k _ => ?_
      field_simp [hlam]; ring
    rw [hId, hcConst]; ring
  rw [hSumEq, sub_eq_zero]; refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := congrArg ((2 / (S * lamStar)) • ·) h
    rwa [smul_smul, smul_smul, show (2 / (S * lamStar)) * (S * lamStar / 2) = 1 by
      field_simp [hS, hlam], one_smul, show (2 / (S * lamStar)) * (lamStar / 2) = 1 / S by
      field_simp [hS, hlam]] at h1
  · rw [h, smul_smul, show (S * lamStar / 2) * (1 / S) = lamStar / 2 by field_simp [hS]]

private lemma pInf_le_div_of_bounds {d : ℕ} {u : Fin (d + 4) → ℝ} {mΓ mPi MPi : ℝ}
    (hmΓ : 0 < mΓ) (hΓ : mΓ ≤ gammaParam u) (hmPi : 0 ≤ mPi)
    (hPi1 : mPi ≤ piParam u) (hPi2 : piParam u ≤ MPi) : pInf u ≤ MPi / (mΓ + 1) := by
  rw [pInf_def, pInfOfParams_def]
  exact div_le_div₀ (le_trans (le_trans hmPi hPi1) hPi2) hPi2 (by positivity) (by linarith)

private lemma convex_comb_gt {ι : Type*} {t : Finset ι} {α g : ι → ℝ} {c : ℝ}
    (hα : ∀ i ∈ t, 0 ≤ α i) (hsum : ∑ i ∈ t, α i = 1) (hg : ∀ i ∈ t, c < g i) :
    c < ∑ i ∈ t, α i * g i := by
  have hne : ∃ i ∈ t, α i ≠ 0 := by
    by_contra hall; push Not at hall; linarith [Finset.sum_eq_zero fun i hi => hall i hi]
  rcases hne with ⟨i₀, hi₀, hαi₀⟩
  have hle : α i₀ * (g i₀ - c) ≤ ∑ i ∈ t, α i * (g i - c) :=
    Finset.single_le_sum (fun i hi => mul_nonneg (hα i hi) (sub_nonneg.mpr (hg i hi).le)) hi₀
  have hdecomp : ∑ i ∈ t, α i * (g i - c) = (∑ i ∈ t, α i * g i) - c := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
  linarith [mul_pos (lt_of_le_of_ne (hα i₀ hi₀) hαi₀.symm) (sub_pos.mpr (hg i₀ hi₀))]

private lemma convex_comb_mem_Icc {ι : Type*} {t : Finset ι} {α g : ι → ℝ} {a b : ℝ}
    (hα : ∀ i ∈ t, 0 ≤ α i) (hsum : ∑ i ∈ t, α i = 1) (hg : ∀ i ∈ t, a ≤ g i ∧ g i ≤ b) :
    a ≤ ∑ i ∈ t, α i * g i ∧ ∑ i ∈ t, α i * g i ≤ b := by
  refine ⟨?_, ?_⟩
  · have h1 := Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hg i hi).1 (hα i hi)
    rwa [← Finset.sum_mul, hsum, one_mul] at h1
  · have h2 := Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hg i hi).2 (hα i hi)
    rwa [← Finset.sum_mul, hsum, one_mul] at h2

private lemma continuousAt_finset_sum_real {X : Type*} [TopologicalSpace X] {ι : Type*}
    (s : Finset ι) (f : ι → X → ℝ) (x : X) (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y => ∑ i ∈ s, f i y) x := by
  induction s using Finset.cons_induction with
  | empty => simp [continuousAt_const]
  | cons a s _ ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))

private lemma continuousAt_internalEnergyDensity {d : ℕ} {u : Fin (d + 4) → ℝ}
    (hρ : density u ≠ 0) : ContinuousAt (internalEnergyDensity (d := d)) u := by
  have hEq : internalEnergyDensity (d := d) = fun x => x ⟨d + 1, by omega⟩ -
      (∑ i : Fin d, (x ⟨i.1 + 1, by omega⟩) ^ 2) / (2 * x ⟨0, Nat.zero_lt_succ (d + 3)⟩) := by
    ext x; rw [internalEnergyDensity_def, totalEnergy_def, density_def]; simp only [momentum_def]
  rw [hEq, density_def] at *
  exact (continuous_apply (⟨d + 1, by omega⟩ : Fin (d + 4))).continuousAt.sub
    (ContinuousAt.div (continuousAt_finset_sum_real Finset.univ _ u fun i _ =>
      (continuous_apply (⟨i.1 + 1, by omega⟩ : Fin (d + 4))).continuousAt.pow 2)
      (continuousAt_const.mul (continuous_apply (0 : Fin (d + 4))).continuousAt)
      (mul_ne_zero two_ne_zero hρ))

private lemma continuousAt_waveSpeeds {d : ℕ} {u : Fin (d + 4) → ℝ} (hu : Admissible u)
    (n : Fin d → ℝ) :
    ContinuousAt (fun x => minWaveSpeed x n) u ∧ ContinuousAt (fun x => maxWaveSpeed x n) u := by
  have hDensEq : density (d := d) = fun x => x ⟨0, Nat.zero_lt_succ (d + 3)⟩ := funext density_def
  have hVelEq : (fun x : Fin (d + 4) → ℝ => velocity x ⬝ᵥ n) =
      fun x => ∑ i : Fin d, (x ⟨i.1 + 1, by omega⟩ / x ⟨0, Nat.zero_lt_succ (d + 3)⟩) * n i := by
    ext x; simp only [dotProduct, velocity_def, momentum_def, density_def]
  have hVel : ContinuousAt (fun x => velocity x ⬝ᵥ n) u :=
    hVelEq ▸ continuousAt_finset_sum_real Finset.univ _ u fun i _ =>
      ((continuous_apply (⟨i.1 + 1, by omega⟩ : Fin (d + 4))).continuousAt.div
        (continuous_apply (0 : Fin (d + 4))).continuousAt
        (by simpa [hDensEq] using hu.density_ne_zero)).mul continuousAt_const
  have hGammaEq : gamma (d := d) = fun x => 1 + (x ⟨d + 2, by omega⟩)⁻¹ :=
    funext fun x => by simp only [gamma_def, gammaOfGamma_def, gammaParam_def]
  have hGamma : ContinuousAt (gamma (d := d)) u :=
    hGammaEq ▸ continuousAt_const.add ((continuous_apply (⟨d + 2, by omega⟩ :
      Fin (d + 4))).continuousAt.inv₀ (by simpa [gammaParam_def] using hu.gammaParam_ne_zero))
  have hPInfEq : pInf (d := d) = fun x => x ⟨d + 3, by omega⟩ / (x ⟨d + 2, by omega⟩ + 1) :=
    funext fun x => by simp only [pInf_def, pInfOfParams_def, gammaParam_def, piParam_def]
  have hPInf : ContinuousAt (pInf (d := d)) u :=
    hPInfEq ▸ (continuous_apply (⟨d + 3, by omega⟩ : Fin (d + 4))).continuousAt.div
      ((continuous_apply (⟨d + 2, by omega⟩ : Fin (d + 4))).continuousAt.add continuousAt_const)
      (by simpa [gammaParam_def] using hu.gammaParam_add_one_pos.ne')
  have hSound : ContinuousAt (soundSpeed (d := d)) u :=
    (funext soundSpeed_def) ▸ Real.continuous_sqrt.continuousAt.comp
      (((hGamma.mul (hGamma.sub continuousAt_const)).mul
        ((continuousAt_internalEnergyDensity hu.density_ne_zero).sub hPInf)).div
        (hDensEq ▸ (continuous_apply (0 : Fin (d + 4))).continuousAt) hu.density_ne_zero)
  exact ⟨(funext fun x => minWaveSpeed_def x n) ▸ hVel.sub hSound,
    (funext fun x => maxWaveSpeed_def x n) ▸ hVel.add hSound⟩

/-- Existence of Carlier–Renac pseudo-equilibrium states `(u^*_κ, λ^*_κ) ∈ Ω_GM` and Rusanov
flux-averaged intermediate states in `Ω_GM` under uniform EOS bounds (`main.tex:1542`). -/
theorem exists_pseudoEquilibrium_of_upper_pInf {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (hSBP : ∀ k l : Fin (P + 1), w k * gllDiffMatrix P k l + w l * gllDiffMatrix P l k =
      (if k = Fin.last P ∧ l = Fin.last P then 1 else 0) - (if k = 0 ∧ l = 0 then 1 else 0))
    (metricXi metricEta : Fin (P + 1) → Fin (P + 1) → Fin d → ℝ)
    (JEdge : QuadEdge → Fin (P + 1) → ℝ) (nEdge : QuadEdge → Fin (P + 1) → Fin d → ℝ)
    (hLink : EdgeMetricLink metricXi metricEta JEdge nEdge)
    (hMet20 : ∀ i j : Fin (P + 1), ∑ k : Fin (P + 1),
      (gllDiffMatrix P i k • metricXi k j + gllDiffMatrix P j k • metricEta i k) = 0)
    (hw : ∀ k : Fin (P + 1), 0 ≤ w k) (hJEdge : ∀ e : QuadEdge, ∀ k : Fin (P + 1), 0 ≤ JEdge e k)
    (hS : 0 < ∑ e : QuadEdge, ∑ k : Fin (P + 1), w k * JEdge e k)
    {mΓ MΓ mPi MPi : ℝ} (hmΓ : 0 < mΓ) (hmPi : 0 ≤ mPi)
    (U : Fin (P + 1) → Fin (P + 1) → Fin (d + 4) → ℝ)
    (hBnd : ∀ e : QuadEdge, ∀ k : Fin (P + 1), let u := edgeState P U e k
      0 < density u ∧ MPi / (mΓ + 1) < internalEnergyDensity u ∧
        mΓ ≤ gammaParam u ∧ gammaParam u ≤ MΓ ∧ mPi ≤ piParam u ∧ piParam u ≤ MPi) :
    ∃ uStar : Fin (d + 4) → ℝ, ∃ lamStar : ℝ,
      Admissible uStar ∧ 0 < density uStar ∧ MPi / (mΓ + 1) < internalEnergyDensity uStar ∧
      mΓ ≤ gammaParam uStar ∧ gammaParam uStar ≤ MΓ ∧ mPi ≤ piParam uStar ∧ piParam uStar ≤ MPi ∧
      IsPseudoEquilibrium w JEdge nEdge U uStar lamStar ∧
      ∀ e : QuadEdge, ∀ k : Fin (P + 1),
        let uMid := (1 / 2 : ℝ) • (uStar + edgeState P U e k) - (1 / (2 * lamStar)) •
          (physFluxDot (edgeState P U e k) (nEdge e k) - physFluxDot uStar (nEdge e k))
        Admissible uMid ∧ 0 < density uMid ∧ MPi / (mΓ + 1) < internalEnergyDensity uMid ∧
          mΓ ≤ gammaParam uMid ∧ gammaParam uMid ≤ MΓ ∧
          mPi ≤ piParam uMid ∧ piParam uMid ≤ MPi := by
  set S := ∑ e : QuadEdge, ∑ k : Fin (P + 1), w k * JEdge e k
  let α : QuadEdge × Fin (P + 1) → ℝ := fun ek => (w ek.2 * JEdge ek.1 ek.2) / S
  let uAvg : Fin (d + 4) → ℝ := ∑ ek, α ek • edgeState P U ek.1 ek.2
  let δ : Fin (d + 4) → ℝ := ∑ ek, α ek • physFluxDot (edgeState P U ek.1 ek.2) (nEdge ek.1 ek.2)
  have hα_nn : ∀ ek ∈ (Finset.univ : Finset (QuadEdge × Fin (P + 1))), 0 ≤ α ek :=
    fun ek _ => div_nonneg (mul_nonneg (hw ek.2) (hJEdge ek.1 ek.2)) hS.le
  have hα_sum : ∑ ek ∈ (Finset.univ : Finset (QuadEdge × Fin (P + 1))), α ek = 1 := by
    simp_rw [α, ← Finset.sum_div, Fintype.sum_prod_type]; exact div_self hS.ne'
  have hρAvg : 0 < density uAvg := by
    simp only [uAvg, density_sum, density_smul]
    exact convex_comb_gt hα_nn hα_sum fun ek _ => (hBnd ek.1 ek.2).1
  have heAvg : MPi / (mΓ + 1) < internalEnergyDensity uAvg := by
    have hConc := (concaveOn_internalEnergyDensity d).le_map_sum hα_nn hα_sum
      (fun ek _ => (hBnd ek.1 ek.2).1)
    simp only [smul_eq_mul] at hConc
    exact lt_of_lt_of_le (convex_comb_gt hα_nn hα_sum fun ek _ => (hBnd ek.1 ek.2).2.1) hConc
  have hΓAvg : mΓ ≤ gammaParam uAvg ∧ gammaParam uAvg ≤ MΓ := by
    simp only [uAvg, gammaParam_sum, gammaParam_smul]
    exact convex_comb_mem_Icc hα_nn hα_sum fun ek _ =>
      ⟨(hBnd ek.1 ek.2).2.2.1, (hBnd ek.1 ek.2).2.2.2.1⟩
  have hPiAvg : mPi ≤ piParam uAvg ∧ piParam uAvg ≤ MPi := by
    simp only [uAvg, piParam_sum, piParam_smul]
    exact convex_comb_mem_Icc hα_nn hα_sum fun ek _ =>
      ⟨(hBnd ek.1 ek.2).2.2.2.2.1, (hBnd ek.1 ek.2).2.2.2.2.2⟩
  have huAvgAdm : Admissible uAvg := admissible_iff.2 ⟨hρAvg,
    lt_of_le_of_lt (pInf_le_div_of_bounds hmΓ hΓAvg.1 hmPi hPiAvg.1 hPiAvg.2) heAvg,
    lt_of_lt_of_le hmΓ hΓAvg.1, le_trans hmPi hPiAvg.1⟩
  have hγδ : gammaParam δ = 0 := by
    simp [δ, gammaParam_sum, gammaParam_smul, gammaParam_physFluxDot]
  have hPiδ : piParam δ = 0 := by simp [δ, piParam_sum, piParam_smul, piParam_physFluxDot]
  let uStarOf : ℝ → Fin (d + 4) → ℝ := fun lam => uAvg - lam⁻¹ • δ
  have huStarTendsto : Tendsto uStarOf atTop (𝓝 uAvg) := by
    simpa [uStarOf] using tendsto_const_nhds.sub ((tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const δ)
  have hDensEq : density (d := d) = fun x => x ⟨0, Nat.zero_lt_succ (d + 3)⟩ := funext density_def
  have hEvWaves : ∀ᶠ lam : ℝ in atTop, ∀ e : QuadEdge, ∀ k : Fin (P + 1),
      |minWaveSpeed (uStarOf lam) (nEdge e k)| ≤ lam ∧
      |maxWaveSpeed (uStarOf lam) (nEdge e k)| ≤ lam ∧
      |minWaveSpeed (edgeState P U e k) (nEdge e k)| ≤ lam ∧
      |maxWaveSpeed (edgeState P U e k) (nEdge e k)| ≤ lam := by
    rw [Filter.eventually_all]; intro e; rw [Filter.eventually_all]; intro k
    obtain ⟨hcMin, hcMax⟩ := continuousAt_waveSpeeds huAvgAdm (nEdge e k)
    filter_upwards
      [((continuous_abs.continuousAt.comp hcMin).tendsto.comp huStarTendsto).eventually
        (eventually_lt_nhds (lt_add_one _)),
       ((continuous_abs.continuousAt.comp hcMax).tendsto.comp huStarTendsto).eventually
        (eventually_lt_nhds (lt_add_one _)),
       eventually_ge_atTop (max (|minWaveSpeed uAvg (nEdge e k)| + 1)
         (|maxWaveSpeed uAvg (nEdge e k)| + 1)),
       eventually_ge_atTop (max |minWaveSpeed (edgeState P U e k) (nEdge e k)|
         |maxWaveSpeed (edgeState P U e k) (nEdge e k)|)] with lam hl1 hl2 hl3 hl4
    exact ⟨hl1.le.trans ((le_max_left _ _).trans hl3), hl2.le.trans ((le_max_right _ _).trans hl3),
      (le_max_left _ _).trans hl4, (le_max_right _ _).trans hl4⟩
  have hEvMid : ∀ᶠ lam : ℝ in atTop, ∀ e : QuadEdge, ∀ k : Fin (P + 1),
      let uMid := (1 / 2 : ℝ) • (uStarOf lam + edgeState P U e k) - (1 / (2 * lam)) •
        (physFluxDot (edgeState P U e k) (nEdge e k) - physFluxDot (uStarOf lam) (nEdge e k))
      0 < density uMid ∧ MPi / (mΓ + 1) < internalEnergyDensity uMid := by
    rw [Filter.eventually_all]; intro e; rw [Filter.eventually_all]; intro k
    set uEk := edgeState P U e k; set mAvg := (1 / 2 : ℝ) • (uAvg + uEk)
    have hρm : 0 < density mAvg := by
      simp only [mAvg, density_smul, density_add]; linarith [(hBnd e k).1]
    have hem : MPi / (mΓ + 1) < internalEnergyDensity mAvg := by
      have hJ := (concaveOn_internalEnergyDensity d).2 hρAvg (hBnd e k).1
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2) (by ring)
      have hmEq : (1 / 2 : ℝ) • uAvg + (1 - (1 / 2 : ℝ)) • uEk = mAvg := by
        simp only [mAvg, smul_add]; norm_num
      simp only [smul_eq_mul] at hJ; rw [hmEq] at hJ; linarith [(hBnd e k).2.1]
    have hFluxCont : ContinuousAt (fun x => physFluxDot x (nEdge e k)) uAvg :=
      (hasFDerivAt_physFluxDot hρAvg.ne' huAvgAdm.gammaParam_ne_zero (nEdge e k)).continuousAt
    have hInv2 : Tendsto (fun lam : ℝ => (1 : ℝ) / (2 * lam)) atTop (𝓝 0) := by
      have h : (fun lam : ℝ => (1 : ℝ) / (2 * lam)) = fun lam => lam⁻¹ * (2 : ℝ)⁻¹ := by ext; ring
      rw [h]; simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).mul (tendsto_const_nhds (x :=
        (2 : ℝ)⁻¹))
    have hMidT : Tendsto (fun lam => (1 / 2 : ℝ) • (uStarOf lam + uEk) - (1 / (2 * lam)) •
        (physFluxDot uEk (nEdge e k) - physFluxDot (uStarOf lam) (nEdge e k))) atTop (𝓝 mAvg) := by
      have hmEq2 : (1 / 2 : ℝ) • (uAvg + uEk) - (0 : Fin (d + 4) → ℝ) = mAvg := by simp [mAvg]
      exact hmEq2 ▸ ((tendsto_const_nhds (x := (1 / 2 : ℝ))).smul
        (huStarTendsto.add (tendsto_const_nhds (x := uEk)))).sub
        (by simpa using hInv2.smul (tendsto_const_nhds.sub (hFluxCont.tendsto.comp huStarTendsto)))
    have hDensCont : ContinuousAt (density (d := d)) mAvg :=
      hDensEq ▸ (continuous_apply (0 : Fin (d + 4))).continuousAt
    exact ((hDensCont.tendsto.comp hMidT).eventually (eventually_gt_nhds hρm)).and
      (((continuousAt_internalEnergyDensity hρm.ne').tendsto.comp hMidT).eventually
        (eventually_gt_nhds hem))
  have hDensAvg : ContinuousAt (density (d := d)) uAvg :=
    hDensEq ▸ (continuous_apply (0 : Fin (d + 4))).continuousAt
  obtain ⟨lamStar, hlamPos, hρStar, heStar, hWaves, hMid⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (((hDensAvg.tendsto.comp huStarTendsto).eventually (eventually_gt_nhds hρAvg)).and
    (((continuousAt_internalEnergyDensity hρAvg.ne').tendsto.comp huStarTendsto).eventually
      (eventually_gt_nhds heAvg) |>.and (hEvWaves.and hEvMid)))).exists
  set uStar := uStarOf lamStar
  have hΓStar : mΓ ≤ gammaParam uStar ∧ gammaParam uStar ≤ MΓ := by
    simpa [uStar, uStarOf, hγδ] using hΓAvg
  have hPiStar : mPi ≤ piParam uStar ∧ piParam uStar ≤ MPi := by
    simpa [uStar, uStarOf, hPiδ] using hPiAvg
  have huStarAdm : Admissible uStar := admissible_iff.2 ⟨hρStar,
    lt_of_le_of_lt (pInf_le_div_of_bounds hmΓ hΓStar.1 hmPi hPiStar.1 hPiStar.2) heStar,
    lt_of_lt_of_le hmΓ hΓStar.1, le_trans hmPi hPiStar.1⟩
  have hBal :
      ∑ e, ∑ k, (w k * JEdge e k) • rusanovFlux lamStar uStar (edgeState P U e k) (nEdge e k) =
        0 := by
    rw [pseudoEquilibrium_char w hSBP metricXi metricEta JEdge nEdge hLink hMet20 hS.ne' U uStar
      hlamPos.ne']
    simp only [uStar, uStarOf, δ, uAvg, α]; ext c
    simp only [Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
    simp_rw [Finset.mul_sum]; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_; ring
  refine ⟨uStar, lamStar, huStarAdm, hρStar, heStar, hΓStar.1, hΓStar.2, hPiStar.1, hPiStar.2,
    ⟨hlamPos, hBal, hWaves⟩, fun e k => ?_⟩
  rcases hMid e k with ⟨hρM, heM⟩
  set uM := (1 / 2 : ℝ) • (uStar + edgeState P U e k) - (1 / (2 * lamStar)) •
    (physFluxDot (edgeState P U e k) (nEdge e k) - physFluxDot uStar (nEdge e k))
  have hEOSM : mΓ ≤ gammaParam uM ∧ gammaParam uM ≤ MΓ ∧ mPi ≤ piParam uM ∧ piParam uM ≤ MPi := by
    simp only [uM, gammaParam_sub, gammaParam_smul, gammaParam_add, gammaParam_physFluxDot,
      piParam_sub, piParam_smul, piParam_add, piParam_physFluxDot, sub_zero, mul_zero]
    exact ⟨by linarith [hΓStar.1, (hBnd e k).2.2.1], by linarith [hΓStar.2, (hBnd e k).2.2.2.1],
      by linarith [hPiStar.1, (hBnd e k).2.2.2.2.1], by linarith [hPiStar.2, (hBnd e k).2.2.2.2.2]⟩
  exact ⟨admissible_iff.2 ⟨hρM,
    lt_of_le_of_lt (pInf_le_div_of_bounds hmΓ hEOSM.1 hmPi hEOSM.2.2.1 hEOSM.2.2.2) heM,
    lt_of_lt_of_le hmΓ hEOSM.1, le_trans hmPi hEOSM.2.2.1⟩,
    hρM, heM, hEOSM.1, hEOSM.2.1, hEOSM.2.2.1, hEOSM.2.2.2⟩

/-- Existence of Carlier–Renac pseudo-equilibrium states `(u^*_κ, λ^*_κ)` and Rusanov intermediate
states in `purePhaseSet d Γ₀ pi₀` whenever all boundary traces lie in `purePhaseSet d Γ₀ pi₀`. -/
theorem exists_pseudoEquilibrium_purePhase {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (hSBP : ∀ k l : Fin (P + 1), w k * gllDiffMatrix P k l + w l * gllDiffMatrix P l k =
      (if k = Fin.last P ∧ l = Fin.last P then 1 else 0) - (if k = 0 ∧ l = 0 then 1 else 0))
    (metricXi metricEta : Fin (P + 1) → Fin (P + 1) → Fin d → ℝ)
    (JEdge : QuadEdge → Fin (P + 1) → ℝ) (nEdge : QuadEdge → Fin (P + 1) → Fin d → ℝ)
    (hLink : EdgeMetricLink metricXi metricEta JEdge nEdge)
    (hMet20 : ∀ i j : Fin (P + 1), ∑ k : Fin (P + 1),
      (gllDiffMatrix P i k • metricXi k j + gllDiffMatrix P j k • metricEta i k) = 0)
    (hw : ∀ k : Fin (P + 1), 0 ≤ w k) (hJEdge : ∀ e : QuadEdge, ∀ k : Fin (P + 1), 0 ≤ JEdge e k)
    (hS : 0 < ∑ e : QuadEdge, ∑ k : Fin (P + 1), w k * JEdge e k)
    {Γ₀ pi₀ : ℝ} (hΓ₀ : 0 < Γ₀) (hpi₀ : 0 ≤ pi₀)
    (U : Fin (P + 1) → Fin (P + 1) → Fin (d + 4) → ℝ)
    (hBnd : ∀ e : QuadEdge, ∀ k : Fin (P + 1), edgeState P U e k ∈ purePhaseSet d Γ₀ pi₀) :
    ∃ uStar ∈ purePhaseSet d Γ₀ pi₀, ∃ lamStar : ℝ,
      IsPseudoEquilibrium w JEdge nEdge U uStar lamStar ∧
      ∀ e : QuadEdge, ∀ k : Fin (P + 1),
        (1 / 2 : ℝ) • (uStar + edgeState P U e k) - (1 / (2 * lamStar)) •
          (physFluxDot (edgeState P U e k) (nEdge e k) - physFluxDot uStar (nEdge e k)) ∈
          purePhaseSet d Γ₀ pi₀ := by
  have hBnd' : ∀ e : QuadEdge, ∀ k : Fin (P + 1), let u := edgeState P U e k
      0 < density u ∧ pi₀ / (Γ₀ + 1) < internalEnergyDensity u ∧
        Γ₀ ≤ gammaParam u ∧ gammaParam u ≤ Γ₀ ∧ pi₀ ≤ piParam u ∧ piParam u ≤ pi₀ := by
    intro e k; obtain ⟨hAdm, hΓ, hPi⟩ := (mem_purePhaseSet_iff).1 (hBnd e k)
    have hp : pInf (edgeState P U e k) = pi₀ / (Γ₀ + 1) := by
      rw [pInf_def, pInfOfParams_def, hΓ, hPi]
    exact ⟨hAdm.density_pos, hp ▸ hAdm.pInf_lt_internalEnergyDensity, hΓ.ge, hΓ.le, hPi.ge, hPi.le⟩
  obtain ⟨uStar, lamStar, huStarAdm, _, _, hΓ1, hΓ2, hPi1, hPi2, hPseudo, hMid⟩ :=
    exists_pseudoEquilibrium_of_upper_pInf w hSBP metricXi metricEta JEdge nEdge hLink hMet20
      hw hJEdge hS hΓ₀ hpi₀ U hBnd'
  refine ⟨uStar, (mem_purePhaseSet_iff).2 ⟨huStarAdm, le_antisymm hΓ2 hΓ1, le_antisymm hPi2 hPi1⟩,
    lamStar, hPseudo, fun e k => ?_⟩
  rcases hMid e k with ⟨hMAdm, _, _, hMΓ1, hMΓ2, hMPi1, hMPi2⟩
  exact (mem_purePhaseSet_iff).2 ⟨hMAdm, le_antisymm hMΓ2 hMΓ1, le_antisymm hMPi2 hMPi1⟩

/-- Concrete counterexample for `P = 2`, `d = 2` on `[0, 1]^2` showing that Carlier–Renac's
pseudo-equilibrium state (`main.tex:1543`, eq. (79)) need not belong to `Ω_GM` when `(Γ, Π)` vary
across boundary nodes. -/
theorem not_exists_pseudoEquilibrium_admissible :
    let w : Fin 3 → ℝ := NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights 2
    let metricXi : Fin 3 → Fin 3 → Fin 2 → ℝ := fun _ _ => ![(1 / 2 : ℝ), 0]
    let metricEta : Fin 3 → Fin 3 → Fin 2 → ℝ := fun _ _ => ![0, (1 / 2 : ℝ)]
    let JEdge : QuadEdge → Fin 3 → ℝ := fun _ _ => (1 / 2 : ℝ)
    let nEdge : QuadEdge → Fin 3 → Fin 2 → ℝ := fun e _ => match e with
      | .xiNeg => ![-1, 0] | .xiPos => ![1, 0] | .etaNeg => ![0, -1] | .etaPos => ![0, 1]
    let u₁ : Fin 6 → ℝ := mkState 1 0 2 99 190
    let u₂ : Fin 6 → ℝ := mkState 1 0 (1 / 10 : ℝ) 1 0
    let U : Fin 3 → Fin 3 → Fin 6 → ℝ := fun i j =>
      if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 1) then u₁ else u₂
    (∀ k l : Fin 3, w k * gllDiffMatrix 2 k l + w l * gllDiffMatrix 2 l k =
      (if k = Fin.last 2 ∧ l = Fin.last 2 then 1 else 0) - (if k = 0 ∧ l = 0 then 1 else 0)) ∧
    EdgeMetricLink metricXi metricEta JEdge nEdge ∧
    (∀ i j : Fin 3, ∑ k : Fin 3,
      (gllDiffMatrix 2 i k • metricXi k j + gllDiffMatrix 2 j k • metricEta i k) = 0) ∧
    (0 < ∑ e : QuadEdge, ∑ k : Fin 3, w k * JEdge e k) ∧
    (∀ i j : Fin 3, Admissible (U i j)) ∧
    (∀ uStar : Fin 6 → ℝ, ∀ lamStar : ℝ, 0 < lamStar →
      (∑ e : QuadEdge, ∑ k : Fin 3,
        (w k * JEdge e k) • rusanovFlux lamStar uStar (edgeState 2 U e k) (nEdge e k) = 0) →
      ¬ Admissible uStar) := by
  intro w metricXi metricEta JEdge nEdge u₁ u₂ U
  have hSBP := gllSBP (by omega : 1 ≤ 2)
  have hLink : EdgeMetricLink metricXi metricEta JEdge nEdge := by
    rw [EdgeMetricLink_iff]; refine ⟨fun i => ⟨?_, ?_⟩, fun i => ⟨?_, ?_⟩⟩ <;>
      ext dir <;> fin_cases dir <;> simp [metricXi, metricEta, JEdge, nEdge]
  have hMet20 : ∀ i j : Fin 3, ∑ k : Fin 3,
      (gllDiffMatrix 2 i k • metricXi k j + gllDiffMatrix 2 j k • metricEta i k) = 0 :=
    fun i j => by rw [Finset.sum_add_distrib, ← Finset.sum_smul, sum_gllDiffMatrix_row, zero_smul,
      zero_add, ← Finset.sum_smul, sum_gllDiffMatrix_row, zero_smul]
  have hw1 : w 1 = 4 / 3 := by
    have hDeg : (1 - Polynomial.X ^ 2 : Polynomial ℝ).natDegree ≤ 2 * 2 - 1 := by
      have h1 := Polynomial.natDegree_sub_le (1 : Polynomial ℝ) (Polynomial.X ^ 2)
      simp only [Polynomial.natDegree_one, Polynomial.natDegree_X_pow] at h1; omega
    have hEx := gllRefWeights_exact (P := 2) (by omega : 1 ≤ 2) hDeg
    have hDeriv : ∀ ξ ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun x : ℝ => x - x ^ 3 / 3) (1 - ξ ^ 2) ξ :=
      fun ξ _ => by simpa using (hasDerivAt_id ξ).fun_sub ((hasDerivAt_pow 3 ξ).div_const 3)
    have hInt : (∫ ξ in (-1 : ℝ)..1, (1 - ξ ^ 2 : ℝ)) = 4 / 3 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv
        ((continuous_const.sub (continuous_pow 2)).intervalIntegrable _ _)]; norm_num
    rw [Fin.sum_univ_three] at hEx
    have h0 := gllRefNodes_zero 2; have h1' := gllRefNodes_two_one
    have h2 : gllRefNodes 2 2 = 1 := gllRefNodes_last (P := 2) (by omega : 1 ≤ 2)
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X,
      h0, h1', h2] at hEx
    norm_num at hEx; exact hEx.trans hInt
  have hwSum : w 0 + w 2 = 2 / 3 := by
    have hTot := NumericalAnalysis.DiscontinuousGalerkin.sum_gllRefWeights (by omega : 1 ≤ 2)
    rw [Fin.sum_univ_three] at hTot; change w 0 + w 1 + w 2 = 2 at hTot; linarith
  have hS : (∑ e : QuadEdge, ∑ k : Fin 3, w k * JEdge e k) = 4 := by
    rw [sum_quadEdge]; dsimp only [JEdge]; simp_rw [Fin.sum_univ_three]; linarith
  have hu₁Adm : Admissible u₁ := admissible_iff.2 ⟨by simp [u₁],
    by rw [pInf_def, pInfOfParams_def, internalEnergyDensity_def]; simp [u₁]; norm_num,
    by simp [u₁], by simp [u₁]⟩
  have hu₂Adm : Admissible u₂ := admissible_iff.2 ⟨by simp [u₂],
    by rw [pInf_def, pInfOfParams_def, internalEnergyDensity_def]; simp [u₂],
    by simp [u₂], by simp [u₂]⟩
  refine ⟨hSBP, hLink, hMet20, by linarith, fun i j => by dsimp only [U]; split_ifs <;> assumption,
    fun uStar lamStar hlam hBal huStarAdm => ?_⟩
  rw [pseudoEquilibrium_char w hSBP metricXi metricEta JEdge nEdge hLink hMet20
    (by linarith) U uStar hlam.ne'] at hBal
  have hNode : ∀ (e : QuadEdge) (k : Fin 3), edgeState 2 U e k =
      if (e = .xiNeg ∨ e = .xiPos) ∧ k = 1 then u₁ else u₂ := by
    intro e k; rw [edgeState_apply]
    rcases e with _ | _ | _ | _ <;> fin_cases k <;>
      simp only [edgeNode_xiNeg, edgeNode_xiPos, edgeNode_etaNeg, edgeNode_etaPos] <;>
      dsimp only [U] <;> congr 1 <;> decide
  have hNeg : ∀ (u : Fin 6 → ℝ) (n : Fin 2 → ℝ), physFluxDot u (-n) = -physFluxDot u n :=
    fun u n => by simp_rw [physFluxDot_def, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]
  have hXiOpp : nEdge .xiNeg = fun k => -nEdge .xiPos k := by
    ext k dir; fin_cases dir <;> simp [nEdge]
  have hEtaOpp : nEdge .etaNeg = fun k => -nEdge .etaPos k := by
    ext k dir; fin_cases dir <;> simp [nEdge]
  have hFluxZero :
      (∑ e, ∑ k, (w k * JEdge e k) • physFluxDot (edgeState 2 U e k) (nEdge e k)) = 0 := by
    have hPair : ∀ e₁ e₂ : QuadEdge, (∀ k, edgeState 2 U e₁ k = edgeState 2 U e₂ k) →
        (nEdge e₁ = fun k => -nEdge e₂ k) →
        (∑ k, (w k * JEdge e₁ k) • physFluxDot (edgeState 2 U e₁ k) (nEdge e₁ k)) +
          (∑ k, (w k * JEdge e₂ k) • physFluxDot (edgeState 2 U e₂ k) (nEdge e₂ k)) = 0 := by
      intro e₁ e₂ hE hO; rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun k _ => ?_
      rw [hE k, hO, hNeg]; dsimp only [JEdge]; rw [smul_neg, neg_add_cancel]
    have hE1 : ∀ k, edgeState 2 U .xiNeg k = edgeState 2 U .xiPos k := fun k => by
      rw [hNode, hNode]; congr 1; fin_cases k <;> decide
    have hE2 : ∀ k, edgeState 2 U .etaNeg k = edgeState 2 U .etaPos k := fun k => by
      rw [hNode, hNode]; congr 1; fin_cases k <;> decide
    rw [sum_quadEdge, add_assoc ((∑ k, _) + _), hPair .etaNeg .etaPos hE2 hEtaOpp, add_zero,
      hPair .xiNeg .xiPos hE1 hXiOpp]
  have hSumU : (∑ e : QuadEdge, ∑ k : Fin 3, (w k * JEdge e k) • edgeState 2 U e k) =
      (4 / 3 : ℝ) • u₁ + (8 / 3 : ℝ) • u₂ := by
    have hHalf : w 0 * (1 / 2) + w 2 * (1 / 2) = 1 / 3 := by linarith
    have hMidW : w 1 * (1 / 2) = 2 / 3 := by linarith
    have hAllW : w 0 * (1 / 2) + w 1 * (1 / 2) + w 2 * (1 / 2) = 1 := by linarith
    have hAt1 : ∀ e : QuadEdge, ∀ k : Fin 3,
        (e = .xiNeg ∨ e = .xiPos) ∧ k = 1 → edgeState 2 U e k = u₁ := by
      intro e k _; rw [hNode]; split_ifs; rfl
    have hAt2 : ∀ e : QuadEdge, ∀ k : Fin 3,
        ¬((e = .xiNeg ∨ e = .xiPos) ∧ k = 1) → edgeState 2 U e k = u₂ := by
      intro e k _; rw [hNode]; split_ifs; rfl
    have hXi : ∀ e, e = .xiNeg ∨ e = .xiPos →
        (∑ k : Fin 3, (w k * JEdge e k) • edgeState 2 U e k) =
          (1 / 3 : ℝ) • u₂ + (2 / 3 : ℝ) • u₁ := by
      intro e he
      rw [Fin.sum_univ_three, hAt2 e 0 (fun h => absurd h.2 (by decide)), hAt1 e 1 ⟨he, rfl⟩,
        hAt2 e 2 (fun h => absurd h.2 (by decide))]
      dsimp only [JEdge]; rw [add_right_comm, ← add_smul, hHalf, hMidW]
    have hEta : ∀ e, ¬(e = .xiNeg ∨ e = .xiPos) →
        (∑ k : Fin 3, (w k * JEdge e k) • edgeState 2 U e k) = u₂ := by
      intro e he
      rw [Fin.sum_univ_three, hAt2 e 0 (fun h => absurd h.2 (by decide)),
        hAt2 e 1 (fun h => he h.1), hAt2 e 2 (fun h => absurd h.2 (by decide))]
      dsimp only [JEdge]; rw [← add_smul, ← add_smul, hAllW, one_smul]
    rw [sum_quadEdge, hXi .xiNeg (.inl rfl), hXi .xiPos (.inr rfl),
      hEta .etaNeg (by decide), hEta .etaPos (by decide)]
    ext c; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have huStarEq : uStar = (1 / 3 : ℝ) • u₁ + (2 / 3 : ℝ) • u₂ := by
    simp_rw [smul_sub, Finset.sum_sub_distrib] at hBal
    have hS2 : (∑ e, ∑ k, (w k * JEdge e k) • (1 / lamStar) •
          physFluxDot (edgeState 2 U e k) (nEdge e k)) =
        (1 / lamStar) • ∑ e, ∑ k, (w k * JEdge e k) •
          physFluxDot (edgeState 2 U e k) (nEdge e k) := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ => smul_comm _ _ _
    rw [hS2, hFluxZero, smul_zero, sub_zero, hSumU, hS] at hBal
    rw [hBal]; ext c; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hp : pInf uStar = 95 / 52 := by
    rw [huStarEq, pInf_def, pInfOfParams_def]; simp [u₁, u₂]; norm_num
  have he : internalEnergyDensity uStar = 11 / 15 := by
    rw [huStarEq, internalEnergyDensity_def]; simp [u₁, u₂]; norm_num
  linarith [huStarAdm.pInf_lt_internalEnergyDensity, hp, he]

/-! ### Section 6.2.3: Boundary Weights, Cell-Average Decomposition, CFL (80),
  and EOS Max Principles -/

/-- Boundary nodal quadrature weight `\tilde{\omega}_\kappa(\mathbf{x}_\kappa^{ij})` in 2D
(`main.tex:1560`). -/
def boundaryNodeWeight {P : ℕ} (w : Fin (P + 1) → ℝ) (i j : Fin (P + 1)) : ℝ :=
  if (i = 0 ∨ i = Fin.last P) ∧ (j = 0 ∨ j = Fin.last P) then (w i * w j) / 2
  else if (i = 0 ∨ i = Fin.last P) ∨ (j = 0 ∨ j = Fin.last P) then w i * w j else 0

@[simp]
lemma boundaryNodeWeight_apply {P : ℕ} (w : Fin (P + 1) → ℝ) (i j : Fin (P + 1)) :
    boundaryNodeWeight w i j =
      if (i = 0 ∨ i = Fin.last P) ∧ (j = 0 ∨ j = Fin.last P) then (w i * w j) / 2
      else if (i = 0 ∨ i = Fin.last P) ∨ (j = 0 ∨ j = Fin.last P) then w i * w j else 0 := by rfl

private lemma sum_phiEdge_eq_boundary_weight {P : ℕ} (hP : 1 ≤ P)
    (w : Fin (P + 1) → ℝ) (i j : Fin (P + 1)) :
    (if 0 < i.1 ∧ i.1 < P ∧ 0 < j.1 ∧ j.1 < P then w i * w j else 0) +
      (∑ e : QuadEdge, ∑ k : Fin (P + 1), phiEdge P e i j k) * boundaryNodeWeight w i j =
    w i * w j := by
  have h0P : (0 : Fin (P + 1)) ≠ Fin.last P :=
    fun h => by have hv := congrArg Fin.val h; simp at hv; omega
  have h1 : ∀ a : Fin (P + 1),
      (∑ k : Fin (P + 1), if (a, k) = (i, j) then (1 : ℝ) else 0) = if i = a then 1 else 0 :=
    fun a => by simp_rw [Prod.mk.injEq, and_comm (a := a = i), eq_comm (a := a)]
                by_cases h : i = a <;> simp [h]
  have h2 : ∀ b : Fin (P + 1),
      (∑ k : Fin (P + 1), if (k, b) = (i, j) then (1 : ℝ) else 0) = if j = b then 1 else 0 :=
    fun b => by simp_rw [Prod.mk.injEq, eq_comm (a := b)]; by_cases h : j = b <;> simp [h]
  have hPair : ∀ y : Fin (P + 1), (if y = 0 then (1 : ℝ) else 0) +
      (if y = Fin.last P then 1 else 0) = if y = 0 ∨ y = Fin.last P then 1 else 0 := fun y => by
    by_cases hy0 : y = 0 <;> by_cases hyP : y = Fin.last P
    · exact absurd (hy0.symm.trans hyP) h0P
    · simp [hy0, h0P]
    · simp [hyP, h0P.symm]
    · simp [hy0, hyP]
  have hCard : (∑ e, ∑ k, phiEdge P e i j k) = (if i = 0 ∨ i = Fin.last P then (1 : ℝ) else 0) +
      (if j = 0 ∨ j = Fin.last P then (1 : ℝ) else 0) := by
    rw [sum_quadEdge]
    simp_rw [phiEdge_apply, edgeNode_xiNeg, edgeNode_xiPos, edgeNode_etaNeg, edgeNode_etaPos, h1,
      h2]
    rw [add_assoc, hPair i, hPair j]
  have hIntIff : (0 < i.1 ∧ i.1 < P ∧ 0 < j.1 ∧ j.1 < P) ↔
      ¬(i = 0 ∨ i = Fin.last P) ∧ ¬(j = 0 ∨ j = Fin.last P) := by
    have hiP : i.1 ≤ P := Nat.lt_succ_iff.1 i.isLt
    have hjP : j.1 ≤ P := Nat.lt_succ_iff.1 j.isLt
    rw [Fin.ext_iff, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff]; simp only [Fin.val_zero, Fin.val_last]
    omega
  rw [hCard, boundaryNodeWeight_apply]
  by_cases hi : i = 0 ∨ i = Fin.last P <;> by_cases hj : j = 0 ∨ j = Fin.last P
  · have hn : ¬(0 < i.1 ∧ i.1 < P ∧ 0 < j.1 ∧ j.1 < P) := fun h => (hIntIff.1 h).1 hi
    simp only [hi, hj, and_self, ↓reduceIte, hn]; ring
  · have hn : ¬(0 < i.1 ∧ i.1 < P ∧ 0 < j.1 ∧ j.1 < P) := fun h => (hIntIff.1 h).1 hi
    simp only [hi, hj, and_false, or_false, ↓reduceIte, hn, add_zero, one_mul, zero_add]
  · have hn : ¬(0 < i.1 ∧ i.1 < P ∧ 0 < j.1 ∧ j.1 < P) := fun h => (hIntIff.1 h).2 hj
    simp only [hi, hj, false_and, false_or, ↓reduceIte, hn, zero_add, one_mul]
  · have hy : 0 < i.1 ∧ i.1 < P ∧ 0 < j.1 ∧ j.1 < P := hIntIff.2 ⟨hi, hj⟩
    simp only [hi, hj, or_self, and_self, ↓reduceIte, hy, add_zero, zero_mul]

/-- Boundary-interior convex decomposition of the cell-averaged solution (`main.tex:1588`). -/
theorem cellAverage_boundary_decomp {P : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (hP : 1 ≤ P) (w : Fin (P + 1) → ℝ) (jac : Fin (P + 1) → Fin (P + 1) → ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → E) :
    cellAverage w jac U =
      (∑ i : Fin (P + 1), ∑ j : Fin (P + 1),
        if 0 < i.1 ∧ i.1 < P ∧ 0 < j.1 ∧ j.1 < P then
          (w i * w j * jac i j / elementVolume w jac) • U i j
        else 0) +
      ∑ e : QuadEdge, ∑ k : Fin (P + 1),
        (boundaryNodeWeight w (edgeNode P e k).1 (edgeNode P e k).2 *
          jac (edgeNode P e k).1 (edgeNode P e k).2 / elementVolume w jac) •
          edgeState P U e k := by
  have hBndEq :
      (∑ e, ∑ k, (boundaryNodeWeight w (edgeNode P e k).1 (edgeNode P e k).2 *
          jac (edgeNode P e k).1 (edgeNode P e k).2 / elementVolume w jac) • edgeState P U e k) =
      ∑ i, ∑ j, ((∑ e, ∑ k, phiEdge P e i j k) *
          boundaryNodeWeight w i j * jac i j / elementVolume w jac) • U i j := by
    rw [← sum_phiEdge_nodal_smul U (fun u e k => (boundaryNodeWeight w (edgeNode P e k).1
      (edgeNode P e k).2 * jac (edgeNode P e k).1 (edgeNode P e k).2 / elementVolume w jac) • u)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hCongr :
        (∑ e, ∑ k, phiEdge P e i j k • ((boundaryNodeWeight w (edgeNode P e k).1
          (edgeNode P e k).2 * jac (edgeNode P e k).1 (edgeNode P e k).2 /
          elementVolume w jac) • U i j)) =
        ∑ e, ∑ k, phiEdge P e i j k •
          ((boundaryNodeWeight w i j * jac i j / elementVolume w jac) • U i j) := by
      refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun k _ => ?_
      by_cases h : edgeNode P e k = (i, j)
      · rw [congrArg Prod.fst h, congrArg Prod.snd h]
      · simp [phiEdge_apply, h]
    rw [hCongr]; simp_rw [smul_smul, ← Finset.sum_smul, ← Finset.sum_mul]; congr 1; ring
  rw [hBndEq, cellAverage_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hW := sum_phiEdge_eq_boundary_weight hP w i j
  split_ifs with hInt
  · simp only [hInt, and_self, ↓reduceIte] at hW; rw [← add_smul, ← add_div, ← add_mul, hW]
  · simp only [hInt, ↓reduceIte] at hW; rw [zero_add] at hW; rw [zero_add, hW]

private def hllcMinStarSpeed {d : ℕ} (uMinus uPlus : Fin (d + 4) → ℝ) (n : Fin d → ℝ) : ℝ :=
  min (hllcStarSpeed uMinus uPlus n
    (hllcWaveSpeedLeft uMinus uPlus n) (hllcWaveSpeedRight uMinus uPlus n)) 0

/-- First CFL condition (eq. (80a), `eqn: chap 5 time restriction A`). -/
def dgsemCFL_A {P d : ℕ} (w : Fin (P + 1) → ℝ) (jac : Fin (P + 1) → Fin (P + 1) → ℝ)
    (JEdge : QuadEdge → Fin (P + 1) → ℝ) (nEdge : QuadEdge → Fin (P + 1) → Fin d → ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → Fin (d + 4) → ℝ)
    (uPlus : QuadEdge → Fin (P + 1) → Fin (d + 4) → ℝ)
    (wJacPlus : QuadEdge → Fin (P + 1) → ℝ) (lamStar : ℝ) (lamStarPlus : QuadEdge → ℝ)
    (dt : ℝ) : Prop :=
  ∀ e : QuadEdge, ∀ k : Fin (P + 1),
    let ij := edgeNode P e k; let uMinus := edgeState P U e k
    let sL := hllcWaveSpeedLeft uMinus (uPlus e k) (nEdge e k)
    let sR := hllcWaveSpeedRight uMinus (uPlus e k) (nEdge e k)
    let wJacMin := min (boundaryNodeWeight w ij.1 ij.2 * jac ij.1 ij.2) (wJacPlus e k)
    let lamMax := max (max |sL| |sR|) (max lamStar (lamStarPlus e))
    dt * (w k * JEdge e k / wJacMin) * lamMax ≤ 1 / 2

/-- Second CFL condition (eq. (80b), `eqn: chap 5 time restriction B`). -/
def dgsemCFL_B {P d : ℕ} (w : Fin (P + 1) → ℝ) (jac : Fin (P + 1) → Fin (P + 1) → ℝ)
    (metricXi metricEta : Fin (P + 1) → Fin (P + 1) → Fin d → ℝ)
    (JEdge : QuadEdge → Fin (P + 1) → ℝ) (nEdge : QuadEdge → Fin (P + 1) → Fin d → ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → Fin (d + 4) → ℝ)
    (uPlus : QuadEdge → Fin (P + 1) → Fin (d + 4) → ℝ) (dt : ℝ) : Prop :=
  ∀ i j : Fin (P + 1), dt * (∑ k : Fin (P + 1),
    (w k * (w j * gllDiffMatrix P k i * (velocity (U k j) ⬝ᵥ normalAvgXi metricXi i k j) +
      w i * gllDiffMatrix P k j * (velocity (U i k) ⬝ᵥ normalAvgEta metricEta i j k) -
      ∑ e : QuadEdge, phiEdge P e i j k * JEdge e k *
        min (hllcStarSpeed (edgeState P U e k) (uPlus e k) (nEdge e k)
          (hllcWaveSpeedLeft (edgeState P U e k) (uPlus e k) (nEdge e k))
          (hllcWaveSpeedRight (edgeState P U e k) (uPlus e k) (nEdge e k))) 0)) /
    (w i * w j * jac i j)) ≤ 1

lemma dgsemCFL_A_def {P d : ℕ} (w : Fin (P + 1) → ℝ) (jac : Fin (P + 1) → Fin (P + 1) → ℝ)
    (JEdge : QuadEdge → Fin (P + 1) → ℝ) (nEdge : QuadEdge → Fin (P + 1) → Fin d → ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → Fin (d + 4) → ℝ)
    (uPlus : QuadEdge → Fin (P + 1) → Fin (d + 4) → ℝ)
    (wJacPlus : QuadEdge → Fin (P + 1) → ℝ) (lamStar : ℝ) (lamStarPlus : QuadEdge → ℝ)
    (dt : ℝ) :
    dgsemCFL_A w jac JEdge nEdge U uPlus wJacPlus lamStar lamStarPlus dt ↔
      ∀ e : QuadEdge, ∀ k : Fin (P + 1),
        let ij := edgeNode P e k; let uMinus := edgeState P U e k
        let sL := hllcWaveSpeedLeft uMinus (uPlus e k) (nEdge e k)
        let sR := hllcWaveSpeedRight uMinus (uPlus e k) (nEdge e k)
        let wJacMin := min (boundaryNodeWeight w ij.1 ij.2 * jac ij.1 ij.2) (wJacPlus e k)
        let lamMax := max (max |sL| |sR|) (max lamStar (lamStarPlus e))
        dt * (w k * JEdge e k / wJacMin) * lamMax ≤ 1 / 2 := by rfl

lemma dgsemCFL_B_def {P d : ℕ} (w : Fin (P + 1) → ℝ) (jac : Fin (P + 1) → Fin (P + 1) → ℝ)
    (metricXi metricEta : Fin (P + 1) → Fin (P + 1) → Fin d → ℝ)
    (JEdge : QuadEdge → Fin (P + 1) → ℝ) (nEdge : QuadEdge → Fin (P + 1) → Fin d → ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → Fin (d + 4) → ℝ)
    (uPlus : QuadEdge → Fin (P + 1) → Fin (d + 4) → ℝ) (dt : ℝ) :
    dgsemCFL_B w jac metricXi metricEta JEdge nEdge U uPlus dt ↔
      ∀ i j : Fin (P + 1), dt * (∑ k : Fin (P + 1),
        (w k * (w j * gllDiffMatrix P k i * (velocity (U k j) ⬝ᵥ normalAvgXi metricXi i k j) +
          w i * gllDiffMatrix P k j * (velocity (U i k) ⬝ᵥ normalAvgEta metricEta i j k) -
          ∑ e : QuadEdge, phiEdge P e i j k * JEdge e k *
            min (hllcStarSpeed (edgeState P U e k) (uPlus e k) (nEdge e k)
              (hllcWaveSpeedLeft (edgeState P U e k) (uPlus e k) (nEdge e k))
              (hllcWaveSpeedRight (edgeState P U e k) (uPlus e k) (nEdge e k))) 0)) /
        (w i * w j * jac i j)) ≤ 1 := by rfl

/-- Nodal weight `α^{ij}_κ` in the cell-average convex combination for `(Γ, Π)`
(`main.tex:1608`). -/
def eosUpdateNodeWeight {P d : ℕ} (w : Fin (P + 1) → ℝ) (jac : Fin (P + 1) → Fin (P + 1) → ℝ)
    (metricXi metricEta : Fin (P + 1) → Fin (P + 1) → Fin d → ℝ)
    (JEdge : QuadEdge → Fin (P + 1) → ℝ) (nEdge : QuadEdge → Fin (P + 1) → Fin d → ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → Fin (d + 4) → ℝ)
    (uPlus : QuadEdge → Fin (P + 1) → Fin (d + 4) → ℝ) (dt : ℝ) (i j : Fin (P + 1)) : ℝ :=
  (w i * w j * jac i j - dt * ∑ k : Fin (P + 1),
    w k * (w j * gllDiffMatrix P k i * (velocity (U k j) ⬝ᵥ normalAvgXi metricXi i k j) +
      w i * gllDiffMatrix P k j * (velocity (U i k) ⬝ᵥ normalAvgEta metricEta i j k) -
      ∑ e : QuadEdge, phiEdge P e i j k * JEdge e k *
        min (hllcStarSpeed (edgeState P U e k) (uPlus e k) (nEdge e k)
          (hllcWaveSpeedLeft (edgeState P U e k) (uPlus e k) (nEdge e k))
          (hllcWaveSpeedRight (edgeState P U e k) (uPlus e k) (nEdge e k))) 0)) /
    elementVolume w jac

/-- Exterior edge weight `β_{e,k}` in the cell-average convex combination for `(Γ, Π)`
(`main.tex:1609`). -/
def eosUpdateEdgeWeight {P d : ℕ} (w : Fin (P + 1) → ℝ) (jac : Fin (P + 1) → Fin (P + 1) → ℝ)
    (JEdge : QuadEdge → Fin (P + 1) → ℝ) (nEdge : QuadEdge → Fin (P + 1) → Fin d → ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → Fin (d + 4) → ℝ)
    (uPlus : QuadEdge → Fin (P + 1) → Fin (d + 4) → ℝ)
    (dt : ℝ) (e : QuadEdge) (k : Fin (P + 1)) : ℝ :=
  -(dt * (w k * JEdge e k *
    min (hllcStarSpeed (edgeState P U e k) (uPlus e k) (nEdge e k)
      (hllcWaveSpeedLeft (edgeState P U e k) (uPlus e k) (nEdge e k))
      (hllcWaveSpeedRight (edgeState P U e k) (uPlus e k) (nEdge e k))) 0)) /
    elementVolume w jac

@[simp]
lemma eosUpdateNodeWeight_apply {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ)
    (metricXi metricEta : Fin (P + 1) → Fin (P + 1) → Fin d → ℝ)
    (JEdge : QuadEdge → Fin (P + 1) → ℝ) (nEdge : QuadEdge → Fin (P + 1) → Fin d → ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → Fin (d + 4) → ℝ)
    (uPlus : QuadEdge → Fin (P + 1) → Fin (d + 4) → ℝ) (dt : ℝ) (i j : Fin (P + 1)) :
    eosUpdateNodeWeight w jac metricXi metricEta JEdge nEdge U uPlus dt i j =
      (w i * w j * jac i j - dt * ∑ k : Fin (P + 1),
        w k * (w j * gllDiffMatrix P k i * (velocity (U k j) ⬝ᵥ normalAvgXi metricXi i k j) +
          w i * gllDiffMatrix P k j * (velocity (U i k) ⬝ᵥ normalAvgEta metricEta i j k) -
          ∑ e : QuadEdge, phiEdge P e i j k * JEdge e k *
            min (hllcStarSpeed (edgeState P U e k) (uPlus e k) (nEdge e k)
              (hllcWaveSpeedLeft (edgeState P U e k) (uPlus e k) (nEdge e k))
              (hllcWaveSpeedRight (edgeState P U e k) (uPlus e k) (nEdge e k))) 0)) /
        elementVolume w jac := by rfl

@[simp]
lemma eosUpdateEdgeWeight_apply {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ)
    (JEdge : QuadEdge → Fin (P + 1) → ℝ) (nEdge : QuadEdge → Fin (P + 1) → Fin d → ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → Fin (d + 4) → ℝ)
    (uPlus : QuadEdge → Fin (P + 1) → Fin (d + 4) → ℝ)
    (dt : ℝ) (e : QuadEdge) (k : Fin (P + 1)) :
    eosUpdateEdgeWeight w jac JEdge nEdge U uPlus dt e k =
      -(dt * (w k * JEdge e k *
        min (hllcStarSpeed (edgeState P U e k) (uPlus e k) (nEdge e k)
          (hllcWaveSpeedLeft (edgeState P U e k) (uPlus e k) (nEdge e k))
          (hllcWaveSpeedRight (edgeState P U e k) (uPlus e k) (nEdge e k))) 0)) /
        elementVolume w jac := by rfl

private lemma gammaParam_dHLLCMinus {d : ℕ} {uL uR : Fin (d + 4) → ℝ}
    (huL : Admissible uL) (huR : Admissible uR) (n : Fin d → ℝ) : gammaParam (dHLLCMinus uL uR n) =
      hllcMinStarSpeed uL uR n * (gammaParam uR - gammaParam uL) := by
  have hint := hllcStarSpeed_interlacing huL huR n
  rw [hllcMinStarSpeed, dHLLCMinus_def, dHLLCMinusOfSpeeds_def]; dsimp only
  rw [hllcFluxStarRight_def]; split_ifs with h1 h2 h3
  · simp [min_eq_right (lt_trans h1 hint.1).le]
  · simp [min_eq_right h2.le]
  · simp [min_eq_left (le_of_not_gt h2)]
  · simp [min_eq_left (le_of_not_gt h2)]

private lemma piParam_dHLLCMinus {d : ℕ} {uL uR : Fin (d + 4) → ℝ}
    (huL : Admissible uL) (huR : Admissible uR) (n : Fin d → ℝ) : piParam (dHLLCMinus uL uR n) =
      hllcMinStarSpeed uL uR n * (piParam uR - piParam uL) := by
  have hint := hllcStarSpeed_interlacing huL huR n
  rw [hllcMinStarSpeed, dHLLCMinus_def, dHLLCMinusOfSpeeds_def]; dsimp only
  rw [hllcFluxStarRight_def]; split_ifs with h1 h2 h3
  · simp [min_eq_right (lt_trans h1 hint.1).le]
  · simp [min_eq_right h2.le]
  · simp [min_eq_left (le_of_not_gt h2)]
  · simp [min_eq_left (le_of_not_gt h2)]

private def xiFluxTerm {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (metricXi : Fin (P + 1) → Fin (P + 1) → Fin d → ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → Fin (d + 4) → ℝ) (i j k : Fin (P + 1)) : ℝ :=
  w i * w j * gllDiffMatrix P i k * (velocity (U i j) ⬝ᵥ normalAvgXi metricXi i k j)

private def etaFluxTerm {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (metricEta : Fin (P + 1) → Fin (P + 1) → Fin d → ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → Fin (d + 4) → ℝ) (i j k : Fin (P + 1)) : ℝ :=
  w i * w j * gllDiffMatrix P j k * (velocity (U i j) ⬝ᵥ normalAvgEta metricEta i j k)

private def bndSpeedWeight {P d : ℕ} (w : Fin (P + 1) → ℝ) (JEdge : QuadEdge → Fin (P + 1) → ℝ)
    (nEdge : QuadEdge → Fin (P + 1) → Fin d → ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → Fin (d + 4) → ℝ)
    (uPlus : QuadEdge → Fin (P + 1) → Fin (d + 4) → ℝ) (e : QuadEdge) (k : Fin (P + 1)) : ℝ :=
  w k * JEdge e k * hllcMinStarSpeed (edgeState P U e k) (uPlus e k) (nEdge e k)

private lemma eosUpdate_weighted_identity {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ)
    (metricXi metricEta : Fin (P + 1) → Fin (P + 1) → Fin d → ℝ)
    (JEdge : QuadEdge → Fin (P + 1) → ℝ) (nEdge : QuadEdge → Fin (P + 1) → Fin d → ℝ)
    (hMet20 : ∀ i j : Fin (P + 1), ∑ k : Fin (P + 1),
      (gllDiffMatrix P i k • metricXi k j + gllDiffMatrix P j k • metricEta i k) = 0)
    (U : Fin (P + 1) → Fin (P + 1) → Fin (d + 4) → ℝ)
    (uPlus : QuadEdge → Fin (P + 1) → Fin (d + 4) → ℝ) (dt : ℝ)
    (f : Fin (P + 1) → Fin (P + 1) → ℝ) (g : QuadEdge → Fin (P + 1) → ℝ) :
    (∑ i, ∑ j, (w i * w j * jac i j - dt * ∑ k,
        (xiFluxTerm w metricXi U k j i + etaFluxTerm w metricEta U i k j -
          ∑ e, phiEdge P e i j k * bndSpeedWeight w JEdge nEdge U uPlus e k)) * f i j) +
      (∑ e, ∑ k, -(dt * bndSpeedWeight w JEdge nEdge U uPlus e k) * g e k) =
    (∑ i, ∑ j, (w i * w j * jac i j) * f i j) -
      dt * ((∑ i, ∑ j, ∑ k,
        (xiFluxTerm w metricXi U i j k * (f k j - f i j) +
         etaFluxTerm w metricEta U i j k * (f i k - f i j))) +
        ∑ e, ∑ k, bndSpeedWeight w JEdge nEdge U uPlus e k *
          (g e k - f (edgeNode P e k).1 (edgeNode P e k).2)) := by
  have hMet33 := eq_metId4nor metricXi metricEta hMet20
  have hXiSwap : (∑ i, ∑ j, ∑ k, xiFluxTerm w metricXi U k j i * f i j) =
      ∑ i, ∑ j, ∑ k, xiFluxTerm w metricXi U i j k * f k j := by
    rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
  have hEtaSwap : (∑ i, ∑ j, ∑ k, etaFluxTerm w metricEta U i k j * f i j) =
      ∑ i, ∑ j, ∑ k, etaFluxTerm w metricEta U i j k * f i k := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  have hDiagZero : (∑ i, ∑ j, ∑ k, xiFluxTerm w metricXi U i j k * f i j) +
      (∑ i, ∑ j, ∑ k, etaFluxTerm w metricEta U i j k * f i j) = 0 := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    have hF : ∀ k, xiFluxTerm w metricXi U i j k * f i j +
        etaFluxTerm w metricEta U i j k * f i j = (w i * w j * f i j) * (velocity (U i j) ⬝ᵥ
          (gllDiffMatrix P i k • normalAvgXi metricXi i k j +
           gllDiffMatrix P j k • normalAvgEta metricEta i j k)) := fun k => by
      simp only [xiFluxTerm, etaFluxTerm, dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
    simp_rw [hF, ← Finset.mul_sum, ← dotProduct_sum, hMet33 i j, dotProduct_zero, mul_zero]
  have hPhi : (∑ i, ∑ j, ∑ k,
        (∑ e, phiEdge P e i j k * bndSpeedWeight w JEdge nEdge U uPlus e k) * f i j) =
      ∑ e, ∑ k, bndSpeedWeight w JEdge nEdge U uPlus e k *
        f (edgeNode P e k).1 (edgeNode P e k).2 := by
    simp_rw [Finset.sum_mul]
    rw [← sum_phiEdge (fun e k =>
      bndSpeedWeight w JEdge nEdge U uPlus e k * f (edgeNode P e k).1 (edgeNode P e k).2)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun k _ => ?_
    by_cases h : edgeNode P e k = (i, j)
    · have hp : phiEdge P e i j k = 1 := by simp [phiEdge_apply, h]
      rw [hp, one_mul, one_mul, h]
    · have hp : phiEdge P e i j k = 0 := by simp [phiEdge_apply, h]
      rw [hp, zero_mul, zero_mul, zero_mul]
  set M := ∑ i, ∑ j, (w i * w j * jac i j) * f i j
  set XiOff := ∑ i, ∑ j, ∑ k, xiFluxTerm w metricXi U i j k * f k j
  set XiDiag := ∑ i, ∑ j, ∑ k, xiFluxTerm w metricXi U i j k * f i j
  set EtaOff := ∑ i, ∑ j, ∑ k, etaFluxTerm w metricEta U i j k * f i k
  set EtaDiag := ∑ i, ∑ j, ∑ k, etaFluxTerm w metricEta U i j k * f i j
  set BndF := ∑ e, ∑ k, bndSpeedWeight w JEdge nEdge U uPlus e k *
    f (edgeNode P e k).1 (edgeNode P e k).2
  set BndG := ∑ e, ∑ k, bndSpeedWeight w JEdge nEdge U uPlus e k * g e k
  have hLhs1 : (∑ i, ∑ j, (w i * w j * jac i j - dt * ∑ k,
      (xiFluxTerm w metricXi U k j i + etaFluxTerm w metricEta U i k j -
        ∑ e, phiEdge P e i j k * bndSpeedWeight w JEdge nEdge U uPlus e k)) * f i j) =
      M - dt * (XiOff + EtaOff - BndF) := by
    have hTerm : ∀ i j, (w i * w j * jac i j - dt * ∑ k,
        (xiFluxTerm w metricXi U k j i + etaFluxTerm w metricEta U i k j -
          ∑ e, phiEdge P e i j k * bndSpeedWeight w JEdge nEdge U uPlus e k)) * f i j =
        (w i * w j * jac i j) * f i j -
        (dt * (∑ k, xiFluxTerm w metricXi U k j i * f i j) +
         dt * (∑ k, etaFluxTerm w metricEta U i k j * f i j) -
         dt * (∑ k, (∑ e, phiEdge P e i j k *
           bndSpeedWeight w JEdge nEdge U uPlus e k) * f i j)) := by
      intro i j
      have hK : ∀ k, (xiFluxTerm w metricXi U k j i + etaFluxTerm w metricEta U i k j -
          ∑ e, phiEdge P e i j k * bndSpeedWeight w JEdge nEdge U uPlus e k) * f i j =
          xiFluxTerm w metricXi U k j i * f i j + etaFluxTerm w metricEta U i k j * f i j -
          (∑ e, phiEdge P e i j k * bndSpeedWeight w JEdge nEdge U uPlus e k) * f i j :=
        fun _ => by ring
      rw [sub_mul]; conv_lhs => rhs; rw [mul_assoc, Finset.sum_mul]
      simp_rw [hK, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_sub, mul_add]
    simp_rw [hTerm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hXiSwap, hEtaSwap, hPhi]; ring
  have hLhs2 : (∑ e, ∑ k, -(dt * bndSpeedWeight w JEdge nEdge U uPlus e k) * g e k) =
      -(dt * BndG) := by
    have hE : ∀ e k, -(dt * bndSpeedWeight w JEdge nEdge U uPlus e k) * g e k =
        -(dt * (bndSpeedWeight w JEdge nEdge U uPlus e k * g e k)) := fun _ _ => by ring
    simp_rw [hE, Finset.sum_neg_distrib, ← Finset.mul_sum]; rfl
  have hRhs : M - dt * ((∑ i, ∑ j, ∑ k, (xiFluxTerm w metricXi U i j k * (f k j - f i j) +
        etaFluxTerm w metricEta U i j k * (f i k - f i j))) +
      ∑ e, ∑ k, bndSpeedWeight w JEdge nEdge U uPlus e k *
        (g e k - f (edgeNode P e k).1 (edgeNode P e k).2)) =
      M - dt * ((XiOff - XiDiag) + (EtaOff - EtaDiag) + (BndG - BndF)) := by
    have hV : ∀ i j k, xiFluxTerm w metricXi U i j k * (f k j - f i j) +
        etaFluxTerm w metricEta U i j k * (f i k - f i j) =
        (xiFluxTerm w metricXi U i j k * f k j - xiFluxTerm w metricXi U i j k * f i j) +
        (etaFluxTerm w metricEta U i j k * f i k - etaFluxTerm w metricEta U i j k * f i j) :=
      fun _ _ _ => by ring
    have hB : ∀ e k, bndSpeedWeight w JEdge nEdge U uPlus e k *
        (g e k - f (edgeNode P e k).1 (edgeNode P e k).2) =
        bndSpeedWeight w JEdge nEdge U uPlus e k * g e k -
        bndSpeedWeight w JEdge nEdge U uPlus e k *
          f (edgeNode P e k).1 (edgeNode P e k).2 := fun _ _ => by ring
    simp_rw [hV, hB, Finset.sum_add_distrib, Finset.sum_sub_distrib]; rfl
  rw [hLhs1, hLhs2, hRhs]; linear_combination -dt * hDiagZero

private lemma eosUpdate_eval_linear {P d : ℕ}
    {w : Fin (P + 1) → ℝ} {jac : Fin (P + 1) → Fin (P + 1) → ℝ} (hVolNe : elementVolume w jac ≠ 0)
    (metricXi metricEta : Fin (P + 1) → Fin (P + 1) → Fin d → ℝ)
    (JEdge : QuadEdge → Fin (P + 1) → ℝ) (nEdge : QuadEdge → Fin (P + 1) → Fin d → ℝ)
    (hMet20 : ∀ i j : Fin (P + 1), ∑ k : Fin (P + 1),
      (gllDiffMatrix P i k • metricXi k j + gllDiffMatrix P j k • metricEta i k) = 0)
    (hVol hBnd : (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → Fin (d + 4) → ℝ)
    {dt : ℝ} (hdt : 0 < dt) (U Unext : Fin (P + 1) → Fin (P + 1) → Fin (d + 4) → ℝ)
    (uPlus : QuadEdge → Fin (P + 1) → Fin (d + 4) → ℝ)
    (hU : ∀ i j : Fin (P + 1), Admissible (U i j))
    (huPlus : ∀ e : QuadEdge, ∀ k : Fin (P + 1), Admissible (uPlus e k))
    (hDisc : dgsemFullyDiscrete w jac hVol dCPMinus dCPPlus hBnd dHLLCMinus
      metricXi metricEta JEdge nEdge dt U Unext uPlus)
    (Y : (Fin (d + 4) → ℝ) → ℝ) (hYadd : ∀ u v, Y (u + v) = Y u + Y v)
    (hYsmul : ∀ c u, Y (c • u) = c * Y u)
    (hYvol : ∀ uL uR n, Y (fluctTildeRed hVol dCPMinus dCPPlus uL uR n) =
      (velocity uL ⬝ᵥ n) * (Y uR - Y uL))
    (hYbnd : ∀ uMinus uPlus n, Admissible uMinus → Admissible uPlus →
      Y (fluctMinus hBnd dHLLCMinus uMinus uPlus n) =
        hllcMinStarSpeed uMinus uPlus n * (Y uPlus - Y uMinus)) :
    Y (cellAverage w jac Unext) = (∑ i, ∑ j,
        eosUpdateNodeWeight w jac metricXi metricEta JEdge nEdge U uPlus dt i j * Y (U i j)) +
      (∑ e, ∑ k, eosUpdateEdgeWeight w jac JEdge nEdge U uPlus dt e k * Y (uPlus e k)) := by
  have hYsum : ∀ {ι : Type} (s : Finset ι) (f : ι → Fin (d + 4) → ℝ),
      Y (∑ x ∈ s, f x) = ∑ x ∈ s, Y (f x) := fun s f => by
    induction s using Finset.cons_induction with
    | empty => simpa using hYsmul 0 0
    | cons a s _ ih => rw [Finset.sum_cons, hYadd, ih, Finset.sum_cons]
  have hW := eosUpdate_weighted_identity w jac metricXi metricEta JEdge nEdge hMet20 U uPlus dt
    (fun i j => Y (U i j)) (fun e k => Y (uPlus e k))
  have hResNode : ∀ i j : Fin (P + 1), Y (dgsemSpatialResidual w hVol dCPMinus dCPPlus hBnd
        dHLLCMinus metricXi metricEta JEdge nEdge U uPlus i j) =
      (∑ k : Fin (P + 1), (xiFluxTerm w metricXi U i j k * (Y (U k j) - Y (U i j)) +
        etaFluxTerm w metricEta U i j k * (Y (U i k) - Y (U i j)))) +
      ∑ e : QuadEdge, ∑ k : Fin (P + 1), (phiEdge P e i j k * w k * JEdge e k) *
        Y (fluctMinus hBnd dHLLCMinus (U i j) (uPlus e k) (nEdge e k)) := by
    intro i j
    rw [dgsemSpatialResidual_def, hYadd, hYsmul,
      dgsemVolumeFluctSum_eq_reduced hVol dCPMinus dCPPlus
      U (normalAvgXi metricXi) (normalAvgEta metricEta)
        (eq_metId4nor metricXi metricEta hMet20) i j, dgsemVolumeFluctSumRed_def]
    congr 1
    · rw [hYsum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [hYadd, hYsmul, hYsmul, hYvol, hYvol]; simp only [xiFluxTerm, etaFluxTerm]; ring
    · rw [hYsum]; refine Finset.sum_congr rfl fun e _ => ?_
      rw [hYsum]; refine Finset.sum_congr rfl fun k _ => ?_; rw [hYsmul]
  have hRes : (∑ i, ∑ j, Y (dgsemSpatialResidual w hVol dCPMinus dCPPlus hBnd dHLLCMinus
        metricXi metricEta JEdge nEdge U uPlus i j)) =
      (∑ i, ∑ j, ∑ k, (xiFluxTerm w metricXi U i j k * (Y (U k j) - Y (U i j)) +
        etaFluxTerm w metricEta U i j k * (Y (U i k) - Y (U i j)))) +
      ∑ e, ∑ k, bndSpeedWeight w JEdge nEdge U uPlus e k *
        (Y (uPlus e k) - Y (U (edgeNode P e k).1 (edgeNode P e k).2)) := by
    simp_rw [hResNode]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_add_distrib, Finset.sum_add_distrib]; congr 1
    have hCongr : (∑ i, ∑ j, ∑ e, ∑ k, phiEdge P e i j k * w k * JEdge e k *
          Y (fluctMinus hBnd dHLLCMinus (U i j) (uPlus e k) (nEdge e k))) =
        ∑ i, ∑ j, ∑ e, ∑ k, phiEdge P e i j k * (bndSpeedWeight w JEdge nEdge U uPlus e k *
          (Y (uPlus e k) - Y (U (edgeNode P e k).1 (edgeNode P e k).2))) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun k _ => ?_
      by_cases h : edgeNode P e k = (i, j)
      · have hp : phiEdge P e i j k = 1 := by simp [phiEdge_apply, h]
        have hUeq : U i j = edgeState P U e k := by
          rw [edgeState_apply, congrArg Prod.fst h, congrArg Prod.snd h]
        have huM : Admissible (edgeState P U e k) := by rw [edgeState_apply]; exact hU _ _
        rw [hp, hUeq, hYbnd _ _ _ huM (huPlus e k)]
        dsimp only [bndSpeedWeight]; rw [edgeState_apply]; ring
      · have hp : phiEdge P e i j k = 0 := by simp [phiEdge_apply, h]
        rw [hp]; ring
    rw [hCongr, sum_phiEdge]
  have hStep : (∑ i, ∑ j, (w i * w j * jac i j) * Y (U i j)) -
        dt * ((∑ i, ∑ j, ∑ k, (xiFluxTerm w metricXi U i j k * (Y (U k j) - Y (U i j)) +
          etaFluxTerm w metricEta U i j k * (Y (U i k) - Y (U i j)))) +
        ∑ e, ∑ k, bndSpeedWeight w JEdge nEdge U uPlus e k *
          (Y (uPlus e k) - Y (U (edgeNode P e k).1 (edgeNode P e k).2))) =
      elementVolume w jac * Y (cellAverage w jac Unext) := by
    rw [← hRes, cellAverage_apply]; simp_rw [hYsum, hYsmul]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hd := congrArg Y (hDisc i j); have h0 : Y 0 = 0 := by simpa using hYsmul 0 0
    rw [hYadd, hYsmul, h0] at hd
    have hsub : Y (Unext i j - U i j) = Y (Unext i j) - Y (U i j) := by
      have h := hYadd (Unext i j - U i j) (U i j); rw [sub_add_cancel] at h; linarith
    rw [hsub] at hd
    have h1 : (w i * w j * jac i j / dt) * (Y (Unext i j) - Y (U i j)) =
        -Y (dgsemSpatialResidual w hVol dCPMinus dCPPlus hBnd dHLLCMinus
          metricXi metricEta JEdge nEdge U uPlus i j) := by linarith
    calc (w i * w j * jac i j) * Y (U i j) - dt * Y (dgsemSpatialResidual w hVol dCPMinus dCPPlus
            hBnd dHLLCMinus metricXi metricEta JEdge nEdge U uPlus i j)
        = (w i * w j * jac i j) * Y (Unext i j) - dt * ((w i * w j * jac i j / dt) *
            (Y (Unext i j) - Y (U i j)) + Y (dgsemSpatialResidual w hVol dCPMinus dCPPlus hBnd
              dHLLCMinus metricXi metricEta JEdge nEdge U uPlus i j)) := by
          field_simp [hdt.ne']; ring
      _ = elementVolume w jac * (w i * w j * jac i j / elementVolume w jac * Y (Unext i j)) := by
          rw [h1, neg_add_cancel, mul_zero, sub_zero, ← mul_assoc, mul_div_cancel₀ _ hVolNe]
  apply mul_left_cancel₀ hVolNe
  have hLhs : elementVolume w jac * ((∑ i, ∑ j, eosUpdateNodeWeight w jac metricXi metricEta JEdge
          nEdge U uPlus dt i j * Y (U i j)) +
        (∑ e, ∑ k, eosUpdateEdgeWeight w jac JEdge nEdge U uPlus dt e k * Y (uPlus e k))) =
      (∑ i, ∑ j, (w i * w j * jac i j - dt * ∑ k,
          (xiFluxTerm w metricXi U k j i + etaFluxTerm w metricEta U i k j -
            ∑ e, phiEdge P e i j k * bndSpeedWeight w JEdge nEdge U uPlus e k)) * Y (U i j)) +
        (∑ e, ∑ k, -(dt * bndSpeedWeight w JEdge nEdge U uPlus e k) * Y (uPlus e k)) := by
    simp_rw [eosUpdateNodeWeight_apply, eosUpdateEdgeWeight_apply,
      div_mul_eq_mul_div, ← Finset.sum_div, ← add_div]
    rw [mul_div_cancel₀ _ hVolNe]
    dsimp only [xiFluxTerm, etaFluxTerm, bndSpeedWeight, hllcMinStarSpeed]
    refine congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
      (Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun k _ => by ring)
    congr 2; congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [normalAvgXi_swap, normalAvgEta_swap, mul_sub, Finset.mul_sum]
    exact congrArg₂ (· - ·) (by ring) (Finset.sum_congr rfl fun e _ => by ring)
  rw [hLhs, hW, hStep]

private lemma convexComb_mem_stencil_Icc {P d : ℕ}
    (U : Fin (P + 1) → Fin (P + 1) → Fin (d + 4) → ℝ)
    (uPlus : QuadEdge → Fin (P + 1) → Fin (d + 4) → ℝ)
    (α : Fin (P + 1) → Fin (P + 1) → ℝ) (β : QuadEdge → Fin (P + 1) → ℝ)
    (hα : ∀ i j, 0 ≤ α i j) (hβ : ∀ e k, 0 ≤ β e k)
    (hSum : (∑ i, ∑ j, α i j) + (∑ e, ∑ k, β e k) = 1) (Y : (Fin (d + 4) → ℝ) → ℝ) (yBar : ℝ)
    (hComb : yBar = (∑ i, ∑ j, α i j * Y (U i j)) + (∑ e, ∑ k, β e k * Y (uPlus e k))) :
    let S := Finset.univ.image (fun ij : Fin (P + 1) × Fin (P + 1) => Y (U ij.1 ij.2)) ∪
      Finset.univ.image (fun ek : QuadEdge × Fin (P + 1) => Y (uPlus ek.1 ek.2))
    have hne : S.Nonempty :=
      ⟨Y (U 0 0), Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (0, 0)))⟩
    S.min' hne ≤ yBar ∧ yBar ≤ S.max' hne := by
  intro S hne
  have hN : ∀ i j, Y (U i j) ∈ S := fun i j =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j)))
  have hE : ∀ e k, Y (uPlus e k) ∈ S := fun e k =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (e, k)))
  refine ⟨?_, ?_⟩
  · have h1 : (∑ i, ∑ j, α i j * S.min' hne) ≤ ∑ i, ∑ j, α i j * Y (U i j) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (Finset.min'_le S _ (hN i j)) (hα i j)
    have h2 : (∑ e, ∑ k, β e k * S.min' hne) ≤ ∑ e, ∑ k, β e k * Y (uPlus e k) :=
      Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (Finset.min'_le S _ (hE e k)) (hβ e k)
    simp_rw [← Finset.sum_mul] at h1 h2
    have hAdd := add_le_add h1 h2; rwa [← add_mul, hSum, one_mul, ← hComb] at hAdd
  · have h1 : (∑ i, ∑ j, α i j * Y (U i j)) ≤ ∑ i, ∑ j, α i j * S.max' hne :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (Finset.le_max' S _ (hN i j)) (hα i j)
    have h2 : (∑ e, ∑ k, β e k * Y (uPlus e k)) ≤ ∑ e, ∑ k, β e k * S.max' hne :=
      Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (Finset.le_max' S _ (hE e k)) (hβ e k)
    simp_rw [← Finset.sum_mul] at h1 h2
    have hAdd := add_le_add h1 h2; rwa [← add_mul, hSum, one_mul, ← hComb] at hAdd

/-- Unconditional discrete convex-combination representation and discrete maximum principles for
`(Γ, Π)` (`main.tex:1575, 1600–1632`) under CFL condition (80b) (`dgsemCFL_B`). -/
theorem dgsem_eos_convexComb_and_max_principle {P d : ℕ}
    {w : Fin (P + 1) → ℝ} {jac : Fin (P + 1) → Fin (P + 1) → ℝ}
    (hw : ∀ i : Fin (P + 1), 0 < w i) (hjac : ∀ i j : Fin (P + 1), 0 < jac i j)
    (metricXi metricEta : Fin (P + 1) → Fin (P + 1) → Fin d → ℝ)
    (JEdge : QuadEdge → Fin (P + 1) → ℝ) (nEdge : QuadEdge → Fin (P + 1) → Fin d → ℝ)
    (hJEdge : ∀ e : QuadEdge, ∀ k : Fin (P + 1), 0 ≤ JEdge e k)
    (hMet20 : ∀ i j : Fin (P + 1), ∑ k : Fin (P + 1),
      (gllDiffMatrix P i k • metricXi k j + gllDiffMatrix P j k • metricEta i k) = 0)
    (hVol hBnd : (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → Fin (d + 4) → ℝ)
    (hYVol : ∀ uL uR : Fin (d + 4) → ℝ, ∀ n : Fin d → ℝ,
      gammaParam (hVol uL uR n) = 0 ∧ piParam (hVol uL uR n) = 0)
    (hYBnd : ∀ uL uR : Fin (d + 4) → ℝ, ∀ n : Fin d → ℝ,
      gammaParam (hBnd uL uR n) = 0 ∧ piParam (hBnd uL uR n) = 0)
    {dt : ℝ} (hdt : 0 < dt) (U Unext : Fin (P + 1) → Fin (P + 1) → Fin (d + 4) → ℝ)
    (uPlus : QuadEdge → Fin (P + 1) → Fin (d + 4) → ℝ)
    (hU : ∀ i j : Fin (P + 1), Admissible (U i j))
    (huPlus : ∀ e : QuadEdge, ∀ k : Fin (P + 1), Admissible (uPlus e k))
    (hcfl : dgsemCFL_B w jac metricXi metricEta JEdge nEdge U uPlus dt)
    (hDisc : dgsemFullyDiscrete w jac hVol dCPMinus dCPPlus hBnd dHLLCMinus
      metricXi metricEta JEdge nEdge dt U Unext uPlus) :
    let α := eosUpdateNodeWeight w jac metricXi metricEta JEdge nEdge U uPlus dt
    let β := eosUpdateEdgeWeight w jac JEdge nEdge U uPlus dt
    let stencil : ((Fin (d + 4) → ℝ) → ℝ) → Finset ℝ := fun Y =>
      Finset.univ.image (fun ij : Fin (P + 1) × Fin (P + 1) => Y (U ij.1 ij.2)) ∪
      Finset.univ.image (fun ek : QuadEdge × Fin (P + 1) => Y (uPlus ek.1 ek.2))
    let hne : ∀ Y, (stencil Y).Nonempty := fun Y =>
      ⟨Y (U 0 0), Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (0, 0)))⟩
    (∀ i j : Fin (P + 1), 0 ≤ α i j) ∧ (∀ e : QuadEdge, ∀ k : Fin (P + 1), 0 ≤ β e k) ∧
    ((∑ i : Fin (P + 1), ∑ j : Fin (P + 1), α i j) +
      (∑ e : QuadEdge, ∑ k : Fin (P + 1), β e k) = 1) ∧
    (gammaParam (cellAverage w jac Unext) =
      (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), α i j * gammaParam (U i j)) +
      (∑ e : QuadEdge, ∑ k : Fin (P + 1), β e k * gammaParam (uPlus e k))) ∧
    (piParam (cellAverage w jac Unext) =
      (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), α i j * piParam (U i j)) +
      (∑ e : QuadEdge, ∑ k : Fin (P + 1), β e k * piParam (uPlus e k))) ∧
    ((stencil gammaParam).min' (hne gammaParam) ≤ gammaParam (cellAverage w jac Unext) ∧
      gammaParam (cellAverage w jac Unext) ≤ (stencil gammaParam).max' (hne gammaParam)) ∧
    ((stencil piParam).min' (hne piParam) ≤ piParam (cellAverage w jac Unext) ∧
      piParam (cellAverage w jac Unext) ≤ (stencil piParam).max' (hne piParam)) := by
  dsimp only
  have hVolPos : 0 < elementVolume w jac := elementVolume_pos hw hjac
  have hVolNe : elementVolume w jac ≠ 0 := hVolPos.ne'
  have hα_nn : ∀ i j : Fin (P + 1),
      0 ≤ eosUpdateNodeWeight w jac metricXi metricEta JEdge nEdge U uPlus dt i j := fun i j => by
    rw [eosUpdateNodeWeight_apply]; refine div_nonneg ?_ hVolPos.le
    have hm : 0 < w i * w j * jac i j := mul_pos (mul_pos (hw i) (hw j)) (hjac i j)
    have hc := hcfl i j
    rw [← Finset.sum_div, mul_div_assoc', div_le_one hm] at hc; linarith
  have hβ_nn : ∀ e : QuadEdge, ∀ k : Fin (P + 1),
      0 ≤ eosUpdateEdgeWeight w jac JEdge nEdge U uPlus dt e k := fun e k => by
    rw [eosUpdateEdgeWeight_apply, ← mul_assoc]
    have h1 : 0 ≤ dt * (w k * JEdge e k) := mul_nonneg hdt.le (mul_nonneg (hw k).le (hJEdge e k))
    have h2 : min (hllcStarSpeed (edgeState P U e k) (uPlus e k) (nEdge e k)
        (hllcWaveSpeedLeft (edgeState P U e k) (uPlus e k) (nEdge e k))
        (hllcWaveSpeedRight (edgeState P U e k) (uPlus e k) (nEdge e k))) 0 ≤ 0 := min_le_right _ 0
    exact div_nonneg (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos h1 h2)) hVolPos.le
  have hSumOne :
      (∑ i, ∑ j, eosUpdateNodeWeight w jac metricXi metricEta JEdge nEdge U uPlus dt i j) +
      (∑ e, ∑ k, eosUpdateEdgeWeight w jac JEdge nEdge U uPlus dt e k) = 1 := by
    have hW := eosUpdate_weighted_identity w jac metricXi metricEta JEdge nEdge hMet20 U uPlus dt
      (fun _ _ => 1) (fun _ _ => 1)
    simp only [sub_self, mul_zero, Finset.sum_const_zero, add_zero, mul_one,
      ← elementVolume_apply, sub_zero] at hW
    simp_rw [eosUpdateNodeWeight_apply, eosUpdateEdgeWeight_apply, ← Finset.sum_div, ← add_div]
    rw [← div_self hVolNe]; congr 1
    dsimp only [xiFluxTerm, etaFluxTerm, bndSpeedWeight, hllcMinStarSpeed] at hW
    rw [← hW]
    refine congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
      (Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun k _ => by ring)
    refine congrArg (fun s => w i * w j * jac i j - dt * s) (Finset.sum_congr rfl fun k _ => ?_)
    rw [normalAvgXi_swap, normalAvgEta_swap, mul_sub, Finset.mul_sum]
    exact congrArg₂ (· - ·) (by ring) (Finset.sum_congr rfl fun e _ => by ring)
  have hΓVol : ∀ uL uR n, gammaParam (fluctTildeRed hVol dCPMinus dCPPlus uL uR n) =
      (velocity uL ⬝ᵥ n) * (gammaParam uR - gammaParam uL) := fun uL uR n => by
    rw [fluctTildeRed_def, gammaParam_sub, gammaParam_add, gammaParam_add,
      (hYVol uL uR n).1, (hYVol uR uL n).1, gammaParam_dCPMinus, gammaParam_dCPPlus,
      jump_def, jump_def]; ring
  have hPiVol : ∀ uL uR n, piParam (fluctTildeRed hVol dCPMinus dCPPlus uL uR n) =
      (velocity uL ⬝ᵥ n) * (piParam uR - piParam uL) := fun uL uR n => by
    rw [fluctTildeRed_def, piParam_sub, piParam_add, piParam_add,
      (hYVol uL uR n).2, (hYVol uR uL n).2, piParam_dCPMinus, piParam_dCPPlus,
      jump_def, jump_def]; ring
  have hΓBnd : ∀ uMinus uPlus n, Admissible uMinus → Admissible uPlus →
      gammaParam (fluctMinus hBnd dHLLCMinus uMinus uPlus n) =
        hllcMinStarSpeed uMinus uPlus n * (gammaParam uPlus - gammaParam uMinus) :=
    fun uM uP n huM huP => by
      rw [fluctMinus_def, gammaParam_add, gammaParam_sub, (hYBnd uM uP n).1,
        gammaParam_physFluxDot, sub_zero, zero_add]
      exact gammaParam_dHLLCMinus huM huP n
  have hPiBnd : ∀ uMinus uPlus n, Admissible uMinus → Admissible uPlus →
      piParam (fluctMinus hBnd dHLLCMinus uMinus uPlus n) =
        hllcMinStarSpeed uMinus uPlus n * (piParam uPlus - piParam uMinus) :=
    fun uM uP n huM huP => by
      rw [fluctMinus_def, piParam_add, piParam_sub, (hYBnd uM uP n).2,
        piParam_physFluxDot, sub_zero, zero_add]
      exact piParam_dHLLCMinus huM huP n
  have hΓComb := eosUpdate_eval_linear hVolNe metricXi metricEta JEdge nEdge hMet20 hVol hBnd hdt
    U Unext uPlus hU huPlus hDisc gammaParam gammaParam_add gammaParam_smul hΓVol hΓBnd
  have hPiComb := eosUpdate_eval_linear hVolNe metricXi metricEta JEdge nEdge hMet20 hVol hBnd hdt
    U Unext uPlus hU huPlus hDisc piParam piParam_add piParam_smul hPiVol hPiBnd
  exact ⟨hα_nn, hβ_nn, hSumOne, hΓComb, hPiComb,
    convexComb_mem_stencil_Icc U uPlus _ _ hα_nn hβ_nn hSumOne gammaParam _ hΓComb,
    convexComb_mem_stencil_Icc U uPlus _ _ hα_nn hβ_nn hSumOne piParam _ hPiComb⟩

/-- Discrete maximum principle on uniform bounds `[m_Γ, M_Γ]` and `[m_Π, M_Π]` for `(Γ, Π)`
under CFL condition (80b) (`dgsemCFL_B`). -/
theorem dgsem_eos_bounds_of_nodal_and_edge_bounds {P d : ℕ}
    {w : Fin (P + 1) → ℝ} {jac : Fin (P + 1) → Fin (P + 1) → ℝ}
    (hw : ∀ i : Fin (P + 1), 0 < w i) (hjac : ∀ i j : Fin (P + 1), 0 < jac i j)
    (metricXi metricEta : Fin (P + 1) → Fin (P + 1) → Fin d → ℝ)
    (JEdge : QuadEdge → Fin (P + 1) → ℝ) (nEdge : QuadEdge → Fin (P + 1) → Fin d → ℝ)
    (hJEdge : ∀ e : QuadEdge, ∀ k : Fin (P + 1), 0 ≤ JEdge e k)
    (hMet20 : ∀ i j : Fin (P + 1), ∑ k : Fin (P + 1),
      (gllDiffMatrix P i k • metricXi k j + gllDiffMatrix P j k • metricEta i k) = 0)
    (hVol hBnd : (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → Fin (d + 4) → ℝ)
    (hYVol : ∀ uL uR : Fin (d + 4) → ℝ, ∀ n : Fin d → ℝ,
      gammaParam (hVol uL uR n) = 0 ∧ piParam (hVol uL uR n) = 0)
    (hYBnd : ∀ uL uR : Fin (d + 4) → ℝ, ∀ n : Fin d → ℝ,
      gammaParam (hBnd uL uR n) = 0 ∧ piParam (hBnd uL uR n) = 0)
    {dt mΓ MΓ mPi MPi : ℝ} (hdt : 0 < dt)
    (U Unext : Fin (P + 1) → Fin (P + 1) → Fin (d + 4) → ℝ)
    (uPlus : QuadEdge → Fin (P + 1) → Fin (d + 4) → ℝ)
    (hU : ∀ i j : Fin (P + 1), Admissible (U i j))
    (huPlus : ∀ e : QuadEdge, ∀ k : Fin (P + 1), Admissible (uPlus e k))
    (hNodeBnd : ∀ i j : Fin (P + 1), mΓ ≤ gammaParam (U i j) ∧ gammaParam (U i j) ≤ MΓ ∧
      mPi ≤ piParam (U i j) ∧ piParam (U i j) ≤ MPi)
    (hEdgeBnd : ∀ e : QuadEdge, ∀ k : Fin (P + 1),
      mΓ ≤ gammaParam (uPlus e k) ∧ gammaParam (uPlus e k) ≤ MΓ ∧
      mPi ≤ piParam (uPlus e k) ∧ piParam (uPlus e k) ≤ MPi)
    (hcfl : dgsemCFL_B w jac metricXi metricEta JEdge nEdge U uPlus dt)
    (hDisc : dgsemFullyDiscrete w jac hVol dCPMinus dCPPlus hBnd dHLLCMinus
      metricXi metricEta JEdge nEdge dt U Unext uPlus) :
    mΓ ≤ gammaParam (cellAverage w jac Unext) ∧ gammaParam (cellAverage w jac Unext) ≤ MΓ ∧
    mPi ≤ piParam (cellAverage w jac Unext) ∧ piParam (cellAverage w jac Unext) ≤ MPi := by
  obtain ⟨_, _, _, _, _, ⟨hΓmin, hΓmax⟩, ⟨hPimin, hPimax⟩⟩ :=
    dgsem_eos_convexComb_and_max_principle hw hjac metricXi metricEta JEdge nEdge hJEdge hMet20
      hVol hBnd hYVol hYBnd hdt U Unext uPlus hU huPlus hcfl hDisc
  refine ⟨le_trans (Finset.le_min' _ _ _ fun y hy => ?_) hΓmin,
    le_trans hΓmax (Finset.max'_le _ _ _ fun y hy => ?_),
    le_trans (Finset.le_min' _ _ _ fun y hy => ?_) hPimin,
    le_trans hPimax (Finset.max'_le _ _ _ fun y hy => ?_)⟩
  all_goals
    rcases Finset.mem_union.1 hy with hy | hy
    · rcases Finset.mem_image.1 hy with ⟨⟨i, j⟩, _, rfl⟩; simp only [hNodeBnd i j]
    · rcases Finset.mem_image.1 hy with ⟨⟨e, k⟩, _, rfl⟩; simp only [hEdgeBnd e k]

end

end Papers.arxiv_2203_11184
