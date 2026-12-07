module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rick Schieni, Chengwei Zhao, Michael
   Malisoff, Laurent Burlion, "Reference Governor Design in the Presence of Uncertain Polynomial
   Constraints", arXiv:2211.06310 (v2), https://arxiv.org/abs/2211.06310. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.RobustOutputSet
public import Papers.arxiv_2211_06310.LiftedDynamics
public import Papers.arxiv_2211_06310.UncertainConstraints

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Compact

/-!
# Uncertain Nonlinear MOAS Inner Approximation and Reference Governor Design

This module formalizes the maximal output admissible set (MOAS) inner-approximation scheme and
online reference governor update law from Sections 3.2 and 3.3 of Schieni, Zhao, Malisoff, and
Burlion (`arXiv:2211.06310v2`):

1. **Augmented-index bridge**: `augToFin`, `extIdxEquivPolyExtIdx`, and
   `polyExtVec_augToFin_apply`, identifying lifted monomial vectors on `Fin n_x ⊕ Fin n_v` with
   those on `Fin (n_x + n_v)`.
2. **Exact nonlinear uncertain MOAS & finite determination (`Eq. (21)`)**:
   `nonlinearMOASHorizon`, `nonlinearMOAS`, `IsFinitelyDeterminedMOAS`, and
   `nonlinearMOAS_eq_horizon_of_isFinitelyDetermined`.
3. **Two-step surrogate MOAS & inner-approximation inclusion (`Eq. (24)`)**:
   `linearAugMOAS`, `disturbanceBox`, `liftedDisturbance_mem_box`, `surrConstraintSet`,
   `surrogateMOASHorizon`, `surrogateMOAS`, `surrogateMOAS_isCompact_convex_finitelyDetermined`,
   and the main inner-approximation inclusion theorem `innerApprox_subset_nonlinearMOAS`.
4. **Online reference governor update, recursive feasibility, and exponential reference decay
   (`Section 3.3`, `Eqs. (25)–(27)`)**:
   `governorAdmissibleSet`, `exists_minNorm_initialRef`, `feasibleLambdaSet`, `optimalLambda`,
   `zero_mem_feasibleLambdaSet`, `isGreatest_optimalLambda`, `governorClosedLoop`,
   `governorState`, `governorRef`, `governor_closedLoop_admissible`,
   `governor_closedLoop_polyEval_le`, `governor_closedLoop_ref_norm_le`, and
   `tendsto_governor_closedLoop_ref_zero`.

## Source correspondence

Formalizes Sections 3.2 and 3.3 of `Main.tex` (`arXiv:2211.06310v2`)
under standard Lean axioms:
- Eq. (21): `nonlinearMOASHorizon`, `nonlinearMOAS`,
  `IsFinitelyDeterminedMOAS`, `nonlinearMOAS_eq_horizon_of_isFinitelyDetermined`.
- Step 1 (`Main.tex`, Section 3.2): `linearAugMOAS`, `disturbanceBox`,
  `exists_disturbanceBox_of_isBounded`, `liftedDisturbance_mem_box`.
- Step 2 & Eq. (24): `SurrConstraintIdx`, `surrConstraintMat`,
  `surrConstraintRhs`, `surrConstraintSet`, `surrogateMOASHorizon`, `surrogateMOAS`,
  `surrogateMOAS_isCompact_convex_finitelyDetermined`, `innerApprox_subset_nonlinearMOAS`.
- Eqs. (25)–(27): `governorAdmissibleSet`,
  `exists_minNorm_initialRef`, `feasibleLambdaSet`, `optimalLambda`,
  `zero_mem_feasibleLambdaSet`, `isGreatest_optimalLambda`, `governorClosedLoop`,
  `governorState`, `governorRef`, `governor_closedLoop_admissible`,
  `governor_closedLoop_polyEval_le`, `governor_closedLoop_ref_norm_le`,
  `tendsto_governor_closedLoop_ref_zero`.
-/

public section

namespace Papers.arxiv_2211_06310

open Filter
open scoped Topology Matrix Kronecker

/-! ### Index bridge between `Fin n_x ⊕ Fin n_v` and `Fin (n_x + n_v)` -/

section IndexBridge

/-- Reindex an augmented state-reference vector `augVec x v : Fin n_x ⊕ Fin n_v → ℝ` onto
`Fin (n_x + n_v) → ℝ` via `finSumFinEquiv.symm`. -/
def augToFin {n_x n_v : ℕ} (x : Fin n_x → ℝ) (v : Fin n_v → ℝ) : Fin (n_x + n_v) → ℝ :=
  augVec x v ∘ finSumFinEquiv.symm

/-- Definitional unfolding of `augToFin`. -/
theorem augToFin_def {n_x n_v : ℕ} (x : Fin n_x → ℝ) (v : Fin n_v → ℝ) :
    augToFin x v = augVec x v ∘ finSumFinEquiv.symm := by rfl

/-- Componentwise evaluation of `augToFin`. -/
@[simp]
theorem augToFin_apply {n_x n_v : ℕ} (x : Fin n_x → ℝ) (v : Fin n_v → ℝ)
    (k : Fin (n_x + n_v)) :
    augToFin x v k = augVec x v (finSumFinEquiv.symm k) := by rfl

/-- Equivalence between lifted indices `ExtIdx (Fin n_x ⊕ Fin n_v) p` and
`PolyExtIdx (n_x + n_v) p` induced by `finSumFinEquiv`. -/
def extIdxEquivPolyExtIdx (n_x n_v p : ℕ) :
    ExtIdx (Fin n_x ⊕ Fin n_v) p ≃ PolyExtIdx (n_x + n_v) p :=
  Equiv.sigmaCongrRight fun _ ↦ Sym.equivCongr finSumFinEquiv

/-- Definitional unfolding of `extIdxEquivPolyExtIdx`. -/
theorem extIdxEquivPolyExtIdx_def (n_x n_v p : ℕ) :
    extIdxEquivPolyExtIdx n_x n_v p =
      Equiv.sigmaCongrRight fun _ ↦ Sym.equivCongr finSumFinEquiv := by rfl

/-- Componentwise evaluation of `extIdxEquivPolyExtIdx`. -/
@[simp]
theorem extIdxEquivPolyExtIdx_apply (n_x n_v p : ℕ) (idx : ExtIdx (Fin n_x ⊕ Fin n_v) p) :
    extIdxEquivPolyExtIdx n_x n_v p idx =
      ⟨idx.1, Sym.equivCongr finSumFinEquiv idx.2⟩ := by rfl

/-- Lifted polynomial monomial evaluation on `augToFin x v` matches `extState (augVec x v)`
under `extIdxEquivPolyExtIdx`. -/
theorem polyExtVec_augToFin_apply {n_x n_v : ℕ} (x : Fin n_x → ℝ) (v : Fin n_v → ℝ)
    (p : ℕ) (idx : ExtIdx (Fin n_x ⊕ Fin n_v) p) :
    polyExtVec (augToFin x v) p (extIdxEquivPolyExtIdx n_x n_v p idx) =
      extState (augVec x v) p idx := by
  simp only [polyExtVec_apply, extIdxEquivPolyExtIdx_apply, extState_apply, monomialVec_apply,
    Sym.equivCongr_apply, Sym.val_eq_coe, Sym.coe_map, Multiset.map_map]
  congr 2
  ext a
  simp

end IndexBridge

/-! ### Exact nonlinear uncertain MOAS and finite determination (`Eq. (21)`) -/

section NonlinearMOAS

/-- Finite-horizon nonlinear uncertain maximal output admissible set $O_{t, X}$ (`Main.tex`
Section 3.2, Eq. (21)), consisting of pairs $((x_0, v_0), \theta)$ whose trajectories under
$v_0(k) = \beta^k v_0$ satisfy $f_i(x_v(k), \theta) \le h_i$ for all $k \le t$, all
disturbances $w(j) \in \mathbb{W}$ ($j < k$), and all $i \in \mathrm{Fin}\,n_c$. -/
def nonlinearMOASHorizon {n_x n_v n_w n_θ n_c p : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_v) ℝ)
    (Bw : Matrix (Fin n_x) (Fin n_w) ℝ) (β : ℝ)
    (sys : UncertainPolyConstraint (n_x + n_v) n_θ n_c p)
    (𝕎 : Set (Fin n_w → ℝ)) (t : ℕ) :
    Set (((Fin n_x → ℝ) × (Fin n_v → ℝ)) × (Fin n_θ → ℝ)) :=
  {q | ∀ k ≤ t, ∀ w : ℕ → Fin n_w → ℝ, (∀ j < k, w j ∈ 𝕎) → ∀ i : Fin n_c,
    sys.polyEval
      (augToFin (plantTraj A B Bw q.1.1 (virtualRef β q.1.2) w k) (virtualRef β q.1.2 k))
      q.2 i ≤ sys.h i}

/-- Definitional unfolding of `nonlinearMOASHorizon`. -/
theorem nonlinearMOASHorizon_def {n_x n_v n_w n_θ n_c p : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_v) ℝ)
    (Bw : Matrix (Fin n_x) (Fin n_w) ℝ) (β : ℝ)
    (sys : UncertainPolyConstraint (n_x + n_v) n_θ n_c p)
    (𝕎 : Set (Fin n_w → ℝ)) (t : ℕ) :
    nonlinearMOASHorizon A B Bw β sys 𝕎 t =
      {q | ∀ k ≤ t, ∀ w : ℕ → Fin n_w → ℝ, (∀ j < k, w j ∈ 𝕎) → ∀ i : Fin n_c,
        sys.polyEval
          (augToFin (plantTraj A B Bw q.1.1 (virtualRef β q.1.2) w k) (virtualRef β q.1.2 k))
          q.2 i ≤ sys.h i} := by rfl

/-- Membership characterization for `nonlinearMOASHorizon`. -/
@[simp]
theorem mem_nonlinearMOASHorizon_iff {n_x n_v n_w n_θ n_c p : ℕ}
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_v) ℝ}
    {Bw : Matrix (Fin n_x) (Fin n_w) ℝ} {β : ℝ}
    {sys : UncertainPolyConstraint (n_x + n_v) n_θ n_c p}
    {𝕎 : Set (Fin n_w → ℝ)} {t : ℕ}
    {q : ((Fin n_x → ℝ) × (Fin n_v → ℝ)) × (Fin n_θ → ℝ)} :
    q ∈ nonlinearMOASHorizon A B Bw β sys 𝕎 t ↔
      ∀ k ≤ t, ∀ w : ℕ → Fin n_w → ℝ, (∀ j < k, w j ∈ 𝕎) → ∀ i : Fin n_c,
        sys.polyEval
          (augToFin (plantTraj A B Bw q.1.1 (virtualRef β q.1.2) w k) (virtualRef β q.1.2 k))
          q.2 i ≤ sys.h i := by rfl

/-- The finite-horizon sets `nonlinearMOASHorizon` are antitone in the horizon `t`. -/
theorem nonlinearMOASHorizon_antitone {n_x n_v n_w n_θ n_c p : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_v) ℝ)
    (Bw : Matrix (Fin n_x) (Fin n_w) ℝ) (β : ℝ)
    (sys : UncertainPolyConstraint (n_x + n_v) n_θ n_c p)
    (𝕎 : Set (Fin n_w → ℝ)) :
    Antitone (nonlinearMOASHorizon A B Bw β sys 𝕎) :=
  fun _ _ hle _ hq k hk w hw i ↦ hq k (hk.trans hle) w hw i

/-- Exact nonlinear uncertain maximal output admissible set $O_{\infty, X}$ (`Main.tex`
Section 3.2, Eq. (21)), defined as $\bigcap_{t \in \mathbb{N}} O_{t, X}$. -/
def nonlinearMOAS {n_x n_v n_w n_θ n_c p : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_v) ℝ)
    (Bw : Matrix (Fin n_x) (Fin n_w) ℝ) (β : ℝ)
    (sys : UncertainPolyConstraint (n_x + n_v) n_θ n_c p)
    (𝕎 : Set (Fin n_w → ℝ)) :
    Set (((Fin n_x → ℝ) × (Fin n_v → ℝ)) × (Fin n_θ → ℝ)) :=
  ⋂ t : ℕ, nonlinearMOASHorizon A B Bw β sys 𝕎 t

/-- Definitional unfolding of `nonlinearMOAS`. -/
theorem nonlinearMOAS_def {n_x n_v n_w n_θ n_c p : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_v) ℝ)
    (Bw : Matrix (Fin n_x) (Fin n_w) ℝ) (β : ℝ)
    (sys : UncertainPolyConstraint (n_x + n_v) n_θ n_c p)
    (𝕎 : Set (Fin n_w → ℝ)) :
    nonlinearMOAS A B Bw β sys 𝕎 =
      ⋂ t : ℕ, nonlinearMOASHorizon A B Bw β sys 𝕎 t := by rfl

/-- Infinite-horizon trajectory characterization of `nonlinearMOAS` (`Eq. (21)`). -/
@[simp]
theorem mem_nonlinearMOAS_iff {n_x n_v n_w n_θ n_c p : ℕ}
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_v) ℝ}
    {Bw : Matrix (Fin n_x) (Fin n_w) ℝ} {β : ℝ}
    {sys : UncertainPolyConstraint (n_x + n_v) n_θ n_c p}
    {𝕎 : Set (Fin n_w → ℝ)}
    {q : ((Fin n_x → ℝ) × (Fin n_v → ℝ)) × (Fin n_θ → ℝ)} :
    q ∈ nonlinearMOAS A B Bw β sys 𝕎 ↔
      ∀ (k : ℕ) (w : ℕ → Fin n_w → ℝ), (∀ j < k, w j ∈ 𝕎) → ∀ i : Fin n_c,
        sys.polyEval
          (augToFin (plantTraj A B Bw q.1.1 (virtualRef β q.1.2) w k) (virtualRef β q.1.2 k))
          q.2 i ≤ sys.h i := by
  simp only [nonlinearMOAS, Set.mem_iInter, mem_nonlinearMOASHorizon_iff]
  exact ⟨fun h k w hw i ↦ h k k le_rfl w hw i, fun h t k _ w hw i ↦ h k w hw i⟩

/-- Finite determination predicate for $O_{\infty, X}$ (`Main.tex` Section 3.2): there exists
a finite horizon $t^*$ such that $O_{t, X} = O_{t^*, X}$ for all $t \ge t^*$. -/
def IsFinitelyDeterminedMOAS {n_x n_v n_w n_θ n_c p : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_v) ℝ)
    (Bw : Matrix (Fin n_x) (Fin n_w) ℝ) (β : ℝ)
    (sys : UncertainPolyConstraint (n_x + n_v) n_θ n_c p)
    (𝕎 : Set (Fin n_w → ℝ)) : Prop :=
  ∃ t_star : ℕ, ∀ t ≥ t_star,
    nonlinearMOASHorizon A B Bw β sys 𝕎 t = nonlinearMOASHorizon A B Bw β sys 𝕎 t_star

/-- Definitional unfolding of `IsFinitelyDeterminedMOAS`. -/
theorem isFinitelyDeterminedMOAS_def {n_x n_v n_w n_θ n_c p : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_v) ℝ)
    (Bw : Matrix (Fin n_x) (Fin n_w) ℝ) (β : ℝ)
    (sys : UncertainPolyConstraint (n_x + n_v) n_θ n_c p)
    (𝕎 : Set (Fin n_w → ℝ)) :
    IsFinitelyDeterminedMOAS A B Bw β sys 𝕎 =
      (∃ t_star : ℕ, ∀ t ≥ t_star,
        nonlinearMOASHorizon A B Bw β sys 𝕎 t = nonlinearMOASHorizon A B Bw β sys 𝕎 t_star) := by
  rfl

/-- If $O_{\infty, X}$ is finitely determined, then $O_{\infty, X} = O_{t^*, X}$ for a finite
horizon $t^* \in \mathbb{N}$. -/
theorem nonlinearMOAS_eq_horizon_of_isFinitelyDetermined {n_x n_v n_w n_θ n_c p : ℕ}
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_v) ℝ}
    {Bw : Matrix (Fin n_x) (Fin n_w) ℝ} {β : ℝ}
    {sys : UncertainPolyConstraint (n_x + n_v) n_θ n_c p}
    {𝕎 : Set (Fin n_w → ℝ)}
    (hfd : IsFinitelyDeterminedMOAS A B Bw β sys 𝕎) :
    ∃ t_star : ℕ,
      nonlinearMOAS A B Bw β sys 𝕎 = nonlinearMOASHorizon A B Bw β sys 𝕎 t_star := by
  obtain ⟨t_star, ht⟩ := hfd
  refine ⟨t_star, Set.Subset.antisymm (Set.iInter_subset _ t_star) fun q hq ↦ ?_⟩
  rw [nonlinearMOAS_def, Set.mem_iInter]
  intro t
  rcases le_or_gt t t_star with hle | hlt
  · exact nonlinearMOASHorizon_antitone A B Bw β sys 𝕎 hle hq
  · rw [ht t hlt.le]
    exact hq

end NonlinearMOAS

/-! ### Two-step surrogate MOAS and inner-approximation inclusion (`Main.tex` Section 3.2) -/

section TwoStepSurrogateMOAS

private lemma disturbanceTrajectory_phi11_eq_augVec {n_x n_v n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_v) ℝ)
    (Bw : Matrix (Fin n_x) (Fin n_w) ℝ) (x₀ : Fin n_x → ℝ) (β : ℝ)
    (v₀ : Fin n_v → ℝ) (w : ℕ → Fin n_w → ℝ) (k : ℕ) :
    Matrix.disturbanceTrajectory (phi11 A B β) (0 : Matrix _ Unit ℝ) (phi10 Bw)
      (augVec x₀ v₀) 0 w k =
    augVec (plantTraj A B Bw x₀ (virtualRef β v₀) w k) (virtualRef β v₀ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Matrix.disturbanceTrajectory_succ, ih, Matrix.zero_mulVec, add_zero,
        augVec_plantTraj_virtualRef_succ]

private lemma disturbanceTrajectory_extStateMat_eq_extState {n_x n_v n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_v) ℝ)
    (Bw : Matrix (Fin n_x) (Fin n_w) ℝ) (x₀ : Fin n_x → ℝ) (β : ℝ)
    (v₀ : Fin n_v → ℝ) (w : ℕ → Fin n_w → ℝ) (p k : ℕ) :
    Matrix.disturbanceTrajectory (extStateMat (phi11 A B β) (phi10 Bw) p)
      (0 : Matrix _ Unit ℝ) (extDistMat (phi11 A B β) (phi10 Bw) p)
      (extState (augVec x₀ v₀) p) 0
      (fun j ↦ kronVec
        (lowerExtState
          (augVec (plantTraj A B Bw x₀ (virtualRef β v₀) w j) (virtualRef β v₀ j)) p)
        (extState (w j) p)) k =
    extState (augVec (plantTraj A B Bw x₀ (virtualRef β v₀) w k) (virtualRef β v₀ k)) p := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Matrix.disturbanceTrajectory_succ, ih, Matrix.zero_mulVec, add_zero,
        augVec_plantTraj_virtualRef_succ, extState_linearStep]

/-- Step-1 linear augmented maximal output admissible set (`Main.tex` Section 3.2, Step 1)
for $x_v(k + 1) = \Phi_{1,1} x_v(k) + \Phi_{1,0} w(k)$ subject to
$x_v(k) \in \mathbb{X}_{\mathrm{lin}}$ and $w(k) \in \mathbb{W}$. -/
def linearAugMOAS {n_x n_v n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_v) ℝ)
    (Bw : Matrix (Fin n_x) (Fin n_w) ℝ) (β : ℝ)
    (𝕏_lin : Set (Fin n_x ⊕ Fin n_v → ℝ)) (𝕎 : Set (Fin n_w → ℝ)) :
    Set (Fin n_x ⊕ Fin n_v → ℝ) :=
  Dynamics.linearOutputAdmissibleSet (phi11 A B β) (phi10 Bw) 𝕏_lin 𝕎

/-- Definitional unfolding of `linearAugMOAS`. -/
theorem linearAugMOAS_def {n_x n_v n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_v) ℝ)
    (Bw : Matrix (Fin n_x) (Fin n_w) ℝ) (β : ℝ)
    (𝕏_lin : Set (Fin n_x ⊕ Fin n_v → ℝ)) (𝕎 : Set (Fin n_w → ℝ)) :
    linearAugMOAS A B Bw β 𝕏_lin 𝕎 =
      Dynamics.linearOutputAdmissibleSet (phi11 A B β) (phi10 Bw) 𝕏_lin 𝕎 := by rfl

/-- Membership characterization of `linearAugMOAS`. -/
@[simp]
theorem mem_linearAugMOAS_iff {n_x n_v n_w : ℕ}
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_v) ℝ}
    {Bw : Matrix (Fin n_x) (Fin n_w) ℝ} {β : ℝ}
    {𝕏_lin : Set (Fin n_x ⊕ Fin n_v → ℝ)} {𝕎 : Set (Fin n_w → ℝ)}
    {x_v : Fin n_x ⊕ Fin n_v → ℝ} :
    x_v ∈ linearAugMOAS A B Bw β 𝕏_lin 𝕎 ↔
      x_v ∈ Dynamics.linearOutputAdmissibleSet (phi11 A B β) (phi10 Bw) 𝕏_lin 𝕎 := by rfl

private lemma augVec_traj_mem_linearAugMOAS {n_x n_v n_w : ℕ}
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_v) ℝ}
    {Bw : Matrix (Fin n_x) (Fin n_w) ℝ} {β : ℝ}
    {𝕏_lin : Set (Fin n_x ⊕ Fin n_v → ℝ)} {𝕎 : Set (Fin n_w → ℝ)}
    {x₀ : Fin n_x → ℝ} {v₀ : Fin n_v → ℝ}
    (hx₀ : augVec x₀ v₀ ∈ linearAugMOAS A B Bw β 𝕏_lin 𝕎)
    {k : ℕ} {w : ℕ → Fin n_w → ℝ} (hw : ∀ j < k, w j ∈ 𝕎) :
    augVec (plantTraj A B Bw x₀ (virtualRef β v₀) w k) (virtualRef β v₀ k) ∈
      linearAugMOAS A B Bw β 𝕏_lin 𝕎 := by
  have hinv :=
    Dynamics.isRobustPositiveInvariantSet_linearOutputAdmissibleSet (phi11 A B β) (phi10 Bw)
      𝕏_lin 𝕎
  induction k with
  | zero => simpa using hx₀
  | succ k ih =>
      rw [augVec_plantTraj_virtualRef_succ]
      exact hinv.2 _ (ih fun j hj ↦ hw j (Nat.lt_succ_of_lt hj)) (w k) (hw k (Nat.lt_succ_self k))

/-- Symmetric hyperrectangle box $\{d : \iota \to \mathbb{R} \mid \forall i,\, |d_i| \le M\}$
of half-width `M`. -/
def disturbanceBox {ι : Type*} (M : ℝ) : Set (ι → ℝ) :=
  {d : ι → ℝ | ∀ idx : ι, |d idx| ≤ M}

/-- Definitional unfolding of `disturbanceBox`. -/
theorem disturbanceBox_def {ι : Type*} (M : ℝ) :
    disturbanceBox (ι := ι) M = {d : ι → ℝ | ∀ idx : ι, |d idx| ≤ M} := by rfl

/-- Coordinatewise membership characterization of `disturbanceBox`. -/
@[simp]
theorem mem_disturbanceBox_iff {ι : Type*} {M : ℝ} {d : ι → ℝ} :
    d ∈ disturbanceBox M ↔ ∀ idx : ι, |d idx| ≤ M := by rfl

/-- `disturbanceBox M` is closed in the product topology. -/
theorem isClosed_disturbanceBox {ι : Type*} (M : ℝ) :
    IsClosed (disturbanceBox (ι := ι) M) := by
  have heq : disturbanceBox (ι := ι) M = ⋂ idx : ι, {d : ι → ℝ | |d idx| ≤ M} := by
    ext d; simp
  rw [heq]
  exact isClosed_iInter fun idx ↦ isClosed_le (continuous_abs.comp (continuous_apply idx))
    continuous_const

/-- `disturbanceBox M` is convex. -/
theorem convex_disturbanceBox {ι : Type*} (M : ℝ) :
    Convex ℝ (disturbanceBox (ι := ι) M) := by
  intro d₁ hd₁ d₂ hd₂ a b ha hb hab idx
  simp only [mem_disturbanceBox_iff, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hd₁ hd₂ ⊢
  calc
    |a * d₁ idx + b * d₂ idx| ≤ |a * d₁ idx| + |b * d₂ idx| := abs_add_le _ _
    _ = a * |d₁ idx| + b * |d₂ idx| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * M + b * M := by
        gcongr
        · exact hd₁ idx
        · exact hd₂ idx
    _ = (a + b) * M := by ring
    _ = M := by rw [hab, one_mul]

/-- `disturbanceBox M` is bounded on any `Finite` index set. -/
theorem isBounded_disturbanceBox {ι : Type*} [Finite ι] (M : ℝ) :
    Bornology.IsBounded (disturbanceBox (ι := ι) M) := by
  have := Fintype.ofFinite ι
  refine (Metric.isBounded_closedBall (x := (0 : ι → ℝ)) (r := max M 0)).subset fun d hd ↦ ?_
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (le_max_right M 0)]
  intro idx
  exact (hd idx).trans (le_max_left M 0)

/-- `disturbanceBox M` is compact on any `Finite` index set. -/
theorem isCompact_disturbanceBox {ι : Type*} [Finite ι] (M : ℝ) :
    IsCompact (disturbanceBox (ι := ι) M) := by
  have := Fintype.ofFinite ι
  exact Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_disturbanceBox M, isBounded_disturbanceBox M⟩

private lemma abs_monomialVec_le_pow {ι : Type*} {y : ι → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hy : ∀ i : ι, |y i| ≤ B) (m : ℕ) (s : Sym ι m) :
    |monomialVec y m s| ≤ B ^ m := by
  rw [monomialVec_apply]
  have hprod : ∀ l : Multiset ι, (∀ i ∈ l, |y i| ≤ B) → |(l.map y).prod| ≤ B ^ l.card := by
    intro l
    induction l using Multiset.induction_on with
    | empty => intro _; simp
    | cons a t ih =>
        intro hl
        rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, abs_mul, pow_succ']
        have ha : |y a| ≤ B := hl a (Multiset.mem_cons_self a t)
        have ht : |(t.map y).prod| ≤ B ^ t.card :=
          ih fun i hi ↦ hl i (Multiset.mem_cons_of_mem hi)
        exact mul_le_mul ha ht (abs_nonneg _) hB
  have hres := hprod s.1 fun i _ ↦ hy i
  simpa [s.2] using hres

/-- Whenever `linearAugMOAS` and `𝕎` are bounded, there exists a uniform box half-width
`M_d ≥ 0` bounding `kronVec (lowerExtState x_v p) (extState w p)` for all `x_v ∈ linearAugMOAS`
and `w ∈ 𝕎`. -/
theorem exists_disturbanceBox_of_isBounded {n_x n_v n_w : ℕ}
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_v) ℝ}
    {Bw : Matrix (Fin n_x) (Fin n_w) ℝ} {β : ℝ}
    {𝕏_lin : Set (Fin n_x ⊕ Fin n_v → ℝ)} {𝕎 : Set (Fin n_w → ℝ)}
    (hBddX : Bornology.IsBounded (linearAugMOAS A B Bw β 𝕏_lin 𝕎))
    (hBddW : Bornology.IsBounded 𝕎) (p : ℕ) :
    ∃ M_d : ℝ, 0 ≤ M_d ∧
      ∀ x_v ∈ linearAugMOAS A B Bw β 𝕏_lin 𝕎, ∀ w ∈ 𝕎,
        kronVec (lowerExtState x_v p) (extState w p) ∈ disturbanceBox M_d := by
  obtain ⟨R_X, hR_X⟩ := hBddX.subset_closedBall 0
  obtain ⟨R_W, hR_W⟩ := hBddW.subset_closedBall 0
  let B_X : ℝ := max R_X 1
  let B_W : ℝ := max R_W 1
  have hBX1 : 1 ≤ B_X := le_max_right R_X 1
  have hBW1 : 1 ≤ B_W := le_max_right R_W 1
  have hBX0 : 0 ≤ B_X := zero_le_one.trans hBX1
  have hBW0 : 0 ≤ B_W := zero_le_one.trans hBW1
  refine ⟨B_X ^ p * B_W ^ p, mul_nonneg (pow_nonneg hBX0 p) (pow_nonneg hBW0 p), ?_⟩
  intro x_v hx_v w hw idx
  have hx_coord : ∀ c : Fin n_x ⊕ Fin n_v, |x_v c| ≤ B_X := fun c ↦
    ((norm_le_pi_norm x_v c).trans (mem_closedBall_zero_iff.mp (hR_X hx_v))).trans
      (le_max_left R_X 1)
  have hw_coord : ∀ a : Fin n_w, |w a| ≤ B_W := fun a ↦
    ((norm_le_pi_norm w a).trans (mem_closedBall_zero_iff.mp (hR_W hw))).trans
      (le_max_left R_W 1)
  have hlow : |lowerExtState x_v p idx.1| ≤ B_X ^ p := by
    rw [lowerExtState_apply]
    exact (abs_monomialVec_le_pow hBX0 hx_coord idx.1.1.1 idx.1.2).trans
      (pow_le_pow_right₀ hBX1 idx.1.1.2.le)
  have hext : |extState w p idx.2| ≤ B_W ^ p := by
    rw [extState_apply]
    exact (abs_monomialVec_le_pow hBW0 hw_coord (idx.2.1.1 + 1) idx.2.2).trans
      (pow_le_pow_right₀ hBW1 (Nat.succ_le_of_lt idx.2.1.2))
  simp only [kronVec_apply, abs_mul]
  exact mul_le_mul hlow hext (abs_nonneg _) (pow_nonneg hBX0 p)

/-- **Step 1 lifted disturbance bound (`Main.tex` Section 3.2, Step 1)**: along every trajectory
`x_v(k) = augVec (plantTraj A B Bw x₀ (virtualRef β v₀) w k) (virtualRef β v₀ k)` initialized in
`linearAugMOAS` with `∀ j ≤ k, w j ∈ 𝕎`, the lifted disturbance
`kronVec (lowerExtState (x_v k) p) (extState (w k) p)` lies in a uniform compact hyperrectangle
box `disturbanceBox M_d`. -/
theorem liftedDisturbance_mem_box {n_x n_v n_w : ℕ}
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_v) ℝ}
    {Bw : Matrix (Fin n_x) (Fin n_w) ℝ} {β : ℝ}
    {𝕏_lin : Set (Fin n_x ⊕ Fin n_v → ℝ)} {𝕎 : Set (Fin n_w → ℝ)}
    (hBddX : Bornology.IsBounded (linearAugMOAS A B Bw β 𝕏_lin 𝕎))
    (hBddW : Bornology.IsBounded 𝕎) (p : ℕ) :
    ∃ M_d : ℝ, 0 ≤ M_d ∧
      ∀ (x₀ : Fin n_x → ℝ) (v₀ : Fin n_v → ℝ),
        augVec x₀ v₀ ∈ linearAugMOAS A B Bw β 𝕏_lin 𝕎 →
        ∀ (k : ℕ) (w : ℕ → Fin n_w → ℝ), (∀ j ≤ k, w j ∈ 𝕎) →
          kronVec
            (lowerExtState
              (augVec (plantTraj A B Bw x₀ (virtualRef β v₀) w k) (virtualRef β v₀ k)) p)
            (extState (w k) p) ∈ disturbanceBox M_d := by
  obtain ⟨M_d, hMd, hbox⟩ := exists_disturbanceBox_of_isBounded hBddX hBddW p
  refine ⟨M_d, hMd, fun x₀ v₀ hx₀ k w hw ↦ ?_⟩
  exact hbox _
    (augVec_traj_mem_linearAugMOAS hx₀ fun j hj ↦ hw j hj.le)
    (w k) (hw k le_rfl)

/-- Row index type for the surrogate extended-state polyhedral constraints (`Main.tex` Section 3.2,
Step 2), combining the $2^{n_\theta} n_c$ vertex inequalities with upper and lower componentwise
box bounds $X_{v,\alpha} \le M_X$ and $-X_{v,\alpha} \le M_X$. -/
abbrev SurrConstraintIdx (n_θ n_c n_x n_v p : ℕ) :=
  ((Fin n_θ → Bool) × Fin n_c) ⊕ (ExtIdx (Fin n_x ⊕ Fin n_v) p ⊕ ExtIdx (Fin n_x ⊕ Fin n_v) p)

/-- Left-hand constraint matrix $C_{\mathrm{surr}}$ combining the vertex-reduced polynomial
inequalities (reindexed via `extIdxEquivPolyExtIdx`) and upper/lower box bounds on $X_v$. -/
def surrConstraintMat {n_x n_v n_θ n_c p : ℕ}
    (sys : UncertainPolyConstraint (n_x + n_v) n_θ n_c p)
    (θ_min θ_max : Fin n_θ → ℝ) :
    Matrix (SurrConstraintIdx n_θ n_c n_x n_v p) (ExtIdx (Fin n_x ⊕ Fin n_v) p) ℝ :=
  Matrix.of fun r idx ↦
    match r with
    | Sum.inl vi =>
        vertexConstraintMat sys θ_min θ_max vi (extIdxEquivPolyExtIdx n_x n_v p idx)
    | Sum.inr (Sum.inl idx₀) => if idx = idx₀ then 1 else 0
    | Sum.inr (Sum.inr idx₀) => if idx = idx₀ then -1 else 0

/-- Definitional unfolding of `surrConstraintMat`. -/
theorem surrConstraintMat_def {n_x n_v n_θ n_c p : ℕ}
    (sys : UncertainPolyConstraint (n_x + n_v) n_θ n_c p)
    (θ_min θ_max : Fin n_θ → ℝ) :
    surrConstraintMat sys θ_min θ_max =
      Matrix.of fun r idx ↦
        match r with
        | Sum.inl vi =>
            vertexConstraintMat sys θ_min θ_max vi (extIdxEquivPolyExtIdx n_x n_v p idx)
        | Sum.inr (Sum.inl idx₀) => if idx = idx₀ then 1 else 0
        | Sum.inr (Sum.inr idx₀) => if idx = idx₀ then -1 else 0 := by rfl

/-- Right-hand side vector $H_{\mathrm{surr}}$ combining the vertex-reduced bounds and uniform
box half-width $M_X$. -/
def surrConstraintRhs {n_x n_v n_θ n_c p : ℕ}
    (sys : UncertainPolyConstraint (n_x + n_v) n_θ n_c p)
    (θ_min θ_max : Fin n_θ → ℝ) (M_X : ℝ) :
    SurrConstraintIdx n_θ n_c n_x n_v p → ℝ :=
  fun r ↦
    match r with
    | Sum.inl vi => vertexConstraintRhs sys θ_min θ_max vi
    | Sum.inr _ => M_X

/-- Definitional unfolding of `surrConstraintRhs`. -/
theorem surrConstraintRhs_def {n_x n_v n_θ n_c p : ℕ}
    (sys : UncertainPolyConstraint (n_x + n_v) n_θ n_c p)
    (θ_min θ_max : Fin n_θ → ℝ) (M_X : ℝ) :
    surrConstraintRhs sys θ_min θ_max M_X = fun r ↦
      match r with
      | Sum.inl vi => vertexConstraintRhs sys θ_min θ_max vi
      | Sum.inr _ => M_X := by rfl

/-- Polyhedral surrogate state constraint set $\mathbb{X}_{\mathrm{surr}}$ (`Main.tex`
Section 3.2, Step 2), intersecting the $2^{n_\theta} n_c$ vertex inequalities with the
componentwise box bounds $|X_{v,\alpha}| \le M_X$. -/
def surrConstraintSet {n_x n_v n_θ n_c p : ℕ}
    (sys : UncertainPolyConstraint (n_x + n_v) n_θ n_c p)
    (θ_min θ_max : Fin n_θ → ℝ) (M_X : ℝ) :
    Set (ExtIdx (Fin n_x ⊕ Fin n_v) p → ℝ) :=
  {X_v | ∀ r : SurrConstraintIdx n_θ n_c n_x n_v p,
    (surrConstraintMat sys θ_min θ_max *ᵥ X_v) r ≤ surrConstraintRhs sys θ_min θ_max M_X r}

/-- Definitional unfolding of `surrConstraintSet`. -/
theorem surrConstraintSet_def {n_x n_v n_θ n_c p : ℕ}
    (sys : UncertainPolyConstraint (n_x + n_v) n_θ n_c p)
    (θ_min θ_max : Fin n_θ → ℝ) (M_X : ℝ) :
    surrConstraintSet sys θ_min θ_max M_X =
      {X_v | ∀ r : SurrConstraintIdx n_θ n_c n_x n_v p,
        (surrConstraintMat sys θ_min θ_max *ᵥ X_v) r ≤
          surrConstraintRhs sys θ_min θ_max M_X r} := by rfl

/-- Equivalence decomposing `X_v ∈ surrConstraintSet` into the vertex inequalities and the
componentwise box bounds `|X_v idx| ≤ M_X`. -/
@[simp]
theorem mem_surrConstraintSet_iff {n_x n_v n_θ n_c p : ℕ}
    {sys : UncertainPolyConstraint (n_x + n_v) n_θ n_c p}
    {θ_min θ_max : Fin n_θ → ℝ} {M_X : ℝ}
    {X_v : ExtIdx (Fin n_x ⊕ Fin n_v) p → ℝ} :
    X_v ∈ surrConstraintSet sys θ_min θ_max M_X ↔
      (∀ vi : (Fin n_θ → Bool) × Fin n_c,
        (vertexConstraintMat sys θ_min θ_max *ᵥ
          (X_v ∘ (extIdxEquivPolyExtIdx n_x n_v p).symm)) vi ≤
          vertexConstraintRhs sys θ_min θ_max vi) ∧
      (∀ idx : ExtIdx (Fin n_x ⊕ Fin n_v) p, |X_v idx| ≤ M_X) := by
  classical
  simp only [surrConstraintSet, Set.mem_ofPred_eq, Sum.forall, Matrix.mulVec, dotProduct,
    surrConstraintMat, surrConstraintRhs, Matrix.of_apply, Function.comp_apply]
  have hsum :
      ∀ vi : (Fin n_θ → Bool) × Fin n_c,
        (∑ q : PolyExtIdx (n_x + n_v) p,
          vertexConstraintMat sys θ_min θ_max vi q *
            X_v ((extIdxEquivPolyExtIdx n_x n_v p).symm q)) =
        ∑ idx : ExtIdx (Fin n_x ⊕ Fin n_v) p,
          vertexConstraintMat sys θ_min θ_max vi (extIdxEquivPolyExtIdx n_x n_v p idx) *
            X_v idx := by
    intro vi
    refine (Equiv.sum_comp (extIdxEquivPolyExtIdx n_x n_v p)
      (fun q : PolyExtIdx (n_x + n_v) p ↦
        vertexConstraintMat sys θ_min θ_max vi q *
          X_v ((extIdxEquivPolyExtIdx n_x n_v p).symm q))).symm.trans ?_
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [Equiv.symm_apply_apply]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨fun vi ↦ (hsum vi).le.trans (h1 vi),
      fun idx₀ ↦ abs_le.mpr ⟨?_, ?_⟩⟩,
    fun ⟨hv, hb⟩ ↦ ⟨fun vi ↦ (hsum vi).symm.le.trans (hv vi), fun idx₀ ↦ ?_, fun idx₀ ↦ ?_⟩⟩
  · have hneg := h3 idx₀
    simp only [ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at hneg
    linarith
  · have hpos := h2 idx₀
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at hpos
    exact hpos
  · simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact (abs_le.mp (hb idx₀)).2
  · simp only [ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    linarith [(abs_le.mp (hb idx₀)).1]

/-- `surrConstraintSet` is closed. -/
theorem isClosed_surrConstraintSet {n_x n_v n_θ n_c p : ℕ}
    (sys : UncertainPolyConstraint (n_x + n_v) n_θ n_c p)
    (θ_min θ_max : Fin n_θ → ℝ) (M_X : ℝ) :
    IsClosed (surrConstraintSet sys θ_min θ_max M_X) := by
  have heq : surrConstraintSet sys θ_min θ_max M_X =
      ⋂ r : SurrConstraintIdx n_θ n_c n_x n_v p,
        (fun X_v : ExtIdx (Fin n_x ⊕ Fin n_v) p → ℝ ↦
          (surrConstraintMat sys θ_min θ_max *ᵥ X_v) r) ⁻¹'
          Set.Iic (surrConstraintRhs sys θ_min θ_max M_X r) := by
    ext X_v; simp [surrConstraintSet]
  rw [heq]
  refine isClosed_iInter fun r ↦ isClosed_Iic.preimage ?_
  exact (continuous_apply r).comp
    (Matrix.mulVecLin (surrConstraintMat sys θ_min θ_max)).continuous_of_finiteDimensional

/-- `surrConstraintSet` is convex. -/
theorem convex_surrConstraintSet {n_x n_v n_θ n_c p : ℕ}
    (sys : UncertainPolyConstraint (n_x + n_v) n_θ n_c p)
    (θ_min θ_max : Fin n_θ → ℝ) (M_X : ℝ) :
    Convex ℝ (surrConstraintSet sys θ_min θ_max M_X) := by
  intro X₁ hX₁ X₂ hX₂ a b ha hb hab r
  simp only [surrConstraintSet, Set.mem_ofPred_eq] at hX₁ hX₂ ⊢
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  calc
    a * (surrConstraintMat sys θ_min θ_max *ᵥ X₁) r +
        b * (surrConstraintMat sys θ_min θ_max *ᵥ X₂) r
      ≤ a * surrConstraintRhs sys θ_min θ_max M_X r +
          b * surrConstraintRhs sys θ_min θ_max M_X r := by
        gcongr
        · exact hX₁ r
        · exact hX₂ r
    _ = (a + b) * surrConstraintRhs sys θ_min θ_max M_X r := by ring
    _ = surrConstraintRhs sys θ_min θ_max M_X r := by rw [hab, one_mul]

/-- `surrConstraintSet` is bounded. -/
theorem isBounded_surrConstraintSet {n_x n_v n_θ n_c p : ℕ}
    (sys : UncertainPolyConstraint (n_x + n_v) n_θ n_c p)
    (θ_min θ_max : Fin n_θ → ℝ) (M_X : ℝ) :
    Bornology.IsBounded (surrConstraintSet sys θ_min θ_max M_X) := by
  refine (Metric.isBounded_closedBall (x := 0) (r := max M_X 0)).subset fun X_v hX ↦ ?_
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (le_max_right M_X 0)]
  intro idx
  exact ((mem_surrConstraintSet_iff.mp hX).2 idx).trans (le_max_left M_X 0)

/-- `surrConstraintSet` is compact. -/
theorem isCompact_surrConstraintSet {n_x n_v n_θ n_c p : ℕ}
    (sys : UncertainPolyConstraint (n_x + n_v) n_θ n_c p)
    (θ_min θ_max : Fin n_θ → ℝ) (M_X : ℝ) :
    IsCompact (surrConstraintSet sys θ_min θ_max M_X) :=
  Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_surrConstraintSet sys θ_min θ_max M_X,
      isBounded_surrConstraintSet sys θ_min θ_max M_X⟩

/-- Finite-horizon surrogate extended-state output admissible set (`Main.tex` Section 3.2,
Step 2) for $X_v(k + 1) = \Phi X_v(k) + \Phi_w d(k)$ under $X_v(k) \in \mathbb{X}_{\mathrm{surr}}$
and $d(k) \in \Omega_w$. -/
noncomputable def surrogateMOASHorizon {n_x n_v n_w n_θ n_c p : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_v) ℝ)
    (Bw : Matrix (Fin n_x) (Fin n_w) ℝ) (β : ℝ)
    (sys : UncertainPolyConstraint (n_x + n_v) n_θ n_c p)
    (θ_min θ_max : Fin n_θ → ℝ) (M_X : ℝ)
    (Ω_w : Set (LowerExtIdx (Fin n_x ⊕ Fin n_v) p × ExtIdx (Fin n_w) p → ℝ))
    (t : ℕ) : Set (ExtIdx (Fin n_x ⊕ Fin n_v) p → ℝ) :=
  Dynamics.linearOutputAdmissibleHorizon
    (extStateMat (phi11 A B β) (phi10 Bw) p)
    (extDistMat (phi11 A B β) (phi10 Bw) p)
    (surrConstraintSet sys θ_min θ_max M_X) Ω_w t

/-- Definitional unfolding of `surrogateMOASHorizon`. -/
theorem surrogateMOASHorizon_def {n_x n_v n_w n_θ n_c p : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_v) ℝ)
    (Bw : Matrix (Fin n_x) (Fin n_w) ℝ) (β : ℝ)
    (sys : UncertainPolyConstraint (n_x + n_v) n_θ n_c p)
    (θ_min θ_max : Fin n_θ → ℝ) (M_X : ℝ)
    (Ω_w : Set (LowerExtIdx (Fin n_x ⊕ Fin n_v) p × ExtIdx (Fin n_w) p → ℝ))
    (t : ℕ) :
    surrogateMOASHorizon A B Bw β sys θ_min θ_max M_X Ω_w t =
      Dynamics.linearOutputAdmissibleHorizon
        (extStateMat (phi11 A B β) (phi10 Bw) p)
        (extDistMat (phi11 A B β) (phi10 Bw) p)
        (surrConstraintSet sys θ_min θ_max M_X) Ω_w t := by rfl

/-- Surrogate extended-state maximal output admissible set (`Main.tex` Section 3.2, Step 2,
Eq. (24)) for $X_v(k + 1) = \Phi X_v(k) + \Phi_w d(k)$ under
$X_v(k) \in \mathbb{X}_{\mathrm{surr}}$ and $d(k) \in \Omega_w$. -/
noncomputable def surrogateMOAS {n_x n_v n_w n_θ n_c p : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_v) ℝ)
    (Bw : Matrix (Fin n_x) (Fin n_w) ℝ) (β : ℝ)
    (sys : UncertainPolyConstraint (n_x + n_v) n_θ n_c p)
    (θ_min θ_max : Fin n_θ → ℝ) (M_X : ℝ)
    (Ω_w : Set (LowerExtIdx (Fin n_x ⊕ Fin n_v) p × ExtIdx (Fin n_w) p → ℝ)) :
    Set (ExtIdx (Fin n_x ⊕ Fin n_v) p → ℝ) :=
  Dynamics.linearOutputAdmissibleSet
    (extStateMat (phi11 A B β) (phi10 Bw) p)
    (extDistMat (phi11 A B β) (phi10 Bw) p)
    (surrConstraintSet sys θ_min θ_max M_X) Ω_w

/-- Definitional unfolding of `surrogateMOAS`. -/
theorem surrogateMOAS_def {n_x n_v n_w n_θ n_c p : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_v) ℝ)
    (Bw : Matrix (Fin n_x) (Fin n_w) ℝ) (β : ℝ)
    (sys : UncertainPolyConstraint (n_x + n_v) n_θ n_c p)
    (θ_min θ_max : Fin n_θ → ℝ) (M_X : ℝ)
    (Ω_w : Set (LowerExtIdx (Fin n_x ⊕ Fin n_v) p × ExtIdx (Fin n_w) p → ℝ)) :
    surrogateMOAS A B Bw β sys θ_min θ_max M_X Ω_w =
      Dynamics.linearOutputAdmissibleSet
        (extStateMat (phi11 A B β) (phi10 Bw) p)
        (extDistMat (phi11 A B β) (phi10 Bw) p)
        (surrConstraintSet sys θ_min θ_max M_X) Ω_w := by rfl

/-- When `A` is Schur stable, `|β| < 1`, and the Gilbert–Tan margin condition holds on `Ω_w`,
`surrogateMOAS` is closed, convex, compact, robust positive invariant under `Ω_w`, and finitely
determined (`Main.tex` Section 3.2, Step 2). -/
theorem surrogateMOAS_isCompact_convex_finitelyDetermined {n_x n_v n_w n_θ n_c p : ℕ}
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} (hA : A.IsSchurStable)
    (B : Matrix (Fin n_x) (Fin n_v) ℝ) (Bw : Matrix (Fin n_x) (Fin n_w) ℝ)
    {β : ℝ} (hβ : |β| < 1)
    (sys : UncertainPolyConstraint (n_x + n_v) n_θ n_c p)
    (θ_min θ_max : Fin n_θ → ℝ) (M_X : ℝ)
    (Ω_w : Set (LowerExtIdx (Fin n_x ⊕ Fin n_v) p × ExtIdx (Fin n_w) p → ℝ))
    (hMargin : ∃ ε > 0,
      ∀ (t : ℕ) (d : ℕ → LowerExtIdx (Fin n_x ⊕ Fin n_v) p × ExtIdx (Fin n_w) p → ℝ),
        (∀ j < t, d j ∈ Ω_w) →
        ∀ r : SurrConstraintIdx n_θ n_c n_x n_v p,
          (surrConstraintMat sys θ_min θ_max *ᵥ
            (∑ j ∈ Finset.range t,
              ((extStateMat (phi11 A B β) (phi10 Bw) p) ^ (t - 1 - j)) *ᵥ
                (extDistMat (phi11 A B β) (phi10 Bw) p *ᵥ d j))) r ≤
            surrConstraintRhs sys θ_min θ_max M_X r - ε) :
    IsClosed (surrogateMOAS A B Bw β sys θ_min θ_max M_X Ω_w) ∧
    Convex ℝ (surrogateMOAS A B Bw β sys θ_min θ_max M_X Ω_w) ∧
    IsCompact (surrogateMOAS A B Bw β sys θ_min θ_max M_X Ω_w) ∧
    Dynamics.IsRobustPositiveInvariantSet
      (fun X_v d ↦
        extStateMat (phi11 A B β) (phi10 Bw) p *ᵥ X_v +
          extDistMat (phi11 A B β) (phi10 Bw) p *ᵥ d)
      (surrConstraintSet sys θ_min θ_max M_X) Ω_w
      (surrogateMOAS A B Bw β sys θ_min θ_max M_X Ω_w) ∧
    ∃ t_star : ℕ,
      (∀ t ≥ t_star,
        surrogateMOASHorizon A B Bw β sys θ_min θ_max M_X Ω_w t =
          surrogateMOASHorizon A B Bw β sys θ_min θ_max M_X Ω_w t_star) ∧
      surrogateMOAS A B Bw β sys θ_min θ_max M_X Ω_w =
        surrogateMOASHorizon A B Bw β sys θ_min θ_max M_X Ω_w t_star := by
  have hΦ : (extStateMat (phi11 A B β) (phi10 Bw) p).IsSchurStable :=
    isSchurStable_extStateMat (isSchurStable_phi11 hA B hβ) (phi10 Bw) p
  obtain ⟨t_star, hstab, hset, hinv, -⟩ :=
    Dynamics.exists_linearOutputAdmissibleHorizon_succ_eq_of_isBounded hΦ
      (extDistMat (phi11 A B β) (phi10 Bw) p)
      (surrConstraintMat sys θ_min θ_max) (surrConstraintRhs sys θ_min θ_max M_X) Ω_w
      (isBounded_surrConstraintSet sys θ_min θ_max M_X) hMargin
  exact ⟨Dynamics.isClosed_linearOutputAdmissibleSet _ _
      (isClosed_surrConstraintSet sys θ_min θ_max M_X) Ω_w,
    Dynamics.convex_linearOutputAdmissibleSet _ _
      (convex_surrConstraintSet sys θ_min θ_max M_X) Ω_w,
    Dynamics.isCompact_linearOutputAdmissibleSet_of_isBounded _ _
      (isClosed_surrConstraintSet sys θ_min θ_max M_X)
      (isBounded_surrConstraintSet sys θ_min θ_max M_X) Ω_w,
    hinv, ⟨t_star, hstab, hset⟩⟩

/-- **Inner-approximation inclusion theorem (`Main.tex:343–360`, Eq. (24))**: if
`augVec x₀ v₀ ∈ linearAugMOAS`, `extState (augVec x₀ v₀) p ∈ surrogateMOAS`, and `Ω_w`
contains all lifted disturbances `kronVec (lowerExtState x_v p) (extState w p)` for
`x_v ∈ linearAugMOAS` and `w ∈ 𝕎`, then `((x₀, v₀), θ) ∈ nonlinearMOAS` for every
`θ ∈ paramBox θ_min θ_max`. -/
theorem innerApprox_subset_nonlinearMOAS {n_x n_v n_w n_θ n_c p : ℕ}
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_v) ℝ}
    {Bw : Matrix (Fin n_x) (Fin n_w) ℝ} {β : ℝ}
    {𝕏_lin : Set (Fin n_x ⊕ Fin n_v → ℝ)} {𝕎 : Set (Fin n_w → ℝ)}
    {sys : UncertainPolyConstraint (n_x + n_v) n_θ n_c p}
    {θ_min θ_max : Fin n_θ → ℝ} (hθ : ∀ m, θ_min m ≤ θ_max m)
    {M_X : ℝ} {Ω_w : Set (LowerExtIdx (Fin n_x ⊕ Fin n_v) p × ExtIdx (Fin n_w) p → ℝ)}
    (hΩ : ∀ x_v ∈ linearAugMOAS A B Bw β 𝕏_lin 𝕎, ∀ w ∈ 𝕎,
      kronVec (lowerExtState x_v p) (extState w p) ∈ Ω_w)
    {x₀ : Fin n_x → ℝ} {v₀ : Fin n_v → ℝ}
    (hx_lin : augVec x₀ v₀ ∈ linearAugMOAS A B Bw β 𝕏_lin 𝕎)
    (hx_surr : extState (augVec x₀ v₀) p ∈ surrogateMOAS A B Bw β sys θ_min θ_max M_X Ω_w) :
    ∀ θ ∈ paramBox θ_min θ_max, ((x₀, v₀), θ) ∈ nonlinearMOAS A B Bw β sys 𝕎 := by
  intro θ hθ_mem
  rw [mem_nonlinearMOAS_iff]
  intro k w hw i
  let d : ℕ → LowerExtIdx (Fin n_x ⊕ Fin n_v) p × ExtIdx (Fin n_w) p → ℝ := fun j ↦
    kronVec
      (lowerExtState
        (augVec (plantTraj A B Bw x₀ (virtualRef β v₀) w j) (virtualRef β v₀ j)) p)
      (extState (w j) p)
  have hd : ∀ j < k, d j ∈ Ω_w := fun j hj ↦
    hΩ _ (augVec_traj_mem_linearAugMOAS hx_lin fun m hm ↦ hw m (lt_trans hm hj))
      (w j) (hw j hj)
  have htraj := Dynamics.mem_linearOutputAdmissibleSet_iff.mp hx_surr k d hd
  rw [disturbanceTrajectory_extStateMat_eq_extState] at htraj
  have hverts := (mem_surrConstraintSet_iff.mp htraj).1
  have hpoly : ∀ r : (Fin n_θ → Bool) × Fin n_c,
      (vertexConstraintMat sys θ_min θ_max *ᵥ
        polyExtVec
          (augToFin (plantTraj A B Bw x₀ (virtualRef β v₀) w k) (virtualRef β v₀ k)) p) r ≤
        vertexConstraintRhs sys θ_min θ_max r := by
    intro r
    have hcomp :
        extState (augVec (plantTraj A B Bw x₀ (virtualRef β v₀) w k) (virtualRef β v₀ k)) p ∘
          (extIdxEquivPolyExtIdx n_x n_v p).symm =
        polyExtVec
          (augToFin (plantTraj A B Bw x₀ (virtualRef β v₀) w k) (virtualRef β v₀ k)) p := by
      ext q
      simp only [Function.comp_apply]
      rw [← polyExtVec_augToFin_apply]
      simp
    simpa [hcomp] using hverts r
  exact (sys.forall_mem_paramBox_polyEval_le_iff_vertexConstraint hθ _).mpr hpoly θ hθ_mem i

end TwoStepSurrogateMOAS

/-! ### Online reference governor update, recursive feasibility, and convergence (`Section 3.3`) -/

section ReferenceGovernor

private lemma continuous_monomialVec {ι : Type*} (m : ℕ) (s : Sym ι m) :
    Continuous (fun x : ι → ℝ ↦ monomialVec x m s) := by
  simp only [monomialVec_apply]
  induction s.1 using Multiset.induction_on with
  | empty => simp [continuous_const]
  | cons a t ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons]
      exact (continuous_apply a).mul ih

private lemma continuous_extState {ι : Type*} (p : ℕ) :
    Continuous (fun x : ι → ℝ ↦ extState x p) := by
  refine continuous_pi fun idx ↦ ?_
  have h : (fun x : ι → ℝ ↦ extState x p idx) =
      fun x : ι → ℝ ↦ monomialVec x (idx.1.1 + 1) idx.2 :=
    funext fun x ↦ extState_apply x p idx
  rw [h]
  exact continuous_monomialVec (idx.1.1 + 1) idx.2

private lemma continuous_augVec {n_x n_v : ℕ} :
    Continuous (fun q : (Fin n_x → ℝ) × (Fin n_v → ℝ) ↦ augVec q.1 q.2) := by
  refine continuous_pi fun i ↦ ?_
  cases i with
  | inl a =>
      have h : (fun q : (Fin n_x → ℝ) × (Fin n_v → ℝ) ↦ augVec q.1 q.2 (Sum.inl a)) =
          fun q ↦ q.1 a := funext fun q ↦ augVec_inl q.1 q.2 a
      rw [h]
      exact (continuous_apply a).comp continuous_fst
  | inr b =>
      have h : (fun q : (Fin n_x → ℝ) × (Fin n_v → ℝ) ↦ augVec q.1 q.2 (Sum.inr b)) =
          fun q ↦ q.2 b := funext fun q ↦ augVec_inr q.1 q.2 b
      rw [h]
      exact (continuous_apply b).comp continuous_snd

/-- Cross-section inner-approximation admissible set $\widetilde{O}_{\infty, X}$ (`Main.tex`
Sections 3.2–3.3) in $(x, v) \in \mathbb{R}^{n_x} \times \mathbb{R}^{n_v}$, consisting of pairs
$(x, v)$ whose augmented state $[x^\top, v^\top]^\top$ lies in the Step-1 linear MOAS and
whose lifted polynomial state $X_v$ lies in the Step-2 surrogate MOAS. -/
noncomputable def governorAdmissibleSet {n_x n_v n_w n_θ n_c p : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_v) ℝ)
    (Bw : Matrix (Fin n_x) (Fin n_w) ℝ) (β : ℝ)
    (𝕏_lin : Set (Fin n_x ⊕ Fin n_v → ℝ)) (𝕎 : Set (Fin n_w → ℝ))
    (sys : UncertainPolyConstraint (n_x + n_v) n_θ n_c p)
    (θ_min θ_max : Fin n_θ → ℝ) (M_X : ℝ)
    (Ω_w : Set (LowerExtIdx (Fin n_x ⊕ Fin n_v) p × ExtIdx (Fin n_w) p → ℝ)) :
    Set ((Fin n_x → ℝ) × (Fin n_v → ℝ)) :=
  {q | augVec q.1 q.2 ∈ linearAugMOAS A B Bw β 𝕏_lin 𝕎 ∧
    extState (augVec q.1 q.2) p ∈ surrogateMOAS A B Bw β sys θ_min θ_max M_X Ω_w}

/-- Definitional unfolding of `governorAdmissibleSet`. -/
theorem governorAdmissibleSet_def {n_x n_v n_w n_θ n_c p : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_v) ℝ)
    (Bw : Matrix (Fin n_x) (Fin n_w) ℝ) (β : ℝ)
    (𝕏_lin : Set (Fin n_x ⊕ Fin n_v → ℝ)) (𝕎 : Set (Fin n_w → ℝ))
    (sys : UncertainPolyConstraint (n_x + n_v) n_θ n_c p)
    (θ_min θ_max : Fin n_θ → ℝ) (M_X : ℝ)
    (Ω_w : Set (LowerExtIdx (Fin n_x ⊕ Fin n_v) p × ExtIdx (Fin n_w) p → ℝ)) :
    governorAdmissibleSet A B Bw β 𝕏_lin 𝕎 sys θ_min θ_max M_X Ω_w =
      {q | augVec q.1 q.2 ∈ linearAugMOAS A B Bw β 𝕏_lin 𝕎 ∧
        extState (augVec q.1 q.2) p ∈ surrogateMOAS A B Bw β sys θ_min θ_max M_X Ω_w} := by rfl

/-- Membership characterization of `governorAdmissibleSet`. -/
@[simp]
theorem mem_governorAdmissibleSet_iff {n_x n_v n_w n_θ n_c p : ℕ}
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_v) ℝ}
    {Bw : Matrix (Fin n_x) (Fin n_w) ℝ} {β : ℝ}
    {𝕏_lin : Set (Fin n_x ⊕ Fin n_v → ℝ)} {𝕎 : Set (Fin n_w → ℝ)}
    {sys : UncertainPolyConstraint (n_x + n_v) n_θ n_c p}
    {θ_min θ_max : Fin n_θ → ℝ} {M_X : ℝ}
    {Ω_w : Set (LowerExtIdx (Fin n_x ⊕ Fin n_v) p × ExtIdx (Fin n_w) p → ℝ)}
    {q : (Fin n_x → ℝ) × (Fin n_v → ℝ)} :
    q ∈ governorAdmissibleSet A B Bw β 𝕏_lin 𝕎 sys θ_min θ_max M_X Ω_w ↔
      augVec q.1 q.2 ∈ linearAugMOAS A B Bw β 𝕏_lin 𝕎 ∧
      extState (augVec q.1 q.2) p ∈ surrogateMOAS A B Bw β sys θ_min θ_max M_X Ω_w := by rfl

/-- Every pair `(x₀, v₀) ∈ governorAdmissibleSet` paired with any `θ ∈ paramBox θ_min θ_max`
lies in the exact nonlinear uncertain MOAS $O_{\infty, X}$. -/
theorem governorAdmissibleSet_prod_paramBox_subset_nonlinearMOAS {n_x n_v n_w n_θ n_c p : ℕ}
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_v) ℝ}
    {Bw : Matrix (Fin n_x) (Fin n_w) ℝ} {β : ℝ}
    {𝕏_lin : Set (Fin n_x ⊕ Fin n_v → ℝ)} {𝕎 : Set (Fin n_w → ℝ)}
    {sys : UncertainPolyConstraint (n_x + n_v) n_θ n_c p}
    {θ_min θ_max : Fin n_θ → ℝ} (hθ : ∀ m, θ_min m ≤ θ_max m)
    {M_X : ℝ} {Ω_w : Set (LowerExtIdx (Fin n_x ⊕ Fin n_v) p × ExtIdx (Fin n_w) p → ℝ)}
    (hΩ : ∀ x_v ∈ linearAugMOAS A B Bw β 𝕏_lin 𝕎, ∀ w ∈ 𝕎,
      kronVec (lowerExtState x_v p) (extState w p) ∈ Ω_w)
    {q : (Fin n_x → ℝ) × (Fin n_v → ℝ)}
    (hq : q ∈ governorAdmissibleSet A B Bw β 𝕏_lin 𝕎 sys θ_min θ_max M_X Ω_w) :
    ∀ θ ∈ paramBox θ_min θ_max, (q, θ) ∈ nonlinearMOAS A B Bw β sys 𝕎 :=
  innerApprox_subset_nonlinearMOAS hθ hΩ hq.1 hq.2

/-- `governorAdmissibleSet` is closed whenever `𝕏_lin` is closed. -/
theorem isClosed_governorAdmissibleSet {n_x n_v n_w n_θ n_c p : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_v) ℝ)
    (Bw : Matrix (Fin n_x) (Fin n_w) ℝ) (β : ℝ)
    {𝕏_lin : Set (Fin n_x ⊕ Fin n_v → ℝ)} (h𝕏_lin : IsClosed 𝕏_lin)
    (𝕎 : Set (Fin n_w → ℝ))
    (sys : UncertainPolyConstraint (n_x + n_v) n_θ n_c p)
    (θ_min θ_max : Fin n_θ → ℝ) (M_X : ℝ)
    (Ω_w : Set (LowerExtIdx (Fin n_x ⊕ Fin n_v) p × ExtIdx (Fin n_w) p → ℝ)) :
    IsClosed (governorAdmissibleSet A B Bw β 𝕏_lin 𝕎 sys θ_min θ_max M_X Ω_w) := by
  have h1 : IsClosed (linearAugMOAS A B Bw β 𝕏_lin 𝕎) :=
    Dynamics.isClosed_linearOutputAdmissibleSet _ _ h𝕏_lin 𝕎
  have h2 : IsClosed (surrogateMOAS A B Bw β sys θ_min θ_max M_X Ω_w) :=
    Dynamics.isClosed_linearOutputAdmissibleSet _ _
      (isClosed_surrConstraintSet sys θ_min θ_max M_X) Ω_w
  exact (h1.preimage continuous_augVec).inter
    (h2.preimage ((continuous_extState p).comp continuous_augVec))

/-- `governorAdmissibleSet` is compact whenever `𝕏_lin` is closed and `linearAugMOAS` is
bounded. -/
theorem isCompact_governorAdmissibleSet {n_x n_v n_w n_θ n_c p : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_v) ℝ)
    (Bw : Matrix (Fin n_x) (Fin n_w) ℝ) (β : ℝ)
    {𝕏_lin : Set (Fin n_x ⊕ Fin n_v → ℝ)} (h𝕏_lin : IsClosed 𝕏_lin)
    (𝕎 : Set (Fin n_w → ℝ))
    (hBddX : Bornology.IsBounded (linearAugMOAS A B Bw β 𝕏_lin 𝕎))
    (sys : UncertainPolyConstraint (n_x + n_v) n_θ n_c p)
    (θ_min θ_max : Fin n_θ → ℝ) (M_X : ℝ)
    (Ω_w : Set (LowerExtIdx (Fin n_x ⊕ Fin n_v) p × ExtIdx (Fin n_w) p → ℝ)) :
    IsCompact (governorAdmissibleSet A B Bw β 𝕏_lin 𝕎 sys θ_min θ_max M_X Ω_w) := by
  refine Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_governorAdmissibleSet A B Bw β h𝕏_lin 𝕎 sys θ_min θ_max M_X Ω_w, ?_⟩
  obtain ⟨R, hR⟩ := hBddX.subset_closedBall 0
  refine (Metric.isBounded_closedBall (x := 0) (r := max R 0)).subset fun q hq ↦ ?_
  have haug : ‖augVec q.1 q.2‖ ≤ R := mem_closedBall_zero_iff.mp (hR hq.1)
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
  refine ⟨?_, ?_⟩
  · rw [pi_norm_le_iff_of_nonneg (le_max_right R 0)]
    intro a
    rw [← augVec_inl q.1 q.2 a]
    exact ((norm_le_pi_norm (augVec q.1 q.2) (Sum.inl a)).trans haug).trans (le_max_left R 0)
  · rw [pi_norm_le_iff_of_nonneg (le_max_right R 0)]
    intro b
    rw [← augVec_inr q.1 q.2 b]
    exact ((norm_le_pi_norm (augVec q.1 q.2) (Sum.inr b)).trans haug).trans (le_max_left R 0)

/-- `governorAdmissibleSet` is robust positive invariant under the virtual-reference dynamics
`(x, v, w) ↦ (A *ᵥ x + B *ᵥ v + Bw *ᵥ w, β • v)` for `w ∈ 𝕎`. -/
theorem isRobustPositiveInvariantSet_governorAdmissibleSet {n_x n_v n_w n_θ n_c p : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_v) ℝ)
    (Bw : Matrix (Fin n_x) (Fin n_w) ℝ) (β : ℝ)
    (𝕏_lin : Set (Fin n_x ⊕ Fin n_v → ℝ)) (𝕎 : Set (Fin n_w → ℝ))
    (sys : UncertainPolyConstraint (n_x + n_v) n_θ n_c p)
    (θ_min θ_max : Fin n_θ → ℝ) (M_X : ℝ)
    (Ω_w : Set (LowerExtIdx (Fin n_x ⊕ Fin n_v) p × ExtIdx (Fin n_w) p → ℝ))
    (hΩ : ∀ x_v ∈ linearAugMOAS A B Bw β 𝕏_lin 𝕎, ∀ w ∈ 𝕎,
      kronVec (lowerExtState x_v p) (extState w p) ∈ Ω_w) :
    Dynamics.IsRobustPositiveInvariantSet
      (fun (q : (Fin n_x → ℝ) × (Fin n_v → ℝ)) (w : Fin n_w → ℝ) ↦
        (A *ᵥ q.1 + B *ᵥ q.2 + Bw *ᵥ w, β • q.2))
      Set.univ 𝕎
      (governorAdmissibleSet A B Bw β 𝕏_lin 𝕎 sys θ_min θ_max M_X Ω_w) := by
  refine ⟨Set.subset_univ _, fun q hq w hw ↦ ?_⟩
  have haug_step :
      augVec (A *ᵥ q.1 + B *ᵥ q.2 + Bw *ᵥ w) (β • q.2) =
        phi11 A B β *ᵥ augVec q.1 q.2 + phi10 Bw *ᵥ w := by
    ext i
    cases i with
    | inl a => simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, add_assoc]
    | inr b => simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
  have hinv_lin :=
    Dynamics.isRobustPositiveInvariantSet_linearOutputAdmissibleSet (phi11 A B β) (phi10 Bw)
      𝕏_lin 𝕎
  have hinv_surr :=
    Dynamics.isRobustPositiveInvariantSet_linearOutputAdmissibleSet
      (extStateMat (phi11 A B β) (phi10 Bw) p)
      (extDistMat (phi11 A B β) (phi10 Bw) p)
      (surrConstraintSet sys θ_min θ_max M_X) Ω_w
  rw [mem_governorAdmissibleSet_iff] at hq ⊢
  rw [haug_step, extState_linearStep]
  exact ⟨hinv_lin.2 _ hq.1 w hw, hinv_surr.2 _ hq.2 _ (hΩ _ hq.1 w hw)⟩

/-- **Initial reference governor selection (`Main.tex` Section 3.3, Eq. (25))**: whenever
$\widetilde{O}$ is closed and bounded and the initial slice $\{v \mid (x_0, v) \in \widetilde{O}\}$
is nonempty, there exists $v_0 \in \{v \mid (x_0, v) \in \widetilde{O}\}$ minimizing
$v^\top v = \sum_i v_i^2$. -/
theorem exists_minNorm_initialRef {n_x n_v : ℕ}
    {Õ : Set ((Fin n_x → ℝ) × (Fin n_v → ℝ))}
    (hClosed : IsClosed Õ) (hBdd : Bornology.IsBounded Õ)
    (x₀ : Fin n_x → ℝ) (hne : {v : Fin n_v → ℝ | (x₀, v) ∈ Õ}.Nonempty) :
    ∃ v₀ ∈ {v : Fin n_v → ℝ | (x₀, v) ∈ Õ},
      IsMinOn (fun v : Fin n_v → ℝ ↦ ∑ i : Fin n_v, (v i) ^ 2)
        {v : Fin n_v → ℝ | (x₀, v) ∈ Õ} v₀ := by
  have hslice_closed : IsClosed {v : Fin n_v → ℝ | (x₀, v) ∈ Õ} :=
    hClosed.preimage (Continuous.prodMk_right x₀)
  obtain ⟨R, hR⟩ := hBdd.subset_closedBall 0
  have hslice_bdd : Bornology.IsBounded {v : Fin n_v → ℝ | (x₀, v) ∈ Õ} := by
    refine (Metric.isBounded_closedBall (x := 0) (r := max R 0)).subset fun v hv ↦ ?_
    have hnorm : ‖(x₀, v)‖ ≤ R := mem_closedBall_zero_iff.mp (hR hv)
    rw [mem_closedBall_zero_iff]
    exact (le_max_right ‖x₀‖ ‖v‖).trans (hnorm.trans (le_max_left R 0))
  have hslice_compact : IsCompact {v : Fin n_v → ℝ | (x₀, v) ∈ Õ} :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨hslice_closed, hslice_bdd⟩
  exact hslice_compact.exists_isMinOn hne (by fun_prop)

/-- Feasible bisection parameter set
$\{\lambda \in [0, 1] \mid (x, (1 - \lambda)\beta v_{\mathrm{prev}}) \in \widetilde{O}\}$
(`Main.tex` Section 3.3, Eq. (27)). -/
def feasibleLambdaSet {n_x n_v : ℕ}
    (Õ : Set ((Fin n_x → ℝ) × (Fin n_v → ℝ))) (β : ℝ)
    (x : Fin n_x → ℝ) (v_prev : Fin n_v → ℝ) : Set ℝ :=
  {l ∈ Set.Icc (0 : ℝ) 1 | (x, ((1 - l) * β) • v_prev) ∈ Õ}

/-- Definitional unfolding of `feasibleLambdaSet`. -/
theorem feasibleLambdaSet_def {n_x n_v : ℕ}
    (Õ : Set ((Fin n_x → ℝ) × (Fin n_v → ℝ))) (β : ℝ)
    (x : Fin n_x → ℝ) (v_prev : Fin n_v → ℝ) :
    feasibleLambdaSet Õ β x v_prev =
      {l ∈ Set.Icc (0 : ℝ) 1 | (x, ((1 - l) * β) • v_prev) ∈ Õ} := by rfl

/-- Membership characterization of `feasibleLambdaSet`. -/
@[simp]
theorem mem_feasibleLambdaSet_iff {n_x n_v : ℕ}
    {Õ : Set ((Fin n_x → ℝ) × (Fin n_v → ℝ))} {β : ℝ}
    {x : Fin n_x → ℝ} {v_prev : Fin n_v → ℝ} {l : ℝ} :
    l ∈ feasibleLambdaSet Õ β x v_prev ↔
      l ∈ Set.Icc (0 : ℝ) 1 ∧ (x, ((1 - l) * β) • v_prev) ∈ Õ := by rfl

/-- Optimal reference-governor update parameter
$\lambda^* = \sup \{\lambda \in [0, 1] \mid
(x, (1 - \lambda)\beta v_{\mathrm{prev}}) \in \widetilde{O}\}$
(`Main.tex` Section 3.3, Eq. (27)). -/
noncomputable def optimalLambda {n_x n_v : ℕ}
    (Õ : Set ((Fin n_x → ℝ) × (Fin n_v → ℝ))) (β : ℝ)
    (x : Fin n_x → ℝ) (v_prev : Fin n_v → ℝ) : ℝ :=
  sSup (feasibleLambdaSet Õ β x v_prev)

/-- Definitional unfolding of `optimalLambda`. -/
theorem optimalLambda_def {n_x n_v : ℕ}
    (Õ : Set ((Fin n_x → ℝ) × (Fin n_v → ℝ))) (β : ℝ)
    (x : Fin n_x → ℝ) (v_prev : Fin n_v → ℝ) :
    optimalLambda Õ β x v_prev = sSup (feasibleLambdaSet Õ β x v_prev) := by rfl

/-- **Recursive feasibility (`Main.tex` Section 3.3, Eq. (27))**: if $\widetilde{O}$ is robust
positive invariant under $(x, v, w) \mapsto (A x + B v + B_w w, \beta v)$ for $w \in \mathbb{W}$,
$(x_{\mathrm{prev}}, v_{\mathrm{prev}}) \in \widetilde{O}$, and $w \in \mathbb{W}$, then
$\lambda = 0$ is feasible at the successor state
$x = A x_{\mathrm{prev}} + B v_{\mathrm{prev}} + B_w w$. -/
theorem zero_mem_feasibleLambdaSet {n_x n_v n_w : ℕ}
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_v) ℝ}
    {Bw : Matrix (Fin n_x) (Fin n_w) ℝ} {β : ℝ}
    {𝕏 : Set ((Fin n_x → ℝ) × (Fin n_v → ℝ))} {𝕎 : Set (Fin n_w → ℝ)}
    {Õ : Set ((Fin n_x → ℝ) × (Fin n_v → ℝ))}
    (hRPI : Dynamics.IsRobustPositiveInvariantSet
      (fun (q : (Fin n_x → ℝ) × (Fin n_v → ℝ)) (w : Fin n_w → ℝ) ↦
        (A *ᵥ q.1 + B *ᵥ q.2 + Bw *ᵥ w, β • q.2)) 𝕏 𝕎 Õ)
    {x_prev : Fin n_x → ℝ} {v_prev : Fin n_v → ℝ}
    (hq : (x_prev, v_prev) ∈ Õ) {w : Fin n_w → ℝ} (hw : w ∈ 𝕎) :
    (0 : ℝ) ∈ feasibleLambdaSet Õ β (A *ᵥ x_prev + B *ᵥ v_prev + Bw *ᵥ w) v_prev := by
  rw [mem_feasibleLambdaSet_iff]
  refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
  simpa using hRPI.2 (x_prev, v_prev) hq w hw

/-- **Maximum attainment (`Main.tex` Section 3.3, Eq. (27))**: when $\widetilde{O}$ is closed and
`feasibleLambdaSet Õ β x v_prev` is nonempty, `optimalLambda Õ β x v_prev` is the greatest
element of `feasibleLambdaSet Õ β x v_prev`. -/
theorem isGreatest_optimalLambda {n_x n_v : ℕ}
    {Õ : Set ((Fin n_x → ℝ) × (Fin n_v → ℝ))} (hClosed : IsClosed Õ)
    (β : ℝ) (x : Fin n_x → ℝ) (v_prev : Fin n_v → ℝ)
    (hne : (feasibleLambdaSet Õ β x v_prev).Nonempty) :
    IsGreatest (feasibleLambdaSet Õ β x v_prev) (optimalLambda Õ β x v_prev) := by
  have heq : feasibleLambdaSet Õ β x v_prev =
      Set.Icc (0 : ℝ) 1 ∩
        (fun l : ℝ ↦ (x, ((1 - l) * β) • v_prev)) ⁻¹' Õ := by
    ext l; simp [feasibleLambdaSet]
  have hcomp : IsCompact (feasibleLambdaSet Õ β x v_prev) := by
    rw [heq]
    exact isCompact_Icc.inter_right (hClosed.preimage (by fun_prop))
  have hmem : optimalLambda Õ β x v_prev ∈ feasibleLambdaSet Õ β x v_prev :=
    hcomp.sSup_mem hne
  have hbdd : BddAbove (feasibleLambdaSet Õ β x v_prev) :=
    bddAbove_Icc.mono fun _ hl ↦ hl.1
  exact ⟨hmem, fun _ hl ↦ le_csSup hbdd hl⟩

/-- Whenever $\widetilde{O}$ is closed and `feasibleLambdaSet Õ β x v_prev` is nonempty,
`optimalLambda Õ β x v_prev` belongs to `feasibleLambdaSet Õ β x v_prev`. -/
theorem optimalLambda_mem_feasibleLambdaSet {n_x n_v : ℕ}
    {Õ : Set ((Fin n_x → ℝ) × (Fin n_v → ℝ))} (hClosed : IsClosed Õ)
    (β : ℝ) (x : Fin n_x → ℝ) (v_prev : Fin n_v → ℝ)
    (hne : (feasibleLambdaSet Õ β x v_prev).Nonempty) :
    optimalLambda Õ β x v_prev ∈ feasibleLambdaSet Õ β x v_prev :=
  (isGreatest_optimalLambda hClosed β x v_prev hne).1

/-- Joint closed-loop state-reference trajectory `(x(k), v(k))` (`Main.tex` Section 3.3,
Eqs. (26)–(27)) initialized at `(x₀, v₀)` under disturbance sequence `w`. -/
noncomputable def governorClosedLoop {n_x n_v n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_v) ℝ)
    (Bw : Matrix (Fin n_x) (Fin n_w) ℝ) (β : ℝ)
    (Õ : Set ((Fin n_x → ℝ) × (Fin n_v → ℝ)))
    (x₀ : Fin n_x → ℝ) (v₀ : Fin n_v → ℝ) (w : ℕ → Fin n_w → ℝ) :
    ℕ → (Fin n_x → ℝ) × (Fin n_v → ℝ)
  | 0 => (x₀, v₀)
  | k + 1 =>
      let prev := governorClosedLoop A B Bw β Õ x₀ v₀ w k
      let x_next := A *ᵥ prev.1 + B *ᵥ prev.2 + Bw *ᵥ w k
      let lam := optimalLambda Õ β x_next prev.2
      (x_next, ((1 - lam) * β) • prev.2)

/-- Closed-loop plant state trajectory `x(k)` under the online reference governor. -/
noncomputable def governorState {n_x n_v n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_v) ℝ)
    (Bw : Matrix (Fin n_x) (Fin n_w) ℝ) (β : ℝ)
    (Õ : Set ((Fin n_x → ℝ) × (Fin n_v → ℝ)))
    (x₀ : Fin n_x → ℝ) (v₀ : Fin n_v → ℝ) (w : ℕ → Fin n_w → ℝ) (k : ℕ) :
    Fin n_x → ℝ :=
  (governorClosedLoop A B Bw β Õ x₀ v₀ w k).1

/-- Definitional unfolding of `governorState`. -/
theorem governorState_def {n_x n_v n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_v) ℝ)
    (Bw : Matrix (Fin n_x) (Fin n_w) ℝ) (β : ℝ)
    (Õ : Set ((Fin n_x → ℝ) × (Fin n_v → ℝ)))
    (x₀ : Fin n_x → ℝ) (v₀ : Fin n_v → ℝ) (w : ℕ → Fin n_w → ℝ) :
    governorState A B Bw β Õ x₀ v₀ w =
      fun k ↦ (governorClosedLoop A B Bw β Õ x₀ v₀ w k).1 := by rfl

/-- Closed-loop virtual reference trajectory `v(k)` under the online reference governor. -/
noncomputable def governorRef {n_x n_v n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_v) ℝ)
    (Bw : Matrix (Fin n_x) (Fin n_w) ℝ) (β : ℝ)
    (Õ : Set ((Fin n_x → ℝ) × (Fin n_v → ℝ)))
    (x₀ : Fin n_x → ℝ) (v₀ : Fin n_v → ℝ) (w : ℕ → Fin n_w → ℝ) (k : ℕ) :
    Fin n_v → ℝ :=
  (governorClosedLoop A B Bw β Õ x₀ v₀ w k).2

/-- Definitional unfolding of `governorRef`. -/
theorem governorRef_def {n_x n_v n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_v) ℝ)
    (Bw : Matrix (Fin n_x) (Fin n_w) ℝ) (β : ℝ)
    (Õ : Set ((Fin n_x → ℝ) × (Fin n_v → ℝ)))
    (x₀ : Fin n_x → ℝ) (v₀ : Fin n_v → ℝ) (w : ℕ → Fin n_w → ℝ) :
    governorRef A B Bw β Õ x₀ v₀ w =
      fun k ↦ (governorClosedLoop A B Bw β Õ x₀ v₀ w k).2 := by rfl

/-- Initial value `governorState ... 0 = x₀`. -/
@[simp]
theorem governorState_zero {n_x n_v n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_v) ℝ)
    (Bw : Matrix (Fin n_x) (Fin n_w) ℝ) (β : ℝ)
    (Õ : Set ((Fin n_x → ℝ) × (Fin n_v → ℝ)))
    (x₀ : Fin n_x → ℝ) (v₀ : Fin n_v → ℝ) (w : ℕ → Fin n_w → ℝ) :
    governorState A B Bw β Õ x₀ v₀ w 0 = x₀ := by
  simp [governorState, governorClosedLoop]

/-- Initial value `governorRef ... 0 = v₀`. -/
@[simp]
theorem governorRef_zero {n_x n_v n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_v) ℝ)
    (Bw : Matrix (Fin n_x) (Fin n_w) ℝ) (β : ℝ)
    (Õ : Set ((Fin n_x → ℝ) × (Fin n_v → ℝ)))
    (x₀ : Fin n_x → ℝ) (v₀ : Fin n_v → ℝ) (w : ℕ → Fin n_w → ℝ) :
    governorRef A B Bw β Õ x₀ v₀ w 0 = v₀ := by
  simp [governorRef, governorClosedLoop]

/-- One-step recursion for `governorState`. -/
@[simp]
theorem governorState_succ {n_x n_v n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_v) ℝ)
    (Bw : Matrix (Fin n_x) (Fin n_w) ℝ) (β : ℝ)
    (Õ : Set ((Fin n_x → ℝ) × (Fin n_v → ℝ)))
    (x₀ : Fin n_x → ℝ) (v₀ : Fin n_v → ℝ) (w : ℕ → Fin n_w → ℝ) (k : ℕ) :
    governorState A B Bw β Õ x₀ v₀ w (k + 1) =
      A *ᵥ governorState A B Bw β Õ x₀ v₀ w k +
        B *ᵥ governorRef A B Bw β Õ x₀ v₀ w k + Bw *ᵥ w k := by
  simp [governorState, governorRef, governorClosedLoop]

/-- One-step recursion for `governorRef` (`Eq. (26)`). -/
@[simp]
theorem governorRef_succ {n_x n_v n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_v) ℝ)
    (Bw : Matrix (Fin n_x) (Fin n_w) ℝ) (β : ℝ)
    (Õ : Set ((Fin n_x → ℝ) × (Fin n_v → ℝ)))
    (x₀ : Fin n_x → ℝ) (v₀ : Fin n_v → ℝ) (w : ℕ → Fin n_w → ℝ) (k : ℕ) :
    governorRef A B Bw β Õ x₀ v₀ w (k + 1) =
      ((1 - optimalLambda Õ β
          (governorState A B Bw β Õ x₀ v₀ w (k + 1))
          (governorRef A B Bw β Õ x₀ v₀ w k)) * β) •
        governorRef A B Bw β Õ x₀ v₀ w k := by
  simp [governorState, governorRef, governorClosedLoop]

/-- The closed-loop plant state `governorState` equals `plantTraj` driven by `governorRef`. -/
theorem governorState_eq_plantTraj {n_x n_v n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_v) ℝ)
    (Bw : Matrix (Fin n_x) (Fin n_w) ℝ) (β : ℝ)
    (Õ : Set ((Fin n_x → ℝ) × (Fin n_v → ℝ)))
    (x₀ : Fin n_x → ℝ) (v₀ : Fin n_v → ℝ) (w : ℕ → Fin n_w → ℝ) (k : ℕ) :
    governorState A B Bw β Õ x₀ v₀ w k =
      plantTraj A B Bw x₀ (governorRef A B Bw β Õ x₀ v₀ w) w k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [governorState_succ, ih, plantTraj_succ]

/-- **Closed-loop recursive admissibility (`Main.tex` Section 3.3, Eqs. (26)–(27))**: if
$\widetilde{O}$ is closed and robust positive invariant under the virtual-reference dynamics,
$(x_0, v_0) \in \widetilde{O}$, and $w(k) \in \mathbb{W}$ for all $k \in \mathbb{N}$, then the
closed-loop trajectory satisfies $(x(k), v(k)) \in \widetilde{O}$ for all $k \in \mathbb{N}$. -/
theorem governor_closedLoop_admissible {n_x n_v n_w : ℕ}
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_v) ℝ}
    {Bw : Matrix (Fin n_x) (Fin n_w) ℝ} {β : ℝ}
    {𝕏 : Set ((Fin n_x → ℝ) × (Fin n_v → ℝ))} {𝕎 : Set (Fin n_w → ℝ)}
    {Õ : Set ((Fin n_x → ℝ) × (Fin n_v → ℝ))} (hClosed : IsClosed Õ)
    (hRPI : Dynamics.IsRobustPositiveInvariantSet
      (fun (q : (Fin n_x → ℝ) × (Fin n_v → ℝ)) (w : Fin n_w → ℝ) ↦
        (A *ᵥ q.1 + B *ᵥ q.2 + Bw *ᵥ w, β • q.2)) 𝕏 𝕎 Õ)
    {x₀ : Fin n_x → ℝ} {v₀ : Fin n_v → ℝ} (hq₀ : (x₀, v₀) ∈ Õ)
    {w : ℕ → Fin n_w → ℝ} (hw : ∀ k : ℕ, w k ∈ 𝕎) (k : ℕ) :
    (governorState A B Bw β Õ x₀ v₀ w k, governorRef A B Bw β Õ x₀ v₀ w k) ∈ Õ := by
  induction k with
  | zero => simpa using hq₀
  | succ k ih =>
      have hfeas : (0 : ℝ) ∈
          feasibleLambdaSet Õ β
            (governorState A B Bw β Õ x₀ v₀ w (k + 1))
            (governorRef A B Bw β Õ x₀ v₀ w k) := by
        rw [governorState_succ]
        exact zero_mem_feasibleLambdaSet hRPI ih (hw k)
      have hopt := optimalLambda_mem_feasibleLambdaSet hClosed β
        (governorState A B Bw β Õ x₀ v₀ w (k + 1))
        (governorRef A B Bw β Õ x₀ v₀ w k) ⟨0, hfeas⟩
      exact (mem_feasibleLambdaSet_iff.mp hopt).2

/-- **Closed-loop nonlinear uncertain constraint satisfaction**: when initialized in
`governorAdmissibleSet`, the closed-loop reference governor trajectory satisfies
$f_i(x_v(k), \theta) \le h_i$ for all $k \in \mathbb{N}$, all
$\theta \in [\theta_{\min}, \theta_{\max}]$, and all $i \in \mathrm{Fin}\,n_c$. -/
theorem governor_closedLoop_polyEval_le {n_x n_v n_w n_θ n_c p : ℕ}
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_v) ℝ}
    {Bw : Matrix (Fin n_x) (Fin n_w) ℝ} {β : ℝ}
    {𝕏_lin : Set (Fin n_x ⊕ Fin n_v → ℝ)} (h𝕏_lin : IsClosed 𝕏_lin)
    {𝕎 : Set (Fin n_w → ℝ)}
    {sys : UncertainPolyConstraint (n_x + n_v) n_θ n_c p}
    {θ_min θ_max : Fin n_θ → ℝ} (hθ : ∀ m, θ_min m ≤ θ_max m)
    {M_X : ℝ} {Ω_w : Set (LowerExtIdx (Fin n_x ⊕ Fin n_v) p × ExtIdx (Fin n_w) p → ℝ)}
    (hΩ : ∀ x_v ∈ linearAugMOAS A B Bw β 𝕏_lin 𝕎, ∀ w ∈ 𝕎,
      kronVec (lowerExtState x_v p) (extState w p) ∈ Ω_w)
    {x₀ : Fin n_x → ℝ} {v₀ : Fin n_v → ℝ}
    (hq₀ : (x₀, v₀) ∈ governorAdmissibleSet A B Bw β 𝕏_lin 𝕎 sys θ_min θ_max M_X Ω_w)
    {w : ℕ → Fin n_w → ℝ} (hw : ∀ k : ℕ, w k ∈ 𝕎)
    (k : ℕ) {θ : Fin n_θ → ℝ} (hθ_mem : θ ∈ paramBox θ_min θ_max) (i : Fin n_c) :
    sys.polyEval
      (augToFin
        (governorState A B Bw β
          (governorAdmissibleSet A B Bw β 𝕏_lin 𝕎 sys θ_min θ_max M_X Ω_w) x₀ v₀ w k)
        (governorRef A B Bw β
          (governorAdmissibleSet A B Bw β 𝕏_lin 𝕎 sys θ_min θ_max M_X Ω_w) x₀ v₀ w k))
      θ i ≤ sys.h i := by
  let Õ := governorAdmissibleSet A B Bw β 𝕏_lin 𝕎 sys θ_min θ_max M_X Ω_w
  have hadm : (governorState A B Bw β Õ x₀ v₀ w k, governorRef A B Bw β Õ x₀ v₀ w k) ∈ Õ :=
    governor_closedLoop_admissible
      (isClosed_governorAdmissibleSet A B Bw β h𝕏_lin 𝕎 sys θ_min θ_max M_X Ω_w)
      (isRobustPositiveInvariantSet_governorAdmissibleSet A B Bw β 𝕏_lin 𝕎 sys
        θ_min θ_max M_X Ω_w hΩ)
      hq₀ hw k
  have hmoas :=
    governorAdmissibleSet_prod_paramBox_subset_nonlinearMOAS hθ hΩ hadm θ hθ_mem
  simpa using mem_nonlinearMOAS_iff.mp hmoas 0 w (fun j hj ↦ (Nat.not_lt_zero j hj).elim) i

/-- **Geometric norm bound on closed-loop virtual reference (`Main.tex` Section 3.3,
Eq. (26))**: when $0 \le \beta$, $\|v(k)\| \le \beta^k \|v_0\|$ for all $k \in \mathbb{N}$. -/
theorem governor_closedLoop_ref_norm_le {n_x n_v n_w : ℕ}
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_v) ℝ}
    {Bw : Matrix (Fin n_x) (Fin n_w) ℝ} {β : ℝ} (hβ : 0 ≤ β)
    {𝕏 : Set ((Fin n_x → ℝ) × (Fin n_v → ℝ))} {𝕎 : Set (Fin n_w → ℝ)}
    {Õ : Set ((Fin n_x → ℝ) × (Fin n_v → ℝ))} (hClosed : IsClosed Õ)
    (hRPI : Dynamics.IsRobustPositiveInvariantSet
      (fun (q : (Fin n_x → ℝ) × (Fin n_v → ℝ)) (w : Fin n_w → ℝ) ↦
        (A *ᵥ q.1 + B *ᵥ q.2 + Bw *ᵥ w, β • q.2)) 𝕏 𝕎 Õ)
    {x₀ : Fin n_x → ℝ} {v₀ : Fin n_v → ℝ} (hq₀ : (x₀, v₀) ∈ Õ)
    {w : ℕ → Fin n_w → ℝ} (hw : ∀ k : ℕ, w k ∈ 𝕎) (k : ℕ) :
    ‖governorRef A B Bw β Õ x₀ v₀ w k‖ ≤ β ^ k * ‖v₀‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hadm := governor_closedLoop_admissible hClosed hRPI hq₀ hw k
      have hfeas : (0 : ℝ) ∈
          feasibleLambdaSet Õ β
            (governorState A B Bw β Õ x₀ v₀ w (k + 1))
            (governorRef A B Bw β Õ x₀ v₀ w k) := by
        rw [governorState_succ]
        exact zero_mem_feasibleLambdaSet hRPI hadm (hw k)
      have hopt := (mem_feasibleLambdaSet_iff.mp
        (optimalLambda_mem_feasibleLambdaSet hClosed β
          (governorState A B Bw β Õ x₀ v₀ w (k + 1))
          (governorRef A B Bw β Õ x₀ v₀ w k) ⟨0, hfeas⟩)).1
      set lam := optimalLambda Õ β
        (governorState A B Bw β Õ x₀ v₀ w (k + 1))
        (governorRef A B Bw β Õ x₀ v₀ w k)
      have h1lam_nonneg : 0 ≤ 1 - lam := sub_nonneg.mpr hopt.2
      have h1lam_le_one : 1 - lam ≤ 1 := sub_le_self 1 hopt.1
      have hcoeff_nonneg : 0 ≤ (1 - lam) * β := mul_nonneg h1lam_nonneg hβ
      have hcoeff_le : (1 - lam) * β ≤ β :=
        (mul_le_mul_of_nonneg_right h1lam_le_one hβ).trans (by rw [one_mul])
      calc
        ‖governorRef A B Bw β Õ x₀ v₀ w (k + 1)‖
            = ((1 - lam) * β) * ‖governorRef A B Bw β Õ x₀ v₀ w k‖ := by
              rw [governorRef_succ, norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoeff_nonneg]
        _ ≤ β * (β ^ k * ‖v₀‖) :=
              mul_le_mul hcoeff_le ih (norm_nonneg _) hβ
        _ = β ^ (k + 1) * ‖v₀‖ := by
              rw [pow_succ', mul_assoc]

/-- **Exponential convergence of closed-loop virtual reference (`Main.tex` Section 3.3)**:
when $0 \le \beta < 1$, $v(k) \to 0$ as $k \to \infty$. -/
theorem tendsto_governor_closedLoop_ref_zero {n_x n_v n_w : ℕ}
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_v) ℝ}
    {Bw : Matrix (Fin n_x) (Fin n_w) ℝ} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {𝕏 : Set ((Fin n_x → ℝ) × (Fin n_v → ℝ))} {𝕎 : Set (Fin n_w → ℝ)}
    {Õ : Set ((Fin n_x → ℝ) × (Fin n_v → ℝ))} (hClosed : IsClosed Õ)
    (hRPI : Dynamics.IsRobustPositiveInvariantSet
      (fun (q : (Fin n_x → ℝ) × (Fin n_v → ℝ)) (w : Fin n_w → ℝ) ↦
        (A *ᵥ q.1 + B *ᵥ q.2 + Bw *ᵥ w, β • q.2)) 𝕏 𝕎 Õ)
    {x₀ : Fin n_x → ℝ} {v₀ : Fin n_v → ℝ} (hq₀ : (x₀, v₀) ∈ Õ)
    {w : ℕ → Fin n_w → ℝ} (hw : ∀ k : ℕ, w k ∈ 𝕎) :
    Tendsto (governorRef A B Bw β Õ x₀ v₀ w) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim_pow : Tendsto (fun k : ℕ ↦ β ^ k * ‖v₀‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1).mul_const ‖v₀‖
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_pow
    (fun k ↦ norm_nonneg _)
    (fun k ↦ governor_closedLoop_ref_norm_le hβ0 hClosed hRPI hq₀ hw k)

end ReferenceGovernor

end Papers.arxiv_2211_06310
