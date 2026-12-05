module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yemi Ojo, Khaled Laib, and Ioannis Lestas, "On the synchronization of the Kuramoto-type model of
oscillators with lossy couplings", arXiv:2212.09634 (v1), https://arxiv.org/abs/2212.09634.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2212_09634.Laplacian
public import Papers.arxiv_2212_09634.Synchronization
public import Papers.arxiv_2212_09634.Torus

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Lossy Kuramoto Network Instances and Discrepancy Counterexamples

Non-degenerate intended-domain network instances, main-theorem specializations, and compiling
counterexamples documenting statement and proof discrepancies in `arXiv:2212.09634v1`, formalized
under standard Lean axioms:

1. **Concrete non-degenerate networks**:
   - `twoNodeSymmetricNet`: balanced 2-node network on `K_2` with equilibrium `0 ∈ syncSet 0`.
   - `twoNodeAsymmetricNet`: 2-node network on `K_2` with nonhomogeneous gains and non-constant
     equilibrium `![π / 6, 0] ∈ syncSet (π / 6)`.
   - `threeNodePathNet`: non-complete, nonhomogeneous 3-node network on the path graph `0 - 1 - 2`
     with distinct voltages, conductances, susceptances, and gains, admitting the non-constant
     equilibrium `![π / 6, 0, 0] ∈ syncSet (π / 6)`.
2. **Main-theorem instantiations**:
   - `twoNodeAsymmetricNet_syncManifold_stable` and `threeNodePathNet_syncManifold_stable`,
     verifying joint satisfiability of all hypotheses of Theorem 1 and Proposition 1 across lifted
     `V → ℝ`, Euclidean 2-norm `EuclideanSpace ℝ V`, and compact `PhaseTorus V` formulations.
3. **Compiling counterexamples for `README.md#formalization-notes`**:
   - `twoNodeAsymmetricNet_jacobianLaplacian_ne_symmetric_incMatrix_form` (eq. `\label{laplace1}` in
     Proposition 2).
   - `exists_equilibrium_syncSet_isSymm_jacobianLaplacian` (unconditional non-symmetry claim in
     Proposition 2).
   - `exists_auxField_plus_naturalFreq_ne_neg_inv_gain_mul_rhs` (`+ϖ_i` sign in `\label{H}`).
   - `exists_distinct_mem_syncSet_rhs_eq` (injectivity claim in `\label{proofsyn-b}`).
   - `exists_not_attracted_to_compact_segment_syncManifold` (unquotiented `[-π, π]` segment
     boundary equilibria in `\label{nota}` / `\label{synch-manifold}`).

## Main declarations

- `Papers.arxiv_2212_09634.twoNodeSymmetricNet`,
  `Papers.arxiv_2212_09634.twoNodeAsymmetricNet`,
  `Papers.arxiv_2212_09634.twoNodeAsymmetricEquil`,
  `Papers.arxiv_2212_09634.pathGraph3`,
  `Papers.arxiv_2212_09634.threeNodePathNet`,
  `Papers.arxiv_2212_09634.threeNodePathEquil`
- `Papers.arxiv_2212_09634.twoNodeAsymmetricNet_syncManifold_stable`,
  `Papers.arxiv_2212_09634.threeNodePathNet_syncManifold_stable`
- `Papers.arxiv_2212_09634.twoNodeAsymmetricNet_jacobianLaplacian_ne_symmetric_incMatrix_form`,
  `Papers.arxiv_2212_09634.exists_equilibrium_syncSet_isSymm_jacobianLaplacian`,
  `Papers.arxiv_2212_09634.exists_auxField_plus_naturalFreq_ne_neg_inv_gain_mul_rhs`,
  `Papers.arxiv_2212_09634.exists_distinct_mem_syncSet_rhs_eq`,
  `Papers.arxiv_2212_09634.exists_not_attracted_to_compact_segment_syncManifold`

## Source correspondence

- `Revised_Root_Sync_LCSS_30-Nov-2022.tex` (`arXiv:2212.09634v1`):
  - `\label{thrmfreq}`, `\label{propfreq}` (intended-domain instantiations):
    `twoNodeAsymmetricNet_syncManifold_stable`, `threeNodePathNet_syncManifold_stable`.
  - `\label{laplace1}`, `\label{lemL}` (counterexamples):
    `twoNodeAsymmetricNet_jacobianLaplacian_ne_symmetric_incMatrix_form`,
    `exists_equilibrium_syncSet_isSymm_jacobianLaplacian`.
  - `\label{H}` (sign discrepancy witness):
    `exists_auxField_plus_naturalFreq_ne_neg_inv_gain_mul_rhs`.
  - `\label{proofsyn-b}` (non-injectivity witness):
    `exists_distinct_mem_syncSet_rhs_eq`.
  - `\label{nota}` / `\label{synch-manifold}` (unquotiented interval segment witness):
    `exists_not_attracted_to_compact_segment_syncManifold`.

## Formalization Notes

See `README.md#formalization-notes` for full mathematical statements and citations of each
discrepancy witnessed in this module.
-/

public section

open Filter Set Topology
open scoped Matrix

namespace Papers.arxiv_2212_09634

/-! ### Concrete non-degenerate network instances -/

/-- A 2-node lossy Kuramoto network on `K_2` with unit voltages, unit conductances and
susceptances, unit gains, and balanced power setpoints and loads; `δ* = 0` is an equilibrium. -/
def twoNodeSymmetricNet : LossyKuramotoNetwork (Fin 2) where
  graph := ⊤
  connected := SimpleGraph.connected_top
  conductance := fun _ _ ↦ 1
  conductance_symm := fun _ _ ↦ rfl
  conductance_pos := fun _ ↦ zero_lt_one
  susceptance := fun _ _ ↦ 1
  susceptance_symm := fun _ _ ↦ rfl
  susceptance_pos := fun _ ↦ zero_lt_one
  voltage := fun _ ↦ 1
  voltage_pos := fun _ ↦ zero_lt_one
  powerSetpoint := fun _ ↦ 1
  powerSetpoint_pos := fun _ ↦ zero_lt_one
  powerLoad := fun _ ↦ 1
  powerLoad_pos := fun _ ↦ zero_lt_one
  gain := fun _ ↦ 1
  gain_pos := fun _ ↦ zero_lt_one

/-- For `twoNodeSymmetricNet`, the constant phase vector `0` is an equilibrium in `syncSet 0`. -/
theorem twoNodeSymmetricNet_zero_eq :
    twoNodeSymmetricNet.rhs 0 = 0 ∧ (0 : Fin 2 → ℝ) ∈ twoNodeSymmetricNet.syncSet 0 := by
  refine ⟨?_, ?_⟩
  · ext i
    fin_cases i <;>
      simp [LossyKuramotoNetwork.rhs_def, LossyKuramotoNetwork.naturalFreq_def,
        LossyKuramotoNetwork.losslessWeight_def, LossyKuramotoNetwork.lossyWeight_def,
        twoNodeSymmetricNet]
  · rw [LossyKuramotoNetwork.mem_syncSet_iff]
    intro i j _
    simp

/-- A 2-node lossy Kuramoto network on `K_2` with `G_{01} = 1`, `B_{01} = 2`, unit voltages, and
distinct power setpoints and gains so that `δ* = ![π / 6, 0]` is a non-constant equilibrium in
`syncSet (π / 6)` with `π / 6 < π / 2 - arctan(1 / 2)`. -/
noncomputable def twoNodeAsymmetricNet : LossyKuramotoNetwork (Fin 2) where
  graph := ⊤
  connected := SimpleGraph.connected_top
  conductance := fun _ _ ↦ 1
  conductance_symm := fun _ _ ↦ rfl
  conductance_pos := fun _ ↦ zero_lt_one
  susceptance := fun _ _ ↦ 2
  susceptance_symm := fun _ _ ↦ rfl
  susceptance_pos := fun _ ↦ by positivity
  voltage := fun _ ↦ 1
  voltage_pos := fun _ ↦ zero_lt_one
  powerSetpoint := ![3 - Real.sqrt 3 / 2, 1 - Real.sqrt 3 / 2]
  powerSetpoint_pos := fun i ↦ by
    have hsq : Real.sqrt 3 < 2 := by
      have h3 : (3 : ℝ) < 2 ^ 2 := by norm_num
      exact (Real.sqrt_lt' (by norm_num)).mpr h3
    fin_cases i <;> simp <;> linarith
  powerLoad := ![1, 1]
  powerLoad_pos := fun i ↦ by fin_cases i <;> simp
  gain := ![1, 2]
  gain_pos := fun i ↦ by fin_cases i <;> simp

/-- Decidable adjacency on `twoNodeAsymmetricNet.graph`. -/
instance instDecidableRelTwoNodeAsymmetricNetAdj : DecidableRel twoNodeAsymmetricNet.graph.Adj :=
  inferInstanceAs (DecidableRel (⊤ : SimpleGraph (Fin 2)).Adj)

/-- The non-constant phase profile `![π / 6, 0]` for `twoNodeAsymmetricNet`. -/
noncomputable def twoNodeAsymmetricEquil : Fin 2 → ℝ := ![Real.pi / 6, 0]

lemma twoNodeAsymmetricEquil_def : twoNodeAsymmetricEquil = ![Real.pi / 6, 0] := by
  rfl

/-- `twoNodeAsymmetricEquil` is an equilibrium of `twoNodeAsymmetricNet` lying in
`syncSet (π / 6)`, with `0 ≤ π / 6 < π / 2 - maxPhaseShift`. -/
theorem twoNodeAsymmetricNet_equil_props :
    twoNodeAsymmetricNet.rhs twoNodeAsymmetricEquil = 0 ∧
      twoNodeAsymmetricEquil ∈ twoNodeAsymmetricNet.syncSet (Real.pi / 6) ∧
      0 ≤ Real.pi / 6 ∧
      Real.pi / 6 < Real.pi / 2 - twoNodeAsymmetricNet.maxPhaseShift := by
  have hnb0 : twoNodeAsymmetricNet.neighborFinset 0 = {1} := by
    ext j; fin_cases j <;> simp [twoNodeAsymmetricNet]
  have hnb1 : twoNodeAsymmetricNet.neighborFinset 1 = {0} := by
    ext j; fin_cases j <;> simp [twoNodeAsymmetricNet]
  have hmax : twoNodeAsymmetricNet.maxPhaseShift = Real.arctan (1 / 2) := by
    have hpairs : twoNodeAsymmetricNet.adjPairs = {(0, 1), (1, 0)} := by
      ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [twoNodeAsymmetricNet]
    have hne : twoNodeAsymmetricNet.adjPairs.Nonempty := ⟨(0, 1), by simp [hpairs]⟩
    rw [LossyKuramotoNetwork.maxPhaseShift_def, dite_eq_left_of_eq_true (eq_true hne)]
    simp_rw [hpairs]
    simp [LossyKuramotoNetwork.phaseShift_def, twoNodeAsymmetricNet]
  have harctan_lt : Real.arctan (1 / 2) < Real.pi / 3 := by
    have htan : (1 / 2 : ℝ) < Real.tan (Real.pi / 3) := by
      rw [Real.tan_pi_div_three]
      have h1 : (1 : ℝ) < Real.sqrt 3 := by
        rw [Real.lt_sqrt (by norm_num)]
        norm_num
      linarith
    have hpi3 : Real.pi / 3 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    calc
      Real.arctan (1 / 2) < Real.arctan (Real.tan (Real.pi / 3)) :=
        Real.arctan_strictMono htan
      _ = Real.pi / 3 := Real.arctan_tan hpi3.1 hpi3.2
  refine ⟨?_, ?_, by positivity, ?_⟩
  · ext i
    fin_cases i
    · change twoNodeAsymmetricNet.rhs twoNodeAsymmetricEquil 0 = 0
      rw [LossyKuramotoNetwork.rhs_def, LossyKuramotoNetwork.naturalFreq_def, hnb0,
        Finset.sum_singleton, Finset.sum_singleton]
      simp only [LossyKuramotoNetwork.losslessWeight_def, LossyKuramotoNetwork.lossyWeight_def,
        twoNodeAsymmetricNet, twoNodeAsymmetricEquil, Matrix.cons_val_zero, Matrix.cons_val_one,
        sub_zero, Real.sin_pi_div_six, Real.cos_pi_div_six]
      ring
    · change twoNodeAsymmetricNet.rhs twoNodeAsymmetricEquil 1 = 0
      rw [LossyKuramotoNetwork.rhs_def, LossyKuramotoNetwork.naturalFreq_def, hnb1,
        Finset.sum_singleton, Finset.sum_singleton]
      simp only [LossyKuramotoNetwork.losslessWeight_def, LossyKuramotoNetwork.lossyWeight_def,
        twoNodeAsymmetricNet, twoNodeAsymmetricEquil, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_sub, Real.sin_neg, Real.cos_neg, Real.sin_pi_div_six, Real.cos_pi_div_six]
      ring
  · rw [LossyKuramotoNetwork.mem_syncSet_iff]
    intro i j hij
    have hpi : 0 ≤ Real.pi / 6 := by positivity
    fin_cases i <;> fin_cases j <;>
      simp_all [twoNodeAsymmetricNet, twoNodeAsymmetricEquil, abs_of_nonneg hpi]
  · rw [hmax]
    linarith

/-- The 3-vertex path graph `0 - 1 - 2` on `Fin 3` (non-complete connected graph). -/
def pathGraph3 : SimpleGraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
  symm := ⟨fun i j h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun i h ↦ by
    fin_cases i <;> simp at h⟩

/-- Decidable adjacency on `pathGraph3`. -/
instance instDecidableRelPathGraph3Adj : DecidableRel pathGraph3.Adj :=
  fun i j ↦ inferInstanceAs
    (Decidable ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)))

/-- `pathGraph3` is connected. -/
theorem pathGraph3_connected : pathGraph3.Connected := by
  refine ⟨fun i j ↦ ?_⟩
  have h01 : pathGraph3.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
  have h10 : pathGraph3.Adj 1 0 := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have h12 : pathGraph3.Adj 1 2 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have h21 : pathGraph3.Adj 2 1 := Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  fin_cases i <;> fin_cases j
  · exact SimpleGraph.Reachable.refl _
  · exact h01.reachable
  · exact h01.reachable.trans h12.reachable
  · exact h10.reachable
  · exact SimpleGraph.Reachable.refl _
  · exact h12.reachable
  · exact h21.reachable.trans h10.reachable
  · exact h21.reachable
  · exact SimpleGraph.Reachable.refl _

/-- A non-complete, nonhomogeneous 3-node lossy Kuramoto network on `pathGraph3` with distinct
voltages, conductances, susceptances, and gains, admitting a non-constant equilibrium
`![π / 6, 0, 0]`. -/
noncomputable def threeNodePathNet : LossyKuramotoNetwork (Fin 3) where
  graph := pathGraph3
  connected := pathGraph3_connected
  conductance := fun i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 2
  conductance_symm := fun i j ↦ by fin_cases i <;> fin_cases j <;> simp
  conductance_pos := fun {i j} _ ↦ by split_ifs <;> positivity
  susceptance := fun i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 2 else 5
  susceptance_symm := fun i j ↦ by fin_cases i <;> fin_cases j <;> simp
  susceptance_pos := fun {i j} _ ↦ by split_ifs <;> positivity
  voltage := ![1, 2, 1]
  voltage_pos := fun i ↦ by fin_cases i <;> simp
  powerSetpoint := ![4 - Real.sqrt 3, 7 - Real.sqrt 3, 1]
  powerSetpoint_pos := fun i ↦ by
    have hsq : Real.sqrt 3 < 2 := by
      have h3 : (3 : ℝ) < 2 ^ 2 := by norm_num
      exact (Real.sqrt_lt' (by norm_num)).mpr h3
    fin_cases i <;> simp <;> linarith
  powerLoad := ![1, 1, 3]
  powerLoad_pos := fun i ↦ by fin_cases i <;> simp
  gain := ![1, 2, 3]
  gain_pos := fun i ↦ by fin_cases i <;> simp

/-- The non-constant phase profile `![π / 6, 0, 0]` for `threeNodePathNet`. -/
noncomputable def threeNodePathEquil : Fin 3 → ℝ := ![Real.pi / 6, 0, 0]

/-- `threeNodePathEquil` is an equilibrium of the non-complete nonhomogeneous network
`threeNodePathNet` lying in `syncSet (π / 6)` with `π / 6 < π / 2 - maxPhaseShift`. -/
theorem threeNodePathNet_equil_props :
    threeNodePathNet.rhs threeNodePathEquil = 0 ∧
      threeNodePathEquil ∈ threeNodePathNet.syncSet (Real.pi / 6) ∧
      0 ≤ Real.pi / 6 ∧
      Real.pi / 6 < Real.pi / 2 - threeNodePathNet.maxPhaseShift := by
  have hnb0 : threeNodePathNet.neighborFinset 0 = {1} := by
    ext j; fin_cases j <;> simp [threeNodePathNet, pathGraph3]
  have hnb1 : threeNodePathNet.neighborFinset 1 = {0, 2} := by
    ext j; fin_cases j <;> simp [threeNodePathNet, pathGraph3]
  have hnb2 : threeNodePathNet.neighborFinset 2 = {1} := by
    ext j; fin_cases j <;> simp [threeNodePathNet, pathGraph3]
  have hmax_le : threeNodePathNet.maxPhaseShift ≤ Real.arctan (1 / 2) := by
    rw [LossyKuramotoNetwork.maxPhaseShift_def]
    split_ifs with hne
    · rw [Finset.sup'_le_iff]
      intro ⟨i, j⟩ hmem
      have hij : pathGraph3.Adj i j := (threeNodePathNet.mem_adjPairs).mp hmem
      have h25 : Real.arctan (2 / 5) ≤ Real.arctan (1 / 2) :=
        Real.arctan_strictMono.monotone (by norm_num)
      fin_cases i <;> fin_cases j <;>
        simp_all [LossyKuramotoNetwork.phaseShift_def, threeNodePathNet, pathGraph3]
    · exact (Real.arctan_pos.mpr (by positivity)).le
  have harctan_lt : Real.arctan (1 / 2) < Real.pi / 3 := by
    have htan : (1 / 2 : ℝ) < Real.tan (Real.pi / 3) := by
      rw [Real.tan_pi_div_three]
      have h1 : (1 : ℝ) < Real.sqrt 3 := by
        rw [Real.lt_sqrt (by norm_num)]
        norm_num
      linarith
    have hpi3 : Real.pi / 3 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    calc
      Real.arctan (1 / 2) < Real.arctan (Real.tan (Real.pi / 3)) :=
        Real.arctan_strictMono htan
      _ = Real.pi / 3 := Real.arctan_tan hpi3.1 hpi3.2
  refine ⟨?_, ?_, by positivity, by linarith⟩
  · ext i
    fin_cases i
    · change threeNodePathNet.rhs threeNodePathEquil 0 = 0
      rw [LossyKuramotoNetwork.rhs_def, LossyKuramotoNetwork.naturalFreq_def, hnb0,
        Finset.sum_singleton, Finset.sum_singleton]
      simp only [LossyKuramotoNetwork.losslessWeight_def, LossyKuramotoNetwork.lossyWeight_def,
        threeNodePathNet, threeNodePathEquil, Matrix.cons_val_zero, Matrix.cons_val_one,
        sub_zero, Real.sin_pi_div_six, Real.cos_pi_div_six]
      norm_num
      ring
    · change threeNodePathNet.rhs threeNodePathEquil 1 = 0
      have h02 : (0 : Fin 3) ≠ 2 := by decide
      rw [LossyKuramotoNetwork.rhs_def, LossyKuramotoNetwork.naturalFreq_def, hnb1,
        Finset.sum_pair h02, Finset.sum_pair h02]
      simp only [LossyKuramotoNetwork.losslessWeight_def, LossyKuramotoNetwork.lossyWeight_def,
        threeNodePathNet, threeNodePathEquil, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, zero_sub, Real.sin_neg, Real.cos_neg,
        Real.sin_pi_div_six, Real.cos_pi_div_six]
      norm_num
      ring
    · change threeNodePathNet.rhs threeNodePathEquil 2 = 0
      rw [LossyKuramotoNetwork.rhs_def, LossyKuramotoNetwork.naturalFreq_def, hnb2,
        Finset.sum_singleton, Finset.sum_singleton]
      simp only [LossyKuramotoNetwork.losslessWeight_def, LossyKuramotoNetwork.lossyWeight_def,
        threeNodePathNet, threeNodePathEquil, Matrix.cons_val_one, Matrix.cons_val_two]
      norm_num
  · rw [LossyKuramotoNetwork.mem_syncSet_iff]
    intro i j hij
    have hpi : 0 ≤ Real.pi / 6 := by positivity
    fin_cases i <;> fin_cases j <;>
      simp_all [threeNodePathNet, threeNodePathEquil, pathGraph3, abs_of_nonneg hpi]

/-! ### Non-degenerate intended-domain instantiations of main theorems -/

/-- Joint verification of synchronization stability (both in `Fin 2 → ℝ` and in Euclidean 2-norm
`EuclideanSpace ℝ (Fin 2)`) and equilibrium phase-difference uniqueness on `twoNodeAsymmetricNet`
at the non-constant equilibrium `twoNodeAsymmetricEquil`. -/
theorem twoNodeAsymmetricNet_syncManifold_stable :
    ODE.IsLocallyAsymptoticallyStableSet
        twoNodeAsymmetricNet.rhs (syncManifold twoNodeAsymmetricEquil) ∧
      ODE.IsLocallyAsymptoticallyStableSet
        twoNodeAsymmetricNet.euclideanRhs (euclideanSyncManifold twoNodeAsymmetricEquil) ∧
      ODE.HasLocalPointwiseAttractionToSet
        twoNodeAsymmetricNet.rhs (syncManifold twoNodeAsymmetricEquil) ∧
      ∀ δ₂ ∈ twoNodeAsymmetricNet.syncSet (Real.pi / 6),
        twoNodeAsymmetricNet.rhs δ₂ = 0 → δ₂ ∈ syncManifold twoNodeAsymmetricEquil := by
  have hprops := twoNodeAsymmetricNet_equil_props
  refine ⟨twoNodeAsymmetricNet.isLocallyAsymptoticallyStableSet_syncManifold
      hprops.2.2.2 hprops.1 hprops.2.1,
    twoNodeAsymmetricNet.isLocallyAsymptoticallyStableSet_euclideanSyncManifold
      hprops.2.2.2 hprops.1 hprops.2.1,
    twoNodeAsymmetricNet.hasLocalPointwiseAttractionToSet_syncManifold
      hprops.2.2.2 hprops.1 hprops.2.1,
    fun δ₂ hδ₂ heq₂ ↦ twoNodeAsymmetricNet.mem_syncManifold_of_rhs_eq_zero_mem_syncSet
      hprops.2.2.2 hprops.2.2.2 hprops.2.1 hδ₂ hprops.1 heq₂⟩

/-- Joint verification of synchronization stability (both in `Fin 3 → ℝ` and in Euclidean 2-norm
`EuclideanSpace ℝ (Fin 3)`), individual equilibrium Lyapunov stability, and equilibrium
phase-difference uniqueness on the non-complete, nonhomogeneous 3-node network `threeNodePathNet`
at `threeNodePathEquil`. -/
theorem threeNodePathNet_syncManifold_stable :
    ODE.IsLocallyAsymptoticallyStableSet
        threeNodePathNet.rhs (syncManifold threeNodePathEquil) ∧
      ODE.IsLocallyAsymptoticallyStableSet
        threeNodePathNet.euclideanRhs (euclideanSyncManifold threeNodePathEquil) ∧
      ODE.HasLocalPointwiseAttractionToSet
        threeNodePathNet.rhs (syncManifold threeNodePathEquil) ∧
      ODE.IsLyapunovStable threeNodePathNet.rhs threeNodePathEquil ∧
      ∀ δ₂ ∈ threeNodePathNet.syncSet (Real.pi / 6),
        threeNodePathNet.rhs δ₂ = 0 →
        (∀ ori : threeNodePathNet.graph.EdgeOrientation,
          (incMatrix ori).transpose *ᵥ δ₂ =
            (incMatrix ori).transpose *ᵥ threeNodePathEquil) ∧
        (∀ i j : Fin 3, δ₂ i - δ₂ j = threeNodePathEquil i - threeNodePathEquil j) ∧
        δ₂ ∈ syncManifold threeNodePathEquil := by
  have hprops := threeNodePathNet_equil_props
  have hself : threeNodePathEquil ∈ syncManifold threeNodePathEquil :=
    (mem_syncManifold_iff).mpr ⟨0, by ext; simp⟩
  refine ⟨threeNodePathNet.isLocallyAsymptoticallyStableSet_syncManifold
      hprops.2.2.2 hprops.1 hprops.2.1,
    threeNodePathNet.isLocallyAsymptoticallyStableSet_euclideanSyncManifold
      hprops.2.2.2 hprops.1 hprops.2.1,
    threeNodePathNet.hasLocalPointwiseAttractionToSet_syncManifold
      hprops.2.2.2 hprops.1 hprops.2.1,
    threeNodePathNet.lyapunovStable_of_mem_syncManifold
      hprops.2.2.2 hprops.1 hprops.2.1 hself,
    fun δ₂ hδ₂ heq₂ ↦ ⟨fun ori ↦
        threeNodePathNet.incMatrix_transpose_mulVec_eq_of_rhs_eq_zero_mem_syncSet ori
          hprops.2.2.2 hprops.2.2.2 hδ₂ hprops.2.1 heq₂ hprops.1,
      threeNodePathNet.phaseDiff_eq_of_rhs_eq_zero_mem_syncSet
        hprops.2.2.2 hprops.2.2.2 hδ₂ hprops.2.1 heq₂ hprops.1,
      threeNodePathNet.mem_syncManifold_of_rhs_eq_zero_mem_syncSet
        hprops.2.2.2 hprops.2.2.2 hprops.2.1 hδ₂ hprops.1 heq₂⟩⟩

/-! ### Compiling discrepancy counterexamples -/

/-- On `twoNodeAsymmetricNet` at `twoNodeAsymmetricEquil ∈ syncSet (π / 6)` (with
`0 ≤ π / 6 < π / 2 - maxPhaseShift`), the Jacobian Laplacian `jacobianLaplacian δ*` is distinct
from `B diag(√(a_{uv}^2 + b_{uv}^2) cos(δ*_u - δ*_v - ψ_{uv})) Bᵀ` for every edge orientation
`ori : twoNodeAsymmetricNet.graph.EdgeOrientation` because the latter is always symmetric whereas
`jacobianLaplacian δ*` is non-symmetric. -/
theorem twoNodeAsymmetricNet_jacobianLaplacian_ne_symmetric_incMatrix_form :
    twoNodeAsymmetricNet.rhs twoNodeAsymmetricEquil = 0 ∧
      twoNodeAsymmetricEquil ∈ twoNodeAsymmetricNet.syncSet (Real.pi / 6) ∧
      0 ≤ Real.pi / 6 ∧
      Real.pi / 6 < Real.pi / 2 - twoNodeAsymmetricNet.maxPhaseShift ∧
      ∀ (ori : twoNodeAsymmetricNet.graph.EdgeOrientation),
        twoNodeAsymmetricNet.jacobianLaplacian twoNodeAsymmetricEquil ≠
          incMatrix ori *
            Matrix.diagonal (fun e ↦
              twoNodeAsymmetricNet.couplingAmp (ori.src e) (ori.dst e) *
                Real.cos (twoNodeAsymmetricEquil (ori.src e) -
                  twoNodeAsymmetricEquil (ori.dst e) -
                  twoNodeAsymmetricNet.phaseShift (ori.src e) (ori.dst e))) *
            (incMatrix ori)ᵀ := by
  refine ⟨twoNodeAsymmetricNet_equil_props.1, twoNodeAsymmetricNet_equil_props.2.1,
    twoNodeAsymmetricNet_equil_props.2.2.1, twoNodeAsymmetricNet_equil_props.2.2.2, ?_⟩
  intro ori heq
  have hsymm :
      (incMatrix ori *
        Matrix.diagonal (fun e ↦
          twoNodeAsymmetricNet.couplingAmp (ori.src e) (ori.dst e) *
            Real.cos (twoNodeAsymmetricEquil (ori.src e) - twoNodeAsymmetricEquil (ori.dst e) -
              twoNodeAsymmetricNet.phaseShift (ori.src e) (ori.dst e))) *
        (incMatrix ori)ᵀ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  rw [← heq] at hsymm
  have hnot : ¬ (twoNodeAsymmetricNet.jacobianLaplacian twoNodeAsymmetricEquil).IsSymm := by
    rw [twoNodeAsymmetricNet.jacobianLaplacian_not_isSymm_iff_of_mem_syncSet
      twoNodeAsymmetricNet_equil_props.2.2.2 twoNodeAsymmetricNet_equil_props.2.1]
    intro hconst
    have h01 : twoNodeAsymmetricEquil 0 = twoNodeAsymmetricEquil 1 := hconst 0 1
    simp only [twoNodeAsymmetricEquil_def, Matrix.cons_val_zero, Matrix.cons_val_one] at h01
    linarith [Real.pi_pos]
  exact hnot hsymm

/-- On `twoNodeSymmetricNet`, `δ* = 0` is an equilibrium in `syncSet 0` (with
`0 < π / 2 - maxPhaseShift`), yet `jacobianLaplacian 0` is symmetric. -/
theorem exists_equilibrium_syncSet_isSymm_jacobianLaplacian :
    ∃ (net : LossyKuramotoNetwork (Fin 2)) (δStar : Fin 2 → ℝ) (γ : ℝ),
      net.rhs δStar = 0 ∧
      δStar ∈ net.syncSet γ ∧
      0 ≤ γ ∧ γ < Real.pi / 2 - net.maxPhaseShift ∧
      (net.jacobianLaplacian δStar).IsSymm := by
  refine ⟨twoNodeSymmetricNet, 0, 0, twoNodeSymmetricNet_zero_eq.1,
    twoNodeSymmetricNet_zero_eq.2, le_rfl, ?_, ?_⟩
  · linarith [twoNodeSymmetricNet.maxPhaseShift_lt_pi_div_two]
  · rw [twoNodeSymmetricNet.jacobianLaplacian_isSymm_iff]
    intro i j _
    simp

/-- On `twoNodeAsymmetricNet`, defining the auxiliary field with `+naturalFreq i` rather than
`-naturalFreq i` violates `rhs δ i = -gain i * H_i(δ)` at `δ = 0`. -/
theorem exists_auxField_plus_naturalFreq_ne_neg_inv_gain_mul_rhs :
    ∃ (net : LossyKuramotoNetwork (Fin 2)) (δ : Fin 2 → ℝ) (i : Fin 2),
      net.naturalFreq i +
          ∑ j ∈ net.neighborFinset i,
            (net.losslessWeight i j * Real.sin (δ i - δ j) -
              net.lossyWeight i j * Real.cos (δ i - δ j)) ≠
        -(net.gain i)⁻¹ * net.rhs δ i := by
  refine ⟨twoNodeAsymmetricNet, 0, 0, ?_⟩
  have hnb0 : twoNodeAsymmetricNet.neighborFinset 0 = {1} := by
    ext j; fin_cases j <;> simp [twoNodeAsymmetricNet]
  have hsq_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq_lt : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  rw [hnb0, Finset.sum_singleton, LossyKuramotoNetwork.rhs_def,
    LossyKuramotoNetwork.naturalFreq_def, hnb0, Finset.sum_singleton, Finset.sum_singleton]
  simp only [Pi.zero_apply, sub_zero, Real.sin_zero, Real.cos_zero,
    LossyKuramotoNetwork.losslessWeight_def, LossyKuramotoNetwork.lossyWeight_def,
    twoNodeAsymmetricNet, Matrix.cons_val_zero, mul_zero, zero_sub, mul_one, one_mul,
    inv_one, neg_mul, one_pow]
  linarith

/-- On `twoNodeAsymmetricNet`, `twoNodeAsymmetricEquil` and its uniform shift
`twoNodeAsymmetricEquil + fun _ ↦ 1 / 4` are distinct phase profiles inside
`[-π, π]^2 ∩ syncSet (π / 6)` with identical vector field values (`rhs = 0`), showing `rhs` is
not injective on `syncSet γ`. -/
theorem exists_distinct_mem_syncSet_rhs_eq :
    ∃ (net : LossyKuramotoNetwork (Fin 2)) (γ : ℝ) (δ₁ δ₂ : Fin 2 → ℝ),
      0 ≤ γ ∧ γ < Real.pi / 2 - net.maxPhaseShift ∧
      δ₁ ≠ δ₂ ∧
      (∀ i, δ₁ i ∈ Set.Icc (-Real.pi) Real.pi) ∧
      (∀ i, δ₂ i ∈ Set.Icc (-Real.pi) Real.pi) ∧
      δ₁ ∈ net.syncSet γ ∧ δ₂ ∈ net.syncSet γ ∧
      net.rhs δ₁ = net.rhs δ₂ := by
  let δ₂ : Fin 2 → ℝ := twoNodeAsymmetricEquil + fun _ ↦ 1 / 4
  have hprops := twoNodeAsymmetricNet_equil_props
  have h0 : twoNodeAsymmetricEquil 0 = Real.pi / 6 := by simp [twoNodeAsymmetricEquil_def]
  have h1 : twoNodeAsymmetricEquil 1 = 0 := by simp [twoNodeAsymmetricEquil_def]
  have hne : twoNodeAsymmetricEquil ≠ δ₂ := fun h ↦ by
    have h1eq := congrFun h 1
    simp only [δ₂, Pi.add_apply, h1, zero_add] at h1eq
    norm_num at h1eq
  have hpi : 1 < Real.pi := by linarith [Real.two_le_pi]
  have hbox₁ : ∀ i : Fin 2, twoNodeAsymmetricEquil i ∈ Set.Icc (-Real.pi) Real.pi := fun i ↦ by
    fin_cases i
    · dsimp; rw [h0]; exact ⟨by linarith, by linarith⟩
    · dsimp; rw [h1]; exact ⟨by linarith, by linarith⟩
  have hbox₂ : ∀ i : Fin 2, δ₂ i ∈ Set.Icc (-Real.pi) Real.pi := fun i ↦ by
    fin_cases i
    · change twoNodeAsymmetricEquil 0 + 1 / 4 ∈ Set.Icc (-Real.pi) Real.pi
      rw [h0]; exact ⟨by linarith, by linarith⟩
    · change twoNodeAsymmetricEquil 1 + 1 / 4 ∈ Set.Icc (-Real.pi) Real.pi
      rw [h1]; exact ⟨by linarith, by linarith⟩
  have hmem₂ : δ₂ ∈ twoNodeAsymmetricNet.syncSet (Real.pi / 6) :=
    (twoNodeAsymmetricNet.add_const_mem_syncSet_iff twoNodeAsymmetricEquil (1 / 4)).mpr hprops.2.1
  have hrhs : twoNodeAsymmetricNet.rhs twoNodeAsymmetricEquil = twoNodeAsymmetricNet.rhs δ₂ := by
    dsimp only [δ₂]
    rw [twoNodeAsymmetricNet.rhs_add_const]
  exact ⟨twoNodeAsymmetricNet, Real.pi / 6, twoNodeAsymmetricEquil, δ₂,
    hprops.2.2.1, hprops.2.2.2, hne, hbox₁, hbox₂, hprops.2.1, hmem₂, hrhs⟩

/-- In unquotiented Euclidean coordinates `Fin 2 → ℝ`, restricting shifts `δ₀` to the compact
interval `[-π, π]` rather than all of `ℝ` (or modulo `2π` on `PhaseTorus (Fin 2)`) produces a line
segment with boundary that fails `ODE.HasLocalPointwiseAttractionToSet` and
`ODE.IsLocallyAsymptoticallyStableSet` on `twoNodeAsymmetricNet`, because equilibria just beyond
`δ* + π · 1` remain stationary outside the segment. -/
theorem exists_not_attracted_to_compact_segment_syncManifold :
    ∃ (net : LossyKuramotoNetwork (Fin 2)) (δStar : Fin 2 → ℝ) (γ : ℝ),
      net.rhs δStar = 0 ∧
      δStar ∈ net.syncSet γ ∧
      0 ≤ γ ∧ γ < Real.pi / 2 - net.maxPhaseShift ∧
      let S_seg : Set (Fin 2 → ℝ) :=
        {δ : Fin 2 → ℝ | ∃ c ∈ Set.Icc (-Real.pi) Real.pi, δ = δStar + fun _ ↦ c}
      ¬ ODE.HasLocalPointwiseAttractionToSet net.rhs S_seg ∧
      ¬ ODE.IsLocallyAsymptoticallyStableSet net.rhs S_seg := by
  have hprops := twoNodeAsymmetricNet_equil_props
  refine ⟨twoNodeAsymmetricNet, twoNodeAsymmetricEquil, Real.pi / 6,
    hprops.1, hprops.2.1, hprops.2.2.1, hprops.2.2.2, ?_⟩
  intro S_seg
  have hnot_dist :
      ¬ ∃ Ξ : Set (Fin 2 → ℝ), IsOpen Ξ ∧ S_seg ⊆ Ξ ∧
          (∀ x₀ ∈ Ξ, ∃ x : ℝ → Fin 2 → ℝ,
            ODE.IsGlobalForwardODESol twoNodeAsymmetricNet.rhs Set.univ x₀ x) ∧
          ∀ x : ℝ → Fin 2 → ℝ,
            ODE.IsGlobalForwardODESol twoNodeAsymmetricNet.rhs Set.univ (x 0) x →
            x 0 ∈ Ξ → Filter.Tendsto (fun t ↦ Metric.infDist (x t) S_seg) Filter.atTop (𝓝 0) := by
    rintro ⟨Ξ, hΞ_open, hSΞ, _, hattr⟩
    let p_end : Fin 2 → ℝ := twoNodeAsymmetricEquil + fun _ ↦ Real.pi
    have hpend_mem : p_end ∈ S_seg :=
      ⟨Real.pi, ⟨by linarith [Real.pi_pos], le_rfl⟩, rfl⟩
    obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hΞ_open p_end (hSΞ hpend_mem)
    let ε : ℝ := r / 2
    have hε_pos : 0 < ε := half_pos hr_pos
    let p_out : Fin 2 → ℝ := twoNodeAsymmetricEquil + fun _ ↦ (Real.pi + ε)
    have hpout_mem : p_out ∈ Ξ := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : p_out - p_end = fun _ ↦ ε := by
        ext i; simp [p_out, p_end]
      rw [hdiff]
      have hnorm : ‖(fun _ : Fin 2 ↦ ε)‖ ≤ ε := by
        rw [pi_norm_le_iff_of_nonneg hε_pos.le]
        intro _; simp [Real.norm_eq_abs, abs_of_pos hε_pos]
      exact hnorm.trans_lt (half_lt_self hr_pos)
    have hpout_eq : twoNodeAsymmetricNet.rhs p_out = 0 := by
      dsimp only [p_out]
      rw [twoNodeAsymmetricNet.rhs_add_const, hprops.1]
    have htraj_glob :
        ODE.IsGlobalForwardODESol twoNodeAsymmetricNet.rhs Set.univ p_out (fun _ ↦ p_out) := by
      refine ⟨rfl, fun _ _ ↦ Set.mem_univ _, fun t _ ↦ ?_⟩
      rw [hpout_eq]
      exact hasDerivWithinAt_const t (Set.Ici 0) p_out
    have hlim := hattr (fun _ ↦ p_out) htraj_glob hpout_mem
    have hval : Metric.infDist p_out S_seg = 0 :=
      tendsto_nhds_unique (tendsto_const_nhds (x := Metric.infDist p_out S_seg)) hlim
    have hge : ε ≤ Metric.infDist p_out S_seg := by
      rw [Metric.le_infDist ⟨p_end, hpend_mem⟩]
      rintro y ⟨c, hc, rfl⟩
      rw [dist_eq_norm]
      have hcoord :
          (p_out - (twoNodeAsymmetricEquil + fun _ : Fin 2 ↦ c)) (0 : Fin 2) =
            Real.pi + ε - c := by
        simp only [p_out, Pi.sub_apply, Pi.add_apply]
        ring
      have hle0 := norm_le_pi_norm (p_out - (twoNodeAsymmetricEquil + fun _ : Fin 2 ↦ c)) 0
      rw [hcoord, Real.norm_eq_abs, abs_of_nonneg (by linarith [hc.2])] at hle0
      linarith [hc.2]
    linarith
  refine ⟨fun hattr ↦ hnot_dist hattr.exists_open_tendsto_infDist,
    fun hlas ↦ hnot_dist hlas.2⟩

end Papers.arxiv_2212_09634
