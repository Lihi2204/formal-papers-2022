module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven H. Low,
   "A Three-phase Power Flow Model and Balanced Network Analysis",
   arXiv:2207.12519 (v1), https://arxiv.org/abs/2207.12519.
   Original paper copyright (c) 2022 the author, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied.
   See README.md. -/

public import Papers.arxiv_2207_12519.PerPhaseAnalysis

import Mathlib.Tactic.FinCases

/-!
# Counterexamples and Intended-Domain Witnesses (`arXiv:2207.12519v1`, Section 4)

This module collects the standing-assumption-compliant counterexamples for the Section 4 statement
discrepancies in Steven H. Low's *A Three-phase Power Flow Model and Balanced Network Analysis*
(`arXiv:2207.12519v1`) together with a concrete six-bus intended-domain joint non-vacuity witness:

- **Counterexamples to compiled-TeX discrepancies**:
  - `lemma4_theorem2_a22_counterexample`: 3-bus balanced path (`0 ∈ N_v^Y`, `1 ∈ N_i^Y`,
    `2 ∈ N_i^Δ`) with invertible `A_{22}` and `A_{22}'` satisfying C1 and C2, yet admitting a
    solution with nonzero zero-sequence voltage `γ_2 = 1 ≠ 0` because `A_{22}^0` is singular.
  - `theorem3_existential_converse_counterexample`: balanced 2-bus network with invertible
    `A_{22}, A_{22}^0, A_{22}'` and nonzero `γ_0`, refuting the literal existential converse in
    Theorem 3 (`thm:1phiNk`).
  - `step2_general_yCurrent_power_sign_counterexample`: refutes the printed `+ β̃_j • 1` sign in
    Section 4.4 Step 2 (`I_j^Y` and `s_j^Y`).
- **Joint non-vacuity witness**: `nonvacuity_sixBus_allDeviceTypes` constructs a concrete 6-bus
  balanced network hosting all six device types (`voltageY`, `voltageDelta`, `currentY`,
  `currentDelta`, `impedanceY`, `impedanceDelta`) with nonzero series and shunt admittances,
  verifying `IsUnit A_{22}`, `IsUnit A_{22}^0`, `IsUnit A_{22}'` and unique three-phase solutions
  both under C1–C2 and with nonzero `γ`.

## Main declarations

- `path3Graph`, `counterexamplePath3Problem`, `lemma4_theorem2_a22_counterexample`:
  3-bus counterexample for Lemma 4 (`lemma:balanced.1`) and Theorem 2 (`thm:1phiNk.C1C2`).
- `edge2Graph`, `counterexampleEdge2Problem`, `theorem3_existential_converse_counterexample`:
  2-bus counterexample for Theorem 3 (`thm:1phiNk`).
- `step2_general_yCurrent_power_sign_counterexample`:
  sign counterexample for Section 4.4 Step 2.
- `path6Graph`, `sixBusAllTypesProblem`, `nonvacuity_sixBus_allDeviceTypes`:
  six-bus intended-domain joint non-vacuity witness across all six device kinds.

## Source correspondence

- `BalancedNk.tex`:
  - `thm:1phiNk.C1C2` (lines 479–495) and `lemma:balanced.1` (lines 603–664):
    `lemma4_theorem2_a22_counterexample`.
  - `thm:1phiNk` (lines 513–530): `theorem3_existential_converse_counterexample`.
  - Section 4.4 Step 2 (lines 557–563, 577): `step2_general_yCurrent_power_sign_counterexample`.

See `README.md#formalization-notes` (items 4–6) for full mathematical discussion of these three
discrepancies.
-/

@[expose] public section

namespace Papers.arxiv_2207_12519

open Complex Matrix
open scoped BigOperators Kronecker

/-! ### 1. Counterexample for `A_{22}` vs `A_{22}^0` when $N_i^Y \neq \emptyset$ -/

/-- Three-bus path graph `0 — 1 — 2` on `Fin 3` used for the `A_{22}` vs `A_{22}^0`
counterexample. -/
def path3Graph : SimpleGraph (Fin 3) where
  Adj j k := (j = 0 ∧ k = 1) ∨ (j = 1 ∧ k = 0) ∨ (j = 1 ∧ k = 2) ∨ (j = 2 ∧ k = 1)
  symm := ⟨fun j k h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun j h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩

/-- Decidability of adjacency in `path3Graph`. -/
instance instDecidableRelPath3Graph : DecidableRel path3Graph.Adj := fun j k ↦ by
  unfold path3Graph
  infer_instance

/-- Balanced 3-bus problem on `path3Graph` with unit series admittances (`η^s = 1`, `η^m = 0`),
bus `0 ∈ N_v^Y` (`λ = 0, γ = 0`), bus `1 ∈ N_i^Y` (`ε = -1, γ = 0`), and bus `2 ∈ N_i^Δ`
(`ε = 1, β = 0`). Both `A_{22}` (`det = 1`) and `A_{22}'` (`det = 3`) are invertible and C1–C2
hold, yet `A_{22}^0` is singular and admits a nonzero zero-sequence solution. -/
def counterexamplePath3Problem : BalancedAnalysisProblem (Fin 3) where
  network := {
    graph := path3Graph
    seriesScalar := fun _ _ ↦ 1
    shuntScalar := fun _ _ ↦ 0
    seriesScalar_symm := fun _ _ _ ↦ rfl
  }
  device
    | 0 => .voltageY 0 0
    | 1 => .impedanceY (-1) 0
    | 2 => .impedanceDelta 1 0

/-- Decidability of adjacency in `counterexamplePath3Problem`. -/
instance instDecidableRelCounterexamplePath3 :
    DecidableRel counterexamplePath3Problem.network.graph.Adj :=
  inferInstanceAs (DecidableRel path3Graph.Adj)

/-- Standing-assumption-compliant counterexample showing that invertibility of `A_{22}` and
`A_{22}'` together with C1 and C2 does not force zero zero-sequence voltages when
$N_i^Y \neq \emptyset$: on `counterexamplePath3Problem`, `A_{22}` and `A_{22}'` are both
invertible, assumptions C1 and C2 hold, and the unique positive-sequence solution is `(0, 0)`,
yet `V = (0, 1, 1)` and `I = (-1, 1, 0)` satisfy the balanced three-phase problem with
`γ_2 = zeroSeqAvg V 2 = 1 ≠ 0` and `V ≠ perPhaseSolutionV ⊗ α₊`. -/
theorem lemma4_theorem2_a22_counterexample :
    IsUnit (submatA22 counterexamplePath3Problem) ∧
      IsUnit (submatA22Prime counterexamplePath3Problem) ∧
      counterexamplePath3Problem.AssumesC1 ∧
      counterexamplePath3Problem.AssumesC2 ∧
      ∃ V I : Fin 3 × Fin 3 → ℂ,
        IsBalancedThreePhaseSolution counterexamplePath3Problem V I ∧
          zeroSeqAvg V 2 = 1 ∧
          zeroSeqAvg V 2 ≠ 0 ∧
          V ≠ kronVec (perPhaseSolutionV counterexamplePath3Problem) alphaPos := by
  let prob := counterexamplePath3Problem
  have hY : ∀ j k : Fin 3, perPhaseAdmittanceMatrix prob.network j k =
      match j, k with
      | 0, 0 => 1 | 0, 1 => -1 | 0, 2 => 0
      | 1, 0 => -1 | 1, 1 => 2 | 1, 2 => -1
      | 2, 0 => 0 | 2, 1 => -1 | 2, 2 => 1 := by
    intro j k
    rw [perPhaseAdmittanceMatrix_apply, Fin.sum_univ_three]
    fin_cases j <;> fin_cases k <;>
      simp [prob, counterexamplePath3Problem, path3Graph]
    norm_num
  have hnv1 : prob.IsNonVoltageBus 1 := rfl
  have hnv2 : prob.IsNonVoltageBus 2 := rfl
  have hnv_cases : ∀ j : Fin 3, prob.IsNonVoltageBus j → j = 1 ∨ j = 2 := by
    intro j hj
    rw [BalancedAnalysisProblem.isNonVoltageBus_iff] at hj
    fin_cases j <;> simp [prob, counterexamplePath3Problem] at hj ⊢
  have hsum : ∀ f : {l : Fin 3 // prob.IsNonVoltageBus l} → ℂ,
      ∑ l : {l : Fin 3 // prob.IsNonVoltageBus l}, f l = f ⟨1, hnv1⟩ + f ⟨2, hnv2⟩ := by
    intro f
    have huniv : (Finset.univ : Finset {l : Fin 3 // prob.IsNonVoltageBus l}) =
        {⟨1, hnv1⟩, ⟨2, hnv2⟩} := by
      ext ⟨l, hl⟩
      rcases hnv_cases l hl with rfl | rfl <;> simp
    rw [huniv, Finset.sum_pair (by simp)]
  have hA22_unit : IsUnit (submatA22 prob) := by
    let invM : Matrix {j : Fin 3 // prob.IsNonVoltageBus j}
        {k : Fin 3 // prob.IsNonVoltageBus k} ℂ :=
      Matrix.of fun j k ↦
        if j.val = 1 ∧ k.val = 1 then 1
        else if j.val = 1 ∧ k.val = 2 then 1
        else if j.val = 2 ∧ k.val = 1 then 1
        else 2
    refine isUnit_iff_exists_inv.mpr ⟨invM, ?_⟩
    ext ⟨j, hj⟩ ⟨k, hk⟩
    simp only [Matrix.mul_apply, hsum, submatA22_apply, invM, Matrix.of_apply, Matrix.one_apply,
      hY]
    rcases hnv_cases j hj with rfl | rfl <;> rcases hnv_cases k hk with rfl | rfl <;>
      simp [Subtype.mk.injEq] <;> norm_num
  have hA22'_unit : IsUnit (submatA22Prime prob) := by
    let invM : Matrix {j : Fin 3 // prob.IsNonVoltageBus j}
        {k : Fin 3 // prob.IsNonVoltageBus k} ℂ :=
      Matrix.of fun j k ↦
        if j.val = 1 ∧ k.val = 1 then (4 / 3 : ℂ)
        else if j.val = 1 ∧ k.val = 2 then (1 / 3 : ℂ)
        else if j.val = 2 ∧ k.val = 1 then (1 / 3 : ℂ)
        else (1 / 3 : ℂ)
    refine isUnit_iff_exists_inv.mpr ⟨invM, ?_⟩
    ext ⟨j, hj⟩ ⟨k, hk⟩
    simp only [Matrix.mul_apply, hsum, submatA22Prime_def, Matrix.add_apply, submatA22_apply,
      Matrix.diagonal_apply, invM, Matrix.of_apply, Matrix.one_apply, hY]
    rcases hnv_cases j hj with rfl | rfl <;> rcases hnv_cases k hk with rfl | rfl <;>
      (simp only [Subtype.mk.injEq]; simp [prob, counterexamplePath3Problem]; norm_num)
  have hC1 : prob.AssumesC1 := by
    intro j hj
    fin_cases j <;> simp_all [prob, counterexamplePath3Problem]
  have hC2 : prob.AssumesC2 := by
    intro j hj
    fin_cases j <;> simp_all [prob, counterexamplePath3Problem]
  let V : Fin 3 × Fin 3 → ℂ := fun jp ↦ if jp.1 = 0 then 0 else 1
  let I : Fin 3 × Fin 3 → ℂ := fun jp ↦ if jp.1 = 0 then -1 else if jp.1 = 1 then 1 else 0
  have hsol : IsBalancedThreePhaseSolution prob V I := by
    rw [isBalancedThreePhaseSolution_iff]
    refine ⟨?_, ?_⟩
    · ext ⟨j, p⟩
      rw [kronecker_one_mulVec_apply, Fin.sum_univ_three]
      fin_cases j <;> simp [V, I, hY]
      norm_num
    · intro j
      fin_cases j
      · change (BalancedDeviceSpec.voltageY 0 0).BalancedExternalVI (busSlice V 0) (busSlice I 0)
        rw [BalancedDeviceSpec.balancedExternalVI_voltageY]
        ext p; simp [V, busSlice_apply]
      · change (BalancedDeviceSpec.impedanceY (-1) 0).BalancedExternalVI
          (busSlice V 1) (busSlice I 1)
        rw [BalancedDeviceSpec.balancedExternalVI_impedanceY]
        ext p; simp [V, I, busSlice_apply]
      · change (BalancedDeviceSpec.impedanceDelta 1 0).BalancedExternalVI
          (busSlice V 2) (busSlice I 2)
        rw [BalancedDeviceSpec.balancedExternalVI_impedanceDelta]
        have hdot : (1 / 3 : ℂ) * (onesThree ⬝ᵥ busSlice V 2) = 1 := by
          simp only [dotProduct, Fin.sum_univ_three, V, busSlice_apply, onesThree_apply]
          norm_num
        rw [hdot]
        ext p; simp [V, I, busSlice_apply, onesThree_apply]
  have hγ2 : zeroSeqAvg V 2 = 1 := by
    simp only [zeroSeqAvg_apply, dotProduct, Fin.sum_univ_three, V, busSlice_apply, onesThree_apply]
    norm_num
  have hV_ne : V ≠ kronVec (perPhaseSolutionV prob) alphaPos := by
    have h0sol : IsPerPhaseSolution prob 0 0 := by
      rw [isPerPhaseSolution_iff]
      refine ⟨by simp, ?_, ?_, ?_⟩
      · intro j hj; fin_cases j <;> simp_all [prob, counterexamplePath3Problem]
      · intro j hj; fin_cases j <;> simp_all [prob, counterexamplePath3Problem]
      · intro j hj; fin_cases j <;> simp_all [prob, counterexamplePath3Problem]
    have hv0 : perPhaseSolutionV prob = 0 :=
      ((perPhaseSolution_existsUnique prob hA22'_unit).2 0 0 h0sol).1.symm
    intro heq
    have h20 := congr_fun heq (2, 0)
    simp [V, hv0, kronVec_apply] at h20
  exact ⟨hA22_unit, hA22'_unit, hC1, hC2, V, I, hsol, hγ2, hγ2 ▸ one_ne_zero, hV_ne⟩

/-! ### 2. Counterexample for the unconstrained existential converse -/

/-- Two-bus single-line graph `0 — 1` on `Fin 2`. -/
def edge2Graph : SimpleGraph (Fin 2) where
  Adj j k := j ≠ k
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h rfl⟩

/-- Decidability of adjacency in `edge2Graph`. -/
instance instDecidableRelEdge2Graph : DecidableRel edge2Graph.Adj := fun j k ↦ by
  unfold edge2Graph
  infer_instance

/-- Balanced 2-bus problem with `0 ∈ N_v^Y` (`λ = 1, γ = 1`) and `1 ∈ N_c^Y` (`μ = 0, γ = 0`),
connected by a unit line (`η^s = 1, η^m = 0`), refuting an unconstrained existential converse
in the general per-phase characterization. -/
def counterexampleEdge2Problem : BalancedAnalysisProblem (Fin 2) where
  network := {
    graph := edge2Graph
    seriesScalar := fun _ _ ↦ 1
    shuntScalar := fun _ _ ↦ 0
    seriesScalar_symm := fun _ _ _ ↦ rfl
  }
  device
    | 0 => .voltageY 1 1
    | 1 => .currentY 0 0

/-- Decidability of adjacency in `counterexampleEdge2Problem`. -/
instance instDecidableRelCounterexampleEdge2 :
    DecidableRel counterexampleEdge2Problem.network.graph.Adj :=
  inferInstanceAs (DecidableRel edge2Graph.Adj)

/-- Standing-assumption-compliant counterexample refuting an unconstrained existential converse
for general zero-sequence offsets: on `counterexampleEdge2Problem`,
`A_{22} = A_{22}^0 = A_{22}' = [1]` are all invertible, yet
`(V, I) = (v ⊗ α₊ + 0 ⊗ 1, i ⊗ α₊ + 0 ⊗ 1)` (choosing `γ̃ = 0, β̃ = 0`) fails to satisfy
`IsBalancedThreePhaseSolution` because bus `0` has `γ_0 = 1 ≠ 0`. -/
theorem theorem3_existential_converse_counterexample :
    IsUnit (submatA22 counterexampleEdge2Problem) ∧
      IsUnit (submatA22Zero counterexampleEdge2Problem) ∧
      IsUnit (submatA22Prime counterexampleEdge2Problem) ∧
      ∃ γt βt : Fin 2 → ℂ,
        ¬IsBalancedThreePhaseSolution counterexampleEdge2Problem
          (kronVec (perPhaseSolutionV counterexampleEdge2Problem) alphaPos +
            kronVec γt onesThree)
          (kronVec (perPhaseSolutionI counterexampleEdge2Problem) alphaPos +
            kronVec βt onesThree) := by
  let prob := counterexampleEdge2Problem
  have hnv1 : ∀ j : Fin 2, prob.IsNonVoltageBus j → j = 1 := by
    intro j hj
    rw [BalancedAnalysisProblem.isNonVoltageBus_iff] at hj
    fin_cases j <;> simp [prob, counterexampleEdge2Problem] at hj ⊢
  have hA22_one : submatA22 prob = 1 := by
    ext ⟨j, hj⟩ ⟨k, hk⟩
    rcases hnv1 j hj with rfl
    rcases hnv1 k hk with rfl
    rw [submatA22_apply, perPhaseAdmittanceMatrix_apply]
    simp [prob, counterexampleEdge2Problem, edge2Graph, Fin.sum_univ_two]
  have hA220_one : submatA22Zero prob = 1 := by
    rw [submatA22Zero_eq_submatA22_of_no_impedanceY prob (fun j ↦ by
      fin_cases j <;> simp [prob, counterexampleEdge2Problem]), hA22_one]
  have hA22'_one : submatA22Prime prob = 1 := by
    ext ⟨j, hj⟩ ⟨k, hk⟩
    rcases hnv1 j hj with rfl
    rcases hnv1 k hk with rfl
    rw [submatA22Prime_def, Matrix.add_apply, hA22_one]
    simp [prob, counterexampleEdge2Problem]
  refine ⟨by rw [hA22_one]; exact isUnit_one, by rw [hA220_one]; exact isUnit_one,
    by rw [hA22'_one]; exact isUnit_one, 0, 0, ?_⟩
  intro hsol
  have h0 := hsol.2 0
  change (BalancedDeviceSpec.voltageY 1 1).BalancedExternalVI _ _ at h0
  rw [BalancedDeviceSpec.balancedExternalVI_voltageY] at h0
  have hv0 : perPhaseSolutionV counterexampleEdge2Problem 0 = 1 := by
    simpa [counterexampleEdge2Problem] using
      perPhaseSolutionV_of_isVoltageBus counterexampleEdge2Problem (j := 0)
        (by simp [counterexampleEdge2Problem])
  have hp0 := congr_fun h0 0
  simp only [busSlice_apply, Pi.add_apply, kronVec_apply, Pi.zero_apply, add_zero,
    Pi.smul_apply, smul_eq_mul, alphaPos_zero, onesThree_apply, mul_one, hv0] at hp0
  norm_num at hp0

/-! ### 3. Counterexample for the general Step 2 $Y$-internal current and power sign -/

/-- Counterexample refuting the sign `I_j^Y = -i_j α₊ + β̃_j 1` and its propagated `s_j^Y`
formula in general balanced $Y$-device recovery: for `v = 1, i = 1, γ = 0, γ̃ = 0, β̃ = 1`,
`I = α₊ + 1` has `I^Y = -I = -α₊ - 1 ≠ -α₊ + 1` and `s^Y = -1 - α₊ ≠ -1 + α₊`. -/
theorem step2_general_yCurrent_power_sign_counterexample :
    let V : Fin 3 → ℂ := (1 : ℂ) • alphaPos + (0 : ℂ) • onesThree
    let I : Fin 3 → ℂ := (1 : ℂ) • alphaPos + (1 : ℂ) • onesThree
    let internal := recoverYInternal 0 V I
    YConversionHolds 0 internal ⟨V, I, threePhasePower V I⟩ ∧
      internal.current = -((1 : ℂ) • alphaPos) - (1 : ℂ) • onesThree ∧
      internal.current ≠ -((1 : ℂ) • alphaPos) + (1 : ℂ) • onesThree ∧
      internal.power = -onesThree - alphaPos ∧
      internal.power ≠ -onesThree + alphaPos := by
  intro V I internal
  have hconv := (step2_yInternal_conversion 0 V I).2
  have ⟨_, hI, hP⟩ := step2_balanced_yInternal_general 1 1 0 0 1
  have hP' : internal.power = -onesThree - alphaPos := by
    simpa [internal, V, I] using hP
  refine ⟨hconv, hI, ?_, hP', ?_⟩
  · intro hbad
    have h0 := congr_fun (hI.symm.trans hbad) 0
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
      alphaPos_zero, onesThree_apply, mul_one] at h0
    norm_num at h0
  · intro hbad
    have h0 := congr_fun (hP'.symm.trans hbad) 0
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, alphaPos_zero, onesThree_apply] at h0
    norm_num at h0

/-! ### 4. Intended-domain joint non-vacuity witness (all six device kinds) -/

/-- Six-bus path graph `0 — 1 — 2 — 3 — 4 — 5` on `Fin 6` hosting all six device kinds. -/
def path6Graph : SimpleGraph (Fin 6) where
  Adj j k := (j.val + 1 = k.val) ∨ (k.val + 1 = j.val)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

/-- Decidability of adjacency in `path6Graph`. -/
instance instDecidableRelPath6Graph : DecidableRel path6Graph.Adj := fun j k ↦ by
  unfold path6Graph
  infer_instance

/-- Six-bus balanced network with nonzero series (`η^s = 1`) and shunt (`η^m = 1`) admittances,
hosting all six device kinds simultaneously:
- bus `0`: $N_v^Y$ (`λ = 1, γ = γ0`),
- bus `1`: $N_v^\Delta$ (`λ = 1, γ = γ1, β = 0`),
- bus `2`: $N_c^Y$ (`μ = 1, γ = γ2`),
- bus `3`: $N_c^\Delta$ (`μ = 1`),
- bus `4`: $N_i^Y$ (`ε = 1, γ = γ4`),
- bus `5`: $N_i^\Delta$ (`ε = 1, β = 0`). -/
def sixBusAllTypesProblem (γ0 γ1 γ2 γ4 : ℂ) : BalancedAnalysisProblem (Fin 6) where
  network := {
    graph := path6Graph
    seriesScalar := fun _ _ ↦ 1
    shuntScalar := fun _ _ ↦ 1
    seriesScalar_symm := fun _ _ _ ↦ rfl
  }
  device
    | 0 => .voltageY 1 γ0
    | 1 => .voltageDelta 1 γ1 0
    | 2 => .currentY 1 γ2
    | 3 => .currentDelta 1
    | 4 => .impedanceY 1 γ4
    | 5 => .impedanceDelta 1 0

/-- Decidability of adjacency in `sixBusAllTypesProblem`. -/
instance instDecidableRelSixBusAllTypes (γ0 γ1 γ2 γ4 : ℂ) :
    DecidableRel (sixBusAllTypesProblem γ0 γ1 γ2 γ4).network.graph.Adj :=
  inferInstanceAs (DecidableRel path6Graph.Adj)

/-- Helper establishing invertibility of a `4 × 4` tridiagonal matrix on the non-voltage buses of
`sixBusAllTypesProblem` via its exact determinant `d0 d1 d2 d3 - d0 d1 - d0 d3 - d2 d3 + 1`. -/
private lemma isUnit_of_tridiag4_det {γ0 γ1 γ2 γ4 : ℂ} (d0 d1 d2 d3 : ℂ)
    (M : Matrix {j : Fin 6 // (sixBusAllTypesProblem γ0 γ1 γ2 γ4).IsNonVoltageBus j}
      {k : Fin 6 // (sixBusAllTypesProblem γ0 γ1 γ2 γ4).IsNonVoltageBus k} ℂ)
    (hM : ∀ (j k : {j : Fin 6 // (sixBusAllTypesProblem γ0 γ1 γ2 γ4).IsNonVoltageBus j}),
      M j k =
        if j.val = k.val then
          if j.val = 2 then d0 else if j.val = 3 then d1 else if j.val = 4 then d2 else d3
        else if j.val.val + 1 = k.val.val ∨ k.val.val + 1 = j.val.val then -1
        else 0)
    (hdet : d0 * d1 * d2 * d3 - d0 * d1 - d0 * d3 - d2 * d3 + 1 ≠ 0) :
    IsUnit M := by
  let prob := sixBusAllTypesProblem γ0 γ1 γ2 γ4
  let e : Fin 4 ≃ {j : Fin 6 // prob.IsNonVoltageBus j} := {
    toFun := fun i ↦
      match i with
      | 0 => ⟨2, rfl⟩
      | 1 => ⟨3, rfl⟩
      | 2 => ⟨4, rfl⟩
      | 3 => ⟨5, rfl⟩
    invFun := fun ⟨j, hj⟩ ↦
      match j with
      | 2 => 0
      | 3 => 1
      | 4 => 2
      | 5 => 3
      | 0 => absurd hj (by simp [prob, sixBusAllTypesProblem,
          BalancedAnalysisProblem.isNonVoltageBus_iff])
      | 1 => absurd hj (by simp [prob, sixBusAllTypesProblem,
          BalancedAnalysisProblem.isNonVoltageBus_iff])
    left_inv := fun i ↦ by fin_cases i <;> rfl
    right_inv := fun ⟨j, hj⟩ ↦ by
      rw [BalancedAnalysisProblem.isNonVoltageBus_iff] at hj
      fin_cases j <;> simp [prob, sixBusAllTypesProblem] at hj ⊢
  }
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ← Matrix.det_reindex_self e.symm M]
  have hmat : Matrix.reindex e.symm e.symm M =
      Matrix.of ![![d0, -1, 0, 0], ![-1, d1, -1, 0], ![0, -1, d2, -1], ![0, 0, -1, d3]] := by
    ext i k
    fin_cases i <;> fin_cases k <;> simp [Matrix.reindex_apply, e, hM]
  rw [hmat]
  have hcalc : (Matrix.of ![![d0, -1, 0, 0], ![-1, d1, -1, 0], ![0, -1, d2, -1],
      ![0, 0, -1, d3]]).det =
      d0 * d1 * d2 * d3 - d0 * d1 - d0 * d3 - d2 * d3 + 1 := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp [Matrix.submatrix_apply, Matrix.of_apply, Fin.succAbove, Matrix.det_fin_three,
      Fin.lt_def]
    ring
  rw [hcalc]
  exact hdet

/-- Joint intended-domain non-vacuity witness: on `sixBusAllTypesProblem`, all six device types
coexist on a connected network with nonzero series and shunt admittances; `A_{22}`, `A_{22}^0`,
and `A_{22}'` are all invertible; the C1–C2 instance (`γ = 0`) satisfies every hypothesis of the
repaired C1–C2 per-phase equivalence and exhibits a unique balanced positive-sequence solution;
and the nonzero-`γ` instance (`γ0 = 1`) satisfies every hypothesis of the general per-phase
equivalence with a genuinely nonzero zero-sequence component. -/
theorem nonvacuity_sixBus_allDeviceTypes :
    let prob0 := sixBusAllTypesProblem 0 0 0 0
    let prob1 := sixBusAllTypesProblem 1 0 0 0
    (∀ k : BusKind, ∃ j : Fin 6, (prob0.device j).kind = k) ∧
      IsUnit (submatA22 prob0) ∧
      IsUnit (submatA22Zero prob0) ∧
      IsUnit (submatA22Prime prob0) ∧
      prob0.AssumesC1 ∧
      prob0.AssumesC2 ∧
      IsBalancedThreePhaseSolution prob0
        (kronVec (perPhaseSolutionV prob0) alphaPos)
        (kronVec (perPhaseSolutionI prob0) alphaPos) ∧
      IsUnit (submatA22Zero prob1) ∧
      IsUnit (submatA22Prime prob1) ∧
      IsBalancedThreePhaseSolution prob1
        (kronVec (perPhaseSolutionV prob1) alphaPos +
          kronVec (zeroSeqSolutionGamma prob1) onesThree)
        (kronVec (perPhaseSolutionI prob1) alphaPos +
          kronVec (zeroSeqSolutionBeta prob1) onesThree) ∧
      zeroSeqSolutionGamma prob1 0 = 1 := by
  intro prob0 prob1
  have hY : ∀ (γ0 γ1 γ2 γ4 : ℂ) (j k : Fin 6),
      perPhaseAdmittanceMatrix (sixBusAllTypesProblem γ0 γ1 γ2 γ4).network j k =
        if j = k then
          if j = 0 ∨ j = 5 then 2 else 4
        else if j.val + 1 = k.val ∨ k.val + 1 = j.val then -1
        else 0 := by
    intro γ0 γ1 γ2 γ4 j k
    rw [perPhaseAdmittanceMatrix_apply]
    fin_cases j <;> fin_cases k <;>
      simp [sixBusAllTypesProblem, path6Graph, Fin.sum_univ_six] <;>
      norm_num
  have hnv_cases : ∀ (γ0 γ1 γ2 γ4 : ℂ) (j : Fin 6),
      (sixBusAllTypesProblem γ0 γ1 γ2 γ4).IsNonVoltageBus j →
        j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by
    intro γ0 γ1 γ2 γ4 j hj
    rw [BalancedAnalysisProblem.isNonVoltageBus_iff] at hj
    fin_cases j <;> simp [sixBusAllTypesProblem] at hj ⊢
  have hA22_0 : IsUnit (submatA22 prob0) := by
    refine isUnit_of_tridiag4_det 4 4 4 2 (submatA22 prob0) ?_ (by norm_num)
    intro ⟨j, hj⟩ ⟨k, hk⟩
    rw [submatA22_apply, hY]
    rcases hnv_cases 0 0 0 0 j hj with rfl | rfl | rfl | rfl <;>
      rcases hnv_cases 0 0 0 0 k hk with rfl | rfl | rfl | rfl <;>
      simp
  have hA220_all : ∀ γ0 γ1 γ2 γ4 : ℂ,
      IsUnit (submatA22Zero (sixBusAllTypesProblem γ0 γ1 γ2 γ4)) := by
    intro γ0 γ1 γ2 γ4
    refine isUnit_of_tridiag4_det 4 4 5 2
      (submatA22Zero (sixBusAllTypesProblem γ0 γ1 γ2 γ4)) ?_ (by norm_num)
    intro ⟨j, hj⟩ ⟨k, hk⟩
    rw [submatA22Zero_def, Matrix.add_apply, submatA22_apply, Matrix.diagonal_apply, hY]
    simp only [Subtype.mk.injEq]
    rcases hnv_cases γ0 γ1 γ2 γ4 j hj with rfl | rfl | rfl | rfl <;>
      rcases hnv_cases γ0 γ1 γ2 γ4 k hk with rfl | rfl | rfl | rfl <;>
      simp [sixBusAllTypesProblem]
    norm_num
  have hA22'_all : ∀ γ0 γ1 γ2 γ4 : ℂ,
      IsUnit (submatA22Prime (sixBusAllTypesProblem γ0 γ1 γ2 γ4)) := by
    intro γ0 γ1 γ2 γ4
    refine isUnit_of_tridiag4_det 4 4 5 5
      (submatA22Prime (sixBusAllTypesProblem γ0 γ1 γ2 γ4)) ?_ (by norm_num)
    intro ⟨j, hj⟩ ⟨k, hk⟩
    rw [submatA22Prime_def, Matrix.add_apply, submatA22_apply, Matrix.diagonal_apply, hY]
    simp only [Subtype.mk.injEq]
    rcases hnv_cases γ0 γ1 γ2 γ4 j hj with rfl | rfl | rfl | rfl <;>
      rcases hnv_cases γ0 γ1 γ2 γ4 k hk with rfl | rfl | rfl | rfl <;>
      simp [sixBusAllTypesProblem] <;> norm_num
  have hA220_0 : IsUnit (submatA22Zero prob0) := hA220_all 0 0 0 0
  have hA22'_0 : IsUnit (submatA22Prime prob0) := hA22'_all 0 0 0 0
  have hA220_1 : IsUnit (submatA22Zero prob1) := hA220_all 1 0 0 0
  have hA22'_1 : IsUnit (submatA22Prime prob1) := hA22'_all 1 0 0 0
  have hC1 : prob0.AssumesC1 := by
    intro j hj
    fin_cases j <;> simp [prob0, sixBusAllTypesProblem] at hj ⊢
  have hC2 : prob0.AssumesC2 := by
    intro j hj
    fin_cases j <;> simp [prob0, sixBusAllTypesProblem] at hj ⊢
  have hall : ∀ k : BusKind, ∃ j : Fin 6, (prob0.device j).kind = k := by
    intro k
    cases k with
    | voltageY => exact ⟨0, rfl⟩
    | voltageDelta => exact ⟨1, rfl⟩
    | currentY => exact ⟨2, rfl⟩
    | currentDelta => exact ⟨3, rfl⟩
    | impedanceY => exact ⟨4, rfl⟩
    | impedanceDelta => exact ⟨5, rfl⟩
  have hsol0 :=
    (theorem2_perPhaseAnalysis_repaired prob0 hA220_0 hA22'_0 hC1 hC2 _ _).mpr ⟨rfl, rfl⟩
  have hsol1 := (theorem3_perPhaseAnalysis_repaired prob1 hA220_1 hA22'_1 _ _).mpr ⟨rfl, rfl⟩
  have hγ10 : zeroSeqSolutionGamma prob1 0 = 1 := by
    simpa [prob1, sixBusAllTypesProblem] using
      zeroSeqSolutionGamma_of_isVoltageBus prob1 (j := 0) (by simp [prob1, sixBusAllTypesProblem])
  exact ⟨hall, hA22_0, hA220_0, hA22'_0, hC1, hC2, hsol0, hA220_1, hA22'_1, hsol1, hγ10⟩

end Papers.arxiv_2207_12519
