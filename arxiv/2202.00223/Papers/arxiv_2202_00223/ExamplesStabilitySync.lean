module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pouria Ramazi, Mohammad Hossein Roohi,
   "Characterizing Oscillations in Heterogeneous Populations of Coordinators and
   Anticoordinators", arXiv:2202.00223, https://arxiv.org/abs/2202.00223. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_00223.ExamplesInvariantSets
public import Papers.arxiv_2202_00223.PayoffBridge

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Stability and Synchronous Dynamics on the 42-Agent Population (Sections 7 and 8)

This module formalizes Sections 7 and 8
(, on `examplePop`) of Pouria Ramazi and Mohammad Hossein Roohi
(`arXiv:2202.00223v1`, `arXiv:2202.00223`) under standard Lean axioms, together with the general
minimal positively invariant subset existence theorem (`main.tex` line 1347) and a concrete
payoff-matrix witness for the out-of-range $\mathtt{B}$-dominant reduction (`main.tex` lines
244–245).

## Main declarations

* `exists_isMinimalPosInvariant_subset`, `exists_minimal_subset_ISet_1_1`: every nonempty
  positively invariant set `O : Set (State P)` contains a minimal positively invariant subset.
* `exists_payoffMatrix_sigma_zero_no_in_range_temper`: explicit payoff matrix with `sigma = 0` and
  `0 < gamma` realizing an unconditional $\mathtt{B}$-playing agent outside `[0, n - 1]`.
* `sec7PerturbedState0`, `sec7PerturbedState1`, `sec7NeighborState`,
  `not_isStable_examplePop_1_5_3_1`, `sec7NeighborState_LSet_vA`: Section 7 instability witness and
  `cor_stability` check on $\mathcal{I}_{1,5,3,1}$.
* `examplePop_0_2_5_3_numA_range`, `tab2_LSet_and_vA`, `tab2_RSet_and_wB`,
  `sec7Tab2Perturbed0`, `sec7Tab2Perturbed1`, `not_isStable_examplePop_0_2_5_3`: Section 7
  exact evaluations and instability refutation for $\mathcal{I}_{0,2,5,3}$.
* `isStable_examplePop_0_1_6_5`, `isStable_singleton_exampleEquil`: Section 7 stability proof
  for `{exampleEquil}`.
* `exampleSyncF`, `syncModAntiCount_examplePop`, `syncModCoordCount_examplePop`,
  `syncModNextA_examplePop`, `syncModNextA_examplePop_fixed_iff`,
  `isSyncModEquilibrium_examplePop_iff`, `syncModNextA_examplePop_cycles`,
  `syncModTrajA_examplePop_basins`: exact fixed point, 2-cycles, and attraction basins of the
  modified synchronous dynamics $A(t + 1) = F(A(t))$ on `examplePop`.
* `sec8BetaC1_0`–`sec8BetaC1_2`, `sec8BetaC2_0`, `syncStep_examplePop_cycles`,
  `sec8BetaSpurious0`, `sec8BetaSpurious1`, `examplePop_syncEquilibria_vs_async`: 3-cycles and
  synchronous vs. asynchronous equilibria under `syncStep examplePop`.

## Source correspondence

* Section 2 (`main.tex` lines 244–245): `exists_payoffMatrix_sigma_zero_no_in_range_temper`.
* Section 5 (`main.tex` line 1347): `exists_isMinimalPosInvariant_subset`.
* Section 7 (, `main.tex` lines 2258–2292):
  `not_isStable_examplePop_1_5_3_1`, `not_isStable_examplePop_0_2_5_3`,
  `isStable_examplePop_0_1_6_5`.
* Section 8 (, `main.tex` lines 2345–2370):
  `syncModNextA_examplePop`, `syncModTrajA_examplePop_basins`, `syncStep_examplePop_cycles`,
  `examplePop_syncEquilibria_vs_async`.

## Formalization Notes

* Section 7 (`main.tex` lines 2280–2288): contrary to the paper's claim that
  $\mathcal{I}_{0,2,5,3}$ is stable, `tab2State2` has $A(\mathbf{z}^3) = 19 > \tau_1 = 18$ with
  $z^3_1 = 3 > 0$, giving `wBUniform = wB = 1` (not `2`) and $1 \in \mathcal{R}(\mathbf{z}^3)
  \cap [1, 2)$; moreover $1 \in \mathcal{R}(\mathbf{z}^4)$, and `sec7Tab2Perturbed0` $\to$
  `sec7Tab2Perturbed1` moves from distance `1` to distance `2` (`not_isStable_examplePop_0_2_5_3`).
  At line 2259, the prose refers to a type-4 $\mathtt{A}$-playing (actually $\mathtt{B}$-playing)
  anticoordinator; at line 2261, $\mathbf{z} = \mathbf{x}(0) \notin \mathcal{I}_{1,5,3,1}$
  whereas `cor_stability` witnesses use the adjacent in-set state `sec7NeighborState`.
* Section 8 (`main.tex` lines 2317 and 2360): `examplePop` itself exhibits two synchronous
  fixed points `sec8BetaSpurious0` ($A = 10$) and `sec8BetaSpurious1` ($A = 14$) that are not
  asynchronous equilibria (`examplePop_syncEquilibria_vs_async`), and `A = 0` also converges to
  $\mathcal{C}_1 = \{9, 10\}$ via $F(0) = 11$ (`syncModTrajA_examplePop_basins`).
-/

public section

namespace Papers.arxiv_2202_00223

/-! ### Minimal Positively Invariant Subsets and Payoff-Reduction Boundary Witness -/

/-- Every nonempty positively invariant set `O : Set (State P)` in a finite population contains a
minimal positively invariant subset `M ⊆ O` (`main.tex` line 1347). -/
theorem exists_isMinimalPosInvariant_subset {P : Population} {O : Set (State P)}
    (hne : O.Nonempty) (hinv : IsPosInvariant O) :
    ∃ M ⊆ O, IsMinimalPosInvariant M := by
  classical
  let S : Finset (Finset (State P)) :=
    Finset.univ.filter fun U : Finset (State P) ↦
      U.Nonempty ∧ (U : Set (State P)) ⊆ O ∧ IsPosInvariant (U : Set (State P))
  let O_fin : Finset (State P) := Set.toFinset O
  have hO_eq : (O_fin : Set (State P)) = O := Set.coe_toFinset O
  have hO_mem : O_fin ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hO_eq.subset, hO_eq ▸ hinv⟩
    rcases hne with ⟨x, hx⟩
    exact ⟨x, (Set.mem_toFinset).mpr hx⟩
  obtain ⟨M, hMS, hMmin⟩ := Finset.exists_min_image S Finset.card ⟨O_fin, hO_mem⟩
  have hMprop := (Finset.mem_filter.mp hMS).2
  refine ⟨(M : Set (State P)), hMprop.2.1, ?_, hMprop.2.2, fun U hUM hUne hUinv ↦ ?_⟩
  · rcases hMprop.1 with ⟨x, hx⟩
    exact ⟨x, hx⟩
  · let U_fin : Finset (State P) := Set.toFinset U
    have hU_eq : (U_fin : Set (State P)) = U := Set.coe_toFinset U
    have hUS : U_fin ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_,
        (hU_eq ▸ hUM).trans hMprop.2.1, hU_eq ▸ hUinv⟩
      rcases hUne with ⟨x, hx⟩
      exact ⟨x, (Set.mem_toFinset).mpr hx⟩
    have hsub : U_fin ⊆ M := fun x hx ↦ hUM ((Set.mem_toFinset).mp hx)
    have hcard : M.card ≤ U_fin.card := hMmin U_fin hUS
    have hfin_eq : U_fin = M := Finset.eq_of_subset_of_card_le hsub hcard
    rw [← hU_eq, hfin_eq]

/-- Application to `examplePop`: the positively invariant set `ISetPsi examplePop 1 1` contains a
minimal positively invariant subset (`main.tex` lines 1347–1348). -/
theorem exists_minimal_subset_ISet_1_1 :
    ∃ M ⊆ ISetPsi examplePop 1 1, IsMinimalPosInvariant M :=
  exists_isMinimalPosInvariant_subset ⟨exampleInit0, ISetPsi_examplePop_1_1_card_and_traj.2.1⟩
    (th1 benchmarks_examplePop_1_1.2.2.1)

/-- Concrete `PayoffMatrix` witness with `sigma = 0` and `0 < gamma` (`a = b = 0`, `c = d = 1`)
where the best response is identically `.B` on `{0, ..., n - 1}`, hence cannot be realized by any
in-range temper `tau ∈ [0, n - 1]` (`main.tex` lines 244–245). -/
theorem exists_payoffMatrix_sigma_zero_no_in_range_temper :
    ∃ (M : PayoffMatrix) (n : ℕ), 2 ≤ n ∧ M.sigma = 0 ∧ 0 < M.gamma ∧
      (∀ k ≤ n - 1, M.bestResponse n k = .B) ∧
      ∀ tau ∈ Set.Icc (0 : ℝ) ((n : ℝ) - 1),
        (∃ k ≤ n - 1, M.bestResponse n k ≠ coordRule tau k) ∧
        (∃ k ≤ n - 1, M.bestResponse n k ≠ antiRule tau k) := by
  let M : PayoffMatrix := { a := 0, b := 0, c := 1, d := 1 }
  have hσ : M.sigma = 0 := by
    change M.a - M.c + M.d - M.b = 0
    norm_num [M]
  have hγ : 0 < M.gamma := by
    change 0 < M.d - M.b
    norm_num [M]
  refine ⟨M, 2, le_rfl, hσ, hγ, fun k hk ↦ ?_, fun tau htau ↦ ?_⟩
  · have h :=
      (PayoffMatrix.not_payoffB_le_payoffA_of_sigma_zero_of_gamma_pos le_rfl hσ hγ hk).1
    exact (M.bestResponse_eq_B_iff 2 k).mpr (lt_of_not_ge h)
  · have hno := no_in_range_temper_always_B (n := 2) le_rfl htau
    have hB1 : M.bestResponse 2 1 = .B :=
      (M.bestResponse_eq_B_iff 2 1).mpr
        (lt_of_not_ge (PayoffMatrix.not_payoffB_le_payoffA_of_sigma_zero_of_gamma_pos
          (n := 2) (numOtherA := 1) le_rfl hσ hγ (by decide)).1)
    have hB0 : M.bestResponse 2 0 = .B :=
      (M.bestResponse_eq_B_iff 2 0).mpr
        (lt_of_not_ge (PayoffMatrix.not_payoffB_le_payoffA_of_sigma_zero_of_gamma_pos
          (n := 2) (numOtherA := 0) le_rfl hσ hγ (by decide)).1)
    refine ⟨⟨1, by decide, fun heq ↦ ?_⟩, ⟨0, by decide, fun heq ↦ ?_⟩⟩
    · rw [hB1, hno.1] at heq; cases heq
    · rw [hB0, hno.2.1] at heq; cases heq

/-! ### Section 7: Stability Analysis on `examplePop` -/

section Section7Helpers

private lemma exAnti_eq' (i : Fin examplePop.b) :
    i = ⟨0, by decide⟩ ∨ i = ⟨1, by decide⟩ ∨ i = ⟨2, by decide⟩ ∨ i = ⟨3, by decide⟩ := by
  have hb : examplePop.b = 4 := examplePop_b
  have hi : i.val < 4 := hb ▸ i.isLt
  rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3) with h | h | h | h
  · left; exact Fin.ext h
  · right; left; exact Fin.ext h
  · right; right; left; exact Fin.ext h
  · right; right; right; exact Fin.ext h

private lemma exCoord_eq' (j : Fin examplePop.b') :
    j = ⟨0, by decide⟩ ∨ j = ⟨1, by decide⟩ ∨ j = ⟨2, by decide⟩ ∨
      j = ⟨3, by decide⟩ ∨ j = ⟨4, by decide⟩ := by
  have hb' : examplePop.b' = 5 := examplePop_b'
  have hj : j.val < 5 := hb' ▸ j.isLt
  rcases (by omega : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4) with
    h | h | h | h | h
  · left; exact Fin.ext h
  · right; left; exact Fin.ext h
  · right; right; left; exact Fin.ext h
  · right; right; right; left; exact Fin.ext h
  · right; right; right; right; exact Fin.ext h

private lemma examplePop_tauAnti_0 : examplePop.tauAnti ⟨0, by decide⟩ = 18 := by
  simpa using examplePop_tauAnti_vals.1

private lemma examplePop_tauAnti_3 : examplePop.tauAnti ⟨3, by decide⟩ = 7 := by
  simpa using examplePop_tauAnti_vals.2.2.2

private lemma sumXAntiIcc_44_eq (x : State examplePop) :
    sumXAntiIcc x 4 4 = x.xAnti ⟨3, by decide⟩ := by
  change ∑ i ∈ Finset.univ.filter
    (fun i : Fin examplePop.b ↦ 4 ≤ i.val + 1 ∧ i.val + 1 ≤ 4), x.xAnti i = _
  have hflt : Finset.univ.filter
      (fun i : Fin examplePop.b ↦ 4 ≤ i.val + 1 ∧ i.val + 1 ≤ 4) = {⟨3, by decide⟩} := by
    ext i; rcases exAnti_eq' i with rfl | rfl | rfl | rfl <;> decide
  rw [hflt, Finset.sum_singleton]

private lemma sumXAntiIcc_11_eq (x : State examplePop) :
    sumXAntiIcc x 1 1 = x.xAnti ⟨0, by decide⟩ := by
  change ∑ i ∈ Finset.univ.filter
    (fun i : Fin examplePop.b ↦ 1 ≤ i.val + 1 ∧ i.val + 1 ≤ 1), x.xAnti i = _
  have hflt : Finset.univ.filter
      (fun i : Fin examplePop.b ↦ 1 ≤ i.val + 1 ∧ i.val + 1 ≤ 1) = {⟨0, by decide⟩} := by
    ext i; rcases exAnti_eq' i with rfl | rfl | rfl | rfl <;> decide
  rw [hflt, Finset.sum_singleton]

private lemma l1Dist_expand_examplePop (x y : State examplePop) :
    l1Dist x y =
      Int.natAbs ((x.xAnti ⟨0, by decide⟩ : ℤ) - y.xAnti ⟨0, by decide⟩) +
      Int.natAbs ((x.xAnti ⟨1, by decide⟩ : ℤ) - y.xAnti ⟨1, by decide⟩) +
      Int.natAbs ((x.xAnti ⟨2, by decide⟩ : ℤ) - y.xAnti ⟨2, by decide⟩) +
      Int.natAbs ((x.xAnti ⟨3, by decide⟩ : ℤ) - y.xAnti ⟨3, by decide⟩) +
      Int.natAbs ((x.xCoord ⟨0, by decide⟩ : ℤ) - y.xCoord ⟨0, by decide⟩) +
      Int.natAbs ((x.xCoord ⟨1, by decide⟩ : ℤ) - y.xCoord ⟨1, by decide⟩) +
      Int.natAbs ((x.xCoord ⟨2, by decide⟩ : ℤ) - y.xCoord ⟨2, by decide⟩) +
      Int.natAbs ((x.xCoord ⟨3, by decide⟩ : ℤ) - y.xCoord ⟨3, by decide⟩) +
      Int.natAbs ((x.xCoord ⟨4, by decide⟩ : ℤ) - y.xCoord ⟨4, by decide⟩) := by
  rw [l1Dist_def]
  have hb : examplePop.b = 4 := examplePop_b
  have hb' : examplePop.b' = 5 := examplePop_b'
  have huA : (Finset.univ : Finset (Fin examplePop.b)) =
      {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by
    ext i; rcases exAnti_eq' i with rfl | rfl | rfl | rfl <;> decide
  have huC : (Finset.univ : Finset (Fin examplePop.b')) =
      {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩} := by
    ext j; rcases exCoord_eq' j with rfl | rfl | rfl | rfl | rfl <;> decide
  rw [huA, huC]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  omega

end Section7Helpers

/-- Perturbed initial state `(3, 0, 0, 1 | 0, 0, 0, 0, 3)` (in 1-based coordinator display order)
adjacent to $\mathcal{I}_{1,5,3,1}$ (`main.tex` line 2259). -/
@[expose] def sec7PerturbedState0 : State examplePop :=
  mkExampleState 3 0 0 1 3 0 0 0 0

/-- Next state `(3, 0, 0, 2 | 0, 0, 0, 0, 3)` after activating a type-4 $\mathtt{B}$-playing
anticoordinator (`main.tex` line 2259). -/
@[expose] def sec7PerturbedState1 : State examplePop :=
  mkExampleState 3 0 0 2 3 0 0 0 0

/-- In-set neighbor `(4, 0, 0, 1 | 0, 0, 0, 0, 3)` in $\mathcal{I}_{1,5,3,1}$ at distance `1` from
`sec7PerturbedState0`. -/
@[expose] def sec7NeighborState : State examplePop :=
  mkExampleState 4 0 0 1 3 0 0 0 0

theorem sec7NeighborState_mem : sec7NeighborState ∈ ISet examplePop 1 5 3 1 := by
  have heq : ISet examplePop 1 5 3 1 = ISetPsi examplePop 1 1 := by
    have hb := benchmarks_examplePop_1_1
    rw [ISetPsi_def, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.2.2]
  rw [heq, ISetPsi_examplePop_1_1_eq, Set.mem_ofPred_eq]
  refine ⟨⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩, by decide, by decide⟩
  · rcases exAnti_eq' i with rfl | rfl | rfl | rfl <;> first | rfl | (simp at hi)
  · rcases exAnti_eq' i with rfl | rfl | rfl | rfl <;> simp at hi
  · rcases exCoord_eq' j with rfl | rfl | rfl | rfl | rfl <;> first | rfl | (simp at hj)
  · rcases exCoord_eq' j with rfl | rfl | rfl | rfl | rfl <;> first | rfl | (simp at hj)

theorem sec7PerturbedState0_not_mem : sec7PerturbedState0 ∉ ISet examplePop 1 5 3 1 := by
  intro hmem
  have h0 := hmem.1.1 ⟨0, by decide⟩ (by decide)
  change (3 : ℕ) = 4 at h0
  omega

theorem sec7PerturbedState0_dist :
    distToSet sec7PerturbedState0 (ISet examplePop 1 5 3 1) = 1 := by
  rw [distToSet_eq_one_iff]
  refine ⟨sec7PerturbedState0_not_mem, sec7NeighborState, sec7NeighborState_mem, ?_⟩
  rw [l1Dist_expand_examplePop]
  decide

theorem isStep_sec7PerturbedState0_sec7PerturbedState1 :
    IsStep sec7PerturbedState0 sec7PerturbedState1 := by
  let i3 : Fin examplePop.b := ⟨3, by decide⟩
  have hvalid : sec7PerturbedState0.xAnti i3 < examplePop.nAnti i3 := by decide
  refine ⟨⟨.anti i3, .B⟩, hvalid, ?_⟩
  have hnum : sec7PerturbedState0.numA = 7 := by decide
  have hA : Activation.nextStrategy sec7PerturbedState0 ⟨.anti i3, .B⟩ = .A := by
    rw [Activation.nextStrategy_anti_B_iff, hnum, examplePop_tauAnti_3]
    norm_num
  change (if Activation.nextStrategy sec7PerturbedState0 ⟨.anti i3, .B⟩ = .A
    then sec7PerturbedState0.addAnti i3 hvalid else sec7PerturbedState0) = sec7PerturbedState1
  simp only [hA, ↓reduceIte]
  ext k
  · rcases exAnti_eq' k with rfl | rfl | rfl | rfl <;> rfl
  · rfl

theorem sec7PerturbedState1_dist :
    distToSet sec7PerturbedState1 (ISet examplePop 1 5 3 1) = 2 := by
  have hle : distToSet sec7PerturbedState1 (ISet examplePop 1 5 3 1) ≤ 2 := by
    have hd : l1Dist sec7PerturbedState1 sec7NeighborState = 2 := by
      rw [l1Dist_expand_examplePop]; decide
    exact (distToSet_le_of_mem sec7NeighborState_mem).trans (by rw [hd]; exact le_rfl)
  have hge : 2 ≤ distToSet sec7PerturbedState1 (ISet examplePop 1 5 3 1) := by
    rw [two_le_distToSet_iff]
    intro y hy
    have heq : ISet examplePop 1 5 3 1 = ISetPsi examplePop 1 1 := by
      have hb := benchmarks_examplePop_1_1
      rw [ISetPsi_def, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.2.2]
    rw [heq, ISetPsi_examplePop_1_1_eq, Set.mem_ofPred_eq] at hy
    have hy0 : y.xAnti ⟨0, by decide⟩ = 4 :=
      (hy.1.1 ⟨0, by decide⟩ (by decide)).trans examplePop_nAnti_vals.1
    have hy3 : y.xAnti ⟨3, by decide⟩ ≤ 1 := hy.2.1
    rw [l1Dist_expand_examplePop]
    change Int.natAbs ((3 : ℤ) - y.xAnti ⟨0, by decide⟩) + _ + _ +
      Int.natAbs ((2 : ℤ) - y.xAnti ⟨3, by decide⟩) + _ + _ + _ + _ + _ ≥ 2
    rw [hy0]
    omega
  exact le_antisymm hle hge

/-- Instability of $\mathcal{I}_{1,5,3,1}$ on `examplePop` (`main.tex` line 2260). -/
theorem not_isStable_examplePop_1_5_3_1 : ¬ IsStable (ISet examplePop 1 5 3 1) := by
  have hinv : IsPosInvariant (ISet examplePop 1 5 3 1) := by
    have hb := benchmarks_examplePop_1_1
    have heq : ISet examplePop 1 5 3 1 = ISetPsi examplePop 1 1 := by
      rw [ISetPsi_def, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.2.2]
    rw [heq]
    exact th1 hb.2.2.1
  rw [lem_stabilityDefinition hinv]
  intro hstab
  have h1 := hstab sec7PerturbedState0_dist isStep_sec7PerturbedState0_sec7PerturbedState1
  rw [sec7PerturbedState1_dist] at h1
  exact absurd h1 (by decide)

/-- Witness for `cor_stability` refuting stability of $\mathcal{I}_{1,5,3,1}$ at `sec7NeighborState`
(`LSet = {4}` and `vA = vAUniform = 4`, so `4 ∈ LSet ∩ Ioc 1 4`; `main.tex` line 2261). -/
theorem sec7NeighborState_LSet_vA :
    LSet examplePop 1 5 1 sec7NeighborState = {4} ∧
      vAUniform examplePop 1 5 sec7NeighborState = 4 ∧
      vA examplePop 1 5 sec7NeighborState = 4 := by
  have hL : LSet examplePop 1 5 1 sec7NeighborState = {4} := by
    ext i
    rw [mem_LSet_iff, Finset.mem_singleton]
    have hf2 : ⌊examplePop.tauAntiExt 2⌋ = 9 := examplePop_floor_tauAntiExt.2.2.1
    have hf3 : ⌊examplePop.tauAntiExt 3⌋ = 8 := examplePop_floor_tauAntiExt.2.2.2.1
    have hf4 : ⌊examplePop.tauAntiExt 4⌋ = 7 := examplePop_floor_tauAntiExt.2.2.2.2.1
    have hc1 : examplePop.sumNCoordLt 1 = 3 := by decide
    have ha1 : examplePop.sumNAntiLt 1 = 4 := by decide
    have h44 : sumXAntiIcc sec7NeighborState 4 4 = 1 := by
      rw [sumXAntiIcc_44_eq]; rfl
    constructor
    · rintro ⟨hi1, hi2, heq⟩
      rcases (by omega : i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl
      · have hsum : sumXAntiIcc sec7NeighborState 2 4 = 1 := by
          change ∑ k ∈ Finset.univ.filter
            (fun k : Fin examplePop.b ↦ 2 ≤ k.val + 1 ∧ k.val + 1 ≤ 4),
              sec7NeighborState.xAnti k = 1
          decide
        rw [hc1, ha1, hsum, hf2] at heq; omega
      · have hsum : sumXAntiIcc sec7NeighborState 3 4 = 1 := by
          change ∑ k ∈ Finset.univ.filter
            (fun k : Fin examplePop.b ↦ 3 ≤ k.val + 1 ∧ k.val + 1 ≤ 4),
              sec7NeighborState.xAnti k = 1
          decide
        rw [hc1, ha1, hsum, hf3] at heq; omega
      · rfl
    · rintro rfl
      rw [hc1, ha1, h44, hf4]
      exact ⟨by decide, by decide, by omega⟩
  have hnum : sec7NeighborState.numA = 8 := by decide
  have hvU : vAUniform examplePop 1 5 sec7NeighborState = 4 := by
    have hlt := vAUniform_lt (P := examplePop) (p := 1) (q := 5) (by decide) sec7NeighborState
    have hge : 4 ≤ vAUniform examplePop 1 5 sec7NeighborState :=
      le_vAUniform_of_mem (by decide) (by decide) (by decide) (by decide)
        (by rw [hnum, examplePop_tauAnti_3]; norm_num)
    omega
  have hzW : 0 < zW examplePop 1 5 sec7NeighborState := by decide
  exact ⟨hL, hvU, (vA_eq_vAUniform_of_pos hzW).trans hvU⟩

/-- Total $\mathtt{A}$-player range across $\mathcal{I}_{0,2,5,3}$ (`main.tex` lines 2274–2276):
all states lie in `[18, 20] ⊆ [16, 23]`. -/
theorem examplePop_0_2_5_3_numA_range :
    max ⌊examplePop.tauAntiExt 2⌋ ⌈examplePop.tauCoordExt 3⌉ + 2 = 16 ∧
      min ⌊examplePop.tauAntiExt 0⌋ (⌈examplePop.tauCoordExt 5⌉ - 2) = 23 ∧
      ∀ z ∈ ISet examplePop 0 2 5 3, 18 ≤ z.numA ∧ z.numA ≤ 20 := by
  have hset : ISet examplePop 0 2 5 3 = {tab2State0, tab2State1, tab2State2, tab2State3} := by
    have hb := benchmarks_examplePop_0_3
    rw [← hb.2.2.2.2.2.2.2, ISetPsi_def, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.2.2.1]
  rcases examplePop_floor_tauAntiExt with ⟨hA0, _, hA2, _⟩
  rcases examplePop_ceil_tauCoordExt with ⟨_, _, _, hC3, _, hC5, _⟩
  refine ⟨by rw [hA2, hC3]; norm_num, by rw [hA0, hC5]; norm_num, fun z hz ↦ ?_⟩
  rw [hset] at hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl | rfl <;>
    [rw [tab2State_numA.1]; rw [tab2State_numA.2.1];
      rw [tab2State_numA.2.2.1]; rw [tab2State_numA.2.2.2]] <;> omega

/-- Exact `LSet` and `vA` values on all four states of $\mathcal{I}_{0,2,5,3}$
(`main.tex` lines 2277–2280). -/
theorem tab2_LSet_and_vA :
    LSet examplePop 0 2 3 tab2State0 = {1} ∧
      LSet examplePop 0 2 3 tab2State1 = {1} ∧
      LSet examplePop 0 2 3 tab2State2 = ∅ ∧
      LSet examplePop 0 2 3 tab2State3 = ∅ ∧
      vAUniform examplePop 0 2 tab2State0 = 0 ∧
      vA examplePop 0 2 tab2State0 = 0 ∧
      vAUniform examplePop 0 2 tab2State1 = 0 ∧
      vA examplePop 0 2 tab2State1 = 0 := by
  have hc3 : examplePop.sumNCoordLt 3 = 15 := by decide
  have ha0 : examplePop.sumNAntiLt 0 = 0 := by decide
  have hf1 : ⌊examplePop.tauAntiExt 1⌋ = 18 := examplePop_floor_tauAntiExt.2.1
  have hL_iff : ∀ z : State examplePop,
      LSet examplePop 0 2 3 z = if z.xAnti ⟨0, by decide⟩ = 4 then {1} else ∅ := fun z ↦ by
    have hs11 := sumXAntiIcc_11_eq z
    split_ifs with h4
    · ext i; rw [mem_LSet_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨hi1, hi2, _⟩; omega
      · rintro rfl; rw [hc3, ha0, hs11, h4, hf1]; exact ⟨le_rfl, by decide, rfl⟩
    · rw [Finset.eq_empty_iff_forall_notMem]
      intro i hi
      rw [mem_LSet_iff] at hi
      have hi1 : i = 1 := by omega
      subst hi1
      rw [hc3, ha0, hs11, hf1] at hi
      have := z.hxAnti ⟨0, by decide⟩
      rw [examplePop_nAnti_vals.1] at this
      omega
  have hv0 : ∀ z : State examplePop, z.xAnti ⟨0, by decide⟩ = 4 →
      vAUniform examplePop 0 2 z = 0 := fun z hz4 ↦ by
    by_contra hne
    have hgt : 0 < vAUniform examplePop 0 2 z := Nat.pos_of_ne_zero hne
    obtain ⟨hlt, hvb, hlt_n, _⟩ := vAUniform_mem hgt
    have hv1 : vAUniform examplePop 0 2 z = 1 := by
      have := (vAUniform_mem hgt).1
      have hge := (vAUniform_mem hgt)
      have hb := vAUniform_lt (P := examplePop) (p := 0) (q := 2) (by decide) z
      omega
    simp only [hv1, Nat.sub_self, hz4, examplePop_nAnti_vals.1] at hlt_n
    omega
  have hvU0 : vAUniform examplePop 0 2 tab2State0 = 0 := hv0 tab2State0 rfl
  have hvU1 : vAUniform examplePop 0 2 tab2State1 = 0 := hv0 tab2State1 rfl
  have hv_le0 := vA_le_vAUniform examplePop 0 2 tab2State0
  have hv_le1 := vA_le_vAUniform examplePop 0 2 tab2State1
  refine ⟨by rw [hL_iff]; rfl, by rw [hL_iff]; rfl, by rw [hL_iff]; decide,
    by rw [hL_iff]; decide, hvU0, by omega, hvU1, by omega⟩

/-- Section 7 erratum (`main.tex` lines 2280–2287): on $\mathcal{I}_{0,2,5,3}$, BOTH
`tab2State2` (`z^3`, `A = 19 > τ_1 = 18`) and `tab2State3` (`A = 18`) have `RSet = {1}`, and at
`tab2State2` we have `wBUniform = wB = 1` (not `2`), so `1 ∈ RSet ∩ [wB, 2)`. -/
theorem tab2_RSet_and_wB :
    RSet examplePop 0 2 5 tab2State0 = ∅ ∧
      RSet examplePop 0 2 5 tab2State1 = ∅ ∧
      RSet examplePop 0 2 5 tab2State2 = {1} ∧
      RSet examplePop 0 2 5 tab2State3 = {1} ∧
      wBUniform examplePop 0 2 tab2State2 = 1 ∧
      wB examplePop 0 2 tab2State2 = 1 ∧
      wBUniform examplePop 0 2 tab2State3 = 2 ∧
      wB examplePop 0 2 tab2State3 = 2 := by
  have hc4 : examplePop.sumNCoordLt 4 = 16 := by decide
  have ha0 : examplePop.sumNAntiLt 0 = 0 := by decide
  have hn21 : examplePop.sumNAntiIcc 2 1 = 0 := by decide
  have hf1 : ⌊examplePop.tauAntiExt 1⌋ = 18 := examplePop_floor_tauAntiExt.2.1
  have hR_iff : ∀ z : State examplePop,
      RSet examplePop 0 2 5 z = if z.xAnti ⟨0, by decide⟩ = 3 then {1} else ∅ := fun z ↦ by
    have hs11 := sumXAntiIcc_11_eq z
    split_ifs with h3
    · ext i; rw [mem_RSet_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨hi1, hi2, _⟩; omega
      · rintro rfl; rw [hc4, ha0, hs11, hn21, h3, hf1]; exact ⟨le_rfl, by decide, rfl⟩
    · rw [Finset.eq_empty_iff_forall_notMem]
      intro i hi
      rw [mem_RSet_iff] at hi
      have hi1 : i = 1 := by omega
      subst hi1
      rw [hc4, ha0, hs11, hn21, hf1] at hi
      omega
  have hwU2 : wBUniform examplePop 0 2 tab2State2 = 1 := by
    have hgt := wBUniform_gt (P := examplePop) (p := 0) (q := 2) (by decide) tab2State2
    have hle : wBUniform examplePop 0 2 tab2State2 ≤ 1 :=
      wBUniform_le_of_mem (by decide) (by decide) (by decide) (by decide)
        (by rw [tab2State_numA.2.2.1, examplePop_tauAnti_0]; norm_num)
    omega
  have hzW2 : zW examplePop 0 2 tab2State2 < nW examplePop 0 2 := by decide
  have hw2 : wB examplePop 0 2 tab2State2 = 1 :=
    (wB_eq_wBUniform_of_lt hzW2).trans hwU2
  have hwU3 : wBUniform examplePop 0 2 tab2State3 = 2 := by
    by_contra hne
    have hlt : wBUniform examplePop 0 2 tab2State3 < 2 :=
      lt_of_le_of_ne (wBUniform_le examplePop 0 2 tab2State3) hne
    have hgt := wBUniform_gt (P := examplePop) (p := 0) (q := 2) (by decide) tab2State3
    have hw1 : wBUniform examplePop 0 2 tab2State3 = 1 := by omega
    obtain ⟨_, hvb, _, htau⟩ := wBUniform_mem hlt
    have hidx : (⟨wBUniform examplePop 0 2 tab2State3 - 1, hvb⟩ : Fin examplePop.b) =
        ⟨0, by decide⟩ := Fin.ext (by simp [hw1])
    rw [hidx, tab2State_numA.2.2.2, examplePop_tauAnti_0] at htau
    norm_num at htau
  have hzW3 : zW examplePop 0 2 tab2State3 < nW examplePop 0 2 := by decide
  have hw3 : wB examplePop 0 2 tab2State3 = 2 :=
    (wB_eq_wBUniform_of_lt hzW3).trans hwU3
  refine ⟨by rw [hR_iff]; decide, by rw [hR_iff]; decide,
    by rw [hR_iff]; rfl, by rw [hR_iff]; rfl, hwU2, hw2, hwU3, hw3⟩

/-- Perturbed initial state `(3, 0, 0, 0 | 1, 1, 10, 2, 3)` at distance `1` from
`tab2State2 ∈ ISet examplePop 0 2 5 3` (`A = 20`). -/
@[expose] def sec7Tab2Perturbed0 : State examplePop :=
  mkExampleState 3 0 0 0 3 2 10 1 1

/-- Next state `(2, 0, 0, 0 | 1, 1, 10, 2, 3)` after activating a type-1 $\mathtt{A}$-playing
anticoordinator (`τ_1 = 18 < 19 = A - 1`), exiting `ISet examplePop 0 2 5 3` to distance `2`. -/
@[expose] def sec7Tab2Perturbed1 : State examplePop :=
  mkExampleState 2 0 0 0 3 2 10 1 1

theorem sec7Tab2Perturbed0_dist :
    distToSet sec7Tab2Perturbed0 (ISet examplePop 0 2 5 3) = 1 := by
  have hb := benchmarks_examplePop_0_3
  have hset : ISet examplePop 0 2 5 3 = {tab2State0, tab2State1, tab2State2, tab2State3} := by
    rw [← hb.2.2.2.2.2.2.2, ISetPsi_def, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.2.2.1]
  rw [hset, distToSet_eq_one_iff]
  refine ⟨?_, tab2State2, by simp, ?_⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (h | h | h | h) <;>
      have hc4 := congrArg (fun s : State examplePop ↦ s.xCoord ⟨4, by decide⟩) h <;>
      revert hc4 <;> decide
  · rw [l1Dist_expand_examplePop]; decide

theorem isStep_sec7Tab2Perturbed0_sec7Tab2Perturbed1 :
    IsStep sec7Tab2Perturbed0 sec7Tab2Perturbed1 := by
  let i0 : Fin examplePop.b := ⟨0, by decide⟩
  have hvalid : 0 < sec7Tab2Perturbed0.xAnti i0 := by decide
  refine ⟨⟨.anti i0, .A⟩, hvalid, ?_⟩
  have hnum : sec7Tab2Perturbed0.numA = 20 := by decide
  have hB : Activation.nextStrategy sec7Tab2Perturbed0 ⟨.anti i0, .A⟩ = .B := by
    rw [((lem_updateRule sec7Tab2Perturbed0).1 i0 hvalid).2, hnum, examplePop_tauAnti_0]
    norm_num
  change (if Activation.nextStrategy sec7Tab2Perturbed0 ⟨.anti i0, .A⟩ = .B
    then sec7Tab2Perturbed0.subAnti i0 hvalid else sec7Tab2Perturbed0) = sec7Tab2Perturbed1
  simp only [hB, ↓reduceIte]
  ext k
  · rcases exAnti_eq' k with rfl | rfl | rfl | rfl <;> rfl
  · rfl

theorem sec7Tab2Perturbed1_dist :
    distToSet sec7Tab2Perturbed1 (ISet examplePop 0 2 5 3) = 2 := by
  have hb := benchmarks_examplePop_0_3
  have hset : ISet examplePop 0 2 5 3 = {tab2State0, tab2State1, tab2State2, tab2State3} := by
    rw [← hb.2.2.2.2.2.2.2, ISetPsi_def, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.2.2.1]
  rw [hset]
  have hle : distToSet sec7Tab2Perturbed1 {tab2State0, tab2State1, tab2State2, tab2State3} ≤ 2 := by
    have hd : l1Dist sec7Tab2Perturbed1 tab2State2 = 2 := by
      rw [l1Dist_expand_examplePop]; decide
    exact (distToSet_le_of_mem (y := tab2State2) (by simp)).trans (by rw [hd]; exact le_rfl)
  have hge : 2 ≤ distToSet sec7Tab2Perturbed1 {tab2State0, tab2State1, tab2State2, tab2State3} := by
    rw [two_le_distToSet_iff]
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> rw [l1Dist_expand_examplePop] <;> decide
  exact le_antisymm hle hge

/-- Section 7 erratum (`main.tex` lines 2280–2288): contrary to the paper's claim, the second
invariant set $\mathcal{I}_{0,2,5,3}$ is NOT Lyapunov stable on `examplePop`. -/
theorem not_isStable_examplePop_0_2_5_3 : ¬ IsStable (ISet examplePop 0 2 5 3) := by
  have hb := benchmarks_examplePop_0_3
  have heq : ISet examplePop 0 2 5 3 = ISetPsi examplePop 0 3 := by
    rw [ISetPsi_def, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.2.2.1]
  have hinv : IsPosInvariant (ISet examplePop 0 2 5 3) := by
    rw [heq]
    exact th1 hb.2.1
  rw [lem_stabilityDefinition hinv]
  intro hstab
  have h1 := hstab sec7Tab2Perturbed0_dist isStep_sec7Tab2Perturbed0_sec7Tab2Perturbed1
  rw [sec7Tab2Perturbed1_dist] at h1
  exact absurd h1 (by decide)

/-- Stability of the singleton equilibrium set $\mathcal{I}_{0,1,6,5} = \{\mathbf{x}^*\}$ via
`cor_stability` (`main.tex` lines 2290–2292). -/
theorem isStable_examplePop_0_1_6_5 : IsStable (ISet examplePop 0 1 6 5) := by
  have hquad : IsQuadruple examplePop 0 1 6 5 :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  have hinv : IsPosInvariant (ISet examplePop 0 1 6 5) := by
    rw [ISet_example_equil]
    intro x y hx hxy
    rw [Set.mem_singleton_iff] at hx ⊢
    subst hx
    exact isEquilibrium_exampleEquil y hxy
  refine (cor_stability hquad (by decide) (by decide) hinv).mpr
    fun z hz ↦ ?_
  rw [ISet_example_equil, Set.mem_singleton_iff] at hz
  subst hz
  rcases examplePop_floor_tauAntiExt with ⟨hA0, hA1, _⟩
  rcases examplePop_ceil_tauCoordExt with ⟨_, _, _, _, _, hC5, hC6⟩
  have hnum : exampleEquil.numA = 31 := exampleEquil_numA
  have hL : LSet examplePop 0 1 5 exampleEquil = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro i hi
    have hsub := LSet_subset_Ico examplePop 0 1 5 exampleEquil hi
    simp at hsub
  have hR : RSet examplePop 0 1 6 exampleEquil = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro i hi
    have hsub := RSet_subset_Ico examplePop 0 1 6 exampleEquil hi
    simp at hsub
  refine ⟨⟨?_, Or.inl ?_, ?_⟩, by simp [hL], by simp [hR]⟩ <;>
    simp only [hnum, hA0, hA1, hC5, hC6] <;> omega

/-- The equilibrium singleton `{exampleEquil}` is Lyapunov stable. -/
theorem isStable_singleton_exampleEquil : IsStable ({exampleEquil} : Set (State examplePop)) :=
  ISet_example_equil ▸ isStable_examplePop_0_1_6_5

/-! ### Section 8: Synchronous and Modified Synchronous Dynamics on `examplePop` -/

/-- Closed-form transition function $F(A)$ for the modified synchronous dynamics
`syncModNextA examplePop A` (`main.tex` lines 2345–2360). -/
@[expose] def exampleSyncF (A : ℕ) : ℕ :=
  if A ≤ 4 then 11
  else if A ≤ 7 then 14
  else if A = 8 then 11
  else if A = 9 then 10
  else if A ≤ 13 then 9
  else if A ≤ 18 then 19
  else if A ≤ 24 then 16
  else 31

/-- Exact closed-form evaluation of `syncModAntiCount examplePop A` ($F^a(A)$) for every
`A : ℕ`. -/
theorem syncModAntiCount_examplePop (A : ℕ) :
    syncModAntiCount examplePop A =
      if A ≤ 7 then 11
      else if A = 8 then 8
      else if A = 9 then 7
      else if A ≤ 18 then 4
      else 0 := by
  rw [syncModAntiCount_def]
  have hu : (Finset.univ : Finset (Fin examplePop.b)) =
      {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by
    ext i; rcases exAnti_eq' i with rfl | rfl | rfl | rfl <;> decide
  rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  rcases examplePop_tauAnti_vals with ⟨h0, h1, h2, h3⟩
  rcases examplePop_nAnti_vals with ⟨n0, n1, n2, n3⟩
  have hc : ∀ (t : ℝ) (m : ℕ), t = (m : ℝ) → ((A : ℝ) ≤ t ↔ A ≤ m) := fun t m ht ↦ by
    rw [ht]; exact Nat.cast_le
  simp only [hc _ 18 (by simpa using h0), hc _ 9 (by simpa using h1),
    hc _ 8 (by simpa using h2), hc _ 7 (by simpa using h3), n0, n1, n2, n3]
  rcases (by omega : A ≤ 7 ∨ A = 8 ∨ A = 9 ∨ (10 ≤ A ∧ A ≤ 18) ∨ 19 ≤ A) with
    h | rfl | rfl | ⟨h10, h18⟩ | h
  · simp [h, show A ≤ 8 by omega, show A ≤ 9 by omega, show A ≤ 18 by omega]
  · decide
  · decide
  · simp [show ¬ A ≤ 7 by omega, show ¬ A ≤ 8 by omega, show ¬ A ≤ 9 by omega,
      h18, show A ≠ 8 by omega, show A ≠ 9 by omega]
  · simp [show ¬ A ≤ 7 by omega, show ¬ A ≤ 8 by omega, show ¬ A ≤ 9 by omega,
      show ¬ A ≤ 18 by omega, show A ≠ 8 by omega, show A ≠ 9 by omega]

/-- Exact closed-form evaluation of `syncModCoordCount examplePop A` ($F^c(A)$) for every
`A : ℕ`. -/
theorem syncModCoordCount_examplePop (A : ℕ) :
    syncModCoordCount examplePop A =
      if A ≤ 4 then 0
      else if A ≤ 9 then 3
      else if A ≤ 13 then 5
      else if A ≤ 18 then 15
      else if A ≤ 24 then 16
      else 31 := by
  rw [syncModCoordCount_def]
  have hu : (Finset.univ : Finset (Fin examplePop.b')) =
      {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩} := by
    ext j; rcases exCoord_eq' j with rfl | rfl | rfl | rfl | rfl <;> decide
  rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  rcases examplePop_tauCoord_vals with ⟨h0, h1, h2, h3, h4⟩
  rcases examplePop_nCoord_vals with ⟨n0, n1, n2, n3, n4⟩
  have hc : ∀ (t : ℝ) (m : ℕ), t = (m : ℝ) → (t ≤ (A : ℝ) ↔ m ≤ A) := fun t m ht ↦ by
    rw [ht]; exact Nat.cast_le
  simp only [hc _ 5 (by simpa using h0), hc _ 10 (by simpa using h1),
    hc _ 14 (by simpa using h2), hc _ 19 (by simpa using h3),
    hc _ 25 (by simpa using h4), n0, n1, n2, n3, n4]
  rcases (by omega : A ≤ 4 ∨ (5 ≤ A ∧ A ≤ 9) ∨ (10 ≤ A ∧ A ≤ 13) ∨
      (14 ≤ A ∧ A ≤ 18) ∨ (19 ≤ A ∧ A ≤ 24) ∨ 25 ≤ A) with
    h | ⟨h5, h9⟩ | ⟨h10, h13⟩ | ⟨h14, h18⟩ | ⟨h19, h24⟩ | h
  · simp [h, show ¬ 5 ≤ A by omega, show ¬ 10 ≤ A by omega, show ¬ 14 ≤ A by omega,
      show ¬ 19 ≤ A by omega, show ¬ 25 ≤ A by omega]
  · simp [show ¬ A ≤ 4 by omega, h5, h9, show ¬ 10 ≤ A by omega, show ¬ 14 ≤ A by omega,
      show ¬ 19 ≤ A by omega, show ¬ 25 ≤ A by omega]
  · simp [show ¬ A ≤ 4 by omega, show ¬ A ≤ 9 by omega, show 5 ≤ A by omega, h10, h13,
      show ¬ 14 ≤ A by omega, show ¬ 19 ≤ A by omega, show ¬ 25 ≤ A by omega]
  · simp [show ¬ A ≤ 4 by omega, show ¬ A ≤ 9 by omega, show ¬ A ≤ 13 by omega,
      show 5 ≤ A by omega, show 10 ≤ A by omega, h14, h18,
      show ¬ 19 ≤ A by omega, show ¬ 25 ≤ A by omega]
  · simp [show ¬ A ≤ 4 by omega, show ¬ A ≤ 9 by omega, show ¬ A ≤ 13 by omega,
      show ¬ A ≤ 18 by omega, show 5 ≤ A by omega, show 10 ≤ A by omega,
      show 14 ≤ A by omega, h19, h24, show ¬ 25 ≤ A by omega]
  · simp [show ¬ A ≤ 4 by omega, show ¬ A ≤ 9 by omega, show ¬ A ≤ 13 by omega,
      show ¬ A ≤ 18 by omega, show ¬ A ≤ 24 by omega, show 5 ≤ A by omega,
      show 10 ≤ A by omega, show 14 ≤ A by omega, show 19 ≤ A by omega, h]

/-- Exact closed-form evaluation of `syncModNextA examplePop A = exampleSyncF A` for every
`A : ℕ`. -/
theorem syncModNextA_examplePop (A : ℕ) :
    syncModNextA examplePop A = exampleSyncF A := by
  rw [syncModNextA_def, syncModCoordCount_examplePop, syncModAntiCount_examplePop, exampleSyncF]
  rcases (by omega : A ≤ 4 ∨ (5 ≤ A ∧ A ≤ 7) ∨ A = 8 ∨ A = 9 ∨ (10 ≤ A ∧ A ≤ 13) ∨
      (14 ≤ A ∧ A ≤ 18) ∨ (19 ≤ A ∧ A ≤ 24) ∨ 25 ≤ A) with
    h | ⟨h5, h7⟩ | rfl | rfl | ⟨h10, h13⟩ | ⟨h14, h18⟩ | ⟨h19, h24⟩ | h
  · simp [h, show A ≤ 7 by omega]
  · simp [show ¬ A ≤ 4 by omega, h7, show A ≤ 9 by omega]
  · decide
  · decide
  · simp [show ¬ A ≤ 4 by omega, show ¬ A ≤ 7 by omega, show ¬ A ≤ 9 by omega,
      h13, show A ≤ 18 by omega, show A ≠ 8 by omega, show A ≠ 9 by omega]
  · simp [show ¬ A ≤ 4 by omega, show ¬ A ≤ 7 by omega, show ¬ A ≤ 9 by omega,
      show ¬ A ≤ 13 by omega, h18, show A ≠ 8 by omega, show A ≠ 9 by omega]
  · simp [show ¬ A ≤ 4 by omega, show ¬ A ≤ 7 by omega, show ¬ A ≤ 9 by omega,
      show ¬ A ≤ 13 by omega, show ¬ A ≤ 18 by omega, h24,
      show A ≠ 8 by omega, show A ≠ 9 by omega]
  · simp [show ¬ A ≤ 4 by omega, show ¬ A ≤ 7 by omega, show ¬ A ≤ 9 by omega,
      show ¬ A ≤ 13 by omega, show ¬ A ≤ 18 by omega, show ¬ A ≤ 24 by omega,
      show A ≠ 8 by omega, show A ≠ 9 by omega]

/-- `A = 31` is the unique fixed point of `syncModNextA examplePop` (`main.tex` line 2357). -/
theorem syncModNextA_examplePop_fixed_iff (A : ℕ) :
    syncModNextA examplePop A = A ↔ A = 31 := by
  rw [syncModNextA_examplePop, exampleSyncF]
  split_ifs <;> omega

private lemma isSyncModEquilibrium_exampleEquil : IsSyncModEquilibrium exampleEquil := by
  rw [isSyncModEquilibrium_def]
  have ⟨a0, a1, a2, a3⟩ := examplePop_tauAnti_vals
  have ⟨c0, c1, c2, c3, c4⟩ := examplePop_tauCoord_vals
  ext k
  · rw [syncModStep_xAnti]
    change (if (exampleEquil.numA : ℝ) ≤ examplePop.tauAnti k
      then examplePop.nAnti k else 0) = exampleEquil.xAnti k
    rw [exampleEquil_numA]
    rcases exAnti_eq' k with rfl | rfl | rfl | rfl <;>
      [rw [show examplePop.tauAnti ⟨0, by decide⟩ = 18 by simpa using a0];
       rw [show examplePop.tauAnti ⟨1, by decide⟩ = 9 by simpa using a1];
       rw [show examplePop.tauAnti ⟨2, by decide⟩ = 8 by simpa using a2];
       rw [show examplePop.tauAnti ⟨3, by decide⟩ = 7 by simpa using a3]] <;>
      norm_num <;> rfl
  · rw [syncModStep_xCoord]
    change (if examplePop.tauCoord k ≤ (exampleEquil.numA : ℝ)
      then examplePop.nCoord k else 0) = exampleEquil.xCoord k
    rw [exampleEquil_numA]
    rcases exCoord_eq' k with rfl | rfl | rfl | rfl | rfl <;>
      [rw [show examplePop.tauCoord ⟨0, by decide⟩ = 5 by simpa using c0];
       rw [show examplePop.tauCoord ⟨1, by decide⟩ = 10 by simpa using c1];
       rw [show examplePop.tauCoord ⟨2, by decide⟩ = 14 by simpa using c2];
       rw [show examplePop.tauCoord ⟨3, by decide⟩ = 19 by simpa using c3];
       rw [show examplePop.tauCoord ⟨4, by decide⟩ = 25 by simpa using c4]] <;>
      norm_num <;> rfl

/-- The unique fixed point of the modified synchronous map $\hat{\bm{\beta}}$ on `examplePop`
is `exampleEquil`. -/
theorem isSyncModEquilibrium_examplePop_iff (x : State examplePop) :
    IsSyncModEquilibrium x ↔ x = exampleEquil := by
  constructor
  · intro hx
    have hfix := (syncModNextA_examplePop_fixed_iff x.numA).mp
      (isSyncModEquilibrium_implies_numA_fixed hx)
    obtain ⟨u, ⟨_, _⟩, huniq⟩ := exists_unique_syncModEquilibrium_of_fixed examplePop
      ((syncModNextA_examplePop_fixed_iff 31).mpr rfl)
    exact (huniq x ⟨hx, hfix⟩).trans
      (huniq exampleEquil ⟨isSyncModEquilibrium_exampleEquil, exampleEquil_numA⟩).symm
  · rintro rfl
    exact isSyncModEquilibrium_exampleEquil

/-- The two 2-cycles $\mathcal{C}_1 = \{9, 10\}$ and $\mathcal{C}_2 = \{16, 19\}$ of the
modified synchronous dynamics `syncModNextA examplePop` (`main.tex` line 2358). -/
theorem syncModNextA_examplePop_cycles :
    syncModNextA examplePop 9 = 10 ∧ syncModNextA examplePop 10 = 9 ∧
      syncModNextA examplePop 16 = 19 ∧ syncModNextA examplePop 19 = 16 := by
  simp only [syncModNextA_examplePop, exampleSyncF]
  decide

private lemma syncModTrajA_cycle1 (t : ℕ) :
    syncModTrajA examplePop 9 t = if t % 2 = 0 then 9 else 10 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [syncModTrajA_succ, ih]
    by_cases h : t % 2 = 0
    · have h1 : (t + 1) % 2 ≠ 0 := by omega
      simp [h, h1, syncModNextA_examplePop_cycles.1]
    · have h1 : (t + 1) % 2 = 0 := by omega
      simp [h, h1, syncModNextA_examplePop_cycles.2.1]

private lemma syncModTrajA_cycle2 (t : ℕ) :
    syncModTrajA examplePop 16 t = if t % 2 = 0 then 16 else 19 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [syncModTrajA_succ, ih]
    by_cases h : t % 2 = 0
    · have h1 : (t + 1) % 2 ≠ 0 := by omega
      simp [h, h1, syncModNextA_examplePop_cycles.2.2.1]
    · have h1 : (t + 1) % 2 = 0 := by omega
      simp [h, h1, syncModNextA_examplePop_cycles.2.2.2]

private lemma syncModTrajA_shift (A k t : ℕ) :
    syncModTrajA examplePop A (t + k) =
      syncModTrajA examplePop (syncModTrajA examplePop A k) t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show t + 1 + k = (t + k) + 1 by omega, syncModTrajA_succ, ih, syncModTrajA_succ]

private lemma syncModTrajA_in_c1 (A : ℕ) (hA : A ≤ 4 ∨ (8 ≤ A ∧ A ≤ 13)) :
    ∀ t ≥ 2, syncModTrajA examplePop A t ∈ ({9, 10} : Set ℕ) := by
  intro t ht
  have ht2 : t = (t - 2) + 2 := by omega
  rw [ht2, syncModTrajA_shift]
  have h2_9 : syncModTrajA examplePop A 2 = 9 ∨ syncModTrajA examplePop A 2 = 10 := by
    have h2 : syncModTrajA examplePop A 2 =
        syncModNextA examplePop (syncModNextA examplePop A) := rfl
    rw [h2, syncModNextA_examplePop, syncModNextA_examplePop]
    rcases hA with h | ⟨h1, h2'⟩
    · have hf1 : exampleSyncF A = 11 := by simp [exampleSyncF, h]
      have hf2 : exampleSyncF 11 = 9 := by simp [exampleSyncF]
      rw [hf1, hf2]; left; rfl
    · rcases (by omega : A = 8 ∨ A = 9 ∨ (10 ≤ A ∧ A ≤ 13)) with rfl | rfl | ⟨h10, h13⟩
      · have hf1 : exampleSyncF 8 = 11 := by simp [exampleSyncF]
        have hf2 : exampleSyncF 11 = 9 := by simp [exampleSyncF]
        rw [hf1, hf2]; left; rfl
      · have hf1 : exampleSyncF 9 = 10 := by simp [exampleSyncF]
        have hf2 : exampleSyncF 10 = 9 := by simp [exampleSyncF]
        rw [hf1, hf2]; left; rfl
      · have hf1 : exampleSyncF A = 9 := by simp only [exampleSyncF]; split_ifs <;> omega
        have hf2 : exampleSyncF 9 = 10 := by simp [exampleSyncF]
        rw [hf1, hf2]; right; rfl
  rcases h2_9 with h | h
  · rw [h, syncModTrajA_cycle1]; split_ifs <;> simp
  · have h10 : syncModTrajA examplePop 10 (t - 2) =
        syncModTrajA examplePop (syncModTrajA examplePop 9 1) (t - 2) := by
      rw [syncModTrajA_cycle1]; rfl
    rw [h, h10, ← syncModTrajA_shift, syncModTrajA_cycle1]
    split_ifs <;> simp

private lemma syncModTrajA_in_c2 (A : ℕ) (hA : (5 ≤ A ∧ A ≤ 7) ∨ (14 ≤ A ∧ A ≤ 24)) :
    ∀ t ≥ 2, syncModTrajA examplePop A t ∈ ({16, 19} : Set ℕ) := by
  intro t ht
  have ht2 : t = (t - 2) + 2 := by omega
  rw [ht2, syncModTrajA_shift]
  have h2_16 : syncModTrajA examplePop A 2 = 16 ∨ syncModTrajA examplePop A 2 = 19 := by
    have h2 : syncModTrajA examplePop A 2 =
        syncModNextA examplePop (syncModNextA examplePop A) := rfl
    rw [h2, syncModNextA_examplePop, syncModNextA_examplePop]
    rcases hA with ⟨h5, h7⟩ | ⟨h14, h24⟩
    · have hf1 : exampleSyncF A = 14 := by simp only [exampleSyncF]; split_ifs <;> omega
      have hf2 : exampleSyncF 14 = 19 := by simp [exampleSyncF]
      rw [hf1, hf2]; right; rfl
    · by_cases h18 : A ≤ 18
      · have hf1 : exampleSyncF A = 19 := by simp only [exampleSyncF]; split_ifs <;> omega
        have hf2 : exampleSyncF 19 = 16 := by simp [exampleSyncF]
        rw [hf1, hf2]; left; rfl
      · have hf1 : exampleSyncF A = 16 := by simp only [exampleSyncF]; split_ifs <;> omega
        have hf2 : exampleSyncF 16 = 19 := by simp [exampleSyncF]
        rw [hf1, hf2]; right; rfl
  rcases h2_16 with h | h
  · rw [h, syncModTrajA_cycle2]; split_ifs <;> simp
  · have h19 : syncModTrajA examplePop 19 (t - 2) =
        syncModTrajA examplePop (syncModTrajA examplePop 16 1) (t - 2) := by
      rw [syncModTrajA_cycle2]; rfl
    rw [h, h19, ← syncModTrajA_shift, syncModTrajA_cycle2]
    split_ifs <;> simp

private lemma syncModTrajA_in_equil (A : ℕ) (hA : 25 ≤ A) :
    ∀ t ≥ 1, syncModTrajA examplePop A t = 31 := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    change syncModNextA examplePop A = 31
    rw [syncModNextA_examplePop, exampleSyncF]
    split_ifs <;> omega
  | succ t _ ih =>
    rw [syncModTrajA_succ, ih, (syncModNextA_examplePop_fixed_iff 31).mpr rfl]

/-- Exact basins of attraction of the three attractors (`{9, 10}`, `{16, 19}`, and `{31}`) for
the modified synchronous dynamics `A(t+1) = F(A(t))` on `examplePop` (`main.tex` line 2360,
noting that `A = 0` also enters `{9, 10}` via `F(0) = 11`). -/
theorem syncModTrajA_examplePop_basins (A : ℕ) :
    ((∃ N, ∀ t ≥ N, syncModTrajA examplePop A t ∈ ({9, 10} : Set ℕ)) ↔
        A ≤ 4 ∨ (8 ≤ A ∧ A ≤ 13)) ∧
      ((∃ N, ∀ t ≥ N, syncModTrajA examplePop A t ∈ ({16, 19} : Set ℕ)) ↔
        (5 ≤ A ∧ A ≤ 7) ∨ (14 ≤ A ∧ A ≤ 24)) ∧
      ((∃ N, ∀ t ≥ N, syncModTrajA examplePop A t = 31) ↔ 25 ≤ A) := by
  have hpart :
      (A ≤ 4 ∨ (8 ≤ A ∧ A ≤ 13)) ∨ ((5 ≤ A ∧ A ≤ 7) ∨ (14 ≤ A ∧ A ≤ 24)) ∨ (25 ≤ A) := by
    omega
  refine ⟨⟨fun ⟨N, hN⟩ ↦ ?_, fun h ↦ ⟨2, syncModTrajA_in_c1 A h⟩⟩,
    ⟨fun ⟨N, hN⟩ ↦ ?_, fun h ↦ ⟨2, syncModTrajA_in_c2 A h⟩⟩,
    ⟨fun ⟨N, hN⟩ ↦ ?_, fun h ↦ ⟨1, syncModTrajA_in_equil A h⟩⟩⟩
  · rcases hpart with h | h | h
    · exact h
    · exfalso
      have h1 := hN (max N 2) (le_max_left _ _)
      have h2 := syncModTrajA_in_c2 A h (max N 2) (le_max_right _ _)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
      omega
    · exfalso
      have h1 := hN (max N 1) (le_max_left _ _)
      have h2 := syncModTrajA_in_equil A h (max N 1) (le_max_right _ _)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
      omega
  · rcases hpart with h | h | h
    · exfalso
      have h1 := hN (max N 2) (le_max_left _ _)
      have h2 := syncModTrajA_in_c1 A h (max N 2) (le_max_right _ _)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
      omega
    · exact h
    · exfalso
      have h1 := hN (max N 1) (le_max_left _ _)
      have h2 := syncModTrajA_in_equil A h (max N 1) (le_max_right _ _)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
      omega
  · rcases hpart with h | h | h
    · exfalso
      have h1 := hN (max N 2) (le_max_left _ _)
      have h2 := syncModTrajA_in_c1 A h (max N 2) (le_max_right _ _)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h2
      omega
    · exfalso
      have h1 := hN (max N 2) (le_max_left _ _)
      have h2 := syncModTrajA_in_c2 A h (max N 2) (le_max_right _ _)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h2
      omega
    · exact h

/-! ### Section 8: Original Synchronous Map $\bm{\beta}$ Cycles and Equilibria on `examplePop` -/

section SyncBetaHelpers

private lemma syncStep_anti_of_le (x : State examplePop) (i : Fin examplePop.b) {m : ℕ}
    (hτ : examplePop.tauAnti i = (m : ℝ)) (h : x.numA ≤ m) :
    (syncStep examplePop x).xAnti i = examplePop.nAnti i := by
  rw [syncStep_xAnti, syncAnti_of_le]
  rw [hτ]; exact_mod_cast h

private lemma syncStep_anti_of_eq (x : State examplePop) (i : Fin examplePop.b) {m : ℕ}
    (hτ : examplePop.tauAnti i = (m : ℝ)) (h : x.numA = m + 1) :
    (syncStep examplePop x).xAnti i = x.xAnti i := by
  rw [syncStep_xAnti, syncAnti_of_eq_floor_add_one]
  rw [hτ, Int.floor_natCast]; exact_mod_cast h

private lemma syncStep_anti_of_gt (x : State examplePop) (i : Fin examplePop.b) {m : ℕ}
    (hτ : examplePop.tauAnti i = (m : ℝ)) (h : m + 1 < x.numA) :
    (syncStep examplePop x).xAnti i = 0 := by
  rw [syncStep_xAnti, syncAnti_of_gt]
  rw [hτ]; exact_mod_cast h

private lemma syncStep_coord_of_ge (x : State examplePop) (j : Fin examplePop.b') {m : ℕ}
    (hτ : examplePop.tauCoord j = (m : ℝ)) (h : m + 1 ≤ x.numA) :
    (syncStep examplePop x).xCoord j = examplePop.nCoord j := by
  rw [syncStep_xCoord, syncCoord_of_ge]
  rw [hτ]; exact_mod_cast h

private lemma syncStep_coord_of_eq (x : State examplePop) (j : Fin examplePop.b') {m : ℕ}
    (hτ : examplePop.tauCoord j = (m : ℝ)) (h : x.numA = m) :
    (syncStep examplePop x).xCoord j = examplePop.nCoord j - x.xCoord j := by
  rw [syncStep_xCoord, syncCoord_of_eq_ceil]
  rw [hτ, Int.ceil_natCast]; exact_mod_cast h

private lemma syncStep_coord_of_lt (x : State examplePop) (j : Fin examplePop.b') {m : ℕ}
    (hτ : examplePop.tauCoord j = (m : ℝ)) (h : x.numA < m) :
    (syncStep examplePop x).xCoord j = 0 := by
  rw [syncStep_xCoord, syncCoord_of_lt]
  rw [hτ]; exact_mod_cast h

private lemma tauAnti0 : examplePop.tauAnti ⟨0, by decide⟩ = (18 : ℕ) := by
  simpa using examplePop_tauAnti_vals.1
private lemma tauAnti1 : examplePop.tauAnti ⟨1, by decide⟩ = (9 : ℕ) := by
  simpa using examplePop_tauAnti_vals.2.1
private lemma tauAnti2 : examplePop.tauAnti ⟨2, by decide⟩ = (8 : ℕ) := by
  simpa using examplePop_tauAnti_vals.2.2.1
private lemma tauAnti3 : examplePop.tauAnti ⟨3, by decide⟩ = (7 : ℕ) := by
  simpa using examplePop_tauAnti_vals.2.2.2
private lemma tauCoord0 : examplePop.tauCoord ⟨0, by decide⟩ = (5 : ℕ) := by
  simpa using examplePop_tauCoord_vals.1
private lemma tauCoord1 : examplePop.tauCoord ⟨1, by decide⟩ = (10 : ℕ) := by
  simpa using examplePop_tauCoord_vals.2.1
private lemma tauCoord2 : examplePop.tauCoord ⟨2, by decide⟩ = (14 : ℕ) := by
  simpa using examplePop_tauCoord_vals.2.2.1
private lemma tauCoord3 : examplePop.tauCoord ⟨3, by decide⟩ = (19 : ℕ) := by
  simpa using examplePop_tauCoord_vals.2.2.2.1
private lemma tauCoord4 : examplePop.tauCoord ⟨4, by decide⟩ = (25 : ℕ) := by
  simpa using examplePop_tauCoord_vals.2.2.2.2

end SyncBetaHelpers

/-- State 0 of the 3-cycle with $A \in \{9, 10, 12\}$ under $\bm{\beta}$:
`(4, 0, 0, 0 | 0, 0, 0, 2, 3)`. -/
@[expose] def sec8BetaC1_0 : State examplePop := mkExampleState 4 0 0 0 3 2 0 0 0

/-- State 1 of the 3-cycle with $A \in \{9, 10, 12\}$ under $\bm{\beta}$:
`(4, 3, 0, 0 | 0, 0, 0, 0, 3)`. -/
@[expose] def sec8BetaC1_1 : State examplePop := mkExampleState 4 3 0 0 3 0 0 0 0

/-- State 2 of the 3-cycle with $A \in \{9, 10, 12\}$ under $\bm{\beta}$:
`(4, 3, 0, 0 | 0, 0, 0, 2, 3)`. -/
@[expose] def sec8BetaC1_2 : State examplePop := mkExampleState 4 3 0 0 3 2 0 0 0

/-- State 0 of the 3-cycle with $A \in \{16, 19, 20\}$ under $\bm{\beta}$:
`(0, 0, 0, 0 | 0, 1, 10, 2, 3)` (the other two states are `tab2State0` and `tab2State1`). -/
@[expose] def sec8BetaC2_0 : State examplePop := mkExampleState 0 0 0 0 3 2 10 1 0

/-- Exact 3-cycles `{sec8BetaC1_0, sec8BetaC1_1, sec8BetaC1_2}` (`A ∈ {9, 10, 12}`) and
`{sec8BetaC2_0, tab2State0, tab2State1}` (`A ∈ {16, 19, 20}`) under the original synchronous
best-response map `syncStep examplePop` (`main.tex` line 2370). -/
theorem syncStep_examplePop_cycles :
    (syncStep examplePop sec8BetaC1_0 = sec8BetaC1_1 ∧
      syncStep examplePop sec8BetaC1_1 = sec8BetaC1_2 ∧
      syncStep examplePop sec8BetaC1_2 = sec8BetaC1_0 ∧
      sec8BetaC1_0.numA = 9 ∧ sec8BetaC1_1.numA = 10 ∧ sec8BetaC1_2.numA = 12) ∧
    (syncStep examplePop sec8BetaC2_0 = tab2State0 ∧
      syncStep examplePop tab2State0 = tab2State1 ∧
      syncStep examplePop tab2State1 = sec8BetaC2_0 ∧
      sec8BetaC2_0.numA = 16 ∧ tab2State0.numA = 19 ∧ tab2State1.numA = 20) := by
  have hnum10 : sec8BetaC1_0.numA = 9 := by decide
  have hnum11 : sec8BetaC1_1.numA = 10 := by decide
  have hnum12 : sec8BetaC1_2.numA = 12 := by decide
  have hnum20 : sec8BetaC2_0.numA = 16 := by decide
  have hnum21 : tab2State0.numA = 19 := tab2State_numA.1
  have hnum22 : tab2State1.numA = 20 := tab2State_numA.2.1
  refine ⟨⟨?_, ?_, ?_, hnum10, hnum11, hnum12⟩, ⟨?_, ?_, ?_, hnum20, hnum21, hnum22⟩⟩
  · ext k
    · rcases exAnti_eq' k with rfl | rfl | rfl | rfl
      · exact syncStep_anti_of_le _ _ tauAnti0 (by omega)
      · exact syncStep_anti_of_le _ _ tauAnti1 (by omega)
      · exact syncStep_anti_of_eq _ _ tauAnti2 (by omega)
      · exact syncStep_anti_of_gt _ _ tauAnti3 (by omega)
    · rcases exCoord_eq' k with rfl | rfl | rfl | rfl | rfl
      · exact syncStep_coord_of_ge _ _ tauCoord0 (by omega)
      · exact syncStep_coord_of_lt _ _ tauCoord1 (by omega)
      · exact syncStep_coord_of_lt _ _ tauCoord2 (by omega)
      · exact syncStep_coord_of_lt _ _ tauCoord3 (by omega)
      · exact syncStep_coord_of_lt _ _ tauCoord4 (by omega)
  · ext k
    · rcases exAnti_eq' k with rfl | rfl | rfl | rfl
      · exact syncStep_anti_of_le _ _ tauAnti0 (by omega)
      · exact syncStep_anti_of_eq _ _ tauAnti1 (by omega)
      · exact syncStep_anti_of_gt _ _ tauAnti2 (by omega)
      · exact syncStep_anti_of_gt _ _ tauAnti3 (by omega)
    · rcases exCoord_eq' k with rfl | rfl | rfl | rfl | rfl
      · exact syncStep_coord_of_ge _ _ tauCoord0 (by omega)
      · exact syncStep_coord_of_eq _ _ tauCoord1 (by omega)
      · exact syncStep_coord_of_lt _ _ tauCoord2 (by omega)
      · exact syncStep_coord_of_lt _ _ tauCoord3 (by omega)
      · exact syncStep_coord_of_lt _ _ tauCoord4 (by omega)
  · ext k
    · rcases exAnti_eq' k with rfl | rfl | rfl | rfl
      · exact syncStep_anti_of_le _ _ tauAnti0 (by omega)
      · exact syncStep_anti_of_gt _ _ tauAnti1 (by omega)
      · exact syncStep_anti_of_gt _ _ tauAnti2 (by omega)
      · exact syncStep_anti_of_gt _ _ tauAnti3 (by omega)
    · rcases exCoord_eq' k with rfl | rfl | rfl | rfl | rfl
      · exact syncStep_coord_of_ge _ _ tauCoord0 (by omega)
      · exact syncStep_coord_of_ge _ _ tauCoord1 (by omega)
      · exact syncStep_coord_of_lt _ _ tauCoord2 (by omega)
      · exact syncStep_coord_of_lt _ _ tauCoord3 (by omega)
      · exact syncStep_coord_of_lt _ _ tauCoord4 (by omega)
  · ext k
    · rcases exAnti_eq' k with rfl | rfl | rfl | rfl
      · exact syncStep_anti_of_le _ _ tauAnti0 (by omega)
      · exact syncStep_anti_of_gt _ _ tauAnti1 (by omega)
      · exact syncStep_anti_of_gt _ _ tauAnti2 (by omega)
      · exact syncStep_anti_of_gt _ _ tauAnti3 (by omega)
    · rcases exCoord_eq' k with rfl | rfl | rfl | rfl | rfl
      · exact syncStep_coord_of_ge _ _ tauCoord0 (by omega)
      · exact syncStep_coord_of_ge _ _ tauCoord1 (by omega)
      · exact syncStep_coord_of_ge _ _ tauCoord2 (by omega)
      · exact syncStep_coord_of_lt _ _ tauCoord3 (by omega)
      · exact syncStep_coord_of_lt _ _ tauCoord4 (by omega)
  · ext k
    · rcases exAnti_eq' k with rfl | rfl | rfl | rfl
      · exact syncStep_anti_of_eq _ _ tauAnti0 (by omega)
      · exact syncStep_anti_of_gt _ _ tauAnti1 (by omega)
      · exact syncStep_anti_of_gt _ _ tauAnti2 (by omega)
      · exact syncStep_anti_of_gt _ _ tauAnti3 (by omega)
    · rcases exCoord_eq' k with rfl | rfl | rfl | rfl | rfl
      · exact syncStep_coord_of_ge _ _ tauCoord0 (by omega)
      · exact syncStep_coord_of_ge _ _ tauCoord1 (by omega)
      · exact syncStep_coord_of_ge _ _ tauCoord2 (by omega)
      · exact syncStep_coord_of_eq _ _ tauCoord3 (by omega)
      · exact syncStep_coord_of_lt _ _ tauCoord4 (by omega)
  · ext k
    · rcases exAnti_eq' k with rfl | rfl | rfl | rfl
      · exact syncStep_anti_of_gt _ _ tauAnti0 (by omega)
      · exact syncStep_anti_of_gt _ _ tauAnti1 (by omega)
      · exact syncStep_anti_of_gt _ _ tauAnti2 (by omega)
      · exact syncStep_anti_of_gt _ _ tauAnti3 (by omega)
    · rcases exCoord_eq' k with rfl | rfl | rfl | rfl | rfl
      · exact syncStep_coord_of_ge _ _ tauCoord0 (by omega)
      · exact syncStep_coord_of_ge _ _ tauCoord1 (by omega)
      · exact syncStep_coord_of_ge _ _ tauCoord2 (by omega)
      · exact syncStep_coord_of_ge _ _ tauCoord3 (by omega)
      · exact syncStep_coord_of_lt _ _ tauCoord4 (by omega)

/-- Spurious synchronous fixed point `(4, 2, 0, 0 | 0, 0, 0, 1, 3)` on `examplePop` (`A = 10`),
fixed under $\bm{\beta}$ because type-2 coordinators split evenly `1`–`1` at `A = ⌈τ'_2⌉ = 10`,
yet not an asynchronous equilibrium. -/
@[expose] def sec8BetaSpurious0 : State examplePop := mkExampleState 4 2 0 0 3 1 0 0 0

/-- Spurious synchronous fixed point `(4, 0, 0, 0 | 0, 0, 5, 2, 3)` on `examplePop` (`A = 14`),
fixed under $\bm{\beta}$ because type-3 coordinators split evenly `5`–`5` at `A = ⌈τ'_3⌉ = 14`,
yet not an asynchronous equilibrium. -/
@[expose] def sec8BetaSpurious1 : State examplePop := mkExampleState 4 0 0 0 3 2 5 0 0

theorem examplePop_syncEquilibria_vs_async :
    IsSyncEquilibrium exampleEquil ∧
      (IsSyncEquilibrium sec8BetaSpurious0 ∧ ¬ IsEquilibrium sec8BetaSpurious0) ∧
      (IsSyncEquilibrium sec8BetaSpurious1 ∧ ¬ IsEquilibrium sec8BetaSpurious1) := by
  have h10 : sec8BetaSpurious0.numA = 10 := by decide
  have h14 : sec8BetaSpurious1.numA = 14 := by decide
  refine ⟨isEquilibrium_implies_isSyncEquilibrium isEquilibrium_exampleEquil,
    ⟨?_, fun heq ↦ ?_⟩, ⟨?_, fun heq ↦ ?_⟩⟩
  · ext k
    · rcases exAnti_eq' k with rfl | rfl | rfl | rfl
      · exact syncStep_anti_of_le _ _ tauAnti0 (by omega)
      · exact syncStep_anti_of_eq _ _ tauAnti1 (by omega)
      · exact syncStep_anti_of_gt _ _ tauAnti2 (by omega)
      · exact syncStep_anti_of_gt _ _ tauAnti3 (by omega)
    · rcases exCoord_eq' k with rfl | rfl | rfl | rfl | rfl
      · exact syncStep_coord_of_ge _ _ tauCoord0 (by omega)
      · exact syncStep_coord_of_eq _ _ tauCoord1 (by omega)
      · exact syncStep_coord_of_lt _ _ tauCoord2 (by omega)
      · exact syncStep_coord_of_lt _ _ tauCoord3 (by omega)
      · exact syncStep_coord_of_lt _ _ tauCoord4 (by omega)
  · have hne := ((isEquilibrium_iff_isSyncEquilibrium_and_ne_ceil sec8BetaSpurious0).mp heq).2
      ⟨1, by decide⟩
    rw [h10, tauCoord1, Int.ceil_natCast] at hne
    exact hne rfl
  · ext k
    · rcases exAnti_eq' k with rfl | rfl | rfl | rfl
      · exact syncStep_anti_of_le _ _ tauAnti0 (by omega)
      · exact syncStep_anti_of_gt _ _ tauAnti1 (by omega)
      · exact syncStep_anti_of_gt _ _ tauAnti2 (by omega)
      · exact syncStep_anti_of_gt _ _ tauAnti3 (by omega)
    · rcases exCoord_eq' k with rfl | rfl | rfl | rfl | rfl
      · exact syncStep_coord_of_ge _ _ tauCoord0 (by omega)
      · exact syncStep_coord_of_ge _ _ tauCoord1 (by omega)
      · exact syncStep_coord_of_eq _ _ tauCoord2 (by omega)
      · exact syncStep_coord_of_lt _ _ tauCoord3 (by omega)
      · exact syncStep_coord_of_lt _ _ tauCoord4 (by omega)
  · have hne := ((isEquilibrium_iff_isSyncEquilibrium_and_ne_ceil sec8BetaSpurious1).mp heq).2
      ⟨2, by decide⟩
    rw [h14, tauCoord2, Int.ceil_natCast] at hne
    exact hne rfl

end Papers.arxiv_2202_00223
