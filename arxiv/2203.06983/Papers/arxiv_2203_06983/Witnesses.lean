module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Bold, Marc Goerigk, "A faster exact
   method for solving the robust multi-mode resource-constrained project scheduling problem",
   arXiv:2203.06983, https://arxiv.org/abs/2203.06983. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_06983.CompactFormulation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Non-Vacuity Witnesses and Source Discrepancy Counterexamples

This module provides concrete intended-domain non-vacuity witnesses and compiling
source-discrepancy counterexamples for Matthew Bold and Marc Goerigk, *A faster exact method for
solving the robust multi-mode resource-constrained project scheduling problem* (`arXiv:2203.06983`),
in Lean with standard axioms:

1. **Concrete multi-mode robust MRCPSP witness (`sampleRobustMRCPSPInstance`)**:
   an instance with `numActivities = 3` non-dummy activities (`5` vertices total), genuine
   multi-mode choices (`numModes 1 = 2`, `numModes 2 = 2`), strictly positive nominal durations and
   maximum deviations on all non-dummy activities, renewable resource availability `R 0 = 4`,
   non-renewable budget `R' 0 = 4`, and robustness budget `gamma = 1`. We verify:
   - joint satisfiability of `IsNonRenewableFeasible`, `IsSufficientSelection` (with nontrivial
     arc set `sampleSelection = {(2, 3)}`), and `IsCompactFeasible` (`sampleCompactSolution`);
   - non-degeneracy of resource constraints: the empty extension `∅` admits the forbidden
     antichain `{2, 3}` under every mode selection, mode `sampleBadMode` violates
     `IsNonRenewableFeasible`, and mode `sampleAltMode` is non-renewable feasible yet strictly
     suboptimal (`8 ≤ worstCaseMakespan`);
   - exact objective evaluations `worstCaseMakespan = 7`, `robustMRCPSPOpt = 7`, and
     `compactOpt = 7`.
2. **Discrepancy 1 counterexample (`paper.tex:142`, Eq. (11))**:
   on `sampleRobustMRCPSPInstance` (which admits the optimal `IsCompactFeasible` solution
   `sampleCompactSolution`), both the verbatim printed formulation `IsCompactFeasibleRaw` and the
   repaired-non-renewable formulation retaining equality `y_{ij} = y_{ip} + y_{pj} - 1` are
   infeasible.
3. **Discrepancy 2 counterexample (`paper.tex:147`, Eq. (16))**:
   `nonrenewableErratumInstance` (`numActivities = 2`, `numNonRenewable = 1`, `R' 0 = 3`, each
   non-dummy activity consuming `2 ≤ 3` individually so total consumption is `4 > 3`) satisfies
   every standing hypothesis of `MRCPSPInstance`, admits no non-renewable feasible mode selection
   and no `IsCompactFeasibleMinimal` (hence no `IsCompactFeasible`) solution, yet admits an
   explicit `nonrenewableErratumSolution` satisfying `IsCompactFeasiblePerActivity` (isolating the
   verbatim per-activity non-renewable inequality alongside the repaired `≥` transitivity cuts).

## Main declarations

- `Papers.arxiv_2203_06983.sampleRobustMRCPSPInstance`,
  `Papers.arxiv_2203_06983.sampleMode`,
  `Papers.arxiv_2203_06983.sampleAltMode`,
  `Papers.arxiv_2203_06983.sampleBadMode`,
  `Papers.arxiv_2203_06983.sampleSelection`,
  `Papers.arxiv_2203_06983.sampleCompactSolution`
- `Papers.arxiv_2203_06983.sampleMode_isNonRenewableFeasible`,
  `Papers.arxiv_2203_06983.sampleAltMode_isNonRenewableFeasible`,
  `Papers.arxiv_2203_06983.sampleBadMode_not_isNonRenewableFeasible`,
  `Papers.arxiv_2203_06983.sampleSelection_isSufficientSelection`,
  `Papers.arxiv_2203_06983.sample_empty_isForbiddenSet`,
  `Papers.arxiv_2203_06983.sample_empty_not_isSufficientSelection`,
  `Papers.arxiv_2203_06983.sampleCompactSolution_isCompactFeasible`,
  `Papers.arxiv_2203_06983.sample_worstCaseMakespan_eq`,
  `Papers.arxiv_2203_06983.sample_altMode_worstCaseMakespan_ge`,
  `Papers.arxiv_2203_06983.sample_robustMRCPSPOpt_eq`,
  `Papers.arxiv_2203_06983.sample_compactOpt_eq`
- `Papers.arxiv_2203_06983.sample_not_exists_isCompactFeasibleRaw`,
  `Papers.arxiv_2203_06983.not_exists_transEq_minimal_on_sample`,
  `Papers.arxiv_2203_06983.not_exists_transEq_feasible_on_sample`
- `Papers.arxiv_2203_06983.IsCompactFeasiblePerActivity`,
  `Papers.arxiv_2203_06983.IsCompactFeasible.toPerActivity`,
  `Papers.arxiv_2203_06983.nonrenewableErratumInstance`,
  `Papers.arxiv_2203_06983.nonrenewableErratumSolution`,
  `Papers.arxiv_2203_06983.nonrenewableErratum_not_isNonRenewableFeasible`,
  `Papers.arxiv_2203_06983.nonrenewableErratum_infeasible`,
  `Papers.arxiv_2203_06983.nonrenewableErratum_not_exists_isCompactFeasibleMinimal`,
  `Papers.arxiv_2203_06983.nonrenewableErratum_not_exists_isCompactFeasible`,
  `Papers.arxiv_2203_06983.nonrenewableErratum_isCompactFeasiblePerActivity`,
  `Papers.arxiv_2203_06983.nonrenewableErratum_not_exists_isCompactFeasibleRaw`

## Source correspondence

- `paper.tex`, Section 2:
  multi-mode activity network, forbidden sets, sufficient selections, budgeted uncertainty set,
  and two-stage robust makespan (`sampleRobustMRCPSPInstance` and its optimality proofs).
- `paper.tex`, Section 3:
  compact MILP solution verification (`sampleCompactSolution_isCompactFeasible`) and exactness
  (`sample_compactOpt_eq`, `sample_robustMRCPSPOpt_eq`).

## Formalization Notes

- In `paper.tex:142` (Eq. (11)),
  the three-index transitivity cut uses `=` (`y_{ij} = y_{ip} + y_{pj} - 1`) instead of `≥`,
  making even the non-renewable-repaired compact model infeasible on `sampleRobustMRCPSPInstance`
  (`not_exists_transEq_feasible_on_sample`), despite `sampleRobustMRCPSPInstance` admitting an
  optimal `IsCompactFeasible` solution (`sampleCompactSolution_isCompactFeasible`).
- In `paper.tex:147` (Eq. (16)),
  the non-renewable constraint omits `\sum_{i ∈ V}` and quantifies `∀ i ∈ V`, testing only
  per-activity bounds rather than project-wide consumption (`nonrenewableErratum_infeasible` vs.
  `nonrenewableErratum_isCompactFeasiblePerActivity`). Both Eq. (11) and Eq. (16) are also
  incorporated by reference into the Benders master problem in Section 4 (`paper.tex:176`).
-/

public section

open Finset Function Relation

namespace Papers.arxiv_2203_06983

section Helpers

private lemma sum_fin_eq_one {n : ℕ} (f : Fin n → ℝ) (hn : n = 1) :
    ∑ m, f m = f ⟨0, by omega⟩ := by
  have hcast : ∑ m : Fin n, f m = ∑ m : Fin 1, f (Fin.cast hn.symm m) :=
    Fintype.sum_equiv (finCongr hn) _ _ fun _ ↦ rfl
  rw [hcast, Fin.sum_univ_one]; rfl

private lemma sum_fin_eq_two {n : ℕ} (f : Fin n → ℝ) (hn : n = 2) :
    ∑ m, f m = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  have hcast : ∑ m : Fin n, f m = ∑ m : Fin 2, f (Fin.cast hn.symm m) :=
    Fintype.sum_equiv (finCongr hn) _ _ fun _ ↦ rfl
  rw [hcast, Fin.sum_univ_two]; rfl

private lemma sup'_fin_eq_one {n : ℕ} {hne : (Finset.univ : Finset (Fin n)).Nonempty}
    (f : Fin n → ℝ) (hn : n = 1) :
    (Finset.univ : Finset (Fin n)).sup' hne f = f ⟨0, by omega⟩ := by
  refine le_antisymm (Finset.sup'_le _ _ fun m _ ↦ ?_) (Finset.le_sup' f (Finset.mem_univ _))
  have hm : m = ⟨0, by omega⟩ := Fin.ext (by omega)
  rw [hm]

private lemma sup'_fin_eq_two {n : ℕ} {hne : (Finset.univ : Finset (Fin n)).Nonempty}
    (f : Fin n → ℝ) (hn : n = 2) :
    (Finset.univ : Finset (Fin n)).sup' hne f = max (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) := by
  refine le_antisymm (Finset.sup'_le _ _ fun m _ ↦ ?_)
    (max_le (Finset.le_sup' f (Finset.mem_univ _)) (Finset.le_sup' f (Finset.mem_univ _)))
  have hm2 : m.1 < 2 := hn ▸ m.2
  rcases (by omega : m.1 = 0 ∨ m.1 = 1) with h0 | h1
  · have hm : m = ⟨0, by omega⟩ := Fin.ext h0
    rw [hm]; exact le_max_left _ _
  · have hm : m = ⟨1, by omega⟩ := Fin.ext h1
    rw [hm]; exact le_max_right _ _

private lemma transGen_of_isChain_getElem {V : Type*} {G : Digraph V} :
    ∀ (l : List V), l.IsChain G.Adj → ∀ i j : ℕ, ∀ (hij : i < j) (hj : j < l.length),
      TransGen G.Adj (l[i]'(Nat.lt_trans hij hj)) (l[j]'hj)
  | [], _, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | [_], _, _, _, _, hj => by simp at hj; omega
  | a :: b :: rest, hchain, i, j, hij, hj => by
    have hab := (List.isChain_cons_cons.mp hchain).1
    have hbc := (List.isChain_cons_cons.mp hchain).2
    rcases i with _ | i
    · rcases j with _ | j
      · exact absurd hij (Nat.lt_irrefl 0)
      · rcases j with _ | j
        · exact TransGen.single hab
        · exact TransGen.head hab (transGen_of_isChain_getElem (b :: rest) hbc 0 (j + 1)
            (Nat.succ_pos _) (by simpa using hj))
    · rcases j with _ | j
      · exact absurd hij (Nat.not_lt_zero _)
      · exact transGen_of_isChain_getElem (b :: rest) hbc i j (Nat.succ_lt_succ_iff.mp hij)
          (by simpa using hj)

end Helpers

section SampleWitness

/-- Concrete non-degenerate multi-mode robust MRCPSP instance with `3` non-dummy activities,
multi-mode choices on activities `1` and `2`, renewable availability `R 0 = 4`, non-renewable
budget `R' 0 = 4`, and robustness budget `gamma = 1`. -/
def sampleRobustMRCPSPInstance : MRCPSPInstance where
  numActivities := 3
  numModes i := match i.1 with | 1 => 2 | 2 => 2 | _ => 1
  numModes_pos i := by fin_cases i <;> decide
  numModes_source := rfl
  numModes_sink := rfl
  dBar i m :=
    ((if i.1 = 1 then if m.1 = 0 then 3 else 1
      else if i.1 = 2 then if m.1 = 0 then 2 else 6
      else if i.1 = 3 then 2 else 0 : ℕ) : ℝ)
  dHat i m :=
    ((if i.1 = 1 then if m.1 = 0 then 2 else 1
      else if i.1 = 2 then if m.1 = 0 then 1 else 2
      else if i.1 = 3 then 2 else 0 : ℕ) : ℝ)
  dBar_nonneg _ _ := Nat.cast_nonneg _
  dHat_nonneg _ _ := Nat.cast_nonneg _
  dBar_pos_nonDummy i hi0 hi4 _ := by
    have h1 : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
    have h4 : i.1 ≠ 4 := fun h ↦ hi4 (Fin.ext h)
    exact Nat.cast_pos.mpr (by split_ifs <;> omega)
  dBar_source _ := by norm_num
  dHat_source _ := by norm_num
  dBar_sink _ := by norm_num [Fin.last]
  dHat_sink _ := by norm_num [Fin.last]
  numRenewable := 1
  r i m _ :=
    ((if i.1 = 1 then 1 else if i.1 = 2 then if m.1 = 0 then 3 else 2
      else if i.1 = 3 then 3 else 4 : ℕ) : ℝ)
  R _ := 4
  r_nonneg _ _ _ := Nat.cast_nonneg _
  R_nonneg _ := by norm_num
  r_source _ _ := by norm_num
  r_sink _ _ := by norm_num [Fin.last]
  numNonRenewable := 1
  r' i m _ :=
    ((if i.1 = 1 then if m.1 = 0 then 1 else 3
      else if i.1 = 2 then if m.1 = 0 then 2 else 1
      else if i.1 = 3 then 1 else 0 : ℕ) : ℝ)
  R' _ := 4
  r'_nonneg _ _ _ := Nat.cast_nonneg _
  R'_nonneg _ := by norm_num
  r'_source _ _ := by norm_num
  r'_sink _ _ := by norm_num [Fin.last]
  E :=
    ⟨fun i j ↦
      (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨
        (i = 2 ∧ j = 4) ∨ (i = 3 ∧ j = 4)⟩
  E_acyclic := by
    refine Digraph.isAcyclic_iff_exists_linearOrder.mpr ⟨inferInstance, fun u v h ↦ ?_⟩
    fin_cases u <;> fin_cases v <;> simp_all
  E_source_reach i hi := by
    have h01 : (0 : Fin 5) = 0 ∧ (1 : Fin 5) = 1 := ⟨rfl, rfl⟩
    have h02 : (0 : Fin 5) = 0 ∧ (2 : Fin 5) = 2 := ⟨rfl, rfl⟩
    have h13 : (1 : Fin 5) = 1 ∧ (3 : Fin 5) = 3 := ⟨rfl, rfl⟩
    have h24 : (2 : Fin 5) = 2 ∧ (4 : Fin 5) = 4 := ⟨rfl, rfl⟩
    fin_cases i
    · exact (hi rfl).elim
    · exact TransGen.single (Or.inl h01)
    · exact TransGen.single (Or.inr (Or.inl h02))
    · refine TransGen.tail ?_ (Or.inr (Or.inr (Or.inl h13))); exact TransGen.single (Or.inl h01)
    · refine TransGen.tail ?_ (Or.inr (Or.inr (Or.inr (Or.inl h24))))
      exact TransGen.single (Or.inr (Or.inl h02))
  E_reach_sink i hi := by
    have h02 : (0 : Fin 5) = 0 ∧ (2 : Fin 5) = 2 := ⟨rfl, rfl⟩
    have h13 : (1 : Fin 5) = 1 ∧ (3 : Fin 5) = 3 := ⟨rfl, rfl⟩
    have h24 : (2 : Fin 5) = 2 ∧ (4 : Fin 5) = 4 := ⟨rfl, rfl⟩
    have h34 : (3 : Fin 5) = 3 ∧ (4 : Fin 5) = 4 := ⟨rfl, rfl⟩
    fin_cases i
    · refine TransGen.tail ?_ (Or.inr (Or.inr (Or.inr (Or.inl h24))))
      exact TransGen.single (Or.inr (Or.inl h02))
    · refine TransGen.tail ?_ (Or.inr (Or.inr (Or.inr (Or.inr h34))))
      exact TransGen.single (Or.inr (Or.inr (Or.inl h13)))
    · exact TransGen.single (Or.inr (Or.inr (Or.inr (Or.inl h24))))
    · exact TransGen.single (Or.inr (Or.inr (Or.inr (Or.inr h34))))
    · exact (hi rfl).elim
  gamma := 1

/-- Optimal mode selection `(0, 0, 0)` on `sampleRobustMRCPSPInstance`. -/
def sampleMode : ModeSelection sampleRobustMRCPSPInstance :=
  fun i ↦ ⟨0, sampleRobustMRCPSPInstance.numModes_pos i⟩

/-- Second non-renewable feasible mode selection `(0, 1, 0)` on `sampleRobustMRCPSPInstance`. -/
def sampleAltMode : ModeSelection sampleRobustMRCPSPInstance :=
  fun i ↦
    if h : i.1 = 2 then ⟨1, by dsimp [sampleRobustMRCPSPInstance]; rw [h]; decide⟩
    else ⟨0, sampleRobustMRCPSPInstance.numModes_pos i⟩

/-- Fast but non-renewable infeasible mode selection `(1, 0, 0)` on `sampleRobustMRCPSPInstance`.
-/
def sampleBadMode : ModeSelection sampleRobustMRCPSPInstance :=
  fun i ↦
    if h : i.1 = 1 then ⟨1, by dsimp [sampleRobustMRCPSPInstance]; rw [h]; decide⟩
    else ⟨0, sampleRobustMRCPSPInstance.numModes_pos i⟩

/-- Nontrivial sufficient selection `{(2, 3)}` resolving the renewable resource conflict between
activities `2` and `3` on `sampleRobustMRCPSPInstance`. -/
def sampleSelection :
    Set (Fin (sampleRobustMRCPSPInstance.numActivities + 2) ×
      Fin (sampleRobustMRCPSPInstance.numActivities + 2)) :=
  {(2, 3)}

lemma sampleSelection_def : sampleSelection = {(2, 3)} := by rfl

private lemma fin5_cases (i : Fin (sampleRobustMRCPSPInstance.numActivities + 2)) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by fin_cases i <;> tauto

private def sampleK0 : Fin sampleRobustMRCPSPInstance.numRenewable := ⟨0, Nat.one_pos⟩
private def sampleK'0 : Fin sampleRobustMRCPSPInstance.numNonRenewable := ⟨0, Nat.one_pos⟩

private lemma sample_source_eq : sampleRobustMRCPSPInstance.source = 0 := rfl
private lemma sample_sink_eq : sampleRobustMRCPSPInstance.sink = 4 := rfl
private lemma sample_val0 : (0 : Fin (sampleRobustMRCPSPInstance.numActivities + 2)).1 = 0 := rfl
private lemma sample_val1 : (1 : Fin (sampleRobustMRCPSPInstance.numActivities + 2)).1 = 1 := rfl
private lemma sample_val2 : (2 : Fin (sampleRobustMRCPSPInstance.numActivities + 2)).1 = 2 := rfl
private lemma sample_val3 : (3 : Fin (sampleRobustMRCPSPInstance.numActivities + 2)).1 = 3 := rfl
private lemma sample_val4 : (4 : Fin (sampleRobustMRCPSPInstance.numActivities + 2)).1 = 4 := rfl

private lemma sample_sum_fin5 (g : Fin (sampleRobustMRCPSPInstance.numActivities + 2) → ℝ) :
    ∑ i, g i = g 0 + g 1 + g 2 + g 3 + g 4 :=
  Fin.sum_univ_five g

private def sampleDBarNat (i m : ℕ) : ℕ :=
  if i = 1 then if m = 0 then 3 else 1
  else if i = 2 then if m = 0 then 2 else 6 else if i = 3 then 2 else 0
private def sampleDHatNat (i m : ℕ) : ℕ :=
  if i = 1 then if m = 0 then 2 else 1
  else if i = 2 then if m = 0 then 1 else 2 else if i = 3 then 2 else 0
private def sampleRNat (i m : ℕ) : ℕ :=
  if i = 1 then 1 else if i = 2 then if m = 0 then 3 else 2 else if i = 3 then 3 else 4
private def sampleRPrimeNat (i m : ℕ) : ℕ :=
  if i = 1 then if m = 0 then 1 else 3
  else if i = 2 then if m = 0 then 2 else 1 else if i = 3 then 1 else 0

private lemma sample_nm0 : sampleRobustMRCPSPInstance.numModes 0 = 1 := rfl
private lemma sample_nm1 : sampleRobustMRCPSPInstance.numModes 1 = 2 := rfl
private lemma sample_nm2 : sampleRobustMRCPSPInstance.numModes 2 = 2 := rfl
private lemma sample_nm3 : sampleRobustMRCPSPInstance.numModes 3 = 1 := rfl
private lemma sample_nm4 : sampleRobustMRCPSPInstance.numModes 4 = 1 := rfl

private lemma sample_dBar_eq (i : Fin (sampleRobustMRCPSPInstance.numActivities + 2))
    (m : Fin (sampleRobustMRCPSPInstance.numModes i)) :
    sampleRobustMRCPSPInstance.dBar i m = (sampleDBarNat i.1 m.1 : ℝ) := rfl
private lemma sample_dHat_eq (i : Fin (sampleRobustMRCPSPInstance.numActivities + 2))
    (m : Fin (sampleRobustMRCPSPInstance.numModes i)) :
    sampleRobustMRCPSPInstance.dHat i m = (sampleDHatNat i.1 m.1 : ℝ) := rfl
private lemma sample_r_eq (i : Fin (sampleRobustMRCPSPInstance.numActivities + 2))
    (m : Fin (sampleRobustMRCPSPInstance.numModes i))
    (k : Fin sampleRobustMRCPSPInstance.numRenewable) :
    sampleRobustMRCPSPInstance.r i m k = (sampleRNat i.1 m.1 : ℝ) := rfl
private lemma sample_r'_eq (i : Fin (sampleRobustMRCPSPInstance.numActivities + 2))
    (m : Fin (sampleRobustMRCPSPInstance.numModes i))
    (k : Fin sampleRobustMRCPSPInstance.numNonRenewable) :
    sampleRobustMRCPSPInstance.r' i m k = (sampleRPrimeNat i.1 m.1 : ℝ) := rfl

private lemma sampleE_lt {u v : Fin (sampleRobustMRCPSPInstance.numActivities + 2)}
    (h : sampleRobustMRCPSPInstance.E.Adj u v) : u < v := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Fin.lt_def.mpr Nat.zero_lt_one
  · exact Fin.lt_def.mpr (by change 0 < 2; decide)
  · exact Fin.lt_def.mpr (by change 1 < 3; decide)
  · exact Fin.lt_def.mpr (by change 2 < 4; decide)
  · exact Fin.lt_def.mpr (by change 3 < 4; decide)

private lemma sampleE_reflTransGen_le {u v : Fin (sampleRobustMRCPSPInstance.numActivities + 2)}
    (h : ReflTransGen sampleRobustMRCPSPInstance.E.Adj u v) : u ≤ v := by
  induction h with
  | refl => exact le_rfl
  | tail _ hadj ih => exact ih.trans (sampleE_lt hadj).le

private lemma sample_E_2_eq (w : Fin (sampleRobustMRCPSPInstance.numActivities + 2))
    (h : sampleRobustMRCPSPInstance.E.Adj 2 w) : w = 4 := by
  rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
  · have hv := congrArg Fin.val h; change 2 = 0 at hv; omega
  · have hv := congrArg Fin.val h; change 2 = 0 at hv; omega
  · have hv := congrArg Fin.val h; change 2 = 1 at hv; omega
  · rfl
  · have hv := congrArg Fin.val h; change 2 = 3 at hv; omega

private lemma sample_E_1_eq (w : Fin (sampleRobustMRCPSPInstance.numActivities + 2))
    (h : sampleRobustMRCPSPInstance.E.Adj 1 w) : w = 3 := by
  rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · have hv := congrArg Fin.val h; change 1 = 0 at hv; omega
  · have hv := congrArg Fin.val h; change 1 = 0 at hv; omega
  · rfl
  · have hv := congrArg Fin.val h; change 1 = 2 at hv; omega
  · have hv := congrArg Fin.val h; change 1 = 3 at hv; omega

/-- `sampleMode` satisfies the project-wide non-renewable resource constraint `1 + 2 + 1 = 4 ≤ 4`.
-/
theorem sampleMode_isNonRenewableFeasible :
    IsNonRenewableFeasible sampleRobustMRCPSPInstance sampleMode := by
  rw [isNonRenewableFeasible_iff]; intro k; fin_cases k
  change ∑ i, sampleRobustMRCPSPInstance.r' i (sampleMode i) sampleK'0 ≤ 4
  rw [sample_sum_fin5]
  simp only [sample_r'_eq, sample_val0, sample_val1, sample_val2, sample_val3, sample_val4]
  norm_num [sampleMode, sampleRPrimeNat]

/-- `sampleAltMode` is also non-renewable feasible (`1 + 1 + 1 = 3 ≤ 4`). -/
theorem sampleAltMode_isNonRenewableFeasible :
    IsNonRenewableFeasible sampleRobustMRCPSPInstance sampleAltMode := by
  rw [isNonRenewableFeasible_iff]; intro k; fin_cases k
  change ∑ i, sampleRobustMRCPSPInstance.r' i (sampleAltMode i) sampleK'0 ≤ 4
  rw [sample_sum_fin5]
  simp only [sample_r'_eq, sample_val0, sample_val1, sample_val2, sample_val3, sample_val4]
  have h0 : (sampleAltMode 0).1 = 0 := rfl
  have h1 : (sampleAltMode 1).1 = 0 := rfl
  have h2 : (sampleAltMode 2).1 = 1 := rfl
  have h3 : (sampleAltMode 3).1 = 0 := rfl
  have h4 : (sampleAltMode 4).1 = 0 := rfl
  rw [h0, h1, h2, h3, h4]; norm_num [sampleRPrimeNat]

/-- `sampleBadMode` violates the non-renewable budget (`3 + 2 + 1 = 6 > 4`), proving that the
non-renewable resource constraint genuinely eliminates faster mode combinations. -/
theorem sampleBadMode_not_isNonRenewableFeasible :
    ¬ IsNonRenewableFeasible sampleRobustMRCPSPInstance sampleBadMode := by
  rw [isNonRenewableFeasible_iff]; intro h
  have h0 := h sampleK'0
  change ∑ i, sampleRobustMRCPSPInstance.r' i (sampleBadMode i) sampleK'0 ≤ 4 at h0
  rw [sample_sum_fin5] at h0
  simp only [sample_r'_eq, sample_val0, sample_val1, sample_val2, sample_val3, sample_val4] at h0
  have hb0 : (sampleBadMode 0).1 = 0 := rfl
  have hb1 : (sampleBadMode 1).1 = 1 := rfl
  have hb2 : (sampleBadMode 2).1 = 0 := rfl
  have hb3 : (sampleBadMode 3).1 = 0 := rfl
  have hb4 : (sampleBadMode 4).1 = 0 := rfl
  rw [hb0, hb1, hb2, hb3, hb4] at h0; norm_num [sampleRPrimeNat] at h0

private lemma sampleExt_lt {u v : Fin (sampleRobustMRCPSPInstance.numActivities + 2)}
    (h : (extNetwork sampleRobustMRCPSPInstance sampleSelection).Adj u v) : u < v := by
  rw [extNetwork_adj, sampleSelection_def, Set.mem_singleton_iff] at h
  rcases h with hE | hX
  · exact sampleE_lt hE
  · rcases Prod.ext_iff.mp hX with ⟨rfl, rfl⟩
    exact Fin.lt_def.mpr (by rw [sample_val2, sample_val3]; decide)

private lemma sampleExt_acyclic :
    (extNetwork sampleRobustMRCPSPInstance sampleSelection).IsAcyclic :=
  Digraph.isAcyclic_iff_exists_linearOrder.mpr ⟨inferInstance, fun _ _ h ↦ sampleExt_lt h⟩

private lemma sampleExt_reflTransGen_le
    {u v : Fin (sampleRobustMRCPSPInstance.numActivities + 2)}
    (h : ReflTransGen (extNetwork sampleRobustMRCPSPInstance sampleSelection).Adj u v) :
    u ≤ v := by
  induction h with
  | refl => exact le_rfl
  | tail _ hadj ih => exact ih.trans (sampleExt_lt hadj).le

/-- `sampleSelection = {(2, 3)}` is a sufficient selection for `sampleMode`. -/
theorem sampleSelection_isSufficientSelection :
    IsSufficientSelection sampleRobustMRCPSPInstance sampleMode sampleSelection := by
  rw [isSufficientSelection_iff]
  refine ⟨?_, sampleExt_acyclic, fun F hF ↦ ?_⟩
  · intro p hp
    rw [sampleSelection_def, Set.mem_singleton_iff] at hp
    rw [hp]
    intro h23
    have h4 := sample_E_2_eq 3 h23
    have hv := congrArg Fin.val h4; rw [sample_val3, sample_val4] at hv; omega
  · have hEG : sampleRobustMRCPSPInstance.E ≤
        extNetwork sampleRobustMRCPSPInstance sampleSelection := le_extNetwork _ _
    have hsrc : (0 : Fin (sampleRobustMRCPSPInstance.numActivities + 2)) ∉ F := by
      rw [← sample_source_eq]; exact hF.source_notMem hEG
    have hsnk : (4 : Fin (sampleRobustMRCPSPInstance.numActivities + 2)) ∉ F := by
      rw [← sample_sink_eq]; exact hF.sink_notMem hEG
    have h23 : ¬ ((2 : Fin (sampleRobustMRCPSPInstance.numActivities + 2)) ∈ F ∧
        (3 : Fin (sampleRobustMRCPSPInstance.numActivities + 2)) ∈ F) := by
      rintro ⟨h2, h3⟩; refine hF.1 2 h2 3 h3 (.single ?_)
      rw [extNetwork_adj, sampleSelection_def]; exact Or.inr rfl
    obtain ⟨_, k, hk⟩ := (isForbiddenSet_iff sampleRobustMRCPSPInstance sampleMode _ F).mp hF
    fin_cases k
    have hR : sampleRobustMRCPSPInstance.R ⟨0, by decide⟩ = 4 := rfl
    have hk' : 4 < ∑ i ∈ F, (sampleRNat i.1 0 : ℝ) := by
      rw [hR] at hk; simpa [sample_r_eq, sampleMode] using hk
    by_cases h2 : (2 : Fin (sampleRobustMRCPSPInstance.numActivities + 2)) ∈ F
    · have h3 : (3 : Fin (sampleRobustMRCPSPInstance.numActivities + 2)) ∉ F :=
        fun h3 ↦ h23 ⟨h2, h3⟩
      have hsub : F ⊆ {1, 2} := by
        intro x hx; rcases fin5_cases x with rfl | rfl | rfl | rfl | rfl <;>
          first | exact (hsrc hx).elim | exact (h3 hx).elim | exact (hsnk hx).elim | simp
      have hne12 : (1 : Fin (sampleRobustMRCPSPInstance.numActivities + 2)) ≠ 2 := by
        intro h; have hv := congrArg Fin.val h; rw [sample_val1, sample_val2] at hv; omega
      have hle : ∑ i ∈ F, (sampleRNat i.1 0 : ℝ) ≤ 4 := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub
          fun _ _ _ ↦ Nat.cast_nonneg _).trans_eq ?_
        rw [Finset.sum_pair hne12, sample_val1, sample_val2]; norm_num [sampleRNat]
      linarith
    · have hsub : F ⊆ {1, 3} := by
        intro x hx; rcases fin5_cases x with rfl | rfl | rfl | rfl | rfl <;>
          first | exact (hsrc hx).elim | exact (h2 hx).elim | exact (hsnk hx).elim | simp
      have hne13 : (1 : Fin (sampleRobustMRCPSPInstance.numActivities + 2)) ≠ 3 := by
        intro h; have hv := congrArg Fin.val h; rw [sample_val1, sample_val3] at hv; omega
      have hle : ∑ i ∈ F, (sampleRNat i.1 0 : ℝ) ≤ 4 := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub
          fun _ _ _ ↦ Nat.cast_nonneg _).trans_eq ?_
        rw [Finset.sum_pair hne13, sample_val1, sample_val3]; norm_num [sampleRNat]
      linarith

/-- For every mode selection `m`, `{2, 3}` is a forbidden set in the unextended precedence
network `extNetwork sampleRobustMRCPSPInstance ∅`. -/
theorem sample_empty_isForbiddenSet (m : ModeSelection sampleRobustMRCPSPInstance) :
    IsForbiddenSet sampleRobustMRCPSPInstance m
      (extNetwork sampleRobustMRCPSPInstance ∅) {2, 3} := by
  rw [extNetwork_empty, isForbiddenSet_iff]
  refine ⟨?_, ⟨sampleK0, ?_⟩⟩
  · intro a ha b hb hab
    have h23 : ¬ TransGen sampleRobustMRCPSPInstance.E.Adj 2 3 := by
      intro h; obtain ⟨w, h2w, hw3⟩ := TransGen.head'_iff.mp h
      obtain rfl := sample_E_2_eq w h2w
      have h43 := sampleE_reflTransGen_le hw3
      rw [Fin.le_def, sample_val4, sample_val3] at h43; omega
    have h32 : ¬ TransGen sampleRobustMRCPSPInstance.E.Adj 3 2 := by
      intro h; have h32' := sampleE_reflTransGen_le h.to_reflTransGen
      rw [Fin.le_def, sample_val3, sample_val2] at h32'; omega
    rcases Finset.mem_insert.mp ha with rfl | ha' <;>
      rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact sampleRobustMRCPSPInstance.E_acyclic 2 hab
    · rw [Finset.mem_singleton] at hb'; subst hb'; exact h23 hab
    · rw [Finset.mem_singleton] at ha'; subst ha'; exact h32 hab
    · rw [Finset.mem_singleton] at ha' hb'; subst ha' hb'
      exact sampleRobustMRCPSPInstance.E_acyclic 3 hab
  · have hne23 : (2 : Fin (sampleRobustMRCPSPInstance.numActivities + 2)) ≠ 3 := by
      intro h; have hv := congrArg Fin.val h; rw [sample_val2, sample_val3] at hv; omega
    rw [Finset.sum_pair hne23, sample_r_eq, sample_r_eq, sample_val2, sample_val3]
    have hm2 : 2 ≤ (sampleRNat 2 (m 2).1 : ℝ) := by
      have hm2_lt : (m 2).1 < 2 := (m 2).2
      have h01 : (m 2).1 = 0 ∨ (m 2).1 = 1 := by omega
      have hnat : 2 ≤ sampleRNat 2 (m 2).1 := by rcases h01 with h | h <;> rw [h] <;> decide
      exact_mod_cast hnat
    have hm3 : (sampleRNat 3 (m 3).1 : ℝ) = 3 := by exact_mod_cast (rfl : sampleRNat 3 (m 3).1 = 3)
    have hR : sampleRobustMRCPSPInstance.R sampleK0 = 4 := rfl
    linarith

/-- The empty arc extension `∅` is not a sufficient selection for any mode selection on
`sampleRobustMRCPSPInstance`. -/
theorem sample_empty_not_isSufficientSelection (m : ModeSelection sampleRobustMRCPSPInstance) :
    ¬ IsSufficientSelection sampleRobustMRCPSPInstance m ∅ :=
  fun hX ↦ hX.not_isForbiddenSet {2, 3} (sample_empty_isForbiddenSet m)

/-- Explicit compact MILP solution witnessing `IsCompactFeasible` on `sampleRobustMRCPSPInstance`
with worst-case sink start time `S 4 1 = 7`. -/
def sampleCompactSolution : CompactSolution sampleRobustMRCPSPInstance where
  S i γ :=
    ((match i.1, γ.1 with | 3, 0 => 3 | 3, _ => 5 | 4, 0 => 5 | 4, _ => 7 | _, _ => 0 : ℕ) : ℝ)
  y i j :=
    if (i.1 == 0 && j.1 != 0) || ((i.1 == 1 || i.1 == 2) && (j.1 == 3 || j.1 == 4)) ||
        (i.1 == 3 && j.1 == 4) || (i.1 == 4 && j.1 == 4)
    then 1 else 0
  f i j _ :=
    ((match i.1, j.1 with
      | 0, 1 => 1 | 0, 2 => 3 | 1, 4 => 1 | 2, 3 => 3 | 3, 4 => 3 | _, _ => 0 : ℕ) : ℝ)
  x _ m := if m.1 = 0 then 1 else 0

private def sampleSNat (i γ : ℕ) : ℕ :=
  match i, γ with | 3, 0 => 3 | 3, _ => 5 | 4, 0 => 5 | 4, _ => 7 | _, _ => 0

private def sampleYBool (i j : ℕ) : Bool :=
  (i == 0 && j != 0) || ((i == 1 || i == 2) && (j == 3 || j == 4)) ||
    (i == 3 && j == 4) || (i == 4 && j == 4)

private def sampleFNat (i j : ℕ) : ℕ :=
  match i, j with | 0, 1 => 1 | 0, 2 => 3 | 1, 4 => 1 | 2, 3 => 3 | 3, 4 => 3 | _, _ => 0

private lemma sample_S_eq (i : Fin (sampleRobustMRCPSPInstance.numActivities + 2))
    (γ : Fin (sampleRobustMRCPSPInstance.gamma + 1)) :
    sampleCompactSolution.S i γ = (sampleSNat i.1 γ.1 : ℝ) := rfl

private lemma sample_y_eq (i j : Fin (sampleRobustMRCPSPInstance.numActivities + 2)) :
    sampleCompactSolution.y i j = if sampleYBool i.1 j.1 then 1 else 0 := rfl

private lemma sample_f_eq (i j : Fin (sampleRobustMRCPSPInstance.numActivities + 2))
    (k : Fin sampleRobustMRCPSPInstance.numRenewable) :
    sampleCompactSolution.f i j k = (sampleFNat i.1 j.1 : ℝ) := rfl

private lemma sample_numModes_le_two (i : Fin (sampleRobustMRCPSPInstance.numActivities + 2)) :
    sampleRobustMRCPSPInstance.numModes i ≤ 2 := by
  rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
    (dsimp [sampleRobustMRCPSPInstance]; decide)

private lemma sampleBigN_eq : bigN sampleRobustMRCPSPInstance = 17 := by
  rw [bigN_def, sample_sum_fin5]
  have s0 : (Finset.univ : Finset (Fin (sampleRobustMRCPSPInstance.numModes 0))).sup'
      ⟨⟨0, sampleRobustMRCPSPInstance.numModes_pos 0⟩, Finset.mem_univ _⟩
      (fun m ↦ sampleRobustMRCPSPInstance.dBar 0 m + sampleRobustMRCPSPInstance.dHat 0 m) = 0 :=
    (sup'_fin_eq_one _ sample_nm0).trans (by
      rw [sample_dBar_eq, sample_dHat_eq, sample_val0]; norm_num [sampleDBarNat, sampleDHatNat])
  have s1 : (Finset.univ : Finset (Fin (sampleRobustMRCPSPInstance.numModes 1))).sup'
      ⟨⟨0, sampleRobustMRCPSPInstance.numModes_pos 1⟩, Finset.mem_univ _⟩
      (fun m ↦ sampleRobustMRCPSPInstance.dBar 1 m + sampleRobustMRCPSPInstance.dHat 1 m) = 5 :=
    (sup'_fin_eq_two _ sample_nm1).trans (by
      rw [sample_dBar_eq, sample_dBar_eq, sample_dHat_eq, sample_dHat_eq, sample_val1]
      norm_num [sampleDBarNat, sampleDHatNat])
  have s2 : (Finset.univ : Finset (Fin (sampleRobustMRCPSPInstance.numModes 2))).sup'
      ⟨⟨0, sampleRobustMRCPSPInstance.numModes_pos 2⟩, Finset.mem_univ _⟩
      (fun m ↦ sampleRobustMRCPSPInstance.dBar 2 m + sampleRobustMRCPSPInstance.dHat 2 m) = 8 :=
    (sup'_fin_eq_two _ sample_nm2).trans (by
      rw [sample_dBar_eq, sample_dBar_eq, sample_dHat_eq, sample_dHat_eq, sample_val2]
      norm_num [sampleDBarNat, sampleDHatNat])
  have s3 : (Finset.univ : Finset (Fin (sampleRobustMRCPSPInstance.numModes 3))).sup'
      ⟨⟨0, sampleRobustMRCPSPInstance.numModes_pos 3⟩, Finset.mem_univ _⟩
      (fun m ↦ sampleRobustMRCPSPInstance.dBar 3 m + sampleRobustMRCPSPInstance.dHat 3 m) = 4 :=
    (sup'_fin_eq_one _ sample_nm3).trans (by
      rw [sample_dBar_eq, sample_dHat_eq, sample_val3]; norm_num [sampleDBarNat, sampleDHatNat])
  have s4 : (Finset.univ : Finset (Fin (sampleRobustMRCPSPInstance.numModes 4))).sup'
      ⟨⟨0, sampleRobustMRCPSPInstance.numModes_pos 4⟩, Finset.mem_univ _⟩
      (fun m ↦ sampleRobustMRCPSPInstance.dBar 4 m + sampleRobustMRCPSPInstance.dHat 4 m) = 0 :=
    (sup'_fin_eq_one _ sample_nm4).trans (by
      rw [sample_dBar_eq, sample_dHat_eq, sample_val4]; norm_num [sampleDBarNat, sampleDHatNat])
  rw [s0, s1, s2, s3, s4]; norm_num

private lemma sampleYBool_trans : ∀ i j p : Fin 5,
    sampleYBool i.1 p.1 = true → sampleYBool p.1 j.1 = true → sampleYBool i.1 j.1 = true := by
  decide
private lemma sampleYBool_antisym : ∀ i j : Fin 5, i < j →
    (sampleYBool i.1 j.1 && sampleYBool j.1 i.1) = false := by decide
private lemma sampleNat_bigN_bound : ∀ i : Fin 5, ∀ m γ : Fin 2,
    sampleSNat i.1 γ.1 + (sampleDBarNat i.1 m.1 + sampleDHatNat i.1 m.1) ≤ 17 := by decide
private lemma sampleNat_nom_bound : ∀ i j : Fin 5, ∀ γ : Fin 2, sampleYBool i.1 j.1 = true →
    sampleSNat i.1 γ.1 + sampleDBarNat i.1 0 ≤ sampleSNat j.1 γ.1 := by decide
private lemma sampleNat_nom_mono : ∀ i j : Fin 5, ∀ γ : Fin 2, sampleYBool i.1 j.1 = true →
    sampleSNat i.1 γ.1 ≤ sampleSNat j.1 γ.1 := by decide
private lemma sampleNat_dev_bound : ∀ i j : Fin 5, ∀ γ : Fin 1, sampleYBool i.1 j.1 = true →
    sampleSNat i.1 γ.1 + (sampleDBarNat i.1 0 + sampleDHatNat i.1 0) ≤
      sampleSNat j.1 (γ.1 + 1) := by decide
private lemma sampleNat_dev_mono : ∀ i j : Fin 5, ∀ γ : Fin 1, sampleYBool i.1 j.1 = true →
    sampleSNat i.1 γ.1 ≤ sampleSNat j.1 (γ.1 + 1) := by decide
private lemma sampleNat_f_cap : ∀ i j : Fin 5,
    sampleFNat i.1 j.1 ≤ min (sampleRNat i.1 0) (sampleRNat j.1 0) := by decide
private lemma sampleNat_f_zero_of_not_y : ∀ i j : Fin 5,
    sampleYBool i.1 j.1 = false → sampleFNat i.1 j.1 = 0 := by decide
private lemma sampleNat_f_in : ∀ j : Fin 5, j ≠ 0 →
    ∑ i ∈ Finset.univ.erase (4 : Fin 5), sampleFNat i.1 j.1 = sampleRNat j.1 0 := by decide
private lemma sampleNat_f_out : ∀ i : Fin 5, i ≠ 4 →
    ∑ j ∈ Finset.univ.erase (0 : Fin 5), sampleFNat i.1 j.1 = sampleRNat i.1 0 := by decide

private lemma sample_sum_r_mul_x (j : Fin (sampleRobustMRCPSPInstance.numActivities + 2)) :
    ∑ m, sampleRobustMRCPSPInstance.r j m sampleK0 * sampleCompactSolution.x j m =
      (sampleRNat j.1 0 : ℝ) := by
  rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl
  · exact (sum_fin_eq_one _ sample_nm0).trans
      (by rw [sample_r_eq, sample_val0]; simp [sampleCompactSolution])
  · exact (sum_fin_eq_two _ sample_nm1).trans
      (by rw [sample_r_eq, sample_r_eq, sample_val1]; simp [sampleCompactSolution])
  · exact (sum_fin_eq_two _ sample_nm2).trans
      (by rw [sample_r_eq, sample_r_eq, sample_val2]; simp [sampleCompactSolution])
  · exact (sum_fin_eq_one _ sample_nm3).trans
      (by rw [sample_r_eq, sample_val3]; simp [sampleCompactSolution])
  · exact (sum_fin_eq_one _ sample_nm4).trans
      (by rw [sample_r_eq, sample_val4]; simp [sampleCompactSolution])

/-- `sampleCompactSolution` satisfies full repaired compact MILP feasibility
`IsCompactFeasible` on `sampleRobustMRCPSPInstance`. -/
theorem sampleCompactSolution_isCompactFeasible :
    IsCompactFeasible sampleRobustMRCPSPInstance sampleCompactSolution := by
  rw [isCompactFeasible_iff]
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · simp [sampleCompactSolution, sample_source_eq]
  · intro i j m γ
    rw [sampleBigN_eq, sample_dBar_eq, sample_S_eq, sample_S_eq, sample_y_eq]
    have hm_lt : m.1 < 2 := lt_of_lt_of_le m.2 (sample_numModes_le_two i)
    have hBig : (sampleSNat i.1 γ.1 : ℝ) +
        ((sampleDBarNat i.1 m.1 : ℝ) + (sampleDHatNat i.1 m.1 : ℝ)) ≤ 17 := by
      exact_mod_cast sampleNat_bigN_bound i ⟨m.1, hm_lt⟩ γ
    have hx_le : sampleCompactSolution.x i m ≤ 1 := by
      dsimp only [sampleCompactSolution]; split_ifs <;> norm_num
    have hSj : (0 : ℝ) ≤ sampleSNat j.1 γ.1 := Nat.cast_nonneg _
    have hdBar_nonneg : (0 : ℝ) ≤ sampleDBarNat i.1 m.1 := Nat.cast_nonneg _
    split_ifs with hy
    · simp only [sub_self, mul_zero, sub_zero]
      by_cases hm0 : m.1 = 0
      · have hx1 : sampleCompactSolution.x i m = 1 := by simp [sampleCompactSolution, hm0]
        rw [hx1, mul_one, hm0]
        have hle : (sampleSNat i.1 γ.1 : ℝ) + (sampleDBarNat i.1 0 : ℝ) ≤ sampleSNat j.1 γ.1 := by
          exact_mod_cast sampleNat_nom_bound i j γ hy
        linarith
      · have hx0 : sampleCompactSolution.x i m = 0 := by simp [sampleCompactSolution, hm0]
        rw [hx0, mul_zero]
        have hle : (sampleSNat i.1 γ.1 : ℝ) ≤ sampleSNat j.1 γ.1 := by
          exact_mod_cast sampleNat_nom_mono i j γ hy
        linarith
    · simp only [sub_zero, mul_one]
      have hmul : (sampleDBarNat i.1 m.1 : ℝ) * sampleCompactSolution.x i m ≤
          sampleDBarNat i.1 m.1 := by
        simpa using mul_le_mul_of_nonneg_left hx_le hdBar_nonneg
      linarith
  · intro i j m γ
    rw [sampleBigN_eq, sample_dBar_eq, sample_dHat_eq, sample_S_eq, sample_S_eq, sample_y_eq]
    have hm_lt : m.1 < 2 := lt_of_lt_of_le m.2 (sample_numModes_le_two i)
    have hBig : (sampleSNat i.1 γ.castSucc.1 : ℝ) +
        ((sampleDBarNat i.1 m.1 : ℝ) + (sampleDHatNat i.1 m.1 : ℝ)) ≤ 17 := by
      exact_mod_cast sampleNat_bigN_bound i ⟨m.1, hm_lt⟩ γ.castSucc
    have hx_le : sampleCompactSolution.x i m ≤ 1 := by
      dsimp only [sampleCompactSolution]; split_ifs <;> norm_num
    have hSj : (0 : ℝ) ≤ sampleSNat j.1 γ.succ.1 := Nat.cast_nonneg _
    have hd_nonneg : (0 : ℝ) ≤ (sampleDBarNat i.1 m.1 : ℝ) + sampleDHatNat i.1 m.1 :=
      add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    split_ifs with hy
    · simp only [sub_self, mul_zero, sub_zero]
      by_cases hm0 : m.1 = 0
      · have hx1 : sampleCompactSolution.x i m = 1 := by simp [sampleCompactSolution, hm0]
        rw [hx1, mul_one, hm0, Fin.val_succ, Fin.val_castSucc]
        have hle : (sampleSNat i.1 γ.1 : ℝ) +
            ((sampleDBarNat i.1 0 : ℝ) + sampleDHatNat i.1 0) ≤ sampleSNat j.1 (γ.1 + 1) := by
          exact_mod_cast sampleNat_dev_bound i j γ hy
        linarith
      · have hx0 : sampleCompactSolution.x i m = 0 := by simp [sampleCompactSolution, hm0]
        rw [hx0, mul_zero, Fin.val_succ, Fin.val_castSucc]
        have hle : (sampleSNat i.1 γ.1 : ℝ) ≤ sampleSNat j.1 (γ.1 + 1) := by
          exact_mod_cast sampleNat_dev_mono i j γ hy
        linarith
    · simp only [sub_zero, mul_one]
      have hmul : ((sampleDBarNat i.1 m.1 : ℝ) + sampleDHatNat i.1 m.1) *
          sampleCompactSolution.x i m ≤
          (sampleDBarNat i.1 m.1 : ℝ) + sampleDHatNat i.1 m.1 := by
        simpa using mul_le_mul_of_nonneg_left hx_le hd_nonneg
      linarith
  · intro i j hij
    rw [sample_y_eq]
    have hyb : sampleYBool i.1 j.1 = true := by
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    simp [hyb]
  · rw [sample_sink_eq, sample_y_eq]
    have h44 : sampleYBool (4 : Fin (sampleRobustMRCPSPInstance.numActivities + 2)).1
        (4 : Fin (sampleRobustMRCPSPInstance.numActivities + 2)).1 = true := rfl
    rw [h44]; simp
  · intro i j k _ _
    fin_cases k
    change sampleCompactSolution.f i j sampleK0 ≤
      flowCapP sampleRobustMRCPSPInstance i j sampleK0 * sampleCompactSolution.y i j
    rw [sample_f_eq, sample_y_eq]
    split_ifs with hy
    · rw [mul_one]
      refine le_trans ?_ (min_r_le_flowCapP sampleRobustMRCPSPInstance sampleMode i j sampleK0)
      rw [sample_r_eq, sample_r_eq]
      exact_mod_cast sampleNat_f_cap i j
    · rw [mul_zero]
      have hf0 : sampleFNat i.1 j.1 = 0 :=
        sampleNat_f_zero_of_not_y i j (Bool.eq_false_iff.mpr hy)
      simp [hf0]
  · intro j k hj
    fin_cases k
    change ∑ i ∈ Finset.univ.erase sampleRobustMRCPSPInstance.sink,
        sampleCompactSolution.f i j sampleK0 =
      ∑ m, sampleRobustMRCPSPInstance.r j m sampleK0 * sampleCompactSolution.x j m
    rw [sample_sink_eq, sample_sum_r_mul_x j]
    simp only [sample_f_eq]; rw [← Nat.cast_sum]
    rw [sample_source_eq] at hj
    exact_mod_cast sampleNat_f_in j hj
  · intro i k hi
    fin_cases k
    change ∑ j ∈ Finset.univ.erase sampleRobustMRCPSPInstance.source,
        sampleCompactSolution.f i j sampleK0 =
      ∑ m, sampleRobustMRCPSPInstance.r i m sampleK0 * sampleCompactSolution.x i m
    rw [sample_source_eq, sample_sum_r_mul_x i]
    simp only [sample_f_eq]; rw [← Nat.cast_sum]
    rw [sample_sink_eq] at hi
    exact_mod_cast sampleNat_f_out i hi
  · intro i
    rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl
    · exact (sum_fin_eq_one _ sample_nm0).trans (by simp [sampleCompactSolution])
    · exact (sum_fin_eq_two _ sample_nm1).trans (by simp [sampleCompactSolution])
    · exact (sum_fin_eq_two _ sample_nm2).trans (by simp [sampleCompactSolution])
    · exact (sum_fin_eq_one _ sample_nm3).trans (by simp [sampleCompactSolution])
    · exact (sum_fin_eq_one _ sample_nm4).trans (by simp [sampleCompactSolution])
  · intro k
    fin_cases k
    change ∑ i, ∑ m,
        sampleRobustMRCPSPInstance.r' i m sampleK'0 * sampleCompactSolution.x i m ≤ 4
    rw [sample_sum_fin5]
    have s0 : ∑ m, sampleRobustMRCPSPInstance.r' 0 m sampleK'0 * sampleCompactSolution.x 0 m =
        (sampleRPrimeNat 0 0 : ℝ) := (sum_fin_eq_one _ sample_nm0).trans (by
      rw [sample_r'_eq, sample_val0]; simp [sampleCompactSolution])
    have s1 : ∑ m, sampleRobustMRCPSPInstance.r' 1 m sampleK'0 * sampleCompactSolution.x 1 m =
        (sampleRPrimeNat 1 0 : ℝ) := (sum_fin_eq_two _ sample_nm1).trans (by
      rw [sample_r'_eq, sample_r'_eq, sample_val1]; simp [sampleCompactSolution])
    have s2 : ∑ m, sampleRobustMRCPSPInstance.r' 2 m sampleK'0 * sampleCompactSolution.x 2 m =
        (sampleRPrimeNat 2 0 : ℝ) := (sum_fin_eq_two _ sample_nm2).trans (by
      rw [sample_r'_eq, sample_r'_eq, sample_val2]; simp [sampleCompactSolution])
    have s3 : ∑ m, sampleRobustMRCPSPInstance.r' 3 m sampleK'0 * sampleCompactSolution.x 3 m =
        (sampleRPrimeNat 3 0 : ℝ) := (sum_fin_eq_one _ sample_nm3).trans (by
      rw [sample_r'_eq, sample_val3]; simp [sampleCompactSolution])
    have s4 : ∑ m, sampleRobustMRCPSPInstance.r' 4 m sampleK'0 * sampleCompactSolution.x 4 m =
        (sampleRPrimeNat 4 0 : ℝ) := (sum_fin_eq_one _ sample_nm4).trans (by
      rw [sample_r'_eq, sample_val4]; simp [sampleCompactSolution])
    rw [s0, s1, s2, s3, s4]; norm_num [sampleRPrimeNat]
  · intro i γ; rw [sample_S_eq]; exact Nat.cast_nonneg _
  · intro i j; rw [sample_y_eq]; split_ifs <;> simp
  · intro i j k; rw [sample_f_eq]; exact Nat.cast_nonneg _
  · intro i m; dsimp [sampleCompactSolution]; split_ifs <;> simp
  · intro i j hij
    have ha := sampleYBool_antisym i j hij
    rw [sample_y_eq, sample_y_eq]
    split_ifs with h1 h2
    · exfalso; simp [h1, h2] at ha
    all_goals norm_num
  · rw [isCompactTransitive_iff]
    intro i j p _ _ _
    rw [sample_y_eq, sample_y_eq, sample_y_eq]
    split_ifs with h1 h2 h3
    · norm_num
    · exact absurd (sampleYBool_trans i j p h1 h2) h3
    all_goals norm_num

private lemma samplePath_0134_mem
    {X : Set (Fin (sampleRobustMRCPSPInstance.numActivities + 2) ×
      Fin (sampleRobustMRCPSPInstance.numActivities + 2))} :
    ∃ P : DirectedPath (extNetwork sampleRobustMRCPSPInstance X)
      sampleRobustMRCPSPInstance.source sampleRobustMRCPSPInstance.sink,
      P.tailVertices = {0, 1, 3} := by
  have hE : sampleRobustMRCPSPInstance.E ≤ extNetwork sampleRobustMRCPSPInstance X :=
    le_extNetwork _ _
  have hchain : ([0, 1, 3, 4] : List (Fin (sampleRobustMRCPSPInstance.numActivities + 2))).IsChain
      (extNetwork sampleRobustMRCPSPInstance X).Adj := by
    refine List.isChain_cons_cons.mpr ⟨hE (Or.inl ⟨rfl, rfl⟩), ?_⟩
    refine List.isChain_cons_cons.mpr ⟨hE (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), ?_⟩
    exact List.isChain_cons_cons.mpr ⟨hE (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))),
      List.isChain_singleton _⟩
  let P : DirectedPath (extNetwork sampleRobustMRCPSPInstance X)
      sampleRobustMRCPSPInstance.source sampleRobustMRCPSPInstance.sink :=
    ⟨[0, 1, 3, 4], by decide, rfl, rfl, hchain, by decide⟩
  refine ⟨P, ?_⟩
  change ([0, 1, 3, 4] :
    List (Fin (sampleRobustMRCPSPInstance.numActivities + 2))).dropLast.toFinset = {0, 1, 3}
  decide

private lemma samplePath_024_mem
    {X : Set (Fin (sampleRobustMRCPSPInstance.numActivities + 2) ×
      Fin (sampleRobustMRCPSPInstance.numActivities + 2))} :
    ∃ P : DirectedPath (extNetwork sampleRobustMRCPSPInstance X)
      sampleRobustMRCPSPInstance.source sampleRobustMRCPSPInstance.sink,
      P.tailVertices = {0, 2} := by
  have hE : sampleRobustMRCPSPInstance.E ≤ extNetwork sampleRobustMRCPSPInstance X :=
    le_extNetwork _ _
  have hchain : ([0, 2, 4] : List (Fin (sampleRobustMRCPSPInstance.numActivities + 2))).IsChain
      (extNetwork sampleRobustMRCPSPInstance X).Adj := by
    refine List.isChain_cons_cons.mpr ⟨hE (Or.inr (Or.inl ⟨rfl, rfl⟩)), ?_⟩
    exact List.isChain_cons_cons.mpr ⟨hE (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))),
      List.isChain_singleton _⟩
  let P : DirectedPath (extNetwork sampleRobustMRCPSPInstance X)
      sampleRobustMRCPSPInstance.source sampleRobustMRCPSPInstance.sink :=
    ⟨[0, 2, 4], by decide, rfl, rfl, hchain, by decide⟩
  refine ⟨P, ?_⟩
  change ([0, 2, 4] : List (Fin (sampleRobustMRCPSPInstance.numActivities + 2))).dropLast.toFinset =
    {0, 2}
  decide

private lemma sampleExt_not_transGen_12 :
    ¬ TransGen (extNetwork sampleRobustMRCPSPInstance sampleSelection).Adj 1 2 := by
  intro h; obtain ⟨w, h1w, hw2⟩ := TransGen.head'_iff.mp h
  have hw : w = 3 := by
    rw [extNetwork_adj, sampleSelection_def, Set.mem_singleton_iff] at h1w
    rcases h1w with hE | hX
    · exact sample_E_1_eq w hE
    · have hv := congrArg (fun p : Fin (sampleRobustMRCPSPInstance.numActivities + 2) ×
          Fin (sampleRobustMRCPSPInstance.numActivities + 2) ↦ p.1.1) hX
      rw [sample_val1, sample_val2] at hv; omega
  subst hw
  have h32 := sampleExt_reflTransGen_le hw2
  rw [Fin.le_def, sample_val3, sample_val2] at h32; omega

private lemma sampleExt_not_transGen_21 :
    ¬ TransGen (extNetwork sampleRobustMRCPSPInstance sampleSelection).Adj 2 1 := by
  intro h; have h21 := sampleExt_reflTransGen_le h.to_reflTransGen
  rw [Fin.le_def, sample_val2, sample_val1] at h21; omega

/-- The worst-case makespan of `(sampleMode, sampleSelection)` on `sampleRobustMRCPSPInstance`
equals `7`. -/
theorem sample_worstCaseMakespan_eq :
    worstCaseMakespan sampleRobustMRCPSPInstance sampleMode sampleSelection = 7 := by
  have hG := worstCaseMakespan_eq_isGreatest_path_binary
    sampleRobustMRCPSPInstance sampleMode sampleExt_acyclic
  apply le_antisymm
  · obtain ⟨⟨P, D, _, hDcard, hmk⟩, -⟩ := hG
    rw [hmk]
    have h4 : (4 : Fin (sampleRobustMRCPSPInstance.numActivities + 2)) ∉ P.tailVertices := by
      rw [← sample_sink_eq]; exact P.target_notMem_tailVertices
    have hnot12 :
        ¬ ((1 : Fin (sampleRobustMRCPSPInstance.numActivities + 2)) ∈ P.tailVertices ∧
          (2 : Fin (sampleRobustMRCPSPInstance.numActivities + 2)) ∈ P.tailVertices) := by
      rintro ⟨h1, h2⟩
      have h1_mem : (1 : Fin (sampleRobustMRCPSPInstance.numActivities + 2)) ∈ P.vertices := by
        rw [DirectedPath.tailVertices_def, List.mem_toFinset] at h1
        exact List.dropLast_subset _ h1
      have h2_mem : (2 : Fin (sampleRobustMRCPSPInstance.numActivities + 2)) ∈ P.vertices := by
        rw [DirectedPath.tailVertices_def, List.mem_toFinset] at h2
        exact List.dropLast_subset _ h2
      rcases List.mem_iff_getElem.mp h1_mem with ⟨i1, hi1, h1v⟩
      rcases List.mem_iff_getElem.mp h2_mem with ⟨i2, hi2, h2v⟩
      rcases lt_trichotomy i1 i2 with hlt | heq | hgt
      · have htr := transGen_of_isChain_getElem P.vertices P.isChain i1 i2 hlt hi2
        rw [h1v, h2v] at htr; exact sampleExt_not_transGen_12 htr
      · subst heq; rw [h2v] at h1v
        have hv := congrArg Fin.val h1v; rw [sample_val1, sample_val2] at hv; omega
      · have htr := transGen_of_isChain_getElem P.vertices P.isChain i2 i1 hgt hi1
        rw [h2v, h1v] at htr; exact sampleExt_not_transGen_21 htr
    have hD2 : ∑ i ∈ D, sampleRobustMRCPSPInstance.dHat i (sampleMode i) ≤ 2 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hDcard with h0 | h1
      · rw [Finset.card_eq_zero.mp h0]; norm_num
      · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
        rw [Finset.sum_singleton, sample_dHat_eq]
        rcases fin5_cases x with rfl | rfl | rfl | rfl | rfl
        · rw [sample_val0]; norm_num [sampleMode, sampleDHatNat]
        · rw [sample_val1]; norm_num [sampleMode, sampleDHatNat]
        · rw [sample_val2]; norm_num [sampleMode, sampleDHatNat]
        · rw [sample_val3]; norm_num [sampleMode, sampleDHatNat]
        · rw [sample_val4]; norm_num [sampleMode, sampleDHatNat]
    by_cases h1 : (1 : Fin (sampleRobustMRCPSPInstance.numActivities + 2)) ∈ P.tailVertices
    · have h2 : (2 : Fin (sampleRobustMRCPSPInstance.numActivities + 2)) ∉ P.tailVertices :=
        fun h2 ↦ hnot12 ⟨h1, h2⟩
      have hsub : P.tailVertices ⊆ {0, 1, 3} := by
        intro x hx; rcases fin5_cases x with rfl | rfl | rfl | rfl | rfl <;>
          first | exact (h2 hx).elim | exact (h4 hx).elim | simp
      have hbar : ∑ i ∈ P.tailVertices, sampleRobustMRCPSPInstance.dBar i (sampleMode i) ≤ 5 := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦
          sampleRobustMRCPSPInstance.dBar_nonneg i (sampleMode i)).trans_eq ?_
        have hne01 : (0 : Fin (sampleRobustMRCPSPInstance.numActivities + 2)) ∉
            ({1, 3} : Finset (Fin (sampleRobustMRCPSPInstance.numActivities + 2))) := by
          intro h; rcases Finset.mem_insert.mp h with h' | h'
          · have hv := congrArg Fin.val h'; rw [sample_val0, sample_val1] at hv; omega
          · rw [Finset.mem_singleton] at h'
            have hv := congrArg Fin.val h'; rw [sample_val0, sample_val3] at hv; omega
        have hne13 : (1 : Fin (sampleRobustMRCPSPInstance.numActivities + 2)) ≠ 3 := by
          intro h; have hv := congrArg Fin.val h; rw [sample_val1, sample_val3] at hv; omega
        rw [Finset.sum_insert hne01, Finset.sum_pair hne13]
        simp only [sample_dBar_eq, sample_val0, sample_val1, sample_val3]
        norm_num [sampleMode, sampleDBarNat]
      linarith
    · have hsub : P.tailVertices ⊆ {0, 2, 3} := by
        intro x hx; rcases fin5_cases x with rfl | rfl | rfl | rfl | rfl <;>
          first | exact (h1 hx).elim | exact (h4 hx).elim | simp
      have hbar : ∑ i ∈ P.tailVertices, sampleRobustMRCPSPInstance.dBar i (sampleMode i) ≤ 4 := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦
          sampleRobustMRCPSPInstance.dBar_nonneg i (sampleMode i)).trans_eq ?_
        have hne02 : (0 : Fin (sampleRobustMRCPSPInstance.numActivities + 2)) ∉
            ({2, 3} : Finset (Fin (sampleRobustMRCPSPInstance.numActivities + 2))) := by
          intro h; rcases Finset.mem_insert.mp h with h' | h'
          · have hv := congrArg Fin.val h'; rw [sample_val0, sample_val2] at hv; omega
          · rw [Finset.mem_singleton] at h'
            have hv := congrArg Fin.val h'; rw [sample_val0, sample_val3] at hv; omega
        have hne23 : (2 : Fin (sampleRobustMRCPSPInstance.numActivities + 2)) ≠ 3 := by
          intro h; have hv := congrArg Fin.val h; rw [sample_val2, sample_val3] at hv; omega
        rw [Finset.sum_insert hne02, Finset.sum_pair hne23]
        simp only [sample_dBar_eq, sample_val0, sample_val2, sample_val3]
        norm_num [sampleMode, sampleDBarNat]
      linarith
  · obtain ⟨P, hP⟩ := samplePath_0134_mem (X := sampleSelection)
    have hDsub :
        ({1} : Finset (Fin (sampleRobustMRCPSPInstance.numActivities + 2))) ⊆ P.tailVertices := by
      rw [hP]; simp
    have hmem := hG.2 ⟨P, {1}, hDsub, by decide, rfl⟩
    rw [hP, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      Finset.sum_singleton] at hmem
    simp only [sample_dBar_eq, sample_dHat_eq, sample_val0, sample_val1, sample_val3] at hmem
    norm_num [sampleMode, sampleDBarNat, sampleDHatNat] at hmem; exact hmem

/-- Every sufficient selection for the alternative feasible mode `sampleAltMode` has worst-case
makespan at least `8`, proving `sampleMode` strictly outperforms `sampleAltMode`. -/
theorem sample_altMode_worstCaseMakespan_ge
    (X : Set (Fin (sampleRobustMRCPSPInstance.numActivities + 2) ×
      Fin (sampleRobustMRCPSPInstance.numActivities + 2)))
    (hX : IsSufficientSelection sampleRobustMRCPSPInstance sampleAltMode X) :
    8 ≤ worstCaseMakespan sampleRobustMRCPSPInstance sampleAltMode X := by
  have hG := worstCaseMakespan_eq_isGreatest_path_binary
    sampleRobustMRCPSPInstance sampleAltMode hX.isAcyclic
  obtain ⟨P, hP⟩ := samplePath_024_mem (X := X)
  have hDsub :
      ({2} : Finset (Fin (sampleRobustMRCPSPInstance.numActivities + 2))) ⊆ P.tailVertices := by
    rw [hP]; simp
  have hmem := hG.2 ⟨P, {2}, hDsub, by decide, rfl⟩
  rw [hP, Finset.sum_pair (by decide), Finset.sum_singleton] at hmem
  simp only [sample_dBar_eq, sample_dHat_eq, sample_val0, sample_val2] at hmem
  have hm2 : (sampleAltMode 2).1 = 1 := rfl
  have hm0 : (sampleAltMode 0).1 = 0 := rfl
  rw [hm0, hm2] at hmem; norm_num [sampleDBarNat, sampleDHatNat] at hmem; exact hmem

/-- The optimal two-stage robust MRCPSP makespan on `sampleRobustMRCPSPInstance` equals `7`. -/
theorem sample_robustMRCPSPOpt_eq :
    robustMRCPSPOpt sampleRobustMRCPSPInstance = 7 := by
  have hfeas : ∃ m X, IsNonRenewableFeasible sampleRobustMRCPSPInstance m ∧
      IsSufficientSelection sampleRobustMRCPSPInstance m X :=
    ⟨sampleMode, sampleSelection, sampleMode_isNonRenewableFeasible,
      sampleSelection_isSufficientSelection⟩
  obtain ⟨m, X, hm, hX, hmk, -⟩ := exists_optimal_robustMRCPSP sampleRobustMRCPSPInstance hfeas
  apply le_antisymm
  · rw [← sample_worstCaseMakespan_eq]
    exact (isLeast_robustMRCPSPOpt sampleRobustMRCPSPInstance hfeas).2
      ⟨sampleMode, sampleSelection, sampleMode_isNonRenewableFeasible,
        sampleSelection_isSufficientSelection, rfl⟩
  · have hm1 : m 1 = ⟨0, by decide⟩ := by
      by_contra hne
      have h1 : (m 1).1 = 1 := by
        have hlt : (m 1).1 < 2 := (m 1).2
        have hne0 : (m 1).1 ≠ 0 := fun h ↦ hne (Fin.ext h); omega
      have hnr := (isNonRenewableFeasible_iff sampleRobustMRCPSPInstance m).mp hm sampleK'0
      change ∑ i, sampleRobustMRCPSPInstance.r' i (m i) sampleK'0 ≤ 4 at hnr
      rw [sample_sum_fin5] at hnr
      simp only [sample_r'_eq, sample_val0, sample_val1, sample_val2, sample_val3, sample_val4]
        at hnr
      have h2_ge : 1 ≤ (sampleRPrimeNat 2 (m 2).1 : ℝ) := by
        have hlt : (m 2).1 < 2 := (m 2).2
        have hn : 1 ≤ sampleRPrimeNat 2 (m 2).1 := by
          have h01 : (m 2).1 = 0 ∨ (m 2).1 = 1 := by omega
          rcases h01 with h | h <;> rw [h] <;> decide
        exact_mod_cast hn
      have h0_eq : (sampleRPrimeNat 0 (m 0).1 : ℝ) = 0 :=
        by exact_mod_cast (rfl : sampleRPrimeNat 0 (m 0).1 = 0)
      have h1_eq : (sampleRPrimeNat 1 (m 1).1 : ℝ) = 3 := by
        have h1' : sampleRPrimeNat 1 (m 1).1 = 3 := by rw [h1]; decide
        exact_mod_cast h1'
      have h3_eq : (sampleRPrimeNat 3 (m 3).1 : ℝ) = 1 :=
        by exact_mod_cast (rfl : sampleRPrimeNat 3 (m 3).1 = 1)
      have h4_eq : (sampleRPrimeNat 4 (m 4).1 : ℝ) = 0 :=
        by exact_mod_cast (rfl : sampleRPrimeNat 4 (m 4).1 = 0)
      linarith
    have hG := worstCaseMakespan_eq_isGreatest_path_binary
      sampleRobustMRCPSPInstance m hX.isAcyclic
    have hm2_cases : (m 2).1 = 0 ∨ (m 2).1 = 1 := by
      have hlt : (m 2).1 < 2 := (m 2).2; omega
    rcases hm2_cases with hm2 | hm2
    · obtain ⟨P, hP⟩ := samplePath_0134_mem (X := X)
      have hDsub :
          ({1} : Finset (Fin (sampleRobustMRCPSPInstance.numActivities + 2))) ⊆ P.tailVertices := by
        rw [hP]; simp
      have hmem := hG.2 ⟨P, {1}, hDsub, by decide, rfl⟩
      rw [hP, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
        Finset.sum_singleton] at hmem
      simp only [sample_dBar_eq, sample_dHat_eq, sample_val0, sample_val1, sample_val3] at hmem
      have hm1v : (m 1).1 = 0 := congrArg Fin.val hm1; rw [hm1v] at hmem
      have h0d : (sampleDBarNat 0 (m 0).1 : ℝ) = 0 :=
        by exact_mod_cast (rfl : sampleDBarNat 0 (m 0).1 = 0)
      have h3d : (sampleDBarNat 3 (m 3).1 : ℝ) = 2 :=
        by exact_mod_cast (rfl : sampleDBarNat 3 (m 3).1 = 2)
      norm_num [sampleDBarNat, sampleDHatNat] at hmem; rw [hmk] at hmem; exact hmem
    · obtain ⟨P, hP⟩ := samplePath_024_mem (X := X)
      have hDsub :
          ({2} : Finset (Fin (sampleRobustMRCPSPInstance.numActivities + 2))) ⊆ P.tailVertices := by
        rw [hP]; simp
      have hmem := hG.2 ⟨P, {2}, hDsub, by decide, rfl⟩
      rw [hP, Finset.sum_pair (by decide), Finset.sum_singleton] at hmem
      simp only [sample_dBar_eq, sample_dHat_eq, sample_val0, sample_val2] at hmem
      rw [hm2] at hmem
      have h0d : (sampleDBarNat 0 (m 0).1 : ℝ) = 0 :=
        by exact_mod_cast (rfl : sampleDBarNat 0 (m 0).1 = 0)
      norm_num [sampleDBarNat, sampleDHatNat] at hmem; rw [hmk] at hmem; linarith

/-- The optimal objective value of the repaired compact MILP formulation on
`sampleRobustMRCPSPInstance` equals `7`. -/
theorem sample_compactOpt_eq :
    compactOpt sampleRobustMRCPSPInstance = 7 :=
  (compactOpt_eq_robustMRCPSPOpt sampleRobustMRCPSPInstance).trans sample_robustMRCPSPOpt_eq

end SampleWitness

section ErrataCounterexamples

/-- On `sampleRobustMRCPSPInstance`, which possesses a genuine `IsCompactFeasible` solution, the
verbatim printed MILP formulation `IsCompactFeasibleRaw` has no feasible solution. -/
theorem sample_not_exists_isCompactFeasibleRaw :
    ¬ ∃ sol : CompactSolution sampleRobustMRCPSPInstance,
      IsCompactFeasibleRaw sampleRobustMRCPSPInstance sol :=
  not_exists_isCompactFeasibleRaw_of_one_le_numActivities
    sampleRobustMRCPSPInstance (by decide)

/-- Even with the non-renewable resource constraint repaired (as in `IsCompactFeasibleMinimal`),
retaining equality `y_{ij} = y_{ip} + y_{pj} - 1` makes the compact MILP infeasible on
`sampleRobustMRCPSPInstance`. -/
theorem not_exists_transEq_minimal_on_sample :
    ¬ ∃ sol : CompactSolution sampleRobustMRCPSPInstance,
      IsCompactFeasibleMinimal sampleRobustMRCPSPInstance sol ∧
      ∀ i j p, i ≠ j → j ≠ p → i ≠ p → sol.y i j = sol.y i p + sol.y p j - 1 := by
  rintro ⟨sol, hmin, htrans⟩
  have hS10 : 0 ≤ sol.S 1 0 := hmin.S_nonneg 1 0
  have h13 : sol.y 1 3 = 1 := hmin.y_E 1 3 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have h34 : sol.y 3 4 = 1 := hmin.y_E 3 4 (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
  have hm1_one : sol.x 1 (modeOfCompact hmin 1) = 1 := x_modeOfCompact_eq_one hmin 1
  have hm3_one : sol.x 3 (modeOfCompact hmin 3) = 1 := x_modeOfCompact_eq_one hmin 3
  have hm4_one : sol.x 4 (modeOfCompact hmin 4) = 1 := x_modeOfCompact_eq_one hmin 4
  have hS13 : sol.S 1 0 + sampleRobustMRCPSPInstance.dBar 1 (modeOfCompact hmin 1) ≤ sol.S 3 0 := by
    have hbig := hmin.bigM_nom 1 3 (modeOfCompact hmin 1) 0; rw [h13, hm1_one] at hbig; linarith
  have hS34 : sol.S 3 0 + sampleRobustMRCPSPInstance.dBar 3 (modeOfCompact hmin 3) ≤ sol.S 4 0 := by
    have hbig := hmin.bigM_nom 3 4 (modeOfCompact hmin 3) 0; rw [h34, hm3_one] at hbig; linarith
  have hd1 : 0 < sampleRobustMRCPSPInstance.dBar 1 (modeOfCompact hmin 1) :=
    sampleRobustMRCPSPInstance.dBar_pos_nonDummy 1 (by decide) (by decide) _
  have hd3 : 0 ≤ sampleRobustMRCPSPInstance.dBar 3 (modeOfCompact hmin 3) :=
    sampleRobustMRCPSPInstance.dBar_nonneg 3 _
  have hy10 : sol.y 1 0 = 0 := by
    rcases hmin.y_binary 1 0 with h0 | h1
    · exact h0
    · exfalso; have hbig := hmin.bigM_nom 1 0 (modeOfCompact hmin 1) 0
      have hS0 : sol.S 0 0 = 0 := hmin.S_source; rw [h1, hm1_one, hS0] at hbig; linarith
  have hy41 : sol.y 4 1 = 0 := by
    rcases hmin.y_binary 4 1 with h0 | h1
    · exact h0
    · exfalso; have hbig := hmin.bigM_nom 4 1 (modeOfCompact hmin 4) 0
      have hd4 : sampleRobustMRCPSPInstance.dBar 4 (modeOfCompact hmin 4) = 0 :=
        sampleRobustMRCPSPInstance.dBar_sink _
      rw [h1, hm4_one, hd4] at hbig; linarith
  have heq := htrans 4 0 1 (by decide) (by decide) (by decide)
  rw [hy41, hy10] at heq
  rcases hmin.y_binary 4 0 with h0 | h1 <;> linarith

/-- Even on `IsCompactFeasibleCore sampleRobustMRCPSPInstance sol` (including two-index
antisymmetry and repaired non-renewable sums), retaining equality in three-index transitivity makes
the formulation infeasible. -/
theorem not_exists_transEq_feasible_on_sample :
    ¬ ∃ sol : CompactSolution sampleRobustMRCPSPInstance,
      IsCompactFeasibleCore sampleRobustMRCPSPInstance sol ∧
      ∀ i j p, i ≠ j → j ≠ p → i ≠ p → sol.y i j = sol.y i p + sol.y p j - 1 :=
  fun ⟨sol, hcore, htrans⟩ ↦
    not_exists_transEq_minimal_on_sample ⟨sol, hcore.toMinimal, htrans⟩

/-- Compact MILP feasibility predicate isolating the verbatim printed per-activity non-renewable
resource constraint alongside the repaired three-index transitivity inequalities. -/
structure IsCompactFeasiblePerActivity (inst : MRCPSPInstance)
    (sol : CompactSolution inst) : Prop where
  /-- Source starts at time `0` at delay level `0`. -/
  S_source : sol.S inst.source 0 = 0
  /-- Same-level big-M precedence constraints using nominal durations `dBar`. -/
  bigM_nom : ∀ i j (m : Fin (inst.numModes i)) (γ : Fin (inst.gamma + 1)),
    inst.dBar i m * sol.x i m - bigN inst * (1 - sol.y i j) ≤ sol.S j γ - sol.S i γ
  /-- Cross-level big-M precedence constraints using worst-case durations `dBar + dHat`. -/
  bigM_dev : ∀ i j (m : Fin (inst.numModes i)) (γ : Fin inst.gamma),
    (inst.dBar i m + inst.dHat i m) * sol.x i m - bigN inst * (1 - sol.y i j) ≤
      sol.S j γ.succ - sol.S i γ.castSucc
  /-- Original precedence arcs of `inst.E` are active in `sol.y`. -/
  y_E : ∀ i j, inst.E.Adj i j → sol.y i j = 1
  /-- Sink self-arc indicator is fixed to `1`. -/
  y_sink_sink : sol.y inst.sink inst.sink = 1
  /-- Two-index antisymmetry cuts `y_{ij} + y_{ji} ≤ 1` for `i < j`. -/
  y_antisym : ∀ i j, i < j → sol.y i j + sol.y j i ≤ 1
  /-- Repaired three-index transitivity inequalities `y_{ip} + y_{pj} - 1 ≤ y_{ij}`. -/
  y_trans : IsCompactTransitive inst sol
  /-- Renewable resource flow capacity constraints bounded by `flowCapP * y`. -/
  f_cap : ∀ i j k, i ≠ inst.sink → j ≠ inst.source →
    sol.f i j k ≤ flowCapP inst i j k * sol.y i j
  /-- Renewable resource inflow conservation at every non-source activity. -/
  f_in : ∀ j k, j ≠ inst.source →
    ∑ i ∈ Finset.univ.erase inst.sink, sol.f i j k = ∑ m, inst.r j m k * sol.x j m
  /-- Renewable resource outflow conservation at every non-sink activity. -/
  f_out : ∀ i k, i ≠ inst.sink →
    ∑ j ∈ Finset.univ.erase inst.source, sol.f i j k = ∑ m, inst.r i m k * sol.x i m
  /-- Each activity is assigned exactly one processing mode. -/
  x_sum : ∀ i, ∑ m, sol.x i m = 1
  /-- Verbatim printed per-activity non-renewable constraint without outer sum over `i`. -/
  nonrenewable_raw : ∀ i k, ∑ m, inst.r' i m k * sol.x i m ≤ inst.R' k
  /-- Start times are nonnegative. -/
  S_nonneg : ∀ i γ, 0 ≤ sol.S i γ
  /-- Precedence variables `y_{ij}` are binary in `{0, 1}`. -/
  y_binary : ∀ i j, sol.y i j = 0 ∨ sol.y i j = 1
  /-- Resource flows `f_{ijk}` are nonnegative. -/
  f_nonneg : ∀ i j k, 0 ≤ sol.f i j k
  /-- Mode variables `x_{im}` are binary in `{0, 1}`. -/
  x_binary : ∀ i m, sol.x i m = 0 ∨ sol.x i m = 1

/-- Every repaired `IsCompactFeasible` solution satisfies the weaker per-activity predicate
`IsCompactFeasiblePerActivity`. -/
theorem IsCompactFeasible.toPerActivity {inst : MRCPSPInstance} {sol : CompactSolution inst}
    (h : IsCompactFeasible inst sol) : IsCompactFeasiblePerActivity inst sol where
  S_source := h.toMinimal.S_source
  bigM_nom := h.toMinimal.bigM_nom
  bigM_dev := h.toMinimal.bigM_dev
  y_E := h.toMinimal.y_E
  y_sink_sink := h.toMinimal.y_sink_sink
  y_antisym := h.1.y_antisym
  y_trans := h.2
  f_cap := h.toMinimal.f_cap
  f_in := h.toMinimal.f_in
  f_out := h.toMinimal.f_out
  x_sum := h.toMinimal.x_sum
  nonrenewable_raw i k := by
    have hnonneg : ∀ j, 0 ≤ ∑ m, inst.r' j m k * sol.x j m := fun j ↦
      Finset.sum_nonneg fun m _ ↦ by
        refine mul_nonneg (inst.r'_nonneg j m k) ?_
        rcases h.toMinimal.x_binary j m with h0 | h1 <;> linarith
    exact (Finset.single_le_sum (fun j _ ↦ hnonneg j) (Finset.mem_univ i)).trans
      (h.toMinimal.nonrenewable k)
  S_nonneg := h.toMinimal.S_nonneg
  y_binary := h.toMinimal.y_binary
  f_nonneg := h.toMinimal.f_nonneg
  x_binary := h.toMinimal.x_binary

/-- Genuine `MRCPSPInstance` with `numActivities = 2` and non-renewable budget `R' 0 = 3` where
each non-dummy activity consumes `2 ≤ 3` individually while their combined project-wide usage is
`2 + 2 = 4 > 3`. -/
def nonrenewableErratumInstance : MRCPSPInstance where
  numActivities := 2
  numModes _ := 1
  numModes_pos _ := Nat.one_pos
  numModes_source := rfl
  numModes_sink := rfl
  dBar i _ := ((if i.1 = 1 ∨ i.1 = 2 then 1 else 0 : ℕ) : ℝ)
  dHat i _ := ((if i.1 = 1 ∨ i.1 = 2 then 1 else 0 : ℕ) : ℝ)
  dBar_nonneg _ _ := Nat.cast_nonneg _
  dHat_nonneg _ _ := Nat.cast_nonneg _
  dBar_pos_nonDummy i hi0 hi3 _ := by
    have h0 : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
    have h3 : i.1 ≠ 3 := fun h ↦ hi3 (Fin.ext h)
    exact Nat.cast_pos.mpr (by split_ifs <;> omega)
  dBar_source _ := by norm_num
  dHat_source _ := by norm_num
  dBar_sink _ := by norm_num [Fin.last]
  dHat_sink _ := by norm_num [Fin.last]
  numRenewable := 1
  r i _ _ := ((if i.1 = 1 ∨ i.1 = 2 then 1 else 2 : ℕ) : ℝ)
  R _ := 2
  r_nonneg _ _ _ := Nat.cast_nonneg _
  R_nonneg _ := by norm_num
  r_source _ _ := by norm_num
  r_sink _ _ := by norm_num [Fin.last]
  numNonRenewable := 1
  r' i _ _ := ((if i.1 = 1 ∨ i.1 = 2 then 2 else 0 : ℕ) : ℝ)
  R' _ := 3
  r'_nonneg _ _ _ := Nat.cast_nonneg _
  R'_nonneg _ := by norm_num
  r'_source _ _ := by norm_num
  r'_sink _ _ := by norm_num [Fin.last]
  E := ⟨fun i j ↦ i.1 + 1 = j.1⟩
  E_acyclic := by
    refine Digraph.isAcyclic_iff_exists_linearOrder.mpr
      ⟨inferInstance, fun u v h ↦ Fin.lt_def.mpr (by dsimp at h; omega)⟩
  E_source_reach i hi := by
    have h01 : (0 : Fin 4).1 + 1 = 1 := rfl
    have h12 : (1 : Fin 4).1 + 1 = 2 := rfl
    have h23 : (2 : Fin 4).1 + 1 = 3 := rfl
    fin_cases i
    · exact (hi rfl).elim
    · exact TransGen.single h01
    · refine TransGen.tail ?_ h12; exact TransGen.single h01
    · refine TransGen.tail (TransGen.tail ?_ h12) h23; exact TransGen.single h01
  E_reach_sink i hi := by
    have h01 : (0 : Fin 4).1 + 1 = 1 := rfl
    have h12 : (1 : Fin 4).1 + 1 = 2 := rfl
    have h23 : (2 : Fin 4).1 + 1 = 3 := rfl
    fin_cases i
    · refine TransGen.tail (TransGen.tail ?_ h12) h23; exact TransGen.single h01
    · refine TransGen.tail ?_ h23; exact TransGen.single h12
    · exact TransGen.single h23
    · exact (hi rfl).elim
  gamma := 1

/-- Explicit `CompactSolution` for `nonrenewableErratumInstance` satisfying all repaired compact
MILP constraints except project-wide non-renewable summation, while falsely passing the printed
per-activity constraint `nonrenewable_raw`. -/
def nonrenewableErratumSolution : CompactSolution nonrenewableErratumInstance where
  S i γ :=
    ((match i.1, γ.1 with | 2, 0 => 1 | 2, _ => 2 | 3, 0 => 2 | 3, _ => 3 | _, _ => 0 : ℕ) : ℝ)
  y i j := if (i.1 < j.1) || (i.1 == 3 && j.1 == 3) then 1 else 0
  f i j _ :=
    ((if (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 0 ∧ j.1 = 3) ∨
        (i.1 = 1 ∧ j.1 = 2) ∨ (i.1 = 2 ∧ j.1 = 3) then 1 else 0 : ℕ) : ℝ)
  x _ _ := 1

private lemma fin4_cases (i : Fin (nonrenewableErratumInstance.numActivities + 2)) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  have hi : i.1 < 4 := i.2
  have h : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 := by omega
  rcases h with h | h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))

private def nonrelK0 : Fin nonrenewableErratumInstance.numRenewable := ⟨0, Nat.one_pos⟩
private def nonrelK'0 : Fin nonrenewableErratumInstance.numNonRenewable := ⟨0, Nat.one_pos⟩

private lemma nonrel_source_eq : nonrenewableErratumInstance.source = 0 := rfl
private lemma nonrel_sink_eq : nonrenewableErratumInstance.sink = 3 := rfl
private lemma nonrel_val0 : (0 : Fin (nonrenewableErratumInstance.numActivities + 2)).1 = 0 := rfl
private lemma nonrel_val1 : (1 : Fin (nonrenewableErratumInstance.numActivities + 2)).1 = 1 := rfl
private lemma nonrel_val2 : (2 : Fin (nonrenewableErratumInstance.numActivities + 2)).1 = 2 := rfl
private lemma nonrel_val3 : (3 : Fin (nonrenewableErratumInstance.numActivities + 2)).1 = 3 := rfl

private lemma nonrel_sum_fin4 (g : Fin (nonrenewableErratumInstance.numActivities + 2) → ℝ) :
    ∑ i, g i = g 0 + g 1 + g 2 + g 3 := Fin.sum_univ_four g

private def nonrelDBarNat (i : ℕ) : ℕ := if i = 1 ∨ i = 2 then 1 else 0
private def nonrelDHatNat (i : ℕ) : ℕ := if i = 1 ∨ i = 2 then 1 else 0
private def nonrelRNat (i : ℕ) : ℕ := if i = 1 ∨ i = 2 then 1 else 2
private def nonrelRPrimeNat (i : ℕ) : ℕ := if i = 1 ∨ i = 2 then 2 else 0

private def nonrelSNat (i γ : ℕ) : ℕ :=
  match i, γ with | 2, 0 => 1 | 2, _ => 2 | 3, 0 => 2 | 3, _ => 3 | _, _ => 0

private def nonrelYBool (i j : ℕ) : Bool := (i < j) || (i == 3 && j == 3)

private def nonrelFNat (i j : ℕ) : ℕ :=
  if (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) then 1 else 0

private lemma nonrel_nm (i : Fin (nonrenewableErratumInstance.numActivities + 2)) :
    nonrenewableErratumInstance.numModes i = 1 := rfl
private lemma nonrel_dBar_eq (i : Fin (nonrenewableErratumInstance.numActivities + 2))
    (m : Fin (nonrenewableErratumInstance.numModes i)) :
    nonrenewableErratumInstance.dBar i m = (nonrelDBarNat i.1 : ℝ) := rfl
private lemma nonrel_dHat_eq (i : Fin (nonrenewableErratumInstance.numActivities + 2))
    (m : Fin (nonrenewableErratumInstance.numModes i)) :
    nonrenewableErratumInstance.dHat i m = (nonrelDHatNat i.1 : ℝ) := rfl
private lemma nonrel_r_eq (i : Fin (nonrenewableErratumInstance.numActivities + 2))
    (m : Fin (nonrenewableErratumInstance.numModes i))
    (k : Fin nonrenewableErratumInstance.numRenewable) :
    nonrenewableErratumInstance.r i m k = (nonrelRNat i.1 : ℝ) := rfl
private lemma nonrel_r'_eq (i : Fin (nonrenewableErratumInstance.numActivities + 2))
    (m : Fin (nonrenewableErratumInstance.numModes i))
    (k : Fin nonrenewableErratumInstance.numNonRenewable) :
    nonrenewableErratumInstance.r' i m k = (nonrelRPrimeNat i.1 : ℝ) := rfl
private lemma nonrel_S_eq (i : Fin (nonrenewableErratumInstance.numActivities + 2))
    (γ : Fin (nonrenewableErratumInstance.gamma + 1)) :
    nonrenewableErratumSolution.S i γ = (nonrelSNat i.1 γ.1 : ℝ) := rfl
private lemma nonrel_y_eq (i j : Fin (nonrenewableErratumInstance.numActivities + 2)) :
    nonrenewableErratumSolution.y i j = if nonrelYBool i.1 j.1 then 1 else 0 := rfl
private lemma nonrel_f_eq (i j : Fin (nonrenewableErratumInstance.numActivities + 2))
    (k : Fin nonrenewableErratumInstance.numRenewable) :
    nonrenewableErratumSolution.f i j k = (nonrelFNat i.1 j.1 : ℝ) := rfl

/-- Every mode selection on `nonrenewableErratumInstance` violates `IsNonRenewableFeasible`
because `r' 1 + r' 2 = 2 + 2 = 4 > 3 = R' 0`. -/
theorem nonrenewableErratum_not_isNonRenewableFeasible
    (m : ModeSelection nonrenewableErratumInstance) :
    ¬ IsNonRenewableFeasible nonrenewableErratumInstance m := by
  rw [isNonRenewableFeasible_iff]; intro h
  have h0 := h nonrelK'0
  change ∑ i, nonrenewableErratumInstance.r' i (m i) nonrelK'0 ≤ 3 at h0
  rw [nonrel_sum_fin4] at h0
  simp only [nonrel_r'_eq, nonrel_val0, nonrel_val1, nonrel_val2, nonrel_val3] at h0
  norm_num [nonrelRPrimeNat] at h0

/-- The two-stage robust MRCPSP problem on `nonrenewableErratumInstance` is infeasible. -/
theorem nonrenewableErratum_infeasible :
    ¬ ∃ m X, IsNonRenewableFeasible nonrenewableErratumInstance m ∧
      IsSufficientSelection nonrenewableErratumInstance m X :=
  fun ⟨m, _, hm, _⟩ ↦ nonrenewableErratum_not_isNonRenewableFeasible m hm

/-- No `CompactSolution` satisfies the repaired minimal compact MILP formulation on
`nonrenewableErratumInstance`. -/
theorem nonrenewableErratum_not_exists_isCompactFeasibleMinimal :
    ¬ ∃ sol : CompactSolution nonrenewableErratumInstance,
      IsCompactFeasibleMinimal nonrenewableErratumInstance sol :=
  fun ⟨_, hmin⟩ ↦
    nonrenewableErratum_not_isNonRenewableFeasible (modeOfCompact hmin)
      (isNonRenewableFeasible_modeOfCompact hmin)

/-- No `CompactSolution` satisfies the repaired full compact MILP formulation on
`nonrenewableErratumInstance`. -/
theorem nonrenewableErratum_not_exists_isCompactFeasible :
    ¬ ∃ sol : CompactSolution nonrenewableErratumInstance,
      IsCompactFeasible nonrenewableErratumInstance sol :=
  fun ⟨sol, h⟩ ↦ nonrenewableErratum_not_exists_isCompactFeasibleMinimal ⟨sol, h.toMinimal⟩

private lemma nonrelBigN_eq : bigN nonrenewableErratumInstance = 4 := by
  rw [bigN_def, nonrel_sum_fin4]
  have h0 : (Finset.univ : Finset (Fin (nonrenewableErratumInstance.numModes 0))).sup'
      ⟨⟨0, nonrenewableErratumInstance.numModes_pos 0⟩, Finset.mem_univ _⟩
      (fun m ↦ nonrenewableErratumInstance.dBar 0 m + nonrenewableErratumInstance.dHat 0 m) = 0 :=
    (sup'_fin_eq_one _ (nonrel_nm 0)).trans (by
      rw [nonrel_dBar_eq, nonrel_dHat_eq, nonrel_val0]; norm_num [nonrelDBarNat, nonrelDHatNat])
  have h1 : (Finset.univ : Finset (Fin (nonrenewableErratumInstance.numModes 1))).sup'
      ⟨⟨0, nonrenewableErratumInstance.numModes_pos 1⟩, Finset.mem_univ _⟩
      (fun m ↦ nonrenewableErratumInstance.dBar 1 m + nonrenewableErratumInstance.dHat 1 m) = 2 :=
    (sup'_fin_eq_one _ (nonrel_nm 1)).trans (by
      rw [nonrel_dBar_eq, nonrel_dHat_eq, nonrel_val1]; norm_num [nonrelDBarNat, nonrelDHatNat])
  have h2 : (Finset.univ : Finset (Fin (nonrenewableErratumInstance.numModes 2))).sup'
      ⟨⟨0, nonrenewableErratumInstance.numModes_pos 2⟩, Finset.mem_univ _⟩
      (fun m ↦ nonrenewableErratumInstance.dBar 2 m + nonrenewableErratumInstance.dHat 2 m) = 2 :=
    (sup'_fin_eq_one _ (nonrel_nm 2)).trans (by
      rw [nonrel_dBar_eq, nonrel_dHat_eq, nonrel_val2]; norm_num [nonrelDBarNat, nonrelDHatNat])
  have h3 : (Finset.univ : Finset (Fin (nonrenewableErratumInstance.numModes 3))).sup'
      ⟨⟨0, nonrenewableErratumInstance.numModes_pos 3⟩, Finset.mem_univ _⟩
      (fun m ↦ nonrenewableErratumInstance.dBar 3 m + nonrenewableErratumInstance.dHat 3 m) = 0 :=
    (sup'_fin_eq_one _ (nonrel_nm 3)).trans (by
      rw [nonrel_dBar_eq, nonrel_dHat_eq, nonrel_val3]; norm_num [nonrelDBarNat, nonrelDHatNat])
  rw [h0, h1, h2, h3]; norm_num

private lemma nonrelYBool_trans : ∀ i j p : Fin 4,
    nonrelYBool i.1 p.1 = true → nonrelYBool p.1 j.1 = true → nonrelYBool i.1 j.1 = true := by
  decide
private lemma nonrelYBool_antisym : ∀ i j : Fin 4, i < j →
    (nonrelYBool i.1 j.1 && nonrelYBool j.1 i.1) = false := by decide
private lemma nonrelNat_bigN_bound : ∀ i : Fin 4, ∀ γ : Fin 2,
    nonrelSNat i.1 γ.1 + (nonrelDBarNat i.1 + nonrelDHatNat i.1) ≤ 4 := by decide
private lemma nonrelNat_nom_bound : ∀ i j : Fin 4, ∀ γ : Fin 2, nonrelYBool i.1 j.1 = true →
    nonrelSNat i.1 γ.1 + nonrelDBarNat i.1 ≤ nonrelSNat j.1 γ.1 := by decide
private lemma nonrelNat_dev_bound : ∀ i j : Fin 4, ∀ γ : Fin 1, nonrelYBool i.1 j.1 = true →
    nonrelSNat i.1 γ.1 + (nonrelDBarNat i.1 + nonrelDHatNat i.1) ≤
      nonrelSNat j.1 (γ.1 + 1) := by decide
private lemma nonrelNat_f_cap : ∀ i j : Fin 4,
    nonrelFNat i.1 j.1 ≤ min (nonrelRNat i.1) (nonrelRNat j.1) := by decide
private lemma nonrelNat_f_zero_of_not_y : ∀ i j : Fin 4,
    nonrelYBool i.1 j.1 = false → nonrelFNat i.1 j.1 = 0 := by decide
private lemma nonrelNat_f_in : ∀ j : Fin 4, j ≠ 0 →
    ∑ i ∈ Finset.univ.erase (3 : Fin 4), nonrelFNat i.1 j.1 = nonrelRNat j.1 := by decide
private lemma nonrelNat_f_out : ∀ i : Fin 4, i ≠ 3 →
    ∑ j ∈ Finset.univ.erase (0 : Fin 4), nonrelFNat i.1 j.1 = nonrelRNat i.1 := by decide

/-- `nonrenewableErratumSolution` satisfies `IsCompactFeasiblePerActivity` on the infeasible
instance `nonrenewableErratumInstance`, showing that omitting `\sum_{i ∈ V}` in the printed
non-renewable constraint admits infeasible instances. -/
theorem nonrenewableErratum_isCompactFeasiblePerActivity :
    IsCompactFeasiblePerActivity nonrenewableErratumInstance nonrenewableErratumSolution := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [nonrenewableErratumSolution, nonrel_source_eq]
  · intro i j m γ
    rw [nonrelBigN_eq, nonrel_dBar_eq, nonrel_S_eq, nonrel_S_eq, nonrel_y_eq]
    have hx1 : nonrenewableErratumSolution.x i m = 1 := rfl
    rw [hx1, mul_one]
    have hBig : (nonrelSNat i.1 γ.1 : ℝ) +
        ((nonrelDBarNat i.1 : ℝ) + nonrelDHatNat i.1) ≤ 4 := by
      exact_mod_cast nonrelNat_bigN_bound i γ
    have hdHat : (0 : ℝ) ≤ nonrelDHatNat i.1 := Nat.cast_nonneg _
    have hSj : (0 : ℝ) ≤ nonrelSNat j.1 γ.1 := Nat.cast_nonneg _
    split_ifs with hy
    · simp only [sub_self, mul_zero, sub_zero]
      have hle : (nonrelSNat i.1 γ.1 : ℝ) + nonrelDBarNat i.1 ≤ nonrelSNat j.1 γ.1 := by
        exact_mod_cast nonrelNat_nom_bound i j γ hy
      linarith
    · simp only [sub_zero, mul_one]; linarith
  · intro i j m γ
    rw [nonrelBigN_eq, nonrel_dBar_eq, nonrel_dHat_eq, nonrel_S_eq, nonrel_S_eq, nonrel_y_eq]
    have hx1 : nonrenewableErratumSolution.x i m = 1 := rfl
    rw [hx1, mul_one, Fin.val_succ, Fin.val_castSucc]
    have hBig : (nonrelSNat i.1 γ.1 : ℝ) +
        ((nonrelDBarNat i.1 : ℝ) + nonrelDHatNat i.1) ≤ 4 := by
      exact_mod_cast nonrelNat_bigN_bound i γ.castSucc
    have hSj : (0 : ℝ) ≤ nonrelSNat j.1 (γ.1 + 1) := Nat.cast_nonneg _
    split_ifs with hy
    · simp only [sub_self, mul_zero, sub_zero]
      have hle : (nonrelSNat i.1 γ.1 : ℝ) +
          ((nonrelDBarNat i.1 : ℝ) + nonrelDHatNat i.1) ≤ nonrelSNat j.1 (γ.1 + 1) := by
        exact_mod_cast nonrelNat_dev_bound i j γ hy
      linarith
    · simp only [sub_zero, mul_one]; linarith
  · intro i j hij
    rw [nonrel_y_eq]
    have hlt : i.1 < j.1 := by dsimp [nonrenewableErratumInstance] at hij; omega
    have hyb : nonrelYBool i.1 j.1 = true := by simp [nonrelYBool, hlt]
    simp [hyb]
  · rw [nonrel_sink_eq, nonrel_y_eq]
    have h33 : nonrelYBool (3 : Fin (nonrenewableErratumInstance.numActivities + 2)).1
        (3 : Fin (nonrenewableErratumInstance.numActivities + 2)).1 = true := rfl
    rw [h33]; simp
  · intro i j hij
    have ha := nonrelYBool_antisym i j hij
    rw [nonrel_y_eq, nonrel_y_eq]
    split_ifs with h1 h2
    · exfalso; simp [h1, h2] at ha
    all_goals norm_num
  · rw [isCompactTransitive_iff]
    intro i j p _ _ _
    rw [nonrel_y_eq, nonrel_y_eq, nonrel_y_eq]
    split_ifs with h1 h2 h3
    · norm_num
    · exact absurd (nonrelYBool_trans i j p h1 h2) h3
    all_goals norm_num
  · intro i j k _ _
    fin_cases k
    change nonrenewableErratumSolution.f i j nonrelK0 ≤
      flowCapP nonrenewableErratumInstance i j nonrelK0 * nonrenewableErratumSolution.y i j
    rw [nonrel_f_eq, nonrel_y_eq]
    split_ifs with hy
    · rw [mul_one]
      let m0 : ModeSelection nonrenewableErratumInstance := fun _ ↦ ⟨0, Nat.one_pos⟩
      refine le_trans ?_ (min_r_le_flowCapP nonrenewableErratumInstance m0 i j nonrelK0)
      rw [nonrel_r_eq, nonrel_r_eq]
      exact_mod_cast nonrelNat_f_cap i j
    · rw [mul_zero]
      have hf0 : nonrelFNat i.1 j.1 = 0 :=
        nonrelNat_f_zero_of_not_y i j (Bool.eq_false_iff.mpr hy)
      simp [hf0]
  · intro j k hj
    fin_cases k
    refine Eq.trans ?_ (sum_fin_eq_one _ rfl).symm
    change ∑ i ∈ Finset.univ.erase nonrenewableErratumInstance.sink,
        nonrenewableErratumSolution.f i j nonrelK0 =
      nonrenewableErratumInstance.r j ⟨0, Nat.one_pos⟩ nonrelK0 *
        nonrenewableErratumSolution.x j ⟨0, Nat.one_pos⟩
    have hx : nonrenewableErratumSolution.x j ⟨0, Nat.one_pos⟩ = 1 := rfl
    rw [nonrel_sink_eq, hx, mul_one, nonrel_r_eq]
    simp only [nonrel_f_eq]; rw [← Nat.cast_sum]
    rw [nonrel_source_eq] at hj; exact_mod_cast nonrelNat_f_in j hj
  · intro i k hi
    fin_cases k
    refine Eq.trans ?_ (sum_fin_eq_one _ rfl).symm
    change ∑ j ∈ Finset.univ.erase nonrenewableErratumInstance.source,
        nonrenewableErratumSolution.f i j nonrelK0 =
      nonrenewableErratumInstance.r i ⟨0, Nat.one_pos⟩ nonrelK0 *
        nonrenewableErratumSolution.x i ⟨0, Nat.one_pos⟩
    have hx : nonrenewableErratumSolution.x i ⟨0, Nat.one_pos⟩ = 1 := rfl
    rw [nonrel_source_eq, hx, mul_one, nonrel_r_eq]
    simp only [nonrel_f_eq]; rw [← Nat.cast_sum]
    rw [nonrel_sink_eq] at hi; exact_mod_cast nonrelNat_f_out i hi
  · intro i; exact (sum_fin_eq_one _ rfl).trans rfl
  · intro i k
    fin_cases k
    refine (sum_fin_eq_one _ rfl).trans_le ?_
    have hx : nonrenewableErratumSolution.x i ⟨0, Nat.one_pos⟩ = 1 := rfl
    have hR : nonrenewableErratumInstance.R' nonrelK'0 = 3 := rfl
    change nonrenewableErratumInstance.r' i ⟨0, Nat.one_pos⟩ nonrelK'0 *
        nonrenewableErratumSolution.x i ⟨0, Nat.one_pos⟩ ≤
      nonrenewableErratumInstance.R' nonrelK'0
    rw [hx, mul_one, nonrel_r'_eq, hR]
    exact_mod_cast (by rcases fin4_cases i with rfl | rfl | rfl | rfl <;> decide :
      nonrelRPrimeNat i.1 ≤ 3)
  · intro i γ; rw [nonrel_S_eq]; exact Nat.cast_nonneg _
  · intro i j; rw [nonrel_y_eq]; split_ifs <;> simp
  · intro i j k; rw [nonrel_f_eq]; exact Nat.cast_nonneg _
  · intro i m; norm_num [nonrenewableErratumSolution]

/-- On `nonrenewableErratumInstance`, `IsCompactFeasibleRaw` is also infeasible because of the
three-index transitivity equality. -/
theorem nonrenewableErratum_not_exists_isCompactFeasibleRaw :
    ¬ ∃ sol : CompactSolution nonrenewableErratumInstance,
      IsCompactFeasibleRaw nonrenewableErratumInstance sol :=
  not_exists_isCompactFeasibleRaw_of_one_le_numActivities
    nonrenewableErratumInstance (by decide)

end ErrataCounterexamples

end Papers.arxiv_2203_06983
