module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clemens Heuberger, Sarah J. Selkirk,
   Stephan Wagner, "Enumeration of Generalized Dyck Paths Based on the Height of Down-Steps
   Modulo $k$", arXiv:2204.14023 (v1), https://arxiv.org/abs/2204.14023, DOI:
   https://doi.org/10.37236/11218. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_14023.DyckStats
public import Papers.arxiv_2204_14023.GridModel
public import Papers.arxiv_2204_14023.OddDownDecomp
public import Papers.arxiv_2204_14023.StepExpansion

import Mathlib.Data.Fintype.BigOperators

/-!
# Three-Case Bijection Between $\mathcal{K}_{2, 0}^n(2, n - 2)$ and Double-Marked Dyck Words

This module formalizes the three-case combinatorial bijection of Section 3.2 of
`arXiv:2204.14023v1` under standard Lean axioms. For $n \ge 2$, $2_0$-Dyck paths of length $3n$
having exactly two down-steps at odd endpoint height (`downStepCountMod = ![2, n - 2]`) correspond
bijectively to double-marked classical Dyck words of semilength $n - 1$ (`DoubleMarkedValley
(n - 1)`), proving that $\#\mathcal{K}_{2, 0}^n(2, n - 2)$ equals the sum of $1$-based down-step
indices of all valleys across classical Dyck words of semilength $n - 1$ (and vanishes for
$n < 2$).

## Main declarations

- `Papers.arxiv_2204_14023.twoZeroTwoToDoubleMarked`: forward bijection from
  `{p : GenDyckPath 2 0 n // p.downStepCountMod = ![2, n - 2]}` to `DoubleMarkedValley (n - 1)`
  for `2 ≤ n`.
- `Papers.arxiv_2204_14023.doubleMarkedToTwoZeroTwo`: inverse bijection from
  `DoubleMarkedValley (n - 1)` to `{p : GenDyckPath 2 0 n // p.downStepCountMod = ![2, n - 2]}`
  for `2 ≤ n`, together with its three-branch step characterizations
  `steps_doubleMarkedToTwoZeroTwo_of_eq`, `steps_doubleMarkedToTwoZeroTwo_of_lt_of_return`, and
  `steps_doubleMarkedToTwoZeroTwo_of_lt_of_ne_zero`.
- `Papers.arxiv_2204_14023.equivTwoZeroDoubleMarkedValley`: bundled equivalence between
  `{p : GenDyckPath 2 0 n // p.downStepCountMod = ![2, n - 2]}` and `DoubleMarkedValley (n - 1)`.
- `Papers.arxiv_2204_14023.card_pathsWithModCounts_two_zero_two_eq_sum_valleyIndexSum` and
  `Papers.arxiv_2204_14023.card_pathsWithModCounts_two_zero_two_eq_zero_of_lt`: cardinality
  identity enumerating $\mathcal{K}_{2, 0}^n(2, n - 2)$ by the sum of `valleyIndexSum` over Dyck
  words of semilength $n - 1$ for $n \ge 2$, and vanishing for $n < 2$.
- `Papers.arxiv_2204_14023.fig6Path`, `Papers.arxiv_2204_14023.fig6DoubleMarked`,
  `Papers.arxiv_2204_14023.fig7Path`, `Papers.arxiv_2204_14023.fig7DoubleMarked`,
  `Papers.arxiv_2204_14023.fig8Path`, `Papers.arxiv_2204_14023.fig8DoubleMarked`: concrete
  benchmark instances for $n = 5$ verifying all three branches in both directions.

## Source correspondence

- `modk.tex` (lines 743–746 and 828–983 and 1164–1199,
  ): `twoZeroTwoToDoubleMarked`, `doubleMarkedToTwoZeroTwo`,
  `equivTwoZeroDoubleMarkedValley`, `card_pathsWithModCounts_two_zero_two_eq_sum_valleyIndexSum`,
  `card_pathsWithModCounts_two_zero_two_eq_zero_of_lt`.
- `modk.tex` (lines 985–1162, Figure 6 ,
  Figure 7 , Figure 8 ):
  `fig6Path`, `fig6DoubleMarked`, `twoZeroTwoToDoubleMarked_fig6Path`,
  `doubleMarkedToTwoZeroTwo_fig6DoubleMarked`, `fig7Path`, `fig7DoubleMarked`,
  `twoZeroTwoToDoubleMarked_fig7Path`, `doubleMarkedToTwoZeroTwo_fig7DoubleMarked`,
  `fig8Path`, `fig8DoubleMarked`, `twoZeroTwoToDoubleMarked_fig8Path`,
  `doubleMarkedToTwoZeroTwo_fig8DoubleMarked`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2204_14023

/-! ### 1. Local prefix bounds for shifted step blocks -/

private lemma neg_one_le_disp2_take_UDU (k : ℕ) :
    -1 ≤ disp2 ([DyckStep.U, .D, .U].take k) := by
  rcases k with _ | _ | _ | k <;> simp [disp2_def]

private lemma neg_two_le_disp2_take_DUU (k : ℕ) :
    -2 ≤ disp2 ([DyckStep.D, .U, .U].take k) := by
  rcases k with _ | _ | _ | k <;> simp [disp2_def]

private lemma zero_le_disp2_take_UU (k : ℕ) :
    0 ≤ disp2 ([DyckStep.U, .U].take k) := by
  rcases k with _ | _ | k <;> simp [disp2_def]

private lemma neg_three_le_disp2_take_UDDU (k : ℕ) :
    -3 ≤ disp2 ([DyckStep.U, .D, .D, .U].take k) := by
  rcases k with _ | _ | _ | _ | k <;> simp [disp2_def]

/-! ### 2. Forward and inverse maps of the Section 3.2 bijection -/

private def mkDoubleMarkedFromParts {m : ℕ} (w_pre w₃ : List DyckStep) (s_val : ℕ)
    (hs : s_val ≤ w_pre.length)
    (hU : (expandSteps w_pre ++ [DyckStep.D, .U, .U] ++ expandSteps w₃).count .U = 2 * m)
    (hD : (expandSteps w_pre ++ [DyckStep.D, .U, .U] ++ expandSteps w₃).count .D = m)
    (hpre : IsTwoZeroPrefix (expandSteps w_pre ++ [DyckStep.D, .U, .U] ++ expandSteps w₃)) :
    DoubleMarkedValley m :=
  let E := expandSteps w_pre ++ [DyckStep.D, .U, .U] ++ expandSteps w₃
  have heven : IsEvenUpList E :=
    isEvenUpList_append
      (isEvenUpList_append (isEvenUpList_expandSteps w_pre)
        (by decide : IsEvenUpList [DyckStep.D, .U, .U]))
      (isEvenUpList_expandSteps w₃)
  let w : DyckWord :=
    ofEvenUpList E (by rw [hU, hD]) (count_D_le_of_isTwoZeroPrefix hpre) heven
  have htoList : w.toList = w_pre ++ [.D, .U] ++ w₃ := by
    rw [show w.toList = reduceEvenSteps E from toList_ofEvenUpList _ _ _ _,
      reduceEvenSteps_append
        (isEvenUpList_append (isEvenUpList_expandSteps w_pre)
          (by decide : IsEvenUpList [DyckStep.D, .U, .U])),
      reduceEvenSteps_append (isEvenUpList_expandSteps w_pre),
      reduceEvenSteps_expandSteps, reduceEvenSteps_expandSteps,
      show reduceEvenSteps [DyckStep.D, .U, .U] = [.D, .U] by
        rw [reduceEvenSteps_D_cons, reduceEvenSteps_U_U_cons, reduceEvenSteps_nil]]
  have hsemi : w.semilength = m := by
    rw [semilength_ofEvenUpList, hD]
  have hv_lt : w_pre.length + 1 < 2 * m := by
    have hlen : w.toList.length = 2 * m := by
      rw [← w.two_mul_semilength_eq_length, hsemi]
    rw [htoList] at hlen
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    omega
  { word := w
    semilength_eq := hsemi
    valleyIdx := ⟨w_pre.length, by omega⟩
    isValley := by
      rw [isValley_iff_getElem?, htoList, List.append_assoc]
      simp
    stepIdx := ⟨s_val, by omega⟩
    step_le_valley := Fin.mk_le_mk.mpr hs }

private lemma toList_word_mkDoubleMarkedFromParts {m : ℕ} (w_pre w₃ : List DyckStep) (s_val : ℕ)
    (hs : s_val ≤ w_pre.length)
    (hU : (expandSteps w_pre ++ [DyckStep.D, .U, .U] ++ expandSteps w₃).count .U = 2 * m)
    (hD : (expandSteps w_pre ++ [DyckStep.D, .U, .U] ++ expandSteps w₃).count .D = m)
    (hpre : IsTwoZeroPrefix (expandSteps w_pre ++ [DyckStep.D, .U, .U] ++ expandSteps w₃)) :
    (mkDoubleMarkedFromParts w_pre w₃ s_val hs hU hD hpre).word.toList =
      w_pre ++ [.D, .U] ++ w₃ := by
  dsimp only [mkDoubleMarkedFromParts]
  rw [toList_ofEvenUpList,
    reduceEvenSteps_append
      (isEvenUpList_append (isEvenUpList_expandSteps w_pre)
        (by decide : IsEvenUpList [DyckStep.D, .U, .U])),
    reduceEvenSteps_append (isEvenUpList_expandSteps w_pre),
    reduceEvenSteps_expandSteps, reduceEvenSteps_expandSteps,
    show reduceEvenSteps [DyckStep.D, .U, .U] = [.D, .U] by
      rw [reduceEvenSteps_D_cons, reduceEvenSteps_U_U_cons, reduceEvenSteps_nil]]

private lemma valleyIdx_val_mkDoubleMarkedFromParts {m : ℕ} (w_pre w₃ : List DyckStep)
    (s_val : ℕ) (hs : s_val ≤ w_pre.length)
    (hU : (expandSteps w_pre ++ [DyckStep.D, .U, .U] ++ expandSteps w₃).count .U = 2 * m)
    (hD : (expandSteps w_pre ++ [DyckStep.D, .U, .U] ++ expandSteps w₃).count .D = m)
    (hpre : IsTwoZeroPrefix (expandSteps w_pre ++ [DyckStep.D, .U, .U] ++ expandSteps w₃)) :
    (mkDoubleMarkedFromParts w_pre w₃ s_val hs hU hD hpre).valleyIdx.val = w_pre.length := rfl

private lemma stepIdx_val_mkDoubleMarkedFromParts {m : ℕ} (w_pre w₃ : List DyckStep)
    (s_val : ℕ) (hs : s_val ≤ w_pre.length)
    (hU : (expandSteps w_pre ++ [DyckStep.D, .U, .U] ++ expandSteps w₃).count .U = 2 * m)
    (hD : (expandSteps w_pre ++ [DyckStep.D, .U, .U] ++ expandSteps w₃).count .D = m)
    (hpre : IsTwoZeroPrefix (expandSteps w_pre ++ [DyckStep.D, .U, .U] ++ expandSteps w₃)) :
    (mkDoubleMarkedFromParts w_pre w₃ s_val hs hU hD hpre).stepIdx.val = s_val := rfl

private lemma caseA_forward_obligations {n : ℕ} (hn : 2 ≤ n)
    {L₁ L₂ R : List DyckStep} (h₁ : IsEvenUpList L₁) (h₂ : IsEvenUpList L₂)
    (hR : IsEvenUpList R) (p : GenDyckPath 2 0 n)
    (hp : p.steps = L₁ ++ [.U, .D, .U] ++ L₂ ++ [.U, .D, .U] ++ R) :
    1 ≤ (reduceEvenSteps L₁).length ∧
      (expandSteps (reduceEvenSteps L₁ ++ reduceEvenSteps L₂) ++
        [DyckStep.D, .U, .U] ++ expandSteps (reduceEvenSteps R)).count .U = 2 * (n - 1) ∧
      (expandSteps (reduceEvenSteps L₁ ++ reduceEvenSteps L₂) ++
        [DyckStep.D, .U, .U] ++ expandSteps (reduceEvenSteps R)).count .D = n - 1 ∧
      IsTwoZeroPrefix (expandSteps (reduceEvenSteps L₁ ++ reduceEvenSteps L₂) ++
        [DyckStep.D, .U, .U] ++ expandSteps (reduceEvenSteps R)) := by
  set w₁ := reduceEvenSteps L₁
  set w₂ := reduceEvenSteps L₂
  set w₃ := reduceEvenSteps R
  set E := expandSteps (w₁ ++ w₂) ++ [DyckStep.D, .U, .U] ++ expandSteps w₃
  have hexp₁ : expandSteps w₁ = L₁ := expandSteps_reduceEvenSteps h₁
  have hexp₂ : expandSteps w₂ = L₂ := expandSteps_reduceEvenSteps h₂
  have hexpR : expandSteps w₃ = R := expandSteps_reduceEvenSteps hR
  have hE_eq : E = L₁ ++ L₂ ++ [DyckStep.D, .U, .U] ++ R := by
    simp [E, hexp₁, hexp₂, hexpR, List.append_assoc]
  have hp_pre : IsTwoZeroPrefix p.steps := isTwoZeroPrefix_of_genDyckPath p
  rw [hp] at hp_pre
  obtain ⟨hp₁, hrem₁⟩ := isTwoZeroPrefix_iff_append.mp
    (show IsTwoZeroPrefix (L₁ ++ ([DyckStep.U, .D, .U] ++ L₂ ++ [.U, .D, .U] ++ R)) by
      simpa [List.append_assoc] using hp_pre)
  have hdisp_L₁_ge1 : 1 ≤ disp2 L₁ := by
    have h := hrem₁ 2
    have htake : ([DyckStep.U, .D, .U] ++ L₂ ++ [DyckStep.U, .D, .U] ++ R).take 2 =
        [.U, .D] := rfl
    rw [htake] at h
    have hd : disp2 [DyckStep.U, .D] = -1 := by simp [disp2_def]
    linarith
  obtain ⟨c₁, hc₁⟩ := two_dvd_disp2_of_evenUp h₁
  have hdisp_L₁ : 2 ≤ disp2 L₁ := by omega
  have hw₁_pos : 1 ≤ w₁.length := by
    rcases hw₁_cases : w₁ with _ | ⟨_, _⟩
    · rw [← hexp₁, hw₁_cases, expandSteps_nil, disp2_nil] at hdisp_L₁
      omega
    · simp
  have hL₂_pre : ∀ k, 0 ≤ disp2 L₁ + disp2 (L₂.take k) := by
    intro k
    by_cases hk : k ≤ L₂.length
    · have h := hrem₁ (3 + k)
      have htake : ([DyckStep.U, .D, .U] ++ L₂ ++ [DyckStep.U, .D, .U] ++ R).take (3 + k) =
          [.U, .D, .U] ++ L₂.take k := by
        have hassoc : [DyckStep.U, .D, .U] ++ L₂ ++ [DyckStep.U, .D, .U] ++ R =
            [DyckStep.U, .D, .U] ++ (L₂ ++ ([DyckStep.U, .D, .U] ++ R)) := by
          simp [List.append_assoc]
        have hlen3 : ([DyckStep.U, .D, .U] : List DyckStep).length = 3 := rfl
        rw [hassoc, List.take_append, List.take_of_length_le (by rw [hlen3]; omega),
          hlen3, Nat.add_sub_cancel_left, List.take_append_of_le_length hk]
      rw [htake, disp2_append] at h
      have hd : disp2 [DyckStep.U, .D, .U] = 0 := by simp [disp2_def]
      linarith
    · rw [List.take_of_length_le (by omega)]
      have h := hrem₁ (3 + L₂.length)
      have htake :
          ([DyckStep.U, .D, .U] ++ L₂ ++ [DyckStep.U, .D, .U] ++ R).take (3 + L₂.length) =
            [.U, .D, .U] ++ L₂ := by
        have hassoc : [DyckStep.U, .D, .U] ++ L₂ ++ [DyckStep.U, .D, .U] ++ R =
            ([DyckStep.U, .D, .U] ++ L₂) ++ ([DyckStep.U, .D, .U] ++ R) := by
          simp [List.append_assoc]
        rw [hassoc, show 3 + L₂.length = ([DyckStep.U, .D, .U] ++ L₂).length by simp; omega]
        exact List.take_left
      rw [htake, disp2_append] at h
      have hd : disp2 [DyckStep.U, .D, .U] = 0 := by simp [disp2_def]
      linarith
  have hdisp_L₁₂_ge1 : 1 ≤ disp2 (L₁ ++ L₂) := by
    have h := hrem₁ (3 + L₂.length + 2)
    have htake :
        ([DyckStep.U, .D, .U] ++ L₂ ++ [DyckStep.U, .D, .U] ++ R).take (3 + L₂.length + 2) =
          [.U, .D, .U] ++ L₂ ++ [.U, .D] := by
      have hassoc : [DyckStep.U, .D, .U] ++ L₂ ++ [DyckStep.U, .D, .U] ++ R =
          ([DyckStep.U, .D, .U] ++ L₂) ++ ([DyckStep.U, .D, .U] ++ R) := by
        simp [List.append_assoc]
      have hlen_p : ([DyckStep.U, .D, .U] ++ L₂).length = 3 + L₂.length := by simp; omega
      rw [hassoc, ← hlen_p, List.take_append, List.take_of_length_le (by omega),
        Nat.add_sub_cancel_left]
      simp
    rw [htake, disp2_append, disp2_append] at h
    have hd1 : disp2 [DyckStep.U, .D, .U] = 0 := by simp [disp2_def]
    have hd2 : disp2 [DyckStep.U, .D] = -1 := by simp [disp2_def]
    rw [disp2_append]
    linarith
  obtain ⟨c₁₂, hc₁₂⟩ := two_dvd_disp2_of_evenUp (isEvenUpList_append h₁ h₂)
  have hdisp_L₁₂ : 2 ≤ disp2 (L₁ ++ L₂) := by omega
  have hR_pre : ∀ k, 0 ≤ disp2 (L₁ ++ L₂) + disp2 (R.take k) := by
    intro k
    have h := hrem₁ (([DyckStep.U, .D, .U] ++ L₂ ++ [DyckStep.U, .D, .U]).length + k)
    have hassoc : [DyckStep.U, .D, .U] ++ L₂ ++ [DyckStep.U, .D, .U] ++ R =
        ([DyckStep.U, .D, .U] ++ L₂ ++ [DyckStep.U, .D, .U]) ++ R := rfl
    rw [hassoc, List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left,
      disp2_append, disp2_append, disp2_append] at h
    have hd : disp2 [DyckStep.U, .D, .U] = 0 := by simp [disp2_def]
    rw [disp2_append]
    linarith
  have hU_tot : E.count .U = 2 * (n - 1) := by
    have hpU := p.count_up
    rw [hp] at hpU
    rw [hE_eq]
    simp only [List.count_append, List.count_cons, List.count_nil] at hpU ⊢
    have hUU : (DyckStep.U == DyckStep.U) = true := rfl
    have hDU : (DyckStep.D == DyckStep.U) = false := rfl
    simp only [hUU, hDU, Bool.false_eq_true, ↓reduceIte] at hpU ⊢
    omega
  have hD_tot : E.count .D = n - 1 := by
    have hpD := p.count_down
    rw [hp] at hpD
    rw [hE_eq]
    simp only [List.count_append, List.count_cons, List.count_nil] at hpD ⊢
    have hDD : (DyckStep.D == DyckStep.D) = true := rfl
    have hUD : (DyckStep.U == DyckStep.D) = false := rfl
    simp only [hDD, hUD, Bool.false_eq_true, ↓reduceIte] at hpD ⊢
    omega
  refine ⟨hw₁_pos, hU_tot, hD_tot, ?_⟩
  rw [hE_eq, isTwoZeroPrefix_iff_append]
  refine ⟨?_, fun k ↦ ?_⟩
  · rw [isTwoZeroPrefix_iff_append]
    refine ⟨isTwoZeroPrefix_iff_append.mpr ⟨hp₁, hL₂_pre⟩, fun k ↦ ?_⟩
    have hb := neg_two_le_disp2_take_DUU k
    linarith
  · rw [disp2_append]
    have hd : disp2 [DyckStep.D, .U, .U] = 0 := by simp [disp2_def]
    have hr := hR_pre k
    linarith

private lemma caseB_forward_obligations {n : ℕ} (hn : 2 ≤ n)
    {P R : List DyckStep} (hP : IsEvenUpList P) (hR : IsEvenUpList R)
    (p : GenDyckPath 2 0 n) (hp : p.steps = P ++ [.U, .D, .D, .U] ++ R) :
    lastReturn (reduceEvenSteps P) < (reduceEvenSteps P).length ∧
      reduceEvenSteps P = (reduceEvenSteps P).take (lastReturn (reduceEvenSteps P)) ++
        (.U :: (reduceEvenSteps P).drop (lastReturn (reduceEvenSteps P) + 1)) ∧
      (expandSteps ((reduceEvenSteps P).take (lastReturn (reduceEvenSteps P)) ++
          (reduceEvenSteps P).drop (lastReturn (reduceEvenSteps P) + 1)) ++
        [DyckStep.D, .U, .U] ++ expandSteps (reduceEvenSteps R)).count .U = 2 * (n - 1) ∧
      (expandSteps ((reduceEvenSteps P).take (lastReturn (reduceEvenSteps P)) ++
          (reduceEvenSteps P).drop (lastReturn (reduceEvenSteps P) + 1)) ++
        [DyckStep.D, .U, .U] ++ expandSteps (reduceEvenSteps R)).count .D = n - 1 ∧
      IsTwoZeroPrefix (expandSteps ((reduceEvenSteps P).take (lastReturn (reduceEvenSteps P)) ++
          (reduceEvenSteps P).drop (lastReturn (reduceEvenSteps P) + 1)) ++
        [DyckStep.D, .U, .U] ++ expandSteps (reduceEvenSteps R)) := by
  set q := reduceEvenSteps P
  set r := lastReturn q
  set w_pre := q.take r ++ q.drop (r + 1)
  set w₃ := reduceEvenSteps R
  set E := expandSteps w_pre ++ [DyckStep.D, .U, .U] ++ expandSteps w₃
  have hexpP : expandSteps q = P := expandSteps_reduceEvenSteps hP
  have hexpR : expandSteps w₃ = R := expandSteps_reduceEvenSteps hR
  have hp_pre : IsTwoZeroPrefix p.steps := isTwoZeroPrefix_of_genDyckPath p
  rw [hp] at hp_pre
  obtain ⟨hP_pre, hrem⟩ := isTwoZeroPrefix_iff_append.mp
    (show IsTwoZeroPrefix (P ++ ([DyckStep.U, .D, .D, .U] ++ R)) by
      simpa [List.append_assoc] using hp_pre)
  have hdispP_ge3 : 3 ≤ disp2 P := by
    have h := hrem 3
    have htake : ([DyckStep.U, .D, .D, .U] ++ R).take 3 = [.U, .D, .D] := rfl
    rw [htake] at h
    have hd : disp2 [DyckStep.U, .D, .D] = -3 := by simp [disp2_def]
    linarith
  obtain ⟨cP, hcP⟩ := two_dvd_disp2_of_evenUp hP
  have hdispP : 4 ≤ disp2 P := by omega
  have hq_pre : ∀ j, (q.take j).count .D ≤ (q.take j).count .U := by
    intro j
    have h := isTwoZeroPrefix_iff.mp hP_pre (expandSteps (q.take j)).length
    have htake : P.take (expandSteps (q.take j)).length = expandSteps (q.take j) := by
      rw [← hexpP]
      have hsplit : expandSteps q = expandSteps (q.take j) ++ expandSteps (q.drop j) := by
        rw [← expandSteps_append, List.take_append_drop]
      rw [hsplit]
      exact List.take_left
    rw [htake, disp2_expandSteps] at h
    omega
  have hq_end : q.count .D + 2 ≤ q.count .U := by
    rw [← hexpP, disp2_expandSteps] at hdispP
    omega
  obtain ⟨hr_lt, hq_split, hw_pre_le⟩ := surgery_lastReturn hq_pre hq_end
  have hcntU_wpre : w_pre.count .U + 1 = q.count .U := by
    have h := congrArg (List.count DyckStep.U) hq_split
    simp only [List.count_append, List.count_cons_self] at h
    dsimp only [r, w_pre]
    simp only [List.count_append]
    omega
  have hcntD_wpre : w_pre.count .D = q.count .D := by
    have h := congrArg (List.count DyckStep.D) hq_split
    simp only [List.count_append,
      List.count_cons_of_ne (by decide : DyckStep.U ≠ DyckStep.D)] at h
    dsimp only [r, w_pre]
    simp only [List.count_append]
    exact h.symm
  have hdisp_wpre : disp2 (expandSteps w_pre) = disp2 P - 2 := by
    rw [← hexpP, disp2_expandSteps, disp2_expandSteps]
    omega
  have hU_tot : E.count .U = 2 * (n - 1) := by
    have hpU := p.count_up
    rw [hp, ← hexpP, ← hexpR] at hpU
    simp only [E, List.count_append, count_U_expandSteps, List.count_cons,
      List.count_nil] at hpU ⊢
    have hUU : (DyckStep.U == DyckStep.U) = true := rfl
    have hDU : (DyckStep.D == DyckStep.U) = false := rfl
    simp only [hUU, hDU, Bool.false_eq_true, ↓reduceIte] at hpU ⊢
    omega
  have hD_tot : E.count .D = n - 1 := by
    have hpD := p.count_down
    rw [hp, ← hexpP, ← hexpR] at hpD
    simp only [E, List.count_append, count_D_expandSteps, List.count_cons,
      List.count_nil] at hpD ⊢
    have hDD : (DyckStep.D == DyckStep.D) = true := rfl
    have hUD : (DyckStep.U == DyckStep.D) = false := rfl
    simp only [hDD, hUD, Bool.false_eq_true, ↓reduceIte] at hpD ⊢
    omega
  have hR_pre : ∀ k, 0 ≤ disp2 P - 2 + disp2 (R.take k) := by
    intro k
    have h := hrem (4 + k)
    have htake : ([DyckStep.U, .D, .D, .U] ++ R).take (4 + k) = [.U, .D, .D, .U] ++ R.take k := by
      have hlen4 : ([DyckStep.U, .D, .D, .U] : List DyckStep).length = 4 := rfl
      rw [List.take_append, List.take_of_length_le (by rw [hlen4]; omega), hlen4,
        Nat.add_sub_cancel_left]
    rw [htake, disp2_append] at h
    have hd : disp2 [DyckStep.U, .D, .D, .U] = -2 := by simp [disp2_def]
    linarith
  refine ⟨hr_lt, hq_split, hU_tot, hD_tot, ?_⟩
  rw [show E = expandSteps w_pre ++ [DyckStep.D, .U, .U] ++ R by simp [E, hexpR],
    isTwoZeroPrefix_iff_append]
  refine ⟨?_, fun k ↦ ?_⟩
  · rw [isTwoZeroPrefix_iff_append]
    refine ⟨isTwoZeroPrefix_expandSteps_of_count_le hw_pre_le, fun k ↦ ?_⟩
    have hb := neg_two_le_disp2_take_DUU k
    linarith
  · rw [disp2_append, hdisp_wpre]
    have hd : disp2 [DyckStep.D, .U, .U] = 0 := by simp [disp2_def]
    have hr := hR_pre k
    linarith

/-- Forward bijection of Section 3.2 mapping a $2_0$-Dyck path of length $3n$ (`2 ≤ n`) having
two down-steps at odd endpoint height (`downStepCountMod = ![2, n - 2]`) to a double-marked
classical Dyck word of semilength `n - 1`. -/
def twoZeroTwoToDoubleMarked {n : ℕ} (hn : 2 ≤ n)
    (p : {p : GenDyckPath 2 0 n // p.downStepCountMod = ![2, n - 2]}) :
    DoubleMarkedValley (n - 1) :=
  match hd : (parseOddTwo p.1.steps).get (isSome_parseOddTwo hn p) with
  | .caseA L₁ L₂ R =>
    have hget : parseOddTwo p.1.steps = some (.caseA L₁ L₂ R) := by
      rw [← hd, Option.some_get]
    have hspec := of_parseOddTwo_eq_some_caseA hn p hget
    let ob := caseA_forward_obligations hn hspec.1 hspec.2.1 hspec.2.2.1 p.1 hspec.2.2.2
    mkDoubleMarkedFromParts (reduceEvenSteps L₁ ++ reduceEvenSteps L₂) (reduceEvenSteps R)
      ((reduceEvenSteps L₁).length - 1)
      (by have := ob.1; simp; omega)
      ob.2.1 ob.2.2.1 ob.2.2.2
  | .caseB P R =>
    have hget : parseOddTwo p.1.steps = some (.caseB P R) := by
      rw [← hd, Option.some_get]
    have hspec := of_parseOddTwo_eq_some_caseB hn p hget
    let ob := caseB_forward_obligations hn hspec.1 hspec.2.1 p.1 hspec.2.2
    let q := reduceEvenSteps P
    let r := lastReturn q
    let w_pre := q.take r ++ q.drop (r + 1)
    mkDoubleMarkedFromParts w_pre (reduceEvenSteps R)
      (if r = 0 then w_pre.length else r - 1)
      (by
        have hr_lt : r < q.length := ob.1
        have hq_len : q.length = (q.take r ++ (DyckStep.U :: q.drop (r + 1))).length :=
          congrArg List.length ob.2.1
        rw [List.length_append, List.length_cons] at hq_len
        have hlen_eq : w_pre.length = (q.take r).length + (q.drop (r + 1)).length := by
          simp [w_pre]
        have hlen : w_pre.length + 1 = q.length := by omega
        split_ifs <;> omega)
      ob.2.2.1 ob.2.2.2.1 ob.2.2.2.2

private def doubleMarkedSteps {m : ℕ} (d : DoubleMarkedValley m) : List DyckStep :=
  let l := d.word.toList
  let v := d.valleyIdx.val
  let s := d.stepIdx.val
  if s = v then
    [.U, .U] ++ expandSteps (l.take v) ++ [.U, .D, .D, .U] ++ expandSteps (l.drop (v + 2))
  else if dyckHeight d.word (s + 1) = 0 then
    expandSteps (l.take (s + 1)) ++ [.U, .U] ++
      expandSteps ((l.drop (s + 1)).take (v - (s + 1))) ++
      [.U, .D, .D, .U] ++ expandSteps (l.drop (v + 2))
  else
    expandSteps (l.take (s + 1)) ++ [.U, .D, .U] ++
      expandSteps ((l.drop (s + 1)).take (v - (s + 1))) ++
      [.U, .D, .U] ++ expandSteps (l.drop (v + 2))

private lemma list_split_valley {l : List DyckStep} {v : ℕ} (hv : v + 1 < l.length)
    (hD : l[v]'(Nat.lt_of_succ_lt hv) = .D) (hU : l[v + 1]'hv = .U) :
    l = l.take v ++ [.D, .U] ++ l.drop (v + 2) := by
  conv_lhs => rw [← List.take_append_drop v l]
  rw [List.drop_eq_getElem_cons (Nat.lt_of_succ_lt hv), List.drop_eq_getElem_cons hv, hD, hU]
  simp

private lemma take_eq_take_append_drop_take (l : List DyckStep) {k v : ℕ} (hkv : k ≤ v) :
    l.take v = l.take k ++ (l.drop k).take (v - k) := by
  have h := List.take_append_drop k (l.take v)
  rw [List.take_take, min_eq_left hkv, List.drop_take] at h
  exact h.symm

private lemma doubleMarkedSteps_obligations {n : ℕ} (hn : 2 ≤ n)
    (d : DoubleMarkedValley (n - 1)) :
    (doubleMarkedSteps d).count .U = 2 * n ∧
      (doubleMarkedSteps d).count .D = n ∧
      IsTwoZeroPrefix (doubleMarkedSteps d) ∧
      oddDownCountAux false (doubleMarkedSteps d) = 2 := by
  set l := d.word.toList
  set v := d.valleyIdx.val
  set s := d.stepIdx.val
  have hv_all := d.isValley
  rw [isValley_def] at hv_all
  obtain ⟨hv, hD_v, hU_v⟩ := hv_all
  have hl_split : l = l.take v ++ [.D, .U] ++ l.drop (v + 2) := list_split_valley hv hD_v hU_v
  have hlU : l.count .U = n - 1 := d.semilength_eq
  have hlD : l.count .D = n - 1 := by rw [← DyckWord.semilength_eq_count_D, d.semilength_eq]
  have hsumU : (l.take v).count .U + 1 + (l.drop (v + 2)).count .U = n - 1 := by
    have h := congrArg (List.count DyckStep.U) hl_split
    simp only [List.count_append, List.count_cons, List.count_nil] at h
    have hUU : (DyckStep.U == DyckStep.U) = true := rfl
    have hDU : (DyckStep.D == DyckStep.U) = false := rfl
    simp only [hUU, hDU, Bool.false_eq_true, ↓reduceIte] at h
    omega
  have hsumD : (l.take v).count .D + 1 + (l.drop (v + 2)).count .D = n - 1 := by
    have h := congrArg (List.count DyckStep.D) hl_split
    simp only [List.count_append, List.count_cons, List.count_nil] at h
    have hDD : (DyckStep.D == DyckStep.D) = true := rfl
    have hUD : (DyckStep.U == DyckStep.D) = false := rfl
    simp only [hDD, hUD, Bool.false_eq_true, ↓reduceIte] at h
    omega
  have hexp_pre : IsTwoZeroPrefix (expandSteps (l.take v) ++ [DyckStep.D, .U, .U] ++
      expandSteps (l.drop (v + 2))) := by
    have h := isTwoZeroPrefix_expandSteps_word d.word
    have heq : expandSteps l =
        expandSteps (l.take v) ++ [DyckStep.D, .U, .U] ++ expandSteps (l.drop (v + 2)) := by
      conv_lhs => rw [hl_split]
      simp [expandSteps_append, List.append_assoc]
    rwa [heq] at h
  obtain ⟨hLV_DUU, hR_pre⟩ := isTwoZeroPrefix_iff_append.mp hexp_pre
  obtain ⟨hLV_pre, hDUU_pre⟩ := isTwoZeroPrefix_iff_append.mp hLV_DUU
  have hdisp_LV : 2 ≤ disp2 (expandSteps (l.take v)) := by
    have h := hDUU_pre 1
    have hd : ([DyckStep.D, .U, .U] : List DyckStep).take 1 = [.D] := rfl
    rw [hd] at h
    have hd2 : disp2 [DyckStep.D] = -2 := by simp [disp2_def]
    linarith
  have hs_le : s ≤ v := Fin.le_def.mp d.step_le_valley
  have hUU : (DyckStep.U == DyckStep.U) = true := rfl
  have hDU : (DyckStep.D == DyckStep.U) = false := rfl
  have hDD : (DyckStep.D == DyckStep.D) = true := rfl
  have hUD : (DyckStep.U == DyckStep.D) = false := rfl
  dsimp only [doubleMarkedSteps]
  split_ifs with hsv hret
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [List.count_append, count_U_expandSteps, List.count_cons, List.count_nil,
        hUU, hDU, Bool.false_eq_true, ↓reduceIte]
      dsimp only [v, l] at hsumU
      omega
    · simp only [List.count_append, count_D_expandSteps, List.count_cons, List.count_nil,
        hDD, hUD, Bool.false_eq_true, ↓reduceIte]
      dsimp only [v, l] at hsumD
      omega
    · rw [isTwoZeroPrefix_iff_append]
      refine ⟨?_, fun k ↦ ?_⟩
      · rw [isTwoZeroPrefix_iff_append]
        refine ⟨isTwoZeroPrefix_iff_append.mpr ⟨isTwoZeroPrefix_iff.mpr zero_le_disp2_take_UU,
          fun k ↦ ?_⟩, fun k ↦ ?_⟩
        · have h1 := isTwoZeroPrefix_iff.mp hLV_pre k
          have hd : disp2 [DyckStep.U, .U] = 2 := by simp [disp2_def]
          linarith
        · rw [disp2_append]
          have hd : disp2 [DyckStep.U, .U] = 2 := by simp [disp2_def]
          have hb := neg_three_le_disp2_take_UDDU k
          linarith
      · rw [disp2_append, disp2_append]
        have hd1 : disp2 [DyckStep.U, .U] = 2 := by simp [disp2_def]
        have hd2 : disp2 [DyckStep.U, .D, .D, .U] = -2 := by simp [disp2_def]
        have hr := hR_pre k
        rw [disp2_append] at hr
        have hd3 : disp2 [DyckStep.D, .U, .U] = 0 := by simp [disp2_def]
        linarith
    · have hev : ([DyckStep.U, .U] ++ expandSteps (l.take v) ++ [DyckStep.U, .D, .D, .U] ++
          expandSteps (l.drop (v + 2))).count .U % 2 = 0 := by
        simp only [List.count_append, count_U_expandSteps, List.count_cons, List.count_nil,
          hUU, hDU, Bool.false_eq_true, ↓reduceIte]
        omega
      rw [oddDownCountAux_eq_two_iff hev]
      exact Or.inr ⟨[DyckStep.U, .U] ++ expandSteps (l.take v), expandSteps (l.drop (v + 2)),
        isEvenUpList_append (by decide) (isEvenUpList_expandSteps _),
        isEvenUpList_expandSteps _, rfl⟩
  · have hlt : s + 1 ≤ v := by omega
    have htv := take_eq_take_append_drop_take l hlt
    set A := l.take (s + 1)
    set B := (l.drop (s + 1)).take (v - (s + 1))
    have hdisp_A : disp2 (expandSteps A) = 0 := by
      rw [disp2_expandSteps]
      have hcast := intCast_dyckHeight d.word (s + 1)
      rw [hret] at hcast
      change ((0 : ℕ) : ℤ) = (A.count .U : ℤ) - (A.count .D : ℤ) at hcast
      push_cast at hcast
      linarith
    have hLV_split : expandSteps (l.take v) = expandSteps A ++ expandSteps B := by
      rw [htv, expandSteps_append]
    rw [hLV_split] at hLV_pre hdisp_LV
    obtain ⟨hA_pre, hB_pre⟩ := isTwoZeroPrefix_iff_append.mp hLV_pre
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hU_tv : (l.take v).count .U = A.count .U + B.count .U := by simp [htv, A, B]
      simp only [List.count_append, count_U_expandSteps, List.count_cons, List.count_nil,
        hUU, hDU, Bool.false_eq_true, ↓reduceIte]
      dsimp only [v, s, l, A, B] at hsumU hU_tv ⊢
      omega
    · have hD_tv : (l.take v).count .D = A.count .D + B.count .D := by simp [htv, A, B]
      simp only [List.count_append, count_D_expandSteps, List.count_cons, List.count_nil,
        hDD, hUD, Bool.false_eq_true, ↓reduceIte]
      dsimp only [v, s, l, A, B] at hsumD hD_tv ⊢
      omega
    · rw [isTwoZeroPrefix_iff_append]
      refine ⟨?_, fun k ↦ ?_⟩
      · rw [isTwoZeroPrefix_iff_append]
        refine ⟨?_, fun k ↦ ?_⟩
        · rw [isTwoZeroPrefix_iff_append]
          refine ⟨isTwoZeroPrefix_iff_append.mpr
            ⟨hA_pre, fun k ↦ by have := zero_le_disp2_take_UU k; linarith⟩, fun k ↦ ?_⟩
          rw [disp2_append]
          have hd : disp2 [DyckStep.U, .U] = 2 := by simp [disp2_def]
          have hb := hB_pre k
          linarith
        · rw [disp2_append, disp2_append]
          have hd : disp2 [DyckStep.U, .U] = 2 := by simp [disp2_def]
          have hb := neg_three_le_disp2_take_UDDU k
          rw [disp2_append] at hdisp_LV
          linarith
      · rw [disp2_append, disp2_append, disp2_append]
        have hd1 : disp2 [DyckStep.U, .U] = 2 := by simp [disp2_def]
        have hd2 : disp2 [DyckStep.U, .D, .D, .U] = -2 := by simp [disp2_def]
        have hr := hR_pre k
        rw [disp2_append, hLV_split, disp2_append] at hr
        have hd3 : disp2 [DyckStep.D, .U, .U] = 0 := by simp [disp2_def]
        linarith
    · have hev : (expandSteps A ++ [DyckStep.U, .U] ++ expandSteps B ++
          [DyckStep.U, .D, .D, .U] ++ expandSteps (l.drop (v + 2))).count .U % 2 = 0 := by
        simp only [List.count_append, count_U_expandSteps, List.count_cons, List.count_nil,
          hUU, hDU, Bool.false_eq_true, ↓reduceIte]
        omega
      rw [oddDownCountAux_eq_two_iff hev]
      exact Or.inr ⟨expandSteps A ++ [DyckStep.U, .U] ++ expandSteps B,
        expandSteps (l.drop (v + 2)),
        isEvenUpList_append
          (isEvenUpList_append (isEvenUpList_expandSteps _) (by decide))
          (isEvenUpList_expandSteps _),
        isEvenUpList_expandSteps _, rfl⟩
  · have hlt : s + 1 ≤ v := by omega
    have htv := take_eq_take_append_drop_take l hlt
    set A := l.take (s + 1)
    set B := (l.drop (s + 1)).take (v - (s + 1))
    have hdisp_A : 2 ≤ disp2 (expandSteps A) := by
      rw [disp2_expandSteps]
      have hcast := intCast_dyckHeight d.word (s + 1)
      have hret' : dyckHeight d.word (s + 1) ≠ 0 := hret
      have hpos : 1 ≤ dyckHeight d.word (s + 1) := by omega
      have hposZ : (1 : ℤ) ≤ (dyckHeight d.word (s + 1) : ℤ) := by exact_mod_cast hpos
      have hA_eq : d.word.toList.take (d.stepIdx.val + 1) = A := rfl
      rw [hA_eq] at hcast
      linarith
    have hLV_split : expandSteps (l.take v) = expandSteps A ++ expandSteps B := by
      rw [htv, expandSteps_append]
    rw [hLV_split] at hLV_pre hdisp_LV
    obtain ⟨hA_pre, hB_pre⟩ := isTwoZeroPrefix_iff_append.mp hLV_pre
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hU_tv : (l.take v).count .U = A.count .U + B.count .U := by simp [htv, A, B]
      simp only [List.count_append, count_U_expandSteps, List.count_cons, List.count_nil,
        hUU, hDU, Bool.false_eq_true, ↓reduceIte]
      dsimp only [v, s, l, A, B] at hsumU hU_tv ⊢
      omega
    · have hD_tv : (l.take v).count .D = A.count .D + B.count .D := by simp [htv, A, B]
      simp only [List.count_append, count_D_expandSteps, List.count_cons, List.count_nil,
        hDD, hUD, Bool.false_eq_true, ↓reduceIte]
      dsimp only [v, s, l, A, B] at hsumD hD_tv ⊢
      omega
    · rw [isTwoZeroPrefix_iff_append]
      refine ⟨?_, fun k ↦ ?_⟩
      · rw [isTwoZeroPrefix_iff_append]
        refine ⟨?_, fun k ↦ ?_⟩
        · rw [isTwoZeroPrefix_iff_append]
          refine ⟨isTwoZeroPrefix_iff_append.mpr
            ⟨hA_pre, fun k ↦ by have := neg_one_le_disp2_take_UDU k; linarith⟩, fun k ↦ ?_⟩
          rw [disp2_append]
          have hd : disp2 [DyckStep.U, .D, .U] = 0 := by simp [disp2_def]
          have hb := hB_pre k
          linarith
        · rw [disp2_append, disp2_append]
          have hd : disp2 [DyckStep.U, .D, .U] = 0 := by simp [disp2_def]
          have hb := neg_one_le_disp2_take_UDU k
          rw [disp2_append] at hdisp_LV
          linarith
      · rw [disp2_append, disp2_append, disp2_append]
        have hd : disp2 [DyckStep.U, .D, .U] = 0 := by simp [disp2_def]
        have hr := hR_pre k
        rw [disp2_append, hLV_split, disp2_append] at hr
        have hd3 : disp2 [DyckStep.D, .U, .U] = 0 := by simp [disp2_def]
        linarith
    · have hev : (expandSteps A ++ [DyckStep.U, .D, .U] ++ expandSteps B ++
          [DyckStep.U, .D, .U] ++ expandSteps (l.drop (v + 2))).count .U % 2 = 0 := by
        simp only [List.count_append, count_U_expandSteps, List.count_cons, List.count_nil,
          hUU, hDU, Bool.false_eq_true, ↓reduceIte]
        omega
      rw [oddDownCountAux_eq_two_iff hev]
      exact Or.inl ⟨expandSteps A, expandSteps B, expandSteps (l.drop (v + 2)),
        isEvenUpList_expandSteps _, isEvenUpList_expandSteps _, isEvenUpList_expandSteps _, rfl⟩

/-- Inverse bijection of Section 3.2 mapping a double-marked classical Dyck word of semilength
`n - 1` (`2 ≤ n`) to a $2_0$-Dyck path of length $3n$ having `downStepCountMod = ![2, n - 2]`. -/
def doubleMarkedToTwoZeroTwo {n : ℕ} (hn : 2 ≤ n) (d : DoubleMarkedValley (n - 1)) :
    {p : GenDyckPath 2 0 n // p.downStepCountMod = ![2, n - 2]} :=
  let ob := doubleMarkedSteps_obligations hn d
  ⟨{ steps := doubleMarkedSteps d
     count_up := ob.1
     count_down := ob.2.1
     height_ge := height_ge_of_isTwoZeroPrefix ob.2.2.1 },
   (downStepCountMod_eq_two_sub_two_iff hn _).mpr ob.2.2.2⟩

/-- Branch 4a of `doubleMarkedToTwoZeroTwo`: when `d.stepIdx = d.valleyIdx`, two `.U` steps are
prepended at the origin and `[.U, .D, .D, .U]` replaces the expanded valley `[.D, .U, .U]`. -/
theorem steps_doubleMarkedToTwoZeroTwo_of_eq {n : ℕ} (hn : 2 ≤ n)
    (d : DoubleMarkedValley (n - 1)) (h : d.stepIdx = d.valleyIdx) :
    (doubleMarkedToTwoZeroTwo hn d).1.steps =
      [.U, .U] ++ expandSteps (d.word.toList.take d.valleyIdx.val) ++
        [.U, .D, .D, .U] ++ expandSteps (d.word.toList.drop (d.valleyIdx.val + 2)) := by
  have hv : d.stepIdx.val = d.valleyIdx.val := congrArg Fin.val h
  simp [doubleMarkedToTwoZeroTwo, doubleMarkedSteps, hv]

/-- Branch 4b of `doubleMarkedToTwoZeroTwo`: when `d.stepIdx < d.valleyIdx` and `d.stepIdx` ends
at height `0` on the $x$-axis, `[.U, .U]` is inserted immediately after the expanded marked step
and `[.U, .D, .D, .U]` replaces the expanded valley. -/
theorem steps_doubleMarkedToTwoZeroTwo_of_lt_of_return {n : ℕ} (hn : 2 ≤ n)
    (d : DoubleMarkedValley (n - 1)) (hlt : d.stepIdx < d.valleyIdx)
    (hret : dyckHeight d.word (d.stepIdx.val + 1) = 0) :
    (doubleMarkedToTwoZeroTwo hn d).1.steps =
      expandSteps (d.word.toList.take (d.stepIdx.val + 1)) ++ [.U, .U] ++
        expandSteps ((d.word.toList.drop (d.stepIdx.val + 1)).take
          (d.valleyIdx.val - (d.stepIdx.val + 1))) ++
        [.U, .D, .D, .U] ++ expandSteps (d.word.toList.drop (d.valleyIdx.val + 2)) := by
  have hne : d.stepIdx.val ≠ d.valleyIdx.val := Fin.val_ne_of_ne (ne_of_lt hlt)
  simp [doubleMarkedToTwoZeroTwo, doubleMarkedSteps, hne, hret]

/-- Branch 3 (Case A) of `doubleMarkedToTwoZeroTwo`: when `d.stepIdx < d.valleyIdx` and
`d.stepIdx` does not end on the $x$-axis, `[.U, .D, .U]` is inserted immediately after the
expanded marked step and `[.U, .D, .U]` replaces the expanded valley. -/
theorem steps_doubleMarkedToTwoZeroTwo_of_lt_of_ne_zero {n : ℕ} (hn : 2 ≤ n)
    (d : DoubleMarkedValley (n - 1)) (hlt : d.stepIdx < d.valleyIdx)
    (hne_ret : dyckHeight d.word (d.stepIdx.val + 1) ≠ 0) :
    (doubleMarkedToTwoZeroTwo hn d).1.steps =
      expandSteps (d.word.toList.take (d.stepIdx.val + 1)) ++ [.U, .D, .U] ++
        expandSteps ((d.word.toList.drop (d.stepIdx.val + 1)).take
          (d.valleyIdx.val - (d.stepIdx.val + 1))) ++
        [.U, .D, .U] ++ expandSteps (d.word.toList.drop (d.valleyIdx.val + 2)) := by
  have hne : d.stepIdx.val ≠ d.valleyIdx.val := Fin.val_ne_of_ne (ne_of_lt hlt)
  simp [doubleMarkedToTwoZeroTwo, doubleMarkedSteps, hne, hne_ret]

/-! ### 3. Mutual-inverse proofs, bundled equivalence, and valley-index enumeration -/

private lemma leftInv_doubleMarked {n : ℕ} (hn : 2 ≤ n)
    (p : {p : GenDyckPath 2 0 n // p.downStepCountMod = ![2, n - 2]}) :
    doubleMarkedToTwoZeroTwo hn (twoZeroTwoToDoubleMarked hn p) = p := by
  ext1; ext1
  dsimp only [twoZeroTwoToDoubleMarked]
  split
  · rename_i L₁ L₂ R hd
    have hget : parseOddTwo p.1.steps = some (.caseA L₁ L₂ R) := by
      rw [← hd, Option.some_get]
    obtain ⟨h₁, h₂, hR, hp_eq⟩ := of_parseOddTwo_eq_some_caseA hn p hget
    set w₁ := reduceEvenSteps L₁
    set w₂ := reduceEvenSteps L₂
    set w₃ := reduceEvenSteps R
    set d := mkDoubleMarkedFromParts (w₁ ++ w₂) w₃ (w₁.length - 1) _ _ _ _
    have hw₁_pos : 1 ≤ w₁.length :=
      (caseA_forward_obligations hn h₁ h₂ hR p.1 hp_eq).1
    have htoList : d.word.toList = w₁ ++ w₂ ++ [.D, .U] ++ w₃ :=
      toList_word_mkDoubleMarkedFromParts _ _ _ _ _ _ _
    have hv_val : d.valleyIdx.val = w₁.length + w₂.length := by
      rw [valleyIdx_val_mkDoubleMarkedFromParts, List.length_append]
    have hs_val : d.stepIdx.val = w₁.length - 1 :=
      stepIdx_val_mkDoubleMarkedFromParts _ _ _ _ _ _ _
    have hlt : d.stepIdx < d.valleyIdx := by
      rw [Fin.lt_def, hs_val, hv_val]
      omega
    have htake_s : d.word.toList.take (d.stepIdx.val + 1) = w₁ := by
      rw [htoList, hs_val, Nat.sub_add_cancel hw₁_pos]
      have hassoc : w₁ ++ w₂ ++ [DyckStep.D, .U] ++ w₃ = w₁ ++ (w₂ ++ [.D, .U] ++ w₃) := by
        simp [List.append_assoc]
      rw [hassoc]
      exact List.take_left
    have hne_ret : dyckHeight d.word (d.stepIdx.val + 1) ≠ 0 := by
      intro h0
      have hcast := intCast_dyckHeight d.word (d.stepIdx.val + 1)
      rw [h0, htake_s] at hcast
      have hexp₁ : expandSteps w₁ = L₁ := expandSteps_reduceEvenSteps h₁
      have hdisp_L₁ : disp2 L₁ = 0 := by
        rw [← hexp₁, disp2_expandSteps]
        change ((0 : ℕ) : ℤ) = (w₁.count .U : ℤ) - (w₁.count .D : ℤ) at hcast
        push_cast at hcast
        linarith
      have hp_pre : IsTwoZeroPrefix p.1.steps := isTwoZeroPrefix_of_genDyckPath p.1
      rw [hp_eq] at hp_pre
      obtain ⟨_, hrem₁⟩ := isTwoZeroPrefix_iff_append.mp
        (show IsTwoZeroPrefix (L₁ ++ ([DyckStep.U, .D, .U] ++ L₂ ++ [.U, .D, .U] ++ R)) by
          simpa [List.append_assoc] using hp_pre)
      have h := hrem₁ 2
      have htake2 : ([DyckStep.U, .D, .U] ++ L₂ ++ [DyckStep.U, .D, .U] ++ R).take 2 =
          [.U, .D] := rfl
      rw [htake2, hdisp_L₁] at h
      have hd2 : disp2 [DyckStep.U, .D] = -1 := by simp [disp2_def]
      linarith
    rw [steps_doubleMarkedToTwoZeroTwo_of_lt_of_ne_zero hn d hlt hne_ret, htake_s]
    have hdrop_s : (d.word.toList.drop (d.stepIdx.val + 1)).take
        (d.valleyIdx.val - (d.stepIdx.val + 1)) = w₂ := by
      rw [htoList, hs_val, hv_val, Nat.sub_add_cancel hw₁_pos]
      have hassoc : w₁ ++ w₂ ++ [DyckStep.D, .U] ++ w₃ = w₁ ++ (w₂ ++ ([.D, .U] ++ w₃)) := by
        simp [List.append_assoc]
      rw [hassoc, List.drop_left, Nat.add_sub_cancel_left]
      exact List.take_left
    have hdrop_v : d.word.toList.drop (d.valleyIdx.val + 2) = w₃ := by
      rw [htoList, hv_val]
      have hlen : (w₁ ++ w₂ ++ [DyckStep.D, .U]).length = w₁.length + w₂.length + 2 := by
        simp [Nat.add_assoc]
      rw [← hlen]
      exact List.drop_left
    rw [hdrop_s, hdrop_v, expandSteps_reduceEvenSteps h₁, expandSteps_reduceEvenSteps h₂,
      expandSteps_reduceEvenSteps hR, hp_eq]
  · rename_i P R hd
    have hget : parseOddTwo p.1.steps = some (.caseB P R) := by
      rw [← hd, Option.some_get]
    obtain ⟨hP, hR, hp_eq⟩ := of_parseOddTwo_eq_some_caseB hn p hget
    have ob := caseB_forward_obligations hn hP hR p.1 hp_eq
    set q := reduceEvenSteps P
    set r := lastReturn q
    set w_pre := q.take r ++ q.drop (r + 1)
    set w₃ := reduceEvenSteps R
    set d := mkDoubleMarkedFromParts w_pre w₃ (if r = 0 then w_pre.length else r - 1) _ _ _ _
    have htoList : d.word.toList = w_pre ++ [.D, .U] ++ w₃ :=
      toList_word_mkDoubleMarkedFromParts _ _ _ _ _ _ _
    have hv_val : d.valleyIdx.val = w_pre.length :=
      valleyIdx_val_mkDoubleMarkedFromParts _ _ _ _ _ _ _
    have hdrop_v : d.word.toList.drop (d.valleyIdx.val + 2) = w₃ := by
      rw [htoList, hv_val]
      have hlen : (w_pre ++ [DyckStep.D, .U]).length = w_pre.length + 2 := by simp
      rw [← hlen]
      exact List.drop_left
    have hexpP : expandSteps q = P := expandSteps_reduceEvenSteps hP
    rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
    · have hhs : d.stepIdx = d.valleyIdx := by
        ext1
        rw [stepIdx_val_mkDoubleMarkedFromParts, hv_val]
        simp [hr0]
      rw [steps_doubleMarkedToTwoZeroTwo_of_eq hn d hhs, hdrop_v]
      have htake_v : d.word.toList.take d.valleyIdx.val = w_pre := by
        rw [htoList, hv_val, List.append_assoc]
        exact List.take_left
      have hq_eq : q = .U :: w_pre := by
        have h1 := ob.2.1
        change q = q.take r ++ (.U :: q.drop (r + 1)) at h1
        simpa [w_pre, hr0] using h1
      rw [htake_v, show [DyckStep.U, .U] ++ expandSteps w_pre = expandSteps (.U :: w_pre) by
          rw [expandSteps_cons_U]; simp,
        ← hq_eq, hexpP, expandSteps_reduceEvenSteps hR, hp_eq]
    · have hr_lt : r < q.length := ob.1
      have hlen_wpre : w_pre.length + 1 = q.length := by
        have hq_len : q.length = (q.take r ++ (DyckStep.U :: q.drop (r + 1))).length :=
          congrArg List.length ob.2.1
        rw [List.length_append, List.length_cons] at hq_len
        change q.length = (q.take r).length + ((q.drop (r + 1)).length + 1) at hq_len
        have hlen_eq : w_pre.length = (q.take r).length + (q.drop (r + 1)).length := by
          simp [w_pre]
        omega
      have hlt : d.stepIdx < d.valleyIdx := by
        rw [Fin.lt_def, stepIdx_val_mkDoubleMarkedFromParts, hv_val]
        simp [Nat.ne_of_gt hr_pos]
        omega
      have hs1 : d.stepIdx.val + 1 = r := by
        rw [stepIdx_val_mkDoubleMarkedFromParts]
        simp [Nat.ne_of_gt hr_pos]
        omega
      have hlen_qr : (q.take r).length = r := List.length_take_of_le (le_of_lt hr_lt)
      have htake_s : d.word.toList.take (d.stepIdx.val + 1) = q.take r := by
        rw [htoList, hs1]
        have hassoc : w_pre ++ [DyckStep.D, .U] ++ w₃ =
            q.take r ++ (q.drop (r + 1) ++ [.D, .U] ++ w₃) := by
          simp [w_pre, List.append_assoc]
        rw [hassoc, List.take_append, hlen_qr, Nat.sub_self, List.take_zero, List.append_nil,
          List.take_of_length_le (by rw [hlen_qr])]
      have hret : dyckHeight d.word (d.stepIdx.val + 1) = 0 := by
        rw [dyckHeight_def, htake_s, count_U_take_lastReturn, Nat.sub_self]
      have hdrop_s : (d.word.toList.drop (d.stepIdx.val + 1)).take
          (d.valleyIdx.val - (d.stepIdx.val + 1)) = q.drop (r + 1) := by
        rw [htoList, hs1, hv_val]
        have hassoc : w_pre ++ [DyckStep.D, .U] ++ w₃ =
            q.take r ++ (q.drop (r + 1) ++ ([.D, .U] ++ w₃)) := by
          simp [w_pre, List.append_assoc]
        have hdrop_eq : (q.take r ++ (q.drop (r + 1) ++ ([DyckStep.D, .U] ++ w₃))).drop r =
            q.drop (r + 1) ++ ([.D, .U] ++ w₃) := by
          rw [List.drop_append, hlen_qr, Nat.sub_self, List.drop_zero,
            List.drop_of_length_le (by rw [hlen_qr]), List.nil_append]
        rw [hassoc, hdrop_eq]
        have hsub : w_pre.length - r = (q.drop (r + 1)).length := by
          simp [w_pre, hlen_qr]
        rw [hsub]
        exact List.take_left
      rw [steps_doubleMarkedToTwoZeroTwo_of_lt_of_return hn d hlt hret, htake_s, hdrop_s, hdrop_v]
      have hexp_split : expandSteps (q.take r) ++ [.U, .U] ++ expandSteps (q.drop (r + 1)) = P := by
        rw [← hexpP]
        have hsplit : q = q.take r ++ (.U :: q.drop (r + 1)) := ob.2.1
        conv_rhs => rw [hsplit]
        simp [expandSteps_append, List.append_assoc]
      rw [hexp_split, expandSteps_reduceEvenSteps hR, hp_eq]

private lemma rightInv_doubleMarked {n : ℕ} (hn : 2 ≤ n) (d : DoubleMarkedValley (n - 1)) :
    twoZeroTwoToDoubleMarked hn (doubleMarkedToTwoZeroTwo hn d) = d := by
  set l := d.word.toList
  set v := d.valleyIdx.val
  set s := d.stepIdx.val
  have hv_all := d.isValley
  rw [isValley_def] at hv_all
  obtain ⟨hv, hD_v, hU_v⟩ := hv_all
  have hv_lt_len : v < l.length := Nat.lt_of_succ_lt hv
  have hs_le : s ≤ v := Fin.le_def.mp d.step_le_valley
  have hl_split : l = l.take v ++ [.D, .U] ++ l.drop (v + 2) := list_split_valley hv hD_v hU_v
  rcases eq_or_lt_of_le d.step_le_valley with hsv | hlt
  · have hsteps := steps_doubleMarkedToTwoZeroTwo_of_eq hn d hsv
    set P := [DyckStep.U, .U] ++ expandSteps (l.take v)
    set R := expandSteps (l.drop (v + 2))
    have hP : IsEvenUpList P := isEvenUpList_append (by decide) (isEvenUpList_expandSteps _)
    have hparse : parseOddTwo (doubleMarkedToTwoZeroTwo hn d).1.steps = some (.caseB P R) := by
      rw [hsteps]
      exact parseOddTwo_caseB hP
    have hq : reduceEvenSteps P = .U :: l.take v := by
      simp [P, reduceEvenSteps_expandSteps]
    have hw₁_le : ∀ i, ((l.take v).take i).count .D ≤ ((l.take v).take i).count .U := by
      intro i
      rw [List.take_take]
      exact d.word.count_D_le_count_U _
    have hr0 : lastReturn (reduceEvenSteps P) = 0 := by
      rw [hq]
      exact lastReturn_cons_U hw₁_le
    have hlen_tv : (l.take v).length = v := List.length_take_of_le (le_of_lt hv_lt_len)
    have hpre_eq : (reduceEvenSteps P).take (lastReturn (reduceEvenSteps P)) ++
        (reduceEvenSteps P).drop (lastReturn (reduceEvenSteps P) + 1) = l.take v := by
      rw [hr0, hq]
      simp
    ext1
    · apply DyckWord.ext
      dsimp only [twoZeroTwoToDoubleMarked]
      split
      · rename_i L₁ L₂ R' hd
        have hget : parseOddTwo (doubleMarkedToTwoZeroTwo hn d).1.steps =
            some (.caseA L₁ L₂ R') := by rw [← hd, Option.some_get]
        cases hparse.symm.trans hget
      · rename_i P' R' hd
        have hget : parseOddTwo (doubleMarkedToTwoZeroTwo hn d).1.steps =
            some (.caseB P' R') := by rw [← hd, Option.some_get]
        obtain ⟨rfl, rfl⟩ : P = P' ∧ R = R' := by simpa using hparse.symm.trans hget
        rw [toList_word_mkDoubleMarkedFromParts, hpre_eq]
        simp only [R, reduceEvenSteps_expandSteps]
        exact hl_split.symm
    · ext1
      dsimp only [twoZeroTwoToDoubleMarked]
      split
      · rename_i L₁ L₂ R' hd
        have hget : parseOddTwo (doubleMarkedToTwoZeroTwo hn d).1.steps =
            some (.caseA L₁ L₂ R') := by rw [← hd, Option.some_get]
        cases hparse.symm.trans hget
      · rename_i P' R' hd
        have hget : parseOddTwo (doubleMarkedToTwoZeroTwo hn d).1.steps =
            some (.caseB P' R') := by rw [← hd, Option.some_get]
        obtain ⟨rfl, rfl⟩ : P = P' ∧ R = R' := by simpa using hparse.symm.trans hget
        rw [valleyIdx_val_mkDoubleMarkedFromParts, hpre_eq, hlen_tv]
    · ext1
      dsimp only [twoZeroTwoToDoubleMarked]
      split
      · rename_i L₁ L₂ R' hd
        have hget : parseOddTwo (doubleMarkedToTwoZeroTwo hn d).1.steps =
            some (.caseA L₁ L₂ R') := by rw [← hd, Option.some_get]
        cases hparse.symm.trans hget
      · rename_i P' R' hd
        have hget : parseOddTwo (doubleMarkedToTwoZeroTwo hn d).1.steps =
            some (.caseB P' R') := by rw [← hd, Option.some_get]
        obtain ⟨rfl, rfl⟩ : P = P' ∧ R = R' := by simpa using hparse.symm.trans hget
        have hsv_val : s = v := congrArg Fin.val hsv
        have hif : (if lastReturn (reduceEvenSteps P) = 0 then
            ((reduceEvenSteps P).take (lastReturn (reduceEvenSteps P)) ++
              (reduceEvenSteps P).drop (lastReturn (reduceEvenSteps P) + 1)).length
            else lastReturn (reduceEvenSteps P) - 1) = (l.take v).length := by
          rw [hr0]
          simp only [↓reduceIte, hq, List.take_zero, List.drop_succ_cons, List.drop_zero,
            List.nil_append]
        rw [stepIdx_val_mkDoubleMarkedFromParts, hif, hlen_tv, ← hsv_val]
  · have hs_lt_v : s + 1 ≤ v := Fin.lt_def.mp hlt
    have htv := take_eq_take_append_drop_take l hs_lt_v
    set A := l.take (s + 1)
    set B := (l.drop (s + 1)).take (v - (s + 1))
    set R := expandSteps (l.drop (v + 2))
    have hlen_A : A.length = s + 1 := List.length_take_of_le (by omega)
    have hlen_B : B.length = v - (s + 1) := by
      rw [List.length_take, List.length_drop]
      omega
    by_cases hret : dyckHeight d.word (s + 1) = 0
    · have hsteps := steps_doubleMarkedToTwoZeroTwo_of_lt_of_return hn d hlt hret
      set P := expandSteps A ++ [DyckStep.U, .U] ++ expandSteps B
      have hP : IsEvenUpList P :=
        isEvenUpList_append
          (isEvenUpList_append (isEvenUpList_expandSteps _) (by decide))
          (isEvenUpList_expandSteps _)
      have hparse : parseOddTwo (doubleMarkedToTwoZeroTwo hn d).1.steps = some (.caseB P R) := by
        rw [hsteps]
        exact parseOddTwo_caseB hP
      have hq : reduceEvenSteps P = A ++ (.U :: B) := by
        have hexp : P = expandSteps (A ++ (.U :: B)) := by
          simp [P, expandSteps_append, List.append_assoc]
        rw [hexp, reduceEvenSteps_expandSteps]
      have hA_bal : A.count .U = A.count .D := by
        have hcast := intCast_dyckHeight d.word (s + 1)
        rw [hret] at hcast
        change (0 : ℤ) = (A.count .U : ℤ) - (A.count .D : ℤ) at hcast
        omega
      have hB_le : ∀ i, (B.take i).count .D ≤ (B.take i).count .U := by
        intro i
        have hpre := d.word.count_D_le_count_U (s + 1 + min i (v - (s + 1)))
        have hsplit_take : l.take (s + 1 + min i (v - (s + 1))) = A ++ B.take i := by
          have h1 := List.take_append_drop (s + 1) (l.take (s + 1 + min i (v - (s + 1))))
          rw [List.take_take, min_eq_left (by omega), List.drop_take,
            Nat.add_sub_cancel_left] at h1
          dsimp only [A, B]
          rw [List.take_take]
          exact h1.symm
        rw [hsplit_take, List.count_append, List.count_append] at hpre
        omega
      have hr_eq : lastReturn (reduceEvenSteps P) = s + 1 := by
        rw [hq, lastReturn_append_cons_U hA_bal hB_le, hlen_A]
      have htake_r : (reduceEvenSteps P).take (s + 1) = A := by
        rw [hq, ← hlen_A]
        exact List.take_left
      have hdrop_r : (reduceEvenSteps P).drop (s + 1 + 1) = B := by
        rw [hq]
        have heq_app : A ++ (.U :: B) = (A ++ [.U]) ++ B := by simp
        rw [heq_app, show s + 1 + 1 = (A ++ [DyckStep.U]).length by simp [hlen_A]]
        exact List.drop_left
      ext1
      · apply DyckWord.ext
        dsimp only [twoZeroTwoToDoubleMarked]
        split
        · rename_i L₁ L₂ R' hd
          have hget : parseOddTwo (doubleMarkedToTwoZeroTwo hn d).1.steps =
              some (.caseA L₁ L₂ R') := by rw [← hd, Option.some_get]
          cases hparse.symm.trans hget
        · rename_i P' R' hd
          have hget : parseOddTwo (doubleMarkedToTwoZeroTwo hn d).1.steps =
              some (.caseB P' R') := by rw [← hd, Option.some_get]
          obtain ⟨rfl, rfl⟩ : P = P' ∧ R = R' := by simpa using hparse.symm.trans hget
          rw [toList_word_mkDoubleMarkedFromParts, hr_eq, htake_r, hdrop_r]
          simp only [R, reduceEvenSteps_expandSteps, ← htv]
          exact hl_split.symm
      · ext1
        dsimp only [twoZeroTwoToDoubleMarked]
        split
        · rename_i L₁ L₂ R' hd
          have hget : parseOddTwo (doubleMarkedToTwoZeroTwo hn d).1.steps =
              some (.caseA L₁ L₂ R') := by rw [← hd, Option.some_get]
          cases hparse.symm.trans hget
        · rename_i P' R' hd
          have hget : parseOddTwo (doubleMarkedToTwoZeroTwo hn d).1.steps =
              some (.caseB P' R') := by rw [← hd, Option.some_get]
          obtain ⟨rfl, rfl⟩ : P = P' ∧ R = R' := by simpa using hparse.symm.trans hget
          rw [valleyIdx_val_mkDoubleMarkedFromParts]
          simp only [hr_eq, htake_r, hdrop_r, List.length_append, hlen_A, hlen_B]
          omega
      · ext1
        dsimp only [twoZeroTwoToDoubleMarked]
        split
        · rename_i L₁ L₂ R' hd
          have hget : parseOddTwo (doubleMarkedToTwoZeroTwo hn d).1.steps =
              some (.caseA L₁ L₂ R') := by rw [← hd, Option.some_get]
          cases hparse.symm.trans hget
        · rename_i P' R' hd
          have hget : parseOddTwo (doubleMarkedToTwoZeroTwo hn d).1.steps =
              some (.caseB P' R') := by rw [← hd, Option.some_get]
          obtain ⟨rfl, rfl⟩ : P = P' ∧ R = R' := by simpa using hparse.symm.trans hget
          rw [stepIdx_val_mkDoubleMarkedFromParts]
          simp [hr_eq, s]
    · have hsteps := steps_doubleMarkedToTwoZeroTwo_of_lt_of_ne_zero hn d hlt hret
      have hparse : parseOddTwo (doubleMarkedToTwoZeroTwo hn d).1.steps =
          some (.caseA (expandSteps A) (expandSteps B) R) := by
        rw [hsteps]
        exact parseOddTwo_caseA (isEvenUpList_expandSteps _) (isEvenUpList_expandSteps _)
      ext1
      · apply DyckWord.ext
        dsimp only [twoZeroTwoToDoubleMarked]
        split
        · rename_i L₁ L₂ R' hd
          have hget : parseOddTwo (doubleMarkedToTwoZeroTwo hn d).1.steps =
              some (.caseA L₁ L₂ R') := by rw [← hd, Option.some_get]
          obtain ⟨rfl, rfl, rfl⟩ : expandSteps A = L₁ ∧ expandSteps B = L₂ ∧ R = R' := by
            simpa using hparse.symm.trans hget
          rw [toList_word_mkDoubleMarkedFromParts]
          simp only [R, reduceEvenSteps_expandSteps, ← htv]
          exact hl_split.symm
        · rename_i P' R' hd
          have hget : parseOddTwo (doubleMarkedToTwoZeroTwo hn d).1.steps =
              some (.caseB P' R') := by rw [← hd, Option.some_get]
          cases hparse.symm.trans hget
      · ext1
        dsimp only [twoZeroTwoToDoubleMarked]
        split
        · rename_i L₁ L₂ R' hd
          have hget : parseOddTwo (doubleMarkedToTwoZeroTwo hn d).1.steps =
              some (.caseA L₁ L₂ R') := by rw [← hd, Option.some_get]
          obtain ⟨rfl, rfl, rfl⟩ : expandSteps A = L₁ ∧ expandSteps B = L₂ ∧ R = R' := by
            simpa using hparse.symm.trans hget
          rw [valleyIdx_val_mkDoubleMarkedFromParts]
          simp only [reduceEvenSteps_expandSteps, List.length_append, hlen_A, hlen_B]
          omega
        · rename_i P' R' hd
          have hget : parseOddTwo (doubleMarkedToTwoZeroTwo hn d).1.steps =
              some (.caseB P' R') := by rw [← hd, Option.some_get]
          cases hparse.symm.trans hget
      · ext1
        dsimp only [twoZeroTwoToDoubleMarked]
        split
        · rename_i L₁ L₂ R' hd
          have hget : parseOddTwo (doubleMarkedToTwoZeroTwo hn d).1.steps =
              some (.caseA L₁ L₂ R') := by rw [← hd, Option.some_get]
          obtain ⟨rfl, rfl, rfl⟩ : expandSteps A = L₁ ∧ expandSteps B = L₂ ∧ R = R' := by
            simpa using hparse.symm.trans hget
          rw [stepIdx_val_mkDoubleMarkedFromParts]
          simp [reduceEvenSteps_expandSteps, hlen_A, s]
        · rename_i P' R' hd
          have hget : parseOddTwo (doubleMarkedToTwoZeroTwo hn d).1.steps =
              some (.caseB P' R') := by rw [← hd, Option.some_get]
          cases hparse.symm.trans hget

/-- Explicit combinatorial equivalence between $2_0$-Dyck paths of length $3n$ (`2 ≤ n`) having
two down-steps at odd endpoint height (`downStepCountMod = ![2, n - 2]`) and double-marked
classical Dyck words of semilength `n - 1`. -/
def equivTwoZeroDoubleMarkedValley {n : ℕ} (hn : 2 ≤ n) :
    {p : GenDyckPath 2 0 n // p.downStepCountMod = ![2, n - 2]} ≃ DoubleMarkedValley (n - 1) where
  toFun := twoZeroTwoToDoubleMarked hn
  invFun := doubleMarkedToTwoZeroTwo hn
  left_inv := leftInv_doubleMarked hn
  right_inv := rightInv_doubleMarked hn

/-- Evaluating `equivTwoZeroDoubleMarkedValley` agrees with `twoZeroTwoToDoubleMarked`. -/
@[simp, grind =]
theorem equivTwoZeroDoubleMarkedValley_apply {n : ℕ} (hn : 2 ≤ n)
    (p : {p : GenDyckPath 2 0 n // p.downStepCountMod = ![2, n - 2]}) :
    equivTwoZeroDoubleMarkedValley hn p = twoZeroTwoToDoubleMarked hn p := by rfl

/-- Evaluating `(equivTwoZeroDoubleMarkedValley hn).symm` agrees with
`doubleMarkedToTwoZeroTwo`. -/
@[simp, grind =]
theorem equivTwoZeroDoubleMarkedValley_symm_apply {n : ℕ} (hn : 2 ≤ n)
    (d : DoubleMarkedValley (n - 1)) :
    (equivTwoZeroDoubleMarkedValley hn).symm d = doubleMarkedToTwoZeroTwo hn d := by rfl

/-- For `2 ≤ n`, the number of $2_0$-Dyck paths of length $3n$ with down-step residue counts
`![2, n - 2]` equals the sum of `1`-based valley down-step indices across all classical Dyck words
of semilength `n - 1`. -/
theorem card_pathsWithModCounts_two_zero_two_eq_sum_valleyIndexSum {n : ℕ} (hn : 2 ≤ n) :
    #(GenDyckPath.pathsWithModCounts 2 0 n ![2, n - 2]) =
      ∑ w : {w : DyckWord // w.semilength = n - 1}, valleyIndexSum w.1 := by
  have hsub : #(GenDyckPath.pathsWithModCounts 2 0 n ![2, n - 2]) =
      Fintype.card {p : GenDyckPath 2 0 n // p.downStepCountMod = ![2, n - 2]} := by
    rw [Fintype.card_subtype]
    congr 1
    ext p
    simp
  rw [hsub, Fintype.card_congr (equivTwoZeroDoubleMarkedValley hn),
    card_doubleMarkedValley_eq_sum_valleyIndexSum]

/-- Boundary vanishing for `n < 2`: no $2_0$-Dyck path of length `3 * n` (`n < 2`) can have `2`
down-steps at odd endpoint height, so `#(GenDyckPath.pathsWithModCounts 2 0 n ![2, n - 2]) = 0`. -/
theorem card_pathsWithModCounts_two_zero_two_eq_zero_of_lt {n : ℕ} (hn : n < 2) :
    #(GenDyckPath.pathsWithModCounts 2 0 n ![2, n - 2]) = 0 := by
  refine GenDyckPath.card_pathsWithModCounts_eq_zero_of_sum_ne (by decide : 0 < 2) ?_
  have huniv2 : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [huniv2, Finset.sum_pair (by decide)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  omega

/-! ### 4. Concrete benchmark checks for all three bijection branches at $n = 5$ -/

private lemma isTwoZeroPrefix_of_all_le {l : List DyckStep}
    (h : ∀ m ≤ l.length, 2 * (l.take m).count .D ≤ (l.take m).count .U) :
    IsTwoZeroPrefix l := by
  rw [isTwoZeroPrefix_iff]
  intro k
  have hk : min k l.length ≤ l.length := min_le_right _ _
  have h1 := h (min k l.length) hk
  by_cases hkl : k ≤ l.length
  · rw [min_eq_left hkl] at h1
    simp only [disp2_def]
    omega
  · rw [min_eq_right (le_of_not_ge hkl), List.take_length] at h1
    rw [List.take_of_length_le (le_of_not_ge hkl)]
    simp only [disp2_def]
    omega

private lemma downStepCountMod_two_of_oddDown {n : ℕ} (hn : 2 ≤ n)
    (p : GenDyckPath 2 0 n) (h : oddDownCountAux false p.steps = 2) :
    p.downStepCountMod = ![2, n - 2] :=
  (downStepCountMod_eq_two_sub_two_iff hn p).mpr h

/-- Benchmark $2_0$-Dyck path `[.U, .U, .U, .U, .U, .U, .D, .D, .U, .D, .U, .U, .D, .U, .D]` of
length `15` (`n = 5`) illustrating Case A (odd down-steps separated by two up-steps). -/
def fig6Path : {p : GenDyckPath 2 0 5 // p.downStepCountMod = ![2, 5 - 2]} :=
  ⟨{ steps := [.U, .U, .U, .U, .U, .U, .D, .D, .U, .D, .U, .U, .D, .U, .D]
     count_up := by decide
     count_down := by decide
     height_ge := height_ge_of_isTwoZeroPrefix (isTwoZeroPrefix_of_all_le (by decide)) },
   downStepCountMod_two_of_oddDown (by decide) _ (by simp [oddDownCountAux_def])⟩

/-- Benchmark double-marked Dyck word `UUUDDDUD` of semilength `4` with marked valley at `0`-based
index `5` and marked step at index `4`. -/
def fig6DoubleMarked : DoubleMarkedValley 4 where
  word := ((DyckWord.nest 0).nest).nest + DyckWord.nest 0
  semilength_eq := by rfl
  valleyIdx := ⟨5, by decide⟩
  isValley := by decide
  stepIdx := ⟨4, by decide⟩
  step_le_valley := by decide

/-- Inverse evaluation on `fig6DoubleMarked` recovers `fig6Path`. -/
theorem doubleMarkedToTwoZeroTwo_fig6DoubleMarked :
    doubleMarkedToTwoZeroTwo (by decide : 2 ≤ 5) fig6DoubleMarked = fig6Path := by
  have hword : fig6DoubleMarked.word.toList = [.U, .U, .U, .D, .D, .D, .U, .D] := by decide
  have hne : dyckHeight fig6DoubleMarked.word (fig6DoubleMarked.stepIdx.val + 1) ≠ 0 := by
    rw [dyckHeight_def, hword]
    decide
  ext1; ext1
  have hst := steps_doubleMarkedToTwoZeroTwo_of_lt_of_ne_zero (by decide : 2 ≤ 5)
    fig6DoubleMarked (by decide) hne
  change (doubleMarkedToTwoZeroTwo (by decide : 2 ≤ 5) fig6DoubleMarked).1.steps =
    fig6Path.1.steps
  rw [hst]
  dsimp only [fig6Path, fig6DoubleMarked] at hword ⊢
  rw [hword]
  simp

/-- Forward evaluation on `fig6Path` yields `fig6DoubleMarked` (Case A / Branch 3). -/
theorem twoZeroTwoToDoubleMarked_fig6Path :
    twoZeroTwoToDoubleMarked (by decide : 2 ≤ 5) fig6Path = fig6DoubleMarked := by
  rw [← doubleMarkedToTwoZeroTwo_fig6DoubleMarked]
  exact (equivTwoZeroDoubleMarkedValley (by decide : 2 ≤ 5)).right_inv fig6DoubleMarked

/-- Benchmark $2_0$-Dyck path `[.U, .U, .U, .U, .U, .U, .D, .U, .D, .D, .U, .D, .U, .U, .D]` of
length `15` (`n = 5`) illustrating Case B with no returns before the adjacent odd down-steps. -/
def fig7Path : {p : GenDyckPath 2 0 5 // p.downStepCountMod = ![2, 5 - 2]} :=
  ⟨{ steps := [.U, .U, .U, .U, .U, .U, .D, .U, .D, .D, .U, .D, .U, .U, .D]
     count_up := by decide
     count_down := by decide
     height_ge := height_ge_of_isTwoZeroPrefix (isTwoZeroPrefix_of_all_le (by decide)) },
   downStepCountMod_two_of_oddDown (by decide) _ (by simp [oddDownCountAux_def])⟩

/-- Benchmark double-marked Dyck word `UUDDUDUD` of semilength `4` with both valley and step
markings at `0`-based index `3`. -/
def fig7DoubleMarked : DoubleMarkedValley 4 where
  word := (DyckWord.nest 0).nest + DyckWord.nest 0 + DyckWord.nest 0
  semilength_eq := by rfl
  valleyIdx := ⟨3, by decide⟩
  isValley := by decide
  stepIdx := ⟨3, by decide⟩
  step_le_valley := by decide

/-- Inverse evaluation on `fig7DoubleMarked` recovers `fig7Path`. -/
theorem doubleMarkedToTwoZeroTwo_fig7DoubleMarked :
    doubleMarkedToTwoZeroTwo (by decide : 2 ≤ 5) fig7DoubleMarked = fig7Path := by
  have hword : fig7DoubleMarked.word.toList = [.U, .U, .D, .D, .U, .D, .U, .D] := by decide
  ext1; ext1
  have hst := steps_doubleMarkedToTwoZeroTwo_of_eq (by decide : 2 ≤ 5)
    fig7DoubleMarked (by decide)
  change (doubleMarkedToTwoZeroTwo (by decide : 2 ≤ 5) fig7DoubleMarked).1.steps =
    fig7Path.1.steps
  rw [hst]
  dsimp only [fig7Path, fig7DoubleMarked] at hword ⊢
  rw [hword]
  simp

/-- Forward evaluation on `fig7Path` yields `fig7DoubleMarked` (Case B, no prior return). -/
theorem twoZeroTwoToDoubleMarked_fig7Path :
    twoZeroTwoToDoubleMarked (by decide : 2 ≤ 5) fig7Path = fig7DoubleMarked := by
  rw [← doubleMarkedToTwoZeroTwo_fig7DoubleMarked]
  exact (equivTwoZeroDoubleMarkedValley (by decide : 2 ≤ 5)).right_inv fig7DoubleMarked

/-- Benchmark $2_0$-Dyck path `[.U, .U, .D, .U, .U, .D, .U, .U, .U, .U, .U, .D, .D, .U, .D]` of
length `15` (`n = 5`) illustrating Case B with returns to $y = 0$ before the adjacent odd
down-steps. -/
def fig8Path : {p : GenDyckPath 2 0 5 // p.downStepCountMod = ![2, 5 - 2]} :=
  ⟨{ steps := [.U, .U, .D, .U, .U, .D, .U, .U, .U, .U, .U, .D, .D, .U, .D]
     count_up := by decide
     count_down := by decide
     height_ge := height_ge_of_isTwoZeroPrefix (isTwoZeroPrefix_of_all_le (by decide)) },
   downStepCountMod_two_of_oddDown (by decide) _ (by simp [oddDownCountAux_def])⟩

/-- Benchmark double-marked Dyck word `UDUDUDUD` of semilength `4` with marked valley at `0`-based
index `5` and marked return down-step at index `3`. -/
def fig8DoubleMarked : DoubleMarkedValley 4 where
  word := DyckWord.nest 0 + DyckWord.nest 0 + DyckWord.nest 0 + DyckWord.nest 0
  semilength_eq := by rfl
  valleyIdx := ⟨5, by decide⟩
  isValley := by decide
  stepIdx := ⟨3, by decide⟩
  step_le_valley := by decide

/-- Inverse evaluation on `fig8DoubleMarked` recovers `fig8Path`. -/
theorem doubleMarkedToTwoZeroTwo_fig8DoubleMarked :
    doubleMarkedToTwoZeroTwo (by decide : 2 ≤ 5) fig8DoubleMarked = fig8Path := by
  have hword : fig8DoubleMarked.word.toList = [.U, .D, .U, .D, .U, .D, .U, .D] := by decide
  have hret : dyckHeight fig8DoubleMarked.word (fig8DoubleMarked.stepIdx.val + 1) = 0 := by
    rw [dyckHeight_def, hword]
    decide
  ext1; ext1
  have hst := steps_doubleMarkedToTwoZeroTwo_of_lt_of_return (by decide : 2 ≤ 5)
    fig8DoubleMarked (by decide) hret
  change (doubleMarkedToTwoZeroTwo (by decide : 2 ≤ 5) fig8DoubleMarked).1.steps =
    fig8Path.1.steps
  rw [hst]
  dsimp only [fig8Path, fig8DoubleMarked] at hword ⊢
  rw [hword]
  simp

/-- Forward evaluation on `fig8Path` yields `fig8DoubleMarked` (Case B, with prior return). -/
theorem twoZeroTwoToDoubleMarked_fig8Path :
    twoZeroTwoToDoubleMarked (by decide : 2 ≤ 5) fig8Path = fig8DoubleMarked := by
  rw [← doubleMarkedToTwoZeroTwo_fig8DoubleMarked]
  exact (equivTwoZeroDoubleMarkedValley (by decide : 2 ≤ 5)).right_inv fig8DoubleMarked

end Papers.arxiv_2204_14023
