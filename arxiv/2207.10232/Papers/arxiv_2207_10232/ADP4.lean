module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nawaf Nazir, Shushman Choudhury, Stephen
   Zoepf, Ke Ma, and Chase Dowling, "Optimal, centralized dynamic curbside parking space zoning",
   arXiv:2207.10232 (2022-07-20), https://arxiv.org/abs/2207.10232. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_10232.MIPFormulation
public import Mathlib.Order.WithBot

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Adaptive Dynamic Programming (ADP4) Curbside Allocation Algorithm

Three-loop hybrid Monte Carlo / local-exploitation adaptive dynamic programming (`alg1`, `ADP4`)
and its lack of global optimality guarantees (`sec:ADP`, Section III-C) from Nawaf Nazir,
Shushman Choudhury, Stephen Zoepf, Ke Ma, and Chase Dowling, *Optimal, centralized dynamic curbside
parking space zoning* (`arXiv:2207.10232`, `2022-07-20`, `main.tex`), inside
`namespace Papers.arxiv_2207_10232`.

## Main declarations

`CurbZoningInstance.greedyZoneAt`, `CurbZoningInstance.val_le_greedyZoneAt`,
`adp4LocalGreedyAssign`, `adp4LocalGreedyAssign_def`, `adp4LocalGreedyAssign_apply_ne`,
`pureBinaryMIPObj_adp4LocalGreedyAssign_sub_eq`, `adp4StepScore`, `adp4StepScore_of_feasible`,
`adp4StepScore_of_not_feasible`, `adp4OuterUpdate`, `adp4OuterIter`, `adp4OuterIter_zero`,
`adp4OuterIter_succ`, `adp4StepScore_le_adp4OuterUpdate`, `adp4OuterIter_feasible`,
`adp4OuterIter_obj_mono`, `adp4OuterIter_obj_le_mipOptimal`, `adp4InnerBest`,
`adp4StepScore_le_adp4InnerBest`, `adp4TimeSweep`, `adp4TimeSweep_def`, `adp4Run`, `adp4Run_def`,
`adp4Run_feasible`, `adp4Run_obj_mono`, `adp4Run_obj_le_mipOptimal`,
`adp4Run_greedy_feasible_and_mono`, `exists_adp4_suboptimal_local_trap`,
`exists_adp4Run_improving_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_10232

/-! ### 1. Canonical per-curb greedy zone selector -/

section GreedySelector
variable {T : ℕ} {N M : Type*} [Fintype M] [Nonempty M]

/-- Canonical per-curb greedy zone selector choosing a zone type maximizing `P.val k j i`. -/
noncomputable def CurbZoningInstance.greedyZoneAt (P : CurbZoningInstance T N M)
    (k : Fin T) (j : N) : M :=
  (Finset.exists_max_image (Finset.univ : Finset M) (fun i ↦ P.val k j i)
    Finset.univ_nonempty).choose

/-- Optimality of `CurbZoningInstance.greedyZoneAt` at time `k` and curb `j`. -/
theorem CurbZoningInstance.val_le_greedyZoneAt (P : CurbZoningInstance T N M)
    (k : Fin T) (j : N) (i : M) : P.val k j i ≤ P.val k j (P.greedyZoneAt k j) :=
  (Finset.exists_max_image (Finset.univ : Finset M) (fun i' ↦ P.val k j i')
    Finset.univ_nonempty).choose_spec.2 i (Finset.mem_univ i)
end GreedySelector

/-! ### 2. Local greedy update and exact single-stage objective bridge -/

section ADP4Local
variable {T : ℕ} {N M : Type*} [DecidableEq N]

/-- Local greedy update of `a` at step `k` on curb subset `S`, setting `bestAt j` for `j ∈ S`. -/
def adp4LocalGreedyAssign (a : Fin T → N → M) (k : Fin T) (S : Finset N) (bestAt : N → M) :
    Fin T → N → M := fun k' j ↦ if k' = k ∧ j ∈ S then bestAt j else a k' j

lemma adp4LocalGreedyAssign_def (a : Fin T → N → M) (k : Fin T) (S : Finset N) (bestAt : N → M) :
    adp4LocalGreedyAssign a k S bestAt = fun k' j ↦ if k' = k ∧ j ∈ S then bestAt j else a k' j :=
  by unfold adp4LocalGreedyAssign; rfl
@[simp, grind =] lemma adp4LocalGreedyAssign_apply_ne (a : Fin T → N → M) (k : Fin T)
    (S : Finset N) (bestAt : N → M) {k' : Fin T} (hk : k' ≠ k) (j : N) :
    adp4LocalGreedyAssign a k S bestAt k' j = a k' j := by simp [adp4LocalGreedyAssign_def, hk]
end ADP4Local

/-- Comparing `pureBinaryMIPObj` across two local updates at `k` equals comparing stage reward. -/
theorem pureBinaryMIPObj_adp4LocalGreedyAssign_sub_eq {T : ℕ} {N M : Type*}
    [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]
    (P : CurbZoningInstance T N M) (a : Fin T → N → M) (k : Fin T)
    (S₁ S₂ : Finset N) (bestAt : N → M) :
    P.pureBinaryMIPObj (oneHotOfAssign (adp4LocalGreedyAssign a k S₁ bestAt)) -
        P.pureBinaryMIPObj (oneHotOfAssign (adp4LocalGreedyAssign a k S₂ bestAt)) =
      P.stageMIPReward k.1 (adp4LocalGreedyAssign a k S₁ bestAt k) -
        P.stageMIPReward k.1 (adp4LocalGreedyAssign a k S₂ bestAt k) := by
  rw [P.pureBinaryMIPObj_oneHotOfAssign_eq_sum_stageMIPReward,
    P.pureBinaryMIPObj_oneHotOfAssign_eq_sum_stageMIPReward, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_single k (fun k' _ hk' ↦ ?_) (fun hk ↦ absurd (Finset.mem_univ k) hk)
  rw [funext fun j ↦ adp4LocalGreedyAssign_apply_ne a k S₁ bestAt hk' j,
    funext fun j ↦ adp4LocalGreedyAssign_apply_ne a k S₂ bestAt hk' j, sub_self]

/-! ### 3. Penalized step score and outer incumbent iteration -/

section ADP4Outer
variable {T : ℕ} {N M : Type*} [Fintype N] [Fintype M] [DecidableEq M]

/-- Penalized step score of `a`: `P.pureBinaryMIPObj (oneHotOfAssign a)` if feasible, else `⊥`. -/
noncomputable def adp4StepScore (P : CurbZoningInstance T N M) (a : Fin T → N → M) : WithBot ℝ := by
  classical exact if P.IsPureBinaryFeasible (oneHotOfAssign a)
    then (P.pureBinaryMIPObj (oneHotOfAssign a) : WithBot ℝ) else ⊥

lemma adp4StepScore_of_feasible {P : CurbZoningInstance T N M} {a : Fin T → N → M}
    (ha : P.IsPureBinaryFeasible (oneHotOfAssign a)) :
    adp4StepScore P a = (P.pureBinaryMIPObj (oneHotOfAssign a) : WithBot ℝ) := by
  classical unfold adp4StepScore; simp only [ha, ↓reduceIte]
lemma adp4StepScore_of_not_feasible {P : CurbZoningInstance T N M} {a : Fin T → N → M}
    (ha : ¬ P.IsPureBinaryFeasible (oneHotOfAssign a)) : adp4StepScore P a = ⊥ := by
  classical unfold adp4StepScore; simp only [ha, ↓reduceIte]

/-- Outer-loop incumbent update: replaces `incumbent` with `cand` when score does not drop. -/
noncomputable def adp4OuterUpdate (P : CurbZoningInstance T N M)
    (incumbent cand : Fin T → N → M) : Fin T → N → M := by
  classical exact if adp4StepScore P incumbent ≤ adp4StepScore P cand then cand else incumbent

/-- Sequence of incumbents produced by `p` outer-loop iterations from initial schedule `a₀`. -/
noncomputable def adp4OuterIter (P : CurbZoningInstance T N M) (a₀ : Fin T → N → M)
    (cands : ℕ → Fin T → N → M) : ℕ → Fin T → N → M
  | 0 => a₀
  | p + 1 => adp4OuterUpdate P (adp4OuterIter P a₀ cands p) (cands p)

lemma adp4OuterIter_zero (P : CurbZoningInstance T N M) (a₀ : Fin T → N → M)
    (cands : ℕ → Fin T → N → M) : adp4OuterIter P a₀ cands 0 = a₀ := by rw [adp4OuterIter]
lemma adp4OuterIter_succ (P : CurbZoningInstance T N M) (a₀ : Fin T → N → M)
    (cands : ℕ → Fin T → N → M) (p : ℕ) : adp4OuterIter P a₀ cands (p + 1) =
    adp4OuterUpdate P (adp4OuterIter P a₀ cands p) (cands p) := by rw [adp4OuterIter]

/-- Monotonicity of `adp4StepScore` under a single outer-loop incumbent update. -/
theorem adp4StepScore_le_adp4OuterUpdate (P : CurbZoningInstance T N M)
    (incumbent cand : Fin T → N → M) :
    adp4StepScore P incumbent ≤ adp4StepScore P (adp4OuterUpdate P incumbent cand) := by
  classical unfold adp4OuterUpdate; split_ifs with h; exacts [h, le_rfl]

/-- **Feasibility preservation**: from feasible `a₀`, every outer iterate remains feasible. -/
theorem adp4OuterIter_feasible (P : CurbZoningInstance T N M) {a₀ : Fin T → N → M}
    (cands : ℕ → Fin T → N → M) (ha₀ : P.IsPureBinaryFeasible (oneHotOfAssign a₀)) :
    ∀ p : ℕ, P.IsPureBinaryFeasible (oneHotOfAssign (adp4OuterIter P a₀ cands p))
  | 0 => ha₀
  | p + 1 => by
    classical have ih := adp4OuterIter_feasible P cands ha₀ p
    rw [adp4OuterIter_succ]; unfold adp4OuterUpdate; split_ifs with h
    · by_contra hnot; rw [adp4StepScore_of_feasible ih, adp4StepScore_of_not_feasible hnot] at h
      exact not_le_of_gt (WithBot.bot_lt_coe _) h
    · exact ih

/-- **Monotone nondecreasing objective**: from feasible `a₀`, `pureBinaryMIPObj` is
nondecreasing across outer iterations `p ≤ q`. -/
theorem adp4OuterIter_obj_mono (P : CurbZoningInstance T N M) {a₀ : Fin T → N → M}
    (cands : ℕ → Fin T → N → M) (ha₀ : P.IsPureBinaryFeasible (oneHotOfAssign a₀))
    {p q : ℕ} (hpq : p ≤ q) :
    P.pureBinaryMIPObj (oneHotOfAssign (adp4OuterIter P a₀ cands p)) ≤
      P.pureBinaryMIPObj (oneHotOfAssign (adp4OuterIter P a₀ cands q)) := by
  have hstep : ∀ n : ℕ, P.pureBinaryMIPObj (oneHotOfAssign (adp4OuterIter P a₀ cands n)) ≤
      P.pureBinaryMIPObj (oneHotOfAssign (adp4OuterIter P a₀ cands (n + 1))) := fun n ↦ by
    have hs := adp4StepScore_le_adp4OuterUpdate P (adp4OuterIter P a₀ cands n) (cands n)
    rw [← adp4OuterIter_succ, adp4StepScore_of_feasible (adp4OuterIter_feasible P cands ha₀ n),
      adp4StepScore_of_feasible (adp4OuterIter_feasible P cands ha₀ (n + 1))] at hs
    exact WithBot.coe_le_coe.mp hs
  induction hpq with | refl => exact le_rfl | step _ ih => exact ih.trans (hstep _)

/-- **Global MIP upper bound**: every outer iterate from feasible `a₀` respects MIP optimality. -/
theorem adp4OuterIter_obj_le_mipOptimal {P : CurbZoningInstance T N M} {a₀ : Fin T → N → M}
    (cands : ℕ → Fin T → N → M) (ha₀ : P.IsPureBinaryFeasible (oneHotOfAssign a₀))
    {uStar : Fin T → N → M → ℝ} {wStar : Fin T → M → ℝ}
    (hopt : P.IsMIPOptimal uStar wStar) (p : ℕ) :
    P.pureBinaryMIPObj (oneHotOfAssign (adp4OuterIter P a₀ cands p)) ≤ P.mipObj uStar wStar := by
  rw [P.pureBinaryMIPObj_def]; exact (P.isMIPOptimal_iff.mp hopt).2 _ _
    (P.isMIPFeasible_distQuadForm (adp4OuterIter_feasible P cands ha₀ p))
end ADP4Outer

/-! ### 4. Nested inner/middle/outer loops of ADP4 -/

section ADP4NestedLoops
variable {T : ℕ} {N M Q : Type*} [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]
  [Fintype Q] [Nonempty Q]

/-- Inner-loop `argmax` selection at step `k` over sampled subsets `S q`. -/
noncomputable def adp4InnerBest (P : CurbZoningInstance T N M) (a : Fin T → N → M) (k : Fin T)
    (S : Q → Finset N) (bestAt : N → M) : Fin T → N → M := by
  classical exact adp4LocalGreedyAssign a k (S (Finset.exists_max_image (Finset.univ : Finset Q)
    (fun q ↦ adp4StepScore P (adp4LocalGreedyAssign a k (S q) bestAt))
    Finset.univ_nonempty).choose) bestAt

/-- Inner-loop optimality of `adp4InnerBest` over all sampled subsets `q : Q`. -/
theorem adp4StepScore_le_adp4InnerBest (P : CurbZoningInstance T N M) (a : Fin T → N → M)
    (k : Fin T) (S : Q → Finset N) (bestAt : N → M) (q : Q) :
    adp4StepScore P (adp4LocalGreedyAssign a k (S q) bestAt) ≤
      adp4StepScore P (adp4InnerBest P a k S bestAt) := by
  classical exact (Finset.exists_max_image (Finset.univ : Finset Q)
    (fun q' ↦ adp4StepScore P (adp4LocalGreedyAssign a k (S q') bestAt))
    Finset.univ_nonempty).choose_spec.2 q (Finset.mem_univ q)

/-- Middle time-horizon sweep across `k = 0, ..., T - 1`. -/
noncomputable def adp4TimeSweep (P : CurbZoningInstance T N M) (a : Fin T → N → M)
    (S : Fin T → Q → Finset N) (bestAt : Fin T → N → M) : Fin T → N → M :=
  Fin.foldl T (fun cur k ↦ adp4InnerBest P cur k (S k) (bestAt k)) a

lemma adp4TimeSweep_def (P : CurbZoningInstance T N M) (a : Fin T → N → M)
    (S : Fin T → Q → Finset N) (bestAt : Fin T → N → M) : adp4TimeSweep P a S bestAt =
    Fin.foldl T (fun cur k ↦ adp4InnerBest P cur k (S k) (bestAt k)) a := by
  unfold adp4TimeSweep; rfl

/-- Full three-loop execution of `ADP4` over time-sweep proposals. -/
noncomputable def adp4Run (P : CurbZoningInstance T N M) (a₀ : Fin T → N → M)
    (seeds : ℕ → Fin T → N → M) (S : ℕ → Fin T → Q → Finset N)
    (bestAt : Fin T → N → M) : ℕ → Fin T → N → M :=
  adp4OuterIter P a₀ fun p ↦ adp4TimeSweep P (seeds p) (S p) bestAt

lemma adp4Run_def (P : CurbZoningInstance T N M) (a₀ : Fin T → N → M)
    (seeds : ℕ → Fin T → N → M) (S : ℕ → Fin T → Q → Finset N) (bestAt : Fin T → N → M) :
    adp4Run P a₀ seeds S bestAt =
      adp4OuterIter P a₀ fun p ↦ adp4TimeSweep P (seeds p) (S p) bestAt := by unfold adp4Run; rfl

/-- **Feasibility preservation of three-loop `ADP4`** from any feasible initial schedule `a₀`. -/
theorem adp4Run_feasible (P : CurbZoningInstance T N M) {a₀ : Fin T → N → M}
    (seeds : ℕ → Fin T → N → M) (S : ℕ → Fin T → Q → Finset N) (bestAt : Fin T → N → M)
    (ha₀ : P.IsPureBinaryFeasible (oneHotOfAssign a₀)) (p : ℕ) :
    P.IsPureBinaryFeasible (oneHotOfAssign (adp4Run P a₀ seeds S bestAt p)) :=
  adp4OuterIter_feasible P _ ha₀ p

/-- **Monotone nondecreasing objective of three-loop `ADP4`** across `p ≤ r`. -/
theorem adp4Run_obj_mono (P : CurbZoningInstance T N M) {a₀ : Fin T → N → M}
    (seeds : ℕ → Fin T → N → M) (S : ℕ → Fin T → Q → Finset N) (bestAt : Fin T → N → M)
    (ha₀ : P.IsPureBinaryFeasible (oneHotOfAssign a₀)) {p r : ℕ} (hpr : p ≤ r) :
    P.pureBinaryMIPObj (oneHotOfAssign (adp4Run P a₀ seeds S bestAt p)) ≤
      P.pureBinaryMIPObj (oneHotOfAssign (adp4Run P a₀ seeds S bestAt r)) :=
  adp4OuterIter_obj_mono P _ ha₀ hpr

/-- **Global MIP upper bound on three-loop `ADP4`** at any MIP optimum. -/
theorem adp4Run_obj_le_mipOptimal {P : CurbZoningInstance T N M} {a₀ : Fin T → N → M}
    (seeds : ℕ → Fin T → N → M) (S : ℕ → Fin T → Q → Finset N) (bestAt : Fin T → N → M)
    (ha₀ : P.IsPureBinaryFeasible (oneHotOfAssign a₀))
    {uStar : Fin T → N → M → ℝ} {wStar : Fin T → M → ℝ}
    (hopt : P.IsMIPOptimal uStar wStar) (p : ℕ) :
    P.pureBinaryMIPObj (oneHotOfAssign (adp4Run P a₀ seeds S bestAt p)) ≤ P.mipObj uStar wStar :=
  adp4OuterIter_obj_le_mipOptimal _ ha₀ hopt p

/-- Canonical greedy `ADP4` (`bestAt := P.greedyZoneAt`) preserves feasibility, monotonicity, and
the global MIP upper bound. -/
theorem adp4Run_greedy_feasible_and_mono [Nonempty M] (P : CurbZoningInstance T N M)
    {a₀ : Fin T → N → M} (seeds : ℕ → Fin T → N → M) (S : ℕ → Fin T → Q → Finset N)
    (ha₀ : P.IsPureBinaryFeasible (oneHotOfAssign a₀)) :
    (∀ p : ℕ, P.IsPureBinaryFeasible (oneHotOfAssign (adp4Run P a₀ seeds S P.greedyZoneAt p))) ∧
    (∀ {p r : ℕ}, p ≤ r →
      P.pureBinaryMIPObj (oneHotOfAssign (adp4Run P a₀ seeds S P.greedyZoneAt p)) ≤
        P.pureBinaryMIPObj (oneHotOfAssign (adp4Run P a₀ seeds S P.greedyZoneAt r))) ∧
    (∀ {uStar : Fin T → N → M → ℝ} {wStar : Fin T → M → ℝ}, P.IsMIPOptimal uStar wStar → ∀ p : ℕ,
      P.pureBinaryMIPObj (oneHotOfAssign (adp4Run P a₀ seeds S P.greedyZoneAt p)) ≤
        P.mipObj uStar wStar) :=
  ⟨adp4Run_feasible P seeds S P.greedyZoneAt ha₀,
   fun hpr ↦ adp4Run_obj_mono P seeds S P.greedyZoneAt ha₀ hpr,
   fun hopt p ↦ adp4Run_obj_le_mipOptimal seeds S P.greedyZoneAt ha₀ hopt p⟩
end ADP4NestedLoops

/-! ### 5. Suboptimal local-trap counterexample and non-vacuous execution witness -/

/-- **Lack of global optimality guarantee for local greedy ADP4**: a feasible instance and `a₀`
where every single-curb greedy update is infeasible or non-improving despite a better `aOpt`. -/
theorem exists_adp4_suboptimal_local_trap :
    ∃ (P : CurbZoningInstance 1 (Fin 2) ZoneType) (a₀ aOpt : Fin 1 → Fin 2 → ZoneType),
      0 ≤ P.regWeight ∧ P.IsPureBinaryFeasible (oneHotOfAssign a₀) ∧
      P.IsPureBinaryFeasible (oneHotOfAssign aOpt) ∧
      P.pureBinaryMIPObj (oneHotOfAssign a₀) < P.pureBinaryMIPObj (oneHotOfAssign aOpt) ∧
      (∀ (j₀ : Fin 2) (bestAt : Fin 2 → ZoneType),
        (∀ j i, P.val 0 j i ≤ P.val 0 j (bestAt j)) →
        let a' := adp4LocalGreedyAssign a₀ 0 {j₀} bestAt
        ¬ P.IsPureBinaryFeasible (oneHotOfAssign a') ∨
          P.pureBinaryMIPObj (oneHotOfAssign a') ≤ P.pureBinaryMIPObj (oneHotOfAssign a₀)) := by
  let P : CurbZoningInstance 1 (Fin 2) ZoneType :=
    { val := fun _ _ i ↦ match i with | .pp => 1 | .cv => 2 | .bus => 0
      changeBound := 0, lower := fun _ ↦ 0, upper := fun _ ↦ 2
      distMat := Matrix.of fun j₁ j₂ ↦ if j₁ = j₂ then 0 else 10, regWeight := 1 }
  let a₀ : Fin 1 → Fin 2 → ZoneType := fun _ _ ↦ .pp
  let aOpt : Fin 1 → Fin 2 → ZoneType := fun _ _ ↦ .cv
  have hfeas : ∀ a : Fin 1 → Fin 2 → ZoneType, P.IsPureBinaryFeasible (oneHotOfAssign a) :=
    fun a ↦ by
    rw [P.isPureBinaryFeasible_iff, P.satisfiesChangeBound_iff, P.satisfiesTypeCountBounds_iff]
    refine ⟨isBinaryOneHot_oneHotOfAssign a, fun k ↦ Fin.elim0 k, fun k i ↦ ?_⟩
    simp only [P, typeCount_def, Fin.sum_univ_two, oneHotOfAssign_apply]
    exact ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩
  have heval : ∀ a : Fin 1 → Fin 2 → ZoneType, P.pureBinaryMIPObj (oneHotOfAssign a) =
      P.val 0 0 (a 0 0) + P.val 0 1 (a 0 1) + 20 * if a 0 0 = a 0 1 then 1 else 0 := fun a ↦ by
    simp only [CurbZoningInstance.pureBinaryMIPObj_def, CurbZoningInstance.mipObj_def,
      CurbZoningInstance.totalUtility_def, CurbZoningInstance.curbUtility_def,
      CurbZoningInstance.distQuadForm_eq_sum, Fin.sum_univ_one, Fin.sum_univ_two, sum_zoneType,
      oneHotOfAssign_apply, Matrix.of_apply, P]
    cases a 0 0 <;> cases a 0 1 <;> norm_num
  refine ⟨P, a₀, aOpt, by norm_num [P], hfeas a₀, hfeas aOpt,
    by rw [heval, heval]; norm_num [P, a₀, aOpt], fun j₀ bestAt hbest ↦ ?_⟩
  have hbestCv : ∀ j : Fin 2, bestAt j = .cv := fun j ↦ by
    have hcv := hbest j .cv
    cases h : bestAt j with | pp => norm_num [P, h] at hcv | cv => rfl | bus => norm_num [P,
      h] at hcv
  right; rw [heval, heval]; fin_cases j₀ <;> norm_num [adp4LocalGreedyAssign_def, hbestCv, P, a₀]

/-- Non-vacuous intended-domain witness for three-loop greedy `ADP4` on a non-degenerate
`CurbZoningInstance 2 (Fin 3) ZoneType` preserving feasibility, strictly improving, and attaining
the global MIP optimum. -/
theorem exists_adp4Run_improving_witness :
    ∃ (P : CurbZoningInstance 2 (Fin 3) ZoneType) (a₀ : Fin 2 → Fin 3 → ZoneType)
      (seeds : ℕ → Fin 2 → Fin 3 → ZoneType) (S : ℕ → Fin 2 → Unit → Finset (Fin 3)),
      0 < P.regWeight ∧ P.distMat ≠ 0 ∧ 0 < P.changeBound ∧ (∀ i, 1 ≤ P.lower i) ∧
      P.IsPureBinaryFeasible (oneHotOfAssign a₀) ∧
      let a₁ := adp4Run P a₀ seeds S P.greedyZoneAt 1
      P.IsPureBinaryFeasible (oneHotOfAssign a₁) ∧
      P.pureBinaryMIPObj (oneHotOfAssign a₀) < P.pureBinaryMIPObj (oneHotOfAssign a₁) ∧
      P.IsMIPOptimal (oneHotOfAssign a₁) (P.distQuadForm (oneHotOfAssign a₁)) := by
  let row0 : Fin 3 → ZoneType := fun j ↦ if j.1 = 0 then .pp else if j.1 = 1 then .cv else .bus
  let row1 : Fin 3 → ZoneType := fun j ↦ if j.1 = 0 then .cv else if j.1 = 1 then .pp else .bus
  let target : Fin 2 → Fin 3 → ZoneType := fun _ ↦ row0
  let P : CurbZoningInstance 2 (Fin 3) ZoneType :=
    { val := fun _ j i ↦ if i = row0 j then 10 else 0
      changeBound := 2, lower := fun _ ↦ 1, upper := fun _ ↦ 2
      distMat := Matrix.of fun j₁ j₂ : Fin 3 ↦ if j₁ = j₂ then 0 else 1, regWeight := 1 }
  let a₀ : Fin 2 → Fin 3 → ZoneType := fun _ ↦ row1
  let S : ℕ → Fin 2 → Unit → Finset (Fin 3) := fun _ _ _ ↦ Finset.univ
  have hgreedy : P.greedyZoneAt = target := by
    funext k j; by_contra hne
    have hle := P.val_le_greedyZoneAt k j (target k j)
    simp only [P, target, ↓reduceIte, hne] at hle; norm_num at hle
  have hquad : ∀ f : Fin 3 → ZoneType,
      (∀ i : ZoneType, (1 : ℝ) ≤ ∑ j : Fin 3, if i = f j then 1 else 0) →
      ∀ i : ZoneType, P.stepDistQuad f i = 0 := fun f hf i ↦ by
    simp only [CurbZoningInstance.stepDistQuad_apply, dotProduct, Matrix.mulVec,
      Fin.sum_univ_three, Matrix.of_apply, P]
    have hpp := hf .pp; have hcv := hf .cv; have hbus := hf .bus
    simp only [Fin.sum_univ_three] at hpp hcv hbus
    cases h0 : f 0 <;> cases h1 : f 1 <;> cases h2 : f 2 <;>
      simp only [h0, h1, h2, reduceCtorEq, ↓reduceIte] at hpp hcv hbus <;>
      first | linarith | (cases i <;> simp [Fin.ext_iff])
  have hfeasOf : ∀ a : Fin 2 → Fin 3 → ZoneType,
      (∀ k, a k = row0 ∨ a k = row1) → P.IsPureBinaryFeasible (oneHotOfAssign a) := fun a ha ↦ by
    rw [P.isPureBinaryFeasible_iff, P.satisfiesChangeBound_iff, P.satisfiesTypeCountBounds_iff]
    refine ⟨isBinaryOneHot_oneHotOfAssign a, fun k ↦ ?_, fun k i ↦ ?_⟩
    · fin_cases k; rw [stepChangeCount_oneHotOfAssign_eq, switchCard_def]
      have h2 : a 1 2 = a 0 2 := by
        rcases ha 0 with h0 | h0 <;> rcases ha 1 with h1 | h1 <;> simp [h0, h1, row0, row1]
      dsimp only [P]
      exact le_trans (Nat.cast_le.mpr (Finset.card_le_card (t := ({0, 1} : Finset (Fin 3)))
        fun j hj ↦ by fin_cases j <;> simp_all [Fin.ext_iff])) (by norm_num)
    · rcases ha k with hk | hk <;>
        simp only [P, hk, typeCount_def, Fin.sum_univ_three, oneHotOfAssign_apply, row0,
          row1] <;> cases i <;> norm_num
  have ha₀Feas : P.IsPureBinaryFeasible (oneHotOfAssign a₀) := hfeasOf a₀ fun _ ↦ Or.inr rfl
  have htargetFeas : P.IsPureBinaryFeasible (oneHotOfAssign target) :=
    hfeasOf target fun _ ↦ Or.inl rfl
  have hobjOf : ∀ a : Fin 2 → Fin 3 → ZoneType, (∀ k, a k = row0 ∨ a k = row1) →
      P.pureBinaryMIPObj (oneHotOfAssign a) = ∑ k : Fin 2, ∑ j : Fin 3, P.val k j (a k j) :=
    fun a ha ↦ by
      rw [P.pureBinaryMIPObj_oneHotOfAssign_eq_sum_stageMIPReward]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hq : P.stepDistQuad (a k) = fun _ ↦ 0 := funext (hquad (a k) fun i ↦ by
        rcases ha k with hk | hk <;> simp only [hk, Fin.sum_univ_three, row0, row1] <;>
          cases i <;> norm_num)
      simp only [CurbZoningInstance.stageMIPReward_def, k.is_lt, ↓reduceDIte, hq,
        Finset.sum_const_zero, mul_zero, add_zero, P]
  have ha₀Obj : P.pureBinaryMIPObj (oneHotOfAssign a₀) = 20 := by
    rw [hobjOf a₀ fun _ ↦ Or.inr rfl]
    simp only [Fin.sum_univ_two, Fin.sum_univ_three, P, a₀, row0, row1]; norm_num
  have htargetObj : P.pureBinaryMIPObj (oneHotOfAssign target) = 60 := by
    rw [hobjOf target fun _ ↦ Or.inl rfl]
    simp only [Fin.sum_univ_two, Fin.sum_univ_three, P, target, row0]; norm_num
  have ha1Eq : adp4Run P a₀ (fun _ ↦ a₀) S P.greedyZoneAt 1 = target := by
    rw [adp4Run_def, adp4OuterIter_succ, adp4OuterIter_zero, adp4TimeSweep_def, hgreedy]
    have hsweep : Fin.foldl 2 (fun cur k ↦ adp4InnerBest P cur k (S 0 k) (target k)) a₀ =
        target := by
      rw [Fin.foldl_succ, Fin.foldl_succ, Fin.foldl_zero]; funext k j
      fin_cases k <;> fin_cases j <;>
        simp [adp4InnerBest, adp4LocalGreedyAssign_def, S, target, a₀, row0, row1]
    rw [hsweep]; classical unfold adp4OuterUpdate
    have hs : adp4StepScore P a₀ ≤ adp4StepScore P target := by
      rw [adp4StepScore_of_feasible ha₀Feas, adp4StepScore_of_feasible htargetFeas, ha₀Obj,
        htargetObj]; exact WithBot.coe_le_coe.mpr (by norm_num)
    simp only [hs, ↓reduceIte]
  refine ⟨P, a₀, fun _ ↦ a₀, S, by norm_num [P],
    fun h ↦ by simpa [P] using congrFun (congrFun h 0) 1,
    by norm_num [P], fun _ ↦ by norm_num [P], ha₀Feas, ?_⟩
  rw [ha1Eq]
  refine ⟨htargetFeas, by linarith [ha₀Obj, htargetObj],
    P.isMIPOptimal_iff.mpr ⟨P.isMIPFeasible_distQuadForm htargetFeas, fun u' w' h' ↦ ?_⟩⟩
  have hbin' := P.isPureBinaryFeasible_iff.mp (P.isMIPFeasible_iff.mp h').1
  obtain ⟨a', ha', _⟩ := (isBinaryOneHot_iff_existsUnique_assign u').mp hbin'.1
  subst ha'
  calc P.mipObj (oneHotOfAssign a') w'
      ≤ P.pureBinaryMIPObj (oneHotOfAssign a') :=
        P.mipObj_le_pureBinaryMIPObj (by norm_num [P]) (P.isMIPFeasible_iff.mp h').2
    _ = ∑ k : Fin 2, P.stageMIPReward k.1 (a' k) :=
        P.pureBinaryMIPObj_oneHotOfAssign_eq_sum_stageMIPReward a'
    _ ≤ ∑ _k : Fin 2, (30 : ℝ) := Finset.sum_le_sum fun k _ ↦ by
        have hcnt : ∀ i : ZoneType, (1 : ℝ) ≤ ∑ j : Fin 3, if i = a' k j then 1 else 0 := fun i ↦ by
          have hi := ((P.satisfiesTypeCountBounds_iff.mp hbin'.2.2) k i).1
          simp only [typeCount_def, oneHotOfAssign_apply, P] at hi; exact hi
        rw [CurbZoningInstance.stageMIPReward_def]
        simp only [k.is_lt, ↓reduceDIte, hquad (a' k) hcnt, Finset.sum_const_zero, mul_zero,
          add_zero]
        exact le_trans (Finset.sum_le_sum (g := fun _ : Fin 3 ↦ (10 : ℝ)) fun j _ ↦ by
          simp only [P]; split_ifs <;> norm_num) (by norm_num)
    _ = P.mipObj (oneHotOfAssign target) (P.distQuadForm (oneHotOfAssign target)) := by
        rw [← P.pureBinaryMIPObj_def, htargetObj]; norm_num

end Papers.arxiv_2207_10232
