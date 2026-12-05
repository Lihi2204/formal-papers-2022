module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evripidis Bampis, Bruno Escoffier, Paul
   Youssef, "Online 2-stage Stable Matching", arXiv:2207.02057,
   https://arxiv.org/abs/2207.02057. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_02057.Defs
public import Papers.arxiv_2207_02057.Dominance
public import Papers.arxiv_2207_02057.MaxWeight
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Algorithm `Opt-2-Stage` and Theorem 1 for `2-A-SMP`

Formalizes the online algorithm `Opt-2-Stage` (`main.tex:278-282`) and **Theorem 1**
(`main.tex:284-296`) of E. Bampis, B. Escoffier, and P. Youssef,
*Online 2-stage Stable Matching* (`arXiv:2207.02057`), including:

* a type-enforced online algorithm model (`OnlineTwoStageArrivalAlg`) where stage 1 receives only
  the standalone stage-1 sub-instance `CompleteInstance m n₁`, with no access to future women;
* exact optimality of `opt2Stage` and `opt2StageOnlineAlg` for minimizing `|M₁ \ M₂|`;
* polynomial complexity bounds for both stages (stage-1 Gale–Shapley rejections `≤ m * |W₁|`,
  stage-2 Birkhoff poset size `≤ m * n`, and Picard–Edmonds–Karp augmentations `≤ (m * n + 2)^3`);
* a concrete non-vacuity witness on a `2 × 3` instance with multiple stage-1 stable matchings.

## Main definitions

* `opt2StageWeight`: indicator weight `1` on stage-1 pairs `(u, w) ∈ M₁`, `0` otherwise.
* `opt2StageStage1`, `opt2StageStage2`: the two stages of `Opt-2-Stage` on
  `TwoStageArrivalInstance m n`.
* `OnlineTwoStageArrivalAlg`, `opt2StageOnlineAlg`: type-enforced online algorithm model and its
  instantiation by `Opt-2-Stage`.

## Main results

* `opt2StageStage1_causal`: causality of stage 1 (depends only on `(U, W₁)` preferences).
* `opt2Stage_isOptimal`, `opt2StageOnlineAlg_isOptimal`: **Theorem 1** (`main.tex:284-296`),
  optimality of `Opt-2-Stage` for `2-A-SMP`.
* `opt2Stage_stage1_rejections_le`, `opt2Stage_stage2_augmentations_le`: polynomial step and
  augmentation bounds.
-/

public section

namespace Papers.arxiv_2207_02057

open Cslib.Algorithms.Lean.StableMatching
open Cslib.Algorithms.Lean.MaxFlow

/-! ### Stage-2 indicator weights and `Opt-2-Stage` on `TwoStageArrivalInstance` -/

/-- Indicator edge weight assigning `1` to every pair `(u, w)` matched in `M₁` and `0` to all
other pairs (`main.tex:281`). -/
@[expose] def opt2StageWeight {m n : ℕ} (M₁ : PartialMatching m n) : Fin m → Fin n → ℤ :=
  fun u w => if M₁ u = some w then 1 else 0

/-- The total weight of `M₂` under `opt2StageWeight M₁` equals `|M₁ ∩ M₂|` (`main.tex:294`). -/
theorem matchingWeight_opt2StageWeight {m n : ℕ} (M₁ M₂ : PartialMatching m n) :
    matchingWeight (opt2StageWeight M₁) M₂ = ((sharedPairs M₁ M₂).card : ℤ) := by
  have h1 : matchingWeight (opt2StageWeight M₁) M₂ =
      ∑ u : Fin m, if (M₁ u).isSome ∧ M₁ u = M₂ u then (1 : ℤ) else 0 := by
    unfold opt2StageWeight
    rw [matchingWeight_ite_one_zero]
    refine Finset.sum_congr rfl fun u _ => ?_
    cases h2 : M₂ u <;> cases h1u : M₁ u <;> simp
  have h2 : (∑ u : Fin m, if (M₁ u).isSome ∧ M₁ u = M₂ u then (1 : ℤ) else 0) =
      ((Finset.univ.filter fun u : Fin m => (M₁ u).isSome ∧ M₁ u = M₂ u).card : ℤ) := by
    simp [Finset.sum_ite]
  have hcard : (Finset.univ.filter fun u : Fin m => (M₁ u).isSome ∧ M₁ u = M₂ u).card =
      (sharedPairs M₁ M₂).card := by
    refine Finset.card_bij (fun u hu => (u, (M₁ u).get (Finset.mem_filter.1 hu).2.1))
      (fun u hu => ?_)
      (fun _ _ _ _ hEq => congrArg Prod.fst hEq)
      (fun p hp => ?_)
    · have ⟨hs, heq⟩ := (Finset.mem_filter.1 hu).2
      rw [mem_sharedPairs]
      have hsome : M₁ u = some ((M₁ u).get hs) := (Option.some_get hs).symm
      exact ⟨hsome, heq.symm.trans hsome⟩
    · have ⟨h1p, h2p⟩ := mem_sharedPairs.1 hp
      have hs : (M₁ p.1).isSome := by simp [h1p]
      refine ⟨p.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, hs, h1p.trans h2p.symm⟩, ?_⟩
      refine Prod.ext rfl ?_
      exact Option.some.inj ((Option.some_get hs).trans h1p)
  rw [h1, h2, hcard]

/-- Stage 1 of `Opt-2-Stage` (`main.tex:280`): compute the men-optimal stable matching
`M*₁ ∈ Δ₁`. -/
@[expose] def opt2StageStage1 {m n : ℕ} (I : TwoStageArrivalInstance m n) : PartialMatching m n :=
  I.stage1MenOptimal

/-- Stage 2 of `Opt-2-Stage` (`main.tex:281`): compute a maximum-weight stable matching `M*₂ ∈ Δ₂`
with weight `1` on pairs in `M*₁` and `0` otherwise. -/
def opt2StageStage2 {m n : ℕ} (I : TwoStageArrivalInstance m n) : PartialMatching m n :=
  maxWeightStableMatching I.stage2 (opt2StageWeight (opt2StageStage1 I))

theorem isStage1Stable_opt2StageStage1 {m n : ℕ} (I : TwoStageArrivalInstance m n) :
    I.IsStage1Stable (opt2StageStage1 I) :=
  I.isStage1Stable_stage1MenOptimal

theorem isStage2Stable_opt2StageStage2 {m n : ℕ} (I : TwoStageArrivalInstance m n) :
    I.IsStage2Stable (opt2StageStage2 I) :=
  (I.isStage2Stable_iff _).2 (isStable_maxWeightStableMatching I.stage2 _)

/-- Causality of Stage 1: `opt2StageStage1` depends only on the active set `W₁` and the relative
preferences among `U × W₁`, never on `W₂ \ W₁` or any preferences involving future women. -/
theorem opt2StageStage1_causal {m n : ℕ} (I J : TwoStageArrivalInstance m n)
    (hW : I.W₁ = J.W₁)
    (hU : ∀ u : Fin m, ∀ w₁ ∈ I.W₁, ∀ w₂ ∈ I.W₁,
      I.prefs.menRank u w₁ < I.prefs.menRank u w₂ ↔ J.prefs.menRank u w₁ < J.prefs.menRank u w₂)
    (hWpref : ∀ w ∈ I.W₁, ∀ u₁ u₂ : Fin m,
      I.prefs.womenRank w u₁ < I.prefs.womenRank w u₂ ↔
        J.prefs.womenRank w u₁ < J.prefs.womenRank w u₂) :
    opt2StageStage1 I = opt2StageStage1 J :=
  TwoStageArrivalInstance.stage1MenOptimal_congr
    (TwoStageArrivalInstance.stage1_eq_of_order_eq hW hU hWpref)

/-- **Theorem 1 (`main.tex:284-296`)**: `Opt-2-Stage` outputs an optimal solution `(M*₁, M*₂)` to
`2-A-SMP`, minimizing `|M₁ \ M₂|` over all pairs of stable matchings `(M₁, M₂) ∈ Δ₁ × Δ₂`. -/
theorem opt2Stage_isOptimal {m n : ℕ} (I : TwoStageArrivalInstance m n)
    {M₁ M₂ : PartialMatching m n} (hM₁ : I.IsStage1Stable M₁) (hM₂ : I.IsStage2Stable M₂) :
    divorceCount (opt2StageStage1 I) (opt2StageStage2 I) ≤ divorceCount M₁ M₂ := by
  have hdom : MenDominates I.stage1 (opt2StageStage1 I) M₁ :=
    I.menDominates_stage1MenOptimal hM₁
  obtain ⟨M'₂, hM'₂_st, hM'₂_div⟩ :=
    dominance_property I hM₁ hM₂ (isStage1Stable_opt2StageStage1 I) hdom
  have hw_le : matchingWeight (opt2StageWeight (opt2StageStage1 I)) M'₂ ≤
      matchingWeight (opt2StageWeight (opt2StageStage1 I)) (opt2StageStage2 I) :=
    matchingWeight_le_maxWeightStableMatching I.stage2
      I.prefs.nodup_toIncomplete_propPref I.prefs.nodup_toIncomplete_recvPref
      (opt2StageWeight (opt2StageStage1 I)) ((I.isStage2Stable_iff M'₂).1 hM'₂_st)
  rw [matchingWeight_opt2StageWeight, matchingWeight_opt2StageWeight] at hw_le
  have hshared : (sharedPairs (opt2StageStage1 I) M'₂).card ≤
      (sharedPairs (opt2StageStage1 I) (opt2StageStage2 I)).card :=
    Int.ofNat_le.1 hw_le
  have hopt : divorceCount (opt2StageStage1 I) (opt2StageStage2 I) ≤
      divorceCount (opt2StageStage1 I) M'₂ :=
    divorceCount_le_iff_card_sharedPairs_ge.2 hshared
  exact hopt.trans hM'₂_div

/-! ### Type-enforced online algorithm model for `2-A-SMP` -/

/-- A deterministic online algorithm for `2-A-SMP` (`main.tex:230-241`).
Causality is enforced structurally by the type signature: `stage1` receives *only* the standalone
stage-1 instance `CompleteInstance m n₁` and has no access to arriving women `n₁, …, n₂ - 1` or
their preferences. -/
structure OnlineTwoStageArrivalAlg where
  /-- Stage-1 decision given only the `(m, n₁)` instance. -/
  stage1 : ∀ {m n₁ : ℕ}, CompleteInstance m n₁ → PartialMatching m n₁
  /-- Stage-2 decision given the full `(m, n₂)` instance (`n₁ ≤ n₂`). -/
  stage2 : ∀ {m n₁ n₂ : ℕ}, n₁ ≤ n₂ → CompleteInstance m n₂ → PartialMatching m n₂
  /-- Stage-1 output is always stable for `I₁`. -/
  stage1_stable : ∀ {m n₁ : ℕ} (I₁ : CompleteInstance m n₁), I₁.IsStable (stage1 I₁)
  /-- Stage-2 output is always stable for `I₂`. -/
  stage2_stable : ∀ {m n₁ n₂ : ℕ} (h : n₁ ≤ n₂) (I₂ : CompleteInstance m n₂),
    I₂.IsStable (stage2 h I₂)

namespace OnlineTwoStageArrivalAlg

/-- Divorce count incurred by an online algorithm `alg` on `(I₂.restrictWomen h, I₂)`. -/
@[expose] def divorceCountOn (alg : OnlineTwoStageArrivalAlg) {m n₁ n₂ : ℕ}
    (h : n₁ ≤ n₂) (I₂ : CompleteInstance m n₂) : ℕ :=
  divorceCount (castWomen h (alg.stage1 (I₂.restrictWomen h))) (alg.stage2 h I₂)

end OnlineTwoStageArrivalAlg

/-- `Opt-2-Stage` packaged as a type-enforced `OnlineTwoStageArrivalAlg` (`main.tex:278-282`). -/
def opt2StageOnlineAlg : OnlineTwoStageArrivalAlg where
  stage1 I₁ := I₁.menOptimal
  stage2 h I₂ :=
    maxWeightStableMatching I₂.toIncomplete
      (opt2StageWeight (castWomen h (I₂.restrictWomen h).menOptimal))
  stage1_stable I₁ := I₁.isStable_menOptimal
  stage2_stable _ I₂ := (I₂.isStable_iff_toIncomplete _).2 (isStable_maxWeightStableMatching _ _)

/-- On prefix-arrival instances, `opt2StageOnlineAlg` produces the exact same matchings as
`opt2StageStage1` and `opt2StageStage2`. -/
theorem opt2StageOnlineAlg_eq_opt2Stage {m n₁ n₂ : ℕ} (h : n₁ ≤ n₂)
    (I₂ : CompleteInstance m n₂) :
    let I : TwoStageArrivalInstance m n₂ := ⟨I₂, prefixWomen h⟩
    castWomen h (opt2StageOnlineAlg.stage1 (I₂.restrictWomen h)) = opt2StageStage1 I ∧
    opt2StageOnlineAlg.stage2 h I₂ = opt2StageStage2 I := by
  intro I
  have h1 : castWomen h (opt2StageOnlineAlg.stage1 (I₂.restrictWomen h)) = opt2StageStage1 I :=
    TwoStageArrivalInstance.castWomen_menOptimal_restrictWomen_eq_stage1MenOptimal h I₂
  refine ⟨h1, ?_⟩
  simp only [opt2StageOnlineAlg, opt2StageStage2, I, TwoStageArrivalInstance.stage2_mk]
  rw [← h1]
  rfl

/-- **Theorem 1 (type-enforced online form, `main.tex:284-296`)**: for every prefix-arrival
instance `(I₂.restrictWomen h, I₂)` and every pair of stable matchings `(M₁, M₂)`,
`opt2StageOnlineAlg` incurs at most `divorceCount (castWomen h M₁) M₂` divorces. -/
theorem opt2StageOnlineAlg_isOptimal {m n₁ n₂ : ℕ} (h : n₁ ≤ n₂)
    (I₂ : CompleteInstance m n₂) {M₁ : PartialMatching m n₁} {M₂ : PartialMatching m n₂}
    (hM₁ : (I₂.restrictWomen h).IsStable M₁) (hM₂ : I₂.IsStable M₂) :
    opt2StageOnlineAlg.divorceCountOn h I₂ ≤ divorceCount (castWomen h M₁) M₂ := by
  let I : TwoStageArrivalInstance m n₂ := ⟨I₂, prefixWomen h⟩
  have ⟨h1, h2⟩ := opt2StageOnlineAlg_eq_opt2Stage h I₂
  rw [OnlineTwoStageArrivalAlg.divorceCountOn, h1, h2]
  exact opt2Stage_isOptimal I ((isStable_restrictWomen_iff I₂ h M₁).1 hM₁) hM₂

/-! ### Explicit polynomial complexity bounds (`main.tex:285, 288`) -/

/-- Stage-1 Gale–Shapley executes at most `m * |W₁| ≤ m * n` rejections. -/
theorem opt2Stage_stage1_rejections_le {m n : ℕ} (I : TwoStageArrivalInstance m n) :
    (∑ u : Fin m, I.stage1.finalState u) ≤ m * I.W₁.card ∧ m * I.W₁.card ≤ m * n := by
  have h1 := I.stage1.sum_finalState_le
  have htot : I.stage1.totalLength ≤ m * I.W₁.card := by
    unfold IncompleteInstance.totalLength
    calc ∑ u : Fin m, (I.stage1.propPref u).length
        ≤ ∑ _u : Fin m, I.W₁.card := Finset.sum_le_sum fun u _ => by
          have hnd : (I.stage1.propPref u).Nodup :=
            I.prefs.nodup_restrict_propPref Finset.univ I.W₁ u
          have hsub : (I.stage1.propPref u).toFinset ⊆ I.W₁ := fun w hw =>
            ((I.prefs.mem_restrict_propPref_iff u w).1 (List.mem_toFinset.1 hw)).2
          rw [← List.toFinset_card_of_nodup hnd]
          exact Finset.card_le_card hsub
      _ = m * I.W₁.card := by simp
  have h2 : I.W₁.card ≤ n := by simpa using Finset.card_le_univ I.W₁
  exact ⟨h1.trans htot, Nat.mul_le_mul_left m h2⟩

/-- Stage-2 MWSM builds a Birkhoff join-irreducible poset of size at most `m * n` and runs
Edmonds–Karp for at most `(m * n + 2) ^ 3` shortest-path augmentations. -/
theorem opt2Stage_stage2_complexity_le {m n : ℕ} (I : TwoStageArrivalInstance m n) :
    (joinIrredList I.stage2).length ≤ m * n ∧
    (edmondsKarpDense (picardNetwork I.stage2
      (opt2StageWeight (opt2StageStage1 I)))).augmentations ≤ (m * n + 2) ^ 3 :=
  ⟨length_joinIrredList_le I.stage2 I.prefs.nodup_toIncomplete_propPref,
    maxWeightStableMatching_augmentations_le I.stage2 I.prefs.nodup_toIncomplete_propPref _⟩

/-! ### Concrete non-vacuity witness on a `2 × 3` instance -/

private def witnessInstance : TwoStageArrivalInstance 2 3 where
  prefs :=
    { menPref := fun u =>
        if u = 0 then Equiv.swap 1 2
        else Equiv.swap 0 1 |>.trans (Equiv.swap 0 2)
      womenPref := fun w =>
        if w = 0 then Equiv.swap 0 1
        else if w = 1 then 1
        else 1 }
  W₁ := {0, 1}

/-- Concrete `2 × 3` non-vacuity witness for Theorem 1 (`opt2Stage_isOptimal`):
stage 1 admits two distinct stable matchings (`M_menOpt` and `M_womenOpt`), stage 2 has a unique
stable matching equal to `M_menOpt`, and `Opt-2-Stage` incurs `0` divorces while starting from
`M_womenOpt` incurs `2` divorces. -/
theorem opt2Stage_nonvacuity_witness :
    ∃ (I : TwoStageArrivalInstance 2 3) (M₁ M'₁ M₂ : PartialMatching 2 3),
      I.IsStage1Stable M₁ ∧ I.IsStage1Stable M'₁ ∧ M₁ ≠ M'₁ ∧ I.IsStage2Stable M₂ ∧
      divorceCount (opt2StageStage1 I) (opt2StageStage2 I) = 0 ∧
      divorceCount M₁ M₂ = 2 := by
  let M_men : PartialMatching 2 3 :=
    PartialMatching.ofInjOn (fun u => if u = 0 then some 0 else some 1)
      (fun u v w hu hv => by
        by_cases hu0 : u = 0 <;> by_cases hv0 : v = 0
        · exact hu0.trans hv0.symm
        · simp [hu0, hv0] at hu hv; exact absurd (hu.trans hv.symm) (by decide)
        · simp [hu0, hv0] at hu hv; exact absurd (hu.trans hv.symm) (by decide)
        · have hu1 : u.val = 1 := by
            have := u.isLt; have : u.val ≠ 0 := fun h => hu0 (Fin.ext h); omega
          have hv1 : v.val = 1 := by
            have := v.isLt; have : v.val ≠ 0 := fun h => hv0 (Fin.ext h); omega
          exact Fin.ext (hu1.trans hv1.symm))
  let M_wom : PartialMatching 2 3 :=
    PartialMatching.ofInjOn (fun u => if u = 0 then some 1 else some 0)
      (fun u v w hu hv => by
        by_cases hu0 : u = 0 <;> by_cases hv0 : v = 0
        · exact hu0.trans hv0.symm
        · simp [hu0, hv0] at hu hv; exact absurd (hu.trans hv.symm) (by decide)
        · simp [hu0, hv0] at hu hv; exact absurd (hu.trans hv.symm) (by decide)
        · have hu1 : u.val = 1 := by
            have := u.isLt; have : u.val ≠ 0 := fun h => hu0 (Fin.ext h); omega
          have hv1 : v.val = 1 := by
            have := v.isLt; have : v.val ≠ 0 := fun h => hv0 (Fin.ext h); omega
          exact Fin.ext (hu1.trans hv1.symm))
  have hmen_s1 : witnessInstance.IsStage1Stable M_men := by
    rw [TwoStageArrivalInstance.isStage1Stable_iff]; decide
  have hwom_s1 : witnessInstance.IsStage1Stable M_wom := by
    rw [TwoStageArrivalInstance.isStage1Stable_iff]; decide
  have hmen_s2 : witnessInstance.IsStage2Stable M_men := by
    rw [TwoStageArrivalInstance.isStage2Stable_iff]; decide
  have hne : M_wom ≠ M_men := by
    intro h
    have := congrFun (congrArg DFunLike.coe h) 0
    simp [M_wom, M_men] at this
  have hdiv_wom : divorceCount M_wom M_men = 2 := by decide
  have hdiv_opt : divorceCount (opt2StageStage1 witnessInstance)
      (opt2StageStage2 witnessInstance) = 0 := by
    have hle := opt2Stage_isOptimal witnessInstance hmen_s1 hmen_s2
    have hzero : divorceCount M_men M_men = 0 := by decide
    omega
  exact ⟨witnessInstance, M_wom, M_men, M_men, hwom_s1, hmen_s1, hne, hmen_s2, hdiv_opt, hdiv_wom⟩

end Papers.arxiv_2207_02057
