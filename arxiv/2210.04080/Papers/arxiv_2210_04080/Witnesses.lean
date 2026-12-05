module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared Coleman, Evangelos Kranakis, Danny
   Krizanc, Oscar Morales-Ponce, "Delivery to Safety with Two Cooperating Robots",
   arXiv:2210.04080, https://arxiv.org/abs/2210.04080. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_04080.Offline
public import Papers.arxiv_2210_04080.OneAxis
public import Papers.arxiv_2210_04080.NoAxisVisible
public import Papers.arxiv_2210_04080.Lemma41Refute
public import Papers.arxiv_2210_04080.NoAxisVisibleRefute
public import Papers.arxiv_2210_04080.NoAxisDiscoverable
public import Papers.arxiv_2210_04080.NoAxisInvisible
public import Papers.arxiv_2210_04080.NoAxisInvisibleRefute

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Joint Non-Vacuity Witnesses

This module proves unconditional, non-degenerate, intended-domain joint-hypothesis witnesses for
every custom structure and headline theorem in the `arXiv:2210.04080` formalization:

- `Instance` and `DeliverySchedule` on a genuine 2D non-collinear configuration with distinct
  positive speeds (`v₁ = 1 < v₂ = 3`), nonzero initial distances (`d₁ = 1`, `d₂ = 3`), and critical
  distance `D = 2`.
- `OneAxisAlg`, `NoAxisVisibleAlg`, `NoAxisDiscoverableAlg`, `NoAxisInvisibleAlg` (both on
  `1 ≤ I.radius` and on `I.pos₁ = I.source ∨ I.pos₂ = I.source`), and `ZigZagStrategy`.
- Joint satisfiability of all hypotheses of `lemma_start`, `theorem_offline`,
  `theorem_oneaxis_lower`, `theorem_oneaxis_upper`, `lemma_vb_upper`, `theorem_discoverable_upper`,
  `theorem_zigzag_upper`, `theorem_zigzag_lower`, and the three Case-2 refutations.

## Main definitions

- `witnessInstance`: concrete non-collinear `Instance` (`D = 2`, `p₁ = eastVec`,
  `p₂ = 3 • northVec`, `v₁ = 1`, `v₂ = 3`).
- `witnessZigZagStrategy`: doubling `ZigZagStrategy` (`turn k = 2 ^ k`).

## Main results

- `witness_offline_joint`, `witness_oneaxis_joint`, `witness_visible_joint`,
  `witness_discoverable_joint`, `witness_invisible_joint`, `witness_zigzag_lower_joint`,
  `witness_lemma_start_joint`: unconditional joint-hypothesis inhabitation theorems.
-/

public section

namespace Papers.arxiv_2210_04080

/-- Concrete non-collinear Bomb Squad instance with `S = 0`, `D = 2`, `p₁ = eastVec`,
`p₂ = 3 • northVec`, `v₁ = 1`, `v₂ = 3`. -/
public noncomputable def witnessInstance : Instance where
  source := 0
  radius := 2
  radius_pos := by norm_num
  pos₁ := eastVec
  pos₂ := (3 : ℝ) • northVec
  speed₁ := 1
  speed₂ := 3
  speed₁_pos := zero_lt_one
  speed₂_pos := by norm_num

/-- Concrete doubling `ZigZagStrategy` (`turn k = 2 ^ k`) inhabiting `ZigZagStrategy`. -/
public noncomputable def witnessZigZagStrategy : ZigZagStrategy where
  turn := fun k ↦ (2 : ℝ) ^ k
  turn_pos := fun k ↦ pow_pos two_pos k
  strictMono := strictMono_nat_of_lt_succ fun k ↦ by
    rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
  unbounded := fun M ↦ by
    obtain ⟨k, hk⟩ := exists_nat_gt M
    refine ⟨k, lt_of_lt_of_le hk ?_⟩
    have hnat : (k : ℕ) ≤ 2 ^ k := Nat.le_of_lt Nat.lt_two_pow_self
    exact_mod_cast hnat

/-- Joint non-vacuity witness for `Instance`, `DeliverySchedule`, and Theorem 2.1
(`theorem_offline`). -/
public theorem witness_offline_joint :
    ∃ (I : Instance) (S : DeliverySchedule I),
      I.pos₁ ≠ I.source ∧ I.pos₂ ≠ I.source ∧ I.speed₁ < I.speed₂ ∧
      0 < S.time ∧ S.time = offlineOptTime I := by
  refine ⟨witnessInstance, offlineAlgSchedule witnessInstance, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have := congrArg norm h
    simp [witnessInstance, norm_eastVec] at this
  · intro h
    have := congrArg norm h
    simp [witnessInstance, norm_smul, norm_northVec] at this
  · dsimp only [witnessInstance]; norm_num
  · rw [theorem_offline_upper]
    exact offlineOptTime_pos witnessInstance
  · exact theorem_offline_upper witnessInstance

/-- Joint non-vacuity witness for `OneAxisAlg`, Theorem 3.1 (`theorem_oneaxis_lower`), and
Theorem 3.2 (`theorem_oneaxis_upper`). -/
public theorem witness_oneaxis_joint :
    ∃ (A : OneAxisAlg) (c : ℝ),
      A.HasCompetitiveRatio c ∧ (148102 / 100000 : ℝ) ≤ c ∧ c = (5 + 4 * Real.sqrt 2) / 7 :=
  ⟨oneAxisAlg, (5 + 4 * Real.sqrt 2) / 7, theorem_oneaxis_upper,
    theorem_oneaxis_lower oneAxisAlg _ theorem_oneaxis_upper, rfl⟩

/-- Joint non-vacuity witness for `NoAxisVisibleAlg`, Algorithm 3 (`visibleBoundaryAlg`),
`circleRendezvousAlg`, and `spiralVisibleBoundaryAlg`. -/
public theorem witness_visible_joint :
    ∃ (A₁ A₂ A₃ : NoAxisVisibleAlg),
      A₁.HasCompetitiveRatio (1 + Real.sqrt 2) ∧
      A₂.HasCompetitiveRatio ((5 / 4) * (1 + Real.sqrt 2)) ∧
      A₃.HasCompetitiveRatio (2412 / 1000 : ℝ) :=
  ⟨visibleBoundaryAlg, circleRendezvousAlg, spiralVisibleBoundaryAlg,
    lemma_vb_upper, circleRendezvousAlg_competitive, spiralVisibleBoundaryAlg_competitive⟩

/-- Joint non-vacuity witness for `NoAxisDiscoverableAlg`, Algorithm 4
(`discoverableBoundaryAlg`), and Theorem 4.3 (`theorem_discoverable_upper`). -/
public theorem witness_discoverable_joint :
    ∃ A : NoAxisDiscoverableAlg, A.HasCompetitiveRatio (15 / 4) :=
  ⟨discoverableBoundaryAlg, theorem_discoverable_upper⟩

/-- Joint non-vacuity witness for `NoAxisInvisibleAlg`, Algorithm 5 (`invisibleBoundaryAlg`,
Theorem 4.4), and `discretizedSpiralInvisibleAlg` (refuting Lemma 4.4). -/
public theorem witness_invisible_joint :
    (∃ A : NoAxisInvisibleAlg (fun I ↦ 1 ≤ I.radius),
      A.HasCompetitiveRatio ((7 + Real.sqrt 17) / 2) ∧
      1 ≤ witnessInstance.radius) ∧
    (∃ A : NoAxisInvisibleAlg (fun I ↦ I.pos₁ = I.source ∨ I.pos₂ = I.source),
      A.HasCompetitiveRatio 32) :=
  ⟨⟨invisibleBoundaryAlg, theorem_zigzag_upper, by dsimp only [witnessInstance]; norm_num⟩,
    ⟨discretizedSpiralInvisibleAlg, discretizedSpiralInvisibleAlg_competitive⟩⟩

/-- Joint non-vacuity witness for Algorithm 6 (`ZigZagStrategy`) and Theorem 4.5
(`theorem_zigzag_lower`): `witnessZigZagStrategy` has strictly increasing unbounded turning
points and strictly positive delivery time on `witnessInstance`. -/
public theorem witness_zigzag_lower_joint :
    ∃ X : ZigZagStrategy,
      X.turn 0 = 1 ∧ X.turn 1 = 2 ∧
      ∀ c : ℝ, X.HasCompetitiveRatio c → 2 + Real.sqrt 5 ≤ c :=
  ⟨witnessZigZagStrategy, by simp [witnessZigZagStrategy], by simp [witnessZigZagStrategy],
    fun c hc ↦ theorem_zigzag_lower witnessZigZagStrategy c hc⟩

/-- Joint non-vacuity witness for Lemma 1.1 (`lemma_start`): all hypotheses of `lemma_start` are
simultaneously satisfied by `cost := offlineOptTime`, `c := 2`, and `witnessInstance` (where
`d₁ / v₁ = 1 ≤ 1 = d₂ / v₂`, `v₁ = 1 < 3 = v₂`, and `d₁ = 1 > 0`). -/
public theorem witness_lemma_start_joint :
    ∃ (cost : Instance → ℝ) (c : ℝ) (I : Instance),
      1 ≤ c ∧
      (∀ J : Instance, J.speed₁ ≤ J.speed₂ → J.pos₁ = J.source →
        cost J ≤ c * offlineOptTime J) ∧
      I.speed₁ ≤ I.speed₂ ∧ I.dist₁ / I.speed₁ ≤ I.dist₂ / I.speed₂ ∧
      0 < I.dist₁ ∧
      cost I ≤ I.dist₁ / I.speed₁ + cost (shiftedInstance I) ∧
      cost I ≤ c * offlineOptTime I := by
  have h12 : witnessInstance.speed₁ ≤ witnessInstance.speed₂ := by
    dsimp only [witnessInstance]; norm_num
  have hd₁ : witnessInstance.dist₁ = 1 := by
    simp [witnessInstance, Instance.dist₁_eq_dist, norm_eastVec]
  have hd₂ : witnessInstance.dist₂ = 3 := by
    simp [witnessInstance, Instance.dist₂_eq_dist, norm_smul, norm_northVec]
  have harr : witnessInstance.dist₁ / witnessInstance.speed₁ ≤
      witnessInstance.dist₂ / witnessInstance.speed₂ := by
    rw [hd₁, hd₂]; dsimp only [witnessInstance]; norm_num
  have hsh : offlineOptTime witnessInstance =
      witnessInstance.dist₁ / witnessInstance.speed₁ +
      offlineOptTime (shiftedInstance witnessInstance) :=
    offlineOptTime_shift witnessInstance h12 harr
  have hzero : ∀ J : Instance, J.speed₁ ≤ J.speed₂ → J.pos₁ = J.source →
      offlineOptTime J ≤ (2 : ℝ) * offlineOptTime J := fun J _ _ ↦ by
    linarith [offlineOptTime_pos J]
  refine ⟨offlineOptTime, 2, witnessInstance, by norm_num, hzero, h12, harr,
    by rw [hd₁]; exact zero_lt_one, hsh.le,
    lemma_start (by norm_num) hzero witnessInstance h12 harr hsh.le⟩

end Papers.arxiv_2210_04080
end
