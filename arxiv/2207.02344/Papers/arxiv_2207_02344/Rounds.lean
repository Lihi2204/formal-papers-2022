module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ron Kupfer, Noam Nisan, "Finding a Hidden
   Edge", arXiv:2207.02344, https://arxiv.org/abs/2207.02344. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Sym.Sym2
public import Papers.arxiv_2207_02344.Combinators
public import Papers.arxiv_2207_02344.Defs
public import Papers.arxiv_2207_02344.GeneralUpper
public import Papers.arxiv_2207_02344.RoundsLowerBound
public import Papers.arxiv_2207_02344.SpecialFamiliesDet

import CslibFrontier.Probability.PMF.Event
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Sym
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finding a Hidden Edge: `r`-Round Upper Bounds & Theorem 3 (Section 6)

Formalization of the deterministic and randomized `r`-round adaptive upper bounds and
**Theorem 3** (`\label{thm:rounds}`, `main.tex:194-196` & `677-706`) of Ron Kupfer and Noam Nisan,
*"Finding a Hidden Edge"* (`arXiv:2207.02344`).

## Main definitions

* `detRoundsAlg`: deterministic `r`-round partition-graph algorithm (`≤ 15 r n^(2/r)` queries).
* `randRoundsAlg`: randomized `r`-round partition-graph algorithm
  (`≤ 30000 c r n^(1/r) (log₂ n)³` queries, failure probability `≤ n^(-c)`).

## Main results

* `lemma_det_rounds_upper`: deterministic `r`-round upper bound `≤ 15 r n^(2/r)`.
* `lemma_rand_rounds_upper`: randomized `r`-round upper bound
  `≤ 30000 c r n^(1/r) (log₂ n)³` with failure probability `≤ n^(-c)`.
* `theorem_rounds`: **Theorem 3** (`\label{thm:rounds}`, `main.tex:194-196`).
-/

public section

namespace Papers.arxiv_2207_02344

open scoped ENNReal NNReal

section RoundsDetUpper

/-- Helper: `⌊x⌋ ≥ x / 2` for every real `x ≥ 1`. -/
private lemma nat_floor_ge_half {x : ℝ} (hx : 1 ≤ x) : x / 2 ≤ (Nat.floor x : ℝ) := by
  by_cases hx2 : x < 2
  · have hfl : 1 ≤ Nat.floor x := Nat.le_floor (by simpa using hx)
    have hflR : (1 : ℝ) ≤ (Nat.floor x : ℝ) := by exact_mod_cast hfl
    linarith
  · have hlt := Nat.sub_one_lt_floor x
    linarith

/-- Helper: `2^(r + 1) < m` with `r ≥ 2` gives `t = ⌊(1/2) m^(1 - 1/r)⌋ ≥ 1`,
`2 t ≤ m^(1 - 1/r)`, and `k = ⌈m / t⌉` satisfying `2 ≤ k`, `k ≤ m`, and
`(k : ℝ) ≤ 4.5 * m^(1 / r)`. -/
private lemma round_partition_params {r m : ℕ} (hr : 2 ≤ r) (hm : 2 ^ (r + 1) < m) :
    let t := Nat.floor ((1 : ℝ) / 2 * (m : ℝ) ^ (1 - (1 : ℝ) / (r : ℝ)))
    let k := (m + t - 1) / t
    1 ≤ t ∧ 2 ≤ k ∧ k ≤ m ∧ m ≤ k * t ∧
    ((2 * t : ℕ) : ℝ) ≤ (m : ℝ) ^ (1 - (1 : ℝ) / (r : ℝ)) ∧
    2 * t < m ∧
    (k : ℝ) ≤ 4.5 * (m : ℝ) ^ ((1 : ℝ) / (r : ℝ)) := by
  intro t k
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : 4 < m := lt_of_le_of_lt (by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)) hm
    positivity
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hm_gt : (2 : ℝ) ^ (r + 1) < (m : ℝ) := by exact_mod_cast hm
  have hmr_gt2 : (2 : ℝ) < (m : ℝ) ^ ((1 : ℝ) / (r : ℝ)) := by
    calc (2 : ℝ) = ((2 : ℝ) ^ r) ^ ((1 : ℝ) / (r : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
            mul_one_div_cancel hr_pos.ne', Real.rpow_one]
      _ < ((2 : ℝ) ^ (r + 1)) ^ ((1 : ℝ) / (r : ℝ)) := by
          apply Real.rpow_lt_rpow (by positivity) _ (by positivity)
          exact pow_lt_pow_right₀ (by norm_num) (by omega)
      _ < (m : ℝ) ^ ((1 : ℝ) / (r : ℝ)) :=
          Real.rpow_lt_rpow (by positivity) hm_gt (by positivity)
  have hx_ge1 : (1 : ℝ) ≤ (1 : ℝ) / 2 * (m : ℝ) ^ (1 - (1 : ℝ) / (r : ℝ)) := by
    have hsplit : (m : ℝ) ^ (1 - (1 : ℝ) / (r : ℝ)) =
        (m : ℝ) / (m : ℝ) ^ ((1 : ℝ) / (r : ℝ)) := by
      rw [Real.rpow_sub hm_pos, Real.rpow_one]
    have hexp_ge : (1 : ℝ) / 2 ≤ 1 - (1 : ℝ) / (r : ℝ) := by
      have : (1 : ℝ) / (r : ℝ) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hr)
      linarith
    have hm_ge8 : (8 : ℝ) ≤ (m : ℝ) := by
      have : 8 ≤ 2 ^ (r + 1) := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast (show 8 ≤ m by omega)
    have hpow : (2 : ℝ) ≤ (m : ℝ) ^ (1 - (1 : ℝ) / (r : ℝ)) := by
      calc (2 : ℝ) = (4 : ℝ) ^ ((1 : ℝ) / 2) := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
              ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (m : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
        _ ≤ (m : ℝ) ^ (1 - (1 : ℝ) / (r : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_ge
    linarith
  have ht_ge1 : 1 ≤ t := Nat.le_floor (by simpa using hx_ge1)
  have h2t_le : ((2 * t : ℕ) : ℝ) ≤ (m : ℝ) ^ (1 - (1 : ℝ) / (r : ℝ)) := by
    have hfl : (t : ℝ) ≤ (1 : ℝ) / 2 * (m : ℝ) ^ (1 - (1 : ℝ) / (r : ℝ)) :=
      Nat.floor_le (by positivity)
    push_cast; linarith
  have h2t_lt_m : 2 * t < m := by
    have hltR : ((2 * t : ℕ) : ℝ) < (m : ℝ) := by
      have hsplit : (m : ℝ) ^ (1 - (1 : ℝ) / (r : ℝ)) =
          (m : ℝ) / (m : ℝ) ^ ((1 : ℝ) / (r : ℝ)) := by
        rw [Real.rpow_sub hm_pos, Real.rpow_one]
      have hlt : (m : ℝ) / (m : ℝ) ^ ((1 : ℝ) / (r : ℝ)) < (m : ℝ) := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith
      linarith
    exact_mod_cast hltR
  have hcov : m ≤ k * t := by
    have hdiv : t * k + (m + t - 1) % t = m + t - 1 := Nat.div_add_mod (m + t - 1) t
    have hmod := Nat.mod_lt (m + t - 1) (by omega : 0 < t)
    have hcomm : k * t = t * k := mul_comm k t
    omega
  have hk_ge2 : 2 ≤ k := by
    by_contra hlt
    have hk_le1 : k ≤ 1 := by omega
    have : m ≤ 1 * t := hcov.trans (Nat.mul_le_mul_right t hk_le1)
    omega
  have hk_le_m : k ≤ m := by
    have h1 : k * t ≤ m + t - 1 := by
      rw [mul_comm]; exact Nat.mul_div_le (m + t - 1) t
    by_contra hlt
    push Not at hlt
    have h2 : (m + 1) * t ≤ k * t := Nat.mul_le_mul_right t hlt
    have h3 : m * 1 ≤ m * t := Nat.mul_le_mul_left m ht_ge1
    have h4 : m * t + t = (m + 1) * t := by ring
    omega
  have hk_bound : (k : ℝ) ≤ 4.5 * (m : ℝ) ^ ((1 : ℝ) / (r : ℝ)) := by
    have ht_half : (1 : ℝ) / 4 * (m : ℝ) ^ (1 - (1 : ℝ) / (r : ℝ)) ≤ (t : ℝ) := by
      have := nat_floor_ge_half hx_ge1
      linarith
    have hk_nat : k * t ≤ m + t := by
      have h1 : k * t ≤ m + t - 1 := by rw [mul_comm]; exact Nat.mul_div_le (m + t - 1) t
      omega
    have hk_R : (k : ℝ) ≤ (m : ℝ) / (t : ℝ) + 1 := by
      rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity : (0 : ℝ) < (t : ℝ))]
      have : (k : ℝ) * (t : ℝ) ≤ (m : ℝ) + (t : ℝ) := by exact_mod_cast hk_nat
      linarith
    have hmt : (m : ℝ) / (t : ℝ) ≤ 4 * (m : ℝ) ^ ((1 : ℝ) / (r : ℝ)) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (t : ℝ))]
      have hmul : (m : ℝ) ^ ((1 : ℝ) / (r : ℝ)) * (m : ℝ) ^ (1 - (1 : ℝ) / (r : ℝ)) = (m : ℝ) := by
        rw [← Real.rpow_add hm_pos, add_sub_cancel, Real.rpow_one]
      have h1 := mul_le_mul_of_nonneg_left ht_half
        (show (0 : ℝ) ≤ 4 * (m : ℝ) ^ ((1 : ℝ) / (r : ℝ)) by positivity)
      linarith
    linarith
  exact ⟨ht_ge1, hk_ge2, hk_le_m, hcov, h2t_le, h2t_lt_m, hk_bound⟩

/-- Deterministic `r`-round adaptive algorithm on subset `S` (`main.tex:679-689`):
uses binary search when `|S| ≤ 2^(r + 1)` and recursive `k`-way partition-graph reduction
otherwise. -/
noncomputable def detRoundsAlgOn {V : Type*} [DecidableEq V] :
    ∀ (r : ℕ) (_S : Finset V), DetAdaptiveAlg V (Option (Sym2 V)) r
  | 0, _ => .done none
  | 1, S => detPairsOn S
  | r + 2, S =>
    if S.card ≤ 1 then
      (DetAdaptiveAlg.done none).castRoundsLe (Nat.zero_le (r + 2))
    else if S.card ≤ 2 ^ (r + 3) then
      detBinarySearchAlgOn (r + 2) S
    else
      let m := S.card
      let t := max 1 (Nat.floor ((1 : ℝ) / 2 * (m : ℝ) ^ (1 - (1 : ℝ) / ((r + 2 : ℕ) : ℝ))))
      let k := (m + t - 1) / t
      let parts := chunkPartition S k t
      let pairs := (Finset.univ : Finset (Fin k)).powersetCard 2
      let eqv : {P : Finset (Fin k) // P ∈ pairs} ≃ Fin pairs.card :=
        (Fintype.equivFin _).trans (finCongr (Fintype.card_coe pairs))
      .round pairs.card (fun idx => (eqv.symm idx).1.biUnion parts) fun ans =>
        if h : ∃ idx : Fin pairs.card, ans idx = true then
          detRoundsAlgOn (r + 1) ((eqv.symm h.choose).1.biUnion parts)
        else
          (DetAdaptiveAlg.done none).castRoundsLe (Nat.zero_le (r + 1))

private lemma detRoundsAlgOn_spec {V : Type*} [DecidableEq V] :
    ∀ (r : ℕ) (S : Finset V), 1 ≤ r →
      ((detRoundsAlgOn r S).maxQueries : ℝ) ≤
        (if S.card ≤ 1 then 0 else 15 * (r : ℝ) * (S.card : ℝ) ^ ((2 : ℝ) / (r : ℝ))) ∧
      ∀ G : SimpleGraph V, FindsEdgeIn G S ((detRoundsAlgOn r S).eval G)
  | 0, _, hr => by omega
  | 1, S, _ => by
    have hp := detPairsOn_spec S
    refine ⟨?_, fun G => hp.2.2 G⟩
    change ((detPairsOn S).maxQueries : ℝ) ≤ _
    rw [hp.1]
    split_ifs with h1
    · have : S.card.choose 2 = 0 := by
        interval_cases h : S.card <;> norm_num [Nat.choose_two_right]
      simp [this]
    · simp only [Nat.cast_one, mul_one, div_one]
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hch : (S.card.choose 2 : ℝ) ≤ (S.card : ℝ) ^ 2 / 2 := by
        have hnat : 2 * S.card.choose 2 = S.card * (S.card - 1) := by
          rw [Nat.choose_two_right]
          exact Nat.mul_div_cancel' (Nat.even_mul_pred_self S.card).two_dvd
        have hR : (2 : ℝ) * (S.card.choose 2 : ℝ) = (S.card : ℝ) * ((S.card : ℝ) - 1) := by
          have : ((2 * S.card.choose 2 : ℕ) : ℝ) = ((S.card * (S.card - 1) : ℕ) : ℝ) := by
            exact_mod_cast hnat
          push_cast [Nat.cast_sub (show 1 ≤ S.card by omega)] at this
          linarith
        nlinarith [show (0 : ℝ) ≤ (S.card : ℝ) by positivity]
      nlinarith [sq_nonneg (S.card : ℝ)]
  | r + 2, S, _ => by
    classical
    unfold detRoundsAlgOn
    by_cases h1 : S.card ≤ 1
    · simp only [h1, ↓reduceIte, DetAdaptiveAlg.maxQueries_castRoundsLe,
        DetAdaptiveAlg.eval_castRoundsLe]
      refine ⟨by rw [DetAdaptiveAlg.maxQueries_done, Nat.cast_zero],
        fun G => ⟨fun _ h => (by cases h), ?_⟩⟩
      rintro ⟨u, hu, v, hv, huv⟩
      exact (huv.ne (Finset.card_le_one.mp h1 u hu v hv)).elim
    · simp only [h1, ↓reduceIte]
      by_cases hsmall : S.card ≤ 2 ^ (r + 3)
      · simp only [hsmall, ↓reduceIte]
        have hbs := detBinarySearchAlgOn_spec (r + 2) S
        refine ⟨?_, fun G => hbs.2.2 (by omega) hsmall G⟩
        have hle : ((detBinarySearchAlgOn (r + 2) S).maxQueries : ℝ) ≤ 6 * ((r + 2 : ℕ) : ℝ) := by
          exact_mod_cast hbs.2.1
        have hpow_ge1 : (1 : ℝ) ≤ (S.card : ℝ) ^ ((2 : ℝ) / ((r + 2 : ℕ) : ℝ)) :=
          Real.one_le_rpow (by exact_mod_cast (show 1 ≤ S.card by omega)) (by positivity)
        have hr_nn : (0 : ℝ) ≤ ((r + 2 : ℕ) : ℝ) := by positivity
        nlinarith
      · simp only [hsmall, ↓reduceIte]
        have hm_gt : 2 ^ (r + 2 + 1) < S.card := by
          simpa [Nat.add_assoc] using Nat.lt_of_not_ge hsmall
        have hparams := round_partition_params (r := r + 2) (m := S.card) (by omega) hm_gt
        set t₀ := Nat.floor ((1 : ℝ) / 2 * (S.card : ℝ) ^ (1 - (1 : ℝ) / ((r + 2 : ℕ) : ℝ)))
        have ht_eq : max 1 t₀ = t₀ := max_eq_right hparams.1
        set t := max 1 t₀
        set k := (S.card + t - 1) / t
        have hk_eq : k = (S.card + t₀ - 1) / t₀ := by dsimp only [k]; rw [ht_eq]
        set parts := chunkPartition S k t
        set pairs := (Finset.univ : Finset (Fin k)).powersetCard 2
        let eqv : {P : Finset (Fin k) // P ∈ pairs} ≃ Fin pairs.card :=
          (Fintype.equivFin _).trans (finCongr (Fintype.card_coe pairs))
        have ht_ge1 : 1 ≤ t := by omega
        have hcov : S.card ≤ k * t := by rw [hk_eq, ht_eq]; exact hparams.2.2.2.1
        have hk_ge2 : 2 ≤ k := by rw [hk_eq]; exact hparams.2.1
        have h2t_le : ((2 * t : ℕ) : ℝ) ≤ (S.card : ℝ) ^ (1 - (1 : ℝ) / ((r + 2 : ℕ) : ℝ)) := by
          rw [ht_eq]; exact hparams.2.2.2.2.1
        have hk_bound : (k : ℝ) ≤ 4.5 * (S.card : ℝ) ^ ((1 : ℝ) / ((r + 2 : ℕ) : ℝ)) := by
          rw [hk_eq]; exact hparams.2.2.2.2.2.2
        have hpart := chunkPartition_spec S ht_ge1 hcov
        refine ⟨?_, fun G => ?_⟩
        · rw [DetAdaptiveAlg.maxQueries_round]
          have hch_card : pairs.card = k.choose 2 := by
            dsimp only [pairs]; rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
          have hch_le : (pairs.card : ℝ) ≤ 15 * (S.card : ℝ) ^ ((2 : ℝ) / ((r + 2 : ℕ) : ℝ)) := by
            rw [hch_card]
            have hch_sq : (k.choose 2 : ℝ) ≤ (k : ℝ) ^ 2 / 2 := by
              have hnat : 2 * k.choose 2 = k * (k - 1) := by
                rw [Nat.choose_two_right]
                exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
              have hR : (2 : ℝ) * (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
                have : ((2 * k.choose 2 : ℕ) : ℝ) = ((k * (k - 1) : ℕ) : ℝ) := by
                  exact_mod_cast hnat
                push_cast [Nat.cast_sub (show 1 ≤ k by omega)] at this
                linarith
              nlinarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
            have hk_sq : (k : ℝ) ^ 2 ≤
                4.5 ^ 2 * (S.card : ℝ) ^ ((2 : ℝ) / ((r + 2 : ℕ) : ℝ)) := by
              calc (k : ℝ) ^ 2
                  ≤ (4.5 * (S.card : ℝ) ^ ((1 : ℝ) / ((r + 2 : ℕ) : ℝ))) ^ 2 :=
                    pow_le_pow_left₀ (by positivity) hk_bound 2
                _ = 4.5 ^ 2 * ((S.card : ℝ) ^ ((1 : ℝ) / ((r + 2 : ℕ) : ℝ))) ^ 2 := by ring
                _ = 4.5 ^ 2 * (S.card : ℝ) ^ ((2 : ℝ) / ((r + 2 : ℕ) : ℝ)) := by
                    congr 1
                    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
                    congr 1; ring
            have hm_nn : 0 ≤ (S.card : ℝ) ^ ((2 : ℝ) / ((r + 2 : ℕ) : ℝ)) := by positivity
            nlinarith
          have hsup_le : ((Finset.univ.sup fun ans : Fin pairs.card → Bool =>
              (if h : ∃ idx : Fin pairs.card, ans idx = true then
                detRoundsAlgOn (r + 1) ((eqv.symm h.choose).1.biUnion parts)
              else (DetAdaptiveAlg.done none).castRoundsLe (Nat.zero_le (r + 1))).maxQueries :
                ℕ) : ℝ) ≤
              15 * ((r + 1 : ℕ) : ℝ) * (S.card : ℝ) ^ ((2 : ℝ) / ((r + 2 : ℕ) : ℝ)) := by
            refine nat_sup_cast_le _ _ (by positivity) fun ans _ => ?_
            split_ifs with h
            · set S' := (eqv.symm h.choose).1.biUnion parts
              have hP2 : (eqv.symm h.choose).1.card = 2 :=
                (Finset.mem_powersetCard.mp (eqv.symm h.choose).2).2
              have hS'_card : S'.card ≤ 2 * t := by
                calc S'.card ≤ ∑ i ∈ (eqv.symm h.choose).1, (parts i).card :=
                      Finset.card_biUnion_le
                  _ ≤ ∑ _i ∈ (eqv.symm h.choose).1, t :=
                      Finset.sum_le_sum fun i _ => hpart.2.1 i
                  _ = 2 * t := by rw [Finset.sum_const, hP2, smul_eq_mul]
              have hih := (detRoundsAlgOn_spec (r + 1) S' (by omega)).1
              split_ifs at hih with hS'1
              · exact hih.trans (by positivity)
              · refine hih.trans ?_
                have hpow_le : (S'.card : ℝ) ^ ((2 : ℝ) / ((r + 1 : ℕ) : ℝ)) ≤
                    (S.card : ℝ) ^ ((2 : ℝ) / ((r + 2 : ℕ) : ℝ)) := by
                  calc (S'.card : ℝ) ^ ((2 : ℝ) / ((r + 1 : ℕ) : ℝ))
                      ≤ ((2 * t : ℕ) : ℝ) ^ ((2 : ℝ) / ((r + 1 : ℕ) : ℝ)) :=
                        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hS'_card)
                          (by positivity)
                    _ ≤ ((S.card : ℝ) ^ (1 - (1 : ℝ) / ((r + 2 : ℕ) : ℝ))) ^
                          ((2 : ℝ) / ((r + 1 : ℕ) : ℝ)) :=
                        Real.rpow_le_rpow (by positivity) h2t_le (by positivity)
                    _ = (S.card : ℝ) ^ ((2 : ℝ) / ((r + 2 : ℕ) : ℝ)) := by
                        rw [← Real.rpow_mul (by positivity)]
                        congr 1
                        have hr1_ne : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
                        have hr2_ne : ((r + 2 : ℕ) : ℝ) ≠ 0 := by positivity
                        push_cast at hr1_ne hr2_ne ⊢
                        field_simp [hr1_ne, hr2_ne]
                        ring
                gcongr
            · rw [DetAdaptiveAlg.maxQueries_castRoundsLe, DetAdaptiveAlg.maxQueries_done,
                Nat.cast_zero]
              positivity
          have hadd := add_le_add hch_le hsup_le
          rw [← Nat.cast_add] at hadd
          refine hadd.trans_eq ?_
          have hr_add : ((r + 2 : ℕ) : ℝ) = ((r + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
          rw [hr_add]; ring
        · -- Correctness (`FindsEdgeIn G S`)
          rw [DetAdaptiveAlg.eval_round]
          split_ifs with h
          · set S' := (eqv.symm h.choose).1.biUnion parts
            have hS'_sub : S' ⊆ S := by
              intro x hx
              rcases Finset.mem_biUnion.mp hx with ⟨i, _, hxi⟩
              exact hpart.1 i hxi
            have hih := (detRoundsAlgOn_spec (r + 1) S' (by omega)).2 G
            refine ⟨fun e he => ?_, fun _ => ?_⟩
            · rcases hih.1 e he with ⟨heG, hw⟩
              exact ⟨heG, fun w hwe => hS'_sub (hw w hwe)⟩
            · rcases (isQuery_eq_true_iff G S').mp h.choose_spec with ⟨x, hx, y, hy, hxy⟩
              exact hih.2 ⟨x, hx, y, hy, hxy⟩
          · rw [DetAdaptiveAlg.eval_castRoundsLe]
            refine ⟨fun _ he => (by cases he), ?_⟩
            rintro ⟨u, hu, v, hv, huv⟩
            obtain ⟨a, ha⟩ := hpart.2.2.1 u hu
            obtain ⟨b, hb⟩ := hpart.2.2.1 v hv
            have hex_pair : ∃ P ∈ pairs, a ∈ P ∧ b ∈ P := by
              by_cases hab : a = b
              · subst hab
                let b' : Fin k := if a.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
                have hne : a ≠ b' := by
                  intro hEq
                  have hval := congrArg Fin.val hEq
                  dsimp only [b'] at hval
                  split_ifs at hval with h0
                  · simp only at hval; omega
                  · simp only at hval; omega
                exact ⟨{a, b'},
                  Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hne⟩,
                  Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩
              · exact ⟨{a, b},
                  Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hab⟩,
                  Finset.mem_insert_self _ _,
                  Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
            rcases hex_pair with ⟨P, hP, haP, hbP⟩
            let idx : Fin pairs.card := eqv ⟨P, hP⟩
            have hq : isQuery G ((eqv.symm idx).1.biUnion parts) = true := by
              dsimp only [idx]
              rw [Equiv.symm_apply_apply, isQuery_eq_true_iff]
              exact ⟨u, Finset.mem_biUnion.mpr ⟨a, haP, ha⟩,
                v, Finset.mem_biUnion.mpr ⟨b, hbP, hb⟩, huv⟩
            exact (h ⟨idx, hq⟩).elim

/-- Deterministic `r`-round adaptive algorithm for edge finding on `V` (`main.tex:679-689`). -/
noncomputable def detRoundsAlg (V : Type*) [Fintype V] (r : ℕ) :
    DetAdaptiveAlg V (Option (Sym2 V)) r := by
  classical exact detRoundsAlgOn r (Finset.univ : Finset V)

/-- **Section 6, Deterministic `r`-Round Upper Bound** (`main.tex:679-689`):
For all `r ≥ 1` and `|V| ≥ 2`, `detRoundsAlg V r` makes at most `15 · r · |V|^(2/r)` queries and
deterministically finds an edge in every graph. -/
theorem lemma_det_rounds_upper (V : Type*) [Fintype V] {r : ℕ} (hr : 1 ≤ r)
    (hn : 2 ≤ Fintype.card V) :
    ((detRoundsAlg V r).maxQueries : ℝ) ≤
      15 * (r : ℝ) * (Fintype.card V : ℝ) ^ ((2 : ℝ) / (r : ℝ)) ∧
    DetAdaptiveFindsEdge (detRoundsAlg V r) Set.univ := by
  classical
  have hspec := detRoundsAlgOn_spec r (Finset.univ : Finset V) hr
  have hnot1 : ¬ Fintype.card V ≤ 1 := by omega
  refine ⟨?_, fun G _ => ?_⟩
  · have hq := hspec.1
    rw [Finset.card_univ] at hq
    simp only [hnot1, ↓reduceIte] at hq
    exact hq
  · have hfe := hspec.2 G
    refine ⟨fun e he => (hfe.1 e he).1, fun hne => hfe.2 ?_⟩
    rcases hne with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v => exact ⟨u, Finset.mem_univ _, v, Finset.mem_univ _, he⟩

end RoundsDetUpper

section RoundsRandUpper

/-- Independent product of finitely many `PMF`s indexed by `Fin m` (without `Finite` codomains). -/
private noncomputable def pmfPiFin {m : ℕ} {β : Type*}
    (μ : Fin m → PMF β) : PMF (Fin m → β) :=
  match m, μ with
  | 0, _ => PMF.pure Fin.elim0
  | _ + 1, μ =>
    (μ 0).bind fun x =>
      (pmfPiFin fun i => μ i.succ).map fun f => Fin.cons x f

private lemma mem_support_pmfPiFin {m : ℕ} {β : Type*}
    (μ : Fin m → PMF β) {f : Fin m → β}
    (hf : f ∈ (pmfPiFin μ).support) : ∀ i : Fin m, f i ∈ (μ i).support := by
  induction m with
  | zero => intro i; exact i.elim0
  | succ m ih =>
    unfold pmfPiFin at hf
    rw [PMF.mem_support_bind_iff] at hf
    rcases hf with ⟨x, hx, hf⟩
    rw [PMF.mem_support_map_iff] at hf
    rcases hf with ⟨g, hg, rfl⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hx
    · simpa using ih (fun k => μ k.succ) hg j

private lemma pmfPiFin_map_eval {m : ℕ} {β : Type*}
    (μ : Fin m → PMF β) (i : Fin m) :
    (pmfPiFin μ).map (fun f => f i) = μ i := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · unfold pmfPiFin
      rw [PMF.map_bind]
      have hconst : ∀ x : β,
          ((pmfPiFin fun k => μ k.succ).map fun f => (Fin.cons x f : Fin (m + 1) → β)).map
            (fun g => g 0) =
          PMF.pure x := by
        intro x
        rw [PMF.map_comp]
        have hfun : (fun g : Fin (m + 1) → β => g 0) ∘
            (fun f => (Fin.cons x f : Fin (m + 1) → β)) = Function.const _ x := by
          funext f; simp
        rw [hfun, PMF.map_const]
      simp_rw [hconst]
      exact PMF.bind_pure (μ 0)
    · unfold pmfPiFin
      rw [PMF.map_bind]
      have hstep : ∀ x : β,
          ((pmfPiFin fun k => μ k.succ).map fun f => (Fin.cons x f : Fin (m + 1) → β)).map
            (fun g => g j.succ) =
          μ j.succ := by
        intro x
        rw [PMF.map_comp]
        have hfun : (fun g : Fin (m + 1) → β => g j.succ) ∘
            (fun f => (Fin.cons x f : Fin (m + 1) → β)) =
            fun f => f j := by
          funext f; simp
        rw [hfun]
        exact ih (fun k => μ k.succ) j
      simp_rw [hstep]
      exact PMF.bind_const (μ 0) (μ j.succ)

/-- Independent product of `PMF`s indexed by a finite type `ι` (without `Finite` codomains). -/
private noncomputable def pmfPi {ι : Type*} [Fintype ι] {β : Type*}
    (μ : ι → PMF β) : PMF (ι → β) :=
  (pmfPiFin fun j => μ ((Fintype.equivFin ι).symm j)).map fun f i => f (Fintype.equivFin ι i)

private lemma mem_support_pmfPi {ι : Type*} [Fintype ι] {β : Type*}
    (μ : ι → PMF β) {f : ι → β}
    (hf : f ∈ (pmfPi μ).support) : ∀ i : ι, f i ∈ (μ i).support := by
  unfold pmfPi at hf
  rw [PMF.mem_support_map_iff] at hf
  rcases hf with ⟨g, hg, rfl⟩
  intro i
  simpa using mem_support_pmfPiFin _ hg (Fintype.equivFin ι i)

private lemma pmfPi_map_eval {ι : Type*} [Fintype ι] {β : Type*}
    (μ : ι → PMF β) (i : ι) :
    (pmfPi μ).map (fun f => f i) = μ i := by
  unfold pmfPi
  rw [PMF.map_comp]
  have hfun : ((fun f : ι → β => f i) ∘ fun (f : Fin (Fintype.card ι) → β) (j : ι) =>
      f (Fintype.equivFin ι j)) =
      fun (f : Fin (Fintype.card ι) → β) => f (Fintype.equivFin ι i) := rfl
  rw [hfun, pmfPiFin_map_eval]
  simp

/-- One-round lifted randomized general algorithm on subset `S : Finset V` with parameter `c`. -/
private noncomputable def randGeneralAlgOn1 {V : Type*} (S : Finset V) (c : ℝ) :
    RandAdaptiveAlg V (Option (Sym2 V)) 1 :=
  if hS : S.card ≤ 1 then
    PMF.pure (.round 0 Fin.elim0 fun _ => .done none)
  else
    (randGeneralAlg {v : V // v ∈ S} (by rw [Fintype.card_coe]; omega) c).map fun alg =>
      .round alg.numQueries
        (fun j => (alg.queries j).map ⟨Subtype.val, Subtype.val_injective⟩)
        (fun ans => .done ((alg.decode ans).map (Sym2.map Subtype.val)))

/-- Recursive `r`-round randomized algorithm on subset `S` with global parameters `(n₀, r₀, c)`. -/
private noncomputable def randRoundsAlgOn {V : Type*} [DecidableEq V] (n₀ r₀ : ℕ) (c : ℝ) :
    ∀ (r : ℕ) (_S : Finset V), RandAdaptiveAlg V (Option (Sym2 V)) r
  | 0, _ => PMF.pure (.done none)
  | 1, S =>
    if S.card ≤ 1 then
      PMF.pure (.round 0 Fin.elim0 fun _ => .done none)
    else
      let c_k := (c * Real.log (n₀ : ℝ) + Real.log (r₀ : ℝ)) / Real.log (S.card : ℝ)
      randGeneralAlgOn1 S c_k
  | r + 2, S =>
    if S.card ≤ 2 ^ (r + 3) then
      PMF.pure (detBinarySearchAlgOn (r + 2) S)
    else
      let m := S.card
      let t := max 1 (Nat.floor ((1 : ℝ) / 2 * (m : ℝ) ^ (1 - (1 : ℝ) / ((r + 2 : ℕ) : ℝ))))
      let k := (m + t - 1) / t
      let parts := chunkPartition S k t
      let c_k := (c * Real.log (n₀ : ℝ) + Real.log (r₀ : ℝ)) / Real.log (k : ℝ)
      if hk : 2 ≤ k then
        (randGeneralAlg (Fin k) (by simpa using hk) c_k).bind fun alg₁ =>
          (pmfPi fun p : Sym2 (Fin k) =>
            randRoundsAlgOn n₀ r₀ c (r + 1)
              (Finset.univ.filter (fun i : Fin k => i ∈ p) |>.biUnion parts)).map fun nextMap =>
            .round alg₁.numQueries
              (fun j => if 2 ≤ (alg₁.queries j).card then (alg₁.queries j).biUnion parts else ∅)
              (fun ans =>
                match alg₁.decode ans with
                | none => (DetAdaptiveAlg.done none).castRoundsLe (Nat.zero_le (r + 1))
                | some p => nextMap p)
      else
        PMF.pure (.round 0 Fin.elim0 fun _ =>
          (DetAdaptiveAlg.done none).castRoundsLe (Nat.zero_le (r + 1)))

/-- Per-round query budget helper: if `2^(r₀ + 1) < n₀`, `1 ≤ r₀`, `c ≥ 1 / ln n₀`,
`2 ≤ k ≤ n₀`, and `(k : ℝ) ≤ 4.5 * n₀^(1 / r₀)`, then
`c_k · 500 · k · (log₂ k)³ ≤ 30000 · c · n₀^(1 / r₀) · (log₂ n₀)³`. -/
private lemma per_round_rand_queries_le {n₀ r₀ k : ℕ} {c : ℝ}
    (hr₀ : 1 ≤ r₀) (hn₀ : 2 ^ (r₀ + 1) < n₀) (hc : 1 / Real.log (n₀ : ℝ) ≤ c)
    (hk2 : 2 ≤ k) (hk_le_n : k ≤ n₀)
    (hk_bound : (k : ℝ) ≤ 4.5 * (n₀ : ℝ) ^ ((1 : ℝ) / (r₀ : ℝ))) :
    let c_k := (c * Real.log (n₀ : ℝ) + Real.log (r₀ : ℝ)) / Real.log (k : ℝ)
    1 / Real.log (k : ℝ) ≤ c_k ∧
    (k : ℝ) ^ (-c_k) = (n₀ : ℝ) ^ (-c) / (r₀ : ℝ) ∧
    c_k * 500 * (k : ℝ) * (Real.logb 2 (k : ℝ)) ^ 3 ≤
      30000 * c * (n₀ : ℝ) ^ ((1 : ℝ) / (r₀ : ℝ)) * (Real.logb 2 (n₀ : ℝ)) ^ 3 := by
  intro c_k
  have hn₀_gt2 : 2 < n₀ := lt_of_le_of_lt (by
    calc 2 ≤ 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (r₀ + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)) hn₀
  have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := by positivity
  have hr₀_pos : (0 : ℝ) < (r₀ : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hln_n_pos : 0 < Real.log (n₀ : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n₀ by omega))
  have hln_k_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < k by omega))
  have hln_2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc_ln : 1 ≤ c * Real.log (n₀ : ℝ) := by
    have := (div_le_iff₀ hln_n_pos).mp hc; linarith
  have hc_pos : 0 < c := by nlinarith
  have hln_r_nn : 0 ≤ Real.log (r₀ : ℝ) := Real.log_nonneg (by exact_mod_cast hr₀)
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [c_k]
    exact div_le_div_of_nonneg_right (by linarith) hln_k_pos.le
  · rw [Real.rpow_def_of_pos hk_pos, Real.rpow_def_of_pos hn₀_pos]
    have harg : Real.log (k : ℝ) * (-c_k) = Real.log (n₀ : ℝ) * (-c) - Real.log (r₀ : ℝ) := by
      dsimp only [c_k]; field_simp [hln_k_pos.ne']; ring
    rw [harg, Real.exp_sub, Real.exp_log hr₀_pos]
  · have hlog2_k_pos : 0 < Real.logb 2 (k : ℝ) :=
      Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < k by omega))
    have hlog2_n_pos : 0 < Real.logb 2 (n₀ : ℝ) :=
      Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < n₀ by omega))
    have hlog2_n_gt : ((r₀ + 1 : ℕ) : ℝ) < Real.logb 2 (n₀ : ℝ) := by
      have h1 : (2 : ℝ) ^ (r₀ + 1) < (n₀ : ℝ) := by exact_mod_cast hn₀
      have h2 := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) h1
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h2
    have hlog2_k_le_n : Real.logb 2 (k : ℝ) ≤ Real.logb 2 (n₀ : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) hk_pos (by exact_mod_cast hk_le_n)
    have hlog2_k_le_div : Real.logb 2 (k : ℝ) ≤ 4 / (r₀ : ℝ) * Real.logb 2 (n₀ : ℝ) := by
      have hk8 : (k : ℝ) ≤ (2 : ℝ) ^ (3 : ℕ) * (n₀ : ℝ) ^ ((1 : ℝ) / (r₀ : ℝ)) := by
        linarith [show (0 : ℝ) ≤ (n₀ : ℝ) ^ ((1 : ℝ) / (r₀ : ℝ)) by positivity]
      have h1 : Real.logb 2 (k : ℝ) ≤
          Real.logb 2 ((2 : ℝ) ^ (3 : ℕ) * (n₀ : ℝ) ^ ((1 : ℝ) / (r₀ : ℝ))) :=
        Real.logb_le_logb_of_le (by norm_num) hk_pos hk8
      rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
        Real.logb_self_eq_one (by norm_num), mul_one,
        Real.logb_rpow_eq_mul_logb_of_pos hn₀_pos] at h1
      have hge1 : (1 : ℝ) ≤ (1 : ℝ) / (r₀ : ℝ) * Real.logb 2 (n₀ : ℝ) := by
        rw [one_div_mul_eq_div, one_le_div hr₀_pos]
        push_cast at hlog2_n_gt; linarith
      have h4eq : 4 / (r₀ : ℝ) * Real.logb 2 (n₀ : ℝ) =
          4 * ((1 : ℝ) / (r₀ : ℝ) * Real.logb 2 (n₀ : ℝ)) := by ring
      push_cast at h1; linarith
    have hck_cube : c_k * (Real.logb 2 (k : ℝ)) ^ 3 =
        (c * Real.logb 2 (n₀ : ℝ) + Real.logb 2 (r₀ : ℝ)) * (Real.logb 2 (k : ℝ)) ^ 2 := by
      dsimp only [c_k]
      have hln_k : Real.log (k : ℝ) = Real.log 2 * Real.logb 2 (k : ℝ) := by
        rw [Real.logb, mul_div_cancel₀ _ hln_2_pos.ne']
      have hln_n : Real.log (n₀ : ℝ) = Real.log 2 * Real.logb 2 (n₀ : ℝ) := by
        rw [Real.logb, mul_div_cancel₀ _ hln_2_pos.ne']
      have hln_r : Real.log (r₀ : ℝ) = Real.log 2 * Real.logb 2 (r₀ : ℝ) := by
        rw [Real.logb, mul_div_cancel₀ _ hln_2_pos.ne']
      rw [hln_k, hln_n, hln_r]
      field_simp [hln_2_pos.ne', hlog2_k_pos.ne']
    have hterm1 : c * Real.logb 2 (n₀ : ℝ) * (Real.logb 2 (k : ℝ)) ^ 2 ≤
        c * (Real.logb 2 (n₀ : ℝ)) ^ 3 := by
      have hsq : (Real.logb 2 (k : ℝ)) ^ 2 ≤ (Real.logb 2 (n₀ : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hlog2_k_pos.le hlog2_k_le_n 2
      have hmul := mul_le_mul_of_nonneg_left hsq (show 0 ≤ c * Real.logb 2 (n₀ : ℝ) by positivity)
      linarith
    have hlog2_r_le : Real.logb 2 (r₀ : ℝ) ≤ (r₀ : ℝ) := by
      have h1 : (r₀ : ℝ) ≤ (2 : ℝ) ^ r₀ := by exact_mod_cast Nat.lt_two_pow_self.le
      calc Real.logb 2 (r₀ : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ r₀) :=
            Real.logb_le_logb_of_le (by norm_num) hr₀_pos h1
        _ = (r₀ : ℝ) := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    have hterm2 : Real.logb 2 (r₀ : ℝ) * (Real.logb 2 (k : ℝ)) ^ 2 ≤
        12 * c * (Real.logb 2 (n₀ : ℝ)) ^ 3 := by
      have hsq : (Real.logb 2 (k : ℝ)) ^ 2 ≤
          (16 / ((r₀ : ℝ) ^ 2)) * (Real.logb 2 (n₀ : ℝ)) ^ 2 := by
        calc (Real.logb 2 (k : ℝ)) ^ 2
            ≤ (4 / (r₀ : ℝ) * Real.logb 2 (n₀ : ℝ)) ^ 2 :=
              pow_le_pow_left₀ hlog2_k_pos.le hlog2_k_le_div 2
          _ = 16 / ((r₀ : ℝ) ^ 2) * (Real.logb 2 (n₀ : ℝ)) ^ 2 := by ring
      have hr_ratio : (r₀ : ℝ) * (16 / ((r₀ : ℝ) ^ 2)) ≤ 16 := by
        have hr1 : (1 : ℝ) ≤ (r₀ : ℝ) := by exact_mod_cast hr₀
        have heq : (r₀ : ℝ) * (16 / ((r₀ : ℝ) ^ 2)) = 16 / (r₀ : ℝ) := by
          field_simp [hr₀_pos.ne']
        rw [heq, div_le_iff₀ hr₀_pos]; linarith
      have hc_logb : 1 ≤ Real.log 2 * (c * Real.logb 2 (n₀ : ℝ)) := by
        have hln_n : Real.log (n₀ : ℝ) = Real.log 2 * Real.logb 2 (n₀ : ℝ) := by
          rw [Real.logb, mul_div_cancel₀ _ hln_2_pos.ne']
        rw [hln_n] at hc_ln; linarith
      have hlog2_lt : Real.log 2 ≤ 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num) |>.le
      have h16_le : (16 : ℝ) ≤ 12 * c * Real.logb 2 (n₀ : ℝ) := by
        have hpos : 0 < c * Real.logb 2 (n₀ : ℝ) := by positivity
        nlinarith
      have hlogr_nn : 0 ≤ Real.logb 2 (r₀ : ℝ) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast hr₀)
      calc Real.logb 2 (r₀ : ℝ) * (Real.logb 2 (k : ℝ)) ^ 2
          ≤ (r₀ : ℝ) * (16 / ((r₀ : ℝ) ^ 2) * (Real.logb 2 (n₀ : ℝ)) ^ 2) :=
            mul_le_mul hlog2_r_le hsq (by positivity) hr₀_pos.le
        _ = ((r₀ : ℝ) * (16 / ((r₀ : ℝ) ^ 2))) * (Real.logb 2 (n₀ : ℝ)) ^ 2 := by ring
        _ ≤ 16 * (Real.logb 2 (n₀ : ℝ)) ^ 2 := by gcongr
        _ ≤ (12 * c * Real.logb 2 (n₀ : ℝ)) * (Real.logb 2 (n₀ : ℝ)) ^ 2 := by gcongr
        _ = 12 * c * (Real.logb 2 (n₀ : ℝ)) ^ 3 := by ring
    have hfactor : c_k * (Real.logb 2 (k : ℝ)) ^ 3 ≤ 13 * c * (Real.logb 2 (n₀ : ℝ)) ^ 3 := by
      rw [hck_cube]; linarith
    have hprod : (c_k * (Real.logb 2 (k : ℝ)) ^ 3) * (500 * (k : ℝ)) ≤
        (13 * c * (Real.logb 2 (n₀ : ℝ)) ^ 3) *
          (500 * (4.5 * (n₀ : ℝ) ^ ((1 : ℝ) / (r₀ : ℝ)))) :=
      mul_le_mul hfactor (by gcongr) (by positivity) (by positivity)
    have hnn : 0 ≤ c * (n₀ : ℝ) ^ ((1 : ℝ) / (r₀ : ℝ)) * (Real.logb 2 (n₀ : ℝ)) ^ 3 := by
      positivity
    linarith

private lemma randRoundsAlgOn_spec {V : Type*} [DecidableEq V] {n₀ r₀ : ℕ} {c : ℝ}
    (hr₀ : 1 ≤ r₀) (hn₀ : 2 ^ (r₀ + 1) < n₀) (hc : 1 / Real.log (n₀ : ℝ) ≤ c) :
    ∀ (r : ℕ) (S : Finset V), 1 ≤ r → r ≤ r₀ →
      (S.card : ℝ) ≤ (n₀ : ℝ) ^ ((r : ℝ) / (r₀ : ℝ)) →
      (∀ alg ∈ (randRoundsAlgOn n₀ r₀ c r S).support,
        (alg.maxQueries : ℝ) ≤
          30000 * c * (r : ℝ) * (n₀ : ℝ) ^ ((1 : ℝ) / (r₀ : ℝ)) *
            (Real.logb 2 (n₀ : ℝ)) ^ 3 ∧
        ∀ (G : SimpleGraph V) (e : Sym2 V),
          alg.eval G = some e → e ∈ G.edgeSet ∧ ∀ w ∈ e, w ∈ S) ∧
      ∀ G : SimpleGraph V,
        ((randRoundsAlgOn n₀ r₀ c r S).toOuterMeasure
          {alg | ¬ FindsEdgeIn G S (alg.eval G)}).toReal ≤
          (r : ℝ) * ((n₀ : ℝ) ^ (-c) / (r₀ : ℝ)) := by
  intro r
  induction r with
  | zero => intro _ hr; omega
  | succ r' ih =>
    intro S _ hr_le hS_pow
    have hn₀_gt2 : 2 < n₀ := lt_of_le_of_lt (by
      calc 2 ≤ 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (r₀ + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)) hn₀
    have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := by positivity
    have hr₀_pos : (0 : ℝ) < (r₀ : ℝ) := by positivity
    have hln_n_pos : 0 < Real.log (n₀ : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < n₀ by omega))
    have hc_ln : 1 ≤ c * Real.log (n₀ : ℝ) := by
      have := (div_le_iff₀ hln_n_pos).mp hc; linarith
    have hc_pos : 0 < c := by nlinarith
    have hlog2_n_pos : 0 < Real.logb 2 (n₀ : ℝ) :=
      Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < n₀ by omega))
    have hS_le_n₀ : S.card ≤ n₀ := by
      have h1 : (S.card : ℝ) ≤ (n₀ : ℝ) := by
        calc (S.card : ℝ) ≤ (n₀ : ℝ) ^ (((r' + 1 : ℕ) : ℝ) / (r₀ : ℝ)) := hS_pow
          _ ≤ (n₀ : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n₀ by omega))
                ((div_le_one hr₀_pos).mpr (by exact_mod_cast hr_le))
          _ = (n₀ : ℝ) := Real.rpow_one _
      exact_mod_cast h1
    cases r' with
    | zero =>
      -- `r = 1`
      dsimp only [randRoundsAlgOn]
      split_ifs with hS1
      · refine ⟨fun alg halg => ?_, fun G => ?_⟩
        · rw [PMF.mem_support_pure_iff] at halg; subst halg
          have hq0 : (DetAdaptiveAlg.round 0 Fin.elim0 fun _ =>
              DetAdaptiveAlg.done none : DetAdaptiveAlg V (Option (Sym2 V)) 1).maxQueries = 0 := by
            simp [DetAdaptiveAlg.maxQueries_round, DetAdaptiveAlg.maxQueries_done]
          refine ⟨by rw [hq0, Nat.cast_zero]; positivity,
            fun _ _ h => (by cases h)⟩
        · have h0 : (PMF.pure (DetAdaptiveAlg.round 0 Fin.elim0 fun _ =>
              DetAdaptiveAlg.done (none : Option (Sym2 V)))).toOuterMeasure
              {alg | ¬ FindsEdgeIn G S (alg.eval G)} = 0 := by
            refine le_antisymm ?_ bot_le
            calc _ ≤ (PMF.pure _).toOuterMeasure ∅ := by
                  refine toOuterMeasure_mono_on_support _ fun alg halg hnot => ?_
                  rw [PMF.mem_support_pure_iff] at halg; subst halg
                  exfalso; apply hnot
                  refine ⟨fun _ h => (by cases h), ?_⟩
                  rintro ⟨u, hu, v, hv, huv⟩
                  exact (huv.ne (Finset.card_le_one.mp hS1 u hu v hv)).elim
              _ = 0 := (PMF.pure _).toOuterMeasure.empty
          rw [h0, ENNReal.toReal_zero]; positivity
      · have hS2 : 2 ≤ S.card := by omega
        have hS2' : 2 ≤ Fintype.card {v : V // v ∈ S} := by rwa [Fintype.card_coe]
        set c_k := (c * Real.log (n₀ : ℝ) + Real.log (r₀ : ℝ)) / Real.log (S.card : ℝ)
        have hk_bound : (S.card : ℝ) ≤ 4.5 * (n₀ : ℝ) ^ ((1 : ℝ) / (r₀ : ℝ)) := by
          have h1 : (S.card : ℝ) ≤ (n₀ : ℝ) ^ ((1 : ℝ) / (r₀ : ℝ)) := by
            simpa using hS_pow
          linarith [show (0 : ℝ) ≤ (n₀ : ℝ) ^ ((1 : ℝ) / (r₀ : ℝ)) by positivity]
        have hper := per_round_rand_queries_le hr₀ hn₀ hc hS2 hS_le_n₀ hk_bound
        have hgen := lemma_rand_general_upper {v : V // v ∈ S} hS2'
          (c := c_k) (by rw [Fintype.card_coe]; exact hper.1)
        rcases hgen with ⟨hqb, hzfp, hsolve⟩
        rw [Fintype.card_coe] at hqb hsolve
        unfold randGeneralAlgOn1
        simp only [hS1, ↓reduceDIte]
        refine ⟨fun alg halg => ?_, fun G => ?_⟩
        · rw [PMF.mem_support_map_iff] at halg
          rcases halg with ⟨base, hbase, rfl⟩
          refine ⟨?_, fun G e he => ?_⟩
          · have hmax : (DetAdaptiveAlg.round base.numQueries
                (fun j => (base.queries j).map ⟨Subtype.val, Subtype.val_injective⟩)
                (fun ans => .done ((base.decode ans).map (Sym2.map Subtype.val)))).maxQueries =
                base.numQueries := by
              simp [DetAdaptiveAlg.maxQueries_round, DetAdaptiveAlg.maxQueries_done]
            rw [hmax]
            have h3 := (hqb base hbase).trans hper.2.2
            simpa using h3
          · rw [DetAdaptiveAlg.eval_round, DetAdaptiveAlg.eval_done] at he
            have hans : (fun j => isQuery G ((base.queries j).map
                ⟨Subtype.val, Subtype.val_injective⟩)) = base.answers (G.induce (S : Set V)) := by
              funext j
              apply Bool.eq_iff_iff.mpr
              simp only [DetNonAdaptiveAlg.answers_apply, isQuery_eq_true_iff, Finset.mem_map,
                Function.Embedding.coeFn_mk, SimpleGraph.induce_adj]
              constructor
              · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hab⟩; exact ⟨a, ha, b, hb, hab⟩
              · rintro ⟨a, ha, b, hb, hab⟩; exact ⟨a.1, ⟨a, ha, rfl⟩, b.1, ⟨b, hb, rfl⟩, hab⟩
            rw [hans] at he
            rcases Option.map_eq_some_iff.mp he with ⟨e₀, he₀_dec, rfl⟩
            have he₀_mem : e₀ ∈ (G.induce (S : Set V)).edgeSet :=
              hzfp base hbase (G.induce (S : Set V)) e₀ he₀_dec
            induction e₀ using Sym2.ind with
            | _ a b =>
              refine ⟨he₀_mem, fun w hw => ?_⟩
              rcases Sym2.mem_map.mp hw with ⟨z, _, rfl⟩
              exact z.2
        · -- Failure probability for `r = 1`
          rw [PMF.toOuterMeasure_map_apply]
          have hsub :
              (fun alg : DetNonAdaptiveAlg {v : V // v ∈ S} (Option (Sym2 {v : V // v ∈ S})) =>
              DetAdaptiveAlg.round alg.numQueries
                (fun j => (alg.queries j).map ⟨Subtype.val, Subtype.val_injective⟩)
                (fun ans => .done ((alg.decode ans).map (Sym2.map Subtype.val)))) ⁻¹'
              {a | ¬ FindsEdgeIn G S (a.eval G)} ⊆
              {base | ¬ FindsEdge (G.induce (S : Set V)) (base.eval (G.induce (S : Set V)))} := by
            intro base hnot hfe
            apply hnot
            have hans : (fun j => isQuery G ((base.queries j).map
                ⟨Subtype.val, Subtype.val_injective⟩)) = base.answers (G.induce (S : Set V)) := by
              funext j
              apply Bool.eq_iff_iff.mpr
              simp only [DetNonAdaptiveAlg.answers_apply, isQuery_eq_true_iff, Finset.mem_map,
                Function.Embedding.coeFn_mk, SimpleGraph.induce_adj]
              constructor
              · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hab⟩; exact ⟨a, ha, b, hb, hab⟩
              · rintro ⟨a, ha, b, hb, hab⟩; exact ⟨a.1, ⟨a, ha, rfl⟩, b.1, ⟨b, hb, rfl⟩, hab⟩
            change FindsEdgeIn G S _
            rw [DetAdaptiveAlg.eval_round, DetAdaptiveAlg.eval_done, hans]
            refine ⟨fun e he => ?_, fun ⟨u, hu, v, hv, huv⟩ => ?_⟩
            · rcases Option.map_eq_some_iff.mp he with ⟨e₀, he₀, rfl⟩
              have hm : e₀ ∈ (G.induce (S : Set V)).edgeSet := hfe.1 e₀ he₀
              induction e₀ using Sym2.ind with
              | _ a b =>
                refine ⟨hm, fun w hw => ?_⟩
                rcases Sym2.mem_map.mp hw with ⟨z, _, rfl⟩; exact z.2
            · have hne : (G.induce (S : Set V)).edgeSet.Nonempty :=
                ⟨s(⟨u, hu⟩, ⟨v, hv⟩), huv⟩
              have his := hfe.2 hne
              simpa [DetNonAdaptiveAlg.eval_eq_decode] using his
          have hfail_le : ((randGeneralAlg {v : V // v ∈ S} hS2' c_k).toOuterMeasure
              {base | ¬ FindsEdge (G.induce (S : Set V))
                (base.eval (G.induce (S : Set V)))}).toReal ≤
              (S.card : ℝ) ^ (-c_k) :=
            (randFindsEdge_iff _ _ _).mp hsolve (G.induce (S : Set V)) (Set.mem_univ _)
          calc ((randGeneralAlg {v : V // v ∈ S} hS2' c_k).toOuterMeasure _).toReal
              ≤ ((randGeneralAlg {v : V // v ∈ S} hS2' c_k).toOuterMeasure
                  {base | ¬ FindsEdge (G.induce (S : Set V))
                    (base.eval (G.induce (S : Set V)))}).toReal :=
                ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
                  ((randGeneralAlg _ _ _).toOuterMeasure.mono hsub)
            _ ≤ (S.card : ℝ) ^ (-c_k) := hfail_le
            _ = ((0 + 1 : ℕ) : ℝ) * ((n₀ : ℝ) ^ (-c) / (r₀ : ℝ)) := by
              rw [Nat.zero_add, Nat.cast_one, one_mul]; exact hper.2.1
    | succ r'' =>
      -- `r = r'' + 2 ≥ 2`
      dsimp only [randRoundsAlgOn]
      set r1 := r'' + 1
      by_cases hsmall : S.card ≤ 2 ^ (r'' + 3)
      · simp only [hsmall, ↓reduceIte]
        have hbs := detBinarySearchAlgOn_spec (r1 + 1) S
        refine ⟨fun alg halg => ?_, fun G => ?_⟩
        · rw [PMF.mem_support_pure_iff] at halg; subst halg
          refine ⟨?_, fun G e he => (hbs.2.2 (by omega) hsmall G).1 e he⟩
          have h6 : ((detBinarySearchAlgOn (r1 + 1) S).maxQueries : ℝ) ≤
              6 * ((r1 + 1 : ℕ) : ℝ) := by
            exact_mod_cast hbs.2.1
          have hlog2_n_ge2 : (2 : ℝ) ≤ Real.logb 2 (n₀ : ℝ) := by
            have h1 : (2 : ℝ) ^ (2 : ℕ) ≤ (n₀ : ℝ) := by
              have : 4 ≤ 2 ^ (r₀ + 1) := by
                calc 4 = 2 ^ 2 := by norm_num
                  _ ≤ 2 ^ (r₀ + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
              exact_mod_cast (show 4 ≤ n₀ by omega)
            have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) h1
            rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h2
          have hln_eq : Real.log (n₀ : ℝ) = Real.log 2 * Real.logb 2 (n₀ : ℝ) := by
            rw [Real.logb, mul_div_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
          have hlog2_lt : Real.log 2 ≤ 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num) |>.le
          have hc_cube : (1 : ℝ) ≤ c * (Real.logb 2 (n₀ : ℝ)) ^ 3 := by
            have h1 : 1 ≤ c * Real.log 2 * Real.logb 2 (n₀ : ℝ) := by
              rw [hln_eq] at hc_ln; linarith
            have h2 : c * Real.log 2 * Real.logb 2 (n₀ : ℝ) ≤ c * (Real.logb 2 (n₀ : ℝ)) ^ 3 := by
              have hsq : Real.log 2 ≤ (Real.logb 2 (n₀ : ℝ)) ^ 2 := by nlinarith
              have := mul_le_mul_of_nonneg_left hsq hc_pos.le
              have := mul_le_mul_of_nonneg_right this
                (show (0 : ℝ) ≤ Real.logb 2 (n₀ : ℝ) by linarith)
              linarith
            linarith
          have hnr_ge1 : (1 : ℝ) ≤ (n₀ : ℝ) ^ ((1 : ℝ) / (r₀ : ℝ)) :=
            Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n₀ by omega)) (by positivity)
          have hr_nn : (0 : ℝ) ≤ ((r1 + 1 : ℕ) : ℝ) := by positivity
          have hprod : (1 : ℝ) ≤ c * (n₀ : ℝ) ^ ((1 : ℝ) / (r₀ : ℝ)) *
              (Real.logb 2 (n₀ : ℝ)) ^ 3 := by nlinarith
          nlinarith
        · have h0 : (PMF.pure (detBinarySearchAlgOn (r1 + 1) S)).toOuterMeasure
              {alg | ¬ FindsEdgeIn G S (alg.eval G)} = 0 := by
            refine le_antisymm ?_ bot_le
            calc _ ≤ (PMF.pure _).toOuterMeasure ∅ := by
                  refine toOuterMeasure_mono_on_support _ fun alg halg hnot => ?_
                  rw [PMF.mem_support_pure_iff] at halg; subst halg
                  exact (hnot (hbs.2.2 (by omega) hsmall G)).elim
              _ = 0 := (PMF.pure _).toOuterMeasure.empty
          rw [h0, ENNReal.toReal_zero]; positivity
      · -- Recursive step `r = r1 + 1 ≥ 2`, `S.card > 2^(r + 1)`
        simp only [hsmall, ↓reduceIte]
        have hm_gt : 2 ^ (r1 + 1 + 1) < S.card := by
          simpa [r1, Nat.add_assoc] using Nat.lt_of_not_ge hsmall
        have hparams := round_partition_params (r := r1 + 1) (m := S.card) (by omega) hm_gt
        set t₀ := Nat.floor ((1 : ℝ) / 2 * (S.card : ℝ) ^ (1 - (1 : ℝ) / ((r1 + 1 : ℕ) : ℝ)))
        have ht_eq : max 1 t₀ = t₀ := max_eq_right hparams.1
        set t := max 1 t₀
        set k := (S.card + t - 1) / t
        have hk_eq : k = (S.card + t₀ - 1) / t₀ := by dsimp only [k]; rw [ht_eq]
        set parts := chunkPartition S k t
        set c_k := (c * Real.log (n₀ : ℝ) + Real.log (r₀ : ℝ)) / Real.log (k : ℝ)
        have ht_ge1 : 1 ≤ t := by omega
        have hk_ge2 : 2 ≤ k := by rw [hk_eq]; exact hparams.2.1
        have hk_le_S : k ≤ S.card := by rw [hk_eq]; exact hparams.2.2.1
        have hcov : S.card ≤ k * t := by rw [hk_eq, ht_eq]; exact hparams.2.2.2.1
        have h2t_le : ((2 * t : ℕ) : ℝ) ≤ (S.card : ℝ) ^ (1 - (1 : ℝ) / ((r1 + 1 : ℕ) : ℝ)) := by
          rw [ht_eq]; exact hparams.2.2.2.2.1
        have hk_bound_S : (k : ℝ) ≤ 4.5 * (S.card : ℝ) ^ ((1 : ℝ) / ((r1 + 1 : ℕ) : ℝ)) := by
          rw [hk_eq]; exact hparams.2.2.2.2.2.2
        have hpart := chunkPartition_spec S ht_ge1 hcov
        have hk_bound_n₀ : (k : ℝ) ≤ 4.5 * (n₀ : ℝ) ^ ((1 : ℝ) / (r₀ : ℝ)) := by
          refine hk_bound_S.trans ?_
          have hpow : (S.card : ℝ) ^ ((1 : ℝ) / ((r1 + 1 : ℕ) : ℝ)) ≤
              (n₀ : ℝ) ^ ((1 : ℝ) / (r₀ : ℝ)) := by
            calc (S.card : ℝ) ^ ((1 : ℝ) / ((r1 + 1 : ℕ) : ℝ))
                ≤ ((n₀ : ℝ) ^ (((r1 + 1 : ℕ) : ℝ) / (r₀ : ℝ))) ^ ((1 : ℝ) / ((r1 + 1 : ℕ) : ℝ)) :=
                  Real.rpow_le_rpow (by positivity) hS_pow (by positivity)
              _ = (n₀ : ℝ) ^ ((1 : ℝ) / (r₀ : ℝ)) := by
                  rw [← Real.rpow_mul hn₀_pos.le]
                  congr 1; field_simp [show ((r1 + 1 : ℕ) : ℝ) ≠ 0 by positivity, hr₀_pos.ne']
          gcongr
        have hper := per_round_rand_queries_le hr₀ hn₀ hc hk_ge2 (hk_le_S.trans hS_le_n₀)
          hk_bound_n₀
        have hk2' : 2 ≤ Fintype.card (Fin k) := by simpa using hk_ge2
        have hgen := lemma_rand_general_upper (Fin k) hk2'
          (c := c_k) (by simpa using hper.1)
        rcases hgen with ⟨hq₁b, hzfp₁, hsolve₁⟩
        rw [Fintype.card_fin] at hq₁b hsolve₁
        have hk_raw : 2 ≤ (S.card + max 1 (Nat.floor ((1 : ℝ) / 2 * (S.card : ℝ) ^
              (1 - (1 : ℝ) / ((r'' + 2 : ℕ) : ℝ)))) - 1) /
            max 1 (Nat.floor ((1 : ℝ) / 2 * (S.card : ℝ) ^
              (1 - (1 : ℝ) / ((r'' + 2 : ℕ) : ℝ)))) := hk_ge2
        simp only [hk_raw, ↓reduceDIte]
        -- Bound every recursive subset `blockSet p` size `≤ 2 t ≤ n₀^(r1 / r₀)`
        let blockSet (p : Sym2 (Fin k)) : Finset V :=
          (Finset.univ.filter fun i : Fin k => i ∈ p).biUnion parts
        have hblock_sub : ∀ p : Sym2 (Fin k), blockSet p ⊆ S := by
          intro p x hx
          rcases Finset.mem_biUnion.mp hx with ⟨i, _, hxi⟩
          exact hpart.1 i hxi
        have hblock_card : ∀ p : Sym2 (Fin k),
            ((blockSet p).card : ℝ) ≤ (n₀ : ℝ) ^ ((r1 : ℝ) / (r₀ : ℝ)) := by
          intro p
          have hcard2 : (Finset.univ.filter fun i : Fin k => i ∈ p).card ≤ 2 := by
            induction p using Sym2.ind with
            | _ a b =>
              have hsub : Finset.univ.filter (fun i : Fin k => i ∈ s(a, b)) ⊆
                  ({a, b} : Finset (Fin k)) := by
                intro i hi
                have hm := (Finset.mem_filter.mp hi).2
                rcases Sym2.mem_iff.mp hm with rfl | rfl <;> simp
              exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
          have hle2t : (blockSet p).card ≤ 2 * t := by
            calc (blockSet p).card
                ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin k => i ∈ p), (parts i).card :=
                  Finset.card_biUnion_le
              _ ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin k => i ∈ p), t :=
                  Finset.sum_le_sum fun i _ => hpart.2.1 i
              _ = (Finset.univ.filter fun i : Fin k => i ∈ p).card * t := by
                  rw [Finset.sum_const, smul_eq_mul]
              _ ≤ 2 * t := Nat.mul_le_mul_right t hcard2
          calc ((blockSet p).card : ℝ)
              ≤ ((2 * t : ℕ) : ℝ) := by exact_mod_cast hle2t
            _ ≤ (S.card : ℝ) ^ (1 - (1 : ℝ) / ((r1 + 1 : ℕ) : ℝ)) := h2t_le
            _ ≤ ((n₀ : ℝ) ^ (((r1 + 1 : ℕ) : ℝ) / (r₀ : ℝ))) ^
                  (1 - (1 : ℝ) / ((r1 + 1 : ℕ) : ℝ)) :=
                Real.rpow_le_rpow (by positivity) hS_pow (by
                  have : (1 : ℝ) / ((r1 + 1 : ℕ) : ℝ) ≤ 1 :=
                    div_le_one_of_le₀ (by exact_mod_cast (show 1 ≤ r1 + 1 by omega)) (by positivity)
                  linarith)
            _ = (n₀ : ℝ) ^ ((r1 : ℝ) / (r₀ : ℝ)) := by
                rw [← Real.rpow_mul hn₀_pos.le]
                congr 1
                have hr1_ne : ((r1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
                push_cast at hr1_ne ⊢
                field_simp [hr1_ne, hr₀_pos.ne']
                ring
        have hih_p : ∀ p : Sym2 (Fin k),
            (∀ alg ∈ (randRoundsAlgOn n₀ r₀ c r1 (blockSet p)).support,
              (alg.maxQueries : ℝ) ≤
                30000 * c * (r1 : ℝ) * (n₀ : ℝ) ^ ((1 : ℝ) / (r₀ : ℝ)) *
                  (Real.logb 2 (n₀ : ℝ)) ^ 3 ∧
              ∀ (G : SimpleGraph V) (e : Sym2 V),
                alg.eval G = some e → e ∈ G.edgeSet ∧ ∀ w ∈ e, w ∈ blockSet p) ∧
            ∀ G : SimpleGraph V,
              ((randRoundsAlgOn n₀ r₀ c r1 (blockSet p)).toOuterMeasure
                {alg | ¬ FindsEdgeIn G (blockSet p) (alg.eval G)}).toReal ≤
                (r1 : ℝ) * ((n₀ : ℝ) ^ (-c) / (r₀ : ℝ)) :=
          fun p => ih (blockSet p) (by omega) (by omega) (hblock_card p)
        set μ_pi := pmfPi fun p : Sym2 (Fin k) =>
          randRoundsAlgOn n₀ r₀ c r1 (blockSet p)
        refine ⟨fun alg halg => ?_, fun G => ?_⟩
        · -- Support: query bound & soundness
          rw [PMF.mem_support_bind_iff] at halg
          rcases halg with ⟨alg₁, halg₁, halg⟩
          rw [PMF.mem_support_map_iff] at halg
          rcases halg with ⟨nextMap, hnextMap, rfl⟩
          have hnext_supp : ∀ p, nextMap p ∈ (randRoundsAlgOn n₀ r₀ c r1 (blockSet p)).support :=
            mem_support_pmfPi _ hnextMap
          refine ⟨?_, fun G e he => ?_⟩
          · rw [DetAdaptiveAlg.maxQueries_round]
            have hq₁_le : (alg₁.numQueries : ℝ) ≤
                30000 * c * (n₀ : ℝ) ^ ((1 : ℝ) / (r₀ : ℝ)) * (Real.logb 2 (n₀ : ℝ)) ^ 3 :=
              (hq₁b alg₁ halg₁).trans hper.2.2
            have hsup_le : ((Finset.univ.sup fun ans : Fin alg₁.numQueries → Bool =>
                (match alg₁.decode ans with
                | none => (DetAdaptiveAlg.done none).castRoundsLe (Nat.zero_le r1)
                | some p => nextMap p).maxQueries : ℕ) : ℝ) ≤
                30000 * c * (r1 : ℝ) * (n₀ : ℝ) ^ ((1 : ℝ) / (r₀ : ℝ)) *
                  (Real.logb 2 (n₀ : ℝ)) ^ 3 := by
              refine nat_sup_cast_le _ _ (by positivity) fun ans₀ _ => ?_
              cases alg₁.decode ans₀ with
              | none =>
                rw [DetAdaptiveAlg.maxQueries_castRoundsLe, DetAdaptiveAlg.maxQueries_done,
                  Nat.cast_zero]
                positivity
              | some p => exact ((hih_p p).1 (nextMap p) (hnext_supp p)).1
            have hadd := add_le_add hq₁_le hsup_le
            rw [← Nat.cast_add] at hadd
            have hr_eq :
                30000 * c * (n₀ : ℝ) ^ ((1 : ℝ) / (r₀ : ℝ)) * (Real.logb 2 (n₀ : ℝ)) ^ 3 +
                30000 * c * (r1 : ℝ) * (n₀ : ℝ) ^ ((1 : ℝ) / (r₀ : ℝ)) *
                  (Real.logb 2 (n₀ : ℝ)) ^ 3 =
                30000 * c * ((r'' + 1 + 1 : ℕ) : ℝ) * (n₀ : ℝ) ^ ((1 : ℝ) / (r₀ : ℝ)) *
                  (Real.logb 2 (n₀ : ℝ)) ^ 3 := by
              dsimp only [r1]; push_cast; ring
            convert hadd.trans_eq hr_eq
            next ans => cases alg₁.decode ans <;> rfl
          · rw [DetAdaptiveAlg.eval_round] at he
            cases hdec : alg₁.decode (fun j => isQuery G
                (if 2 ≤ (alg₁.queries j).card then (alg₁.queries j).biUnion parts else ∅)) with
            | none =>
              rw [hdec, DetAdaptiveAlg.eval_castRoundsLe] at he; cases he
            | some p =>
              rw [hdec] at he
              rcases ((hih_p p).1 (nextMap p) (hnext_supp p)).2 G e he with ⟨heG, hw⟩
              exact ⟨heG, fun w hwe => hblock_sub p (hw w hwe)⟩
        · -- Failure probability: union bound `ε₁ + r1 * ε_step = (r1 + 1) * ε_step`
          let H : SimpleGraph (Fin k) := partitionGraph G parts
          let simQ (alg₁ : DetNonAdaptiveAlg (Fin k) (Option (Sym2 (Fin k)))) :
              Fin alg₁.numQueries → Finset V :=
            fun j => if 2 ≤ (alg₁.queries j).card then (alg₁.queries j).biUnion parts else ∅
          have hans_H : ∀ alg₁ : DetNonAdaptiveAlg (Fin k) (Option (Sym2 (Fin k))),
              (fun j => isQuery G (simQ alg₁ j)) = alg₁.answers H := by
            intro alg₁; funext j
            dsimp only [simQ]
            split_ifs with h2
            · exact (isQuery_partitionGraph G parts h2).symm
            · have h0 : isQuery G ∅ = false := Bool.eq_false_iff.mpr fun h => by
                rcases (isQuery_eq_true_iff G ∅).mp h with ⟨_, hx, _⟩
                exact Finset.notMem_empty _ hx
              symm
              rw [h0]
              apply Bool.eq_false_iff.mpr
              intro ht
              rcases (isQuery_eq_true_iff H (alg₁.queries j)).mp ht with ⟨a, ha, b, hb, hab⟩
              have hcard : 2 ≤ (alg₁.queries j).card := by
                calc 2 = ({a, b} : Finset (Fin k)).card := (Finset.card_pair hab.ne).symm
                  _ ≤ (alg₁.queries j).card := Finset.card_le_card (by
                    intro x hx
                    rcases Finset.mem_insert.mp hx with rfl | hx'
                    · exact ha
                    · rw [Finset.mem_singleton.mp hx']; exact hb)
              omega
          have hcond_le : ∀ alg₁ ∈ (randGeneralAlg (Fin k) hk2' c_k).support,
              FindsEdge H (alg₁.eval H) →
              ((μ_pi.map fun nextMap =>
                DetAdaptiveAlg.round alg₁.numQueries (simQ alg₁)
                  (fun ans => match alg₁.decode ans with
                    | none => (DetAdaptiveAlg.done none).castRoundsLe (Nat.zero_le r1)
                    | some p => nextMap p)).toOuterMeasure
                {alg | ¬ FindsEdgeIn G S (alg.eval G)}).toReal ≤
                (r1 : ℝ) * ((n₀ : ℝ) ^ (-c) / (r₀ : ℝ)) := by
            intro alg₁ _ hfeH
            rw [PMF.toOuterMeasure_map_apply]
            cases hdec : alg₁.eval H with
            | none =>
              have hH0 : H.edgeSet = ∅ := (findsEdge_none_iff H).mp (hdec ▸ hfeH)
              have hnoS : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v := by
                intro u hu v hv huv
                obtain ⟨i, hi⟩ := hpart.2.2.1 u hu
                obtain ⟨j, hj⟩ := hpart.2.2.1 v hv
                by_cases hij : i = j
                · subst hij
                  have hcard : 1 < (Finset.univ : Finset (Fin k)).card := by
                    simpa using (show 1 < k by omega)
                  obtain ⟨j', _, hne⟩ := Finset.exists_mem_ne hcard i
                  have hmem : s(i, j') ∈ H.edgeSet :=
                    ⟨hne.symm, u, Finset.mem_union_left _ hi, v, Finset.mem_union_left _ hj, huv⟩
                  rw [hH0] at hmem; exact hmem
                · have hmem : s(i, j) ∈ H.edgeSet :=
                    ⟨hij, u, Finset.mem_union_left _ hi, v, Finset.mem_union_right _ hj, huv⟩
                  rw [hH0] at hmem; exact hmem
              suffices h0 : μ_pi.toOuterMeasure
                  ((fun nextMap : (p : Sym2 (Fin k)) → DetAdaptiveAlg V (Option (Sym2 V)) r1 =>
                    DetAdaptiveAlg.round alg₁.numQueries (simQ alg₁)
                      (fun ans => match alg₁.decode ans with
                        | none => (DetAdaptiveAlg.done none).castRoundsLe (Nat.zero_le r1)
                        | some p => nextMap p)) ⁻¹' {alg | ¬ FindsEdgeIn G S (alg.eval G)}) = 0 by
                rw [h0, ENNReal.toReal_zero]; positivity
              refine le_antisymm ?_ bot_le
              calc _ ≤ μ_pi.toOuterMeasure ∅ := by
                    refine toOuterMeasure_mono_on_support _ fun nextMap _ hnot => ?_
                    exfalso; apply hnot
                    rw [DetAdaptiveAlg.eval_round, hans_H alg₁]
                    change FindsEdgeIn G S ((match alg₁.eval H with
                      | none => (DetAdaptiveAlg.done none).castRoundsLe (Nat.zero_le r1)
                      | some p => nextMap p).eval G)
                    rw [hdec, DetAdaptiveAlg.eval_castRoundsLe]
                    refine ⟨fun _ h => (by cases h), fun ⟨u, hu, v, hv, huv⟩ =>
                      (hnoS u hu v hv huv).elim⟩
                _ = 0 := μ_pi.toOuterMeasure.empty
            | some p =>
              have hpH : p ∈ H.edgeSet := (findsEdge_some_iff H p).mp (hdec ▸ hfeH)
              have hblock_has_edge : ∃ u ∈ blockSet p, ∃ v ∈ blockSet p, G.Adj u v := by
                induction p using Sym2.ind with
                | _ a b =>
                  rcases hpH with ⟨_, u, hu, v, hv, huv⟩
                  have hsub_ab : parts a ∪ parts b ⊆ blockSet s(a, b) := by
                    intro w hw
                    rcases Finset.mem_union.mp hw with hwa | hwb
                    · exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_filter.mpr
                        ⟨Finset.mem_univ _, Sym2.mem_mk_left a b⟩, hwa⟩
                    · exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_filter.mpr
                        ⟨Finset.mem_univ _, Sym2.mem_mk_right a b⟩, hwb⟩
                  exact ⟨u, hsub_ab hu, v, hsub_ab hv, huv⟩
              have hsub_fail :
                  (fun nextMap : (p : Sym2 (Fin k)) → DetAdaptiveAlg V (Option (Sym2 V)) r1 =>
                  DetAdaptiveAlg.round alg₁.numQueries (simQ alg₁)
                    (fun ans => match alg₁.decode ans with
                      | none => (DetAdaptiveAlg.done none).castRoundsLe (Nat.zero_le r1)
                      | some q => nextMap q)) ⁻¹' {alg | ¬ FindsEdgeIn G S (alg.eval G)} ⊆
                  {nextMap | ¬ FindsEdgeIn G (blockSet p) ((nextMap p).eval G)} := by
                intro nextMap hnot hfe_p
                apply hnot
                rw [DetAdaptiveAlg.eval_round, hans_H alg₁]
                change FindsEdgeIn G S ((match alg₁.eval H with
                  | none => (DetAdaptiveAlg.done none).castRoundsLe (Nat.zero_le r1)
                  | some q => nextMap q).eval G)
                rw [hdec]
                refine ⟨fun e he => ?_, fun _ => hfe_p.2 hblock_has_edge⟩
                rcases hfe_p.1 e he with ⟨heG, hw⟩
                exact ⟨heG, fun w hwe => hblock_sub p (hw w hwe)⟩
              have hmarg : (μ_pi.toOuterMeasure
                  {nextMap | ¬ FindsEdgeIn G (blockSet p) ((nextMap p).eval G)}).toReal =
                  ((randRoundsAlgOn n₀ r₀ c r1 (blockSet p)).toOuterMeasure
                    {alg₂ | ¬ FindsEdgeIn G (blockSet p) (alg₂.eval G)}).toReal := by
                have hpi := pmfPi_map_eval
                  (fun q : Sym2 (Fin k) => randRoundsAlgOn n₀ r₀ c r1 (blockSet q)) p
                rw [← hpi, PMF.toOuterMeasure_map_apply]
                rfl
              calc (μ_pi.toOuterMeasure _).toReal
                  ≤ (μ_pi.toOuterMeasure
                      {nextMap | ¬ FindsEdgeIn G (blockSet p) ((nextMap p).eval G)}).toReal :=
                    ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
                      (μ_pi.toOuterMeasure.mono hsub_fail)
                _ = ((randRoundsAlgOn n₀ r₀ c r1 (blockSet p)).toOuterMeasure
                      {alg₂ | ¬ FindsEdgeIn G (blockSet p) (alg₂.eval G)}).toReal := hmarg
                _ ≤ (r1 : ℝ) * ((n₀ : ℝ) ^ (-c) / (r₀ : ℝ)) := (hih_p p).2 G
          -- Combine via `PMF.toOuterMeasure_bind_apply`
          rw [PMF.toOuterMeasure_bind_apply]
          set E_bad : Set (DetNonAdaptiveAlg (Fin k) (Option (Sym2 (Fin k)))) :=
            {alg₁ | ¬ FindsEdge H (alg₁.eval H)}
          set ε_step : ℝ := (n₀ : ℝ) ^ (-c) / (r₀ : ℝ)
          have hε_nn : 0 ≤ ε_step := by positivity
          have hterm_le : ∀ alg₁,
              ((randGeneralAlg (Fin k) hk2' c_k) alg₁ *
                ((μ_pi.map fun nextMap =>
                  DetAdaptiveAlg.round alg₁.numQueries (simQ alg₁)
                    (fun ans => match alg₁.decode ans with
                      | none => (DetAdaptiveAlg.done none).castRoundsLe (Nat.zero_le r1)
                      | some p => nextMap p)).toOuterMeasure
                  {alg | ¬ FindsEdgeIn G S (alg.eval G)})) ≤
              E_bad.indicator (fun a => (randGeneralAlg (Fin k) hk2' c_k) a) alg₁ +
                (randGeneralAlg (Fin k) hk2' c_k) alg₁ * ENNReal.ofReal ((r1 : ℝ) * ε_step) := by
            intro alg₁
            by_cases hsupp : alg₁ ∈ (randGeneralAlg (Fin k) hk2' c_k).support
            · by_cases hbad : alg₁ ∈ E_bad
              · rw [Set.indicator_of_mem hbad]
                refine le_trans ?_ le_self_add
                exact mul_le_of_le_one_right'
                  (Cslib.Probability.PMF.toOuterMeasure_le_one _ _)
              · rw [Set.indicator_of_notMem hbad, zero_add]
                have hfeH : FindsEdge H (alg₁.eval H) := by
                  simpa [E_bad] using hbad
                have hc_le := hcond_le alg₁ hsupp hfeH
                have henn : ((μ_pi.map fun nextMap =>
                    DetAdaptiveAlg.round alg₁.numQueries (simQ alg₁)
                      (fun ans => match alg₁.decode ans with
                        | none => (DetAdaptiveAlg.done none).castRoundsLe (Nat.zero_le r1)
                        | some p => nextMap p)).toOuterMeasure
                    {alg | ¬ FindsEdgeIn G S (alg.eval G)}) ≤
                    ENNReal.ofReal ((r1 : ℝ) * ε_step) := by
                  rw [← ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
                  exact ENNReal.ofReal_le_ofReal hc_le
                gcongr
            · have h0 : (randGeneralAlg (Fin k) hk2' c_k) alg₁ = 0 :=
                by simpa [PMF.mem_support_iff] using hsupp
              simp [h0]
          have htsum_le : (∑' alg₁, (randGeneralAlg (Fin k) hk2' c_k) alg₁ *
              ((μ_pi.map fun nextMap =>
                DetAdaptiveAlg.round alg₁.numQueries (simQ alg₁)
                  (fun ans => match alg₁.decode ans with
                    | none => (DetAdaptiveAlg.done none).castRoundsLe (Nat.zero_le r1)
                    | some p => nextMap p)).toOuterMeasure
                {alg | ¬ FindsEdgeIn G S (alg.eval G)})) ≤
              (randGeneralAlg (Fin k) hk2' c_k).toOuterMeasure E_bad +
                ENNReal.ofReal ((r1 : ℝ) * ε_step) := by
            calc ∑' alg₁, _
                ≤ ∑' alg₁, (E_bad.indicator (fun a => (randGeneralAlg (Fin k) hk2' c_k) a) alg₁ +
                    (randGeneralAlg (Fin k) hk2' c_k) alg₁ *
                      ENNReal.ofReal ((r1 : ℝ) * ε_step)) :=
                  tsum_le_tsum hterm_le
              _ = (∑' alg₁, E_bad.indicator (fun a => (randGeneralAlg (Fin k) hk2' c_k) a) alg₁) +
                    (∑' alg₁, (randGeneralAlg (Fin k) hk2' c_k) alg₁ *
                      ENNReal.ofReal ((r1 : ℝ) * ε_step)) :=
                  tsum_add
              _ = (randGeneralAlg (Fin k) hk2' c_k).toOuterMeasure E_bad +
                    ENNReal.ofReal ((r1 : ℝ) * ε_step) := by
                  rw [← PMF.toOuterMeasure_apply, ENNReal.tsum_mul_right,
                    (randGeneralAlg (Fin k) hk2' c_k).tsum_coe, one_mul]
          have hne_rhs : (randGeneralAlg (Fin k) hk2' c_k).toOuterMeasure E_bad +
              ENNReal.ofReal ((r1 : ℝ) * ε_step) ≠ ⊤ :=
            ENNReal.add_ne_top.mpr
              ⟨Cslib.Probability.PMF.toOuterMeasure_ne_top _ _, ENNReal.ofReal_ne_top⟩
          have hreal := ENNReal.toReal_mono hne_rhs htsum_le
          rw [ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
            ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)] at hreal
          have hbad_le : ((randGeneralAlg (Fin k) hk2' c_k).toOuterMeasure E_bad).toReal ≤
              ε_step := by
            have h1 := (randFindsEdge_iff _ _ _).mp hsolve₁ H (Set.mem_univ H)
            rwa [hper.2.1] at h1
          have hr_add : ((r1 + 1 : ℕ) : ℝ) * ε_step = ε_step + (r1 : ℝ) * ε_step := by
            push_cast; ring
          linarith

/-- Randomized `r`-round adaptive algorithm for edge finding on `V` (`main.tex:691-705`). -/
noncomputable def randRoundsAlg (V : Type*) [Fintype V] (r : ℕ) (c : ℝ) :
    RandAdaptiveAlg V (Option (Sym2 V)) r := by
  classical
  exact if Fintype.card V ≤ 2 ^ (r + 1) then
    PMF.pure (detBinarySearchAlgOn r (Finset.univ : Finset V))
  else
    randRoundsAlgOn (Fintype.card V) r c r (Finset.univ : Finset V)

/-- **Section 6, Randomized `r`-Round Upper Bound** (`main.tex:691-705`):
For all `r ≥ 1`, `|V| ≥ 2`, and `c ≥ 1 / ln |V|`, `randRoundsAlg V r c` makes at most
`30000 · c · r · |V|^(1/r) · (log₂ |V|)³` queries and finds an edge in every graph with failure
probability at most `|V|^(-c)`. -/
theorem lemma_rand_rounds_upper (V : Type*) [Fintype V] {r : ℕ} (hr : 1 ≤ r)
    (hn : 2 ≤ Fintype.card V) {c : ℝ} (hc : 1 / Real.log (Fintype.card V : ℝ) ≤ c) :
    ∃ q : ℕ,
      (q : ℝ) ≤ 30000 * c * (r : ℝ) * (Fintype.card V : ℝ) ^ ((1 : ℝ) / (r : ℝ)) *
        (Real.logb 2 (Fintype.card V : ℝ)) ^ 3 ∧
      RandAdaptiveQueryBound (randRoundsAlg V r c) q ∧
      RandAdaptiveFindsEdge (randRoundsAlg V r c) Set.univ ((Fintype.card V : ℝ) ^ (-c)) := by
  classical
  set n := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hc_ln : 1 ≤ c * Real.log (n : ℝ) := by
    have := (div_le_iff₀ hln_pos).mp hc; linarith
  have hc_pos : 0 < c := by nlinarith
  let B : ℝ := 30000 * c * (r : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (r : ℝ)) * (Real.logb 2 (n : ℝ)) ^ 3
  have hB_nn : 0 ≤ B := by
    have hL_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ n by omega))
    positivity
  refine ⟨Nat.floor B, Nat.floor_le hB_nn, ?_, ?_⟩
  · -- `RandAdaptiveQueryBound`
    intro alg halg
    unfold randRoundsAlg at halg
    split_ifs at halg with hsmall
    · rw [PMF.mem_support_pure_iff] at halg; subst halg
      have h6 : ((detBinarySearchAlgOn r (Finset.univ : Finset V)).maxQueries : ℝ) ≤
          6 * (r : ℝ) := by
        exact_mod_cast (detBinarySearchAlgOn_spec r Finset.univ).2.1
      have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
        rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
        exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
      have hln_eq : Real.log (n : ℝ) = Real.log 2 * Real.logb 2 (n : ℝ) := by
        rw [Real.logb, mul_div_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
      have hlog2_le : Real.log 2 ≤ 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num) |>.le
      have hc_cube : (1 : ℝ) ≤ c * (Real.logb 2 (n : ℝ)) ^ 3 := by
        have h1 : 1 ≤ c * Real.log 2 * Real.logb 2 (n : ℝ) := by
          rw [hln_eq] at hc_ln; linarith
        have hsq : Real.log 2 ≤ (Real.logb 2 (n : ℝ)) ^ 2 := by nlinarith
        have h2 := mul_le_mul_of_nonneg_left hsq hc_pos.le
        have h3 := mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ Real.logb 2 (n : ℝ) by linarith)
        linarith
      have hnr_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (r : ℝ)) :=
        Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) (by positivity)
      have hle_B : ((detBinarySearchAlgOn r (Finset.univ : Finset V)).maxQueries : ℝ) ≤ B := by
        dsimp only [B]
        have hprod : (1 : ℝ) ≤ c * (n : ℝ) ^ ((1 : ℝ) / (r : ℝ)) * (Real.logb 2 (n : ℝ)) ^ 3 := by
          nlinarith
        nlinarith
      exact Nat.le_floor hle_B
    · have hspec := (randRoundsAlgOn_spec hr (by omega) hc r Finset.univ hr le_rfl (by
        rw [Finset.card_univ, div_self hr_pos.ne', Real.rpow_one])).1 alg halg
      exact Nat.le_floor hspec.1
  · -- `RandAdaptiveFindsEdge`
    intro G _
    change ((randRoundsAlg V r c).toOuterMeasure {alg | ¬ FindsEdge G (alg.eval G)}).toReal ≤ _
    unfold randRoundsAlg
    split_ifs with hsmall
    · have hfe := (detBinarySearchAlgOn_spec r (Finset.univ : Finset V)).2.2 hr
        (by rw [Finset.card_univ]; exact hsmall) G
      have h0 : (PMF.pure (detBinarySearchAlgOn r (Finset.univ : Finset V))).toOuterMeasure
          {alg | ¬ FindsEdge G (alg.eval G)} = 0 := by
        refine le_antisymm ?_ bot_le
        calc _ ≤ (PMF.pure _).toOuterMeasure ∅ := by
              refine toOuterMeasure_mono_on_support _ fun alg halg hnot => ?_
              rw [PMF.mem_support_pure_iff] at halg; subst halg
              exfalso; apply hnot
              refine ⟨fun e he => (hfe.1 e he).1, fun hne => hfe.2 ?_⟩
              rcases hne with ⟨e, he⟩
              induction e using Sym2.ind with
              | _ u v => exact ⟨u, Finset.mem_univ _, v, Finset.mem_univ _, he⟩
          _ = 0 := (PMF.pure _).toOuterMeasure.empty
      rw [h0, ENNReal.toReal_zero]
      exact Real.rpow_nonneg hn_pos.le _
    · have hspec := (randRoundsAlgOn_spec hr (by omega) hc r (Finset.univ : Finset V) hr le_rfl (by
        rw [Finset.card_univ, div_self hr_pos.ne', Real.rpow_one])).2 G
      have hsub : {alg : DetAdaptiveAlg V (Option (Sym2 V)) r | ¬ FindsEdge G (alg.eval G)} ⊆
          {alg | ¬ FindsEdgeIn G Finset.univ (alg.eval G)} := by
        intro alg hnot hfe
        apply hnot
        refine ⟨fun e he => (hfe.1 e he).1, fun hne => hfe.2 ?_⟩
        rcases hne with ⟨e, he⟩
        induction e using Sym2.ind with
        | _ u v => exact ⟨u, Finset.mem_univ _, v, Finset.mem_univ _, he⟩
      calc ((randRoundsAlgOn n r c r Finset.univ).toOuterMeasure
            {alg | ¬ FindsEdge G (alg.eval G)}).toReal
          ≤ ((randRoundsAlgOn n r c r Finset.univ).toOuterMeasure
              {alg | ¬ FindsEdgeIn G Finset.univ (alg.eval G)}).toReal :=
            ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
              ((randRoundsAlgOn n r c r Finset.univ).toOuterMeasure.mono hsub)
        _ ≤ (r : ℝ) * ((n : ℝ) ^ (-c) / (r : ℝ)) := hspec
        _ = (n : ℝ) ^ (-c) := mul_div_cancel₀ _ hr_pos.ne'

end RoundsRandUpper

section MainTheorem3

/-- **Theorem 3** (`\label{thm:rounds}`, `main.tex:194-196` & `669-706`):
For every `r ≥ 1`:
1. **Deterministic upper bound**: for `|V| ≥ 2`, there is a deterministic `r`-round IS algorithm
   making `≤ 15 · r · |V|^(2/r)` queries.
2. **Deterministic lower bound** (Gerbner–Vizer 2016): for `|V| ≥ 4` and `1 ≤ r ≤ log₂ |V|`, every
   deterministic `r`-round IS algorithm requires `≥ (1/4) · r · |V|^(2/r)` queries (and
   `≥ r · (C(|V|, 2)^(1/r) - 1)` unconditionally for all `r ≥ 1, |V| ≥ 2`).
3. **Randomized upper bound**: for `|V| ≥ 2` and `c ≥ 1 / ln |V|`, there is a randomized `r`-round
   IS algorithm making `≤ 30000 · c · r · |V|^(1/r) · (log₂ |V|)³` queries with failure probability
   at most `|V|^(-c)`. -/
theorem theorem_rounds :
    (∀ (V : Type*) [Fintype V] (r : ℕ), 1 ≤ r → 2 ≤ Fintype.card V →
      ∃ alg : DetAdaptiveAlg V (Option (Sym2 V)) r,
        (alg.maxQueries : ℝ) ≤ 15 * (r : ℝ) * (Fintype.card V : ℝ) ^ ((2 : ℝ) / (r : ℝ)) ∧
        DetAdaptiveFindsEdge alg Set.univ) ∧
    (∀ (V : Type*) [Fintype V] (r : ℕ), 1 ≤ r → 4 ≤ Fintype.card V →
      (r : ℝ) ≤ Real.logb 2 (Fintype.card V : ℝ) →
      ∀ alg : DetAdaptiveAlg V (Option (Sym2 V)) r,
        DetAdaptiveFindsEdge alg Set.univ →
        (1 : ℝ) / 4 * (r : ℝ) * (Fintype.card V : ℝ) ^ ((2 : ℝ) / (r : ℝ)) ≤
          (alg.maxQueries : ℝ)) ∧
    (∀ (V : Type*) [Fintype V] (r : ℕ), 1 ≤ r → 2 ≤ Fintype.card V →
      ∀ c : ℝ, 1 / Real.log (Fintype.card V : ℝ) ≤ c →
        ∃ (μ : RandAdaptiveAlg V (Option (Sym2 V)) r) (q : ℕ),
          (q : ℝ) ≤ 30000 * c * (r : ℝ) * (Fintype.card V : ℝ) ^ ((1 : ℝ) / (r : ℝ)) *
            (Real.logb 2 (Fintype.card V : ℝ)) ^ 3 ∧
          RandAdaptiveQueryBound μ q ∧
          RandAdaptiveFindsEdge μ Set.univ ((Fintype.card V : ℝ) ^ (-c))) :=
  ⟨fun V _ r hr hn => ⟨detRoundsAlg V r, lemma_det_rounds_upper V hr hn⟩,
   fun _ _ _ hr hn hr_le alg h => lemma_det_rounds_lower hr hn hr_le alg h,
   fun V _ r hr hn c hc =>
     let ⟨q, hqb, hq, hf⟩ := lemma_rand_rounds_upper V hr hn hc
     ⟨randRoundsAlg V r c, q, hqb, hq, hf⟩⟩

end MainTheorem3

end Papers.arxiv_2207_02344
