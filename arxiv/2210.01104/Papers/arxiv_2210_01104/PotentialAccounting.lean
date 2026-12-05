module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Ghaffari, "Local Computation of
   Maximal Independent Set", arXiv:2210.01104, https://arxiv.org/abs/2210.01104. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_01104.GoodRounds
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Threshold Degree Potential and Deterministic Round Accounting

Formalizes Lemma 2.13 (`lem:localAnalysis`, `main.tex:531-553`) in both its single-vertex
conditional form (independent of `V \ Γ²(v)`) and its multi-vertex joint form for any set `U` of
vertices with pairwise disjoint 2-hop neighborhoods `ball2 G v`:

* **1D greedy disjoint interval covering** (`greedy_disjoint_interval_cover`): covers every
  low-degree round having a high-degree sleeping ancestor by a disjoint union of telescoping drop
  intervals.
* **Two-threshold degree potential** `degPot G cfg ρ v r = max 0 (log (d_r(v) / (2.1 δ)))` and
  `pShift` telescoping (`deterministic_many_good_rounds`): shows that if `v` remains uncovered and
  has fewer than `δ T` sleeping mistakes, `< 20 δ T` wrong moves, and `< 6 δ T` extended `3δ`
  wrong-down moves, then `v` experiences at least `0.1 T` `ℱ_{t-1}`-measurable good steps
  (`IsGoodStep`).
* **Unified 4-supermartingale analysis** (`localSupermartingale`): combines
  `mistakeSupermartingale`, `wrongMoveBool` and `wrongDown3Bool` indicator supermartingales, and
  `survivalSupermartingale` to prove:
  - **Lemma 2.13 (`lemma_2_13_local_analysis`)**:
    `Pr[v ∈ uncoveredSet | ρ|_{V \ Γ²(v)}] ≤ (Δ + 2)⁻²⁰` (and `≤ Δ⁻¹⁰` for `Δ ≥ 1`) whenever
    `T ≥ localRoundsConst * (Nat.clog 2 (Δ + 2) + 1)`.
  - **Disjoint multi-vertex bound (`lemma_2_13_local_analysis_disjoint`)**: for any `U : Finset V`
    with pairwise disjoint `ball2 G v`, `Pr[∀ v ∈ U, v ∈ uncoveredSet] ≤ ((Δ + 2)⁻²⁰) ^ |U|`.
* **Counterexample (`sleeping_mistake_four_exponent_counterexample`)**: proves that the
  `2^(4*(t-t'))` threshold written at `main.tex:418` (instead of `2^(3*(t-t'))` at
  `main.tex:444,508`) violates the `≤ δ^5` Claim 2.4 bound on a concrete star graph with `K = 220`.
-/

public section

namespace Papers.arxiv_2210_01104

open Finset

/-! ### 1. 1D Greedy Disjoint Interval Covering and Telescoping -/

/-- Exact telescoping sum over `Finset.Icc a b` (`a ≤ b`). -/
theorem sum_Icc_sub_succ {G : Type*} [AddCommGroup G] (f : ℕ → G) {a b : ℕ} (hab : a ≤ b) :
    ∑ r ∈ Finset.Icc a b, (f (r + 1) - f r) = f (b + 1) - f a := by
  obtain ⟨k, rfl⟩ : ∃ k, b = a + k := ⟨b - a, by omega⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc a (a + (k + 1)) = insert (a + k + 1) (Finset.Icc a (a + k)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : a + k + 1 ∉ Finset.Icc a (a + k) := by
      simp only [Finset.mem_Icc, not_and, not_le]; omega
    rw [hIcc, Finset.sum_insert hnot, ih (by omega)]
    abel_nf

/-- Pure 1D right-to-left greedy disjoint interval cover: if every `s ∈ S ⊆ [1, m]` has a left
endpoint `a s ∈ [1, s]` across which `ψ (s + 1) - ψ (a s) ≤ -(s - a s + 1) * c`, then there is a
set `U` with `S ⊆ U ⊆ [1, m]` and `∑ r ∈ U, (ψ (r + 1) - ψ r) ≤ -|U| * c`. -/
theorem greedy_disjoint_interval_cover (ψ : ℕ → ℝ) (a : ℕ → ℕ) (c : ℝ) :
    ∀ (m : ℕ) (S : Finset ℕ), S ⊆ Finset.Icc 1 m →
      (∀ s ∈ S, 1 ≤ a s ∧ a s ≤ s ∧ ψ (s + 1) - ψ (a s) ≤ -(((s - a s + 1 : ℕ) : ℝ) * c)) →
      ∃ U : Finset ℕ, S ⊆ U ∧ U ⊆ Finset.Icc 1 m ∧
        ∑ r ∈ U, (ψ (r + 1) - ψ r) ≤ -(U.card : ℝ) * c := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro S hSm hdrop
    by_cases hne : S.Nonempty
    · let s := S.max' hne
      have hsS : s ∈ S := Finset.max'_mem S hne
      have hsm : 1 ≤ s ∧ s ≤ m := Finset.mem_Icc.mp (hSm hsS)
      obtain ⟨ha1, has, hψ⟩ := hdrop s hsS
      let m' := a s - 1
      have hm'_lt : m' < m := by omega
      let S' := S.filter fun x => x ≤ m'
      have hS'm' : S' ⊆ Finset.Icc 1 m' := by
        intro x hx
        rw [Finset.mem_filter] at hx
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hSm hx.1)).1, hx.2⟩
      obtain ⟨U', hS'U', hU'm', hsumU'⟩ := ih m' hm'_lt S' hS'm'
        (fun x hx => hdrop x (Finset.mem_filter.mp hx).1)
      let I := Finset.Icc (a s) s
      refine ⟨U' ∪ I, ?_, ?_, ?_⟩
      · intro x hx
        have hxs : x ≤ s := Finset.le_max' S x hx
        by_cases hxa : x ≤ m'
        · exact Finset.mem_union_left _ (hS'U' (Finset.mem_filter.mpr ⟨hx, hxa⟩))
        · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega, hxs⟩)
      · intro x hx
        rcases Finset.mem_union.mp hx with h1 | h2
        · have := Finset.mem_Icc.mp (hU'm' h1); exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩
        · have := Finset.mem_Icc.mp h2; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · have hdisj : Disjoint U' I := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          have h1 := (Finset.mem_Icc.mp (hU'm' hx1)).2
          have h2 := (Finset.mem_Icc.mp hx2).1
          omega
        rw [Finset.sum_union hdisj, Finset.card_union_of_disjoint hdisj, Nat.cast_add]
        have hsumI : ∑ r ∈ I, (ψ (r + 1) - ψ r) = ψ (s + 1) - ψ (a s) :=
          sum_Icc_sub_succ ψ has
        have hcardI : I.card = s - a s + 1 := by
          dsimp only [I]; rw [Nat.card_Icc]; omega
        rw [hsumI, hcardI]
        linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨∅, Finset.Subset.refl _, Finset.empty_subset _, by simp⟩

/-! ### 2. Analysis Constants, Two-Threshold Degree Potential, and Good Steps -/

/-- Floor constant `2.1 * δ` for the two-threshold degree potential. -/
noncomputable def potFloor : ℝ :=
  (21 / 10 : ℝ) * deltaConst

theorem potFloor_eq : potFloor = (21 / 10 : ℝ) * deltaConst := by rfl

theorem potFloor_pos : 0 < potFloor := by
  rw [potFloor_eq]; linarith [deltaConst_pos]

/-- Per-good-step removal probability lower bound `q_good = δ⁴ / 160`. -/
noncomputable def goodStepProbConst : ℝ :=
  deltaConst ^ 4 / 160

theorem goodStepProbConst_eq : goodStepProbConst = deltaConst ^ 4 / 160 := by rfl

theorem goodStepProbConst_pos : 0 < goodStepProbConst := by
  rw [goodStepProbConst_eq]
  exact div_pos (pow_pos deltaConst_pos 4) (by norm_num)

theorem goodStepProbConst_lt_one : goodStepProbConst < 1 := by
  rw [goodStepProbConst_eq, deltaConst_eq]; norm_num

/-- Exponential decay rate `c₀ = q_good / 10 = δ⁴ / 1600` in Lemma 2.13. -/
noncomputable def decayRateConst : ℝ :=
  deltaConst ^ 4 / 1600

theorem decayRateConst_eq : decayRateConst = deltaConst ^ 4 / 1600 := by rfl

theorem decayRateConst_pos : 0 < decayRateConst := by
  rw [decayRateConst_eq]
  exact div_pos (pow_pos deltaConst_pos 4) (by norm_num)

/-- Universal round-complexity constant `C_T = 32000 * 2^44` so `c₀ * C_T = 20`. -/
def localRoundsConst : ℕ :=
  32000 * 2 ^ 44

theorem localRoundsConst_eq : localRoundsConst = 32000 * 2 ^ 44 := by rfl

theorem decayRate_mul_localRoundsConst :
    decayRateConst * (localRoundsConst : ℝ) = 20 := by
  rw [decayRateConst_eq, deltaConst_eq, localRoundsConst_eq]
  norm_num

section LocalAnalysis

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Two-threshold degree potential `ψ(r) = max 0 (log (d_r(v) / (2.1 δ)))`. -/
noncomputable def degPot (cfg : LocalConfig) (ρ : RandTape V cfg) (v : V) (r : ℕ) : ℝ :=
  max 0 (Real.log (degSum G cfg ρ r v / potFloor))

theorem degPot_nonneg (cfg : LocalConfig) (ρ : RandTape V cfg) (v : V) (r : ℕ) :
    0 ≤ degPot G cfg ρ v r :=
  le_max_left _ _

theorem degPot_eq_zero_of_le (cfg : LocalConfig) (ρ : RandTape V cfg) (v : V) (r : ℕ)
    (hle : degSum G cfg ρ r v ≤ potFloor) :
    degPot G cfg ρ v r = 0 := by
  unfold degPot
  refine max_eq_left ?_
  by_cases h0 : degSum G cfg ρ r v = 0
  · rw [h0, zero_div, Real.log_zero]
  · have hpos : 0 < degSum G cfg ρ r v :=
      lt_of_le_of_ne (degSum_nonneg G cfg ρ r v) (Ne.symm h0)
    have hdiv : degSum G cfg ρ r v / potFloor ≤ 1 :=
      (div_le_one potFloor_pos).mpr hle
    exact Real.log_nonpos (div_pos hpos potFloor_pos).le hdiv

theorem degPot_one_le (cfg : LocalConfig) (hΔ : ∀ u, G.degree u ≤ cfg.maxDeg)
    (ρ : RandTape V cfg) (v : V) :
    degPot G cfg ρ v 1 ≤ 9 * Real.log 2 := by
  unfold degPot
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine max_le (by linarith) ?_
  by_cases h0 : degSum G cfg ρ 1 v = 0
  · rw [h0, zero_div, Real.log_zero]; linarith
  · have hpos : 0 < degSum G cfg ρ 1 v :=
      lt_of_le_of_ne (degSum_nonneg G cfg ρ 1 v) (Ne.symm h0)
    have hhalf := degSum_one_le_half G cfg hΔ ρ v
    have hbound : degSum G cfg ρ 1 v / potFloor ≤ (2 : ℝ) ^ 9 := by
      rw [div_le_iff₀ potFloor_pos, potFloor_eq, deltaConst_eq]
      linarith
    calc Real.log (degSum G cfg ρ 1 v / potFloor)
        ≤ Real.log ((2 : ℝ) ^ 9) := Real.log_le_log (div_pos hpos potFloor_pos) hbound
      _ = 9 * Real.log 2 := by rw [Real.log_pow]; norm_num

theorem degPot_step_le_log_two (cfg : LocalConfig) (ρ : RandTape V cfg) (v : V)
    {r : ℕ} (hr : 1 ≤ r) :
    degPot G cfg ρ v (r + 1) - degPot G cfg ρ v r ≤ Real.log 2 := by
  by_cases hle : degSum G cfg ρ (r + 1) v ≤ potFloor
  · rw [degPot_eq_zero_of_le G cfg ρ v (r + 1) hle]
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith [degPot_nonneg G cfg ρ v r]
  · push Not at hle
    have h2 := degSum_succ_le_two_mul G cfg ρ hr v
    have hpos_r : 0 < degSum G cfg ρ r v := by linarith [potFloor_pos]
    have hpos_r1 : 0 < degSum G cfg ρ (r + 1) v := lt_trans potFloor_pos hle
    have h1lt : 1 < degSum G cfg ρ (r + 1) v / potFloor := (one_lt_div potFloor_pos).mpr hle
    have hpot1 : degPot G cfg ρ v (r + 1) = Real.log (degSum G cfg ρ (r + 1) v / potFloor) :=
      max_eq_right (Real.log_nonneg h1lt.le)
    have hlog_le : Real.log (degSum G cfg ρ (r + 1) v / potFloor) ≤
        Real.log 2 + Real.log (degSum G cfg ρ r v / potFloor) := by
      calc Real.log (degSum G cfg ρ (r + 1) v / potFloor)
          ≤ Real.log (2 * (degSum G cfg ρ r v / potFloor)) := by
            apply Real.log_le_log (div_pos hpos_r1 potFloor_pos)
            rw [← mul_div_assoc]
            exact div_le_div_of_nonneg_right h2 potFloor_pos.le
        _ = Real.log 2 + Real.log (degSum G cfg ρ r v / potFloor) :=
            Real.log_mul (by norm_num) (div_pos hpos_r potFloor_pos).ne'
    have hpot0 : Real.log (degSum G cfg ρ r v / potFloor) ≤ degPot G cfg ρ v r := le_max_right _ _
    linarith

theorem degPot_step_le_zero_of_low [DecidableEq V] (cfg : LocalConfig) (ρ : RandTape V cfg) (v : V)
    {r : ℕ} (hr : 1 ≤ r) (hlow : degSum G cfg ρ r v ≤ 3 * deltaConst)
    (hnot2 : ¬ IsType2GoodRound G cfg ρ r v) (hnotup : ¬ IsWrongUpEvent G cfg ρ r v) :
    degPot G cfg ρ v (r + 1) - degPot G cfg ρ v r ≤ 0 := by
  have hnext : degSum G cfg ρ (r + 1) v ≤ potFloor := by
    by_cases hδ : degSum G cfg ρ r v ≤ deltaConst
    · have h2 := degSum_succ_le_two_mul G cfg ρ hr v
      rw [potFloor_eq]
      linarith [deltaConst_pos]
    · push Not at hδ
      rw [isWrongUpEvent_iff] at hnotup
      have h7 : degSum G cfg ρ (r + 1) v ≤ (7 / 10 : ℝ) * degSum G cfg ρ r v := by
        by_contra hgt
        push Not at hgt
        exact hnotup ⟨hδ.le, hnot2, hgt⟩
      rw [potFloor_eq]
      linarith
  rw [degPot_eq_zero_of_le G cfg ρ v (r + 1) hnext]
  linarith [degPot_nonneg G cfg ρ v r]

theorem degPot_step_le_neg_half_log_two [DecidableEq V] (cfg : LocalConfig) (ρ : RandTape V cfg)
    (v : V)
    {r : ℕ} (hhigh : 3 * deltaConst < degSum G cfg ρ r v)
    (hnot2 : ¬ IsType2GoodRound G cfg ρ r v) (hnotup : ¬ IsWrongUpEvent G cfg ρ r v) :
    degPot G cfg ρ v (r + 1) - degPot G cfg ρ v r ≤ -(1 / 2 : ℝ) * Real.log 2 := by
  have hδ : deltaConst ≤ degSum G cfg ρ r v := by linarith [deltaConst_pos]
  rw [isWrongUpEvent_iff] at hnotup
  have h7 : degSum G cfg ρ (r + 1) v ≤ (7 / 10 : ℝ) * degSum G cfg ρ r v := by
    by_contra hgt
    push Not at hgt
    exact hnotup ⟨hδ, hnot2, hgt⟩
  have hhalf_log : (1 / 2 : ℝ) * Real.log 2 ≤ Real.log (10 / 7 : ℝ) := by
    have hsq : Real.log 2 ≤ 2 * Real.log (10 / 7 : ℝ) := by
      have hpow : 2 * Real.log (10 / 7 : ℝ) = Real.log ((10 / 7 : ℝ) ^ 2) := by
        rw [Real.log_pow]; norm_num
      rw [hpow]
      exact Real.log_le_log (by norm_num) (by norm_num)
    linarith
  have hgt_fl : potFloor < degSum G cfg ρ r v := by
    rw [potFloor_eq]; linarith [deltaConst_pos]
  have hpos_r : 0 < degSum G cfg ρ r v := lt_trans potFloor_pos hgt_fl
  have hpot_r : degPot G cfg ρ v r = Real.log (degSum G cfg ρ r v / potFloor) :=
    max_eq_right (Real.log_nonneg ((one_lt_div potFloor_pos).mpr hgt_fl).le)
  by_cases hle : degSum G cfg ρ (r + 1) v ≤ potFloor
  · rw [degPot_eq_zero_of_le G cfg ρ v (r + 1) hle, hpot_r]
    have hge : Real.log (10 / 7 : ℝ) ≤ Real.log (degSum G cfg ρ r v / potFloor) := by
      apply Real.log_le_log (by norm_num)
      rw [le_div_iff₀ potFloor_pos, potFloor_eq]
      linarith
    linarith
  · push Not at hle
    have hpos_r1 : 0 < degSum G cfg ρ (r + 1) v := lt_trans potFloor_pos hle
    have hpot_r1 : degPot G cfg ρ v (r + 1) = Real.log (degSum G cfg ρ (r + 1) v / potFloor) :=
      max_eq_right (Real.log_nonneg ((one_lt_div potFloor_pos).mpr hle).le)
    rw [hpot_r1, hpot_r, ← Real.log_div (div_pos hpos_r1 potFloor_pos).ne'
      (div_pos hpos_r potFloor_pos).ne']
    have hdiv_eq : (degSum G cfg ρ (r + 1) v / potFloor) / (degSum G cfg ρ r v / potFloor) =
        degSum G cfg ρ (r + 1) v / degSum G cfg ρ r v :=
      div_div_div_cancel_right₀ potFloor_pos.ne' _ _
    rw [hdiv_eq]
    have hlog7 : Real.log (degSum G cfg ρ (r + 1) v / degSum G cfg ρ r v) ≤
        Real.log (7 / 10 : ℝ) := by
      apply Real.log_le_log (div_pos hpos_r1 hpos_r)
      exact (div_le_iff₀ hpos_r).mpr h7
    have hinv : Real.log (7 / 10 : ℝ) = -Real.log (10 / 7 : ℝ) := by
      rw [← Real.log_inv]; norm_num
    linarith

theorem degPot_drop_of_sleep_witness (cfg : LocalConfig) (ρ : RandTape V cfg) (v : V)
    {s t'' a : ℕ} (ha1 : 1 ≤ a) (hat'' : a < t'') (ht''s : t'' ≤ s) (hsle : s ≤ t'' + (t'' - a))
    (hlow : degSum G cfg ρ s v ≤ 3 * deltaConst)
    (hhigh : (2 : ℝ) ^ (3 * (t'' - a)) < degSum G cfg ρ a v) :
    degPot G cfg ρ v (s + 1) - degPot G cfg ρ v a ≤
      -(((s - a + 1 : ℕ) : ℝ) * Real.log 2) := by
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hpot_s1 : degPot G cfg ρ v (s + 1) ≤ 2 * Real.log 2 := by
    unfold degPot
    refine max_le (by linarith) ?_
    by_cases h0 : degSum G cfg ρ (s + 1) v = 0
    · rw [h0, zero_div, Real.log_zero]; linarith
    · have hpos : 0 < degSum G cfg ρ (s + 1) v :=
        lt_of_le_of_ne (degSum_nonneg G cfg ρ (s + 1) v) (Ne.symm h0)
      have h2 := degSum_succ_le_two_mul G cfg ρ (by omega : 1 ≤ s) v
      have hdiv : degSum G cfg ρ (s + 1) v / potFloor ≤ (2 : ℝ) ^ 2 := by
        rw [div_le_iff₀ potFloor_pos, potFloor_eq]
        linarith [deltaConst_pos]
      calc Real.log (degSum G cfg ρ (s + 1) v / potFloor)
          ≤ Real.log ((2 : ℝ) ^ 2) := Real.log_le_log (div_pos hpos potFloor_pos) hdiv
        _ = 2 * Real.log 2 := by rw [Real.log_pow]; norm_num
  have hpot_a : (((3 * (t'' - a) + 9 : ℕ) : ℝ) * Real.log 2) ≤ degPot G cfg ρ v a := by
    have hfl : potFloor ≤ ((2 : ℝ)⁻¹) ^ 9 := by
      rw [potFloor_eq, deltaConst_eq]; norm_num
    have hdiv : (2 : ℝ) ^ (3 * (t'' - a) + 9) ≤ degSum G cfg ρ a v / potFloor := by
      rw [le_div_iff₀ potFloor_pos]
      calc (2 : ℝ) ^ (3 * (t'' - a) + 9) * potFloor
          ≤ (2 : ℝ) ^ (3 * (t'' - a) + 9) * ((2 : ℝ)⁻¹) ^ 9 :=
            mul_le_mul_of_nonneg_left hfl (by positivity)
        _ = (2 : ℝ) ^ (3 * (t'' - a)) := by
            rw [pow_add, mul_assoc, ← mul_pow]; norm_num
        _ ≤ degSum G cfg ρ a v := hhigh.le
    calc (((3 * (t'' - a) + 9 : ℕ) : ℝ) * Real.log 2)
        = Real.log ((2 : ℝ) ^ (3 * (t'' - a) + 9)) := by rw [Real.log_pow]
      _ ≤ Real.log (degSum G cfg ρ a v / potFloor) :=
          Real.log_le_log (by positivity) hdiv
      _ ≤ degPot G cfg ρ v a := le_max_right _ _
  have hlen : s - a + 1 + 2 ≤ 3 * (t'' - a) + 9 := by omega
  have hcast : ((s - a + 1 : ℕ) : ℝ) + 2 ≤ ((3 * (t'' - a) + 9 : ℕ) : ℝ) := by
    exact_mod_cast hlen
  nlinarith

/-- `ℱ_{t-1}`-measurable predicate: `v` had an ancestor `a ∈ [1, t - 1]` with
`d_a(v) > 2 ^ (3 * (t - a))` (the `t'' = t` case of `HasNonMistakeSleepWitness`). -/
def HasOwnHighPastDeg (cfg : LocalConfig) (ρ : RandTape V cfg) (t : ℕ) (v : V) : Prop :=
  ∃ a ∈ Finset.Icc 1 (t - 1), (2 : ℝ) ^ (3 * (t - a)) < degSum G cfg ρ a v

theorem hasOwnHighPastDeg_imp_sleepWitness (cfg : LocalConfig) (ρ : RandTape V cfg) {t : ℕ}
    (ht1 : 1 ≤ t) (v : V) (h : HasOwnHighPastDeg G cfg ρ t v) :
    HasNonMistakeSleepWitness G cfg ρ t v := by
  obtain ⟨a, ha, hdeg⟩ := h
  exact (hasNonMistakeSleepWitness_iff G cfg ρ t v).mpr
    ⟨t, Finset.mem_Icc.mpr ⟨ht1, le_rfl⟩, a, ha, by omega, hdeg⟩

theorem hasOwnHighPastDeg_iff_of_rand_agree (cfg : LocalConfig) {ρ₁ ρ₂ : RandTape V cfg} {t : ℕ}
    (hagree : ∀ u s, 1 ≤ s → s ≤ t - 1 → randVal ρ₁ u s = randVal ρ₂ u s) (v : V) :
    HasOwnHighPastDeg G cfg ρ₁ t v ↔ HasOwnHighPastDeg G cfg ρ₂ t v := by
  unfold HasOwnHighPastDeg
  refine exists_congr fun a => and_congr_right fun ha => ?_
  have ha2 : a ≤ t - 1 := (Finset.mem_Icc.mp ha).2
  rw [degSum_eq_of_rand_agree G cfg (fun u s hs1 hs2 => hagree u s hs1 (by omega)) v]

/-- `ℱ_{t-1}`-measurable Type-1 good step for `v`: `pShift = 1`, `d_t(v) ≤ C_δ`, not pre-sleeping,
and no own high past degree (which ensures `Pr[ownSleeping t v = true | ℱ_{t-1}] ≤ δ^5`). -/
def IsType1GoodStep (cfg : LocalConfig) (ρ : RandTape V cfg) (t : ℕ) (v : V) : Prop :=
  (localState G cfg ρ (t - 1) v).pShift = 1 ∧
    degSum G cfg ρ t v ≤ heavyConst ∧
    ¬ PreSleeping G cfg ρ t v ∧
    ¬ HasOwnHighPastDeg G cfg ρ t v

/-- `ℱ_{t-1}`-measurable good step for `v`: either a Type-1 good step or a Type-2 good round. -/
def IsGoodStep [DecidableEq V] (cfg : LocalConfig) (ρ : RandTape V cfg) (t : ℕ) (v : V) : Prop :=
  IsType1GoodStep G cfg ρ t v ∨ IsType2GoodRound G cfg ρ t v

/-- Boolean indicator of `IsGoodStep G cfg ρ t v`. -/
noncomputable def goodStepBool [DecidableEq V] (cfg : LocalConfig) (ρ : RandTape V cfg) (t : ℕ)
    (v : V) : Bool :=
  @decide (IsGoodStep G cfg ρ t v) (Classical.propDecidable _)

theorem goodStepBool_eq_true_iff [DecidableEq V] (cfg : LocalConfig) (ρ : RandTape V cfg) (t : ℕ)
    (v : V) :
    goodStepBool G cfg ρ t v = true ↔ IsGoodStep G cfg ρ t v := by
  unfold goodStepBool
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

theorem goodStepBool_eq_of_rand_agree [DecidableEq V] (cfg : LocalConfig) {ρ₁ ρ₂ : RandTape V cfg}
    {t : ℕ}
    (hagree : ∀ u s, 1 ≤ s → s ≤ t - 1 → randVal ρ₁ u s = randVal ρ₂ u s) (v : V) :
    goodStepBool G cfg ρ₁ t v = goodStepBool G cfg ρ₂ t v := by
  apply Bool.eq_iff_iff.mpr
  rw [goodStepBool_eq_true_iff, goodStepBool_eq_true_iff]
  unfold IsGoodStep IsType1GoodStep
  have hst := localState_eq_of_rand_agree G cfg hagree (t - 1) le_rfl v
  rw [hst.2.1, degSum_eq_of_rand_agree G cfg hagree v,
    preSleeping_iff_of_rand_agree G cfg hagree v,
    hasOwnHighPastDeg_iff_of_rand_agree G cfg hagree v,
    isType2GoodRound_iff_of_rand_agree G cfg hagree v]

/-- Vertex `v` has been removed (either `v` or a neighbor `w ∈ Γ(v)` joined `I`) by round `t`. -/
def IsRemovedBy (cfg : LocalConfig) (ρ : RandTape V cfg) (t : ℕ) (v : V) : Prop :=
  ∃ r ∈ Finset.Icc 1 t,
    joinedInRound G cfg ρ r v = true ∨
      ∃ w ∈ G.neighborFinset v, joinedInRound G cfg ρ r w = true

/-- Boolean indicator of `IsRemovedBy G cfg ρ t v`. -/
noncomputable def removedByBool (cfg : LocalConfig) (ρ : RandTape V cfg) (t : ℕ) (v : V) : Bool :=
  @decide (IsRemovedBy G cfg ρ t v) (Classical.propDecidable _)

theorem removedByBool_eq_true_iff (cfg : LocalConfig) (ρ : RandTape V cfg) (t : ℕ) (v : V) :
    removedByBool G cfg ρ t v = true ↔ IsRemovedBy G cfg ρ t v := by
  unfold removedByBool
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

theorem removedByBool_zero (cfg : LocalConfig) (ρ : RandTape V cfg) (v : V) :
    removedByBool G cfg ρ 0 v = false := by
  rw [← Bool.not_eq_true, removedByBool_eq_true_iff]
  rintro ⟨r, hr, _⟩
  simp at hr

theorem isRemovedBy_mono (cfg : LocalConfig) (ρ : RandTape V cfg) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂)
    {v : V} (hr : IsRemovedBy G cfg ρ t₁ v) : IsRemovedBy G cfg ρ t₂ v := by
  obtain ⟨r, hrm, hjoin⟩ := hr
  rw [Finset.mem_Icc] at hrm
  exact ⟨r, Finset.mem_Icc.mpr ⟨hrm.1, hrm.2.trans h⟩, hjoin⟩

theorem mem_uncoveredSet_iff_not_isRemovedBy [DecidableEq V] (cfg : LocalConfig)
    (ρ : RandTape V cfg) (v : V) :
    v ∈ uncoveredSet G cfg ρ ↔ ¬ IsRemovedBy G cfg ρ cfg.rounds v := by
  rw [mem_uncoveredSet, mem_localIndepSet, mem_graphNbrhd]
  unfold IsRemovedBy
  constructor
  · rintro ⟨hnotI, hnotN⟩ ⟨r, hr, hv | ⟨w, hw, hjw⟩⟩
    · exact hnotI ⟨r, hr, hv⟩
    · exact hnotN ⟨w, (mem_localIndepSet G cfg ρ w).mpr ⟨r, hr, hjw⟩,
        (G.mem_neighborFinset v w).mp hw⟩
  · intro hnot
    refine ⟨fun ⟨r, hr, hv⟩ => hnot ⟨r, hr, Or.inl hv⟩, fun ⟨w, hwI, hadj⟩ => ?_⟩
    obtain ⟨r, hr, hjw⟩ := (mem_localIndepSet G cfg ρ w).mp hwI
    exact hnot ⟨r, hr, Or.inr ⟨w, (G.mem_neighborFinset v w).mpr hadj, hjw⟩⟩

theorem dead_false_of_not_isRemovedBy (cfg : LocalConfig) (ρ : RandTape V cfg) :
    ∀ t v, ¬ IsRemovedBy G cfg ρ t v → (localState G cfg ρ t v).dead = false := by
  intro t
  induction t with
  | zero => intro v _; exact localState_zero_dead G cfg ρ v
  | succ t ih =>
    intro v hnot
    have hnot_t : ¬ IsRemovedBy G cfg ρ t v := fun h => hnot (isRemovedBy_mono G cfg ρ (by omega) h)
    have hd_t : (localState G cfg ρ t v).dead = false := ih v hnot_t
    have hj_f : joinedInRound G cfg ρ (t + 1) v = false := by
      cases h : joinedInRound G cfg ρ (t + 1) v
      · rfl
      · exact absurd ⟨t + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, Or.inl h⟩ hnot
    have hd1_f : isDeadAfterStep1 G cfg ρ (t + 1) v = false := by
      cases h : isDeadAfterStep1 G cfg ρ (t + 1) v
      · rfl
      · exfalso
        rw [isDeadAfterStep1_eq_true_iff, Nat.add_sub_cancel, hd_t] at h
        rcases h with h0 | ⟨_, r, hr, u, hu, hju⟩
        · cases h0
        · rw [Finset.mem_Icc] at hr
          exact hnot ⟨r, Finset.mem_Icc.mpr ⟨hr.1, by omega⟩,
            Or.inr ⟨u, relNbrs_subset_neighborFinset G cfg ρ t v r hu, hju⟩⟩
    rw [dead_round_eq G cfg ρ (by omega) v, hd1_f, hj_f]
    rfl

theorem not_isSecretlyDead_of_not_isRemovedBy (cfg : LocalConfig) (ρ : RandTape V cfg)
    (t : ℕ) (v : V) (hnot : ¬ IsRemovedBy G cfg ρ t v) :
    ¬ IsSecretlyDead G cfg ρ (t + 1) v := by
  intro hsec
  rw [isSecretlyDead_iff, Nat.add_sub_cancel] at hsec
  obtain ⟨r, hr, u, hu, hju⟩ := hsec
  exact hnot ⟨r, hr, Or.inr ⟨u, hu, hju⟩⟩

theorem removedByBool_eq_of_rand_agree (cfg : LocalConfig) {ρ₁ ρ₂ : RandTape V cfg} {t : ℕ}
    (hagree : ∀ u s, 1 ≤ s → s ≤ t → randVal ρ₁ u s = randVal ρ₂ u s) (v : V) :
    removedByBool G cfg ρ₁ t v = removedByBool G cfg ρ₂ t v := by
  have hst := localState_eq_of_rand_agree G cfg hagree
  apply Bool.eq_iff_iff.mpr
  rw [removedByBool_eq_true_iff, removedByBool_eq_true_iff]
  unfold IsRemovedBy
  refine exists_congr fun r => and_congr_right fun hr => ?_
  have hrle : r ≤ t := (Finset.mem_Icc.mp hr).2
  refine or_congr ?_ (exists_congr fun w => and_congr_right fun _ => ?_)
  · rw [joinedInRound_eq, joinedInRound_eq, (hst r hrle v).2.2.1 r hrle]
  · rw [joinedInRound_eq, joinedInRound_eq, (hst r hrle w).2.2.1 r hrle]

theorem removedByBool_spliceRoundOn_eq_of_agree [DecidableEq V] (cfg : LocalConfig)
    (ρ : RandTape V cfg)
    (S : Finset V) {t : ℕ} (ht : t < cfg.rounds) {v : V} {s₁ s₂ : RoundSlice V cfg}
    (hagree : ∀ u ∈ ball2 G v, s₁ u = s₂ u) :
    removedByBool G cfg (spliceRoundOn ρ S ⟨t, ht⟩ s₁) (t + 1) v =
      removedByBool G cfg (spliceRoundOn ρ S ⟨t, ht⟩ s₂) (t + 1) v := by
  have hprev : ∀ x s, 1 ≤ s → s ≤ t →
      randVal (spliceRoundOn ρ S ⟨t, ht⟩ s₁) x s =
        randVal (spliceRoundOn ρ S ⟨t, ht⟩ s₂) x s := fun x s _ hs => by
    rw [randVal_spliceRoundOn_ne_nat _ _ _ _ _ (by omega),
      randVal_spliceRoundOn_ne_nat _ _ _ _ _ (by omega)]
  have hst := localState_eq_of_rand_agree G cfg hprev
  apply Bool.eq_iff_iff.mpr
  rw [removedByBool_eq_true_iff, removedByBool_eq_true_iff]
  unfold IsRemovedBy
  refine exists_congr fun r => and_congr_right fun hr => ?_
  rw [Finset.mem_Icc] at hr
  rcases eq_or_lt_of_le hr.2 with rfl | hlt
  · refine or_congr ?_ (exists_congr fun w => and_congr_right fun hw => ?_)
    · rw [joinedInRound_spliceRoundOn_eq_of_agree G cfg ρ S ht
        (fun u hu => hagree u (ball1_subset_ball2 G v hu))]
    · rw [joinedInRound_spliceRoundOn_eq_of_agree G cfg ρ S ht
        (fun u hu => hagree u (ball1_subset_ball2_of_adj G ((G.mem_neighborFinset v w).mp hw) hu))]
  · have hrle : r ≤ t := by omega
    refine or_congr ?_ (exists_congr fun w => and_congr_right fun _ => ?_)
    · rw [joinedInRound_eq, joinedInRound_eq, (hst r hrle v).2.2.1 r hrle]
    · rw [joinedInRound_eq, joinedInRound_eq, (hst r hrle w).2.2.1 r hrle]

/-- Stopping `N_t(v)` (`ownSleeping t v = true`) implies either `t ∈ mistakeSleepSet t v`
(hence `1 ≤ sleepMistakeLen t v`) or `HasOwnHighPastDeg t v`. -/
theorem ownSleeping_imp_mistake_or_ownHigh (cfg : LocalConfig) (ρ : RandTape V cfg) {t : ℕ}
    (ht1 : 1 ≤ t) (htT : t ≤ cfg.rounds) (v : V) (hown : ownSleeping G cfg ρ t v = true) :
    t ∈ mistakeSleepSet G cfg ρ t v ∨ HasOwnHighPastDeg G cfg ρ t v := by
  rw [ownSleeping_eq] at hown
  have hstop_iff : ∀ k : ℕ, (localState G cfg ρ k v).stopped t = true →
      initStopped G cfg ρ v t = true ∨
        ∃ a ∈ Finset.Icc 1 k, ∃ r,
          (step2ForTarget cfg ρ (fun j u => (localState G cfg ρ j u).dead)
            (fun j u => (localState G cfg ρ (j - 1) u).pShift) a t
            ((localState G cfg ρ (a - 1) v).relNbrs t)
            ((localState G cfg ρ (a - 1) v).stopped t)).2.2 = some r := by
    intro k
    induction k with
    | zero => intro h; rw [localState_zero_stopped] at h; exact Or.inl h
    | succ k ih =>
      intro h
      by_cases hprev : (localState G cfg ρ k v).stopped t = true
      · rcases ih hprev with h0 | ⟨a, ha, r, hsome⟩
        · exact Or.inl h0
        · right
          rw [Finset.mem_Icc] at ha
          exact ⟨a, Finset.mem_Icc.mpr ⟨ha.1, by omega⟩, r, hsome⟩
      · have hprev_f : (localState G cfg ρ k v).stopped t = false :=
          Bool.eq_false_iff.mpr hprev
        rw [localState_succ] at h
        dsimp only at h
        rw [step2ForTarget_eq] at h
        split_ifs at h with hrange
        · rw [hprev_f] at h
          obtain ⟨r, -, hsome⟩ := refineStep2ForRound_exists_some_of_stopped cfg ρ _ _ h
          right
          refine ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, r, ?_⟩
          rw [step2ForTarget_eq, Nat.add_sub_cancel]
          simp only [hrange, hprev_f]
          exact hsome
        · rw [hprev_f] at h; cases h
  rcases hstop_iff (t - 1) hown with hinit | ⟨a, ha, r, hsome⟩
  · rw [initStopped_eq_true_iff] at hinit
    left
    rw [mistakeSleepSet_eq]
    refine Finset.mem_union_left _ ?_
    rw [mem_initSleepSet]
    exact ⟨le_rfl, htT, Or.inl hinit.2.2⟩
  · rw [step2ForTarget_eq] at hsome
    split_ifs at hsome with hrange
    have hspec := refineStep2ForRound_some_spec cfg ρ _ _ hsome
    have hrm := mem_step2Range.mp hspec.1
    have hr1 : 1 ≤ r := hrm.1
    have hrt : r ≤ t - 1 := by omega
    by_cases hdeg : degSum G cfg ρ r v ≤ (2 : ℝ) ^ (3 * (t - r))
    · left
      rw [mistakeSleepSet_eq]
      refine Finset.mem_union_right _ ?_
      rw [mem_step2MistakeSet]
      refine ⟨le_rfl, htT, r, Finset.mem_Icc.mpr ⟨hr1, hrt⟩, by omega, hdeg, ?_⟩
      have hsub_all :
          (refineStep2ForRound cfg ρ (fun j u => (localState G cfg ρ j u).dead)
            (fun j u => (localState G cfg ρ (j - 1) u).pShift) t (step2Range a t)
            ((localState G cfg ρ (a - 1) v).relNbrs t,
              (localState G cfg ρ (a - 1) v).stopped t)).1 ⊆
          (G.neighborFinset v).filter fun u =>
            (localState G cfg ρ (r - 1) u).dead = false ∧
              belowDyadic cfg (randVal ρ u t) (localState G cfg ρ (r - 1) u).pShift
                (t - r) = true := by
        have hgen : ∀ (rs : List ℕ) (cs : Finset V) (cst : Bool),
            cs ⊆ G.neighborFinset v →
            (refineStep2ForRound cfg ρ (fun j u => (localState G cfg ρ j u).dead)
              (fun j u => (localState G cfg ρ (j - 1) u).pShift) t rs (cs, cst)).2.2 =
              some r →
            (refineStep2ForRound cfg ρ (fun j u => (localState G cfg ρ j u).dead)
              (fun j u => (localState G cfg ρ (j - 1) u).pShift) t rs (cs, cst)).1 ⊆
            (G.neighborFinset v).filter fun u =>
              (localState G cfg ρ (r - 1) u).dead = false ∧
                belowDyadic cfg (randVal ρ u t) (localState G cfg ρ (r - 1) u).pShift
                  (t - r) = true := by
          intro rs
          induction rs with
          | nil => intro cs cst _ h; rw [refineStep2ForRound_nil] at h; cases h
          | cons x rs ih =>
            intro cs cst hcs h
            rw [refineStep2ForRound_cons] at h ⊢
            cases cst with
            | true => simp at h
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
              split_ifs at h ⊢ with hcard
              · injection h with hxr
                subst hxr
                intro u hu
                rw [Finset.mem_filter] at hu ⊢
                simp only [Bool.and_eq_true, Bool.not_eq_true'] at hu
                refine ⟨hcs hu.1, ?_, hu.2.2⟩
                cases hd : (localState G cfg ρ (x - 1) u).dead
                · rfl
                · exfalso
                  have := dead_mono G cfg ρ (Nat.sub_le x 1) hd
                  rw [hu.2.1] at this; cases this
              · exact ih _ false ((Finset.filter_subset _ _).trans hcs) h
        exact hgen _ _ _ (relNbrs_subset_neighborFinset G cfg ρ (a - 1) v t) hsome
      exact hspec.2.2.2.trans_le (Finset.card_le_card hsub_all)
    · right
      exact ⟨r, Finset.mem_Icc.mpr ⟨hr1, hrt⟩, lt_of_not_ge hdeg⟩

/-- Conditional removal lower bound in any `IsGoodStep` round: if `¬ IsRemovedBy t v` and
`IsGoodStep (t + 1) v`, then `Pr[IsRemovedBy (t + 1) v | ℱ_t] ≥ q_good = δ⁴ / 160` for any
`S ⊇ ball2 G v`. -/
theorem prob_removedBy_ge_of_goodStep [DecidableEq V] (cfg : LocalConfig)
    (hΔ : ∀ u, G.degree u ≤ cfg.maxDeg) (hK : threshKConst ≤ cfg.threshK)
    (ρ : RandTape V cfg) (S : Finset V) {t : ℕ} (ht : t < cfg.rounds) {v : V}
    (hS : ball2 G v ⊆ S) (hnotrem : ¬ IsRemovedBy G cfg ρ t v)
    (hgood : IsGoodStep G cfg ρ (t + 1) v) :
    goodStepProbConst ≤
      prob (roundSlicePMF V cfg)
        {slice | removedByBool G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) v = true} := by
  have hprev : ∀ slice x s, 1 ≤ s → s ≤ t →
      randVal (spliceRoundOn ρ S ⟨t, ht⟩ slice) x s = randVal ρ x s := fun slice x s _ hs =>
    randVal_spliceRoundOn_ne_nat ρ S ht slice x (by omega)
  rcases hgood with ⟨hp1, hdeg, hnpre, hnhigh⟩ | hgood2
  · rw [Nat.add_sub_cancel] at hp1
    have halive := dead_false_of_not_isRemovedBy G cfg ρ t v hnotrem
    have hnotsec := not_isSecretlyDead_of_not_isRemovedBy G cfg ρ t v hnotrem
    have hslp_le : prob (roundSlicePMF V cfg)
        {slice | ownSleeping G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) v = true} ≤
        deltaConst ^ 5 := by
      have hsub :
          {slice : RoundSlice V cfg |
            ownSleeping G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) v = true} ⊆
          {slice | 1 ≤ sleepMistakeLen G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) v} := by
        intro slice hown
        dsimp only [Set.mem_ofPred_eq] at hown ⊢
        have hnhigh' : ¬ HasOwnHighPastDeg G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) v := by
          rw [hasOwnHighPastDeg_iff_of_rand_agree G cfg
            (fun x a ha1 ha2 => hprev slice x a ha1 (by omega)) v]
          exact hnhigh
        rcases ownSleeping_imp_mistake_or_ownHigh G cfg _ (by omega) ht v hown with hmem | hhi
        · rw [sleepMistakeLen_eq]
          exact Finset.card_pos.mpr ⟨t + 1, hmem⟩
        · exact absurd hhi hnhigh'
      refine (prob_mono _ hsub).trans ((prob_sleepMistakeLen_ge G cfg hΔ hK ρ S ht
        ((neighborFinset_subset_ball2 G v).trans hS) le_rfl).trans ?_)
      have hexp1 : Real.exp (-(2 : ℝ) * ((1 : ℕ) : ℝ)) ≤ 1 := by
        rw [Real.exp_le_one_iff]; norm_num
      have hd5 : 0 ≤ deltaConst ^ 5 := pow_nonneg deltaConst_pos.le 5
      calc (deltaConst ^ 5 / 16) * Real.exp (-(2 : ℝ) * ((1 : ℕ) : ℝ))
          ≤ (deltaConst ^ 5 / 16) * 1 := mul_le_mul_of_nonneg_left hexp1 (by linarith)
        _ ≤ deltaConst ^ 5 := by linarith
    have hjoin := claim_2_11_good_round_type1 G cfg ρ S ht
      ((ball1_subset_ball2 G v).trans hS) halive hnotsec hnpre hp1 hdeg hslp_le
    have hsub :
        {slice : RoundSlice V cfg |
          joinedInRound G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) v = true} ⊆
        {slice | removedByBool G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) v = true} := by
      intro slice hj
      exact (removedByBool_eq_true_iff G cfg _ _ _).mpr
        ⟨t + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, Or.inl hj⟩
    have hconst : goodStepProbConst ≤ deltaConst ^ 2 / 3 := by
      rw [goodStepProbConst_eq, deltaConst_eq]; norm_num
    exact hconst.trans (hjoin.trans (prob_mono _ hsub))
  · have hnbr := claim_2_12_good_round_type2_uncond G cfg ρ S ht hS hgood2
    have hsub :
        {slice : RoundSlice V cfg | ∃ w ∈ G.neighborFinset v,
          joinedInRound G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) w = true} ⊆
        {slice | removedByBool G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) v = true} := by
      intro slice ⟨w, hw, hj⟩
      exact (removedByBool_eq_true_iff G cfg _ _ _).mpr
        ⟨t + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, Or.inr ⟨w, hw, hj⟩⟩
    rw [goodStepProbConst_eq]
    exact hnbr.trans (prob_mono _ hsub)

/-! ### 3. Deterministic Accounting: Many Good Steps Unless Bad Events Occur -/

/-- **Deterministic accounting for Lemma 2.13**: if `5 * (cfg.initShift + 36) ≤ cfg.rounds`, then
for every tape `ρ`, either `|{IsMistakenRound}| ≥ δ T`, or `|{wrongMoveBool}| ≥ 20 δ T`, or
`|{wrongDown3Bool}| ≥ 6 δ T`, or `|{goodStepBool}| ≥ 0.1 T`. -/
theorem deterministic_many_good_rounds [DecidableEq V] (cfg : LocalConfig)
    (hΔ : ∀ u, G.degree u ≤ cfg.maxDeg) (hT : 5 * (cfg.initShift + 36) ≤ cfg.rounds)
    (ρ : RandTape V cfg) (v : V) :
    deltaConst * (cfg.rounds : ℝ) ≤
      (((Finset.Icc 1 cfg.rounds).filter (fun s =>
        @decide (IsMistakenRound G cfg ρ s v) (Classical.propDecidable _))).card : ℝ) ∨
    20 * deltaConst * (cfg.rounds : ℝ) ≤
      (((Finset.Icc 1 cfg.rounds).filter (fun r => wrongMoveBool G cfg ρ r v = true)).card : ℝ) ∨
    6 * deltaConst * (cfg.rounds : ℝ) ≤
      (((Finset.Icc 1 cfg.rounds).filter (fun r => wrongDown3Bool G cfg ρ r v = true)).card : ℝ) ∨
    (1 / 10 : ℝ) * (cfg.rounds : ℝ) ≤
      (((Finset.Icc 1 cfg.rounds).filter (fun r => goodStepBool G cfg ρ r v = true)).card : ℝ) := by
  classical
  set T := cfg.rounds
  let Bmis := (Finset.Icc 1 T).filter fun s =>
    @decide (IsMistakenRound G cfg ρ s v) (Classical.propDecidable _)
  let Wmov := (Finset.Icc 1 T).filter fun r => wrongMoveBool G cfg ρ r v = true
  let Wdown3 := (Finset.Icc 1 T).filter fun r => wrongDown3Bool G cfg ρ r v = true
  let GoodSteps := (Finset.Icc 1 T).filter fun r => goodStepBool G cfg ρ r v = true
  let G2 := (Finset.Icc 1 T).filter fun r =>
    @decide (IsType2GoodRound G cfg ρ r v) (Classical.propDecidable _)
  let Wup := (Finset.Icc 1 T).filter fun r =>
    @decide (IsWrongUpEvent G cfg ρ r v) (Classical.propDecidable _)
  let High := (Finset.Icc 1 T).filter fun r =>
    @decide (3 * deltaConst < degSum G cfg ρ r v ∧
      ¬ IsType2GoodRound G cfg ρ r v ∧ ¬ IsWrongUpEvent G cfg ρ r v) (Classical.propDecidable _)
  let SlowWit := (Finset.Icc 1 T).filter fun r =>
    @decide (degSum G cfg ρ r v ≤ 3 * deltaConst ∧ HasNonMistakeSleepWitness G cfg ρ r v)
      (Classical.propDecidable _)
  by_contra hnone
  push Not at hnone
  obtain ⟨hBmis, hWmov, hWdown3, hGood⟩ := hnone
  have hWup_le : Wup.card ≤ Wmov.card := by
    refine Finset.card_le_card fun r hr => ?_
    rw [Finset.mem_filter] at hr ⊢
    have hup : IsWrongUpEvent G cfg ρ r v :=
      (@decide_eq_true_iff _ (Classical.propDecidable _)).mp hr.2
    exact ⟨hr.1, (wrongMoveBool_eq_true_iff G cfg ρ r v).mpr (Or.inr hup)⟩
  have hG2_le : G2.card ≤ GoodSteps.card := by
    refine Finset.card_le_card fun r hr => ?_
    rw [Finset.mem_filter] at hr ⊢
    have hg2 : IsType2GoodRound G cfg ρ r v :=
      (@decide_eq_true_iff _ (Classical.propDecidable _)).mp hr.2
    exact ⟨hr.1, (goodStepBool_eq_true_iff G cfg ρ r v).mpr (Or.inr hg2)⟩
  -- Step 1: Greedy disjoint interval cover for `SlowWit`
  let leftEnd (s : ℕ) : ℕ :=
    if h : HasNonMistakeSleepWitness G cfg ρ s v then
      let t'' := Classical.choose ((hasNonMistakeSleepWitness_iff G cfg ρ s v).mp h)
      let ht'' := Classical.choose_spec ((hasNonMistakeSleepWitness_iff G cfg ρ s v).mp h)
      Classical.choose ht''.2
    else s
  have hdrop : ∀ s ∈ SlowWit, 1 ≤ leftEnd s ∧ leftEnd s ≤ s ∧
      degPot G cfg ρ v (s + 1) - degPot G cfg ρ v (leftEnd s) ≤
        -(((s - leftEnd s + 1 : ℕ) : ℝ) * Real.log 2) := by
    intro s hs
    rw [Finset.mem_filter] at hs
    have ⟨hlow, hwit⟩ := (@decide_eq_true_iff _ (Classical.propDecidable _)).mp hs.2
    have hleft : leftEnd s =
        Classical.choose (Classical.choose_spec
          ((hasNonMistakeSleepWitness_iff G cfg ρ s v).mp hwit)).2 := by
      simp only [leftEnd, hwit, ↓reduceDIte]
    set t'' := Classical.choose ((hasNonMistakeSleepWitness_iff G cfg ρ s v).mp hwit)
    have ht'' := Classical.choose_spec ((hasNonMistakeSleepWitness_iff G cfg ρ s v).mp hwit)
    set a := Classical.choose ht''.2
    have ha := Classical.choose_spec ht''.2
    rw [Finset.mem_Icc] at ht'' ha
    have ha1 : 1 ≤ a := ha.1.1
    have hat'' : a < t'' := by omega
    have ht''s : t'' ≤ s := ht''.1.2
    rw [hleft]
    exact ⟨ha1, by omega,
      degPot_drop_of_sleep_witness G cfg ρ v ha1 hat'' ht''s ha.2.1 hlow ha.2.2⟩
  obtain ⟨U, hSlowU, hUIcc, hsumU⟩ :=
    greedy_disjoint_interval_cover (degPot G cfg ρ v) leftEnd (Real.log 2) T SlowWit
      (Finset.filter_subset _ _) hdrop
  -- Step 2: Telescope `degPot` across `Icc 1 T` to bound `|U| + (1/2) * |High \ U|`
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have htele : -(9 * Real.log 2) ≤
      ∑ r ∈ Finset.Icc 1 T, (degPot G cfg ρ v (r + 1) - degPot G cfg ρ v r) := by
    rw [sum_Icc_sub_succ (degPot G cfg ρ v) (by omega : 1 ≤ T)]
    linarith [degPot_nonneg G cfg ρ v (T + 1), degPot_one_le G cfg hΔ ρ v]
  let High' := High \ U
  let Inc := (G2 ∪ Wup) \ (U ∪ High')
  let Rest := Finset.Icc 1 T \ (U ∪ High' ∪ Inc)
  have hsub_all : U ∪ High' ∪ Inc ⊆ Finset.Icc 1 T := by
    intro r hr
    rcases Finset.mem_union.mp hr with h1 | h2
    · rcases Finset.mem_union.mp h1 with hu | hh
      · exact hUIcc hu
      · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hh).1).1
    · rcases Finset.mem_union.mp (Finset.mem_sdiff.mp h2).1 with hg | hw
      · exact (Finset.mem_filter.mp hg).1
      · exact (Finset.mem_filter.mp hw).1
  have hpart :
      ∑ r ∈ Finset.Icc 1 T, (degPot G cfg ρ v (r + 1) - degPot G cfg ρ v r) =
      (∑ r ∈ U, (degPot G cfg ρ v (r + 1) - degPot G cfg ρ v r)) +
      (∑ r ∈ High', (degPot G cfg ρ v (r + 1) - degPot G cfg ρ v r)) +
      (∑ r ∈ Inc, (degPot G cfg ρ v (r + 1) - degPot G cfg ρ v r)) +
      (∑ r ∈ Rest, (degPot G cfg ρ v (r + 1) - degPot G cfg ρ v r)) := by
    have hd1 : Disjoint U High' := disjoint_sdiff_self_right
    have hd2 : Disjoint (U ∪ High') Inc := disjoint_sdiff_self_right
    have hd3 : Disjoint (U ∪ High' ∪ Inc) Rest := disjoint_sdiff_self_right
    have hunion : U ∪ High' ∪ Inc ∪ Rest = Finset.Icc 1 T := Finset.union_sdiff_of_subset hsub_all
    rw [← hunion, Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1]
  have hsumHigh' : ∑ r ∈ High', (degPot G cfg ρ v (r + 1) - degPot G cfg ρ v r) ≤
      -(1 / 2 : ℝ) * (High'.card : ℝ) * Real.log 2 := by
    have hpt : ∀ r ∈ High', degPot G cfg ρ v (r + 1) - degPot G cfg ρ v r ≤
        -(1 / 2 : ℝ) * Real.log 2 := by
      intro r hr
      have hh := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hr).1).2
      have ⟨hhi, hn2, hnup⟩ := (@decide_eq_true_iff _ (Classical.propDecidable _)).mp hh
      exact degPot_step_le_neg_half_log_two G cfg ρ v hhi hn2 hnup
    calc ∑ r ∈ High', (degPot G cfg ρ v (r + 1) - degPot G cfg ρ v r)
        ≤ ∑ _r ∈ High', (-(1 / 2 : ℝ) * Real.log 2) := Finset.sum_le_sum hpt
      _ = -(1 / 2 : ℝ) * (High'.card : ℝ) * Real.log 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hsumInc : ∑ r ∈ Inc, (degPot G cfg ρ v (r + 1) - degPot G cfg ρ v r) ≤
      ((G2.card : ℝ) + (Wup.card : ℝ)) * Real.log 2 := by
    have hpt : ∀ r ∈ Inc, degPot G cfg ρ v (r + 1) - degPot G cfg ρ v r ≤ Real.log 2 :=
      fun r hr => degPot_step_le_log_two G cfg ρ v
        (Finset.mem_Icc.mp (hsub_all (Finset.mem_union_right _ hr))).1
    have hcard_inc : Inc.card ≤ G2.card + Wup.card :=
      (Finset.card_le_card Finset.sdiff_subset).trans (Finset.card_union_le G2 Wup)
    calc ∑ r ∈ Inc, (degPot G cfg ρ v (r + 1) - degPot G cfg ρ v r)
        ≤ ∑ _r ∈ Inc, Real.log 2 := Finset.sum_le_sum hpt
      _ = (Inc.card : ℝ) * Real.log 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((G2.card : ℝ) + (Wup.card : ℝ)) * Real.log 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_inc) hlog2_pos.le
  have hsumRest : ∑ r ∈ Rest, (degPot G cfg ρ v (r + 1) - degPot G cfg ρ v r) ≤ 0 := by
    refine Finset.sum_nonpos fun r hr => ?_
    rw [Finset.mem_sdiff] at hr
    have hrIcc := Finset.mem_Icc.mp hr.1
    have hnot2 : ¬ IsType2GoodRound G cfg ρ r v := by
      intro h2
      have hmem : r ∈ G2 := Finset.mem_filter.mpr ⟨hr.1, decide_eq_true h2⟩
      by_cases h1 : r ∈ U ∪ High'
      · exact hr.2 (Finset.mem_union_left _ h1)
      · exact hr.2 (Finset.mem_union_right _
          (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hmem, h1⟩))
    have hnotup : ¬ IsWrongUpEvent G cfg ρ r v := by
      intro hu
      have hmem : r ∈ Wup := Finset.mem_filter.mpr ⟨hr.1, decide_eq_true hu⟩
      by_cases h1 : r ∈ U ∪ High'
      · exact hr.2 (Finset.mem_union_left _ h1)
      · exact hr.2 (Finset.mem_union_right _
          (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hmem, h1⟩))
    have hlow : degSum G cfg ρ r v ≤ 3 * deltaConst := by
      by_contra hgt
      push Not at hgt
      have hmem : r ∈ High := Finset.mem_filter.mpr
        ⟨hr.1, (@decide_eq_true_iff _ (Classical.propDecidable _)).mpr ⟨hgt, hnot2, hnotup⟩⟩
      by_cases hu : r ∈ U
      · exact hr.2 (Finset.mem_union_left _ (Finset.mem_union_left _ hu))
      · exact hr.2 (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hmem, hu⟩)))
    exact degPot_step_le_zero_of_low G cfg ρ v hrIcc.1 hlow hnot2 hnotup
  have hUH_bound : (U.card : ℝ) + (1 / 2 : ℝ) * (High'.card : ℝ) ≤
      (G2.card : ℝ) + (Wup.card : ℝ) + 9 := by
    have hmul : ((U.card : ℝ) + (1 / 2 : ℝ) * (High'.card : ℝ)) * Real.log 2 ≤
        ((G2.card : ℝ) + (Wup.card : ℝ) + 9) * Real.log 2 := by linarith
    exact le_of_mul_le_mul_right hmul hlog2_pos
  -- Step 3: `Bad` set bound and `pShift` telescoping on `GoodLight = Icc 1 T \ Bad`
  let Bad := (U ∪ High') ∪ (G2 ∪ Wup ∪ Bmis ∪ Wdown3)
  have hBad_card : (Bad.card : ℝ) ≤
      3 * (G2.card : ℝ) + 3 * (Wup.card : ℝ) + (Bmis.card : ℝ) + (Wdown3.card : ℝ) + 18 := by
    have h1 : Bad.card ≤ U.card + High'.card + G2.card + Wup.card + Bmis.card + Wdown3.card := by
      calc Bad.card ≤ (U ∪ High').card + (G2 ∪ Wup ∪ Bmis ∪ Wdown3).card := Finset.card_union_le _ _
        _ ≤ U.card + High'.card + ((G2 ∪ Wup ∪ Bmis).card + Wdown3.card) :=
            Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)
        _ ≤ U.card + High'.card + (((G2 ∪ Wup).card + Bmis.card) + Wdown3.card) :=
            Nat.add_le_add_left (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
        _ ≤ U.card + High'.card + ((G2.card + Wup.card + Bmis.card) + Wdown3.card) :=
            Nat.add_le_add_left (Nat.add_le_add_right
              (Nat.add_le_add_right (Finset.card_union_le _ _) _) _) _
        _ = U.card + High'.card + G2.card + Wup.card + Bmis.card + Wdown3.card := by omega
    have h1R : (Bad.card : ℝ) ≤
        (U.card : ℝ) + (High'.card : ℝ) + (G2.card : ℝ) + (Wup.card : ℝ) +
          (Bmis.card : ℝ) + (Wdown3.card : ℝ) := by exact_mod_cast h1
    linarith
  let GoodLight := Finset.Icc 1 T \ Bad
  let GL1 := GoodLight.filter fun r => (localState G cfg ρ (r - 1) v).pShift = 1
  let GLgt := GoodLight.filter fun r => 1 < (localState G cfg ρ (r - 1) v).pShift
  have hGL_props : ∀ r ∈ GoodLight,
      isSleeping G cfg ρ r v = false ∧
      ¬ PreSleeping G cfg ρ r v ∧
      ¬ HasOwnHighPastDeg G cfg ρ r v ∧
      degSum G cfg ρ r v ≤ 3 * deltaConst ∧
      ¬ (∃ u ∈ G.neighborFinset v, isMarked G cfg ρ r u = true) := by
    intro r hr
    rw [Finset.mem_sdiff] at hr
    have hrIcc := Finset.mem_Icc.mp hr.1
    have hnotBad := hr.2
    have hnotU : r ∉ U := fun h => hnotBad (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hnotH' : r ∉ High' :=
      fun h => hnotBad (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hnotG2 : r ∉ G2 := fun h => hnotBad (Finset.mem_union_right _
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))))
    have hnotWup : r ∉ Wup := fun h => hnotBad (Finset.mem_union_right _
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h))))
    have hnotBmis : r ∉ Bmis := fun h => hnotBad (Finset.mem_union_right _
      (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
    have hnotWd3 : r ∉ Wdown3 := fun h => hnotBad (Finset.mem_union_right _
      (Finset.mem_union_right _ h))
    have hn2 : ¬ IsType2GoodRound G cfg ρ r v := fun h =>
      hnotG2 (Finset.mem_filter.mpr ⟨hr.1, decide_eq_true h⟩)
    have hnup : ¬ IsWrongUpEvent G cfg ρ r v := fun h =>
      hnotWup (Finset.mem_filter.mpr ⟨hr.1, decide_eq_true h⟩)
    have hnmis : ¬ IsMistakenRound G cfg ρ r v := fun h =>
      hnotBmis (Finset.mem_filter.mpr ⟨hr.1, decide_eq_true h⟩)
    have hlow : degSum G cfg ρ r v ≤ 3 * deltaConst := by
      by_contra hgt; push Not at hgt
      exact hnotH' (Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨hr.1,
          (@decide_eq_true_iff _ (Classical.propDecidable _)).mpr ⟨hgt, hn2, hnup⟩⟩, hnotU⟩)
    have hnwit : ¬ HasNonMistakeSleepWitness G cfg ρ r v := fun h =>
      hnotU (hSlowU (Finset.mem_filter.mpr ⟨hr.1,
        (@decide_eq_true_iff _ (Classical.propDecidable _)).mpr ⟨hlow, h⟩⟩))
    have hnslp : isSleeping G cfg ρ r v = false := by
      cases hs : isSleeping G cfg ρ r v
      · rfl
      · exfalso
        rcases isSleeping_imp_mistaken_or_witness G cfg ρ hrIcc.2 v hs with hm | hw
        · exact hnmis hm
        · exact hnwit hw
    have hnpre : ¬ PreSleeping G cfg ρ r v := fun hp => by
      have hs := (isSleeping_iff_preSleeping_or_ownSleeping G cfg ρ hrIcc.1 hrIcc.2 v).mpr
        (Or.inl hp)
      rw [hnslp] at hs; cases hs
    have hnhigh : ¬ HasOwnHighPastDeg G cfg ρ r v := fun hh =>
      hnwit (hasOwnHighPastDeg_imp_sleepWitness G cfg ρ hrIcc.1 v hh)
    have hnmk : ¬ (∃ u ∈ G.neighborFinset v, isMarked G cfg ρ r u = true) := fun hmk => by
      have hd3 : wrongDown3Bool G cfg ρ r v = true :=
        (wrongDown3Bool_eq_true_iff G cfg ρ r v).mpr
          ((isWrongDown3Event_iff G cfg ρ r v).mpr ⟨hlow, hmk⟩)
      exact hnotWd3 (Finset.mem_filter.mpr ⟨hr.1, hd3⟩)
    exact ⟨hnslp, hnpre, hnhigh, hlow, hnmk⟩
  -- `GL1 ⊆ GoodSteps`
  have hGL1_sub : GL1 ⊆ GoodSteps := by
    intro r hr
    rw [Finset.mem_filter] at hr
    have hrIcc := (Finset.mem_sdiff.mp hr.1).1
    obtain ⟨_, hnpre, hnhigh, hlow, _⟩ := hGL_props r hr.1
    have hheavy : degSum G cfg ρ r v ≤ heavyConst := by
      rw [heavyConst_eq]; linarith [show 3 * deltaConst ≤ 11 by rw [deltaConst_eq]; norm_num]
    exact Finset.mem_filter.mpr ⟨hrIcc, (goodStepBool_eq_true_iff G cfg ρ r v).mpr
      (Or.inl ⟨hr.2, hheavy, hnpre, hnhigh⟩)⟩
  -- Telescope `pShift` over `1 .. T`
  have hp_tele : (1 : ℤ) - (cfg.initShift : ℤ) ≤
      ∑ r ∈ Finset.Icc 1 T,
        (((localState G cfg ρ r v).pShift : ℤ) - ((localState G cfg ρ (r - 1) v).pShift : ℤ)) := by
    have hsum :
        ∑ r ∈ Finset.Icc 1 T,
          (((localState G cfg ρ r v).pShift : ℤ) - ((localState G cfg ρ (r - 1) v).pShift : ℤ)) =
        ((localState G cfg ρ T v).pShift : ℤ) - ((localState G cfg ρ 0 v).pShift : ℤ) := by
      have hshift :
          ∑ r ∈ Finset.Icc 1 T,
            (((localState G cfg ρ r v).pShift : ℤ) -
              ((localState G cfg ρ (r - 1) v).pShift : ℤ)) =
          ∑ k ∈ Finset.Icc 0 (T - 1),
            (((localState G cfg ρ (k + 1) v).pShift : ℤ) -
              ((localState G cfg ρ k v).pShift : ℤ)) := by
        refine Finset.sum_nbij' (fun r => r - 1) (fun k => k + 1) ?_ ?_ ?_ ?_ ?_
        · intro r hr; rw [Finset.mem_Icc] at hr ⊢; omega
        · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
        · intro r hr; rw [Finset.mem_Icc] at hr; omega
        · intro k _; omega
        · intro r hr
          rw [Finset.mem_Icc] at hr
          have : r - 1 + 1 = r := by omega
          rw [this]
      rw [hshift, sum_Icc_sub_succ (fun k => ((localState G cfg ρ k v).pShift : ℤ)) (by omega)]
      have : T - 1 + 1 = T := by omega
      rw [this]
    rw [hsum, localState_zero_pShift]
    have h1 : 1 ≤ (localState G cfg ρ T v).pShift := (pShift_bounds G cfg ρ T v).1
    omega
  have hp_upper :
      ∑ r ∈ Finset.Icc 1 T,
        (((localState G cfg ρ r v).pShift : ℤ) - ((localState G cfg ρ (r - 1) v).pShift : ℤ)) ≤
      ((Finset.Icc 1 T ∩ Bad).card : ℤ) - (GLgt.card : ℤ) := by
    have hpart_p : Finset.Icc 1 T = (Finset.Icc 1 T ∩ Bad) ∪ GL1 ∪ GLgt := by
      ext r
      simp only [Finset.mem_union, Finset.mem_inter, GL1, GLgt, GoodLight, Finset.mem_filter,
        Finset.mem_sdiff]
      constructor
      · intro hr
        by_cases hb : r ∈ Bad
        · exact Or.inl (Or.inl ⟨hr, hb⟩)
        · have hge1 : 1 ≤ (localState G cfg ρ (r - 1) v).pShift :=
            (pShift_bounds G cfg ρ (r - 1) v).1
          rcases eq_or_lt_of_le hge1 with heq | hlt
          · exact Or.inl (Or.inr ⟨⟨hr, hb⟩, heq.symm⟩)
          · exact Or.inr ⟨⟨hr, hb⟩, hlt⟩
      · rintro ((⟨hr, _⟩ | ⟨⟨hr, _⟩, _⟩) | ⟨⟨hr, _⟩, _⟩) <;> exact hr
    have hd_b1 : Disjoint (Finset.Icc 1 T ∩ Bad) GL1 := by
      rw [Finset.disjoint_left]
      intro r h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_inter.mp h1).2
    have hd_b1g : Disjoint ((Finset.Icc 1 T ∩ Bad) ∪ GL1) GLgt := by
      rw [Finset.disjoint_left]
      intro r h1 h2
      have h2' := Finset.mem_filter.mp h2
      rcases Finset.mem_union.mp h1 with hb | h1'
      · exact (Finset.mem_sdiff.mp h2'.1).2 (Finset.mem_inter.mp hb).2
      · have := (Finset.mem_filter.mp h1').2; omega
    conv_lhs => rw [hpart_p]
    rw [Finset.sum_union hd_b1g, Finset.sum_union hd_b1]
    have hsum_bad : ∑ r ∈ Finset.Icc 1 T ∩ Bad,
        (((localState G cfg ρ r v).pShift : ℤ) - ((localState G cfg ρ (r - 1) v).pShift : ℤ)) ≤
        ((Finset.Icc 1 T ∩ Bad).card : ℤ) := by
      calc ∑ r ∈ Finset.Icc 1 T ∩ Bad,
            (((localState G cfg ρ r v).pShift : ℤ) - ((localState G cfg ρ (r - 1) v).pShift : ℤ))
          ≤ ∑ _r ∈ Finset.Icc 1 T ∩ Bad, (1 : ℤ) := by
            refine Finset.sum_le_sum fun r hr => ?_
            have hrIcc := Finset.mem_Icc.mp (Finset.mem_inter.mp hr).1
            rw [pShift_round_eq G cfg ρ hrIcc.1 hrIcc.2 v]
            split_ifs <;> omega
        _ = ((Finset.Icc 1 T ∩ Bad).card : ℤ) := by simp
    have hsum_gl1 : ∑ r ∈ GL1,
        (((localState G cfg ρ r v).pShift : ℤ) - ((localState G cfg ρ (r - 1) v).pShift : ℤ)) =
        0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [Finset.mem_filter] at hr
      have hrIcc := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hr.1).1
      obtain ⟨hnslp, _, _, _, hnmk⟩ := hGL_props r hr.1
      rw [pShift_round_eq G cfg ρ hrIcc.1 hrIcc.2 v]
      simp only [hnslp, Bool.false_eq_true, ↓reduceIte, hnmk, hr.2]
      norm_num
    have hsum_glgt : ∑ r ∈ GLgt,
        (((localState G cfg ρ r v).pShift : ℤ) - ((localState G cfg ρ (r - 1) v).pShift : ℤ)) =
        -(GLgt.card : ℤ) := by
      calc ∑ r ∈ GLgt,
            (((localState G cfg ρ r v).pShift : ℤ) - ((localState G cfg ρ (r - 1) v).pShift : ℤ))
          = ∑ _r ∈ GLgt, (-1 : ℤ) := by
            refine Finset.sum_congr rfl fun r hr => ?_
            rw [Finset.mem_filter] at hr
            have hrIcc := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hr.1).1
            obtain ⟨hnslp, _, _, _, hnmk⟩ := hGL_props r hr.1
            rw [pShift_round_eq G cfg ρ hrIcc.1 hrIcc.2 v]
            simp only [hnslp, Bool.false_eq_true, ↓reduceIte, hnmk]
            have hgt : 1 < (localState G cfg ρ (r - 1) v).pShift := hr.2
            have hmax : max ((localState G cfg ρ (r - 1) v).pShift - 1) 1 =
                (localState G cfg ρ (r - 1) v).pShift - 1 := max_eq_left (by omega)
            rw [hmax]
            omega
        _ = -(GLgt.card : ℤ) := by simp
    omega
  have hGLgt_le : GLgt.card ≤ Bad.card + cfg.initShift := by
    have h1 : (Finset.Icc 1 T ∩ Bad).card ≤ Bad.card :=
      Finset.card_le_card Finset.inter_subset_right
    omega
  have hGL_card : T ≤ GL1.card + GLgt.card + Bad.card := by
    have hsub : Finset.Icc 1 T ⊆ GL1 ∪ GLgt ∪ Bad := by
      intro r hr
      by_cases hb : r ∈ Bad
      · exact Finset.mem_union_right _ hb
      · refine Finset.mem_union_left _ ?_
        have hge1 : 1 ≤ (localState G cfg ρ (r - 1) v).pShift :=
          (pShift_bounds G cfg ρ (r - 1) v).1
        rcases eq_or_lt_of_le hge1 with heq | hlt
        · exact Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hr, hb⟩, heq.symm⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hr, hb⟩, hlt⟩)
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hcard
    have hle1 := Finset.card_union_le (GL1 ∪ GLgt) Bad
    have hle2 := Finset.card_union_le GL1 GLgt
    omega
  have hT_le_R : (T : ℝ) ≤ (GoodSteps.card : ℝ) + 2 * (Bad.card : ℝ) + (cfg.initShift : ℝ) := by
    have h1 : T ≤ GoodSteps.card + 2 * Bad.card + cfg.initShift := by
      have := Finset.card_le_card hGL1_sub
      omega
    exact_mod_cast h1
  have hWup_R : (Wup.card : ℝ) ≤ (Wmov.card : ℝ) := Nat.cast_le.mpr hWup_le
  have hG2_R : (G2.card : ℝ) ≤ (GoodSteps.card : ℝ) := Nat.cast_le.mpr hG2_le
  have hshift_R : 5 * ((cfg.initShift : ℝ) + 36) ≤ (T : ℝ) := by exact_mod_cast hT
  have hδ_num : 134 * deltaConst < (1 / 10 : ℝ) := by rw [deltaConst_eq]; norm_num
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
  have h134 : 134 * deltaConst * (T : ℝ) < (1 / 10 : ℝ) * (T : ℝ) :=
    mul_lt_mul_of_pos_right hδ_num hT_pos
  linarith

end LocalAnalysis

end Papers.arxiv_2210_01104
