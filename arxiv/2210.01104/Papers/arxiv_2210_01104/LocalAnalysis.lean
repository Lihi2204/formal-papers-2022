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

public import Papers.arxiv_2210_01104.PotentialAccounting
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local Analysis of the `O(log Δ)`-Round Algorithm (Lemma 2.13)

Formalizes the survival supermartingale, the unified 4-supermartingale family, Lemma 2.13
(`lem:localAnalysis`, `main.tex:531-553`) in both single-vertex conditional and multi-vertex
disjoint-`ball2` joint forms, and the counterexample `sleeping_mistake_four_exponent_counterexample`
for the `2^(4*(t - t'))` threshold written at `main.tex:418`.
-/

public section

namespace Papers.arxiv_2210_01104

open Finset

section LocalAnalysis

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ### 4. Survival Supermartingale and Unified 4-Supermartingale Family -/

/-- Survival supermartingale
`M_surv(t, ρ) = 1_{¬removed_t(v)} * ∏_{r=1}^t ((1 - q_good)⁻¹)^{good_r}`. -/
noncomputable def survivalSupermartingale (cfg : LocalConfig) (v : V) (t : ℕ)
    (ρ : RandTape V cfg) : ℝ :=
  (if removedByBool G cfg ρ t v then (0 : ℝ) else 1) *
    ∏ r ∈ Finset.Icc 1 t,
      if goodStepBool G cfg ρ r v then (1 - goodStepProbConst)⁻¹ else 1

theorem survivalSupermartingale_zero (cfg : LocalConfig) (v : V) (ρ : RandTape V cfg) :
    survivalSupermartingale G cfg v 0 ρ = 1 := by
  simp [survivalSupermartingale, removedByBool_zero G cfg ρ v]

theorem survivalSupermartingale_nonneg (cfg : LocalConfig) (v : V) (t : ℕ) (ρ : RandTape V cfg) :
    0 ≤ survivalSupermartingale G cfg v t ρ := by
  unfold survivalSupermartingale
  have h0 : 0 ≤ if removedByBool G cfg ρ t v then (0 : ℝ) else 1 := by split_ifs <;> norm_num
  refine mul_nonneg h0 (Finset.prod_nonneg fun _ _ => ?_)
  split_ifs
  · exact inv_nonneg.mpr (by linarith [goodStepProbConst_lt_one])
  · norm_num

theorem survivalSupermartingale_step_le (cfg : LocalConfig)
    (hΔ : ∀ u, G.degree u ≤ cfg.maxDeg) (hK : threshKConst ≤ cfg.threshK)
    (S : Finset V) {v : V} (hS : ball2 G v ⊆ S)
    {t : ℕ} (ht : t < cfg.rounds) (ρ : RandTape V cfg) :
    expect (roundSlicePMF V cfg)
      (fun slice => survivalSupermartingale G cfg v (t + 1) (spliceRoundOn ρ S ⟨t, ht⟩ slice)) ≤
      survivalSupermartingale G cfg v t ρ := by
  have hprev : ∀ slice x s, 1 ≤ s → s ≤ t →
      randVal (spliceRoundOn ρ S ⟨t, ht⟩ slice) x s = randVal ρ x s := fun slice x s _ hs =>
    randVal_spliceRoundOn_ne_nat ρ S ht slice x (by omega)
  have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hprod_eq : ∀ slice : RoundSlice V cfg,
      (∏ r ∈ Finset.Icc 1 (t + 1),
        if goodStepBool G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) r v then
          (1 - goodStepProbConst)⁻¹ else 1) =
      (if goodStepBool G cfg ρ (t + 1) v then (1 - goodStepProbConst)⁻¹ else 1) *
        ∏ r ∈ Finset.Icc 1 t,
          if goodStepBool G cfg ρ r v then (1 - goodStepProbConst)⁻¹ else 1 := by
    intro slice
    rw [hIcc, Finset.prod_insert (by simp)]
    have hlast : goodStepBool G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) v =
        goodStepBool G cfg ρ (t + 1) v :=
      goodStepBool_eq_of_rand_agree G cfg (t := t + 1)
        (fun x s hs1 hs2 => hprev slice x s hs1 (by omega)) v
    rw [hlast]
    congr 1
    refine Finset.prod_congr rfl fun r hr => ?_
    have hrle : r ≤ t := (Finset.mem_Icc.mp hr).2
    rw [goodStepBool_eq_of_rand_agree G cfg (t := r)
      (fun x s hs1 hs2 => hprev slice x s hs1 (by omega)) v]
  let P_t := ∏ r ∈ Finset.Icc 1 t,
    if goodStepBool G cfg ρ r v then (1 - goodStepProbConst)⁻¹ else 1
  have hPt0 : 0 ≤ P_t := Finset.prod_nonneg fun _ _ => by
    split_ifs
    · exact inv_nonneg.mpr (by linarith [goodStepProbConst_lt_one])
    · norm_num
  cases hrem : removedByBool G cfg ρ t v with
  | true =>
    have hrem_t : IsRemovedBy G cfg ρ t v := (removedByBool_eq_true_iff G cfg ρ t v).mp hrem
    have hzero : ∀ slice : RoundSlice V cfg,
        survivalSupermartingale G cfg v (t + 1) (spliceRoundOn ρ S ⟨t, ht⟩ slice) = 0 := by
      intro slice
      have hrem1 : removedByBool G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) v = true := by
        have hrem_t' : removedByBool G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) t v = true := by
          rw [removedByBool_eq_of_rand_agree G cfg (hprev slice) v, hrem]
        exact (removedByBool_eq_true_iff G cfg _ _ _).mpr
          (isRemovedBy_mono G cfg _ (by omega)
            ((removedByBool_eq_true_iff G cfg _ _ _).mp hrem_t'))
      unfold survivalSupermartingale
      simp [hrem1]
    simp_rw [hzero]
    rw [expect_const]
    exact survivalSupermartingale_nonneg G cfg v t ρ
  | false =>
    have hnotrem : ¬ IsRemovedBy G cfg ρ t v := fun h => by
      have := (removedByBool_eq_true_iff G cfg ρ t v).mpr h
      rw [hrem] at this; cases this
    have hsurv_t : survivalSupermartingale G cfg v t ρ = P_t := by
      unfold survivalSupermartingale; simp [hrem, P_t]
    rw [hsurv_t]
    cases hgood : goodStepBool G cfg ρ (t + 1) v with
    | false =>
      have hle : ∀ slice : RoundSlice V cfg,
          survivalSupermartingale G cfg v (t + 1) (spliceRoundOn ρ S ⟨t, ht⟩ slice) ≤ P_t := by
        intro slice
        unfold survivalSupermartingale
        rw [hprod_eq slice, hgood]
        simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
        split_ifs
        · linarith
        · simp [P_t]
      exact (expect_mono _ hle).trans_eq (expect_const _ _)
    | true =>
      have hgoodP : IsGoodStep G cfg ρ (t + 1) v :=
        (goodStepBool_eq_true_iff G cfg ρ (t + 1) v).mp hgood
      have hprob := prob_removedBy_ge_of_goodStep G cfg hΔ hK ρ S ht hS hnotrem hgoodP
      have hsurv : prob (roundSlicePMF V cfg)
          {slice | (!removedByBool G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) v) = true} ≤
          1 - goodStepProbConst := by
        have hcomp :
            {slice : RoundSlice V cfg |
              (!removedByBool G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) v) = true} =
            ({slice : RoundSlice V cfg |
              removedByBool G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) v = true})ᶜ := by
          ext slice; simp
        rw [hcomp, prob_compl]
        linarith
      have hrew : ∀ slice : RoundSlice V cfg,
          survivalSupermartingale G cfg v (t + 1) (spliceRoundOn ρ S ⟨t, ht⟩ slice) =
            P_t * (if !removedByBool G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) v then
              (1 - goodStepProbConst)⁻¹ else 0) := by
        intro slice
        unfold survivalSupermartingale
        rw [hprod_eq slice, hgood]
        simp only [↓reduceIte]
        dsimp only [P_t]
        cases removedByBool G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) v with
        | false => simp [mul_comm]
        | true => simp
      simp_rw [hrew]
      rw [expect_const_mul]
      calc P_t * expect (roundSlicePMF V cfg) (fun slice =>
            if !removedByBool G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) v then
              (1 - goodStepProbConst)⁻¹ else 0)
          ≤ P_t * 1 := mul_le_mul_of_nonneg_left
            (expect_survival_step_le_one (roundSlicePMF V cfg)
              (fun slice => !removedByBool G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) v)
              goodStepProbConst_lt_one hsurv)
            hPt0
        _ = P_t := mul_one _

theorem survivalSupermartingale_loc (cfg : LocalConfig) (v : V) {t : ℕ} (ht : t < cfg.rounds)
    (ρ : RandTape V cfg) {s₁ s₂ : RoundSlice V cfg}
    (hagree : ∀ u ∈ ball2 G v, s₁ u = s₂ u) :
    survivalSupermartingale G cfg v (t + 1) (spliceRound ρ ⟨t, ht⟩ s₁) =
      survivalSupermartingale G cfg v (t + 1) (spliceRound ρ ⟨t, ht⟩ s₂) := by
  rw [← spliceRoundOn_univ, ← spliceRoundOn_univ]
  have hprev : ∀ x s, 1 ≤ s → s ≤ t →
      randVal (spliceRoundOn ρ Finset.univ ⟨t, ht⟩ s₁) x s =
        randVal (spliceRoundOn ρ Finset.univ ⟨t, ht⟩ s₂) x s := fun x s _ hs => by
    rw [randVal_spliceRoundOn_ne_nat _ _ _ _ _ (by omega),
      randVal_spliceRoundOn_ne_nat _ _ _ _ _ (by omega)]
  unfold survivalSupermartingale
  rw [removedByBool_spliceRoundOn_eq_of_agree G cfg ρ Finset.univ ht hagree]
  congr 1
  refine Finset.prod_congr rfl fun r hr => ?_
  have hrle : r ≤ t + 1 := (Finset.mem_Icc.mp hr).2
  rw [goodStepBool_eq_of_rand_agree G cfg (t := r)
    (fun x s hs1 hs2 => hprev x s hs1 (by omega)) v]

theorem exp_le_survivalSupermartingale_of_uncovered_good (cfg : LocalConfig) (v : V)
    (ρ : RandTape V cfg) (hunc : v ∈ uncoveredSet G cfg ρ)
    (hgood : (1 / 10 : ℝ) * (cfg.rounds : ℝ) ≤
      (((Finset.Icc 1 cfg.rounds).filter fun r => goodStepBool G cfg ρ r v = true).card : ℝ)) :
    Real.exp (decayRateConst * (cfg.rounds : ℝ)) ≤
      survivalSupermartingale G cfg v cfg.rounds ρ := by
  have hnotrem := (mem_uncoveredSet_iff_not_isRemovedBy G cfg ρ v).mp hunc
  have hrem_f : removedByBool G cfg ρ cfg.rounds v = false :=
    Bool.eq_false_iff.mpr fun h => hnotrem ((removedByBool_eq_true_iff G cfg ρ cfg.rounds v).mp h)
  unfold survivalSupermartingale
  rw [hrem_f]
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  have h1mq : Real.exp goodStepProbConst ≤ (1 - goodStepProbConst)⁻¹ := by
    have hpos : 0 < 1 - goodStepProbConst := by linarith [goodStepProbConst_lt_one]
    have hle : 1 - goodStepProbConst ≤ Real.exp (-goodStepProbConst) := by
      linarith [Real.add_one_le_exp (-goodStepProbConst)]
    calc Real.exp goodStepProbConst
        = (Real.exp (-goodStepProbConst))⁻¹ := by rw [Real.exp_neg, inv_inv]
      _ ≤ (1 - goodStepProbConst)⁻¹ := inv_anti₀ hpos hle
  calc Real.exp (decayRateConst * (cfg.rounds : ℝ))
      ≤ Real.exp (goodStepProbConst *
          (((Finset.Icc 1 cfg.rounds).filter fun r =>
            goodStepBool G cfg ρ r v = true).card : ℝ)) := by
        apply Real.exp_le_exp.mpr
        rw [decayRateConst_eq, goodStepProbConst_eq]
        have hd4 : 0 ≤ deltaConst ^ 4 := pow_nonneg deltaConst_pos.le 4
        nlinarith
    _ = (Real.exp goodStepProbConst) ^
          ((Finset.Icc 1 cfg.rounds).filter fun r => goodStepBool G cfg ρ r v = true).card := by
        rw [mul_comm, Real.exp_nat_mul]
    _ ≤ ((1 - goodStepProbConst)⁻¹) ^
          ((Finset.Icc 1 cfg.rounds).filter fun r => goodStepBool G cfg ρ r v = true).card :=
        pow_le_pow_left₀ (Real.exp_pos _).le h1mq _

/-- Unified 4-supermartingale family `M_0, M_1, M_2, M_3` for vertex `v`:
`0` = sleeping mistakes, `1` = wrong moves (`10δ`), `2` = `3δ`-wrong-down (`3δ`), `3` = survival.
-/
noncomputable def localSupermartingale (cfg : LocalConfig) (v : V) (i : Fin 4) (t : ℕ)
    (ρ : RandTape V cfg) : ℝ :=
  match i with
  | ⟨0, _⟩ => mistakeSupermartingale G cfg v t ρ
  | ⟨1, _⟩ => indicatorSupermartingale cfg (fun r ρ => wrongMoveBool G cfg ρ r v)
      (10 * deltaConst) t ρ
  | ⟨2, _⟩ => indicatorSupermartingale cfg (fun r ρ => wrongDown3Bool G cfg ρ r v)
      (3 * deltaConst) t ρ
  | ⟨3, _⟩ => survivalSupermartingale G cfg v t ρ

theorem localSupermartingale_zero (cfg : LocalConfig) (v : V) (i : Fin 4) (ρ : RandTape V cfg) :
    localSupermartingale G cfg v i 0 ρ = 1 := by
  fin_cases i
  · exact mistakeSupermartingale_zero G cfg v ρ
  · exact indicatorSupermartingale_zero cfg _ _ ρ
  · exact indicatorSupermartingale_zero cfg _ _ ρ
  · exact survivalSupermartingale_zero G cfg v ρ

theorem localSupermartingale_nonneg (cfg : LocalConfig) (v : V) (i : Fin 4) (t : ℕ)
    (ρ : RandTape V cfg) :
    0 ≤ localSupermartingale G cfg v i t ρ := by
  fin_cases i
  · exact mistakeSupermartingale_nonneg G cfg v t ρ
  · exact indicatorSupermartingale_nonneg cfg _ _ t ρ
  · exact indicatorSupermartingale_nonneg cfg _ _ t ρ
  · exact survivalSupermartingale_nonneg G cfg v t ρ

theorem localSupermartingale_step_le (cfg : LocalConfig)
    (hΔ : ∀ u, G.degree u ≤ cfg.maxDeg) (hK : threshKConst ≤ cfg.threshK)
    (S : Finset V) {v : V} (hS : ball2 G v ⊆ S) (i : Fin 4)
    {t : ℕ} (ht : t < cfg.rounds) (ρ : RandTape V cfg) :
    expect (roundSlicePMF V cfg)
      (fun slice => localSupermartingale G cfg v i (t + 1) (spliceRoundOn ρ S ⟨t, ht⟩ slice)) ≤
      localSupermartingale G cfg v i t ρ := by
  fin_cases i
  · exact mistakeSupermartingale_step_le G cfg hΔ hK S ((neighborFinset_subset_ball2 G v).trans hS)
      ht ρ
  · exact indicatorSupermartingale_step_le cfg _ _ S ht ρ
      (fun r hr slice => wrongMoveBool_eq_of_rand_agree G cfg
        (fun u a _ ha2 => randVal_spliceRoundOn_ne_nat ρ S ht slice u
          (by have := (Finset.mem_Icc.mp hr).2; omega)) v)
      (prob_wrongMoveBool_le G cfg ρ S ht hS)
  · exact indicatorSupermartingale_step_le cfg _ _ S ht ρ
      (fun r hr slice => wrongDown3Bool_eq_of_rand_agree G cfg
        (fun u a _ ha2 => randVal_spliceRoundOn_ne_nat ρ S ht slice u
          (by have := (Finset.mem_Icc.mp hr).2; omega)) v)
      (prob_wrongDown3Bool_le G cfg ρ S ht ((neighborFinset_subset_ball2 G v).trans hS))
  · exact survivalSupermartingale_step_le G cfg hΔ hK S hS ht ρ

theorem localSupermartingale_loc (cfg : LocalConfig) (v : V) (i : Fin 4)
    {t : ℕ} (ht : t < cfg.rounds) (ρ : RandTape V cfg) {s₁ s₂ : RoundSlice V cfg}
    (hagree : ∀ u ∈ ball2 G v, s₁ u = s₂ u) :
    localSupermartingale G cfg v i (t + 1) (spliceRound ρ ⟨t, ht⟩ s₁) =
      localSupermartingale G cfg v i (t + 1) (spliceRound ρ ⟨t, ht⟩ s₂) := by
  fin_cases i
  · exact mistakeSupermartingale_loc G cfg v ht ρ
      (fun u hu => hagree u (neighborFinset_subset_ball2 G v hu))
  · exact indicatorSupermartingale_loc cfg _ _ (ball2 G v) ht ρ
      (fun r hr => wrongMoveBool_eq_of_rand_agree G cfg (fun u a _ ha2 => by
        rw [← spliceRoundOn_univ, ← spliceRoundOn_univ,
          randVal_spliceRoundOn_ne_nat _ _ _ _ _ (by have := (Finset.mem_Icc.mp hr).2; omega),
          randVal_spliceRoundOn_ne_nat _ _ _ _ _ (by have := (Finset.mem_Icc.mp hr).2; omega)]) v)
      (fun h => by
        rw [← spliceRoundOn_univ, ← spliceRoundOn_univ]
        exact wrongMoveBool_spliceRoundOn_eq_of_agree G cfg ρ Finset.univ ht h)
      hagree
  · exact indicatorSupermartingale_loc cfg _ _ (ball2 G v) ht ρ
      (fun r hr => wrongDown3Bool_eq_of_rand_agree G cfg (fun u a _ ha2 => by
        rw [← spliceRoundOn_univ, ← spliceRoundOn_univ,
          randVal_spliceRoundOn_ne_nat _ _ _ _ _ (by have := (Finset.mem_Icc.mp hr).2; omega),
          randVal_spliceRoundOn_ne_nat _ _ _ _ _ (by have := (Finset.mem_Icc.mp hr).2; omega)]) v)
      (fun h => by
        rw [← spliceRoundOn_univ, ← spliceRoundOn_univ]
        exact wrongDown3Bool_spliceRoundOn_eq_of_agree G cfg ρ Finset.univ ht
          (fun u hu => h u (neighborFinset_subset_ball2 G v hu)))
      hagree
  · exact survivalSupermartingale_loc G cfg v ht ρ hagree

theorem exists_fin4_supermartingale_large_of_uncovered (cfg : LocalConfig)
    (hΔ : ∀ u, G.degree u ≤ cfg.maxDeg) (hT : 5 * (cfg.initShift + 36) ≤ cfg.rounds)
    (ρ : RandTape V cfg) (v : V) (hunc : v ∈ uncoveredSet G cfg ρ) :
    ∃ i : Fin 4, Real.exp (decayRateConst * (cfg.rounds : ℝ)) ≤
      localSupermartingale G cfg v i cfg.rounds ρ := by
  have hc0_le_34 : decayRateConst ≤ (3 / 4 : ℝ) * deltaConst := by
    rw [decayRateConst_eq, deltaConst_eq]; norm_num
  have hc0_le_52 : decayRateConst ≤ (5 / 2 : ℝ) * deltaConst := by
    rw [decayRateConst_eq, deltaConst_eq]; norm_num
  have hT0 : (0 : ℝ) ≤ (cfg.rounds : ℝ) := Nat.cast_nonneg _
  rcases deterministic_many_good_rounds G cfg hΔ hT ρ v with h0 | h1 | h2 | h3
  · refine ⟨0, (Real.exp_le_exp.mpr
      (show decayRateConst * (cfg.rounds : ℝ) ≤ (3 / 4 : ℝ) * deltaConst * (cfg.rounds : ℝ) by
        nlinarith)).trans (exp_le_mistakeSupermartingale_of_card_ge G cfg v ρ h0)⟩
  · refine ⟨1, (Real.exp_le_exp.mpr
      (show decayRateConst * (cfg.rounds : ℝ) ≤ (5 / 2 : ℝ) * deltaConst * (cfg.rounds : ℝ) by
        nlinarith)).trans ?_⟩
    have := exp_le_indicatorSupermartingale_of_card_ge cfg
      (fun r ρ => wrongMoveBool G cfg ρ r v) (10 * deltaConst) ρ (by linarith)
    refine le_trans ?_ this
    apply Real.exp_le_exp.mpr; ring_nf; exact le_rfl
  · refine ⟨2, (Real.exp_le_exp.mpr
      (show decayRateConst * (cfg.rounds : ℝ) ≤ (3 / 4 : ℝ) * deltaConst * (cfg.rounds : ℝ) by
        nlinarith)).trans ?_⟩
    have := exp_le_indicatorSupermartingale_of_card_ge cfg
      (fun r ρ => wrongDown3Bool G cfg ρ r v) (3 * deltaConst) ρ (by linarith)
    refine le_trans ?_ this
    apply Real.exp_le_exp.mpr; ring_nf; exact le_rfl
  · exact ⟨3, exp_le_survivalSupermartingale_of_uncovered_good G cfg v ρ hunc h3⟩

/-! ### 5. Lemma 2.13 (`lem:localAnalysis`) and Disjoint Multi-Vertex Bound -/

/-- Numerical threshold lemma: when `T ≥ localRoundsConst * (Nat.clog 2 (Δ + 2) + 1)`,
both `5 * (cfg.initShift + 36) ≤ T` and `4 * exp (-c₀ * T) ≤ ((Δ + 2) ^ 20)⁻¹`. -/
theorem localRounds_threshold_bounds (cfg : LocalConfig)
    (hT : localRoundsConst * (Nat.clog 2 (cfg.maxDeg + 2) + 1) ≤ cfg.rounds) :
    5 * (cfg.initShift + 36) ≤ cfg.rounds ∧
      4 * Real.exp (-decayRateConst * (cfg.rounds : ℝ)) ≤
        (((cfg.maxDeg + 2 : ℕ) : ℝ) ^ 20)⁻¹ := by
  have hclog_mono : Nat.clog 2 cfg.maxDeg ≤ Nat.clog 2 (cfg.maxDeg + 2) :=
    Nat.clog_mono_right 2 (by omega)
  have hinit_le : cfg.initShift ≤ Nat.clog 2 (cfg.maxDeg + 2) + 1 := by
    rw [cfg.initShift_eq]; omega
  have hconst_big : 200 ≤ localRoundsConst := by rw [localRoundsConst_eq]; norm_num
  have h5 : 5 * (cfg.initShift + 36) ≤ cfg.rounds := by
    have h1 : 1 ≤ Nat.clog 2 (cfg.maxDeg + 2) + 1 := by omega
    have h2 : 200 * (Nat.clog 2 (cfg.maxDeg + 2) + 1) ≤ cfg.rounds :=
      (Nat.mul_le_mul_right _ hconst_big).trans hT
    omega
  refine ⟨h5, ?_⟩
  set L := Nat.clog 2 (cfg.maxDeg + 2) + 1
  have hT_R : (localRoundsConst : ℝ) * (L : ℝ) ≤ (cfg.rounds : ℝ) := by exact_mod_cast hT
  have hcT : (20 : ℝ) * (L : ℝ) ≤ decayRateConst * (cfg.rounds : ℝ) := by
    calc (20 : ℝ) * (L : ℝ)
        = (decayRateConst * (localRoundsConst : ℝ)) * (L : ℝ) := by
            rw [decayRate_mul_localRoundsConst]
      _ = decayRateConst * ((localRoundsConst : ℝ) * (L : ℝ)) := by ring
      _ ≤ decayRateConst * (cfg.rounds : ℝ) :=
            mul_le_mul_of_nonneg_left hT_R decayRateConst_pos.le
  have hΔ2 : ((cfg.maxDeg + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 (cfg.maxDeg + 2)) := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (cfg.maxDeg + 2)
  have h4Δ : 4 * (((cfg.maxDeg + 2 : ℕ) : ℝ) ^ 20) ≤
      Real.exp (decayRateConst * (cfg.rounds : ℝ)) := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc 4 * (((cfg.maxDeg + 2 : ℕ) : ℝ) ^ 20)
        ≤ (2 : ℝ) ^ 2 * ((2 : ℝ) ^ (Nat.clog 2 (cfg.maxDeg + 2))) ^ 20 := by
          have hpow := pow_le_pow_left₀ (by positivity) hΔ2 20
          linarith
      _ = (2 : ℝ) ^ (20 * Nat.clog 2 (cfg.maxDeg + 2) + 2) := by
          rw [← pow_mul, ← pow_add]; congr 1; omega
      _ ≤ (2 : ℝ) ^ (20 * L) :=
          pow_le_pow_right₀ (by norm_num) (by dsimp only [L]; omega)
      _ ≤ (Real.exp 1) ^ (20 * L) := pow_le_pow_left₀ (by norm_num) h2e _
      _ = Real.exp (((20 * L : ℕ) : ℝ)) := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ Real.exp (decayRateConst * (cfg.rounds : ℝ)) := by
          apply Real.exp_le_exp.mpr
          push_cast; exact hcT
  have hpos1 : 0 < (((cfg.maxDeg + 2 : ℕ) : ℝ) ^ 20) := by positivity
  calc 4 * Real.exp (-decayRateConst * (cfg.rounds : ℝ))
      = 4 / Real.exp (decayRateConst * (cfg.rounds : ℝ)) := by
          rw [neg_mul, Real.exp_neg, div_eq_mul_inv]
    _ ≤ (((cfg.maxDeg + 2 : ℕ) : ℝ) ^ 20)⁻¹ := by
        rw [div_le_iff₀ (Real.exp_pos _), inv_mul_eq_div, le_div_iff₀ hpos1]
        linarith [h4Δ]

/-- **Lemma 2.13 (`lem:localAnalysis`, `main.tex:538`) — Single-Vertex Conditional Form**:
For any graph `G` with max degree `≤ cfg.maxDeg`, `cfg.threshK ≥ 220`, and
`cfg.rounds ≥ localRoundsConst * (Nat.clog 2 (cfg.maxDeg + 2) + 1)`, for any vertex `v` and any
fixed randomness outside `S ⊇ Γ²(v)`,
`Pr[v ∈ uncoveredSet G cfg ρ | ρ|_{V \ S} = ρ₀|_{V \ S}] ≤ ((cfg.maxDeg + 2) ^ 20)⁻¹`
(and hence `≤ (cfg.maxDeg ^ 10)⁻¹` whenever `1 ≤ cfg.maxDeg`). -/
theorem lemma_2_13_local_analysis (cfg : LocalConfig)
    (hΔ : ∀ u, G.degree u ≤ cfg.maxDeg) (hK : threshKConst ≤ cfg.threshK)
    (hT : localRoundsConst * (Nat.clog 2 (cfg.maxDeg + 2) + 1) ≤ cfg.rounds)
    (S : Finset V) (ρ₀ : RandTape V cfg) {v : V} (hS : ball2 G v ⊆ S) :
    prob (tapeOnSubsetPMF V cfg S ρ₀) {ρ | v ∈ uncoveredSet G cfg ρ} ≤
      (((cfg.maxDeg + 2 : ℕ) : ℝ) ^ 20)⁻¹ := by
  obtain ⟨h5, hnum⟩ := localRounds_threshold_bounds cfg hT
  have hcov : {ρ : RandTape V cfg | v ∈ uncoveredSet G cfg ρ} ⊆
      ⋃ i ∈ (Finset.univ : Finset (Fin 4)),
        {ρ | Real.exp (decayRateConst * (cfg.rounds : ℝ)) ≤
          localSupermartingale G cfg v i cfg.rounds ρ} := by
    intro ρ hunc
    obtain ⟨i, hi⟩ := exists_fin4_supermartingale_large_of_uncovered G cfg hΔ h5 ρ v hunc
    exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, hi⟩
  refine (prob_mono _ hcov).trans ((prob_biUnion_finset_le _ _ _).trans ?_)
  have hper : ∀ i : Fin 4,
      prob (tapeOnSubsetPMF V cfg S ρ₀)
        {ρ | Real.exp (decayRateConst * (cfg.rounds : ℝ)) ≤
          localSupermartingale G cfg v i cfg.rounds ρ} ≤
        Real.exp (-decayRateConst * (cfg.rounds : ℝ)) := by
    intro i
    have hsuper := expect_tapeOnSubsetPMF_supermartingale S ρ₀ (localSupermartingale G cfg v i)
      (fun t ht ρ => localSupermartingale_step_le G cfg hΔ hK S hS i ht ρ)
    rw [show localSupermartingale G cfg v i 0 = fun _ => (1 : ℝ) from
      funext (localSupermartingale_zero G cfg v i), expect_const] at hsuper
    have hmk := markov_le (tapeOnSubsetPMF V cfg S ρ₀)
      (localSupermartingale_nonneg G cfg v i cfg.rounds)
      (Real.exp (decayRateConst * (cfg.rounds : ℝ)))
    have hprob := (le_div_iff₀' (Real.exp_pos _)).mpr (hmk.trans hsuper)
    refine hprob.trans_eq ?_
    rw [one_div, ← Real.exp_neg]; congr 1; ring
  calc ∑ i ∈ (Finset.univ : Finset (Fin 4)),
        prob (tapeOnSubsetPMF V cfg S ρ₀)
          {ρ | Real.exp (decayRateConst * (cfg.rounds : ℝ)) ≤
            localSupermartingale G cfg v i cfg.rounds ρ}
      ≤ ∑ _i ∈ (Finset.univ : Finset (Fin 4)),
          Real.exp (-decayRateConst * (cfg.rounds : ℝ)) :=
        Finset.sum_le_sum fun i _ => hper i
    _ = 4 * Real.exp (-decayRateConst * (cfg.rounds : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; norm_num
    _ ≤ (((cfg.maxDeg + 2 : ℕ) : ℝ) ^ 20)⁻¹ := hnum

/-- Corollary in exact `1 / Δ^10` form (`main.tex:538`) for `1 ≤ cfg.maxDeg`. -/
theorem lemma_2_13_local_analysis_pow_ten (cfg : LocalConfig)
    (hΔ : ∀ u, G.degree u ≤ cfg.maxDeg) (hΔ1 : 1 ≤ cfg.maxDeg)
    (hK : threshKConst ≤ cfg.threshK)
    (hT : localRoundsConst * (Nat.clog 2 (cfg.maxDeg + 2) + 1) ≤ cfg.rounds)
    (S : Finset V) (ρ₀ : RandTape V cfg) {v : V} (hS : ball2 G v ⊆ S) :
    prob (tapeOnSubsetPMF V cfg S ρ₀) {ρ | v ∈ uncoveredSet G cfg ρ} ≤
      ((cfg.maxDeg : ℝ) ^ 10)⁻¹ := by
  refine (lemma_2_13_local_analysis G cfg hΔ hK hT S ρ₀ hS).trans ?_
  have h1 : (1 : ℝ) ≤ (cfg.maxDeg : ℝ) := by exact_mod_cast hΔ1
  have hpow : (cfg.maxDeg : ℝ) ^ 10 ≤ (((cfg.maxDeg + 2 : ℕ) : ℝ) ^ 20) := by
    have h10 : (cfg.maxDeg : ℝ) ^ 10 ≤ (cfg.maxDeg : ℝ) ^ 20 :=
      pow_le_pow_right₀ h1 (by decide)
    have h20 : (cfg.maxDeg : ℝ) ^ 20 ≤ (((cfg.maxDeg + 2 : ℕ) : ℝ) ^ 20) :=
      pow_le_pow_left₀ (by positivity) (by push_cast; linarith) 20
    exact h10.trans h20
  exact inv_anti₀ (by positivity) hpow

/-- **Lemma 2.13 — Multi-Vertex Disjoint-`ball2` Joint Bound**:
For any `U : Finset V` whose 2-hop neighborhoods `ball2 G v` are pairwise disjoint,
`Pr[∀ v ∈ U, v ∈ uncoveredSet G cfg ρ] ≤ (((cfg.maxDeg + 2) ^ 20)⁻¹) ^ U.card`. -/
theorem lemma_2_13_local_analysis_disjoint (cfg : LocalConfig)
    (hΔ : ∀ u, G.degree u ≤ cfg.maxDeg) (hK : threshKConst ≤ cfg.threshK)
    (hT : localRoundsConst * (Nat.clog 2 (cfg.maxDeg + 2) + 1) ≤ cfg.rounds)
    (U : Finset V) (hdisj : (U : Set V).PairwiseDisjoint (ball2 G)) :
    prob (tapePMF V cfg) {ρ | ∀ v ∈ U, v ∈ uncoveredSet G cfg ρ} ≤
      ((((cfg.maxDeg + 2 : ℕ) : ℝ) ^ 20)⁻¹) ^ U.card := by
  obtain ⟨h5, hnum⟩ := localRounds_threshold_bounds cfg hT
  let Choice := {v : V // v ∈ U} → Fin 4
  have hcov : {ρ : RandTape V cfg | ∀ v ∈ U, v ∈ uncoveredSet G cfg ρ} ⊆
      ⋃ f ∈ (Finset.univ : Finset Choice),
        {ρ | (Real.exp (decayRateConst * (cfg.rounds : ℝ))) ^ U.card ≤
          ∏ v ∈ U.attach, localSupermartingale G cfg v.1 (f v) cfg.rounds ρ} := by
    intro ρ hall
    have hex : ∀ v : {v : V // v ∈ U}, ∃ i : Fin 4,
        Real.exp (decayRateConst * (cfg.rounds : ℝ)) ≤
          localSupermartingale G cfg v.1 i cfg.rounds ρ :=
      fun v => exists_fin4_supermartingale_large_of_uncovered G cfg hΔ h5 ρ v.1 (hall v.1 v.2)
    let f : Choice := fun v => Classical.choose (hex v)
    refine Set.mem_iUnion₂.mpr ⟨f, Finset.mem_univ f, ?_⟩
    dsimp only [Set.mem_ofPred_eq]
    have hprod : (Real.exp (decayRateConst * (cfg.rounds : ℝ))) ^ U.attach.card ≤
        ∏ v ∈ U.attach, localSupermartingale G cfg v.1 (f v) cfg.rounds ρ := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
        (fun v _ => Classical.choose_spec (hex v))
    simpa only [Finset.card_attach] using hprod
  refine (prob_mono _ hcov).trans ((prob_biUnion_finset_le _ _ _).trans ?_)
  have hper : ∀ f : Choice,
      prob (tapePMF V cfg)
        {ρ | (Real.exp (decayRateConst * (cfg.rounds : ℝ))) ^ U.card ≤
          ∏ v ∈ U.attach, localSupermartingale G cfg v.1 (f v) cfg.rounds ρ} ≤
        (Real.exp (-decayRateConst * (cfg.rounds : ℝ))) ^ U.card := by
    intro f
    let idxFun : V → Fin 4 := fun v => if hv : v ∈ U then f ⟨v, hv⟩ else 0
    have hM_eq : ∀ ρ : RandTape V cfg,
        ∏ v ∈ U.attach, localSupermartingale G cfg v.1 (f v) cfg.rounds ρ =
        ∏ v ∈ U, localSupermartingale G cfg v (idxFun v) cfg.rounds ρ := by
      intro ρ
      rw [← Finset.prod_attach U (fun v => localSupermartingale G cfg v (idxFun v) cfg.rounds ρ)]
      refine Finset.prod_congr rfl fun v _ => ?_
      simp [idxFun, v.2]
    have hsuper := expect_tapePMF_prod_supermartingale U (ball2 G) hdisj
      (fun v => localSupermartingale G cfg v (idxFun v))
      (fun v _ ρ => (localSupermartingale_zero G cfg v (idxFun v) ρ).le)
      (fun v _ t ρ => localSupermartingale_nonneg G cfg v (idxFun v) t ρ)
      (fun v _ t ht ρ s₁ s₂ hagree => localSupermartingale_loc G cfg v (idxFun v) ht ρ hagree)
      (fun v _ t ht ρ => by
        have hs := localSupermartingale_step_le G cfg hΔ hK Finset.univ
          (Finset.subset_univ (ball2 G v)) (idxFun v) ht ρ
        simp_rw [spliceRoundOn_univ] at hs
        exact hs)
    have hnonneg : ∀ ρ : RandTape V cfg,
        0 ≤ ∏ v ∈ U.attach, localSupermartingale G cfg v.1 (f v) cfg.rounds ρ := fun ρ =>
      Finset.prod_nonneg fun v _ => localSupermartingale_nonneg G cfg v.1 (f v) cfg.rounds ρ
    have hmk := markov_le (tapePMF V cfg) hnonneg
      ((Real.exp (decayRateConst * (cfg.rounds : ℝ))) ^ U.card)
    have hexp_le : expect (tapePMF V cfg)
        (fun ρ => ∏ v ∈ U.attach, localSupermartingale G cfg v.1 (f v) cfg.rounds ρ) ≤ 1 := by
      simpa only [hM_eq] using hsuper
    have hprob := (le_div_iff₀' (pow_pos (Real.exp_pos _) U.card)).mpr (hmk.trans hexp_le)
    refine hprob.trans_eq ?_
    rw [one_div, ← inv_pow, ← Real.exp_neg]
    congr 2; ring
  calc ∑ f ∈ (Finset.univ : Finset Choice),
        prob (tapePMF V cfg)
          {ρ | (Real.exp (decayRateConst * (cfg.rounds : ℝ))) ^ U.card ≤
            ∏ v ∈ U.attach, localSupermartingale G cfg v.1 (f v) cfg.rounds ρ}
      ≤ ∑ _f ∈ (Finset.univ : Finset Choice),
          (Real.exp (-decayRateConst * (cfg.rounds : ℝ))) ^ U.card :=
        Finset.sum_le_sum fun f _ => hper f
    _ = ((Finset.univ : Finset Choice).card : ℝ) *
          (Real.exp (-decayRateConst * (cfg.rounds : ℝ))) ^ U.card := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (4 * Real.exp (-decayRateConst * (cfg.rounds : ℝ))) ^ U.card := by
        have hcard : (Finset.univ : Finset Choice).card = 4 ^ U.card := by
          simp [Choice, Fintype.card_pi]
        rw [hcard, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
    _ ≤ ((((cfg.maxDeg + 2 : ℕ) : ℝ) ^ 20)⁻¹) ^ U.card :=
        pow_le_pow_left₀ (by positivity) hnum U.card

end LocalAnalysis

/-! ### 6. Counterexample for the `2^(4*(t - t'))` Sleeping-Mistake Exponent (`main.tex:418`) -/

/-- **Counterexample for `main.tex:418`'s `2^(4*(t - t'))` exponent**:
In the Step-2 Chernoff bound (`main.tex:444`), if the upper degree threshold were `2^(4 * j)`
instead of `2^(3 * j)`, then with `j = 4`, `N = 2^21` independent neighbors each having
`p_{r}(u) = 2^(-5)` gives `d_r(v) = N * 2^(-5) = 2^16 = 2^(4 * 4)` while each neighbor passes the
round-`t''` test `belowDyadic cfg x 5 4` (`x < 2^(B - 1)`) with probability `1/2`. The passing
count `X ~ Bin(2^21, 1/2)` has mean `2^20 = 2^(5 * 4)` and standard deviation `2^10 / √2 > 724`,
so `Pr[X > 2^(5 * 4) + 220] ≥ 1 / 24 > δ^5` (falsifying Claim 2.4 under the `2^(4 * j)`
definition at `main.tex:418`). -/
theorem sleeping_mistake_four_exponent_counterexample :
    ∃ (N : ℕ) (cfg : LocalConfig) (e j : ℕ),
      threshKConst ≤ cfg.threshK ∧
      1 ≤ j ∧ e ≤ cfg.precBits ∧ e = j + 1 ∧
      (N : ℝ) * dyadicProb e = (2 : ℝ) ^ (4 * j) ∧
      deltaConst ^ 5 <
        prob (roundSlicePMF (Fin N) cfg)
          {s | 2 ^ (5 * j) + cfg.threshK <
            ((Finset.univ : Finset (Fin N)).filter fun u =>
              belowDyadic cfg (s u).val e j = true).card} := by
  let M : ℕ := 2 ^ 20
  let N : ℕ := 2 * M
  let cfg : LocalConfig := ⟨1, threshKConst, 5⟩
  have hB : cfg.precBits = 6 := by
    rw [cfg.precBits_eq, cfg.initShift_eq]; decide
  refine ⟨N, cfg, 5, 4, le_rfl, by decide, by omega, rfl, ?_, ?_⟩
  · rw [dyadicProb_eq]
    dsimp only [N, M]
    norm_num
  · -- Centered `±(1/2)` variables for `belowDyadic cfg (s u) 5 4`
    let P : Fin (2 ^ cfg.precBits) → Prop := fun x => x.val < 2 ^ (cfg.precBits - 1)
    let ξ (u : Fin N) (s : RoundSlice (Fin N) cfg) : ℝ :=
      if P (s u) then (1 / 2 : ℝ) else -(1 / 2 : ℝ)
    let Z (s : RoundSlice (Fin N) cfg) : ℝ := ∑ u : Fin N, ξ u s
    have hbd_iff : ∀ (s : RoundSlice (Fin N) cfg) (u : Fin N),
        belowDyadic cfg (s u).val 5 4 = true ↔ P (s u) := by
      intro s u
      rw [belowDyadic_eq_true_iff]
      have : cfg.precBits - 5 + 4 = cfg.precBits - 1 := by omega
      rw [this]
    have hZ_eq : ∀ s : RoundSlice (Fin N) cfg,
        Z s = (((Finset.univ : Finset (Fin N)).filter fun u =>
          belowDyadic cfg (s u).val 5 4 = true).card : ℝ) - (M : ℝ) := by
      intro s
      have hcard :
          ∑ u : Fin N, (if P (s u) then (1 : ℝ) else 0) =
            (((Finset.univ : Finset (Fin N)).filter fun u =>
              belowDyadic cfg (s u).val 5 4 = true).card : ℝ) := by
        have hfilt_eq : (Finset.univ : Finset (Fin N)).filter (fun u => P (s u)) =
            (Finset.univ : Finset (Fin N)).filter (fun u =>
              belowDyadic cfg (s u).val 5 4 = true) := by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hbd_iff]
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul,
          mul_one, hfilt_eq]
      have hlin : Z s = (∑ u : Fin N, (if P (s u) then (1 : ℝ) else 0)) - (M : ℝ) := by
        dsimp only [Z, ξ]
        have hstep : ∀ u : Fin N, (if P (s u) then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) =
            (if P (s u) then (1 : ℝ) else 0) - (1 / 2 : ℝ) := fun u => by split_ifs <;> norm_num
        simp_rw [hstep, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        dsimp only [N]
        push_cast; ring
      rw [hlin, hcard]
    -- Each coordinate `ξ u` has mean `0`, square `1/4`
    have hhalf_prob :
        prob (Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ cfg.precBits))) {x | P x} =
          1 / 2 := by
      dsimp only [P]
      rw [prob_fin_lt_pow_sub (by omega : 1 ≤ cfg.precBits), dyadicProb_eq]
      norm_num
    have hexpect_sub : ∀ f g : RoundSlice (Fin N) cfg → ℝ,
        expect (roundSlicePMF (Fin N) cfg) (fun s => f s - g s) =
          expect (roundSlicePMF (Fin N) cfg) f - expect (roundSlicePMF (Fin N) cfg) g := by
      intro f g
      have h : (fun s => f s - g s) = fun s => f s + (-1 : ℝ) * g s := by funext s; ring
      rw [h, expect_add, expect_const_mul]; ring
    have hmean_ξ : ∀ u : Fin N, expect (roundSlicePMF (Fin N) cfg) (ξ u) = 0 := by
      intro u
      have hrew : ξ u = fun s =>
          (if s ∈ {s : RoundSlice (Fin N) cfg | P (s u)} then (1 : ℝ) else 0) - (1 / 2 : ℝ) := by
        funext s; dsimp only [ξ, Set.mem_ofPred_eq]; split_ifs <;> norm_num
      rw [hrew, hexpect_sub, ← prob_eq_expect_ite, expect_const]
      have hev : {s : RoundSlice (Fin N) cfg | P (s u)} =
          {s : RoundSlice (Fin N) cfg | s u ∈ {x | P x}} := rfl
      rw [hev, prob_roundSlicePMF_eval, hhalf_prob]
      norm_num
    have hsq_ξ : ∀ u s, ξ u s ^ 2 = (1 / 4 : ℝ) := fun u s => by
      dsimp only [ξ]; split_ifs <;> norm_num
    have hmul_ne : ∀ u v : Fin N, u ≠ v →
        expect (roundSlicePMF (Fin N) cfg) (fun s => ξ u s * ξ v s) = 0 := by
      intro u v huv
      rw [expect_roundSlicePMF_mul_of_disjoint (S := {u})
        (fun s₁ s₂ h => by dsimp only [ξ]; rw [h u (Finset.mem_singleton_self u)])
        (fun s₁ s₂ h => by dsimp only [ξ]; rw [h v (by simp [huv.symm])]),
        hmean_ξ u, zero_mul]
    have hEZ2 : expect (roundSlicePMF (Fin N) cfg) (fun s => Z s ^ 2) = (M : ℝ) / 2 := by
      have hexp : ∀ s, Z s ^ 2 = ∑ u : Fin N, ∑ v : Fin N, ξ u s * ξ v s := fun s => by
        dsimp only [Z]; rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => Finset.mul_sum _ _ _
      simp_rw [hexp]
      rw [expect_sum]
      calc ∑ u : Fin N, expect (roundSlicePMF (Fin N) cfg) (fun s => ∑ v : Fin N, ξ u s * ξ v s)
          = ∑ u : Fin N, ∑ v : Fin N,
              expect (roundSlicePMF (Fin N) cfg) (fun s => ξ u s * ξ v s) :=
            Finset.sum_congr rfl fun u _ => expect_sum _ _ _
        _ = ∑ u : Fin N, (1 / 4 : ℝ) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_eq_single u (fun v _ hvu => hmul_ne u v hvu.symm)
              (fun h => absurd (Finset.mem_univ u) h)]
            have : (fun s => ξ u s * ξ u s) = fun _ => (1 / 4 : ℝ) := by
              funext s; rw [← sq, hsq_ξ]
            rw [this, expect_const]
        _ = (M : ℝ) / 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            dsimp only [N]; push_cast; ring
    have hEZ4 : expect (roundSlicePMF (Fin N) cfg) (fun s => Z s ^ 4) ≤ 3 * ((M : ℝ) / 2) ^ 2 := by
      have hexp4 : ∀ s, Z s ^ 4 =
          ∑ u : Fin N, ∑ v : Fin N, ∑ w : Fin N, ∑ x : Fin N,
            ξ u s * ξ v s * ξ w s * ξ x s := fun s => by
        calc Z s ^ 4
            = (∑ u : Fin N, ξ u s) * (Z s * (Z s * Z s)) := by dsimp only [Z]; ring
          _ = ∑ u : Fin N, ξ u s * (Z s * (Z s * Z s)) := Finset.sum_mul _ _ _
          _ = ∑ u : Fin N, ∑ v : Fin N, ξ u s * (ξ v s * (Z s * Z s)) := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [show ξ u s * (Z s * (Z s * Z s)) =
                  ∑ v : Fin N, ξ u s * (ξ v s * (Z s * Z s)) by
                dsimp only [Z]
                rw [Finset.sum_mul, Finset.mul_sum]]
          _ = ∑ u : Fin N, ∑ v : Fin N, ∑ w : Fin N, ξ u s * (ξ v s * (ξ w s * Z s)) := by
              refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
              dsimp only [Z]
              rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
          _ = ∑ u : Fin N, ∑ v : Fin N, ∑ w : Fin N, ∑ x : Fin N,
                ξ u s * ξ v s * ξ w s * ξ x s := by
              refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
                Finset.sum_congr rfl fun w _ => ?_
              dsimp only [Z]
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => by ring
      have hterm4 : ∀ u v w x : Fin N,
          expect (roundSlicePMF (Fin N) cfg) (fun s => ξ u s * ξ v s * ξ w s * ξ x s) =
            if (u = v ∧ w = x) ∨ (u = w ∧ v = x) ∨ (u = x ∧ v = w) then (1 / 16 : ℝ) else 0 := by
        intro u v w x
        by_cases hp : (u = v ∧ w = x) ∨ (u = w ∧ v = x) ∨ (u = x ∧ v = w)
        · simp only [hp, ↓reduceIte]
          have hconst : (fun s => ξ u s * ξ v s * ξ w s * ξ x s) = fun _ => (1 / 16 : ℝ) := by
            funext s
            rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · calc ξ u s * ξ u s * ξ w s * ξ w s = ξ u s ^ 2 * ξ w s ^ 2 := by ring
                _ = 1 / 16 := by rw [hsq_ξ, hsq_ξ]; norm_num
            · calc ξ u s * ξ v s * ξ u s * ξ v s = ξ u s ^ 2 * ξ v s ^ 2 := by ring
                _ = 1 / 16 := by rw [hsq_ξ, hsq_ξ]; norm_num
            · calc ξ u s * ξ v s * ξ v s * ξ u s = ξ u s ^ 2 * ξ v s ^ 2 := by ring
                _ = 1 / 16 := by rw [hsq_ξ, hsq_ξ]; norm_num
          rw [hconst, expect_const]
        · simp only [hp, ↓reduceIte]
          -- At least one index is distinct from all other three, so it factors out with mean 0!
          have hsolo : ∃ a : Fin N,
              (a = u ∧ a ≠ v ∧ a ≠ w ∧ a ≠ x) ∨
              (a = v ∧ a ≠ u ∧ a ≠ w ∧ a ≠ x) ∨
              (a = w ∧ a ≠ u ∧ a ≠ v ∧ a ≠ x) ∨
              (a = x ∧ a ≠ u ∧ a ≠ v ∧ a ≠ w) := by
            by_cases huv : u = v
            · subst huv
              by_cases huw : u = w
              · subst huw
                exact ⟨x, Or.inr (Or.inr (Or.inr ⟨rfl,
                  fun h => hp (Or.inl ⟨rfl, h.symm⟩),
                  fun h => hp (Or.inl ⟨rfl, h.symm⟩),
                  fun h => hp (Or.inl ⟨rfl, h.symm⟩)⟩))⟩
              · by_cases hux : u = x
                · subst hux
                  exact ⟨w, Or.inr (Or.inr (Or.inl ⟨rfl, Ne.symm huw, Ne.symm huw, Ne.symm huw⟩))⟩
                · exact ⟨w, Or.inr (Or.inr (Or.inl ⟨rfl, Ne.symm huw, Ne.symm huw,
                    fun h => hp (Or.inl ⟨rfl, h⟩)⟩))⟩
            · by_cases huw : u = w
              · subst huw
                by_cases hux : u = x
                · subst hux
                  exact ⟨v, Or.inr (Or.inl ⟨rfl, Ne.symm huv, Ne.symm huv, Ne.symm huv⟩)⟩
                · exact ⟨v, Or.inr (Or.inl ⟨rfl, Ne.symm huv, Ne.symm huv,
                    fun h => hp (Or.inr (Or.inl ⟨rfl, h⟩))⟩)⟩
              · by_cases hux : u = x
                · subst hux
                  exact ⟨v, Or.inr (Or.inl ⟨rfl, Ne.symm huv,
                    fun h => hp (Or.inr (Or.inr ⟨rfl, h⟩)), Ne.symm huv⟩)⟩
                · exact ⟨u, Or.inl ⟨rfl, huv, huw, hux⟩⟩
          obtain ⟨a, ha⟩ := hsolo
          have hfac : ∀ (f : RoundSlice (Fin N) cfg → ℝ),
              (∀ s₁ s₂, (∀ y ∉ ({a} : Finset (Fin N)), s₁ y = s₂ y) → f s₁ = f s₂) →
              (∀ s, ξ u s * ξ v s * ξ w s * ξ x s = ξ a s * f s) →
              expect (roundSlicePMF (Fin N) cfg) (fun s => ξ u s * ξ v s * ξ w s * ξ x s) = 0 := by
            intro f hf heq
            simp_rw [heq]
            rw [expect_roundSlicePMF_mul_of_disjoint (S := {a})
              (fun s₁ s₂ h => by dsimp only [ξ]; rw [h a (Finset.mem_singleton_self a)]) hf,
              hmean_ξ a, zero_mul]
          rcases ha with
            ⟨rfl, h1, h2, h3⟩ | ⟨rfl, h1, h2, h3⟩ | ⟨rfl, h1, h2, h3⟩ | ⟨rfl, h1, h2, h3⟩
          · exact hfac (fun s => ξ v s * ξ w s * ξ x s)
              (fun s₁ s₂ h => by
                dsimp only [ξ]
                rw [h v (by simp [h1.symm]), h w (by simp [h2.symm]), h x (by simp [h3.symm])])
              (fun s => by ring)
          · exact hfac (fun s => ξ u s * ξ w s * ξ x s)
              (fun s₁ s₂ h => by
                dsimp only [ξ]
                rw [h u (by simp [h1.symm]), h w (by simp [h2.symm]), h x (by simp [h3.symm])])
              (fun s => by ring)
          · exact hfac (fun s => ξ u s * ξ v s * ξ x s)
              (fun s₁ s₂ h => by
                dsimp only [ξ]
                rw [h u (by simp [h1.symm]), h v (by simp [h2.symm]), h x (by simp [h3.symm])])
              (fun s => by ring)
          · exact hfac (fun s => ξ u s * ξ v s * ξ w s)
              (fun s₁ s₂ h => by
                dsimp only [ξ]
                rw [h u (by simp [h1.symm]), h v (by simp [h2.symm]), h w (by simp [h3.symm])])
              (fun s => by ring)
      simp_rw [hexp4]
      rw [expect_sum]
      calc ∑ u : Fin N, expect (roundSlicePMF (Fin N) cfg)
            (fun s => ∑ v : Fin N, ∑ w : Fin N, ∑ x : Fin N, ξ u s * ξ v s * ξ w s * ξ x s)
          = ∑ u : Fin N, ∑ v : Fin N, ∑ w : Fin N, ∑ x : Fin N,
              expect (roundSlicePMF (Fin N) cfg) (fun s => ξ u s * ξ v s * ξ w s * ξ x s) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [expect_sum]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [expect_sum]
            exact Finset.sum_congr rfl fun w _ => expect_sum _ _ _
        _ ≤ ∑ u : Fin N, ∑ v : Fin N, ∑ w : Fin N, ∑ x : Fin N,
              ((if u = v ∧ w = x then (1 / 16 : ℝ) else 0) +
               (if u = w ∧ v = x then (1 / 16 : ℝ) else 0) +
               (if u = x ∧ v = w then (1 / 16 : ℝ) else 0)) := by
            refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
              Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun x _ => ?_
            rw [hterm4 u v w x]
            have ha : 0 ≤ if u = v ∧ w = x then (1 / 16 : ℝ) else 0 := by split_ifs <;> norm_num
            have hb : 0 ≤ if u = w ∧ v = x then (1 / 16 : ℝ) else 0 := by split_ifs <;> norm_num
            have hc : 0 ≤ if u = x ∧ v = w then (1 / 16 : ℝ) else 0 := by split_ifs <;> norm_num
            by_cases h : (u = v ∧ w = x) ∨ (u = w ∧ v = x) ∨ (u = x ∧ v = w)
            · simp only [h, ↓reduceIte]
              rcases h with h1 | h2 | h3
              · have h1' : (if u = v ∧ w = x then (1 / 16 : ℝ) else 0) = 1 / 16 :=
                  ite_eq_left_of_eq_true _ _ (eq_true h1)
                linarith
              · have h2' : (if u = w ∧ v = x then (1 / 16 : ℝ) else 0) = 1 / 16 :=
                  ite_eq_left_of_eq_true _ _ (eq_true h2)
                linarith
              · have h3' : (if u = x ∧ v = w then (1 / 16 : ℝ) else 0) = 1 / 16 :=
                  ite_eq_left_of_eq_true _ _ (eq_true h3)
                linarith
            · simp only [h, ↓reduceIte]; linarith
        _ = 3 * ((M : ℝ) / 2) ^ 2 := by
            simp_rw [Finset.sum_add_distrib]
            have h1 : ∑ u : Fin N, ∑ v : Fin N, ∑ w : Fin N, ∑ x : Fin N,
                (if u = v ∧ w = x then (1 / 16 : ℝ) else 0) = (N : ℝ) ^ 2 / 16 := by
              have hinner : ∀ u : Fin N, ∑ v : Fin N, ∑ w : Fin N, ∑ x : Fin N,
                  (if u = v ∧ w = x then (1 / 16 : ℝ) else 0) = (N : ℝ) / 16 := by
                intro u
                rw [Finset.sum_eq_single u (fun v _ hvu => Finset.sum_eq_zero fun w _ =>
                  Finset.sum_eq_zero fun x _ => by simp [hvu.symm])
                  (fun h => absurd (Finset.mem_univ u) h)]
                simp only [true_and]
                calc ∑ w : Fin N, ∑ x : Fin N, (if w = x then (1 / 16 : ℝ) else 0)
                    = ∑ _w : Fin N, (1 / 16 : ℝ) := by
                      refine Finset.sum_congr rfl fun w _ => ?_
                      rw [Finset.sum_eq_single w (fun x _ hxw => by simp [hxw.symm])
                        (fun h => absurd (Finset.mem_univ w) h)]
                      simp
                  _ = (N : ℝ) / 16 := by
                      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
              simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
            have h2 : ∑ u : Fin N, ∑ v : Fin N, ∑ w : Fin N, ∑ x : Fin N,
                (if u = w ∧ v = x then (1 / 16 : ℝ) else 0) = (N : ℝ) ^ 2 / 16 := by
              have hinner : ∀ u v : Fin N, ∑ w : Fin N, ∑ x : Fin N,
                  (if u = w ∧ v = x then (1 / 16 : ℝ) else 0) = (1 / 16 : ℝ) := by
                intro u v
                rw [Finset.sum_eq_single u (fun w _ hwu => Finset.sum_eq_zero fun x _ =>
                  by simp [hwu.symm]) (fun h => absurd (Finset.mem_univ u) h)]
                rw [Finset.sum_eq_single v (fun x _ hxv => by simp [hxv.symm])
                  (fun h => absurd (Finset.mem_univ v) h)]
                simp
              simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
            have h3 : ∑ u : Fin N, ∑ v : Fin N, ∑ w : Fin N, ∑ x : Fin N,
                (if u = x ∧ v = w then (1 / 16 : ℝ) else 0) = (N : ℝ) ^ 2 / 16 := by
              have hinner : ∀ u v : Fin N, ∑ w : Fin N, ∑ x : Fin N,
                  (if u = x ∧ v = w then (1 / 16 : ℝ) else 0) = (1 / 16 : ℝ) := by
                intro u v
                rw [Finset.sum_eq_single v (fun w _ hwv => Finset.sum_eq_zero fun x _ =>
                  by simp [hwv.symm]) (fun h => absurd (Finset.mem_univ v) h)]
                rw [Finset.sum_eq_single u (fun x _ hxu => by simp [hxu.symm])
                  (fun h => absurd (Finset.mem_univ u) h)]
                simp
              simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
            rw [h1, h2, h3]
            dsimp only [N]; push_cast; ring
    -- Paley-Zygmund on `Z^2` for threshold `K = 220`
    let Epos : Set (RoundSlice (Fin N) cfg) := {s | (cfg.threshK : ℝ) < Z s}
    let Eneg : Set (RoundSlice (Fin N) cfg) := {s | Z s < -(cfg.threshK : ℝ)}
    let Eabs : Set (RoundSlice (Fin N) cfg) := Epos ∪ Eneg
    have hEpos_eq : Epos = {s | 2 ^ (5 * 4) + cfg.threshK <
        ((Finset.univ : Finset (Fin N)).filter fun u =>
          belowDyadic cfg (s u).val 5 4 = true).card} := by
      ext s
      simp only [Epos, Set.mem_ofPred_eq, hZ_eq s]
      have hM_eq : M = 2 ^ (5 * 4) := rfl
      rw [hM_eq]
      constructor
      · intro h
        have hlt : ((2 ^ (5 * 4) + cfg.threshK : ℕ) : ℝ) <
            (((Finset.univ : Finset (Fin N)).filter fun u =>
              belowDyadic cfg (s u).val 5 4 = true).card : ℝ) := by
          rw [Nat.cast_add]; linarith
        exact_mod_cast hlt
      · intro h
        have hlt : ((2 ^ (5 * 4) + cfg.threshK : ℕ) : ℝ) <
            (((Finset.univ : Finset (Fin N)).filter fun u =>
              belowDyadic cfg (s u).val 5 4 = true).card : ℝ) := by exact_mod_cast h
        rw [Nat.cast_add] at hlt; linarith
    -- Symmetry bijection `rev` maps `Epos` to `Eneg` preserving `roundSlicePMF`
    let rev : RoundSlice (Fin N) cfg ≃ RoundSlice (Fin N) cfg :=
      { toFun := fun s u => ⟨2 ^ cfg.precBits - 1 - (s u).val, by have := (s u).isLt; omega⟩
        invFun := fun s u => ⟨2 ^ cfg.precBits - 1 - (s u).val, by have := (s u).isLt; omega⟩
        left_inv := fun s => by funext u; ext; dsimp only; have := (s u).isLt; omega
        right_inv := fun s => by funext u; ext; dsimp only; have := (s u).isLt; omega }
    have hZ_rev : ∀ s, Z (rev s) = -Z s := by
      intro s
      dsimp only [Z, ξ]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hiff : P (rev s u) ↔ ¬ P (s u) := by
        dsimp only [P, rev, Equiv.coe_fn_mk]
        have hlt := (s u).isLt
        have h2B : 2 ^ cfg.precBits = 2 * 2 ^ (cfg.precBits - 1) := by rw [hB]; decide
        omega
      by_cases hp : P (s u)
      · have hnr : ¬ P (rev s u) := fun h => (hiff.mp h) hp
        simp only [hp, hnr, ↓reduceIte]
      · have hr : P (rev s u) := hiff.mpr hp
        simp only [hp, hr, ↓reduceIte, neg_neg]
    have hsym : prob (roundSlicePMF (Fin N) cfg) Eneg = prob (roundSlicePMF (Fin N) cfg) Epos := by
      classical
      rw [prob_eq_expect_ite, prob_eq_expect_ite, expect_eq_sum, expect_eq_sum]
      refine Fintype.sum_equiv rev _ _ fun s => ?_
      have hpmf : (roundSlicePMF (Fin N) cfg) (rev s) = (roundSlicePMF (Fin N) cfg) s := by
        rw [roundSlicePMF_eq_pi, Cslib.Probability.PMF.pi_apply, Cslib.Probability.PMF.pi_apply]
        refine Finset.prod_congr rfl fun u _ => ?_
        simp [Cslib.Probability.PMF.uniformOfFintype]
      have hmem : rev s ∈ Epos ↔ s ∈ Eneg := by
        simp only [Epos, Eneg, Set.mem_ofPred_eq, hZ_rev s]
        constructor <;> intro h <;> linarith
      rw [hpmf]
      simp only [hmem]
    -- Cauchy-Schwarz / Paley-Zygmund: `Pr[Eabs] ≥ 1 / 12`
    have htail_exp : (M : ℝ) / 4 ≤
        expect (roundSlicePMF (Fin N) cfg) (fun s => if s ∈ Eabs then Z s ^ 2 else 0) := by
      have hpt : ∀ s, Z s ^ 2 ≤ (cfg.threshK : ℝ) ^ 2 + if s ∈ Eabs then Z s ^ 2 else 0 := by
        intro s
        by_cases h : s ∈ Eabs
        · simp only [h, ↓reduceIte]; linarith [sq_nonneg (cfg.threshK : ℝ)]
        · simp only [h, ↓reduceIte, add_zero]
          have h1 : Z s ≤ (cfg.threshK : ℝ) := by
            by_contra hgt; push Not at hgt; exact h (Or.inl hgt)
          have h2 : -(cfg.threshK : ℝ) ≤ Z s := by
            by_contra hlt; push Not at hlt; exact h (Or.inr hlt)
          nlinarith
      have hexp := (expect_mono (roundSlicePMF (Fin N) cfg) hpt).trans_eq
        (expect_add (roundSlicePMF (Fin N) cfg) _ _)
      rw [expect_const, hEZ2] at hexp
      have hK2 : (cfg.threshK : ℝ) ^ 2 ≤ (M : ℝ) / 4 := by
        dsimp only [cfg, M]; rw [threshKConst_eq]; norm_num
      linarith
    have hCS : (expect (roundSlicePMF (Fin N) cfg) (fun s => if s ∈ Eabs then Z s ^ 2 else 0)) ^ 2 ≤
        expect (roundSlicePMF (Fin N) cfg) (fun s => Z s ^ 4) *
          prob (roundSlicePMF (Fin N) cfg) Eabs := by
      classical
      let A := expect (roundSlicePMF (Fin N) cfg) (fun s => Z s ^ 4)
      let B := expect (roundSlicePMF (Fin N) cfg) (fun s => if s ∈ Eabs then Z s ^ 2 else 0)
      let C := prob (roundSlicePMF (Fin N) cfg) Eabs
      have hquad : 0 ≤ expect (roundSlicePMF (Fin N) cfg)
          (fun s => (C * Z s ^ 2 - B * (if s ∈ Eabs then (1 : ℝ) else 0)) ^ 2) :=
        expect_nonneg _ fun s => sq_nonneg _
      have hexpand :
          expect (roundSlicePMF (Fin N) cfg)
            (fun s => (C * Z s ^ 2 - B * (if s ∈ Eabs then (1 : ℝ) else 0)) ^ 2) =
          C ^ 2 * A - 2 * C * B ^ 2 + B ^ 2 * C := by
        have hpt : ∀ s, (C * Z s ^ 2 - B * (if s ∈ Eabs then (1 : ℝ) else 0)) ^ 2 =
            (C ^ 2) * (Z s ^ 4) - (2 * C * B) * (if s ∈ Eabs then Z s ^ 2 else 0) +
              (B ^ 2) * (if s ∈ Eabs then (1 : ℝ) else 0) := fun s => by
          by_cases h : s ∈ Eabs <;> simp only [h, ↓reduceIte] <;> ring
        simp_rw [hpt]
        rw [expect_add, hexpect_sub, expect_const_mul, expect_const_mul, expect_const_mul,
          ← prob_eq_expect_ite]
        dsimp only [A, B, C]; ring
      rw [hexpand] at hquad
      have hC0 : 0 ≤ C := prob_nonneg _ _
      by_cases hCpos : 0 < C
      · nlinarith
      · have hCeq : C = 0 := le_antisymm (not_lt.mp hCpos) hC0
        have hB0 : B = 0 := by
          have hsub : ∀ s, (if s ∈ Eabs then Z s ^ 2 else 0) ≤
              ((N : ℝ) ^ 2) * (if s ∈ Eabs then (1 : ℝ) else 0) := by
            intro s
            by_cases h : s ∈ Eabs
            · simp only [h, ↓reduceIte, mul_one]
              have hZle : |Z s| ≤ (N : ℝ) := by
                dsimp only [Z]
                calc |∑ u : Fin N, ξ u s| ≤ ∑ u : Fin N, |ξ u s| := Finset.abs_sum_le_sum_abs _ _
                  _ ≤ ∑ _u : Fin N, (1 : ℝ) := Finset.sum_le_sum fun u _ => by
                      dsimp only [ξ]; split_ifs <;> norm_num
                  _ = (N : ℝ) := by simp
              calc Z s ^ 2 = |Z s| ^ 2 := (sq_abs _).symm
                _ ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hZle 2
            · simp only [h, ↓reduceIte, mul_zero, le_rfl]
          have hBle : B ≤ (N : ℝ) ^ 2 * C := by
            dsimp only [B, C]
            rw [prob_eq_expect_ite, ← expect_const_mul]
            exact expect_mono _ hsub
          have hBge : 0 ≤ B := expect_nonneg _ fun s => by split_ifs <;> positivity
          rw [hCeq, mul_zero] at hBle
          exact le_antisymm hBle hBge
        change B ^ 2 ≤ A * C
        rw [hB0, hCeq]; norm_num
    have hEabs_ge : (1 / 12 : ℝ) ≤ prob (roundSlicePMF (Fin N) cfg) Eabs := by
      have hMpos : (0 : ℝ) < (M : ℝ) := by dsimp only [M]; norm_num
      have h1 : ((M : ℝ) / 4) ^ 2 ≤ (3 * ((M : ℝ) / 2) ^ 2) *
          prob (roundSlicePMF (Fin N) cfg) Eabs := by
        calc ((M : ℝ) / 4) ^ 2
            ≤ (expect (roundSlicePMF (Fin N) cfg) (fun s => if s ∈ Eabs then Z s ^ 2 else 0)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) htail_exp 2
          _ ≤ expect (roundSlicePMF (Fin N) cfg) (fun s => Z s ^ 4) *
                prob (roundSlicePMF (Fin N) cfg) Eabs := hCS
          _ ≤ (3 * ((M : ℝ) / 2) ^ 2) * prob (roundSlicePMF (Fin N) cfg) Eabs :=
              mul_le_mul_of_nonneg_right hEZ4 (prob_nonneg _ _)
      nlinarith
    have hunion := prob_union_le (roundSlicePMF (Fin N) cfg) Epos Eneg
    rw [hsym] at hunion
    have hEpos_ge : (1 / 24 : ℝ) ≤ prob (roundSlicePMF (Fin N) cfg) Epos := by linarith
    rw [← hEpos_eq]
    have hδ5 : deltaConst ^ 5 < 1 / 24 := by rw [deltaConst_eq]; norm_num
    linarith

attribute [nolint defsWithUnderscore] survivalSupermartingale localSupermartingale

end Papers.arxiv_2210_01104
