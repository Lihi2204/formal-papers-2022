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

public import Papers.arxiv_2210_01104.SleepMistakes
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Per-Round Degree Dynamics and Wrong-Move Claims (Claims 2.6, 2.7, 2.9, 2.10)

Formalizes the round-type definitions, conditional sleeping probability, heavy/secretly-dead
neighbor classification, generic indicator supermartingales, and Claims 2.6, 2.7, 2.9, and 2.10 of
Section 2.4 of `arXiv:2210.01104` (`main.tex:422-513`):

* **Claim 2.6 (`clm:wrongDown`)**: wrong-down probability `≤ δ` unconditionally and `≤ 2δ`
  conditioned on any event of probability `≥ 1 - δ^5`.
* **Claim 2.7 (`clm: heavy`)**: heavy halving failure probability `≤ δ / 4` unconditionally.
* **Claim 2.9 (`clm:wrongUp`)**: Part 1 (`Pr[d_{t+1}(v) > 0.7 d_t(v)] ≤ 5δ` independent of
  `V \ Γ²(v)`) and Part 2 (amortized drop `d_{t''}(v) ≤ 0.7^{t'' - t'} d_{t'}(v)`).
* **Claim 2.10 (`clm:totalWrong`)**: total wrong moves `≤ 20 δ T` with probability
  `≥ 1 - exp(-(5 / 2) δ T)` independent of `V \ Γ²(v)`.
-/

public section

namespace Papers.arxiv_2210_01104

open Finset

/-! ### 1. Generic Indicator Supermartingale -/

section IndicatorSupermartingale

/-- Generic indicator supermartingale `∏_{r=1}^t ((if E r ρ then 2 else 1) * exp (-p))`. -/
noncomputable def indicatorSupermartingale {V : Type*} (cfg : LocalConfig)
    (E : ℕ → RandTape V cfg → Bool) (p : ℝ) (t : ℕ) (ρ : RandTape V cfg) : ℝ :=
  ∏ r ∈ Finset.Icc 1 t, (if E r ρ then (2 : ℝ) else 1) * Real.exp (-p)

theorem indicatorSupermartingale_zero {V : Type*} (cfg : LocalConfig)
    (E : ℕ → RandTape V cfg → Bool) (p : ℝ) (ρ : RandTape V cfg) :
    indicatorSupermartingale cfg E p 0 ρ = 1 := by
  change (∏ r ∈ Finset.Icc 1 0,
    (if E r (ρ : RandTape V cfg) then (2 : ℝ) else 1) * Real.exp (-p)) = 1
  simp

theorem indicatorSupermartingale_nonneg {V : Type*} (cfg : LocalConfig)
    (E : ℕ → RandTape V cfg → Bool) (p : ℝ) (t : ℕ) (ρ : RandTape V cfg) :
    0 ≤ indicatorSupermartingale cfg E p t ρ :=
  Finset.prod_nonneg fun r _ =>
    mul_nonneg (by cases E r (ρ : RandTape V cfg) <;> norm_num) (Real.exp_pos _).le

theorem indicatorSupermartingale_step_le {V : Type*} [Fintype V] [DecidableEq V]
    (cfg : LocalConfig) (E : ℕ → RandTape V cfg → Bool)
    (p : ℝ) (S : Finset V) {t : ℕ} (ht : t < cfg.rounds) (ρ : RandTape V cfg)
    (hcausal : ∀ r ∈ Finset.Icc 1 t, ∀ slice,
      E r (spliceRoundOn ρ S ⟨t, ht⟩ slice) = E r ρ)
    (hstep : prob (roundSlicePMF V cfg)
      {slice | E (t + 1) (spliceRoundOn ρ S ⟨t, ht⟩ slice) = true} ≤ p) :
    expect (roundSlicePMF V cfg)
      (fun slice => indicatorSupermartingale cfg E p (t + 1) (spliceRoundOn ρ S ⟨t, ht⟩ slice)) ≤
      indicatorSupermartingale cfg E p t ρ := by
  have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hfact : ∀ slice : RoundSlice V cfg,
      indicatorSupermartingale cfg E p (t + 1) (spliceRoundOn ρ S ⟨t, ht⟩ slice) =
        indicatorSupermartingale cfg E p t ρ *
          ((if E (t + 1) (spliceRoundOn ρ S ⟨t, ht⟩ slice) then (2 : ℝ) else 1) *
            Real.exp (-p)) := by
    intro slice
    unfold indicatorSupermartingale
    rw [hIcc, Finset.prod_insert (by simp), mul_comm]
    congr 1
    exact Finset.prod_congr rfl fun r hr => by rw [hcausal r hr slice]
  simp_rw [hfact]
  rw [expect_const_mul]
  calc indicatorSupermartingale cfg E p t ρ *
        expect (roundSlicePMF V cfg) (fun slice =>
          (if E (t + 1) (spliceRoundOn ρ S ⟨t, ht⟩ slice) then (2 : ℝ) else 1) * Real.exp (-p))
      ≤ indicatorSupermartingale cfg E p t ρ * 1 :=
        mul_le_mul_of_nonneg_left
          (expect_exp_indicator_step_le_one (roundSlicePMF V cfg) _ hstep)
          (indicatorSupermartingale_nonneg cfg E p t ρ)
    _ = indicatorSupermartingale cfg E p t ρ := mul_one _

/-- Lower bound on `indicatorSupermartingale` when at least `2 * p * T` rounds trigger `E`:
`exp ((1 / 4) * p * T) ≤ indicatorSupermartingale cfg E p T ρ`. -/
theorem exp_le_indicatorSupermartingale_of_card_ge {V : Type*} (cfg : LocalConfig)
    (E : ℕ → RandTape V cfg → Bool) (p : ℝ) (ρ : RandTape V cfg)
    (hcard : 2 * p * (cfg.rounds : ℝ) ≤
      (((Finset.Icc 1 cfg.rounds).filter fun r => E r ρ = true).card : ℝ)) :
    Real.exp ((1 / 4 : ℝ) * p * (cfg.rounds : ℝ)) ≤
      indicatorSupermartingale cfg E p cfg.rounds ρ := by
  unfold indicatorSupermartingale
  rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]
  have hlen : cfg.rounds + 1 - 1 = cfg.rounds := by omega
  rw [hlen, ← Real.exp_nat_mul]
  have h2 : ∏ r ∈ Finset.Icc 1 cfg.rounds, (if E r ρ = true then (2 : ℝ) else 1) =
      (2 : ℝ) ^ ((Finset.Icc 1 cfg.rounds).filter fun r => E r ρ = true).card := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rw [h2, show (2 : ℝ) ^ ((Finset.Icc 1 cfg.rounds).filter fun r => E r ρ = true).card =
      Real.exp ((((Finset.Icc 1 cfg.rounds).filter fun r => E r ρ = true).card : ℝ) *
        Real.log 2) by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]]
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hlog := five_eighths_lt_log_two
  have hT0 : (0 : ℝ) ≤ (cfg.rounds : ℝ) := Nat.cast_nonneg _
  nlinarith

theorem indicatorSupermartingale_loc {V : Type*} (cfg : LocalConfig)
    (E : ℕ → RandTape V cfg → Bool) (p : ℝ) (B : Finset V) {t : ℕ} (ht : t < cfg.rounds)
    (ρ : RandTape V cfg) {s₁ s₂ : RoundSlice V cfg}
    (hcausal : ∀ r ∈ Finset.Icc 1 t,
      E r (spliceRound ρ ⟨t, ht⟩ s₁) = E r (spliceRound ρ ⟨t, ht⟩ s₂))
    (hloc : (∀ u ∈ B, s₁ u = s₂ u) →
      E (t + 1) (spliceRound ρ ⟨t, ht⟩ s₁) = E (t + 1) (spliceRound ρ ⟨t, ht⟩ s₂))
    (hagree : ∀ u ∈ B, s₁ u = s₂ u) :
    indicatorSupermartingale cfg E p (t + 1) (spliceRound ρ ⟨t, ht⟩ s₁) =
      indicatorSupermartingale cfg E p (t + 1) (spliceRound ρ ⟨t, ht⟩ s₂) := by
  unfold indicatorSupermartingale
  refine Finset.prod_congr rfl fun r hr => ?_
  rw [Finset.mem_Icc] at hr
  rcases eq_or_lt_of_le hr.2 with rfl | hlt
  · rw [hloc hagree]
  · rw [hcausal r (Finset.mem_Icc.mpr ⟨hr.1, by omega⟩)]

end IndicatorSupermartingale

/-! ### 2. Round Classification and Claims 2.6, 2.7, 2.9, 2.10 -/

section DegreeClaims

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
/-- Round `t` is light for `v` (`main.tex:425`): not sleeping and `d_t(v) ≤ δ`. -/
def IsLightRound (cfg : LocalConfig) (ρ : RandTape V cfg) (t : ℕ) (v : V) : Prop :=
  isSleeping G cfg ρ t v = false ∧ degSum G cfg ρ t v ≤ deltaConst

omit [DecidableEq V] in
/-- Round `t` is heavy for `v` (`main.tex:424`): not sleeping and `d_t(v) ≥ C_δ = 11`. -/
def IsHeavyRound (cfg : LocalConfig) (ρ : RandTape V cfg) (t : ℕ) (v : V) : Prop :=
  isSleeping G cfg ρ t v = false ∧ heavyConst ≤ degSum G cfg ρ t v

omit [DecidableEq V] in
/-- Round `t` is moderate for `v` (`main.tex:426`): not sleeping and `δ < d_t(v) < C_δ`. -/
def IsModerateRound (cfg : LocalConfig) (ρ : RandTape V cfg) (t : ℕ) (v : V) : Prop :=
  isSleeping G cfg ρ t v = false ∧ deltaConst < degSum G cfg ρ t v ∧
    degSum G cfg ρ t v < heavyConst

omit [DecidableEq V] in
/-- Round `t` is a wrong down move (`main.tex:427`): `d_t(v) ≤ δ` yet some neighbor is marked. -/
def IsWrongDownEvent (cfg : LocalConfig) (ρ : RandTape V cfg) (t : ℕ) (v : V) : Prop :=
  degSum G cfg ρ t v ≤ deltaConst ∧ ∃ u ∈ G.neighborFinset v, isMarked G cfg ρ t u = true

omit [DecidableEq V] in
/-- Extended `3δ`-wrong-down event used in the two-threshold potential proof of Lemma 2.13:
`d_t(v) ≤ 3δ` yet some neighbor is marked. -/
def IsWrongDown3Event (cfg : LocalConfig) (ρ : RandTape V cfg) (t : ℕ) (v : V) : Prop :=
  degSum G cfg ρ t v ≤ 3 * deltaConst ∧
    (∃ u ∈ G.neighborFinset v, isMarked G cfg ρ t u = true)

omit [DecidableEq V] in
theorem isWrongDown3Event_iff (cfg : LocalConfig) (ρ : RandTape V cfg) (t : ℕ) (v : V) :
    IsWrongDown3Event G cfg ρ t v ↔
      degSum G cfg ρ t v ≤ 3 * deltaConst ∧
        (∃ u ∈ G.neighborFinset v, isMarked G cfg ρ t u = true) := by rfl

/-- Conditional probability `q_t(w) = Pr[isSleeping t w = true | ℱ_{t-1}]` (`ℱ_{t-1}`-measurable).
-/
noncomputable def sleepProb (cfg : LocalConfig) (ρ : RandTape V cfg) (t : ℕ) (w : V) : ℝ :=
  if ht : 1 ≤ t ∧ t ≤ cfg.rounds then
    prob (roundSlicePMF V cfg)
      {slice | isSleeping G cfg (spliceRound ρ ⟨t - 1, by omega⟩ slice) t w = true}
  else 0

theorem sleepProb_eq_prob (cfg : LocalConfig) (ρ : RandTape V cfg) {t : ℕ}
    (ht : t < cfg.rounds) (w : V) :
    sleepProb G cfg ρ (t + 1) w =
      prob (roundSlicePMF V cfg)
        {slice | isSleeping G cfg (spliceRound ρ ⟨t, ht⟩ slice) (t + 1) w = true} := by
  unfold sleepProb
  have hcond : 1 ≤ t + 1 ∧ t + 1 ≤ cfg.rounds := ⟨by omega, by omega⟩
  simp only [hcond, and_self, ↓reduceDIte, Nat.add_sub_cancel]

theorem sleepProb_eq_of_rand_agree (cfg : LocalConfig) {ρ₁ ρ₂ : RandTape V cfg} {t : ℕ}
    (hagree : ∀ u s, 1 ≤ s → s ≤ t - 1 → randVal ρ₁ u s = randVal ρ₂ u s) (w : V) :
    sleepProb G cfg ρ₁ t w = sleepProb G cfg ρ₂ t w := by
  by_cases hcond : 1 ≤ t ∧ t ≤ cfg.rounds
  · obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    have hk : k < cfg.rounds := by omega
    rw [sleepProb_eq_prob G cfg ρ₁ hk w, sleepProb_eq_prob G cfg ρ₂ hk w]
    congr 1
    ext slice
    simp only [Set.mem_ofPred_eq]
    have hpre : ∀ u s, 1 ≤ s → s ≤ k →
        randVal (spliceRound ρ₁ ⟨k, hk⟩ slice) u s =
          randVal (spliceRound ρ₂ ⟨k, hk⟩ slice) u s := by
      intro u s hs1 hs2
      rw [← spliceRoundOn_univ, ← spliceRoundOn_univ,
        randVal_spliceRoundOn_ne_nat _ _ _ _ _ (by omega),
        randVal_spliceRoundOn_ne_nat _ _ _ _ _ (by omega)]
      exact hagree u s hs1 (by omega)
    have hcurr : ∀ u ∈ G.neighborFinset w,
        randVal (spliceRound ρ₁ ⟨k, hk⟩ slice) u (k + 1) =
          randVal (spliceRound ρ₂ ⟨k, hk⟩ slice) u (k + 1) := by
      intro u _
      rw [← spliceRoundOn_univ, ← spliceRoundOn_univ,
        randVal_spliceRoundOn_eq_nat, randVal_spliceRoundOn_eq_nat]
      simp only [Finset.mem_univ, ↓reduceIte]
    rw [isSleeping_iff_preSleeping_or_ownSleeping G cfg _ hcond.1 hcond.2 w,
      isSleeping_iff_preSleeping_or_ownSleeping G cfg _ hcond.1 hcond.2 w,
      preSleeping_iff_of_rand_agree G cfg (fun u s hs1 hs2 => hpre u s hs1 (by omega)) w,
      ownSleeping_eq_of_nbr_rand_agree G cfg hcond.1 hcond.2 w
        (fun u s hs1 hs2 => hpre u s hs1 (by omega)) hcurr]
  · unfold sleepProb
    simp only [hcond, ↓reduceDIte]

omit [DecidableEq V] in
/-- Whether `w` is secretly dead at the start of round `t`: some neighbor `u ∈ Γ(w)` already joined
`I` in an earlier round `r ∈ [1, t - 1]` (`ℱ_{t-1}`-measurable). -/
def IsSecretlyDead (cfg : LocalConfig) (ρ : RandTape V cfg) (t : ℕ) (w : V) : Prop :=
  ∃ r ∈ Finset.Icc 1 (t - 1), ∃ u ∈ G.neighborFinset w, joinedInRound G cfg ρ r u = true

omit [DecidableEq V] in
theorem isSecretlyDead_iff (cfg : LocalConfig) (ρ : RandTape V cfg) (t : ℕ) (w : V) :
    IsSecretlyDead G cfg ρ t w ↔
      ∃ r ∈ Finset.Icc 1 (t - 1), ∃ u ∈ G.neighborFinset w, joinedInRound G cfg ρ r u = true :=
  by rfl

omit [DecidableEq V] in
theorem isSecretlyDead_iff_of_rand_agree (cfg : LocalConfig) {ρ₁ ρ₂ : RandTape V cfg} {t : ℕ}
    (hagree : ∀ u s, 1 ≤ s → s ≤ t - 1 → randVal ρ₁ u s = randVal ρ₂ u s) (w : V) :
    IsSecretlyDead G cfg ρ₁ t w ↔ IsSecretlyDead G cfg ρ₂ t w := by
  have hst := localState_eq_of_rand_agree G cfg hagree
  unfold IsSecretlyDead
  refine exists_congr fun r => and_congr_right fun hr => exists_congr fun u =>
    and_congr_right fun _ => ?_
  rw [joinedInRound_eq, joinedInRound_eq, (hst r (Finset.mem_Icc.mp hr).2 u).2.2.1 r
    (Finset.mem_Icc.mp hr).2]

omit [DecidableEq V] in
/-- If `w` is secretly dead at round `t` and not sleeping in round `t`, then `w` dies in Step 1 of
round `t`, so `effProb (t + 1) w = 0`. -/
theorem effProb_succ_eq_zero_of_secretlyDead (cfg : LocalConfig) (ρ : RandTape V cfg) {t : ℕ}
    (ht1 : 1 ≤ t) (htT : t ≤ cfg.rounds) {w : V} (hsec : IsSecretlyDead G cfg ρ t w)
    (hnslp : isSleeping G cfg ρ t w = false) :
    effProb G cfg ρ (t + 1) w = 0 := by
  obtain ⟨r, hr, u, hu, hju⟩ := hsec
  rw [Finset.mem_Icc] at hr
  have hsu := joinedInRound_spec G cfg ρ hr.1 hju
  have hu_mem : u ∈ (localState G cfg ρ (t - 1) w).relNbrs r :=
    mem_relNbrs_of_isMarked G cfg ρ hr.1 (by omega) ((G.mem_neighborFinset w u).mp hu)
      hsu.2.2.1 (t - 1)
  have hd1 : isDeadAfterStep1 G cfg ρ t w = true := by
    rw [isDeadAfterStep1_eq_true_iff]
    right
    exact ⟨by rwa [← isSleeping_eq], r, Finset.mem_Icc.mpr hr, u, hu_mem, hju⟩
  have hdead : (localState G cfg ρ t w).dead = true := by
    rw [dead_round_eq G cfg ρ ht1 w, hd1]; rfl
  rw [effProb_eq_ite, Nat.add_sub_cancel, hdead]; rfl

/-- `ℱ_{t-1}`-measurable heavy-or-high-sleep-or-secretly-dead neighbor set `H_t^*(v)`. -/
noncomputable def heavyOrSleepNbrs (cfg : LocalConfig) (ρ : RandTape V cfg) (t : ℕ) (v : V) :
    Finset V := by
  classical
  exact (G.neighborFinset v).filter fun w =>
    (localState G cfg ρ (t - 1) w).dead = false ∧
      (heavyConst ≤ degSum G cfg ρ t w ∨
        1 - deltaConst / 4 ≤ sleepProb G cfg ρ t w ∨
        IsSecretlyDead G cfg ρ t w)

theorem mem_heavyOrSleepNbrs (cfg : LocalConfig) (ρ : RandTape V cfg) (t : ℕ) (v w : V) :
    w ∈ heavyOrSleepNbrs G cfg ρ t v ↔
      w ∈ G.neighborFinset v ∧
        (localState G cfg ρ (t - 1) w).dead = false ∧
        (heavyConst ≤ degSum G cfg ρ t w ∨
          1 - deltaConst / 4 ≤ sleepProb G cfg ρ t w ∨
          IsSecretlyDead G cfg ρ t w) := by
  classical
  unfold heavyOrSleepNbrs
  simp only [Finset.mem_filter (p := fun u => (localState G cfg ρ (t - 1) u).dead = false ∧ _)]

theorem heavyOrSleepNbrs_subset (cfg : LocalConfig) (ρ : RandTape V cfg) (t : ℕ) (v : V) :
    heavyOrSleepNbrs G cfg ρ t v ⊆ G.neighborFinset v := fun w hw =>
  ((mem_heavyOrSleepNbrs G cfg ρ t v w).mp hw).1

theorem heavyOrSleepNbrs_eq_of_rand_agree (cfg : LocalConfig) {ρ₁ ρ₂ : RandTape V cfg} {t : ℕ}
    (hagree : ∀ u s, 1 ≤ s → s ≤ t - 1 → randVal ρ₁ u s = randVal ρ₂ u s) (v : V) :
    heavyOrSleepNbrs G cfg ρ₁ t v = heavyOrSleepNbrs G cfg ρ₂ t v := by
  have hst := localState_eq_of_rand_agree G cfg hagree
  ext w
  simp only [mem_heavyOrSleepNbrs, (hst (t - 1) le_rfl w).1,
    degSum_eq_of_rand_agree G cfg hagree w, sleepProb_eq_of_rand_agree G cfg hagree w,
    isSecretlyDead_iff_of_rand_agree G cfg hagree w]

/-- `ℱ_{t-1}`-measurable Type-2 good round (`main.tex:430`):
`d_t(v) ≥ δ` and `∑_{w ∈ H_t^*(v)} p_t(w) ≤ (19 / 20) * d_t(v)`. -/
def IsType2GoodRound (cfg : LocalConfig) (ρ : RandTape V cfg) (t : ℕ) (v : V) : Prop :=
  deltaConst ≤ degSum G cfg ρ t v ∧
    ∑ w ∈ heavyOrSleepNbrs G cfg ρ t v, effProb G cfg ρ t w ≤
      (19 / 20 : ℝ) * degSum G cfg ρ t v

theorem isType2GoodRound_iff (cfg : LocalConfig) (ρ : RandTape V cfg) (t : ℕ) (v : V) :
    IsType2GoodRound G cfg ρ t v ↔
      deltaConst ≤ degSum G cfg ρ t v ∧
        ∑ w ∈ heavyOrSleepNbrs G cfg ρ t v, effProb G cfg ρ t w ≤
          (19 / 20 : ℝ) * degSum G cfg ρ t v := by rfl

theorem isType2GoodRound_iff_of_rand_agree (cfg : LocalConfig) {ρ₁ ρ₂ : RandTape V cfg} {t : ℕ}
    (hagree : ∀ u s, 1 ≤ s → s ≤ t - 1 → randVal ρ₁ u s = randVal ρ₂ u s) (v : V) :
    IsType2GoodRound G cfg ρ₁ t v ↔ IsType2GoodRound G cfg ρ₂ t v := by
  unfold IsType2GoodRound
  rw [degSum_eq_of_rand_agree G cfg hagree v, heavyOrSleepNbrs_eq_of_rand_agree G cfg hagree v]
  have hsum : ∑ w ∈ heavyOrSleepNbrs G cfg ρ₂ t v, effProb G cfg ρ₁ t w =
      ∑ w ∈ heavyOrSleepNbrs G cfg ρ₂ t v, effProb G cfg ρ₂ t w :=
    Finset.sum_congr rfl fun w _ => effProb_eq_of_rand_agree G cfg hagree w
  rw [hsum]

/-- Wrong up move (`main.tex:428`): `d_t(v) ≥ δ`, not Type-2 good, yet `d_{t+1}(v) > 0.7 * d_t(v)`.
-/
def IsWrongUpEvent (cfg : LocalConfig) (ρ : RandTape V cfg) (t : ℕ) (v : V) : Prop :=
  deltaConst ≤ degSum G cfg ρ t v ∧
    ¬ IsType2GoodRound G cfg ρ t v ∧
    (7 / 10 : ℝ) * degSum G cfg ρ t v < degSum G cfg ρ (t + 1) v

theorem isWrongUpEvent_iff (cfg : LocalConfig) (ρ : RandTape V cfg) (t : ℕ) (v : V) :
    IsWrongUpEvent G cfg ρ t v ↔
      deltaConst ≤ degSum G cfg ρ t v ∧
        ¬ IsType2GoodRound G cfg ρ t v ∧
        (7 / 10 : ℝ) * degSum G cfg ρ t v < degSum G cfg ρ (t + 1) v := by rfl

/-- **Claim 2.6 (`clm:wrongDown`, `main.tex:465-467`)**:
Unconditionally given rounds `< t` (and independent of `V \ Γ(v)`),
`Pr[∃ u ∈ Γ(v), isMarked t u] ≤ d_t(v)` (so `≤ δ` if `d_t(v) ≤ δ`, and `≤ 3δ` if `d_t(v) ≤ 3δ`).
-/
theorem claim_2_6_wrong_down (cfg : LocalConfig) (ρ : RandTape V cfg) (S : Finset V)
    {t : ℕ} (ht : t < cfg.rounds) {v : V} (hS : G.neighborFinset v ⊆ S) :
    prob (roundSlicePMF V cfg)
      {slice | ∃ u ∈ G.neighborFinset v,
        isMarked G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) u = true} ≤
      degSum G cfg ρ (t + 1) v := by
  have hcov :
      {slice : RoundSlice V cfg | ∃ u ∈ G.neighborFinset v,
        isMarked G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) u = true} ⊆
      ⋃ u ∈ G.neighborFinset v,
        {slice | isMarked G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) u = true} := by
    intro slice ⟨u, hu, hmk⟩
    exact Set.mem_iUnion₂.mpr ⟨u, hu, hmk⟩
  refine (prob_mono _ hcov).trans ((prob_biUnion_finset_le _ _ _).trans_eq ?_)
  rw [degSum_eq_sum]
  exact Finset.sum_congr rfl fun u hu => prob_isMarked_spliceRoundOn G cfg ρ S ht (hS hu)

/-- Conditional form of Claim 2.6 using Lemma 2.5 (`lem:conditioning`): under `d_t(v) ≤ δ` and
any intactness event `E_I` of probability at least `1 - δ^5`, the probability of no marked neighbor
given `E_I` is at least `1 - 2δ`. -/
theorem claim_2_6_wrong_down_cond (cfg : LocalConfig) (ρ : RandTape V cfg) (S : Finset V)
    {t : ℕ} (ht : t < cfg.rounds) {v : V} (hS : G.neighborFinset v ⊆ S)
    (hlight : degSum G cfg ρ (t + 1) v ≤ deltaConst)
    (E_I : Set (RoundSlice V cfg)) (hI : 1 - deltaConst ^ 5 ≤ prob (roundSlicePMF V cfg) E_I) :
    1 - 2 * deltaConst ≤
      condProb (roundSlicePMF V cfg)
        {slice | ∀ u ∈ G.neighborFinset v,
          isMarked G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) u = false} E_I := by
  have hIpos : 0 < prob (roundSlicePMF V cfg) E_I := by
    have h0 : (0 : ℝ) < 1 - deltaConst ^ 5 := by rw [deltaConst_eq]; norm_num
    linarith
  have hlem := lemma_2_5_conditioning (roundSlicePMF V cfg)
    {slice | ∀ u ∈ G.neighborFinset v,
      isMarked G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) u = false} E_I hIpos
  have hcompl :
      {slice : RoundSlice V cfg | ∀ u ∈ G.neighborFinset v,
        isMarked G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) u = false} =
      ({slice : RoundSlice V cfg | ∃ u ∈ G.neighborFinset v,
        isMarked G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) u = true})ᶜ := by
    ext slice
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_and]
    refine forall_congr' fun u => imp_congr_right fun _ => ?_
    cases isMarked G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) u <;> simp
  rw [hcompl] at hlem ⊢
  rw [prob_compl] at hlem
  have hbd := (claim_2_6_wrong_down G cfg ρ S ht hS).trans hlight
  have hd5 : deltaConst ^ 5 ≤ deltaConst := by rw [deltaConst_eq]; norm_num
  linarith

/-- **Claim 2.7 (`clm: heavy`, `main.tex:473-475`)**:
If `d_t(v) ≥ C_δ = 11`, then unconditionally given rounds `< t` (and independent of `V \ Γ(v)`),
`Pr[∀ u ∈ Γ(v), isMarked t u = false] ≤ exp(-11) ≤ δ / 4`. -/
theorem claim_2_7_heavy (cfg : LocalConfig) (ρ : RandTape V cfg) (S : Finset V)
    {t : ℕ} (ht : t < cfg.rounds) {v : V} (hS : G.neighborFinset v ⊆ S)
    (hheavy : heavyConst ≤ degSum G cfg ρ (t + 1) v) :
    prob (roundSlicePMF V cfg)
      {slice | ∀ u ∈ G.neighborFinset v,
        isMarked G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) u = false} ≤
      deltaConst / 4 := by
  let P : V → Fin (2 ^ cfg.precBits) → Prop := fun u x =>
    ¬ ((localState G cfg ρ t u).dead = false ∧
      x.val < 2 ^ (cfg.precBits - (localState G cfg ρ t u).pShift))
  have hset :
      {slice : RoundSlice V cfg | ∀ u ∈ G.neighborFinset v,
        isMarked G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) u = false} =
      {slice : RoundSlice V cfg | ∀ u ∈ G.neighborFinset v, P u (slice u)} := by
    ext slice
    simp only [Set.mem_ofPred_eq]
    refine forall_congr' fun u => imp_congr_right fun hu => ?_
    rw [← Bool.not_eq_true, isMarked_spliceRoundOn_iff G cfg ρ S ht slice (hS hu)]
  rw [hset, prob_roundSlicePMF_forall_mem]
  have hcoord : ∀ u ∈ G.neighborFinset v,
      prob (Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ cfg.precBits))) {x | P u x} =
        1 - effProb G cfg ρ (t + 1) u := by
    intro u hu
    have hcomp : {x : Fin (2 ^ cfg.precBits) | P u x} =
        ({x : Fin (2 ^ cfg.precBits) |
          (localState G cfg ρ t u).dead = false ∧
            x.val < 2 ^ (cfg.precBits - (localState G cfg ρ t u).pShift)})ᶜ := rfl
    rw [hcomp, prob_compl]
    congr 1
    have h1 := prob_isMarked_spliceRoundOn G cfg ρ S ht (hS hu)
    rw [← h1]
    have hset_u : {slice : RoundSlice V cfg |
        isMarked G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) u = true} =
        {slice : RoundSlice V cfg |
          slice u ∈ {x : Fin (2 ^ cfg.precBits) |
            (localState G cfg ρ t u).dead = false ∧
              x.val < 2 ^ (cfg.precBits - (localState G cfg ρ t u).pShift)}} := by
      ext slice; exact isMarked_spliceRoundOn_iff G cfg ρ S ht slice (hS hu)
    rw [hset_u, prob_roundSlicePMF_eval]
  rw [Finset.prod_congr rfl hcoord]
  refine (prod_one_sub_le_exp_neg (G.neighborFinset v) (effProb G cfg ρ (t + 1))
    (fun u _ => (effProb_le_half G cfg ρ (t + 1) u).trans (by norm_num))).trans ?_
  rw [← degSum_eq_sum]
  exact (Real.exp_le_exp.mpr (by linarith)).trans exp_neg_heavyConst_le

/-- Every neighbor `w ∈ heavyOrSleepNbrs G cfg ρ (t + 1) v` fails to halve its effective marking
probability with conditional probability at most `δ / 4`. -/
theorem prob_heavyOrSleep_not_halve_le (cfg : LocalConfig) (ρ : RandTape V cfg) (S : Finset V)
    {t : ℕ} (ht : t < cfg.rounds) {v w : V} (hS : ball2 G v ⊆ S)
    (hw : w ∈ heavyOrSleepNbrs G cfg ρ (t + 1) v) :
    prob (roundSlicePMF V cfg)
      {slice | effProb G cfg ρ (t + 1) w / 2 <
        effProb G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 2) w} ≤
      deltaConst / 4 := by
  rw [mem_heavyOrSleepNbrs] at hw
  obtain ⟨hw_nbr, _, hcase⟩ := hw
  have hSw : G.neighborFinset w ⊆ S :=
    (neighborFinset_subset_ball2_of_adj G ((G.mem_neighborFinset v w).mp hw_nbr)).trans hS
  rcases hcase with hheavy | hsleep | hsec
  · have hsub :
        {slice : RoundSlice V cfg | effProb G cfg ρ (t + 1) w / 2 <
          effProb G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 2) w} ⊆
        {slice | ∀ u ∈ G.neighborFinset w,
          isMarked G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) u = false} := by
      intro slice hgt u hu
      dsimp only [Set.mem_ofPred_eq] at hgt
      cases hm : isMarked G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) u with
      | false => rfl
      | true =>
        exfalso
        have hle := effProb_succ_le_half_of_marked_nbr G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice)
          (t := t + 1) (by omega) ht w ⟨u, hu, hm⟩
        have heq : effProb G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) w =
            effProb G cfg ρ (t + 1) w :=
          effProb_eq_of_rand_agree G cfg
            (fun x a _ ha2 => randVal_spliceRoundOn_ne_nat ρ S ht slice x (by omega)) w
        linarith
    exact (prob_mono _ hsub).trans (claim_2_7_heavy G cfg ρ S ht hSw hheavy)
  · have hsub :
        {slice : RoundSlice V cfg | effProb G cfg ρ (t + 1) w / 2 <
          effProb G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 2) w} ⊆
        {slice | isSleeping G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) w = false} := by
      intro slice hgt
      dsimp only [Set.mem_ofPred_eq] at hgt ⊢
      cases hs : isSleeping G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) w with
      | false => rfl
      | true =>
        exfalso
        have hle := (claim_2_8_sleeping_halving G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice)
          (t := t + 1) (by omega) ht w hs).2
        have heq : effProb G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) w =
            effProb G cfg ρ (t + 1) w :=
          effProb_eq_of_rand_agree G cfg
            (fun x a _ ha2 => randVal_spliceRoundOn_ne_nat ρ S ht slice x (by omega)) w
        linarith
    have heq_slp :
        {slice : RoundSlice V cfg |
          isSleeping G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) w = false} =
        ({slice : RoundSlice V cfg |
          isSleeping G cfg (spliceRound ρ ⟨t, ht⟩ slice) (t + 1) w = true})ᶜ := by
      ext slice
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, ← Bool.not_eq_true]
      have hsame : isSleeping G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) w =
          isSleeping G cfg (spliceRound ρ ⟨t, ht⟩ slice) (t + 1) w := by
        rw [← spliceRoundOn_univ]
        apply Bool.eq_iff_iff.mpr
        rw [isSleeping_spliceRoundOn_iff G cfg ρ S ht slice w,
          isSleeping_spliceRoundOn_iff G cfg ρ Finset.univ ht slice w]
        have hown : ownSleeping G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) w =
            ownSleeping G cfg (spliceRoundOn ρ Finset.univ ⟨t, ht⟩ slice) (t + 1) w := by
          refine ownSleeping_eq_of_nbr_rand_agree G cfg (by omega) ht w ?_ ?_
          · intro x s _ hs
            rw [randVal_spliceRoundOn_ne_nat _ _ _ _ _ (by omega),
              randVal_spliceRoundOn_ne_nat _ _ _ _ _ (by omega)]
          · intro u hu
            rw [randVal_spliceRoundOn_eq_nat, randVal_spliceRoundOn_eq_nat]
            simp only [hSw hu, Finset.mem_univ, ↓reduceIte]
        rw [hown]
      rw [hsame]
    refine (prob_mono _ hsub).trans ?_
    rw [heq_slp, prob_compl]
    rw [sleepProb_eq_prob G cfg ρ ht w] at hsleep
    linarith
  · have hemp :
        {slice : RoundSlice V cfg | effProb G cfg ρ (t + 1) w / 2 <
          effProb G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 2) w} = ∅ := by
      ext slice
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have heq : effProb G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) w =
          effProb G cfg ρ (t + 1) w :=
        effProb_eq_of_rand_agree G cfg
          (fun x a _ ha2 => randVal_spliceRoundOn_ne_nat ρ S ht slice x (by omega)) w
      cases hs : isSleeping G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) w with
      | true =>
        simpa [heq] using
          (claim_2_8_sleeping_halving G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice)
            (t := t + 1) (by omega) ht w hs).2
      | false =>
        have hsec' : IsSecretlyDead G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) w :=
          (isSecretlyDead_iff_of_rand_agree G cfg
            (fun x a _ ha2 => randVal_spliceRoundOn_ne_nat ρ S ht slice x (by omega)) w).mpr hsec
        rw [effProb_succ_eq_zero_of_secretlyDead G cfg _ (by omega) ht hsec' hs]
        linarith [effProb_nonneg G cfg ρ (t + 1) w]
    rw [hemp, prob_eq_toReal]
    simp only [MeasureTheory.measure_empty, ENNReal.toReal_zero]
    linarith [deltaConst_pos]

/-- **Claim 2.9 Part 1 (`clm:wrongUp`, `main.tex:488-490`)**:
If `d_t(v) ≥ δ` and round `t` is not Type-2 good for `v`, then given rounds `< t` (and independent
of `V \ Γ²(v)`), `Pr[d_{t+1}(v) > 0.7 * d_t(v)] ≤ 5 * δ` (hence `≤ 10 * δ`). -/
theorem claim_2_9_wrong_up_part1 (cfg : LocalConfig) (ρ : RandTape V cfg) (S : Finset V)
    {t : ℕ} (ht : t < cfg.rounds) {v : V} (hS : ball2 G v ⊆ S)
    (hge : deltaConst ≤ degSum G cfg ρ (t + 1) v)
    (hnot2 : ¬ IsType2GoodRound G cfg ρ (t + 1) v) :
    prob (roundSlicePMF V cfg)
      {slice | (7 / 10 : ℝ) * degSum G cfg ρ (t + 1) v <
        degSum G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 2) v} ≤
      5 * deltaConst := by
  set H := heavyOrSleepNbrs G cfg ρ (t + 1) v
  set d := degSum G cfg ρ (t + 1) v
  have hH_gt : (19 / 20 : ℝ) * d < ∑ w ∈ H, effProb G cfg ρ (t + 1) w := by
    unfold IsType2GoodRound at hnot2
    push Not at hnot2
    exact hnot2 hge
  have hH_sub : H ⊆ G.neighborFinset v := heavyOrSleepNbrs_subset G cfg ρ (t + 1) v
  have hH_le_d : ∑ w ∈ H, effProb G cfg ρ (t + 1) w ≤ d := by
    dsimp only [d]
    rw [degSum_eq_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg hH_sub fun w _ _ => effProb_nonneg G cfg ρ (t + 1) w
  have hd_pos : 0 < d := lt_of_lt_of_le deltaConst_pos hge
  have hH_pos : 0 < ∑ w ∈ H, effProb G cfg ρ (t + 1) w := by linarith
  let X (slice : RoundSlice V cfg) : ℝ :=
    ∑ w ∈ H,
      if effProb G cfg ρ (t + 1) w / 2 <
          effProb G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 2) w then
        effProb G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 2) w
      else 0
  have hX_nonneg : ∀ slice, 0 ≤ X slice := fun slice =>
    Finset.sum_nonneg fun w _ => by
      split_ifs
      · exact effProb_nonneg _ _ _ _ _
      · exact le_rfl
  have hX_exp : expect (roundSlicePMF V cfg) X ≤
      (deltaConst / 2) * ∑ w ∈ H, effProb G cfg ρ (t + 1) w := by
    dsimp only [X]
    rw [expect_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun w hw => ?_
    have hpt : ∀ slice : RoundSlice V cfg,
        (if effProb G cfg ρ (t + 1) w / 2 <
            effProb G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 2) w then
          effProb G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 2) w
        else 0) ≤
        (2 * effProb G cfg ρ (t + 1) w) *
          if slice ∈ {slice | effProb G cfg ρ (t + 1) w / 2 <
              effProb G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 2) w} then (1 : ℝ) else 0 := by
      intro slice
      have h2 := effProb_succ_le_two_mul G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice)
        (t := t + 1) (by omega) w
      have heq : effProb G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) w =
          effProb G cfg ρ (t + 1) w :=
        effProb_eq_of_rand_agree G cfg
          (fun x a _ ha2 => randVal_spliceRoundOn_ne_nat ρ S ht slice x (by omega)) w
      rw [heq] at h2
      by_cases hgt : effProb G cfg ρ (t + 1) w / 2 <
          effProb G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 2) w
      · simp only [Set.mem_ofPred_eq, hgt, ↓reduceIte, mul_one]; exact h2
      · simp only [Set.mem_ofPred_eq, hgt, ↓reduceIte, mul_zero, le_rfl]
    refine (expect_mono _ hpt).trans ?_
    rw [expect_const_mul, ← prob_eq_expect_ite]
    have hp := prob_heavyOrSleep_not_halve_le G cfg ρ S ht hS hw
    have heff0 : 0 ≤ effProb G cfg ρ (t + 1) w := effProb_nonneg _ _ _ _ _
    nlinarith
  have hsub :
      {slice : RoundSlice V cfg | (7 / 10 : ℝ) * d <
        degSum G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 2) v} ⊆
      {slice | (1 / 10 : ℝ) * (∑ w ∈ H, effProb G cfg ρ (t + 1) w) ≤ X slice} := by
    intro slice hgt
    dsimp only [Set.mem_ofPred_eq] at hgt ⊢
    by_contra hlt
    push Not at hlt
    have hsplit : degSum G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 2) v =
        (∑ w ∈ G.neighborFinset v \ H,
          effProb G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 2) w) +
        (∑ w ∈ H, effProb G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 2) w) := by
      rw [degSum_eq_sum, Finset.sum_sdiff hH_sub]
    have hout :
        ∑ w ∈ G.neighborFinset v \ H,
          effProb G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 2) w ≤
        2 * (d - ∑ w ∈ H, effProb G cfg ρ (t + 1) w) := by
      have h1 :
          ∑ w ∈ G.neighborFinset v \ H,
            effProb G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 2) w ≤
          ∑ w ∈ G.neighborFinset v \ H, 2 * effProb G cfg ρ (t + 1) w := by
        refine Finset.sum_le_sum fun w _ => ?_
        have h2 := effProb_succ_le_two_mul G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice)
          (t := t + 1) (by omega) w
        have heq : effProb G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) w =
            effProb G cfg ρ (t + 1) w :=
          effProb_eq_of_rand_agree G cfg
            (fun x a _ ha2 => randVal_spliceRoundOn_ne_nat ρ S ht slice x (by omega)) w
        rwa [heq] at h2
      refine h1.trans_eq ?_
      rw [← Finset.mul_sum, Finset.sum_sdiff_eq_sub hH_sub, ← degSum_eq_sum]
    have hin :
        ∑ w ∈ H, effProb G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 2) w ≤
          X slice + (1 / 2 : ℝ) * ∑ w ∈ H, effProb G cfg ρ (t + 1) w := by
      dsimp only [X]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun w _ => ?_
      split_ifs with hbad
      · linarith [effProb_nonneg G cfg ρ (t + 1) w]
      · linarith
    linarith
  have hmk := markov_le (roundSlicePMF V cfg) hX_nonneg
    ((1 / 10 : ℝ) * ∑ w ∈ H, effProb G cfg ρ (t + 1) w)
  have hprob := (prob_mono _ hsub).trans ((le_div_iff₀' (by positivity)).mpr (hmk.trans hX_exp))
  refine hprob.trans ?_
  rw [div_le_iff₀ (by positivity)]
  linarith

omit [DecidableEq V] in
/-- **Claim 2.9 Part 2 (`clm:wrongUp`, `main.tex:491-495,508`)**:
If `d_{t'}(v) ≥ 2 ^ (3 * (t - t'))` (`1 ≤ t' < t`) and some round `r ∈ [t, t + (t - t')]` has
`d_r(v) ≤ δ`, then at `t'' = t + (t - t')`, `d_{t''}(v) ≤ (0.7) ^ (t'' - t') * d_{t'}(v)`. -/
theorem claim_2_9_wrong_up_part2 (cfg : LocalConfig) (ρ : RandTape V cfg) {t' t r : ℕ}
    (ht'1 : 1 ≤ t') (ht't : t' < t) (htr : t ≤ r) (hrle : r ≤ t + (t - t')) (v : V)
    (hhigh : (2 : ℝ) ^ (3 * (t - t')) ≤ degSum G cfg ρ t' v)
    (hlow : degSum G cfg ρ r v ≤ deltaConst) :
    degSum G cfg ρ (t + (t - t')) v ≤
      ((7 / 10 : ℝ) ^ (t + (t - t') - t')) * degSum G cfg ρ t' v := by
  have h1 := degSum_le_two_pow_mul G cfg ρ (by omega : 1 ≤ r) hrle v
  have hsub1 : t + (t - t') - r ≤ t - t' := by omega
  have h2 : (2 : ℝ) ^ (t + (t - t') - r) ≤ (2 : ℝ) ^ (t - t') :=
    pow_le_pow_right₀ (by norm_num) hsub1
  have h3 : (2 : ℝ) ^ (t - t') * deltaConst ≤ ((1 / 2 : ℝ) ^ (2 * (t - t'))) *
      (2 : ℝ) ^ (3 * (t - t')) := by
    have heq : ((1 / 2 : ℝ) ^ (2 * (t - t'))) * (2 : ℝ) ^ (3 * (t - t')) = (2 : ℝ) ^ (t - t') := by
      rw [one_div, inv_pow, show 3 * (t - t') = 2 * (t - t') + (t - t') by omega, pow_add]
      field_simp
    rw [heq]
    have hδ1 : deltaConst ≤ 1 := by rw [deltaConst_eq]; norm_num
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (t - t') by positivity]
  have h4 : (1 / 2 : ℝ) ^ (2 * (t - t')) ≤ (7 / 10 : ℝ) ^ (t + (t - t') - t') := by
    rw [show t + (t - t') - t' = 2 * (t - t') by omega]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  calc degSum G cfg ρ (t + (t - t')) v
      ≤ (2 : ℝ) ^ (t + (t - t') - r) * degSum G cfg ρ r v := h1
    _ ≤ (2 : ℝ) ^ (t - t') * deltaConst :=
        mul_le_mul h2 hlow (degSum_nonneg _ _ _ _ _) (by positivity)
    _ ≤ ((1 / 2 : ℝ) ^ (2 * (t - t'))) * (2 : ℝ) ^ (3 * (t - t')) := h3
    _ ≤ ((1 / 2 : ℝ) ^ (2 * (t - t'))) * degSum G cfg ρ t' v :=
        mul_le_mul_of_nonneg_left hhigh (by positivity)
    _ ≤ ((7 / 10 : ℝ) ^ (t + (t - t') - t')) * degSum G cfg ρ t' v :=
        mul_le_mul_of_nonneg_right h4 (degSum_nonneg _ _ _ _ _)

/-- Boolean indicator of a wrong move (wrong down or wrong up) in round `t` (`1 ≤ t ≤ T`). -/
noncomputable def wrongMoveBool (cfg : LocalConfig) (ρ : RandTape V cfg) (t : ℕ) (v : V) : Bool :=
  @decide (IsWrongDownEvent G cfg ρ t v ∨ IsWrongUpEvent G cfg ρ t v) (Classical.propDecidable _)

omit [DecidableEq V] in
/-- Boolean indicator of a `3δ`-wrong-down move in round `t` (for the two-threshold potential). -/
noncomputable def wrongDown3Bool (cfg : LocalConfig) (ρ : RandTape V cfg) (t : ℕ) (v : V) : Bool :=
  @decide (IsWrongDown3Event G cfg ρ t v) (Classical.propDecidable _)

theorem wrongMoveBool_eq_true_iff (cfg : LocalConfig) (ρ : RandTape V cfg) (t : ℕ) (v : V) :
    wrongMoveBool G cfg ρ t v = true ↔
      IsWrongDownEvent G cfg ρ t v ∨ IsWrongUpEvent G cfg ρ t v := by
  unfold wrongMoveBool
  exact @decide_eq_true_iff
    (IsWrongDownEvent G cfg ρ t v ∨ IsWrongUpEvent G cfg ρ t v) (Classical.propDecidable _)

omit [DecidableEq V] in
theorem wrongDown3Bool_eq_true_iff (cfg : LocalConfig) (ρ : RandTape V cfg) (t : ℕ) (v : V) :
    wrongDown3Bool G cfg ρ t v = true ↔ IsWrongDown3Event G cfg ρ t v := by
  unfold wrongDown3Bool
  exact @decide_eq_true_iff (IsWrongDown3Event G cfg ρ t v) (Classical.propDecidable _)

theorem prob_wrongMoveBool_le (cfg : LocalConfig) (ρ : RandTape V cfg) (S : Finset V)
    {t : ℕ} (ht : t < cfg.rounds) {v : V} (hS : ball2 G v ⊆ S) :
    prob (roundSlicePMF V cfg)
      {slice | wrongMoveBool G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) v = true} ≤
      10 * deltaConst := by
  have hprev : ∀ slice x s, 1 ≤ s → s ≤ t →
      randVal (spliceRoundOn ρ S ⟨t, ht⟩ slice) x s = randVal ρ x s := fun slice x s _ hs =>
    randVal_spliceRoundOn_ne_nat ρ S ht slice x (by omega)
  have hsub :
      {slice : RoundSlice V cfg |
        wrongMoveBool G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) v = true} ⊆
      {slice | IsWrongDownEvent G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) v} ∪
      {slice | IsWrongUpEvent G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) v} := by
    intro slice h
    exact (wrongMoveBool_eq_true_iff G cfg _ _ _).mp h
  refine (prob_mono _ hsub).trans ((prob_union_le _ _ _).trans ?_)
  have hdown : prob (roundSlicePMF V cfg)
      {slice | IsWrongDownEvent G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) v} ≤
      deltaConst := by
    by_cases hl : degSum G cfg ρ (t + 1) v ≤ deltaConst
    · have hs :
          {slice : RoundSlice V cfg |
            IsWrongDownEvent G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) v} ⊆
          {slice | ∃ u ∈ G.neighborFinset v,
            isMarked G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) u = true} :=
        fun _ h => h.2
      exact (prob_mono _ hs).trans
        ((claim_2_6_wrong_down G cfg ρ S ht ((neighborFinset_subset_ball2 G v).trans hS)).trans hl)
    · have hemp :
          {slice : RoundSlice V cfg |
            IsWrongDownEvent G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) v} = ∅ := by
        ext slice
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro h
        have heq := degSum_eq_of_rand_agree G cfg (t := t + 1)
          (fun x a ha1 ha2 => hprev slice x a ha1 (by omega)) v
        exact hl (heq ▸ h.1)
      rw [hemp, prob_eq_toReal]
      simp only [MeasureTheory.measure_empty, ENNReal.toReal_zero]
      exact deltaConst_pos.le
  have hup : prob (roundSlicePMF V cfg)
      {slice | IsWrongUpEvent G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) v} ≤
      5 * deltaConst := by
    by_cases hcond : deltaConst ≤ degSum G cfg ρ (t + 1) v ∧
        ¬ IsType2GoodRound G cfg ρ (t + 1) v
    · have hs :
          {slice : RoundSlice V cfg |
            IsWrongUpEvent G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) v} ⊆
          {slice | (7 / 10 : ℝ) * degSum G cfg ρ (t + 1) v <
            degSum G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 2) v} := by
        intro slice h
        have heq := degSum_eq_of_rand_agree G cfg (t := t + 1)
          (fun x a ha1 ha2 => hprev slice x a ha1 (by omega)) v
        have h22 : (7 / 10 : ℝ) * degSum G cfg ρ (t + 1) v <
            degSum G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 2) v := by
          simpa only [heq, show t + 1 + 1 = t + 2 by omega] using h.2.2
        exact h22
      exact (prob_mono _ hs).trans (claim_2_9_wrong_up_part1 G cfg ρ S ht hS hcond.1 hcond.2)
    · have hemp :
          {slice : RoundSlice V cfg |
            IsWrongUpEvent G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) v} = ∅ := by
        ext slice
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro h
        have heq := degSum_eq_of_rand_agree G cfg (t := t + 1)
          (fun x a ha1 ha2 => hprev slice x a ha1 (by omega)) v
        have h2 := isType2GoodRound_iff_of_rand_agree G cfg (t := t + 1)
          (fun x a ha1 ha2 => hprev slice x a ha1 (by omega)) v
        exact hcond ⟨heq ▸ h.1, fun hgood => h.2.1 (h2.mpr hgood)⟩
      rw [hemp, prob_eq_toReal]
      simp only [MeasureTheory.measure_empty, ENNReal.toReal_zero]
      linarith [deltaConst_pos]
  linarith [deltaConst_pos]

theorem prob_wrongDown3Bool_le (cfg : LocalConfig) (ρ : RandTape V cfg) (S : Finset V)
    {t : ℕ} (ht : t < cfg.rounds) {v : V} (hS : G.neighborFinset v ⊆ S) :
    prob (roundSlicePMF V cfg)
      {slice | wrongDown3Bool G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) v = true} ≤
      3 * deltaConst := by
  have hprev : ∀ slice x s, 1 ≤ s → s ≤ t →
      randVal (spliceRoundOn ρ S ⟨t, ht⟩ slice) x s = randVal ρ x s := fun slice x s _ hs =>
    randVal_spliceRoundOn_ne_nat ρ S ht slice x (by omega)
  by_cases hl : degSum G cfg ρ (t + 1) v ≤ 3 * deltaConst
  · have hs :
        {slice : RoundSlice V cfg |
          wrongDown3Bool G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) v = true} ⊆
        {slice | ∃ u ∈ G.neighborFinset v,
          isMarked G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) u = true} := by
      intro slice h
      exact ((wrongDown3Bool_eq_true_iff G cfg _ _ _).mp h).2
    exact (prob_mono _ hs).trans ((claim_2_6_wrong_down G cfg ρ S ht hS).trans hl)
  · have hemp :
        {slice : RoundSlice V cfg |
          wrongDown3Bool G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) v = true} = ∅ := by
      ext slice
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      have h' := (wrongDown3Bool_eq_true_iff G cfg _ _ _).mp h
      have heq := degSum_eq_of_rand_agree G cfg (t := t + 1)
        (fun x a ha1 ha2 => hprev slice x a ha1 (by omega)) v
      exact hl (heq ▸ h'.1)
    rw [hemp, prob_eq_toReal]
    simp only [MeasureTheory.measure_empty, ENNReal.toReal_zero]
    linarith [deltaConst_pos]

theorem wrongMoveBool_eq_of_rand_agree (cfg : LocalConfig) {ρ₁ ρ₂ : RandTape V cfg} {t : ℕ}
    (hagree : ∀ u s, 1 ≤ s → s ≤ t → randVal ρ₁ u s = randVal ρ₂ u s) (v : V) :
    wrongMoveBool G cfg ρ₁ t v = wrongMoveBool G cfg ρ₂ t v := by
  have hst := localState_eq_of_rand_agree G cfg hagree
  have hprev : ∀ u s, 1 ≤ s → s ≤ t - 1 → randVal ρ₁ u s = randVal ρ₂ u s :=
    fun u s hs1 hs2 => hagree u s hs1 (by omega)
  have hd_t := degSum_eq_of_rand_agree G cfg hprev v
  have hd_t1 := degSum_eq_of_rand_agree G cfg (t := t + 1)
    (fun u s hs1 hs2 => hagree u s hs1 (by omega)) v
  have ht2 := isType2GoodRound_iff_of_rand_agree G cfg hprev v
  have hmk : ∀ u, isMarked G cfg ρ₁ t u = isMarked G cfg ρ₂ t u := by
    intro u
    by_cases ht0 : t = 0
    · subst ht0
      apply Bool.eq_iff_iff.mpr
      simp only [isMarked_eq_true_iff, Nat.zero_sub, (hst 0 le_rfl u).1, (hst 0 le_rfl u).2.1,
        randVal_eq_zero_of_not_mem _ _ (by omega : ¬ (1 ≤ 0 ∧ 0 ≤ cfg.rounds))]
    · apply Bool.eq_iff_iff.mpr
      simp only [isMarked_eq_true_iff, (hst (t - 1) (by omega) u).1,
        (hst (t - 1) (by omega) u).2.1, hagree u t (by omega) le_rfl]
  apply Bool.eq_iff_iff.mpr
  rw [wrongMoveBool_eq_true_iff, wrongMoveBool_eq_true_iff]
  unfold IsWrongDownEvent IsWrongUpEvent
  rw [hd_t, hd_t1, ht2]
  simp only [hmk]

omit [DecidableEq V] in
theorem wrongDown3Bool_eq_of_rand_agree (cfg : LocalConfig) {ρ₁ ρ₂ : RandTape V cfg} {t : ℕ}
    (hagree : ∀ u s, 1 ≤ s → s ≤ t → randVal ρ₁ u s = randVal ρ₂ u s) (v : V) :
    wrongDown3Bool G cfg ρ₁ t v = wrongDown3Bool G cfg ρ₂ t v := by
  have hst := localState_eq_of_rand_agree G cfg hagree
  have hprev : ∀ u s, 1 ≤ s → s ≤ t - 1 → randVal ρ₁ u s = randVal ρ₂ u s :=
    fun u s hs1 hs2 => hagree u s hs1 (by omega)
  have hd_t := degSum_eq_of_rand_agree G cfg hprev v
  have hmk : ∀ u, isMarked G cfg ρ₁ t u = isMarked G cfg ρ₂ t u := by
    intro u
    by_cases ht0 : t = 0
    · subst ht0
      apply Bool.eq_iff_iff.mpr
      simp only [isMarked_eq_true_iff, Nat.zero_sub, (hst 0 le_rfl u).1, (hst 0 le_rfl u).2.1,
        randVal_eq_zero_of_not_mem _ _ (by omega : ¬ (1 ≤ 0 ∧ 0 ≤ cfg.rounds))]
    · apply Bool.eq_iff_iff.mpr
      simp only [isMarked_eq_true_iff, (hst (t - 1) (by omega) u).1,
        (hst (t - 1) (by omega) u).2.1, hagree u t (by omega) le_rfl]
  apply Bool.eq_iff_iff.mpr
  rw [wrongDown3Bool_eq_true_iff, wrongDown3Bool_eq_true_iff]
  unfold IsWrongDown3Event
  rw [hd_t]
  simp only [hmk]

/-- 2-hop locality of `wrongMoveBool` at round `t + 1` under `spliceRoundOn`. -/
theorem wrongMoveBool_spliceRoundOn_eq_of_agree (cfg : LocalConfig) (ρ : RandTape V cfg)
    (S : Finset V) {t : ℕ} (ht : t < cfg.rounds) {v : V} {s₁ s₂ : RoundSlice V cfg}
    (hagree : ∀ u ∈ ball2 G v, s₁ u = s₂ u) :
    wrongMoveBool G cfg (spliceRoundOn ρ S ⟨t, ht⟩ s₁) (t + 1) v =
      wrongMoveBool G cfg (spliceRoundOn ρ S ⟨t, ht⟩ s₂) (t + 1) v := by
  have hprev : ∀ x s, 1 ≤ s → s ≤ t →
      randVal (spliceRoundOn ρ S ⟨t, ht⟩ s₁) x s =
        randVal (spliceRoundOn ρ S ⟨t, ht⟩ s₂) x s := fun x s _ hs => by
    rw [randVal_spliceRoundOn_ne_nat _ _ _ _ _ (by omega),
      randVal_spliceRoundOn_ne_nat _ _ _ _ _ (by omega)]
  have hst := localState_eq_of_rand_agree G cfg hprev
  have hd_t := degSum_eq_of_rand_agree G cfg (t := t + 1)
    (fun x a ha1 ha2 => hprev x a ha1 (by omega)) v
  have hd_t1 := degSum_succ_spliceRoundOn_eq_of_agree G cfg ρ S ht hagree
  have ht2 := isType2GoodRound_iff_of_rand_agree G cfg (t := t + 1)
    (fun x a ha1 ha2 => hprev x a ha1 (by omega)) v
  have hmk : ∀ u ∈ G.neighborFinset v,
      isMarked G cfg (spliceRoundOn ρ S ⟨t, ht⟩ s₁) (t + 1) u =
        isMarked G cfg (spliceRoundOn ρ S ⟨t, ht⟩ s₂) (t + 1) u := by
    intro u hu
    apply Bool.eq_iff_iff.mpr
    simp only [isMarked_eq_true_iff, Nat.add_sub_cancel, (hst t le_rfl u).1, (hst t le_rfl u).2.1,
      randVal_spliceRoundOn_eq_nat, hagree u (neighborFinset_subset_ball2 G v hu)]
  apply Bool.eq_iff_iff.mpr
  rw [wrongMoveBool_eq_true_iff, wrongMoveBool_eq_true_iff]
  unfold IsWrongDownEvent IsWrongUpEvent
  rw [hd_t, hd_t1, ht2]
  refine or_congr_left (and_congr_right fun _ => exists_congr fun u => and_congr_right fun hu => ?_)
  rw [hmk u hu]

/-- 1-hop locality of `wrongDown3Bool` at round `t + 1` under `spliceRoundOn`. -/
theorem wrongDown3Bool_spliceRoundOn_eq_of_agree (cfg : LocalConfig) (ρ : RandTape V cfg)
    (S : Finset V) {t : ℕ} (ht : t < cfg.rounds) {v : V} {s₁ s₂ : RoundSlice V cfg}
    (hagree : ∀ u ∈ G.neighborFinset v, s₁ u = s₂ u) :
    wrongDown3Bool G cfg (spliceRoundOn ρ S ⟨t, ht⟩ s₁) (t + 1) v =
      wrongDown3Bool G cfg (spliceRoundOn ρ S ⟨t, ht⟩ s₂) (t + 1) v := by
  have hprev : ∀ x s, 1 ≤ s → s ≤ t →
      randVal (spliceRoundOn ρ S ⟨t, ht⟩ s₁) x s =
        randVal (spliceRoundOn ρ S ⟨t, ht⟩ s₂) x s := fun x s _ hs => by
    rw [randVal_spliceRoundOn_ne_nat _ _ _ _ _ (by omega),
      randVal_spliceRoundOn_ne_nat _ _ _ _ _ (by omega)]
  have hst := localState_eq_of_rand_agree G cfg hprev
  have hd_t := degSum_eq_of_rand_agree G cfg (t := t + 1)
    (fun x a ha1 ha2 => hprev x a ha1 (by omega)) v
  have hmk : ∀ u ∈ G.neighborFinset v,
      isMarked G cfg (spliceRoundOn ρ S ⟨t, ht⟩ s₁) (t + 1) u =
        isMarked G cfg (spliceRoundOn ρ S ⟨t, ht⟩ s₂) (t + 1) u := by
    intro u hu
    apply Bool.eq_iff_iff.mpr
    simp only [isMarked_eq_true_iff, Nat.add_sub_cancel, (hst t le_rfl u).1, (hst t le_rfl u).2.1,
      randVal_spliceRoundOn_eq_nat, hagree u hu]
  apply Bool.eq_iff_iff.mpr
  rw [wrongDown3Bool_eq_true_iff, wrongDown3Bool_eq_true_iff]
  unfold IsWrongDown3Event
  rw [hd_t]
  refine and_congr_right fun _ => exists_congr fun u => and_congr_right fun hu => ?_
  rw [hmk u hu]

/-- **Claim 2.10 (`clm:totalWrong`, `main.tex:511-512`)**:
Independent of the randomness of `V \ Γ²(v)`, the total number of wrong moves for `v` exceeds
`20 * δ * T` with probability at most `exp (-(5 / 2) * δ * T)`. -/
theorem claim_2_10_total_wrong (cfg : LocalConfig) (S : Finset V) (ρ₀ : RandTape V cfg)
    {v : V} (hS : ball2 G v ⊆ S) :
    prob (tapeOnSubsetPMF V cfg S ρ₀)
      {ρ | 20 * deltaConst * (cfg.rounds : ℝ) ≤
        (((Finset.Icc 1 cfg.rounds).filter fun r => wrongMoveBool G cfg ρ r v = true).card : ℝ)} ≤
      Real.exp (-(5 / 2 : ℝ) * deltaConst * (cfg.rounds : ℝ)) := by
  let M := indicatorSupermartingale cfg (fun r ρ => wrongMoveBool G cfg ρ r v) (10 * deltaConst)
  have hsuper := expect_tapeOnSubsetPMF_supermartingale S ρ₀ M (fun t ht ρ =>
    indicatorSupermartingale_step_le cfg _ (10 * deltaConst) S ht ρ
      (fun r hr slice => wrongMoveBool_eq_of_rand_agree G cfg
        (fun u a _ ha2 => randVal_spliceRoundOn_ne_nat ρ S ht slice u
          (by have := (Finset.mem_Icc.mp hr).2; omega)) v)
      (prob_wrongMoveBool_le G cfg ρ S ht hS))
  rw [show M 0 = fun _ => (1 : ℝ) from funext (indicatorSupermartingale_zero cfg _ _),
    expect_const] at hsuper
  have hsub :
      {ρ : RandTape V cfg | 20 * deltaConst * (cfg.rounds : ℝ) ≤
        (((Finset.Icc 1 cfg.rounds).filter fun r => wrongMoveBool G cfg ρ r v = true).card : ℝ)} ⊆
      {ρ | Real.exp ((5 / 2 : ℝ) * deltaConst * (cfg.rounds : ℝ)) ≤ M cfg.rounds ρ} := by
    intro ρ hcard
    dsimp only [Set.mem_ofPred_eq] at hcard ⊢
    have h1 := exp_le_indicatorSupermartingale_of_card_ge cfg
      (fun r ρ => wrongMoveBool G cfg ρ r v) (10 * deltaConst) ρ (by linarith)
    refine le_trans ?_ h1
    apply Real.exp_le_exp.mpr; ring_nf; exact le_rfl
  have hmk := markov_le (tapeOnSubsetPMF V cfg S ρ₀)
    (indicatorSupermartingale_nonneg cfg (fun r ρ => wrongMoveBool G cfg ρ r v)
      (10 * deltaConst) cfg.rounds)
    (Real.exp ((5 / 2 : ℝ) * deltaConst * (cfg.rounds : ℝ)))
  have hprob := (prob_mono _ hsub).trans ((le_div_iff₀' (Real.exp_pos _)).mpr (hmk.trans hsuper))
  refine hprob.trans_eq ?_
  rw [one_div, ← Real.exp_neg]
  congr 1; ring

end DegreeClaims

/-! ### 3. Counterexample to Claim 2.7 under Literal `!deadAfterStep1` Marking -/

section LiteralMarkedInRoundCounterexample

/-- Step 1 death check under literal history (`main.tex:291`). -/
def deadAfterStep1Lit {V : Type*} (prev : ℕ → V → NodeState V) (t : ℕ) (v : V) : Bool :=
  let st := prev (t - 1) v
  st.dead || (!st.sleeping t &&
    decide ((Finset.Icc 1 (t - 1)).filter fun r =>
      ((st.relNbrs r).filter fun w => (prev r w).joinedAt r = true).Nonempty).Nonempty)

/-- Literal `markedInRound` checking `!deadAfterStep1Lit prev t v` (`main.tex:304,306`). -/
def markedInRoundLiteral {V : Type*} (cfg : LocalConfig) (ρ : RandTape V cfg)
    (prev : ℕ → V → NodeState V) (t : ℕ) (v : V) : Bool :=
  !deadAfterStep1Lit prev t v && belowDyadic cfg (randVal ρ v t) (prev (t - 1) v).pShift 0

/-- Full state history using `markedInRoundLiteral` in Step 3. -/
def localHistLiteralMarked {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (cfg : LocalConfig) (ρ : RandTape V cfg) : (t : ℕ) → (ℕ → V → NodeState V)
  | 0 => fun _ v => initNodeState G cfg ρ v
  | t + 1 =>
    let prev := localHistLiteralMarked G cfg ρ t
    let rCur := t + 1
    fun s v =>
      if s ≤ t then prev s v
      else
        let stPrev := prev t v
        let d1 := deadAfterStep1Lit prev rCur v
        let deadAt := fun r u => (prev r u).dead
        let pShiftAt := fun r u => (prev (r - 1) u).pShift
        let slp := stPrev.sleeping rCur
        let mkSelf := markedInRoundLiteral cfg ρ prev rCur v
        let anyNbrMk :=
          decide (∃ w ∈ stPrev.relNbrs rCur, markedInRoundLiteral cfg ρ prev rCur w = true)
        let joinedNow := !d1 && !slp && mkSelf && !anyNbrMk
        { relNbrs := fun t'' => (step2ForTarget cfg ρ deadAt pShiftAt rCur t''
            (stPrev.relNbrs t'') (stPrev.stopped t'')).1
          stopped := fun t'' => (step2ForTarget cfg ρ deadAt pShiftAt rCur t''
            (stPrev.relNbrs t'') (stPrev.stopped t'')).2.1
          sleeping := fun s' => stPrev.sleeping s' ||
            step2NewSleep cfg ρ deadAt pShiftAt rCur stPrev.relNbrs stPrev.stopped s'
          dead := d1 || joinedNow
          joinedAt := fun r => if r = rCur then joinedNow else stPrev.joinedAt r
          pShift := if slp ∨ anyNbrMk then stPrev.pShift + 1 else max (stPrev.pShift - 1) 1 }

/-- State of vertex `v` after round `t` under `markedInRoundLiteral`. -/
def localStateLiteralMarked {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (cfg : LocalConfig) (ρ : RandTape V cfg) (t : ℕ) (v : V) : NodeState V :=
  localHistLiteralMarked G cfg ρ t t v

/-- Whether vertex `v` is marked in round `t` under `markedInRoundLiteral`. -/
def isMarkedLiteral {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (cfg : LocalConfig) (ρ : RandTape V cfg) (t : ℕ) (v : V) : Bool :=
  markedInRoundLiteral cfg ρ (localHistLiteralMarked G cfg ρ (t - 1)) t v

/-- Start-of-round marking probability `p_t(v)` (`ℱ_{t-1}`-measurable) under literal marking. -/
noncomputable def effProbLiteral {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (cfg : LocalConfig) (ρ : RandTape V cfg) (t : ℕ) (v : V) : ℝ :=
  if !(localStateLiteralMarked G cfg ρ (t - 1) v).dead then
    dyadicProb (localStateLiteralMarked G cfg ρ (t - 1) v).pShift
  else 0

/-- Sum of neighbor marking probabilities `d_t(v)` under `localHistLiteralMarked`. -/
noncomputable def degSumLiteral {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (cfg : LocalConfig) (ρ : RandTape V cfg) (t : ℕ) (v : V) : ℝ :=
  ∑ u ∈ G.neighborFinset v, effProbLiteral G cfg ρ t u

private theorem histLit_zero_eq {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (cfg : LocalConfig) (ρ : RandTape V cfg) (r : ℕ) (x : V) :
    localHistLiteralMarked G cfg ρ 0 r x = localState G cfg ρ 0 x := by
  rw [localHistLiteralMarked, localState_zero]

private theorem refineStep2_subset_lit {V : Type*} (cfg : LocalConfig) (ρ : RandTape V cfg)
    (deadAt : ℕ → V → Bool) (pShiftAt : ℕ → V → ℕ) (t'' : ℕ) :
    ∀ (rs : List ℕ) (s : Finset V) (b : Bool),
      (refineStep2ForRound cfg ρ deadAt pShiftAt t'' rs (s, b)).1 ⊆ s
  | [], _, _ => by rw [refineStep2ForRound_nil]
  | r :: rs, s, b => by
    rw [refineStep2ForRound_cons]
    cases b with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs
      · exact Finset.filter_subset _ _
      · exact (refineStep2_subset_lit cfg ρ deadAt pShiftAt t'' rs _ false).trans
          (Finset.filter_subset _ _)

private theorem refineStep2ForRound_false_of_card_le {V : Type*} (cfg : LocalConfig)
    (ρ : RandTape V cfg) (deadAt : ℕ → V → Bool) (pShiftAt : ℕ → V → ℕ) (t'' : ℕ) :
    ∀ (rs : List ℕ) (s : Finset V), s.card ≤ cfg.threshK →
      (refineStep2ForRound cfg ρ deadAt pShiftAt t'' rs (s, false)).2.1 = false ∧
      (refineStep2ForRound cfg ρ deadAt pShiftAt t'' rs (s, false)).2.2 = none
  | [], _, _ => ⟨by rw [refineStep2ForRound_nil], by rw [refineStep2ForRound_nil]⟩
  | r :: rs, s, hcard => by
    rw [refineStep2ForRound_cons]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hfilt_card : (s.filter fun u => (!deadAt r u &&
        belowDyadic cfg (randVal ρ u t'') (pShiftAt r u) (t'' - r)) = true).card ≤
        cfg.threshK := (Finset.card_filter_le _ _).trans hcard
    have hnot : ¬ (2 ^ (5 * (t'' - r)) + cfg.threshK < (s.filter fun u => (!deadAt r u &&
        belowDyadic cfg (randVal ρ u t'') (pShiftAt r u) (t'' - r)) = true).card) :=
      Nat.not_lt_of_ge (hfilt_card.trans (Nat.le_add_left _ _))
    simp only [hnot, ↓reduceIte]
    exact refineStep2ForRound_false_of_card_le cfg ρ deadAt pShiftAt t'' rs _ hfilt_card

private theorem refineStep2ForRound_mem_of_card_le {V : Type*} (cfg : LocalConfig)
    (ρ : RandTape V cfg) (deadAt : ℕ → V → Bool) (pShiftAt : ℕ → V → ℕ) (t'' : ℕ)
    (P : ℕ → Prop) {w : V} (hw_d : ∀ r, P r → deadAt r w = false)
    (hw_b : ∀ r, P r → belowDyadic cfg (randVal ρ w t'') (pShiftAt r w) (t'' - r) = true) :
    ∀ (rs : List ℕ) (s : Finset V), (∀ r ∈ rs, P r) → s.card ≤ cfg.threshK →
      w ∈ s → w ∈ (refineStep2ForRound cfg ρ deadAt pShiftAt t'' rs (s, false)).1
  | [], _, _, _, hw => by rw [refineStep2ForRound_nil]; exact hw
  | r :: rs, s, hrs, hcard, hw => by
    rw [refineStep2ForRound_cons]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hfilt_card : (s.filter fun u => (!deadAt r u &&
        belowDyadic cfg (randVal ρ u t'') (pShiftAt r u) (t'' - r)) = true).card ≤
        cfg.threshK := (Finset.card_filter_le _ _).trans hcard
    have hnot : ¬ (2 ^ (5 * (t'' - r)) + cfg.threshK < (s.filter fun u => (!deadAt r u &&
        belowDyadic cfg (randVal ρ u t'') (pShiftAt r u) (t'' - r)) = true).card) :=
      Nat.not_lt_of_ge (hfilt_card.trans (Nat.le_add_left _ _))
    simp only [hnot, ↓reduceIte]
    refine refineStep2ForRound_mem_of_card_le cfg ρ deadAt pShiftAt t'' P hw_d hw_b rs _
      (fun x hx => hrs x (by simp [hx])) hfilt_card (Finset.mem_filter.mpr ⟨hw, ?_⟩)
    simp [hw_d r (hrs r (by simp)), hw_b r (hrs r (by simp))]

private theorem histLit_relNbrs_subset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cfg : LocalConfig) (ρ : RandTape V cfg) :
    ∀ k r x t'', (localHistLiteralMarked G cfg ρ k r x).relNbrs t'' ⊆ G.neighborFinset x
  | 0, r, x, t'' => by
    rw [histLit_zero_eq, localState_zero_relNbrs]
    intro u hu; exact (G.mem_neighborFinset x u).mpr ((mem_initRelNbrs G cfg ρ x u t'').mp hu).2.2.1
  | k + 1, r, x, t'' => by
    by_cases hrt : r ≤ k
    · simp only [localHistLiteralMarked, hrt, ↓reduceIte]
      exact histLit_relNbrs_subset G cfg ρ k r x t''
    · simp only [localHistLiteralMarked, hrt, ↓reduceIte]
      rw [step2ForTarget_eq]
      split_ifs
      · exact (refineStep2_subset_lit _ _ _ _ _ _ _ _).trans
          (histLit_relNbrs_subset G cfg ρ k k x t'')
      · exact histLit_relNbrs_subset G cfg ρ k k x t''

private theorem histLit_sleep_stop_false {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (cfg : LocalConfig)
    (hsmall : ∀ x, (G.neighborFinset x).card ≤ cfg.threshK) (ρ : RandTape V cfg) :
    ∀ k r x s, (localHistLiteralMarked G cfg ρ k r x).sleeping s = false ∧
      (localHistLiteralMarked G cfg ρ k r x).stopped s = false
  | 0, r, x, s => by
    have hcard : ∀ t'', (initRelNbrs G cfg ρ x t'').card ≤ cfg.threshK := fun t'' =>
      (Finset.card_le_card fun u hu =>
        (G.mem_neighborFinset x u).mpr ((mem_initRelNbrs G cfg ρ x u t'').mp hu).2.2.1).trans
        (hsmall x)
    refine ⟨?_, ?_⟩
    · rw [histLit_zero_eq, localState_zero_sleeping, ← Bool.not_eq_true, initSleeping_eq_true_iff]
      rintro ⟨_, _, t, _, hgt⟩
      rcases hgt with h | ⟨_, h⟩
      · exact absurd h (Nat.not_lt_of_ge ((hcard t).trans (Nat.le_add_left _ _)))
      · exact absurd h (Nat.not_lt_of_ge ((hcard t).trans (Nat.le_add_left _ _)))
    · rw [histLit_zero_eq, localState_zero_stopped, ← Bool.not_eq_true, initStopped_eq_true_iff]
      rintro ⟨_, _, hgt⟩
      exact absurd hgt (Nat.not_lt_of_ge ((hcard s).trans (Nat.le_add_left _ _)))
  | k + 1, r, x, s => by
    by_cases hrt : r ≤ k
    · simp only [localHistLiteralMarked, hrt, ↓reduceIte]
      exact histLit_sleep_stop_false G cfg hsmall ρ k r x s
    · simp only [localHistLiteralMarked, hrt, ↓reduceIte]
      have hcard_k : ∀ t'',
          ((localHistLiteralMarked G cfg ρ k k x).relNbrs t'').card ≤ cfg.threshK :=
        fun t'' => (Finset.card_le_card (histLit_relNbrs_subset G cfg ρ k k x t'')).trans (hsmall x)
      have hstep : ∀ t'',
          (step2ForTarget cfg ρ (fun a b => (localHistLiteralMarked G cfg ρ k a b).dead)
            (fun a b => (localHistLiteralMarked G cfg ρ k (a - 1) b).pShift) (k + 1) t''
            ((localHistLiteralMarked G cfg ρ k k x).relNbrs t'')
            ((localHistLiteralMarked G cfg ρ k k x).stopped t'')).2.1 = false ∧
          (step2ForTarget cfg ρ (fun a b => (localHistLiteralMarked G cfg ρ k a b).dead)
            (fun a b => (localHistLiteralMarked G cfg ρ k (a - 1) b).pShift) (k + 1) t''
            ((localHistLiteralMarked G cfg ρ k k x).relNbrs t'')
            ((localHistLiteralMarked G cfg ρ k k x).stopped t'')).2.2 = none := fun t'' => by
        rw [step2ForTarget_eq, (histLit_sleep_stop_false G cfg hsmall ρ k k x t'').2]
        split_ifs
        · exact refineStep2ForRound_false_of_card_le _ _ _ _ _ _ _ (hcard_k t'')
        · exact ⟨rfl, rfl⟩
      have hnslp : step2NewSleep cfg ρ (fun a b => (localHistLiteralMarked G cfg ρ k a b).dead)
          (fun a b => (localHistLiteralMarked G cfg ρ k (a - 1) b).pShift) (k + 1)
          (localHistLiteralMarked G cfg ρ k k x).relNbrs
          (localHistLiteralMarked G cfg ρ k k x).stopped s = false := by
        rw [← Bool.not_eq_true, step2NewSleep_eq_true_iff]
        rintro ⟨t'', _, a, hsome, _⟩
        rw [(hstep t'').2] at hsome; cases hsome
      exact ⟨by rw [(histLit_sleep_stop_false G cfg hsmall ρ k k x s).1, hnslp]; rfl,
        (hstep s).1⟩

private theorem histLit_succ_self_dead_of_not_marked {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cfg : LocalConfig) (ρ : RandTape V cfg) (t : ℕ) (v : V)
    (hmk : markedInRoundLiteral cfg ρ (localHistLiteralMarked G cfg ρ t) (t + 1) v = false) :
    (localHistLiteralMarked G cfg ρ (t + 1) (t + 1) v).dead =
      deadAfterStep1Lit (localHistLiteralMarked G cfg ρ t) (t + 1) v := by
  rw [localHistLiteralMarked]
  simp only [Nat.not_succ_le_self, ↓reduceIte, hmk, Bool.and_false, Bool.false_and, Bool.or_false]

private theorem histLit_succ_self_joinedAt_of_not {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cfg : LocalConfig) (ρ : RandTape V cfg) (t : ℕ) (v : V)
    (h_any : ¬ ∃ w ∈ (localHistLiteralMarked G cfg ρ t t v).relNbrs (t + 1),
      markedInRoundLiteral cfg ρ (localHistLiteralMarked G cfg ρ t) (t + 1) w = true) :
    (localHistLiteralMarked G cfg ρ (t + 1) (t + 1) v).joinedAt (t + 1) =
      (!deadAfterStep1Lit (localHistLiteralMarked G cfg ρ t) (t + 1) v &&
        !(localHistLiteralMarked G cfg ρ t t v).sleeping (t + 1) &&
        markedInRoundLiteral cfg ρ (localHistLiteralMarked G cfg ρ t) (t + 1) v) := by
  rw [localHistLiteralMarked]
  simp only [Nat.not_succ_le_self, ↓reduceIte, decide_eq_false h_any, Bool.not_false, Bool.and_true]

private theorem histLit_succ_self_joinedAt_ne {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cfg : LocalConfig) (ρ : RandTape V cfg) (t s : ℕ) (v : V)
    (hne : s ≠ t + 1) :
    (localHistLiteralMarked G cfg ρ (t + 1) (t + 1) v).joinedAt s =
      (localHistLiteralMarked G cfg ρ t t v).joinedAt s := by
  rw [localHistLiteralMarked]
  simp only [Nat.not_succ_le_self, ↓reduceIte, hne]

private theorem histLit_succ_self_pShift_of_any {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cfg : LocalConfig) (ρ : RandTape V cfg) (t : ℕ) (v : V)
    (h_any : ∃ w ∈ (localHistLiteralMarked G cfg ρ t t v).relNbrs (t + 1),
      markedInRoundLiteral cfg ρ (localHistLiteralMarked G cfg ρ t) (t + 1) w = true) :
    (localHistLiteralMarked G cfg ρ (t + 1) (t + 1) v).pShift =
      (localHistLiteralMarked G cfg ρ t t v).pShift + 1 := by
  rw [localHistLiteralMarked]
  simp only [Nat.not_succ_le_self, ↓reduceIte, decide_eq_true h_any, or_true, ↓reduceIte]

private theorem histLit_succ_self_pShift_of_not {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cfg : LocalConfig) (ρ : RandTape V cfg) (t : ℕ) (v : V)
    (hslp : (localHistLiteralMarked G cfg ρ t t v).sleeping (t + 1) = false)
    (h_any : ¬ ∃ w ∈ (localHistLiteralMarked G cfg ρ t t v).relNbrs (t + 1),
      markedInRoundLiteral cfg ρ (localHistLiteralMarked G cfg ρ t) (t + 1) w = true) :
    (localHistLiteralMarked G cfg ρ (t + 1) (t + 1) v).pShift =
      max ((localHistLiteralMarked G cfg ρ t t v).pShift - 1) 1 := by
  rw [localHistLiteralMarked]
  simp only [Nat.not_succ_le_self, ↓reduceIte, hslp, decide_eq_false h_any, Bool.false_eq_true,
    or_self]

/-- **Counterexample to Claim 2.7 (`clm: heavy`, `main.tex:473`) under `!deadAfterStep1` marking**:
For every `R ≥ 8`, on a 2-level spider graph `Fin 177` (`maxDeg = 88`, `threshK = 220`), at
round `8` (`t = 7`), `d_8(0) = 11 = heavyConst`, yet every neighbor `u_i ∈ Γ(0)` dies in Step 1 of
round `8` (from its leaf `w_i` having joined in round `7`), so
`Pr[∀ u ∈ Γ(0), isMarkedLiteral 8 u = false]` equals `1 > δ / 4`. -/
theorem claim_2_7_counterexample_literal_markedInRound (R : ℕ) (hR : 8 ≤ R) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (cfg : LocalConfig) (ρ : RandTape V cfg) (t : ℕ) (ht : t < cfg.rounds) (v : V),
      (∀ u, G.degree u ≤ cfg.maxDeg) ∧ 220 ≤ cfg.threshK ∧ cfg.rounds = R ∧
      heavyConst ≤ degSumLiteral G cfg ρ (t + 1) v ∧
      ∀ S : Finset V, G.neighborFinset v ⊆ S →
        deltaConst / 4 < prob (roundSlicePMF V cfg)
          {slice | ∀ u ∈ G.neighborFinset v,
            isMarkedLiteral G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) u = false} := by
  let V := Fin 177
  let v0 : V := ⟨0, by decide⟩
  let G : SimpleGraph V :=
    { Adj := fun u w =>
        (u.val = 0 ∧ 1 ≤ w.val ∧ w.val ≤ 88) ∨
        (w.val = 0 ∧ 1 ≤ u.val ∧ u.val ≤ 88) ∨
        (1 ≤ u.val ∧ u.val ≤ 88 ∧ w.val = u.val + 88) ∨
        (1 ≤ w.val ∧ w.val ≤ 88 ∧ u.val = w.val + 88)
      symm := ⟨fun _ _ h => by
        rcases h with h | h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr h))
        · exact Or.inr (Or.inr (Or.inl h))⟩
      loopless := ⟨fun _ h => by rcases h with h | h | h | h <;> omega⟩ }
  let cfg : LocalConfig := ⟨88, 220, R⟩
  have hmd : cfg.maxDeg = 88 := rfl
  have htk : cfg.threshK = 220 := rfl
  have hcr : cfg.rounds = R := rfl
  have hclog : Nat.clog 2 88 = 7 := by decide
  have hinit8 : cfg.initShift = 8 := by rw [cfg.initShift_eq, hmd, hclog]
  have hBpos : 0 < 2 ^ cfg.precBits := Nat.two_pow_pos _
  have hpb : cfg.precBits = 8 + R := by rw [cfg.precBits_eq, hinit8, hcr]
  have hge2 : ∀ e, 1 ≤ e → e ≤ 8 → 2 ^ (cfg.precBits - e) < 2 ^ cfg.precBits - 1 := by
    intro e he1 he8
    have h1 := Nat.pow_le_pow_right (by decide : 1 ≤ 2)
      (show cfg.precBits - e ≤ cfg.precBits - 1 by omega)
    have h2 : 2 ^ (cfg.precBits - 1) * 2 = 2 ^ cfg.precBits := by
      rw [← pow_succ, show cfg.precBits - 1 + 1 = cfg.precBits by omega]
    have hpos : 2 ≤ 2 ^ (cfg.precBits - 1) := Nat.le_self_pow (by omega) 2
    omega
  let ρ : RandTape V cfg := fun x r =>
    if r.val + 1 = 7 ∧ 89 ≤ x.val then ⟨0, hBpos⟩
    else ⟨2 ^ cfg.precBits - 1, Nat.sub_lt hBpos (by decide)⟩
  have hnbr0_mem : ∀ w : V, w ∈ G.neighborFinset v0 ↔ 1 ≤ w.val ∧ w.val ≤ 88 := fun w => by
    rw [SimpleGraph.mem_neighborFinset]; dsimp only [G, v0]
    exact ⟨fun h => by rcases h with h | h | h | h <;> omega, fun h => Or.inl ⟨rfl, h⟩⟩
  have hnbr0_card : (G.neighborFinset v0).card = 88 := by
    let f : Fin 88 → V := fun i => ⟨i.val + 1, by omega⟩
    have hf : Function.Injective f := fun i j hij => Fin.ext (by
      have := congrArg Fin.val hij; dsimp [f] at this; omega)
    have himg : G.neighborFinset v0 = Finset.univ.image f := by
      ext w; rw [hnbr0_mem, Finset.mem_image]
      exact ⟨fun h => ⟨⟨w.val - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp [f]; omega)⟩,
        fun ⟨i, _, hi⟩ => by rw [← hi]; dsimp [f]; omega⟩
    rw [himg, Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  have hdeg : ∀ u : V, G.degree u ≤ cfg.maxDeg := fun u => by
    rw [← G.card_neighborFinset_eq_degree, hmd]
    by_cases hu0 : u.val = 0
    · have hsub : G.neighborFinset u ⊆ G.neighborFinset v0 := fun w hw => by
        rw [hnbr0_mem]; rw [SimpleGraph.mem_neighborFinset] at hw; dsimp only [G] at hw
        rcases hw with h | h | h | h <;> omega
      exact (Finset.card_le_card hsub).trans hnbr0_card.le
    · let a : V := ⟨min (u.val + 88) 176, by omega⟩
      let b : V := ⟨u.val - 88, by omega⟩
      have hsub : G.neighborFinset u ⊆ ({v0, a, b} : Finset V) := fun w hw => by
        rw [SimpleGraph.mem_neighborFinset] at hw; dsimp only [G] at hw
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hw with h | h | h | h
        · omega
        · left; exact Fin.ext h.1
        · right; left; exact Fin.ext (by dsimp [a]; omega)
        · right; right; exact Fin.ext (by dsimp [b]; omega)
      have hcard3 : ({v0, a, b} : Finset V).card ≤ 88 := by
        refine le_trans (Finset.card_insert_le _ _) ?_
        refine le_trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) ?_
        rw [Finset.card_singleton]; decide
      exact (Finset.card_le_card hsub).trans hcard3
  have hsmall : ∀ x : V, (G.neighborFinset x).card ≤ cfg.threshK := fun x => by
    have := hdeg x; rw [← G.card_neighborFinset_eq_degree] at this; omega
  have hagree_core : ∀ (ρ' : RandTape V cfg),
      (∀ x s, 1 ≤ s → s ≤ 7 → randVal ρ' x s = randVal ρ x s) →
      (∀ k ≤ 6, ∀ r ≤ k, ∀ x : V,
        (localHistLiteralMarked G cfg ρ' k r x).dead = false ∧
        (∀ s, (localHistLiteralMarked G cfg ρ' k r x).joinedAt s = false) ∧
        (localHistLiteralMarked G cfg ρ' k r x).pShift = 8 - r) ∧
      (∀ k ≤ 7, ∀ u : V, (hu1 : 1 ≤ u.val) → (hu88 : u.val ≤ 88) →
        (⟨u.val + 88, by omega⟩ : V) ∈ (localStateLiteralMarked G cfg ρ' k u).relNbrs 7) ∧
      (∀ w : V, 89 ≤ w.val → (localHistLiteralMarked G cfg ρ' 7 7 w).joinedAt 7 = true) ∧
      (∀ u : V, 1 ≤ u.val → u.val ≤ 88 →
        (localStateLiteralMarked G cfg ρ' 7 u).dead = false ∧
        (localStateLiteralMarked G cfg ρ' 7 u).pShift = 3 ∧
        deadAfterStep1Lit (localHistLiteralMarked G cfg ρ' 7) 8 u = true) := by
    intro ρ' hρ'
    have hr_le6 : ∀ x s, 1 ≤ s → s ≤ 6 → randVal ρ' x s = 2 ^ cfg.precBits - 1 := by
      intro x s hs1 hs6; rw [hρ' x s hs1 (by omega), randVal_eq_of_mem ρ x hs1 (by omega)]
      simp [ρ, show s ≠ 7 by omega]
    have hr7_leaf : ∀ x : V, 89 ≤ x.val → randVal ρ' x 7 = 0 := fun x hx => by
      rw [hρ' x 7 (by omega) (by omega), randVal_eq_of_mem ρ x (by omega) (by omega)]; simp [ρ, hx]
    have hr7_nleaf : ∀ x : V, x.val ≤ 88 → randVal ρ' x 7 = 2 ^ cfg.precBits - 1 := fun x hx => by
      rw [hρ' x 7 (by omega) (by omega), randVal_eq_of_mem ρ x (by omega) (by omega)]
      simp [ρ, show ¬ (89 ≤ x.val) by omega]
    have h1_6 : ∀ k ≤ 6, ∀ r ≤ k, ∀ x : V,
        (localHistLiteralMarked G cfg ρ' k r x).dead = false ∧
        (∀ s, (localHistLiteralMarked G cfg ρ' k r x).joinedAt s = false) ∧
        (localHistLiteralMarked G cfg ρ' k r x).pShift = 8 - r := by
      intro k hk; induction k with
      | zero =>
        intro r hr x; obtain rfl : r = 0 := Nat.le_zero.mp hr
        rw [histLit_zero_eq, localState_zero_dead, localState_zero_pShift]
        exact ⟨rfl, fun s => localState_zero_joinedAt G cfg ρ' x s, hinit8⟩
      | succ k ih =>
        intro r hr x
        by_cases hrk : r ≤ k
        · rw [localHistLiteralMarked]; simp only [hrk, ↓reduceIte]; exact ih (by omega) r hrk x
        · obtain rfl : r = k + 1 := by omega
          have hd1 : ∀ y,
              deadAfterStep1Lit (localHistLiteralMarked G cfg ρ' k) (k + 1) y = false := by
            intro y; rw [← Bool.not_eq_true]; unfold deadAfterStep1Lit
            simp only [Nat.add_sub_cancel, (ih (by omega) k le_rfl y).1,
              (histLit_sleep_stop_false G cfg hsmall ρ' k k y (k + 1)).1, Bool.false_or,
              Bool.not_false, Bool.true_and, decide_eq_true_eq, Finset.filter_nonempty_iff,
              Finset.mem_Icc, not_exists, not_and]
            rintro a ⟨_, hak⟩ w _
            simp [(ih (by omega) a hak w).2.1 a]
          have hmk : ∀ y,
              markedInRoundLiteral cfg ρ' (localHistLiteralMarked G cfg ρ' k) (k + 1) y =
                false := by
            intro y; unfold markedInRoundLiteral
            rw [hd1 y, Nat.add_sub_cancel, (ih (by omega) k le_rfl y).2.2,
              hr_le6 y (k + 1) (by omega) hk, Bool.not_false, Bool.true_and,
              ← Bool.not_eq_true, belowDyadic_eq_true_iff, not_lt]
            exact (hge2 (8 - k) (by omega) (by omega)).le
          have hany : ¬ ∃ w ∈ (localHistLiteralMarked G cfg ρ' k k x).relNbrs (k + 1),
              markedInRoundLiteral cfg ρ' (localHistLiteralMarked G cfg ρ' k) (k + 1) w = true := by
            rintro ⟨w, _, hw⟩; rw [hmk w] at hw; cases hw
          have hslp := (histLit_sleep_stop_false G cfg hsmall ρ' k k x (k + 1)).1
          refine ⟨by rw [histLit_succ_self_dead_of_not_marked G cfg ρ' k x (hmk x), hd1 x],
            fun s => ?_, ?_⟩
          · by_cases hs : s = k + 1
            · subst hs; rw [histLit_succ_self_joinedAt_of_not G cfg ρ' k x hany, hd1 x, hslp,
                hmk x]; rfl
            · rw [histLit_succ_self_joinedAt_ne G cfg ρ' k s x hs]
              exact (ih (by omega) k le_rfl x).2.1 s
          · rw [histLit_succ_self_pShift_of_not G cfg ρ' k x hslp hany,
              (ih (by omega) k le_rfl x).2.2]
            omega
    have hw_rel7 : ∀ k ≤ 7, ∀ u : V, (hu1 : 1 ≤ u.val) → (hu88 : u.val ≤ 88) →
        (⟨u.val + 88, by omega⟩ : V) ∈ (localStateLiteralMarked G cfg ρ' k u).relNbrs 7 := by
      intro k hk u hu1 hu88; induction k with
      | zero =>
        unfold localStateLiteralMarked
        rw [histLit_zero_eq, localState_zero_relNbrs, mem_initRelNbrs]
        exact ⟨by omega, by omega, Or.inr (Or.inr (Or.inl ⟨hu1, hu88, rfl⟩)),
          by rw [hr7_leaf _ (by dsimp; omega)]; exact Nat.two_pow_pos _⟩
      | succ k ih =>
        have hstep : (localStateLiteralMarked G cfg ρ' (k + 1) u).relNbrs 7 =
            (step2ForTarget cfg ρ' (fun a b => (localHistLiteralMarked G cfg ρ' k a b).dead)
              (fun a b => (localHistLiteralMarked G cfg ρ' k (a - 1) b).pShift) (k + 1) 7
              ((localHistLiteralMarked G cfg ρ' k k u).relNbrs 7)
              ((localHistLiteralMarked G cfg ρ' k k u).stopped 7)).1 := by
          unfold localStateLiteralMarked
          rw [localHistLiteralMarked]; simp only [show ¬ (k + 1 ≤ k) by omega, ↓reduceIte]
        rw [hstep, step2ForTarget_eq, (histLit_sleep_stop_false G cfg hsmall ρ' k k u 7).2]
        split_ifs
        · exact refineStep2ForRound_mem_of_card_le cfg ρ'
            (fun a b => (localHistLiteralMarked G cfg ρ' k a b).dead)
            (fun a b => (localHistLiteralMarked G cfg ρ' k (a - 1) b).pShift) 7 (fun r => r ≤ k)
            (fun r hr => (h1_6 k (by omega) r hr _).1)
            (fun r _ => by
              rw [belowDyadic_eq_true_iff, hr7_leaf _ (by dsimp; omega)]
              exact Nat.two_pow_pos _)
            (step2Range (k + 1) 7) _ (fun r hr => Nat.lt_succ_iff.mp (mem_step2Range.mp hr).2.1)
            ((Finset.card_le_card (histLit_relNbrs_subset G cfg ρ' k k u 7)).trans (hsmall u))
            (ih (by omega))
        · exact ih (by omega)
    have hd1_7 : ∀ y, deadAfterStep1Lit (localHistLiteralMarked G cfg ρ' 6) 7 y = false := by
      intro y; rw [← Bool.not_eq_true]; unfold deadAfterStep1Lit
      rw [show (7 : ℕ) - 1 = 6 by rfl]
      simp only [(h1_6 6 le_rfl 6 le_rfl y).1,
        (histLit_sleep_stop_false G cfg hsmall ρ' 6 6 y 7).1, Bool.false_or, Bool.not_false,
        Bool.true_and, decide_eq_true_eq, Finset.filter_nonempty_iff, Finset.mem_Icc, not_exists,
        not_and]
      rintro a ⟨_, ha6⟩ w _
      simp [(h1_6 6 le_rfl a ha6 w).2.1 a]
    have hmk7_leaf : ∀ x : V, 89 ≤ x.val →
        markedInRoundLiteral cfg ρ' (localHistLiteralMarked G cfg ρ' 6) 7 x = true := by
      intro x hx; unfold markedInRoundLiteral
      rw [hd1_7 x, show (7 : ℕ) - 1 = 6 by rfl, (h1_6 6 le_rfl 6 le_rfl x).2.2, Bool.not_false,
        Bool.true_and, belowDyadic_eq_true_iff, hr7_leaf x hx]
      exact Nat.two_pow_pos _
    have hmk7_nleaf : ∀ x : V, x.val ≤ 88 →
        markedInRoundLiteral cfg ρ' (localHistLiteralMarked G cfg ρ' 6) 7 x = false := by
      intro x hx; unfold markedInRoundLiteral
      rw [hd1_7 x, show (7 : ℕ) - 1 = 6 by rfl, (h1_6 6 le_rfl 6 le_rfl x).2.2, hr7_nleaf x hx,
        Bool.not_false, Bool.true_and, ← Bool.not_eq_true, belowDyadic_eq_true_iff, not_lt]
      exact (hge2 2 (by decide) (by decide)).le
    have hleaf_join : ∀ w : V, 89 ≤ w.val →
        (localHistLiteralMarked G cfg ρ' 7 7 w).joinedAt 7 = true := fun w hw => by
      have hany : ¬ ∃ y ∈ (localHistLiteralMarked G cfg ρ' 6 6 w).relNbrs 7,
          markedInRoundLiteral cfg ρ' (localHistLiteralMarked G cfg ρ' 6) 7 y = true := by
        rintro ⟨y, hy, hy_mk⟩
        have hadj : G.Adj w y :=
          (G.mem_neighborFinset w y).mp (histLit_relNbrs_subset G cfg ρ' 6 6 w 7 hy)
        have hy88 : y.val ≤ 88 := by
          dsimp only [G] at hadj; rcases hadj with h | h | h | h <;> omega
        rw [hmk7_nleaf y hy88] at hy_mk; cases hy_mk
      rw [histLit_succ_self_joinedAt_of_not G cfg ρ' 6 w hany, hd1_7 w,
        (histLit_sleep_stop_false G cfg hsmall ρ' 6 6 w 7).1, hmk7_leaf w hw]
      rfl
    have hmid : ∀ u : V, 1 ≤ u.val → u.val ≤ 88 →
        (localStateLiteralMarked G cfg ρ' 7 u).dead = false ∧
        (localStateLiteralMarked G cfg ρ' 7 u).pShift = 3 ∧
        deadAfterStep1Lit (localHistLiteralMarked G cfg ρ' 7) 8 u = true := fun u hu1 hu88 => by
      have hw_mem := hw_rel7 6 (by omega) u hu1 hu88
      have hany : ∃ w ∈ (localHistLiteralMarked G cfg ρ' 6 6 u).relNbrs 7,
          markedInRoundLiteral cfg ρ' (localHistLiteralMarked G cfg ρ' 6) 7 w = true :=
        ⟨⟨u.val + 88, by omega⟩, hw_mem, hmk7_leaf _ (by dsimp; omega)⟩
      have hslp7 := (histLit_sleep_stop_false G cfg hsmall ρ' 6 6 u 7).1
      have h7d : (localStateLiteralMarked G cfg ρ' 7 u).dead = false := by
        unfold localStateLiteralMarked
        rw [histLit_succ_self_dead_of_not_marked G cfg ρ' 6 u (hmk7_nleaf u (by omega)), hd1_7 u]
      have h7p : (localStateLiteralMarked G cfg ρ' 7 u).pShift = 3 := by
        unfold localStateLiteralMarked
        rw [histLit_succ_self_pShift_of_any G cfg ρ' 6 u hany, (h1_6 6 le_rfl 6 le_rfl u).2.2]
      have hd8 : deadAfterStep1Lit (localHistLiteralMarked G cfg ρ' 7) 8 u = true := by
        unfold deadAfterStep1Lit
        rw [show (8 : ℕ) - 1 = 7 by rfl]
        change (localStateLiteralMarked G cfg ρ' 7 u).dead ||
          (!(localHistLiteralMarked G cfg ρ' 7 7 u).sleeping 8 && _) = true
        rw [h7d, (histLit_sleep_stop_false G cfg hsmall ρ' 7 7 u 8).1]
        simp only [Bool.false_or, Bool.not_false, Bool.true_and, decide_eq_true_eq,
          Finset.filter_nonempty_iff, Finset.mem_Icc]
        exact ⟨7, ⟨by omega, by omega⟩, ⟨u.val + 88, by omega⟩, hw_rel7 7 le_rfl u hu1 hu88,
          hleaf_join _ (by dsimp; omega)⟩
      exact ⟨h7d, h7p, hd8⟩
    exact ⟨h1_6, hw_rel7, hleaf_join, hmid⟩
  have ⟨_, _, _, hmid_ρ⟩ := hagree_core ρ (fun _ _ _ _ => rfl)
  have ht : 7 < cfg.rounds := by rw [hcr]; omega
  have hdegsum : heavyConst ≤ degSumLiteral G cfg ρ (7 + 1) v0 := by
    unfold degSumLiteral effProbLiteral
    rw [show (7 + 1 : ℕ) - 1 = 7 by rfl]
    have hsum : ∑ u ∈ G.neighborFinset v0,
        (if !(localStateLiteralMarked G cfg ρ 7 u).dead then
          dyadicProb (localStateLiteralMarked G cfg ρ 7 u).pShift else 0) =
        ∑ _u ∈ G.neighborFinset v0, ((1 / 8 : ℝ)) := by
      refine Finset.sum_congr rfl fun u hu => ?_
      obtain ⟨hu1, hu88⟩ := (hnbr0_mem u).mp hu
      obtain ⟨hd, hp, _⟩ := hmid_ρ u hu1 hu88
      rw [hd, hp, dyadicProb_eq]
      norm_num
    rw [hsum, Finset.sum_const, nsmul_eq_mul, hnbr0_card, heavyConst_eq]
    norm_num
  refine ⟨V, inferInstance, inferInstance, G, inferInstance, cfg, ρ, 7, ht, v0, hdeg, le_rfl, rfl,
    hdegsum, fun S _ => ?_⟩
  have huniv :
      {slice : RoundSlice V cfg | ∀ u ∈ G.neighborFinset v0,
        isMarkedLiteral G cfg (spliceRoundOn ρ S ⟨7, ht⟩ slice) (7 + 1) u = false} = Set.univ := by
    ext slice; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    intro u hu
    obtain ⟨hu1, hu88⟩ := (hnbr0_mem u).mp hu
    have hagr : ∀ x s, 1 ≤ s → s ≤ 7 →
        randVal (spliceRoundOn ρ S ⟨7, ht⟩ slice) x s = randVal ρ x s := fun x s _ hs7 =>
      randVal_spliceRoundOn_ne_nat ρ S ht slice x (by omega)
    obtain ⟨_, _, hd8⟩ := (hagree_core _ hagr).2.2.2 u hu1 hu88
    unfold isMarkedLiteral markedInRoundLiteral
    rw [show (7 + 1 : ℕ) - 1 = 7 by rfl, hd8, Bool.not_true, Bool.false_and]
  have huniv1 : prob (roundSlicePMF V cfg) Set.univ = 1 := by
    rw [← Set.compl_empty, prob_compl, prob_eq_toReal]; simp
  rw [huniv, huniv1, deltaConst_eq]
  norm_num

attribute [nolint defsWithUnderscore] indicatorSupermartingale IsLightRound IsHeavyRound
  IsModerateRound IsWrongDownEvent IsWrongDown3Event sleepProb IsSecretlyDead heavyOrSleepNbrs
  IsType2GoodRound IsWrongUpEvent wrongMoveBool wrongDown3Bool deadAfterStep1Lit
  markedInRoundLiteral localHistLiteralMarked localStateLiteralMarked isMarkedLiteral
  effProbLiteral degSumLiteral
end LiteralMarkedInRoundCounterexample
end Papers.arxiv_2210_01104
