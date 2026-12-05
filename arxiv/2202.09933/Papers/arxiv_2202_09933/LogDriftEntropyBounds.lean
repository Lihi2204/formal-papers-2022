module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Heidari, Achilleas Anastasopoulos,
   S. Sandeep Pradhan, "Upper Bounds on the Feedback Error Exponent of Channels With States and
   Memory", arXiv:2202.09933 (v1), https://arxiv.org/abs/2202.09933. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_09933.LogDriftPosterior

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# MAP Predicates, Entropy Bounds, and Negative Log-Drift (`arXiv:2202.09933v1`)

Establishes the MAP predicates, simultaneous entropy vanishing, and strictly negative conditional
expected logarithmic drift on `logDriftCounterexampleVLC m` ($m \ge 1$) over
`(delayChannel, delayStateKernel)`:

- `IsMAPMsg`, `isMAPMsg_iff`, `logDriftCounterexample_wStar_zero_isMAPMsg`,
  `logDriftCounterexample_isMAPSymbol_false`: MAP message and MAP input symbol on `false^{2m+1}`.
- `channelLogRatioMax_delayChannel_le`, `logDriftCounterexample_condMsgEntropy_pos`,
  `logDriftCounterexample_condMsgEntropy_curr_le`, `logDriftCounterexample_exists_small_entropy`:
  simultaneous vanishing of both $H_{2m+1} < \epsilon$ and $H_{2m+2} < \epsilon$ on the
  positive-probability prefix $Y^{2m+1} = \mathrm{false}^{2m+1}$.
- `ratioEnt_step_le`, `logDriftCounterexample_condExp_log_drift_lt`: conditional expected
  log-entropy drift $< -1 / 4$ on $Y^{2m+1} = \mathrm{false}^{2m+1}$ despite `condKLMaxStep = 0`.

All results use only standard Lean axioms.

## Formalization notes

See `Papers/arxiv_2202_09933/README.md` (`## Formalization Notes` and `## Refuted Key Results`)
for full mathematical explanations of the refutations.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Filter MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2202_09933

/-! ### MAP predicates, positive entropy everywhere, and simultaneous `< ε` vanishing -/

section MAPAndEntropyBounds

/-- Predicate specifying that `wStar` is a MAP message given output history `yPrev`:
$w_* \in \arg\max_w \mathbb{P}(W = w \mid Y^{r-1} = y^{r-1})$. -/
def IsMAPMsg {X Y S : Type*} {M N : ℕ} [NeZero M]
    (Q : S → DiscreteChannel X Y) (stateKernel : StateKernel X S)
    (vlc : VLC X Y M N) (r : Fin N) (yPrev : Fin r.1 → Y) (wStar : Fin M) : Prop :=
  let P := vlcJointPMF Q stateKernel vlc
  ∀ w : Fin M,
    (P.map (fun ω ↦ (ω.1, takePrefix r.1 r.2.le (fun i ↦ (ω.2 i).2.2))) (w, yPrev)).toReal ≤
    (P.map (fun ω ↦ (ω.1, takePrefix r.1 r.2.le (fun i ↦ (ω.2 i).2.2)))
      (wStar, yPrev)).toReal

/-- Equivalence characterization of `IsMAPMsg`. -/
lemma isMAPMsg_iff {X Y S : Type*} {M N : ℕ} [NeZero M]
    (Q : S → DiscreteChannel X Y) (stateKernel : StateKernel X S)
    (vlc : VLC X Y M N) (r : Fin N) (yPrev : Fin r.1 → Y) (wStar : Fin M) :
    IsMAPMsg Q stateKernel vlc r yPrev wStar ↔
      let P := vlcJointPMF Q stateKernel vlc
      ∀ w : Fin M,
        (P.map (fun ω ↦ (ω.1, takePrefix r.1 r.2.le (fun i ↦ (ω.2 i).2.2))) (w, yPrev)).toReal ≤
        (P.map (fun ω ↦ (ω.1, takePrefix r.1 r.2.le (fun i ↦ (ω.2 i).2.2)))
          (wStar, yPrev)).toReal := Iff.rfl

/-- `0 : Fin 4` satisfies `IsMAPMsg` on `yPrev₀ = false^{2m+1}` (`m ≥ 1`). -/
theorem logDriftCounterexample_wStar_zero_isMAPMsg {m : ℕ} (hm : 1 ≤ m) :
    IsMAPMsg delayChannel delayStateKernel (logDriftCounterexampleVLC m)
      ⟨2 * m + 1, Nat.lt_succ_self _⟩ (fun _ ↦ false) 0 :=
  logDriftCounterexample_wStar_zero hm

/-- `false : Bool` satisfies `IsMAPSymbol` on `yPrev₀ = false^{2m+1}` (`m ≥ 1`). -/
theorem logDriftCounterexample_isMAPSymbol_false {m : ℕ} (hm : 1 ≤ m) :
    IsMAPSymbol
      ((vlcJointPMF delayChannel delayStateKernel (logDriftCounterexampleVLC m)).map Prod.snd)
      ⟨2 * m + 1, Nat.lt_succ_self _⟩ (fun _ ↦ false) false := by
  rw [isMAPSymbol_iff]
  intro x
  rw [logDriftCounterexample_input_prev_toReal hm x,
    logDriftCounterexample_input_prev_toReal hm false]
  have h1d : 0 ≤ 1 - delayDelta := by linarith [delayDelta_lt_half]
  have hc : 0 ≤ (1 / 4 : ℝ) * (1 - delayDelta) ^ (2 * m + 1) := by positivity
  have hqm : ceRatio ^ m ≤ 1 := pow_le_one₀ ceRatio_pos.le (by rw [ceRatio_eq]; norm_num)
  have h1qm : 0 ≤ 1 + ceRatio ^ m := by positivity [ceRatio_pos]
  cases x
  · simp
  · simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
    exact mul_le_mul_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_left hqm hc) h1qm

/-- Maximum channel log-likelihood ratio on `delayChannel` is at most `Real.log 10000`. -/
theorem channelLogRatioMax_delayChannel_le : channelLogRatioMax delayChannel ≤ Real.log 10000 := by
  rw [channelLogRatioMax_def]
  refine Finset.sup'_le _ _ fun ⟨⟨s₁, _⟩, ⟨⟨s₂, _⟩, y⟩⟩ _ ↦ ?_
  rw [toReal_delayChannel_apply, toReal_delayChannel_apply, delayDelta_def]
  cases s₁ <;> cases s₂ <;> cases y <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] <;>
    exact Real.log_le_log (by norm_num) (by norm_num)

/-- Every deterministic-state realization `(w, cePathDet m w (2 * m + 2) y)` has nonzero
joint probability under `logDriftCounterexampleVLC m`. -/
lemma vlcJointPMF_logDrift_ne_zero_cePathDet (m : ℕ) (w : Fin 4) (y : Fin (2 * m + 2) → Bool) :
    vlcJointPMF delayChannel delayStateKernel (logDriftCounterexampleVLC m)
      (w, cePathDet m w (2 * m + 2) y) ≠ 0 := by
  rw [vlcJointPMF_apply, vlcConditionalPathPMF_logDriftCounterexampleVLC m w (2 * m + 2) le_rfl]
  refine mul_ne_zero (by simp) ?_
  let p : Fin (2 * m + 2) → PMF Bool := fun i ↦ delayBSC (ceState m w i.1)
  have hpi : PMF.pi p y ≠ 0 := by
    rw [PMF.pi_apply, Finset.prod_ne_zero_iff]
    intro i _
    rw [delayBSC_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    split_ifs <;> linarith [delayDelta_pos, delayDelta_lt_half]
  intro h0
  apply hpi
  have hle : PMF.pi p y ≤ (PMF.pi p).map (cePathDet m w (2 * m + 2))
      (cePathDet m w (2 * m + 2) y) := by
    rw [PMF.map_apply, tsum_fintype]
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ y))
    simp
  exact le_antisymm (hle.trans_eq h0) zero_le

private lemma condMsgEntropy_eq_of_output_eq {m : ℕ} (t : ℕ)
    {ω₁ ω₂ : Fin 4 × (Fin (2 * m + 2) → Bool × Bool × Bool)}
    (hy : (fun i ↦ (ω₁.2 i).2.2) = fun i ↦ (ω₂.2 i).2.2) :
    condMsgEntropy delayChannel delayStateKernel (logDriftCounterexampleVLC m) t ω₁ =
      condMsgEntropy delayChannel delayStateKernel (logDriftCounterexampleVLC m) t ω₂ := by
  simp only [condMsgEntropy_def, takePrefix_def]
  have heq : (fun i : Fin (min t (2 * m + 2)) ↦
        (ω₁.2 ⟨i.1, Nat.lt_of_lt_of_le i.2 (min_le_right _ _)⟩).2.2) =
      fun i : Fin (min t (2 * m + 2)) ↦
        (ω₂.2 ⟨i.1, Nat.lt_of_lt_of_le i.2 (min_le_right _ _)⟩).2.2 := by
    funext i; exact congr_fun hy _
  rw [heq]

/-- `condMsgEntropy` is strictly positive everywhere on `logDriftCounterexampleVLC m` (`m ≥ 1`). -/
theorem logDriftCounterexample_condMsgEntropy_pos {m : ℕ} (_hm : 1 ≤ m) (t : ℕ)
    (ω : Fin 4 × (Fin (2 * m + 2) → Bool × Bool × Bool)) :
    0 < condMsgEntropy delayChannel delayStateKernel (logDriftCounterexampleVLC m) t ω := by
  let P := vlcJointPMF delayChannel delayStateKernel (logDriftCounterexampleVLC m)
  let yPref : Fin 4 × (Fin (2 * m + 2) → Bool × Bool × Bool) →
      Fin (min t (2 * m + 2)) → Bool :=
    fun ω' ↦ takePrefix (min t (2 * m + 2)) (min_le_right _ _) (fun i ↦ (ω'.2 i).2.2)
  rw [condMsgEntropy_def]; dsimp only
  change 0 < pmfShannonEntropyReal (condPMF P Prod.fst yPref (yPref ω))
  by_cases h0 : P.map yPref (yPref ω) = 0
  · rw [condPMF_of_eq_zero P Prod.fst yPref h0,
      (pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl]
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    exact Real.log_pos (by norm_num)
  · let yFull : Fin (2 * m + 2) → Bool := fun i ↦ (ω.2 i).2.2
    let μ := condPMF P Prod.fst yPref (yPref ω)
    have hw_pos : ∀ w : Fin 4, 0 < (μ w).toReal := fun w ↦ by
      let ωw : Fin 4 × (Fin (2 * m + 2) → Bool × Bool × Bool) :=
        (w, cePathDet m w (2 * m + 2) yFull)
      have hPw : P ωw ≠ 0 := vlcJointPMF_logDrift_ne_zero_cePathDet m w yFull
      have hyw : yPref ωw = yPref ω := funext fun i ↦ by
        simp [yPref, takePrefix_apply, ωw, yFull, cePathDet_apply]
      have hnum_ne : P.map (fun ω' ↦ (ω'.1, yPref ω')) (w, yPref ω) ≠ 0 := fun h ↦ hPw <| by
        have hle : P ωw ≤ P.map (fun ω' ↦ (ω'.1, yPref ω')) (w, yPref ω) := by
          rw [PMF.map_apply, tsum_fintype]
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ ωw))
          simp [ωw, hyw]
        exact le_antisymm (hle.trans_eq h) zero_le
      have hne_μ : μ w ≠ 0 := by
        rw [condPMF_apply_of_ne_zero P Prod.fst yPref h0 w]
        exact mul_ne_zero hnum_ne (ENNReal.inv_ne_zero.mpr ((P.map yPref).apply_ne_top _))
      exact ENNReal.toReal_pos hne_μ (μ.apply_ne_top w)
    have hsum1 : ∑ w : Fin 4, (μ w).toReal = 1 := μ.sum_toReal_eq_one
    have hlt1 : (μ 0).toReal < 1 := by
      have hle : (μ 0).toReal + (μ 1).toReal ≤ ∑ w : Fin 4, (μ w).toReal := by
        rw [← Finset.sum_pair (f := fun w : Fin 4 ↦ (μ w).toReal) (by decide : (0 : Fin 4) ≠ 1)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ ↦ ENNReal.toReal_nonneg)
      linarith [hw_pos 1]
    have ht0 : 0 < Real.negMulLog (μ 0).toReal := by
      rw [Real.negMulLog_def]; dsimp only; rw [neg_mul, ← mul_neg]
      exact mul_pos (hw_pos 0) (neg_pos.mpr (Real.log_neg (hw_pos 0) hlt1))
    rw [pmfShannonEntropyReal_def]
    exact Finset.sum_pos' (fun w _ ↦ Real.negMulLog_nonneg (hw_pos w).le
      ((ENNReal.toReal_mono ENNReal.one_ne_top (μ.coe_le_one w)).trans_eq ENNReal.toReal_one))
      ⟨0, Finset.mem_univ 0, ht0⟩

/-- On `yPrev₀ = false^{2m+1}` (`m ≥ 1`), both `H_{2m+1}` and `H_{2m+2}` are positive and
`H_{2m+2} ω ≤ 10000 * H_{2m+1} ω`. -/
theorem logDriftCounterexample_condMsgEntropy_curr_le {m : ℕ} (hm : 1 ≤ m)
    (ω : Fin 4 × (Fin (2 * m + 2) → Bool × Bool × Bool))
    (_hω : takePrefix (2 * m + 1) (Nat.le_succ _) (fun i ↦ (ω.2 i).2.2) = fun _ ↦ false) :
    0 < condMsgEntropy delayChannel delayStateKernel (logDriftCounterexampleVLC m)
        (2 * m + 1) ω ∧
      0 < condMsgEntropy delayChannel delayStateKernel (logDriftCounterexampleVLC m)
        (2 * m + 2) ω ∧
      condMsgEntropy delayChannel delayStateKernel (logDriftCounterexampleVLC m) (2 * m + 2) ω ≤
        10000 * condMsgEntropy delayChannel delayStateKernel (logDriftCounterexampleVLC m)
          (2 * m + 1) ω := by
  have h1 : 0 < condMsgEntropy delayChannel delayStateKernel (logDriftCounterexampleVLC m)
      (2 * m + 1) ω := logDriftCounterexample_condMsgEntropy_pos hm (2 * m + 1) ω
  have h2 : 0 < condMsgEntropy delayChannel delayStateKernel (logDriftCounterexampleVLC m)
      (2 * m + 2) ω := logDriftCounterexample_condMsgEntropy_pos hm (2 * m + 2) ω
  refine ⟨h1, h2, ?_⟩
  let yFull : Fin (2 * m + 2) → Bool := fun i ↦ (ω.2 i).2.2
  let ω₀ : Fin 4 × (Fin (2 * m + 2) → Bool × Bool × Bool) := (0, cePathDet m 0 (2 * m + 2) yFull)
  have hy_eq : (fun i ↦ (ω₀.2 i).2.2) = fun i ↦ (ω.2 i).2.2 :=
    funext fun i ↦ by simp [ω₀, cePathDet_apply, yFull]
  have hstep := abs_log_condMsgEntropy_sub_le delayChannel delayChannel_pos delayStateKernel
    (logDriftCounterexampleVLC m) (by omega : 1 ≤ 2 * m + 2) le_rfl
    (vlcJointPMF_logDrift_ne_zero_cePathDet m 0 yFull)
  rw [show (2 * m + 2) - 1 = 2 * m + 1 by omega,
    condMsgEntropy_eq_of_output_eq (2 * m + 2) hy_eq,
    condMsgEntropy_eq_of_output_eq (2 * m + 1) hy_eq] at hstep
  have hlog_le : Real.log (condMsgEntropy delayChannel delayStateKernel
        (logDriftCounterexampleVLC m) (2 * m + 2) ω /
      condMsgEntropy delayChannel delayStateKernel
        (logDriftCounterexampleVLC m) (2 * m + 1) ω) ≤ Real.log 10000 := by
    rw [Real.log_div h2.ne' h1.ne']
    exact (le_abs_self _).trans (hstep.trans channelLogRatioMax_delayChannel_le)
  have hdiv_le : condMsgEntropy delayChannel delayStateKernel
        (logDriftCounterexampleVLC m) (2 * m + 2) ω /
      condMsgEntropy delayChannel delayStateKernel
        (logDriftCounterexampleVLC m) (2 * m + 1) ω ≤ 10000 :=
    (Real.log_le_log_iff (div_pos h2 h1) (by norm_num)).mp hlog_le
  exact (div_le_iff₀ h1).mp hdiv_le

/-- For every `ε > 0`, there exists `m ≥ 1` such that BOTH `H_{2m+1} ω < ε` AND
`H_{2m+2} ω < ε` hold simultaneously for all `ω` with output prefix `false^{2m+1}`. -/
theorem logDriftCounterexample_exists_small_entropy {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, 1 ≤ m ∧
      ∀ ω : Fin 4 × (Fin (2 * m + 2) → Bool × Bool × Bool),
        takePrefix (2 * m + 1) (Nat.le_succ _) (fun i ↦ (ω.2 i).2.2) = (fun _ ↦ false) →
        condMsgEntropy delayChannel delayStateKernel (logDriftCounterexampleVLC m)
            (2 * m + 1) ω < ε ∧
          condMsgEntropy delayChannel delayStateKernel (logDriftCounterexampleVLC m)
            (2 * m + 2) ω < ε := by
  have hpow : Filter.Tendsto (fun m : ℕ ↦ ceRatio ^ m) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one ceRatio_pos.le (by rw [ceRatio_eq]; norm_num)
  have hcont : ContinuousAt (fun t : ℝ ↦ 2 * Real.binEntropy (t / (1 + t))) 0 := by
    have hdiv : ContinuousAt (fun t : ℝ ↦ t / (1 + t)) 0 :=
      continuousAt_id.div (continuousAt_const.add continuousAt_id) (by norm_num)
    exact continuousAt_const.mul (Real.binEntropy_continuous.continuousAt.comp hdiv)
  have hfun : (fun m : ℕ ↦ 2 * ratioEnt (ceRatio ^ m)) =
      (fun t : ℝ ↦ 2 * Real.binEntropy (t / (1 + t))) ∘ fun m : ℕ ↦ ceRatio ^ m :=
    funext fun m ↦ by simp [ratioEnt_def]
  have htend : Filter.Tendsto (fun m : ℕ ↦ 2 * ratioEnt (ceRatio ^ m)) Filter.atTop (nhds 0) := by
    have h0 : (2 * Real.binEntropy ((0 : ℝ) / (1 + 0))) = 0 := by simp
    rw [hfun, ← h0]
    exact hcont.tendsto.comp hpow
  obtain ⟨m, hm_lt, hm1⟩ :=
    ((htend.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 10000))).and
      (Filter.eventually_ge_atTop 1)).exists
  refine ⟨m, hm1, fun ω hω ↦ ?_⟩
  have hprev : condMsgEntropy delayChannel delayStateKernel (logDriftCounterexampleVLC m)
      (2 * m + 1) ω < ε / 10000 := by
    rw [logDriftCounterexample_condMsgEntropy_prev hm1 ω hω]; exact hm_lt
  have hcurr := (logDriftCounterexample_condMsgEntropy_curr_le hm1 ω hω).2.2
  exact ⟨hprev.trans_le (by linarith), lt_of_le_of_lt hcurr (by linarith)⟩

end MAPAndEntropyBounds

/-! ### Explicit log bounds and negative conditional expected log-drift -/

section NegativeLogDrift

private lemma nine_lt_log_10000 : 9 < Real.log 10000 := by
  rw [show (10000 : ℝ) = 10 ^ (4 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat, Real.log_ten_eq]
  linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]

/-- `Real.log 10000 < 10`. -/
lemma log_10000_lt_ten : Real.log 10000 < 10 := by
  rw [show (10000 : ℝ) = 10 ^ (4 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat, Real.log_ten_eq]
  linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]

/-- `Real.log (1001 / 2000) < -1 / 2`. -/
lemma log_1001_div_2000_lt : Real.log (1001 / 2000) < -1 / 2 := by
  let e := Real.exp (1 / 2)
  have he_sq : e ^ 2 < (2000 / 1001 : ℝ) ^ 2 := by
    have hsq : e ^ 2 = Real.exp 1 := by
      dsimp only [e]; rw [sq, ← Real.exp_add, add_halves]
    rw [hsq]
    exact Real.exp_one_lt_three.trans (by norm_num)
  have he_lt : e < 2000 / 1001 := by
    have he_pos : 0 < e := Real.exp_pos _
    nlinarith
  have hinv : (1001 / 2000 : ℝ) < Real.exp (-(1 / 2)) := by
    rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    simpa [e] using he_lt
  have hlog := Real.log_lt_log (by norm_num) hinv
  rw [Real.log_exp] at hlog
  linarith

private lemma ratioEnt_eq {x : ℝ} (hx : 0 < x) :
    ratioEnt x = (x / (1 + x)) * Real.log ((1 + x) / x) + (1 / (1 + x)) * Real.log (1 + x) := by
  rw [ratioEnt_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    show 1 - x / (1 + x) = 1 / (1 + x) by field_simp; ring,
    Real.negMulLog_def]
  dsimp only
  rw [Real.log_div hx.ne' (by linarith), Real.log_div (by linarith) hx.ne',
    one_div, Real.log_inv]
  ring

/-- Rapid contraction `ratioEnt (ceRatio ^ (m + 1)) ≤ (1 / 1000) * ratioEnt (ceRatio ^ m)` for
all `m ≥ 1`. -/
lemma ratioEnt_step_le {m : ℕ} (hm : 1 ≤ m) :
    ratioEnt (ceRatio ^ (m + 1)) ≤ (1 / 1000) * ratioEnt (ceRatio ^ m) := by
  let t : ℝ := ceRatio ^ m
  let u : ℝ := ceRatio * t
  have ht_pos : 0 < t := pow_pos ceRatio_pos m
  have ht_le : t ≤ 1 / 10000 := by
    dsimp only [t]; rw [ceRatio_eq]
    calc ((1 / 10000 : ℝ) ^ m) ≤ (1 / 10000 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
      _ = 1 / 10000 := pow_one _
  have hu_pos : 0 < u := mul_pos ceRatio_pos ht_pos
  have hu_le : u ≤ 1 := by
    have hq : ceRatio ≤ 1 := by rw [ceRatio_eq]; norm_num
    nlinarith
  have hL_ge : 9 < Real.log (1 / t) := by
    have h10000 : (10000 : ℝ) ≤ 1 / t := (le_div_iff₀ ht_pos).mpr (by linarith)
    exact nine_lt_log_10000.trans_le (Real.log_le_log (by norm_num) h10000)
  have hu_eq : u = (1 / 10000) * t := by dsimp only [u]; rw [ceRatio_eq]
  have hub_u : ratioEnt u ≤ u * (2 + Real.log (1 / u)) := by
    rw [ratioEnt_eq hu_pos]
    have hlog1 : Real.log (1 + u) ≤ u := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + u)]
    have hlog1_nn : 0 ≤ Real.log (1 + u) := Real.log_nonneg (by linarith)
    have hlog_div : Real.log ((1 + u) / u) = Real.log (1 + u) + Real.log (1 / u) := by
      rw [Real.log_div (by linarith) hu_pos.ne', one_div, Real.log_inv]; ring
    have hdiv_le : u / (1 + u) ≤ u := div_le_self hu_pos.le (by linarith)
    have h1div_le : 1 / (1 + u) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
    have hlog_u_pos : 0 ≤ Real.log (1 / u) :=
      Real.log_nonneg ((one_le_div hu_pos).mpr hu_le)
    have hterm1 : (u / (1 + u)) * Real.log ((1 + u) / u) ≤ u * (u + Real.log (1 / u)) := by
      rw [hlog_div]
      exact mul_le_mul hdiv_le (by linarith) (add_nonneg hlog1_nn hlog_u_pos) hu_pos.le
    have hterm2 : (1 / (1 + u)) * Real.log (1 + u) ≤ 1 * u :=
      mul_le_mul h1div_le hlog1 hlog1_nn zero_le_one
    nlinarith
  have hub_log : Real.log (1 / u) ≤ 10 + Real.log (1 / t) := by
    rw [show 1 / u = 10000 * (1 / t) by rw [hu_eq]; field_simp,
      Real.log_mul (by norm_num) (one_div_pos.mpr ht_pos).ne']
    linarith [log_10000_lt_ten]
  have hlb_t : (10000 / 10001 : ℝ) * t * Real.log (1 / t) ≤ ratioEnt t := by
    rw [ratioEnt_eq ht_pos]
    have hterm2_nn : 0 ≤ (1 / (1 + t)) * Real.log (1 + t) :=
      mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
    have hlog_t : Real.log (1 / t) ≤ Real.log ((1 + t) / t) :=
      Real.log_le_log (one_div_pos.mpr ht_pos) (div_le_div_of_nonneg_right (by linarith) ht_pos.le)
    have hfrac_t : (10000 / 10001 : ℝ) * t ≤ t / (1 + t) := by
      rw [le_div_iff₀ (by linarith : 0 < 1 + t)]; nlinarith
    have hL_nn : 0 ≤ Real.log (1 / t) := by linarith
    calc (10000 / 10001 : ℝ) * t * Real.log (1 / t)
        ≤ (t / (1 + t)) * Real.log ((1 + t) / t) :=
          mul_le_mul hfrac_t hlog_t hL_nn (by positivity)
      _ ≤ (t / (1 + t)) * Real.log ((1 + t) / t) + (1 / (1 + t)) * Real.log (1 + t) :=
          le_add_of_nonneg_right hterm2_nn
  have hmain : ratioEnt u ≤ (1 / 10000) * t * (12 + Real.log (1 / t)) := by
    calc ratioEnt u ≤ u * (2 + Real.log (1 / u)) := hub_u
      _ ≤ u * (12 + Real.log (1 / t)) := mul_le_mul_of_nonneg_left (by linarith) hu_pos.le
      _ = (1 / 10000) * t * (12 + Real.log (1 / t)) := by rw [hu_eq]
  have hcomp : (1 / 10000 : ℝ) * t * (12 + Real.log (1 / t)) ≤
      (1 / 1000 : ℝ) * ((10000 / 10001 : ℝ) * t * Real.log (1 / t)) := by
    nlinarith
  change ratioEnt (ceRatio ^ (m + 1)) ≤ (1 / 1000) * ratioEnt t
  rw [pow_succ']
  exact hmain.trans (hcomp.trans (by linarith))

private lemma logDrift_step_bounds {m : ℕ} (hm : 1 ≤ m)
    (ω : Fin 4 × (Fin (2 * m + 2) → Bool × Bool × Bool))
    (hω : takePrefix (2 * m + 1) (Nat.le_succ _) (fun i ↦ (ω.2 i).2.2) = fun _ ↦ false) :
    ((ω.2 ⟨2 * m + 1, Nat.lt_succ_self _⟩).2.2 = false →
      Real.log (condMsgEntropy delayChannel delayStateKernel (logDriftCounterexampleVLC m)
        (2 * m + 2) ω) -
      Real.log (condMsgEntropy delayChannel delayStateKernel (logDriftCounterexampleVLC m)
        (2 * m + 1) ω) < -1 / 2) ∧
    Real.log (condMsgEntropy delayChannel delayStateKernel (logDriftCounterexampleVLC m)
        (2 * m + 2) ω) -
      Real.log (condMsgEntropy delayChannel delayStateKernel (logDriftCounterexampleVLC m)
        (2 * m + 1) ω) < 10 := by
  have hbounds := logDriftCounterexample_condMsgEntropy_curr_le hm ω hω
  have h1 := hbounds.1
  have h2 := hbounds.2.1
  have hup : Real.log (condMsgEntropy delayChannel delayStateKernel (logDriftCounterexampleVLC m)
        (2 * m + 2) ω) -
      Real.log (condMsgEntropy delayChannel delayStateKernel (logDriftCounterexampleVLC m)
        (2 * m + 1) ω) < 10 := by
    rw [← Real.log_div h2.ne' h1.ne']
    exact (Real.log_le_log (div_pos h2 h1) ((div_le_iff₀ h1).mpr hbounds.2.2)).trans_lt
      log_10000_lt_ten
  refine ⟨fun hyF ↦ ?_, hup⟩
  have hprev := logDriftCounterexample_condMsgEntropy_prev hm ω hω
  have hcurr := logDriftCounterexample_condMsgEntropy_curr_eq hm ω hω
  simp only [hyF, ↓reduceIte] at hcurr
  have hle_ratio : condMsgEntropy delayChannel delayStateKernel (logDriftCounterexampleVLC m)
        (2 * m + 2) ω ≤
      (1001 / 2000 : ℝ) *
        condMsgEntropy delayChannel delayStateKernel (logDriftCounterexampleVLC m)
          (2 * m + 1) ω := by
    rw [hcurr, hprev]
    linarith [ratioEnt_step_le hm]
  rw [← Real.log_div h2.ne' h1.ne']
  exact (Real.log_le_log (div_pos h2 h1) ((div_le_iff₀ h1).mpr hle_ratio)).trans_lt
    log_1001_div_2000_lt

/-- On `logDriftCounterexampleVLC m` (`m ≥ 1`), the output prefix `A = {Y^{2m+1} = false^{2m+1}}`
has strictly positive probability, and at every sample point `ω ∈ A` the conditional expected
log-entropy drift given `outputFiltration 4 (2 * m + 2) (2 * m + 1)` is strictly less than
`-1 / 4`. -/
theorem logDriftCounterexample_condExp_log_drift_lt {m : ℕ} (hm : 1 ≤ m) :
    let _ : MeasurableSpace (Fin 4 × (Fin (2 * m + 2) → Bool × Bool × Bool)) := ⊤
    let P := vlcJointPMF delayChannel delayStateKernel (logDriftCounterexampleVLC m)
    let μ := P.toMeasure
    let r : Fin (2 * m + 2) := ⟨2 * m + 1, Nat.lt_succ_self _⟩
    let yPrev₀ : Fin (2 * m + 1) → Bool := fun _ ↦ false
    let A : Set (Fin 4 × (Fin (2 * m + 2) → Bool × Bool × Bool)) :=
      {ω | takePrefix r.1 r.2.le (fun i ↦ (ω.2 i).2.2) = yPrev₀}
    (0 < μ.real A ∧ μ A ≠ 0) ∧
    ∀ ω ∈ A,
      μ[fun ω' ↦
          Real.log (condMsgEntropy delayChannel delayStateKernel (logDriftCounterexampleVLC m)
            (2 * m + 2) ω') -
          Real.log (condMsgEntropy delayChannel delayStateKernel (logDriftCounterexampleVLC m)
            (2 * m + 1) ω') |
        outputFiltration 4 (2 * m + 2) (2 * m + 1)] ω < -1 / 4 := by
  let _ : MeasurableSpace (Fin 4 × (Fin (2 * m + 2) → Bool × Bool × Bool)) := ⊤
  let _ : MeasurableSingletonClass (Fin 4 × (Fin (2 * m + 2) → Bool × Bool × Bool)) :=
    ⟨fun _ ↦ trivial⟩
  let P := vlcJointPMF delayChannel delayStateKernel (logDriftCounterexampleVLC m)
  let μ := P.toMeasure
  let r : Fin (2 * m + 2) := ⟨2 * m + 1, Nat.lt_succ_self _⟩
  let yPrev₀ : Fin (2 * m + 1) → Bool := fun _ ↦ false
  let yPref : Fin 4 × (Fin (2 * m + 2) → Bool × Bool × Bool) → Fin (2 * m + 1) → Bool :=
    fun ω ↦ takePrefix r.1 r.2.le (fun i ↦ (ω.2 i).2.2)
  let yObs : Fin 4 × (Fin (2 * m + 2) → Bool × Bool × Bool) →
      Bool × (Fin (2 * m + 1) → Bool) := fun ω ↦ ((ω.2 r).2.2, yPref ω)
  let A : Set (Fin 4 × (Fin (2 * m + 2) → Bool × Bool × Bool)) := {ω | yPref ω = yPrev₀}
  let pA : ℝ := (P.map yPref yPrev₀).toReal
  have hpA_pos : 0 < pA := (logDriftCounterexample_yPrev_pos hm).1
  have hμA_real : μ.real A = pA := by
    rw [Measure.real, PMF.toMeasure_apply_fintype _ A,
      ENNReal.toReal_sum fun ω _ ↦ by
        rw [Set.indicator_apply]; split_ifs <;> [exact P.apply_ne_top ω; simp]]
    dsimp only [pA]
    rw [toReal_map_eq_sum_fiber]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases h : yPref ω = yPrev₀
    · have hmA : ω ∈ A := h
      simp [hmA, h]
    · have hmA : ω ∉ A := h
      simp [hmA, h]
  have hμA_ne : μ A ≠ 0 := by
    intro h0
    have hr := congrArg ENNReal.toReal h0
    rw [ENNReal.toReal_zero] at hr
    exact hpA_pos.ne' (hμA_real.symm.trans hr)
  let f : Fin 4 × (Fin (2 * m + 2) → Bool × Bool × Bool) → ℝ := fun ω' ↦
    Real.log (condMsgEntropy delayChannel delayStateKernel (logDriftCounterexampleVLC m)
      (2 * m + 2) ω') -
    Real.log (condMsgEntropy delayChannel delayStateKernel (logDriftCounterexampleVLC m)
      (2 * m + 1) ω')
  let g := μ[f | outputFiltration (X := Bool) (Y := Bool) (S := Bool) 4 (2 * m + 2) (2 * m + 1)]
  let yProj : Fin 4 × (Fin (2 * m + 2) → Bool × Bool × Bool) →
      Fin (min (2 * m + 1) (2 * m + 2)) → Bool :=
    fun ω ↦ takePrefix (min (2 * m + 1) (2 * m + 2)) (min_le_right _ _) (fun i ↦ (ω.2 i).2.2)
  have hmin : min (2 * m + 1) (2 * m + 2) = 2 * m + 1 := min_eq_left (Nat.le_succ _)
  let yPrev₀' : Fin (min (2 * m + 1) (2 * m + 2)) → Bool := fun _ ↦ false
  have hA_eq : A = yProj ⁻¹' {yPrev₀'} := by
    ext ω; simp only [A, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    constructor <;> intro h <;> funext i
    · have hi := congr_fun h ⟨i.1, i.2.trans_eq hmin⟩
      simp only [yPref, yPrev₀, takePrefix_apply] at hi
      simp [yProj, yPrev₀', takePrefix_apply, hi]
    · have hi := congr_fun h ⟨i.1, i.2.trans_eq hmin.symm⟩
      simp only [yProj, yPrev₀', takePrefix_apply] at hi
      simp [yPref, yPrev₀, takePrefix_apply, hi]
  have hA_meas :
      MeasurableSet[(outputFiltration (X := Bool) (Y := Bool) (S := Bool) 4 (2 * m + 2))
        (2 * m + 1)] A := by
    rw [outputFiltration_def, hA_eq]
    exact ⟨{yPrev₀'}, trivial, rfl⟩
  have hg_meas :
      Measurable[(outputFiltration (X := Bool) (Y := Bool) (S := Bool) 4 (2 * m + 2))
        (2 * m + 1)] g :=
    stronglyMeasurable_condExp.measurable
  let ω₀ : Fin 4 × (Fin (2 * m + 2) → Bool × Bool × Bool) :=
    (0, fun _ ↦ (false, false, false))
  have hω₀A : ω₀ ∈ A := funext fun _ ↦ by simp [yPref, yPrev₀, ω₀, takePrefix_apply]
  have hg_const : ∀ ω ∈ A, g ω = g ω₀ := fun ω hωA ↦ by
    have hS : MeasurableSet[(outputFiltration (X := Bool) (Y := Bool) (S := Bool) 4 (2 * m + 2))
        (2 * m + 1)] (g ⁻¹' {g ω₀}) := hg_meas (measurableSet_singleton _)
    rw [outputFiltration_def] at hS
    obtain ⟨B, -, hB⟩ := hS
    have hy_eq : yProj ω = yProj ω₀ := by
      rw [hA_eq, Set.mem_preimage, Set.mem_singleton_iff] at hωA hω₀A
      exact hωA.trans hω₀A.symm
    have h0mem : yProj ω₀ ∈ B := by
      have : ω₀ ∈ yProj ⁻¹' B := hB.symm ▸ rfl
      exact this
    have hmem : ω ∈ g ⁻¹' {g ω₀} := by
      rw [← hB]
      change yProj ω ∈ B
      rw [hy_eq]
      exact h0mem
    exact hmem
  have hint_g : ∫ ω in A, g ω ∂μ = g ω₀ * pA := by
    rw [setIntegral_congr_fun (outputFiltration_le 4 (2 * m + 2) (2 * m + 1) A hA_meas)
        fun ω hωA ↦ hg_const ω hωA,
      setIntegral_const, smul_eq_mul, mul_comm, hμA_real]
  have hint_eq : ∫ ω in A, g ω ∂μ = ∫ ω in A, f ω ∂μ :=
    setIntegral_condExp (outputFiltration_le 4 (2 * m + 2) (2 * m + 1))
      Integrable.of_finite hA_meas
  have hint_f : ∫ ω in A, f ω ∂μ ≤ (-1 / 2 + 21 * delayDelta) * pA := by
    rw [← integral_indicator (outputFiltration_le 4 (2 * m + 2) (2 * m + 1) A hA_meas),
      integral_fintype Integrable.of_finite]
    have hterm : ∀ ω, μ.real {ω} * A.indicator f ω =
        (if yPref ω = yPrev₀ ∧ (ω.2 r).2.2 = false then (P ω).toReal * f ω else 0) +
        (if yPref ω = yPrev₀ ∧ (ω.2 r).2.2 = true then (P ω).toReal * f ω else 0) := fun ω ↦ by
      rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton ω),
        Set.indicator_apply]
      by_cases hp : yPref ω = yPrev₀
      · have hA : ω ∈ A := hp
        simp only [hA, ↓reduceIte, hp, true_and]
        cases (ω.2 r).2.2 <;> simp
      · have hA : ω ∉ A := hp
        simp [hA, hp]
    have hsum_eq : (∑ ω : Fin 4 × (Fin (2 * m + 2) → Bool × Bool × Bool),
          μ.real {ω} • A.indicator f ω) =
        (∑ ω, if yPref ω = yPrev₀ ∧ (ω.2 r).2.2 = false then (P ω).toReal * f ω else 0) +
        (∑ ω, if yPref ω = yPrev₀ ∧ (ω.2 r).2.2 = true then (P ω).toReal * f ω else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ω _ ↦ by simpa only [smul_eq_mul] using hterm ω
    rw [hsum_eq]
    have hF_le : (∑ ω, if yPref ω = yPrev₀ ∧ (ω.2 r).2.2 = false then (P ω).toReal * f ω else 0) ≤
        (P.map yObs (false, yPrev₀)).toReal * (-1 / 2) := by
      rw [toReal_map_eq_sum_fiber P yObs (false, yPrev₀), Finset.sum_mul]
      refine Finset.sum_le_sum fun ω _ ↦ ?_
      by_cases h : yPref ω = yPrev₀ ∧ (ω.2 r).2.2 = false
      · have hyObs : yObs ω = (false, yPrev₀) := Prod.ext h.2 h.1
        simp only [h, and_self, ↓reduceIte, hyObs]
        exact mul_le_mul_of_nonneg_left
          ((logDrift_step_bounds hm ω h.1).1 h.2).le ENNReal.toReal_nonneg
      · have hyObs : yObs ω ≠ (false, yPrev₀) := fun heq ↦
          h ⟨congrArg Prod.snd heq, congrArg Prod.fst heq⟩
        simp [h, hyObs]
    have hT_le : (∑ ω, if yPref ω = yPrev₀ ∧ (ω.2 r).2.2 = true then (P ω).toReal * f ω else 0) ≤
        (P.map yObs (true, yPrev₀)).toReal * 10 := by
      rw [toReal_map_eq_sum_fiber P yObs (true, yPrev₀), Finset.sum_mul]
      refine Finset.sum_le_sum fun ω _ ↦ ?_
      by_cases h : yPref ω = yPrev₀ ∧ (ω.2 r).2.2 = true
      · have hyObs : yObs ω = (true, yPrev₀) := Prod.ext h.2 h.1
        simp only [h, and_self, ↓reduceIte, hyObs]
        exact mul_le_mul_of_nonneg_left
          (logDrift_step_bounds hm ω h.1).2.le ENNReal.toReal_nonneg
      · have hyObs : yObs ω ≠ (true, yPrev₀) := fun heq ↦
          h ⟨congrArg Prod.snd heq, congrArg Prod.fst heq⟩
        simp [h, hyObs]
    have hprobs := logDriftCounterexample_yLast_probs hm
    have hpF : (1 - 2 * delayDelta) * pA ≤ (P.map yObs (false, yPrev₀)).toReal := hprobs.2.2.2.2
    have hpT : (P.map yObs (true, yPrev₀)).toReal ≤ 2 * delayDelta * pA := hprobs.2.2.2.1
    nlinarith [hF_le, hT_le, hpF, hpT]
  have hg₀_lt : g ω₀ < -1 / 4 := by
    have hle : g ω₀ * pA ≤ (-1 / 2 + 21 * delayDelta) * pA := hint_g ▸ hint_eq ▸ hint_f
    have h1 : g ω₀ ≤ -1 / 2 + 21 * delayDelta := (mul_le_mul_iff_left₀ hpA_pos).mp hle
    have h2 : -1 / 2 + 21 * delayDelta < -1 / 4 := by rw [delayDelta_def]; norm_num
    exact h1.trans_lt h2
  refine ⟨⟨hμA_real.symm ▸ hpA_pos, hμA_ne⟩, fun ω hω ↦ ?_⟩
  change g ω < -1 / 4
  rwa [hg_const ω hω]

end NegativeLogDrift

end Papers.arxiv_2202_09933

end
