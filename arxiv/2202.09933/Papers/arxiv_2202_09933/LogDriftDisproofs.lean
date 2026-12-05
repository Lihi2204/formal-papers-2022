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

public import Papers.arxiv_2202_09933.LogDriftEntropyBounds

/-!
# Refutations of KL-Radius and Log-Drift Lemmas (`arXiv:2202.09933v1`)

Formalizes standard-Lean-axiom refutations of `lem:Kl Q_w and Q bar` (`proof_lem_logdrift.tex:
163-169`) and `lem: log drift` (`main_arxiv.tex:293-304`) using the 4-message counterexample family
`logDriftCounterexampleVLC m` ($m \ge 1$) on `(delayChannel, delayStateKernel)`:

- `binEntropyLowerInv`: lower-half inverse $h_b^{-1}$ of `Real.binEntropy` on `[0, 1 / 2]`, with
  `binEntropy_binEntropyLowerInv` and `tendsto_binEntropyLowerInv_zero`.
- `logDriftCounterexample_kl_gap`, `disproof_lem_kl_qw_qbar`, `disproof_lem_kl_qw_qbar_bigO`:
  refutations of the KL-radius bound `max_w D_KL(Q_{w*} || Q_w) ≤ condKLMaxStep + err ε` under
  simultaneous vanishing $H_{r-1} < \epsilon$ and $H_r < \epsilon$ and `errorProb < 1 / 2`.
- `logDriftCounterexample_drift_gap`, `disproof_lem_log_drift`, `disproof_lem_log_drift_bigO`:
  refutations of the logarithmic entropy drift bound `E[log H_r - log H_{r-1} | ℱ_{r-1}] ≥ᵐ -D_r
  + err ε` (and `- C * h_b^{-1}(ε)`).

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

/-! ### Lower-half inverse of binary entropy $h_b^{-1}$ -/

section LowerHalfBinaryEntropy

/-- Lower-half inverse
$h_b^{-1}(\varepsilon) = \sup \{p \in [0, 1 / 2] \mid h_b(p) \le \varepsilon\}$ of
`Real.binEntropy`. -/
def binEntropyLowerInv (ε : ℝ) : ℝ :=
  sSup {p : ℝ | p ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ Real.binEntropy p ≤ ε}

/-- Definitional unfolding of `binEntropyLowerInv`. -/
lemma binEntropyLowerInv_def (ε : ℝ) :
    binEntropyLowerInv ε =
      sSup {p : ℝ | p ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ Real.binEntropy p ≤ ε} := by rfl

/-- `0 ≤ binEntropyLowerInv ε` whenever `0 ≤ ε`. -/
lemma binEntropyLowerInv_nonneg {ε : ℝ} (hε : 0 ≤ ε) : 0 ≤ binEntropyLowerInv ε := by
  rw [binEntropyLowerInv_def]
  exact le_csSup ⟨1 / 2, fun _ hp ↦ hp.1.2⟩ ⟨⟨le_rfl, by norm_num⟩, by simpa⟩

/-- `binEntropyLowerInv ε ≤ 1 / 2` for all `ε : ℝ`. -/
lemma binEntropyLowerInv_le_half (ε : ℝ) : binEntropyLowerInv ε ≤ 1 / 2 := by
  rw [binEntropyLowerInv_def]
  by_cases h : {p : ℝ | p ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ Real.binEntropy p ≤ ε}.Nonempty
  · exact csSup_le h fun _ hp ↦ hp.1.2
  · rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sSup_empty]; norm_num

/-- `binEntropyLowerInv` is monotone on `ℝ`. -/
lemma binEntropyLowerInv_mono : Monotone binEntropyLowerInv := by
  intro ε₁ ε₂ hε
  rw [binEntropyLowerInv_def, binEntropyLowerInv_def]
  by_cases h1 : {p : ℝ | p ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ Real.binEntropy p ≤ ε₁}.Nonempty
  · exact csSup_le_csSup ⟨1 / 2, fun _ hp ↦ hp.1.2⟩ h1 fun _ hp ↦ ⟨hp.1, hp.2.trans hε⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp h1, Real.sSup_empty]
    by_cases h2 : {p : ℝ | p ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ Real.binEntropy p ≤ ε₂}.Nonempty
    · obtain ⟨p, hp⟩ := h2
      exact hp.1.1.trans (le_csSup ⟨1 / 2, fun _ hq ↦ hq.1.2⟩ hp)
    · rw [Set.not_nonempty_iff_eq_empty.mp h2, Real.sSup_empty]

/-- Left inverse identity `binEntropyLowerInv (Real.binEntropy p) = p` on `[0, 1 / 2]`. -/
lemma binEntropyLowerInv_binEntropy {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    binEntropyLowerInv (Real.binEntropy p) = p := by
  rw [binEntropyLowerInv_def]
  have hp_mem :
      p ∈ {q : ℝ | q ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ Real.binEntropy q ≤ Real.binEntropy p} :=
    ⟨⟨hp0, hp1⟩, le_rfl⟩
  refine le_antisymm (csSup_le ⟨p, hp_mem⟩ fun q hq ↦ ?_)
    (le_csSup ⟨1 / 2, fun _ hq ↦ hq.1.2⟩ hp_mem)
  by_contra hgt
  have hlt : p < q := lt_of_not_ge hgt
  have hIcc : Set.Icc (0 : ℝ) (1 / 2) = Set.Icc (0 : ℝ) 2⁻¹ := by norm_num
  have hp' : p ∈ Set.Icc (0 : ℝ) 2⁻¹ := hIcc ▸ ⟨hp0, hp1⟩
  have hq' : q ∈ Set.Icc (0 : ℝ) 2⁻¹ := hIcc ▸ hq.1
  exact absurd (Real.binEntropy_strictMonoOn hp' hq' hlt) (not_lt_of_ge hq.2)

/-- Right inverse identity `Real.binEntropy (binEntropyLowerInv ε) = ε` for `0 ≤ ε ≤ Real.log 2`. -/
theorem binEntropy_binEntropyLowerInv {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ Real.log 2) :
    Real.binEntropy (binEntropyLowerInv ε) = ε := by
  have hivt := intermediate_value_Icc (show (0 : ℝ) ≤ 2⁻¹ by norm_num)
    Real.binEntropy_continuous.continuousOn
  have hmem : ε ∈ Set.Icc (Real.binEntropy 0) (Real.binEntropy 2⁻¹) := by
    rw [Real.binEntropy_zero, Real.binEntropy_two_inv]; exact ⟨hε0, hε1⟩
  obtain ⟨p, hp, hpe⟩ := hivt hmem
  rw [← hpe, binEntropyLowerInv_binEntropy hp.1 (hp.2.trans (by norm_num))]

/-- `0 < binEntropyLowerInv ε` whenever `0 < ε`. -/
lemma binEntropyLowerInv_pos {ε : ℝ} (hε : 0 < ε) : 0 < binEntropyLowerInv ε := by
  by_cases hle : ε ≤ Real.log 2
  · refine lt_of_le_of_ne (binEntropyLowerInv_nonneg hε.le) fun h0 ↦ ?_
    have he := binEntropy_binEntropyLowerInv hε.le hle
    rw [← h0, Real.binEntropy_zero] at he
    exact hε.ne he
  · have hhalf : (1 / 2 : ℝ) ≤ binEntropyLowerInv ε := by
      rw [binEntropyLowerInv_def]
      refine le_csSup ⟨1 / 2, fun _ hp ↦ hp.1.2⟩ ⟨⟨by norm_num, le_rfl⟩, ?_⟩
      rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.binEntropy_two_inv]
      exact (lt_of_not_ge hle).le
    linarith

/-- `binEntropyLowerInv ε → 0` as `ε → 0⁺`. -/
theorem tendsto_binEntropyLowerInv_zero :
    Filter.Tendsto binEntropyLowerInv (nhdsWithin 0 (Set.Ici 0)) (nhds 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro δ hδ
  let p : ℝ := min (δ / 2) (1 / 2)
  have hp0 : 0 < p := lt_min (half_pos hδ) (by norm_num)
  have hp1 : p < 1 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨Real.binEntropy p, Real.binEntropy_pos hp0 hp1, fun {ε} hε hdist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hdist ⊢
  have hε0 : 0 ≤ ε := hε
  have hε_lt : ε < Real.binEntropy p := (le_abs_self ε).trans_lt hdist
  have hle : binEntropyLowerInv ε ≤ p := by
    calc binEntropyLowerInv ε
        ≤ binEntropyLowerInv (Real.binEntropy p) := binEntropyLowerInv_mono hε_lt.le
      _ = p := binEntropyLowerInv_binEntropy hp0.le (min_le_right _ _)
  rw [abs_of_nonneg (binEntropyLowerInv_nonneg hε0)]
  exact hle.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ))

end LowerHalfBinaryEntropy

/-! ### Public refutations of `lem:Kl Q_w and Q bar` and `lem: log drift` -/

section KLAndDriftDisproofs

/-- Explicit gap witness for `lem:Kl Q_w and Q bar` (`proof_lem_logdrift.tex:163-169`): for
any `ε > 0`, there exists `m ≥ 1` such that `logDriftCounterexampleVLC m` has `errorProb < 1 / 2`,
both $H_{2m+1} < \epsilon$ and $H_{2m+2} < \epsilon$ on the positive-probability prefix
`false^{2m+1}`, `condKLMaxStep = 0`, and positive message-channel KL separation
`(1 - 2 * delayDelta) * Real.log ((1 - delayDelta) / delayDelta) > 0`. -/
theorem logDriftCounterexample_kl_gap {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, 1 ≤ m ∧
      let vlc := logDriftCounterexampleVLC m
      let P := vlcJointPMF delayChannel delayStateKernel vlc
      let r : Fin (2 * m + 2) := ⟨2 * m + 1, Nat.lt_succ_self _⟩
      let yPrev₀ : Fin (2 * m + 1) → Bool := fun _ ↦ false
      P.map (fun ω ↦ takePrefix r.1 r.2.le (fun i ↦ (ω.2 i).2.2)) yPrev₀ ≠ 0 ∧
      vlc.errorProb delayChannel delayStateKernel < 1 / 2 ∧
      IsMAPMsg delayChannel delayStateKernel vlc r yPrev₀ 0 ∧
      IsMAPSymbol (P.map Prod.snd) r yPrev₀ false ∧
      vlc.encoder r 0 yPrev₀ = false ∧
      (∀ ω, takePrefix r.1 r.2.le (fun i ↦ (ω.2 i).2.2) = yPrev₀ →
        condMsgEntropy delayChannel delayStateKernel vlc (2 * m + 1) ω < ε ∧
          condMsgEntropy delayChannel delayStateKernel vlc (2 * m + 2) ω < ε) ∧
      (∀ xStar : Bool, condKLMaxStep (P.map Prod.snd) r yPrev₀ xStar = 0) ∧
      ∃ w : Fin 4,
        discreteKLDiv
          (fun y ↦ (condMsgChannel delayChannel delayStateKernel vlc r yPrev₀ 0 y).toReal)
          (fun y ↦ (condMsgChannel delayChannel delayStateKernel vlc r yPrev₀ w y).toReal) =
          (1 - 2 * delayDelta) * Real.log ((1 - delayDelta) / delayDelta) ∧
        0 < (1 - 2 * delayDelta) * Real.log ((1 - delayDelta) / delayDelta) := by
  obtain ⟨m, hm1, hsmall⟩ := logDriftCounterexample_exists_small_entropy hε
  obtain ⟨w, hw⟩ := logDriftCounterexample_msgChannelKL_eq hm1 0
  have hmsg1_zero : msgBit1 (0 : Fin 4) = false := by
    by_contra h
    have ht : msgBit1 (0 : Fin 4) = true := Bool.eq_true_of_not_eq_false h
    have hw0 := logDriftCounterexample_wStar_zero hm1 (bitsToFin4 false false)
    dsimp only at hw0
    rw [vlcJointPMF_logDrift_prev_zero_toReal hm1 (bitsToFin4 false false),
      vlcJointPMF_logDrift_prev_zero_toReal hm1 0,
      msgBit1_bitsToFin4, msgBit2_bitsToFin4, ht] at hw0
    simp only [Bool.false_eq_true, ↓reduceIte, mul_one] at hw0
    have h1d : 0 < 1 - delayDelta := by linarith [delayDelta_lt_half]
    have hc : 0 < (1 / 4 : ℝ) * (1 - delayDelta) ^ (2 * m + 1) := by positivity
    have hqm_lt : ceRatio ^ m < 1 :=
      pow_lt_one₀ ceRatio_pos.le (by rw [ceRatio_eq]; norm_num) (by omega)
    have hb2 : (if msgBit2 (0 : Fin 4) then ceRatio ^ m else 1) ≤ (1 : ℝ) := by
      cases msgBit2 (0 : Fin 4) <;> simp [hqm_lt.le]
    have hmul : ceRatio ^ m * (if msgBit2 (0 : Fin 4) then ceRatio ^ m else 1) < 1 := by
      have : ceRatio ^ m * (if msgBit2 (0 : Fin 4) then ceRatio ^ m else 1) ≤ ceRatio ^ m * 1 :=
        mul_le_mul_of_nonneg_left hb2 (pow_nonneg ceRatio_pos.le m)
      linarith
    have hlt := mul_lt_of_lt_one_right hc hmul
    rw [← mul_assoc] at hlt
    exact absurd hw0 (not_le_of_gt hlt)
  have henc : (logDriftCounterexampleVLC m).encoder ⟨2 * m + 1, Nat.lt_succ_self _⟩ 0
      (fun _ ↦ false) = false := by
    simp [logDriftCounterexampleVLC_encoder, ceInput_def,
      show ¬ 2 * m + 1 < m by omega, show ¬ 2 * m + 1 ≤ 2 * m by omega, hmsg1_zero]
  refine ⟨m, hm1, (logDriftCounterexample_yPrev_pos hm1).2,
    (logDriftCounterexampleVLC_errorProb_lt_half hm1).2,
    logDriftCounterexample_wStar_zero_isMAPMsg hm1,
    logDriftCounterexample_isMAPSymbol_false hm1, henc, hsmall,
    fun xStar ↦ logDriftCounterexample_condKLMaxStep_eq_zero hm1 xStar,
    w, hw, logDriftCounterexample_msgChannelKL_pos⟩

/-- **Refutation of `lem:Kl Q_w and Q bar`** (`proof_lem_logdrift.tex:163-169`): for any error
function `err : ℝ → ℝ` with `err ε → 0` as `ε → 0⁺` (even depending on `(Q, stateKernel)`) and
any `ε₀ > 0`, it is false that `max_w D_KL(Q_{w*} || Q_w) ≤ condKLMaxStep + err ε` whenever
$H_{r-1} < \epsilon$ and $H_r < \epsilon$ hold on a positive-probability prefix `yPrev` for
`(M, N)`-VLCs with `errorProb < 1 / 2`. -/
theorem disproof_lem_kl_qw_qbar :
    ¬ (∀ (X Y S : Type) [Fintype X] [Fintype Y] [Fintype S]
      [Nonempty X] [Nonempty Y] [Nonempty S]
      (Q : S → DiscreteChannel X Y) (stateKernel : StateKernel X S),
      (∀ s x y, 0 < Q s x y) →
      ∃ (err : ℝ → ℝ) (ε₀ : ℝ), 0 < ε₀ ∧
        Filter.Tendsto err (nhdsWithin 0 (Set.Ici 0)) (nhds 0) ∧
        ∀ {M N : ℕ} [NeZero M] (vlc : VLC X Y M N)
          (ε : ℝ) (r : Fin N) (yPrev : Fin r.1 → Y) (wStar : Fin M),
          2 ≤ M → 2 ≤ N → 1 ≤ r.1 → vlc.errorProb Q stateKernel < 1 / 2 →
          0 < ε → ε < ε₀ →
          (vlcJointPMF Q stateKernel vlc).map
            (fun ω ↦ takePrefix r.1 r.2.le (fun i ↦ (ω.2 i).2.2)) yPrev ≠ 0 →
          IsMAPMsg Q stateKernel vlc r yPrev wStar →
          IsMAPSymbol ((vlcJointPMF Q stateKernel vlc).map Prod.snd) r yPrev
            (vlc.encoder r wStar yPrev) →
          (∀ ω, takePrefix r.1 r.2.le (fun i ↦ (ω.2 i).2.2) = yPrev →
            condMsgEntropy Q stateKernel vlc r.1 ω < ε ∧
              condMsgEntropy Q stateKernel vlc (r.1 + 1) ω < ε) →
          ∀ w : Fin M,
            discreteKLDiv
              (fun y ↦ (condMsgChannel Q stateKernel vlc r yPrev wStar y).toReal)
              (fun y ↦ (condMsgChannel Q stateKernel vlc r yPrev w y).toReal) ≤
              condKLMaxStep ((vlcJointPMF Q stateKernel vlc).map Prod.snd) r yPrev
                (vlc.encoder r wStar yPrev) + err ε) := by
  intro h
  obtain ⟨err, ε₀, hε₀, htend, hbound⟩ := h Bool Bool Bool delayChannel delayStateKernel
    delayChannel_pos
  let c₀ : ℝ := (1 - 2 * delayDelta) * Real.log ((1 - delayDelta) / delayDelta)
  have hc₀_pos : 0 < c₀ := logDriftCounterexample_msgChannelKL_pos
  rw [Metric.tendsto_nhdsWithin_nhds] at htend
  obtain ⟨δ, hδ, hdist⟩ := htend c₀ hc₀_pos
  let ε : ℝ := min (δ / 2) (ε₀ / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hδ) (half_pos hε₀)
  have hε_lt : ε < ε₀ := (min_le_right _ _).trans_lt (half_lt_self hε₀)
  have herr_lt : err ε < c₀ := by
    have hdist_ε : dist ε 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hd : dist (err ε) 0 < c₀ := hdist hε_pos.le hdist_ε
    rw [Real.dist_eq, sub_zero] at hd
    exact (le_abs_self (err ε)).trans_lt hd
  obtain ⟨m, hm1, hne, herrProb, hwStar, hxStar, henc, hsmall, hKL0, w, hw, _⟩ :=
    logDriftCounterexample_kl_gap hε_pos
  have hle := hbound (logDriftCounterexampleVLC m) ε ⟨2 * m + 1, Nat.lt_succ_self _⟩
    (fun _ ↦ false) 0 (by decide) (by omega) (by dsimp only; omega) herrProb hε_pos hε_lt
    hne hwStar (by rw [henc]; exact hxStar) hsmall w
  rw [hw, hKL0 _, zero_add] at hle
  linarith

/-- **Big-O refutation of `lem:Kl Q_w and Q bar`** (`proof_lem_logdrift.tex:163-169`): refutes
the bound with explicit `C * binEntropyLowerInv ε` error for every constant `C : ℝ` and
`ε₀ > 0`. -/
theorem disproof_lem_kl_qw_qbar_bigO :
    ¬ (∀ (X Y S : Type) [Fintype X] [Fintype Y] [Fintype S]
      [Nonempty X] [Nonempty Y] [Nonempty S]
      (Q : S → DiscreteChannel X Y) (stateKernel : StateKernel X S),
      (∀ s x y, 0 < Q s x y) →
      ∃ (C ε₀ : ℝ), 0 < ε₀ ∧
        ∀ {M N : ℕ} [NeZero M] (vlc : VLC X Y M N)
          (ε : ℝ) (r : Fin N) (yPrev : Fin r.1 → Y) (wStar : Fin M),
          2 ≤ M → 2 ≤ N → 1 ≤ r.1 → vlc.errorProb Q stateKernel < 1 / 2 →
          0 < ε → ε < ε₀ →
          (vlcJointPMF Q stateKernel vlc).map
            (fun ω ↦ takePrefix r.1 r.2.le (fun i ↦ (ω.2 i).2.2)) yPrev ≠ 0 →
          IsMAPMsg Q stateKernel vlc r yPrev wStar →
          IsMAPSymbol ((vlcJointPMF Q stateKernel vlc).map Prod.snd) r yPrev
            (vlc.encoder r wStar yPrev) →
          (∀ ω, takePrefix r.1 r.2.le (fun i ↦ (ω.2 i).2.2) = yPrev →
            condMsgEntropy Q stateKernel vlc r.1 ω < ε ∧
              condMsgEntropy Q stateKernel vlc (r.1 + 1) ω < ε) →
          ∀ w : Fin M,
            discreteKLDiv
              (fun y ↦ (condMsgChannel Q stateKernel vlc r yPrev wStar y).toReal)
              (fun y ↦ (condMsgChannel Q stateKernel vlc r yPrev w y).toReal) ≤
              condKLMaxStep ((vlcJointPMF Q stateKernel vlc).map Prod.snd) r yPrev
                (vlc.encoder r wStar yPrev) + C * binEntropyLowerInv ε) := by
  intro h
  apply disproof_lem_kl_qw_qbar
  intro X Y S _ _ _ _ _ _ Q stateKernel hQ
  obtain ⟨C, ε₀, hε₀, hb⟩ := h X Y S Q stateKernel hQ
  exact ⟨fun ε ↦ C * binEntropyLowerInv ε, ε₀, hε₀,
    by simpa using tendsto_binEntropyLowerInv_zero.const_mul C, hb⟩

/-- Explicit gap witness for `lem: log drift` (`main_arxiv.tex:293-304`): for any `ε > 0`,
there exists `m ≥ 1` such that `logDriftCounterexampleVLC m` has `errorProb < 1 / 2`, a
positive-probability `ℱ_{2m+1}`-measurable event `A` on which BOTH $H_{2m+1} < \epsilon$ and
$H_{2m+2} < \epsilon$, `condKLMaxStep = 0`, and conditional expected log-drift `< -1 / 4`
everywhere on `A`. -/
theorem logDriftCounterexample_drift_gap {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, 1 ≤ m ∧
      let _ : MeasurableSpace (Fin 4 × (Fin (2 * m + 2) → Bool × Bool × Bool)) := ⊤
      let vlc := logDriftCounterexampleVLC m
      let P := vlcJointPMF delayChannel delayStateKernel vlc
      let r : Fin (2 * m + 2) := ⟨2 * m + 1, Nat.lt_succ_self _⟩
      let yPrev₀ : Fin (2 * m + 1) → Bool := fun _ ↦ false
      let A : Set (Fin 4 × (Fin (2 * m + 2) → Bool × Bool × Bool)) :=
        {ω | takePrefix r.1 r.2.le (fun i ↦ (ω.2 i).2.2) = yPrev₀}
      0 < P.toMeasure.real A ∧
      P.toMeasure A ≠ 0 ∧
      vlc.errorProb delayChannel delayStateKernel < 1 / 2 ∧
      IsMAPSymbol (P.map Prod.snd) r yPrev₀ false ∧
      (∀ ω ∈ A, condMsgEntropy delayChannel delayStateKernel vlc (2 * m + 1) ω < ε ∧
        condMsgEntropy delayChannel delayStateKernel vlc (2 * m + 2) ω < ε) ∧
      (∀ xStar : Bool, condKLMaxStep (P.map Prod.snd) r yPrev₀ xStar = 0) ∧
      ∀ ω ∈ A,
        P.toMeasure[fun ω' ↦
            Real.log (condMsgEntropy delayChannel delayStateKernel vlc (2 * m + 2) ω') -
            Real.log (condMsgEntropy delayChannel delayStateKernel vlc (2 * m + 1) ω') |
          outputFiltration 4 (2 * m + 2) (2 * m + 1)] ω < -1 / 4 := by
  obtain ⟨m, hm1, hsmall⟩ := logDriftCounterexample_exists_small_entropy hε
  obtain ⟨⟨hpos, hne⟩, hdrift⟩ := logDriftCounterexample_condExp_log_drift_lt hm1
  exact ⟨m, hm1, hpos, hne, (logDriftCounterexampleVLC_errorProb_lt_half hm1).2,
    logDriftCounterexample_isMAPSymbol_false hm1, fun ω hω ↦ hsmall ω hω,
    fun xStar ↦ logDriftCounterexample_condKLMaxStep_eq_zero hm1 xStar, hdrift⟩

/-- **Refutation of `lem: log drift`** (`main_arxiv.tex:293-304`): for any error function
`err : ℝ → ℝ` with `err ε → 0` as `ε → 0⁺` (even depending on `(Q, stateKernel)`) and any
`ε₀ ∈ (0, 1 / 2]`, it is false that on every event where both $H_{r-1} < \epsilon$ and
$H_r < \epsilon$ hold, the conditional expected log-entropy drift satisfies
`E[log H_r - log H_{r-1} | ℱ_{r-1}] ≥ᵐ -D_r + err ε` for all positive-everywhere channels and
VLCs with `errorProb < 1 / 2`. -/
theorem disproof_lem_log_drift :
    ¬ (∀ (X Y S : Type) [Fintype X] [Fintype Y] [Fintype S]
      [Nonempty X] [Nonempty Y] [Nonempty S]
      (Q : S → DiscreteChannel X Y) (stateKernel : StateKernel X S),
      (∀ s x y, 0 < Q s x y) →
      ∃ (err : ℝ → ℝ) (ε₀ : ℝ), 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧
        Filter.Tendsto err (nhdsWithin 0 (Set.Ici 0)) (nhds 0) ∧
        ∀ {M N : ℕ} [NeZero M] (vlc : VLC X Y M N)
          (ε : ℝ) (r : Fin N) (xStarFn : (Fin r.1 → Y) → X),
          2 ≤ M → 2 ≤ N → 1 ≤ r.1 → vlc.errorProb Q stateKernel < 1 / 2 →
          0 < ε → ε < ε₀ →
          (∀ yPrev, IsMAPSymbol ((vlcJointPMF Q stateKernel vlc).map Prod.snd) r yPrev
            (xStarFn yPrev)) →
          let _ : MeasurableSpace (Fin M × (Fin N → X × S × Y)) := ⊤
          let P := vlcJointPMF Q stateKernel vlc
          ∀ᵐ ω ∂P.toMeasure,
            (condMsgEntropy Q stateKernel vlc r.1 ω < ε ∧
              condMsgEntropy Q stateKernel vlc (r.1 + 1) ω < ε) →
            -condKLMaxStep (P.map Prod.snd) r
                (takePrefix r.1 r.2.le (fun i ↦ (ω.2 i).2.2))
                (xStarFn (takePrefix r.1 r.2.le (fun i ↦ (ω.2 i).2.2))) + err ε ≤
              P.toMeasure[fun ω' ↦
                  Real.log (condMsgEntropy Q stateKernel vlc (r.1 + 1) ω') -
                  Real.log (condMsgEntropy Q stateKernel vlc r.1 ω') |
                outputFiltration M N r.1] ω) := by
  intro h
  obtain ⟨err, ε₀, hε₀, _, htend, hbound⟩ := h Bool Bool Bool delayChannel delayStateKernel
    delayChannel_pos
  rw [Metric.tendsto_nhdsWithin_nhds] at htend
  obtain ⟨δ, hδ, hdist⟩ := htend (1 / 4) (by norm_num)
  let ε : ℝ := min (δ / 2) (ε₀ / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hδ) (half_pos hε₀)
  have hε_lt : ε < ε₀ := (min_le_right _ _).trans_lt (half_lt_self hε₀)
  have herr_gt : -1 / 4 < err ε := by
    have hdist_ε : dist ε 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hd : dist (err ε) 0 < 1 / 4 := hdist hε_pos.le hdist_ε
    rw [Real.dist_eq, sub_zero, abs_lt] at hd
    linarith [hd.1]
  obtain ⟨m, hm1, _, hne, herrProb, _, hsmall, hKL0, hdrift⟩ :=
    logDriftCounterexample_drift_gap hε_pos
  let _ : MeasurableSpace (Fin 4 × (Fin (2 * m + 2) → Bool × Bool × Bool)) := ⊤
  let P := vlcJointPMF delayChannel delayStateKernel (logDriftCounterexampleVLC m)
  let r : Fin (2 * m + 2) := ⟨2 * m + 1, Nat.lt_succ_self _⟩
  let A : Set (Fin 4 × (Fin (2 * m + 2) → Bool × Bool × Bool)) :=
    {ω | takePrefix r.1 r.2.le (fun i ↦ (ω.2 i).2.2) = fun _ ↦ false}
  have hae := hbound (logDriftCounterexampleVLC m) ε r (chooseMAPSymbol (P.map Prod.snd) r)
    (by decide) (by omega) (by dsimp only [r]; omega) herrProb hε_pos hε_lt
    (chooseMAPSymbol_isMAP (P.map Prod.snd) r)
  have hae_not : ∀ᵐ ω ∂P.toMeasure, ω ∉ A := by
    filter_upwards [hae] with ω hω hωA
    have hge := hω (hsmall ω hωA)
    have hpre : takePrefix r.1 r.2.le (fun i ↦ (ω.2 i).2.2) = fun _ ↦ false := hωA
    rw [hpre, hKL0 _, neg_zero, zero_add] at hge
    exact absurd (herr_gt.trans_le hge) (not_lt_of_gt (hdrift ω hωA))
  have hnull : P.toMeasure A = 0 := by
    have h0 := ae_iff.mp hae_not
    simpa [A] using h0
  exact hne hnull

/-- **Big-O refutation of `lem: log drift`** (`main_arxiv.tex:293-304`): refutes the bound with
explicit `- C * binEntropyLowerInv ε` error for every constant `C : ℝ` and `ε₀ ∈ (0, 1 / 2]`. -/
theorem disproof_lem_log_drift_bigO :
    ¬ (∀ (X Y S : Type) [Fintype X] [Fintype Y] [Fintype S]
      [Nonempty X] [Nonempty Y] [Nonempty S]
      (Q : S → DiscreteChannel X Y) (stateKernel : StateKernel X S),
      (∀ s x y, 0 < Q s x y) →
      ∃ (C ε₀ : ℝ), 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧
        ∀ {M N : ℕ} [NeZero M] (vlc : VLC X Y M N)
          (ε : ℝ) (r : Fin N) (xStarFn : (Fin r.1 → Y) → X),
          2 ≤ M → 2 ≤ N → 1 ≤ r.1 → vlc.errorProb Q stateKernel < 1 / 2 →
          0 < ε → ε < ε₀ →
          (∀ yPrev, IsMAPSymbol ((vlcJointPMF Q stateKernel vlc).map Prod.snd) r yPrev
            (xStarFn yPrev)) →
          let _ : MeasurableSpace (Fin M × (Fin N → X × S × Y)) := ⊤
          let P := vlcJointPMF Q stateKernel vlc
          ∀ᵐ ω ∂P.toMeasure,
            (condMsgEntropy Q stateKernel vlc r.1 ω < ε ∧
              condMsgEntropy Q stateKernel vlc (r.1 + 1) ω < ε) →
            -condKLMaxStep (P.map Prod.snd) r
                (takePrefix r.1 r.2.le (fun i ↦ (ω.2 i).2.2))
                (xStarFn (takePrefix r.1 r.2.le (fun i ↦ (ω.2 i).2.2))) -
              C * binEntropyLowerInv ε ≤
              P.toMeasure[fun ω' ↦
                  Real.log (condMsgEntropy Q stateKernel vlc (r.1 + 1) ω') -
                  Real.log (condMsgEntropy Q stateKernel vlc r.1 ω') |
                outputFiltration M N r.1] ω) := by
  intro h
  apply disproof_lem_log_drift
  intro X Y S _ _ _ _ _ _ Q stateKernel hQ
  obtain ⟨C, ε₀, hε₀, hε₀_le, hb⟩ := h X Y S Q stateKernel hQ
  refine ⟨fun ε ↦ -(C * binEntropyLowerInv ε), ε₀, hε₀, hε₀_le,
    by simpa using (tendsto_binEntropyLowerInv_zero.const_mul C).neg, ?_⟩
  intro M N _ vlc ε r xStarFn hM hN hr herr hε0 hε1 hxStar
  simpa only [sub_eq_add_neg] using hb vlc ε r xStarFn hM hN hr herr hε0 hε1 hxStar

end KLAndDriftDisproofs

end Papers.arxiv_2202_09933

end
