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

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Papers.arxiv_2202_09933.LogDriftCounterexample

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Posterior Analysis of `logDriftCounterexampleVLC` (`arXiv:2202.09933v1`)

Computes the exact posterior weights, zero effective-channel KL radius `condKLMaxStep = 0`,
strictly positive message-channel KL separation, and exact product-form conditional message
entropies $H_{2m+1}$ and $H_{2m+2}$ on the positive-probability output prefix
$Y^{2m+1} = \mathrm{false}^{2m+1}$ for `logDriftCounterexampleVLC m`.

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

/-! ### Exact posterior weights, zero effective KL radius, and positive message KL gap -/

section PosteriorKLAndEntropy

private lemma toReal_delayBSC_factor (b y : Bool) :
    (delayBSC b y).toReal = (1 - delayDelta) *
      (if y = false then (if b then ceRatio else 1) else (if b then 1 else ceRatio)) := by
  rw [toReal_delayBSC_apply]
  cases y <;> cases b <;> simp [delayDelta_def, ceRatio_eq] <;> norm_num

private lemma vlcJointPMF_logDrift_obs_toReal {m : ℕ} (hm : 1 ≤ m) (y : Bool) :
    let P := vlcJointPMF delayChannel delayStateKernel (logDriftCounterexampleVLC m)
    let r : Fin (2 * m + 2) := ⟨2 * m + 1, Nat.lt_succ_self _⟩
    let yPrev₀ : Fin (2 * m + 1) → Bool := fun _ ↦ false
    ((P.map fun ω ↦ ((ω.2 r).2.2, takePrefix r.1 r.2.le (fun i ↦ (ω.2 i).2.2)))
      (y, yPrev₀)).toReal =
      ((1 / 4 : ℝ) * (1 - delayDelta) ^ (2 * m + 1)) * (1 + ceRatio ^ m) *
        ((1 - delayDelta) *
          (if y = false then 1 + ceRatio ^ (m + 1) else ceRatio + ceRatio ^ m)) := by
  classical
  dsimp only
  let P := vlcJointPMF delayChannel delayStateKernel (logDriftCounterexampleVLC m)
  let r : Fin (2 * m + 2) := ⟨2 * m + 1, Nat.lt_succ_self _⟩
  let yPrev₀ : Fin (2 * m + 1) → Bool := fun _ ↦ false
  let yPref : Fin 4 × (Fin (2 * m + 2) → Bool × Bool × Bool) → Fin (2 * m + 1) → Bool :=
    fun ω ↦ takePrefix r.1 r.2.le (fun i ↦ (ω.2 i).2.2)
  let g : Fin 4 × (Fin (2 * m + 2) → Bool × Bool × Bool) →
      Bool × Fin 4 × (Fin (2 * m + 1) → Bool) := fun ω ↦ ((ω.2 r).2.2, (ω.1, yPref ω))
  have hsum : P.map (fun ω ↦ ((ω.2 r).2.2, yPref ω)) (y, yPrev₀) =
      ∑ w : Fin 4, P.map g (y, (w, yPrev₀)) := by
    rw [pmf_map_snd_eq_sum P Prod.fst (fun ω ↦ ((ω.2 r).2.2, yPref ω)) (y, yPrev₀)]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun ω ↦ ?_
    convert if_congr (show (w, (y, yPrev₀)) = (ω.1, ((ω.2 r).2.2, yPref ω)) ↔
      (y, (w, yPrev₀)) = g ω by simp only [g, Prod.mk.injEq]; tauto) rfl rfl
  rw [hsum, ENNReal.toReal_sum fun w _ ↦ (P.map g).apply_ne_top _]
  have hstep : ∀ w : Fin 4, (P.map g (y, (w, yPrev₀))).toReal =
      ((1 / 4 : ℝ) * (1 - delayDelta) ^ (2 * m + 1)) *
        (if msgBit1 w then ceRatio ^ m else 1) * (if msgBit2 w then ceRatio ^ m else 1) *
        (delayBSC (msgBit2 w) y).toReal := fun w ↦
    vlcJointPMF_logDrift_step_snoc_toReal hm w y
  simp_rw [hstep, toReal_delayBSC_factor]
  let f : Bool → Bool → ℝ := fun b1 b2 ↦
    ((1 / 4 : ℝ) * (1 - delayDelta) ^ (2 * m + 1)) *
      (if b1 then ceRatio ^ m else 1) * (if b2 then ceRatio ^ m else 1) *
      ((1 - delayDelta) *
        (if y = false then (if b2 then ceRatio else 1) else (if b2 then 1 else ceRatio)))
  change (∑ w : Fin 4, f (msgBit1 w) (msgBit2 w)) = _
  rw [sum_fin4_bits f]
  dsimp only [f]
  cases y <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] <;>
    rw [pow_succ] <;> ring

/-- Exact marginal and next-output probabilities on `yPrev₀ = false^{2m+1}` for
`logDriftCounterexampleVLC m` (`m ≥ 1`). -/
theorem logDriftCounterexample_yLast_probs {m : ℕ} (hm : 1 ≤ m) :
    let P := vlcJointPMF delayChannel delayStateKernel (logDriftCounterexampleVLC m)
    let r : Fin (2 * m + 2) := ⟨2 * m + 1, Nat.lt_succ_self _⟩
    let yPrev₀ : Fin (2 * m + 1) → Bool := fun _ ↦ false
    let yPref := fun ω ↦ takePrefix r.1 r.2.le (fun i ↦ (ω.2 i).2.2)
    let yObs := fun ω ↦ ((ω.2 r).2.2, yPref ω)
    (P.map yPref yPrev₀).toReal =
      (1 / 4 : ℝ) * (1 - delayDelta) ^ (2 * m + 1) * (1 + ceRatio ^ m) ^ 2 ∧
    (P.map yObs (false, yPrev₀)).toReal =
      (1 / 4 : ℝ) * (1 - delayDelta) ^ (2 * m + 1) * (1 + ceRatio ^ m) *
        ((1 - delayDelta) * (1 + ceRatio ^ (m + 1))) ∧
    (P.map yObs (true, yPrev₀)).toReal =
      (1 / 4 : ℝ) * (1 - delayDelta) ^ (2 * m + 1) * (1 + ceRatio ^ m) *
        ((1 - delayDelta) * (ceRatio + ceRatio ^ m)) ∧
    (P.map yObs (true, yPrev₀)).toReal ≤ 2 * delayDelta * (P.map yPref yPrev₀).toReal ∧
    (1 - 2 * delayDelta) * (P.map yPref yPrev₀).toReal ≤ (P.map yObs (false, yPrev₀)).toReal := by
  dsimp only
  let P := vlcJointPMF delayChannel delayStateKernel (logDriftCounterexampleVLC m)
  let r : Fin (2 * m + 2) := ⟨2 * m + 1, Nat.lt_succ_self _⟩
  let yPrev₀ : Fin (2 * m + 1) → Bool := fun _ ↦ false
  let yPref : Fin 4 × (Fin (2 * m + 2) → Bool × Bool × Bool) → Fin (2 * m + 1) → Bool :=
    fun ω ↦ takePrefix r.1 r.2.le (fun i ↦ (ω.2 i).2.2)
  let yObs := fun ω ↦ ((ω.2 r).2.2, yPref ω)
  have hobsF := vlcJointPMF_logDrift_obs_toReal hm false
  have hobsT := vlcJointPMF_logDrift_obs_toReal hm true
  simp only [↓reduceIte, Bool.true_eq_false] at hobsF hobsT
  have hm_real : (P.map yPref yPrev₀).toReal =
      (P.map yObs (false, yPrev₀)).toReal + (P.map yObs (true, yPrev₀)).toReal := by
    rw [pmf_map_snd_eq_sum P (fun ω ↦ (ω.2 r).2.2) yPref yPrev₀, Fintype.sum_bool, add_comm,
      ENNReal.toReal_add ((P.map yObs).apply_ne_top _) ((P.map yObs).apply_ne_top _)]
  have hdel : delayDelta = ceRatio * (1 - delayDelta) := by
    rw [ceRatio_def, div_mul_cancel₀ _ (by linarith [delayDelta_lt_half])]
  have hm_val : (P.map yPref yPrev₀).toReal =
      (1 / 4 : ℝ) * (1 - delayDelta) ^ (2 * m + 1) * (1 + ceRatio ^ m) ^ 2 := by
    rw [hm_real, hobsF, hobsT]
    have h1 : (1 - delayDelta) * (1 + ceRatio) = 1 := by linarith [hdel]
    calc _ = (1 / 4 : ℝ) * (1 - delayDelta) ^ (2 * m + 1) * (1 + ceRatio ^ m) *
          (((1 - delayDelta) * (1 + ceRatio)) * (1 + ceRatio ^ m)) := by rw [pow_succ]; ring
      _ = _ := by rw [h1]; ring
  have h1d : 0 ≤ 1 - delayDelta := by linarith [delayDelta_lt_half]
  have hqm_le : ceRatio ^ m ≤ ceRatio := by
    simpa only [pow_one] using pow_le_pow_of_le_one ceRatio_pos.le (by rw [ceRatio_eq]; norm_num) hm
  have hqm_nn : 0 ≤ ceRatio ^ m := pow_nonneg ceRatio_pos.le m
  have htrue_le : (P.map yObs (true, yPrev₀)).toReal ≤
      2 * delayDelta * (P.map yPref yPrev₀).toReal := by
    rw [hobsT, hm_val]
    have hcore : (1 - delayDelta) * (ceRatio + ceRatio ^ m) ≤
        2 * delayDelta * (1 + ceRatio ^ m) := by
      have h_le : (1 - delayDelta) * (ceRatio + ceRatio ^ m) ≤
          (1 - delayDelta) * (ceRatio + ceRatio) := mul_le_mul_of_nonneg_left (by linarith) h1d
      have h_eq : (1 - delayDelta) * (ceRatio + ceRatio) = 2 * delayDelta := by linarith [hdel]
      exact h_le.trans (h_eq ▸ le_mul_of_one_le_right (by linarith [delayDelta_pos]) (by linarith))
    have hc_nn : 0 ≤ (1 / 4 : ℝ) * (1 - delayDelta) ^ (2 * m + 1) * (1 + ceRatio ^ m) := by
      positivity
    nlinarith
  exact ⟨hm_val, hobsF, hobsT, htrue_le, by linarith [hm_real, htrue_le]⟩

private lemma vlcJointPMF_logDrift_ne_zero_input_eq {m : ℕ}
    {ω : Fin 4 × (Fin (2 * m + 2) → Bool × Bool × Bool)}
    (hω : vlcJointPMF delayChannel delayStateKernel (logDriftCounterexampleVLC m) ω ≠ 0) :
    (ω.2 ⟨2 * m + 1, Nat.lt_succ_self _⟩).1 = msgBit1 ω.1 := by
  have hcond : vlcConditionalPathPMF delayChannel delayStateKernel
      (logDriftCounterexampleVLC m) ω.1 (2 * m + 2) le_rfl ω.2 ≠ 0 := fun h0 ↦ hω <| by
    change vlcJointPMF delayChannel delayStateKernel (logDriftCounterexampleVLC m) (ω.1, ω.2) = 0
    rw [vlcJointPMF_apply, h0, mul_zero]
  rw [vlcConditionalPathPMF_logDriftCounterexampleVLC m ω.1 (2 * m + 2) le_rfl] at hcond
  obtain ⟨y, _, hy⟩ := (PMF.mem_support_map_iff _ _ _).1
    (((PMF.map _ _).mem_support_iff _).2 hcond)
  rw [← hy, cePathDet_apply, ceInput_def]
  simp [show ¬ 2 * m + 1 < m by omega, show ¬ 2 * m + 1 ≤ 2 * m by omega]

private lemma vlcJointPMF_logDrift_input_step_toReal {m : ℕ} (hm : 1 ≤ m) (x y : Bool) :
    let P := vlcJointPMF delayChannel delayStateKernel (logDriftCounterexampleVLC m)
    let r : Fin (2 * m + 2) := ⟨2 * m + 1, Nat.lt_succ_self _⟩
    let yPrev₀ : Fin (2 * m + 1) → Bool := fun _ ↦ false
    (((P.map Prod.snd).map fun z ↦
        ((z r).2.2, (takePrefix r.1 r.2.le (fun i ↦ (z i).2.2), (z r).1)))
      (y, (yPrev₀, x))).toReal =
      ((1 / 4 : ℝ) * (1 - delayDelta) ^ (2 * m + 1)) *
        (if x then ceRatio ^ m else 1) *
        ((1 - delayDelta) *
          (if y = false then 1 + ceRatio ^ (m + 1) else ceRatio + ceRatio ^ m)) := by
  classical
  dsimp only
  let P := vlcJointPMF delayChannel delayStateKernel (logDriftCounterexampleVLC m)
  let r : Fin (2 * m + 2) := ⟨2 * m + 1, Nat.lt_succ_self _⟩
  let yPrev₀ : Fin (2 * m + 1) → Bool := fun _ ↦ false
  let yPref : (Fin (2 * m + 2) → Bool × Bool × Bool) → Fin (2 * m + 1) → Bool :=
    fun z ↦ takePrefix r.1 r.2.le (fun i ↦ (z i).2.2)
  have hcomp :
      ((P.map Prod.snd).map fun z ↦ ((z r).2.2, (yPref z, (z r).1))) (y, (yPrev₀, x)) =
        P.map (fun ω ↦ ((ω.2 r).2.2, (yPref ω.2, msgBit1 ω.1))) (y, (yPrev₀, x)) := by
    rw [PMF.map_comp, PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hω : P ω = 0
    · simp [hω]
    · have hx := vlcJointPMF_logDrift_ne_zero_input_eq hω
      convert if_congr (show (y, (yPrev₀, x)) = (((fun z ↦ ((z r).2.2, (yPref z, (z r).1))) ∘
        Prod.snd) ω) ↔ (y, (yPrev₀, x)) = ((ω.2 r).2.2, (yPref ω.2, msgBit1 ω.1)) by
        dsimp only [Function.comp_def]; rw [hx]) rfl rfl
  have hsum :
      P.map (fun ω ↦ ((ω.2 r).2.2, (yPref ω.2, msgBit1 ω.1))) (y, (yPrev₀, x)) =
        ∑ w ∈ Finset.univ.filter (fun w : Fin 4 ↦ msgBit1 w = x),
          P.map (fun ω ↦ ((ω.2 r).2.2, (ω.1, yPref ω.2))) (y, (w, yPrev₀)) := by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    simp_rw [Finset.sum_filter, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hw : msgBit1 w = x
    · simp only [hw, ↓reduceIte]
      rw [Finset.sum_eq_single w
        (fun w' _ hw' ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hw'])
        (fun h ↦ absurd (Finset.mem_univ w) h)]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      convert if_congr (show (y, (yPrev₀, x)) = ((z r).2.2, (yPref z, x)) ↔
        (y, (w, yPrev₀)) = ((z r).2.2, (w, yPref z)) by
        simp only [Prod.mk.injEq, and_true]; tauto) rfl rfl
    · simp only [hw, ↓reduceIte]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      have hne : (y, (yPrev₀, x)) ≠ ((z r).2.2, (yPref z, msgBit1 w)) := fun h ↦
        hw (congrArg (fun p : Bool × (Fin (2 * m + 1) → Bool) × Bool ↦ p.2.2) h).symm
      simp [hne]
  rw [hcomp, hsum, ENNReal.toReal_sum fun _ _ ↦ (P.map _).apply_ne_top _]
  have hfilt : (Finset.univ.filter (fun w : Fin 4 ↦ msgBit1 w = x)) =
      {bitsToFin4 x false, bitsToFin4 x true} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun hx ↦ ?_, by rintro (rfl | rfl) <;> simp⟩
    cases hb2 : msgBit2 w <;> [left; right] <;> rw [← hx, ← hb2, bitsToFin4_msgBits]
  have hne : bitsToFin4 x false ≠ bitsToFin4 x true := fun h ↦ by
    have h2 := congrArg msgBit2 h; simp at h2
  rw [hfilt, Finset.sum_pair hne, vlcJointPMF_logDrift_step_snoc_toReal hm (bitsToFin4 x false) y,
    vlcJointPMF_logDrift_step_snoc_toReal hm (bitsToFin4 x true) y]
  simp only [msgBit1_bitsToFin4, msgBit2_bitsToFin4, Bool.false_eq_true, ↓reduceIte,
    toReal_delayBSC_factor]
  cases y <;> simp only [Bool.true_eq_false, ↓reduceIte] <;> rw [pow_succ] <;> ring

/-- Joint probability of `(Y^{2m+1} = false^{2m+1}, X_{2m+1} = x)` under the induced feasible
distribution `P.map Prod.snd` for `logDriftCounterexampleVLC m` (`m ≥ 1`). -/
lemma logDriftCounterexample_input_prev_toReal {m : ℕ} (hm : 1 ≤ m) (x : Bool) :
    let P := vlcJointPMF delayChannel delayStateKernel (logDriftCounterexampleVLC m)
    let r : Fin (2 * m + 2) := ⟨2 * m + 1, Nat.lt_succ_self _⟩
    let yPrev₀ : Fin (2 * m + 1) → Bool := fun _ ↦ false
    ((P.map Prod.snd).map
      (fun z ↦ (takePrefix r.1 r.2.le (fun i ↦ (z i).2.2), (z r).1))
      (yPrev₀, x)).toReal =
      ((1 / 4 : ℝ) * (1 - delayDelta) ^ (2 * m + 1)) *
        (if x then ceRatio ^ m else 1) * (1 + ceRatio ^ m) := by
  dsimp only
  let P := vlcJointPMF delayChannel delayStateKernel (logDriftCounterexampleVLC m)
  let r : Fin (2 * m + 2) := ⟨2 * m + 1, Nat.lt_succ_self _⟩
  let yPrev₀ : Fin (2 * m + 1) → Bool := fun _ ↦ false
  let yPref : (Fin (2 * m + 2) → Bool × Bool × Bool) → Fin (2 * m + 1) → Bool :=
    fun z ↦ takePrefix r.1 r.2.le (fun i ↦ (z i).2.2)
  rw [pmf_map_snd_eq_sum (P.map Prod.snd) (fun z ↦ (z r).2.2) (fun z ↦ (yPref z, (z r).1))
      (yPrev₀, x), Fintype.sum_bool, add_comm,
    ENNReal.toReal_add (((P.map Prod.snd).map _).apply_ne_top _)
      (((P.map Prod.snd).map _).apply_ne_top _),
    vlcJointPMF_logDrift_input_step_toReal hm x false,
    vlcJointPMF_logDrift_input_step_toReal hm x true]
  have hdel : delayDelta = ceRatio * (1 - delayDelta) := by
    rw [ceRatio_def, div_mul_cancel₀ _ (by linarith [delayDelta_lt_half])]
  have h1 : (1 - delayDelta) * (1 + ceRatio) = 1 := by linarith [hdel]
  simp only [↓reduceIte, Bool.true_eq_false]
  calc _ = (1 / 4 : ℝ) * (1 - delayDelta) ^ (2 * m + 1) * (if x then ceRatio ^ m else 1) *
        (((1 - delayDelta) * (1 + ceRatio)) * (1 + ceRatio ^ m)) := by rw [pow_succ]; ring
    _ = _ := by rw [h1]; ring

/-- On `logDriftCounterexampleVLC m` (`m ≥ 1`) at `yPrev₀`, the averaged effective channel
`avgEffChannel` is identical for `x = false` and `x = true`. -/
theorem logDriftCounterexample_avgEffChannel_eq {m : ℕ} (hm : 1 ≤ m) :
    let P_XYS := (vlcJointPMF delayChannel delayStateKernel
      (logDriftCounterexampleVLC m)).map Prod.snd
    let r : Fin (2 * m + 2) := ⟨2 * m + 1, Nat.lt_succ_self _⟩
    let yPrev₀ : Fin (2 * m + 1) → Bool := fun _ ↦ false
    avgEffChannel P_XYS r yPrev₀ false = avgEffChannel P_XYS r yPrev₀ true := by
  dsimp only
  let P_XYS := (vlcJointPMF delayChannel delayStateKernel
    (logDriftCounterexampleVLC m)).map Prod.snd
  let r : Fin (2 * m + 2) := ⟨2 * m + 1, Nat.lt_succ_self _⟩
  let yPrev₀ : Fin (2 * m + 1) → Bool := fun _ ↦ false
  let V : (Fin (2 * m + 2) → Bool × Bool × Bool) → (Fin (2 * m + 1) → Bool) × Bool :=
    fun z ↦ (takePrefix r.1 r.2.le (fun i ↦ (z i).2.2), (z r).1)
  have h1d : 0 < 1 - delayDelta := by linarith [delayDelta_lt_half]
  have hne : ∀ x : Bool, P_XYS.map V (yPrev₀, x) ≠ 0 := fun x h0 ↦ by
    have hreal := congrArg ENNReal.toReal h0
    rw [logDriftCounterexample_input_prev_toReal hm x, ENNReal.toReal_zero] at hreal
    have hx_pos : 0 < if x then ceRatio ^ m else (1 : ℝ) := by
      cases x <;> [norm_num; exact pow_pos ceRatio_pos m]
    have hqm : 0 < 1 + ceRatio ^ m := by positivity [ceRatio_pos]
    exact (mul_pos (mul_pos (by positivity) hx_pos) hqm).ne' hreal
  have hval : ∀ (x y : Bool), (avgEffChannel P_XYS r yPrev₀ x y).toReal =
      ((1 - delayDelta) *
        (if y = false then 1 + ceRatio ^ (m + 1) else ceRatio + ceRatio ^ m)) /
        (1 + ceRatio ^ m) := fun x y ↦ by
    rw [avgEffChannel_def, condPMF_apply_of_ne_zero P_XYS (fun z ↦ (z r).2.2) V (hne x) y,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ← div_eq_mul_inv,
      vlcJointPMF_logDrift_input_step_toReal hm x y,
      logDriftCounterexample_input_prev_toReal hm x]
    have hx_pos : 0 < if x then ceRatio ^ m else (1 : ℝ) := by
      cases x <;> [norm_num; exact pow_pos ceRatio_pos m]
    have hc_ne : ((1 / 4 : ℝ) * (1 - delayDelta) ^ (2 * m + 1)) *
        (if x then ceRatio ^ m else 1) ≠ 0 := by positivity
    have hqm_ne : (1 + ceRatio ^ m) ≠ 0 := by positivity [ceRatio_pos]
    field_simp
  ext y
  rw [← ENNReal.toReal_eq_toReal_iff' ((avgEffChannel _ _ _ _).apply_ne_top _)
    ((avgEffChannel _ _ _ _).apply_ne_top _), hval false y, hval true y]

/-- On `logDriftCounterexampleVLC m` (`m ≥ 1`) at `yPrev₀`, `condKLMaxStep` vanishes identically
for every choice of `xStar : Bool`. -/
theorem logDriftCounterexample_condKLMaxStep_eq_zero {m : ℕ} (hm : 1 ≤ m) (xStar : Bool) :
    let P_XYS := (vlcJointPMF delayChannel delayStateKernel
      (logDriftCounterexampleVLC m)).map Prod.snd
    let r : Fin (2 * m + 2) := ⟨2 * m + 1, Nat.lt_succ_self _⟩
    let yPrev₀ : Fin (2 * m + 1) → Bool := fun _ ↦ false
    condKLMaxStep P_XYS r yPrev₀ xStar = 0 := by
  dsimp only
  let P_XYS := (vlcJointPMF delayChannel delayStateKernel
    (logDriftCounterexampleVLC m)).map Prod.snd
  let r : Fin (2 * m + 2) := ⟨2 * m + 1, Nat.lt_succ_self _⟩
  let yPrev₀ : Fin (2 * m + 1) → Bool := fun _ ↦ false
  change condKLMaxStep P_XYS r yPrev₀ xStar = 0
  rw [condKLMaxStep_def]
  have heq : avgEffChannel P_XYS r yPrev₀ false = avgEffChannel P_XYS r yPrev₀ true :=
    logDriftCounterexample_avgEffChannel_eq hm
  let g : Bool → ℝ := fun x ↦
    discreteKLDiv (fun y ↦ (avgEffChannel P_XYS r yPrev₀ xStar y).toReal)
      (fun y ↦ (avgEffChannel P_XYS r yPrev₀ x y).toReal)
  have hzero : ∀ x : Bool, g x = 0 := fun x ↦ by
    dsimp only [g]
    cases xStar <;> cases x
    · exact discreteKLDiv_self _
    · rw [← heq]; exact discreteKLDiv_self _
    · rw [heq]; exact discreteKLDiv_self _
    · exact discreteKLDiv_self _
  exact le_antisymm (Finset.sup'_le _ _ fun x _ ↦ (hzero x).le)
    ((hzero xStar).symm.le.trans (Finset.le_sup' g (Finset.mem_univ xStar)))

/-- On `logDriftCounterexampleVLC m` (`m ≥ 1`) at `yPrev₀`, the conditional message channel
`condMsgChannel ... w` equals `delayBSC (msgBit2 w)` for every `w : Fin 4`. -/
theorem logDriftCounterexample_condMsgChannel_eq {m : ℕ} (hm : 1 ≤ m) (w : Fin 4) :
    let r : Fin (2 * m + 2) := ⟨2 * m + 1, Nat.lt_succ_self _⟩
    let yPrev₀ : Fin (2 * m + 1) → Bool := fun _ ↦ false
    condMsgChannel delayChannel delayStateKernel (logDriftCounterexampleVLC m) r yPrev₀ w =
      delayBSC (msgBit2 w) := by
  dsimp only
  let P := vlcJointPMF delayChannel delayStateKernel (logDriftCounterexampleVLC m)
  let r : Fin (2 * m + 2) := ⟨2 * m + 1, Nat.lt_succ_self _⟩
  let yPrev₀ : Fin (2 * m + 1) → Bool := fun _ ↦ false
  let V : Fin 4 × (Fin (2 * m + 2) → Bool × Bool × Bool) → Fin 4 × (Fin (2 * m + 1) → Bool) :=
    fun ω ↦ (ω.1, takePrefix r.1 r.2.le (fun i ↦ (ω.2 i).2.2))
  have hne : P.map V (w, yPrev₀) ≠ 0 := vlcJointPMF_logDrift_prev_zero_ne_zero hm w
  ext y
  rw [← ENNReal.toReal_eq_toReal_iff' ((condMsgChannel _ _ _ _ _ _).apply_ne_top _)
    ((delayBSC _).apply_ne_top _), condMsgChannel_def]
  change (condPMF P (fun ω ↦ (ω.2 r).2.2) V (w, yPrev₀) y).toReal = (delayBSC (msgBit2 w) y).toReal
  rw [condPMF_apply_of_ne_zero P (fun ω ↦ (ω.2 r).2.2) V hne y,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ← div_eq_mul_inv,
    vlcJointPMF_logDrift_step_snoc_toReal hm w y, vlcJointPMF_logDrift_prev_zero_toReal hm w]
  have h1d : 0 < 1 - delayDelta := by linarith [delayDelta_lt_half]
  have hp1 : 0 < if msgBit1 w then ceRatio ^ m else (1 : ℝ) := by
    cases msgBit1 w <;> [norm_num; exact pow_pos ceRatio_pos m]
  have hp2 : 0 < if msgBit2 w then ceRatio ^ m else (1 : ℝ) := by
    cases msgBit2 w <;> [norm_num; exact pow_pos ceRatio_pos m]
  have hden : ((1 / 4 : ℝ) * (1 - delayDelta) ^ (2 * m + 1)) *
      (if msgBit1 w then ceRatio ^ m else 1) * (if msgBit2 w then ceRatio ^ m else 1) ≠ 0 := by
    positivity
  field_simp

/-- On `logDriftCounterexampleVLC m` (`m ≥ 1`) at `yPrev₀`, for every `wStar : Fin 4` there exists
`w : Fin 4` with `D_KL(Q_{w*} || Q_w) = (1 - 2 * delayDelta) * Real.log ((1 - delayDelta) /
delayDelta)`. -/
theorem logDriftCounterexample_msgChannelKL_eq {m : ℕ} (hm : 1 ≤ m) (wStar : Fin 4) :
    let r : Fin (2 * m + 2) := ⟨2 * m + 1, Nat.lt_succ_self _⟩
    let yPrev₀ : Fin (2 * m + 1) → Bool := fun _ ↦ false
    ∃ w : Fin 4,
      discreteKLDiv
        (fun y ↦ (condMsgChannel delayChannel delayStateKernel
          (logDriftCounterexampleVLC m) r yPrev₀ wStar y).toReal)
        (fun y ↦ (condMsgChannel delayChannel delayStateKernel
          (logDriftCounterexampleVLC m) r yPrev₀ w y).toReal) =
        (1 - 2 * delayDelta) * Real.log ((1 - delayDelta) / delayDelta) := by
  dsimp only
  let w := bitsToFin4 (msgBit1 wStar) (! msgBit2 wStar)
  refine ⟨w, ?_⟩
  rw [logDriftCounterexample_condMsgChannel_eq hm wStar,
    logDriftCounterexample_condMsgChannel_eq hm w, discreteKLDiv_eq_sum, Fintype.sum_bool]
  simp only [w, msgBit2_bitsToFin4, toReal_delayBSC_apply]
  have hinv : delayDelta / (1 - delayDelta) = ((1 - delayDelta) / delayDelta)⁻¹ := by rw [inv_div]
  cases msgBit2 wStar <;>
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true,
      Bool.true_eq_false, ↓reduceIte] <;>
    [rw [hinv, Real.log_inv]; rw [hinv, Real.log_inv]] <;> ring

/-- Strict positivity of `(1 - 2 * delayDelta) * Real.log ((1 - delayDelta) / delayDelta)`. -/
theorem logDriftCounterexample_msgChannelKL_pos :
    0 < (1 - 2 * delayDelta) * Real.log ((1 - delayDelta) / delayDelta) := by
  rw [delayDelta_def]; exact mul_pos (by norm_num) (Real.log_pos (by norm_num))

/-- Binary entropy of a Bernoulli distribution with odds ratio `t` (`t / (1 + t)`). -/
def ratioEnt (t : ℝ) : ℝ := Real.binEntropy (t / (1 + t))

/-- Definitional unfolding of `ratioEnt`. -/
lemma ratioEnt_def (t : ℝ) : ratioEnt t = Real.binEntropy (t / (1 + t)) := by rfl

/-- `0 < ratioEnt t` for all `0 < t`. -/
lemma ratioEnt_pos {t : ℝ} (ht : 0 < t) : 0 < ratioEnt t := by
  rw [ratioEnt_def]
  exact Real.binEntropy_pos (div_pos ht (by linarith))
    ((div_lt_one (by linarith)).mpr (by linarith))

private lemma pmfShannonEntropyReal_prod_bool (μ : PMF (Fin 4)) (p₁ p₂ : Bool → ℝ)
    (hp₁ : p₁ false + p₁ true = 1) (hp₂ : p₂ false + p₂ true = 1)
    (hμ : ∀ w : Fin 4, (μ w).toReal = p₁ (msgBit1 w) * p₂ (msgBit2 w)) :
    pmfShannonEntropyReal μ = Real.binEntropy (p₁ true) + Real.binEntropy (p₂ true) := by
  rw [pmfShannonEntropyReal_def]
  simp_rw [hμ, sum_fin4_bits (fun b1 b2 ↦ Real.negMulLog (p₁ b1 * p₂ b2)), Real.negMulLog_mul]
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    show 1 - p₁ true = p₁ false by linarith, show 1 - p₂ true = p₂ false by linarith]
  calc _ = (p₁ false + p₁ true) * (Real.negMulLog (p₂ false) + Real.negMulLog (p₂ true)) +
        (p₂ false + p₂ true) * (Real.negMulLog (p₁ false) + Real.negMulLog (p₁ true)) := by ring
    _ = _ := by rw [hp₁, hp₂]; ring

private lemma ratio_post_entropy (μ : PMF (Fin 4)) (t₁ t₂ : ℝ)
    (ht₁ : (1 + t₁) ≠ 0) (ht₂ : (1 + t₂) ≠ 0)
    (hμ : ∀ w : Fin 4, (μ w).toReal =
      ((if msgBit1 w then t₁ else 1) / (1 + t₁)) *
        ((if msgBit2 w then t₂ else 1) / (1 + t₂))) :
    pmfShannonEntropyReal μ = ratioEnt t₁ + ratioEnt t₂ := by
  let p₁ : Bool → ℝ := fun b ↦ (if b then t₁ else 1) / (1 + t₁)
  let p₂ : Bool → ℝ := fun b ↦ (if b then t₂ else 1) / (1 + t₂)
  have hp₁ : p₁ false + p₁ true = 1 := by
    dsimp only [p₁]; simp only [Bool.false_eq_true, ↓reduceIte]; field_simp
  have hp₂ : p₂ false + p₂ true = 1 := by
    dsimp only [p₂]; simp only [Bool.false_eq_true, ↓reduceIte]; field_simp
  rw [pmfShannonEntropyReal_prod_bool μ p₁ p₂ hp₁ hp₂ hμ]
  simp only [p₁, p₂, ↓reduceIte, ← ratioEnt_def]

private lemma condPMF_comp_equiv' {Ω α β γ : Type*} [Fintype α] [Nonempty α]
    (P : PMF Ω) (U : Ω → α) (V : Ω → β) (e : β ≃ γ) (b : β) :
    condPMF P U (e ∘ V) (e b) = condPMF P U V b := by
  classical
  have hmap : P.map (e ∘ V) (e b) = P.map V b := by
    rw [PMF.map_apply, PMF.map_apply]; exact tsum_congr fun ω ↦ by simp [e.apply_eq_iff_eq]
  by_cases h0 : P.map V b = 0
  · rw [condPMF_of_eq_zero P U (e ∘ V) (hmap.trans h0), condPMF_of_eq_zero P U V h0]
  · ext a
    rw [condPMF_apply_of_ne_zero P U (e ∘ V) (fun h ↦ h0 (hmap.symm.trans h)) a,
      condPMF_apply_of_ne_zero P U V h0 a, hmap]
    congr 1; rw [PMF.map_apply, PMF.map_apply]
    exact tsum_congr fun ω ↦ by simp [e.apply_eq_iff_eq]

/-- Exact formula `H_{2m+1} ω = 2 * ratioEnt (ceRatio ^ m)` on the positive-probability event
`takePrefix (2 * m + 1) ... = false^{2m+1}` (`m ≥ 1`). -/
theorem logDriftCounterexample_condMsgEntropy_prev {m : ℕ} (hm : 1 ≤ m)
    (ω : Fin 4 × (Fin (2 * m + 2) → Bool × Bool × Bool))
    (hω : takePrefix (2 * m + 1) (Nat.le_succ _) (fun i ↦ (ω.2 i).2.2) = fun _ ↦ false) :
    condMsgEntropy delayChannel delayStateKernel (logDriftCounterexampleVLC m)
      (2 * m + 1) ω = 2 * ratioEnt (ceRatio ^ m) := by
  let P := vlcJointPMF delayChannel delayStateKernel (logDriftCounterexampleVLC m)
  let r : Fin (2 * m + 2) := ⟨2 * m + 1, Nat.lt_succ_self _⟩
  let yPrev₀ : Fin (2 * m + 1) → Bool := fun _ ↦ false
  let yPref : Fin 4 × (Fin (2 * m + 2) → Bool × Bool × Bool) → Fin (2 * m + 1) → Bool :=
    fun ω' ↦ takePrefix r.1 r.2.le (fun i ↦ (ω'.2 i).2.2)
  let yPrefMin : Fin 4 × (Fin (2 * m + 2) → Bool × Bool × Bool) →
      Fin (min (2 * m + 1) (2 * m + 2)) → Bool :=
    fun ω' ↦ takePrefix (min (2 * m + 1) (2 * m + 2)) (min_le_right _ _) (fun i ↦ (ω'.2 i).2.2)
  have hmin : min (2 * m + 1) (2 * m + 2) = 2 * m + 1 := min_eq_left (Nat.le_succ _)
  let e : (Fin (min (2 * m + 1) (2 * m + 2)) → Bool) ≃ (Fin (2 * m + 1) → Bool) :=
    { toFun := fun f i ↦ f ⟨i.1, i.2.trans_eq hmin.symm⟩
      invFun := fun f i ↦ f ⟨i.1, i.2.trans_eq hmin⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have he : e ∘ yPrefMin = yPref := funext fun ω' ↦ funext fun i ↦ by
    simp [e, yPrefMin, yPref, takePrefix_apply]
  have hcond := condPMF_comp_equiv' P Prod.fst yPrefMin e (yPrefMin ω)
  rw [he, show e (yPrefMin ω) = yPref ω from congrFun he ω,
    show yPref ω = yPrev₀ from hω] at hcond
  rw [condMsgEntropy_def]; dsimp only
  change pmfShannonEntropyReal (condPMF P Prod.fst yPrefMin (yPrefMin ω)) = _
  rw [← hcond]
  have hne : P.map yPref yPrev₀ ≠ 0 := (logDriftCounterexample_yPrev_pos hm).2
  have hprobs := logDriftCounterexample_yLast_probs hm
  have hqm : (1 + ceRatio ^ m) ≠ 0 := by positivity [ceRatio_pos]
  rw [ratio_post_entropy _ (ceRatio ^ m) (ceRatio ^ m) hqm hqm fun w ↦ ?_]
  · ring
  · rw [condPMF_apply_of_ne_zero P Prod.fst yPref hne w, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ← div_eq_mul_inv]
    change ((P.map (fun ω' ↦ (ω'.1, yPref ω')) (w, yPrev₀))).toReal /
        (P.map yPref yPrev₀).toReal = _
    rw [vlcJointPMF_logDrift_prev_zero_toReal hm w, hprobs.1]
    have h1d : 0 < 1 - delayDelta := by linarith [delayDelta_lt_half]
    have hc_ne : (1 / 4 : ℝ) * (1 - delayDelta) ^ (2 * m + 1) ≠ 0 := by positivity
    field_simp

/-- Exact formula for `H_{2m+2} ω` on the positive-probability event
`takePrefix (2 * m + 1) ... = false^{2m+1}` (`m ≥ 1`), splitting by `Y_{2m+1} ∈ {false, true}`. -/
theorem logDriftCounterexample_condMsgEntropy_curr_eq {m : ℕ} (hm : 1 ≤ m)
    (ω : Fin 4 × (Fin (2 * m + 2) → Bool × Bool × Bool))
    (hω : takePrefix (2 * m + 1) (Nat.le_succ _) (fun i ↦ (ω.2 i).2.2) = fun _ ↦ false) :
    condMsgEntropy delayChannel delayStateKernel (logDriftCounterexampleVLC m)
      (2 * m + 2) ω =
      if (ω.2 ⟨2 * m + 1, Nat.lt_succ_self _⟩).2.2 = false then
        ratioEnt (ceRatio ^ m) + ratioEnt (ceRatio ^ (m + 1))
      else
        ratioEnt (ceRatio ^ m) + ratioEnt (ceRatio ^ (m - 1)) := by
  let P := vlcJointPMF delayChannel delayStateKernel (logDriftCounterexampleVLC m)
  let r : Fin (2 * m + 2) := ⟨2 * m + 1, Nat.lt_succ_self _⟩
  let yPrev₀ : Fin (2 * m + 1) → Bool := fun _ ↦ false
  let yPref : Fin 4 × (Fin (2 * m + 2) → Bool × Bool × Bool) → Fin (2 * m + 1) → Bool :=
    fun ω' ↦ takePrefix r.1 r.2.le (fun i ↦ (ω'.2 i).2.2)
  let yObs : Fin 4 × (Fin (2 * m + 2) → Bool × Bool × Bool) →
      Bool × (Fin (2 * m + 1) → Bool) := fun ω' ↦ ((ω'.2 r).2.2, yPref ω')
  let yPrefMin : Fin 4 × (Fin (2 * m + 2) → Bool × Bool × Bool) →
      Fin (min (2 * m + 2) (2 * m + 2)) → Bool :=
    fun ω' ↦ takePrefix (min (2 * m + 2) (2 * m + 2)) (min_le_right _ _) (fun i ↦ (ω'.2 i).2.2)
  have hmin : min (2 * m + 2) (2 * m + 2) = (2 * m + 1) + 1 := min_eq_left le_rfl
  let e : (Fin (min (2 * m + 2) (2 * m + 2)) → Bool) ≃ Bool × (Fin (2 * m + 1) → Bool) :=
    { toFun := fun f ↦
        (f ⟨2 * m + 1, (Nat.lt_succ_self _).trans_eq hmin.symm⟩,
          fun i ↦ f ⟨i.1, (Nat.lt_succ_of_lt i.2).trans_eq hmin.symm⟩)
      invFun := fun p i ↦ if hi : i.1 < 2 * m + 1 then p.2 ⟨i.1, hi⟩ else p.1
      left_inv := fun f ↦ funext fun i ↦ by
        have hi_lt : i.1 < (2 * m + 1) + 1 := i.2.trans_eq hmin
        by_cases hi : i.1 < 2 * m + 1
        · simp [hi]
        · have h_eq : i = ⟨2 * m + 1, (Nat.lt_succ_self _).trans_eq hmin.symm⟩ :=
            Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp hi_lt) (not_lt.mp hi))
          rw [h_eq]; simp
      right_inv := fun ⟨y, f⟩ ↦ Prod.ext (by simp) (funext fun i ↦ by simp [i.2]) }
  have he : e ∘ yPrefMin = yObs := by
    funext ω'; ext1
    · simp [e, yPrefMin, yObs, r, takePrefix_apply]
    · funext i; simp [e, yPrefMin, yObs, yPref, r, takePrefix_apply]
  let yr := (ω.2 r).2.2
  have hcond := condPMF_comp_equiv' P Prod.fst yPrefMin e (yPrefMin ω)
  rw [he, show e (yPrefMin ω) = (yr, yPrev₀) from by
    simpa [yObs, yr, show yPref ω = yPrev₀ from hω] using congrFun he ω] at hcond
  rw [condMsgEntropy_def]; dsimp only
  change pmfShannonEntropyReal (condPMF P Prod.fst yPrefMin (yPrefMin ω)) =
    if yr = false then ratioEnt (ceRatio ^ m) + ratioEnt (ceRatio ^ (m + 1))
    else ratioEnt (ceRatio ^ m) + ratioEnt (ceRatio ^ (m - 1))
  rw [← hcond]
  have hprobs := logDriftCounterexample_yLast_probs hm
  have h1d : 0 < 1 - delayDelta := by linarith [delayDelta_lt_half]
  have hc_ne : (1 / 4 : ℝ) * (1 - delayDelta) ^ (2 * m + 1) ≠ 0 := by positivity
  have hqm : (1 + ceRatio ^ m) ≠ 0 := by positivity [ceRatio_pos]
  have hqm1 : (1 + ceRatio ^ (m + 1)) ≠ 0 := by positivity [ceRatio_pos]
  have hqm_sub : (1 + ceRatio ^ (m - 1)) ≠ 0 := by positivity [ceRatio_pos]
  have hne : P.map yObs (yr, yPrev₀) ≠ 0 := fun h0 ↦ by
    have hreal := congrArg ENNReal.toReal h0
    rw [ENNReal.toReal_zero] at hreal
    cases hyr : yr
    · rw [hyr, hprobs.2.1] at hreal
      exact (by positivity : 0 < (1 / 4 : ℝ) * (1 - delayDelta) ^ (2 * m + 1) *
        (1 + ceRatio ^ m) * ((1 - delayDelta) * (1 + ceRatio ^ (m + 1)))).ne' hreal
    · rw [hyr, hprobs.2.2.1] at hreal
      have hq : 0 < ceRatio + ceRatio ^ m := add_pos ceRatio_pos (pow_pos ceRatio_pos m)
      exact (by positivity : 0 < (1 / 4 : ℝ) * (1 - delayDelta) ^ (2 * m + 1) *
        (1 + ceRatio ^ m) * ((1 - delayDelta) * (ceRatio + ceRatio ^ m))).ne' hreal
  have hnum : ∀ w : Fin 4,
      (P.map (fun ω' ↦ (ω'.1, yObs ω')) (w, (yr, yPrev₀))).toReal =
        ((1 / 4 : ℝ) * (1 - delayDelta) ^ (2 * m + 1)) *
          (if msgBit1 w then ceRatio ^ m else 1) * (if msgBit2 w then ceRatio ^ m else 1) *
          (delayBSC (msgBit2 w) yr).toReal := fun w ↦ by
    have heq : P.map (fun ω' ↦ (ω'.1, yObs ω')) (w, (yr, yPrev₀)) =
        P.map (fun ω' ↦ ((ω'.2 r).2.2, (ω'.1, yPref ω'))) (yr, (w, yPrev₀)) := by
      rw [PMF.map_apply, PMF.map_apply]
      refine tsum_congr fun ω' ↦ ?_
      convert if_congr (show (w, (yr, yPrev₀)) = (ω'.1, yObs ω') ↔
        (yr, (w, yPrev₀)) = ((ω'.2 r).2.2, (ω'.1, yPref ω')) by
        simp only [yObs, Prod.mk.injEq]; tauto) rfl rfl
    rw [heq, vlcJointPMF_logDrift_step_snoc_toReal hm w yr]
  have h1d' : 1 - delayDelta ≠ 0 := h1d.ne'
  cases hyr : yr
  · simp only [↓reduceIte]
    refine ratio_post_entropy _ (ceRatio ^ m) (ceRatio ^ (m + 1)) hqm hqm1 fun w ↦ ?_
    rw [condPMF_apply_of_ne_zero P Prod.fst yObs (hyr ▸ hne) w, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ← div_eq_mul_inv, ← hyr, hnum w, hyr, hprobs.2.1, toReal_delayBSC_factor]
    cases msgBit2 w <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · field_simp
    · rw [pow_succ]; field_simp; ring
  · simp only [Bool.true_eq_false, ↓reduceIte]
    have hpow_m : ceRatio ^ m = ceRatio * ceRatio ^ (m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
    refine ratio_post_entropy _ (ceRatio ^ m) (ceRatio ^ (m - 1)) hqm hqm_sub fun w ↦ ?_
    rw [condPMF_apply_of_ne_zero P Prod.fst yObs (hyr ▸ hne) w, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ← div_eq_mul_inv, ← hyr, hnum w, hyr, hprobs.2.2.1,
      toReal_delayBSC_factor]
    have hq_ne : ceRatio ≠ 0 := ceRatio_pos.ne'
    cases msgBit2 w <;> simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte] <;>
      [rw [hpow_m]; rw [hpow_m]] <;> field_simp

end PosteriorKLAndEntropy

end Papers.arxiv_2202_09933

end
