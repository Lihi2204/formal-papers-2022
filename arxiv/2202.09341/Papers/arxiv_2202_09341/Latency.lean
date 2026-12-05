module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Masanet, Pascal Moyal, "Perfect
   sampling of stochastic matching models with reneging", arXiv:2202.09341 (v2),
   https://arxiv.org/abs/2202.09341, DOI: https://doi.org/10.1017/apr.2023.62. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_09341.MatchingModel
public import Papers.arxiv_2202_09341.Algo3Efficiency
public import Papers.arxiv_2202_09341.FCFMCharacterization

import Mathlib.Tactic.FinCases

/-!
# Deterministic Matching Model with Latency (Props. 7–8)

This module formalizes Section 4.4 (`subsec:latency`, Propositions 7–8 and Algorithm 3 with
latency) of Masanet and Moyal (`arXiv:2202.09341v2`), all proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2202_09341.latencyPatience`,
  `Papers.arxiv_2202_09341.infServerLatencyStep`, `Papers.arxiv_2202_09341.theolat`:
  latency `D/GI/∞` queue recursion (`eq:recurYhat`) and Proposition 7 (`theolat`), plus
  `not_theolat_arbitrary_y`, `algo2Latency_terminates`, and `thm_perfectmatching_latency`.
* `Papers.arxiv_2202_09341.LatencySlot`, `Papers.arxiv_2202_09341.stripLatency`,
  `Papers.arxiv_2202_09341.latencyWordStep`, `Papers.arxiv_2202_09341.latencyWordEval`,
  `Papers.arxiv_2202_09341.IsValidLatencyPolicy`,
  `Papers.arxiv_2202_09341.IsCompatibleOnlyLatencyPolicy`,
  `Papers.arxiv_2202_09341.IsSynchronizingLatencyWord`,
  `Papers.arxiv_2202_09341.IsStronglySynchronizingLatency`,
  `Papers.arxiv_2202_09341.latencyGraph`, `Papers.arxiv_2202_09341.latencyFCFM`:
  latency word-profile model and exact reduction to `latencyGraph`.
* `Papers.arxiv_2202_09341.not_theosync_general_admissible`,
  `Papers.arxiv_2202_09341.theosync_forward`, `Papers.arxiv_2202_09341.theosync_converse`,
  `Papers.arxiv_2202_09341.theosync_fcfm`, `Papers.arxiv_2202_09341.prop_latency_algo3`:
  counterexample for arbitrary admissible latency policies, repaired forward Proposition 8 under
  `IsCompatibleOnlyLatencyPolicy`, `FCFM` converse via `thm_fcfm`, and Algorithm 3 correctness.

## Source correspondence

* `Perfect_Sample_Matching_R2_2.tex`:
  * Section  (L1620–1737): `latencyPatience`, `infServerLatencyStep`,
    `theolat`, `algo2Latency_terminates`, `thm_perfectmatching_latency`, `LatencySlot`,
    `stripLatency`, `latencyWordStep`, `latencyWordEval`, `theosync_forward`, `theosync_converse`,
    `prop_latency_algo3`.

## Formalization notes

* In Proposition 7 (, L1658–1704), the implication `(ii) ⇒ (i)` relies on the
  trajectory invariant `\widehat Y_{n-p} ≤ p + ε - 1` (L1680); for arbitrary unguarded initial
  states `y > p + ε - 1` at `n - p`, `(ii)` does not imply `srsStepN ... = 0`
  (`not_theolat_arbitrary_y`).
* In Proposition 8 (, L1725–1730), the forward direction fails for arbitrary
  Definition-6 admissible policies inspecting incompatible or matched/absent entries
  (`not_theosync_general_admissible`); it holds under `IsCompatibleOnlyLatencyPolicy`
  (`theosync_forward`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2202_09341

section LatencyQueue

variable {V : Type*}

/-- Patience assigned to an arrival `a : Option V` in the latency model (`subsec:latency`,
L1629–1632): `p + ε` for an entering item `some _` and `0` for latency `none` (`-1`). -/
@[expose] noncomputable def latencyPatience (p : ℕ) (ε : ℝ) : Option V → ℝ≥0
  | some _ => Real.toNNReal ((p : ℝ) + ε)
  | none => 0

/-- Definitional unfolding of `latencyPatience`. -/
theorem latencyPatience_def (p : ℕ) (ε : ℝ) :
    (latencyPatience (V := V) p ε) = fun a ↦ match a with
      | some _ => Real.toNNReal ((p : ℝ) + ε)
      | none => 0 := by
  ext a; cases a <;> rfl

/-- Latency arrival `none` carries patience `0`. -/
@[simp]
theorem latencyPatience_none (p : ℕ) (ε : ℝ) :
    latencyPatience (V := V) p ε none = 0 := rfl

/-- Item arrival `some v` carries patience `Real.toNNReal (p + ε)`. -/
@[simp]
theorem latencyPatience_some (p : ℕ) (ε : ℝ) (v : V) :
    latencyPatience p ε (some v) = Real.toNNReal ((p : ℝ) + ε) := rfl

/-- Real value of `latencyPatience p ε (some v)` when `0 ≤ ε`. -/
theorem latencyPatience_some_coe {p : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (v : V) :
    (latencyPatience p ε (some v) : ℝ) = (p : ℝ) + ε := by
  simp only [latencyPatience_some, Real.coe_toNNReal']
  exact max_eq_left (by positivity)

/-- Upper bound `latencyPatience p ε a ≤ p + ε` when `0 ≤ ε`. -/
theorem latencyPatience_coe_le {p : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (a : Option V) :
    (latencyPatience p ε a : ℝ) ≤ (p : ℝ) + ε := by
  cases a with
  | none =>
    simp only [latencyPatience_none, NNReal.coe_zero]
    positivity
  | some v => rw [latencyPatience_some_coe hε]

/-- Standing upper bound `Real.toNNReal (p + ε - 1)` on the latency queue `\widehat Y`. -/
@[expose] noncomputable def latencyBound (p : ℕ) (ε : ℝ) : ℝ≥0 :=
  Real.toNNReal ((p : ℝ) + ε - 1)

/-- Real value of `latencyBound p ε` when `0 < p` and `0 ≤ ε`. -/
theorem latencyBound_coe {p : ℕ} (hp : 0 < p) {ε : ℝ} (hε : 0 ≤ ε) :
    (latencyBound p ε : ℝ) = (p : ℝ) + ε - 1 := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  simp only [latencyBound, Real.coe_toNNReal']
  exact max_eq_left (by linarith)

/-- One-step recursion `g(\widehat Y_n, \widehat P_n) = [\max(\widehat Y_n, \widehat P_n) - 1]^+`
of the latency `D/GI/∞` queue (`eq:recurYhat`, L1653–1656). -/
@[expose] noncomputable def infServerLatencyStep (p : ℕ) (ε : ℝ) (y : ℝ≥0) (a : Option V) : ℝ≥0 :=
  max y (latencyPatience p ε a) - 1

/-- Definitional unfolding of `infServerLatencyStep`. -/
theorem infServerLatencyStep_def (p : ℕ) (ε : ℝ) :
    (infServerLatencyStep (V := V) p ε) = fun y a ↦ max y (latencyPatience p ε a) - 1 := rfl

/-- Pointwise evaluation of `infServerLatencyStep`. -/
@[simp]
theorem infServerLatencyStep_apply (p : ℕ) (ε : ℝ) (y : ℝ≥0) (a : Option V) :
    infServerLatencyStep p ε y a = max y (latencyPatience p ε a) - 1 := rfl

/-- Equivalence between `infServerLatencyStep` and `infServerStep` along
`a ↦ (latencyPatience p ε a, a)`. -/
theorem infServerLatencyStep_eq_infServerStep (p : ℕ) (ε : ℝ) (y : ℝ≥0) (a : Option V) :
    infServerLatencyStep p ε y a = infServerStep y (latencyPatience p ε a, a) := by
  rw [infServerLatencyStep_apply, infServerStep_apply]

/-- Monotonicity of `infServerLatencyStep p ε · a` in the queue state `y`. -/
theorem monotone_infServerLatencyStep (p : ℕ) (ε : ℝ) (a : Option V) :
    Monotone (fun y : ℝ≥0 ↦ infServerLatencyStep p ε y a) := fun _ _ hxy ↦
  tsub_le_tsub_right (max_le_max_right _ hxy) 1

/-- Joint measurability of `infServerLatencyStep p ε`. -/
theorem measurable_uncurry_infServerLatencyStep [MeasurableSpace V] (p : ℕ) (ε : ℝ) :
    Measurable (Function.uncurry (infServerLatencyStep (V := V) p ε)) := by
  have hlat : Measurable (latencyPatience (V := V) p ε) :=
    Option.measurable_iff.mpr measurable_const
  exact (measurable_fst.max (hlat.comp measurable_snd)).sub measurable_const

/-- One-step invariance of `y ≤ p + ε - 1` under `infServerLatencyStep` when `0 < p`, `0 ≤ ε`. -/
theorem infServerLatencyStep_le_bound {p : ℕ} (hp : 0 < p) {ε : ℝ} (hε : 0 ≤ ε)
    {y : ℝ≥0} (hy : (y : ℝ) ≤ (p : ℝ) + ε - 1) (a : Option V) :
    (infServerLatencyStep p ε y a : ℝ) ≤ (p : ℝ) + ε - 1 := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hmax : ((max y (latencyPatience p ε a) : ℝ≥0) : ℝ) ≤ (p : ℝ) + ε := by
    rw [NNReal.coe_max]
    exact max_le (by linarith) (latencyPatience_coe_le hε a)
  rw [infServerLatencyStep_apply, NNReal.coe_sub_def, NNReal.coe_one]
  exact max_le (by linarith) (by linarith)

/-- Trajectory-wise invariance of `y ≤ p + ε - 1` under `srsStepN (infServerLatencyStep p ε)`. -/
theorem srsStepN_infServerLatencyStep_le_bound {p : ℕ} (hp : 0 < p) {ε : ℝ} (hε : 0 ≤ ε)
    {y : ℝ≥0} (hy : (y : ℝ) ≤ (p : ℝ) + ε - 1) (v : ℤ → Option V) (k : ℤ) (m : ℕ) :
    ((srsStepN (infServerLatencyStep p ε) v k m y : ℝ≥0) : ℝ) ≤ (p : ℝ) + ε - 1 := by
  induction m with
  | zero => simpa using hy
  | succ m ih =>
    rw [srsStepN_succ]
    exact infServerLatencyStep_le_bound hp hε ih _

/-- After at least `1` step from any `y ≤ p + ε`, the latency queue enters `≤ p + ε - 1`. -/
theorem srsStepN_infServerLatencyStep_le_bound_of_pos {p : ℕ} (hp : 0 < p) {ε : ℝ} (hε : 0 ≤ ε)
    {y : ℝ≥0} (hy : (y : ℝ) ≤ (p : ℝ) + ε) (v : ℤ → Option V) (k : ℤ) {m : ℕ} (hm : 0 < m) :
    ((srsStepN (infServerLatencyStep p ε) v k m y : ℝ≥0) : ℝ) ≤ (p : ℝ) + ε - 1 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  induction r with
  | zero =>
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
    rw [srsStepN_succ, srsStepN_zero, infServerLatencyStep_apply, NNReal.coe_sub_def,
      NNReal.coe_one, NNReal.coe_max]
    have hmax : max (y : ℝ) (latencyPatience p ε (v (k + (0 : ℕ)))) ≤ (p : ℝ) + ε :=
      max_le hy (latencyPatience_coe_le hε _)
    exact max_le (by linarith) (by linarith)
  | succ r ih =>
    rw [srsStepN_succ]
    exact infServerLatencyStep_le_bound hp hε (ih (Nat.succ_pos r)) _

private lemma srsStepN_infServerLatencyStep_ge_sub (p : ℕ) (ε : ℝ) (v : ℤ → Option V)
    (k : ℤ) (m : ℕ) (z : ℝ≥0) :
    (z : ℝ) - m ≤ ((srsStepN (infServerLatencyStep p ε) v k m z : ℝ≥0) : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [srsStepN_succ, infServerLatencyStep_apply, NNReal.coe_sub_def, NNReal.coe_one,
      NNReal.coe_max]
    have h1 : ((srsStepN (infServerLatencyStep p ε) v k m z : ℝ≥0) : ℝ) - 1 ≤
        max (max ((srsStepN (infServerLatencyStep p ε) v k m z : ℝ≥0) : ℝ)
          (latencyPatience p ε (v (k + m)) : ℝ) - 1) 0 :=
      le_trans (sub_le_sub_right (le_max_left _ _) 1) (le_max_left _ _)
    push_cast
    linarith

/-- Forward direction `(i) ⇒ (ii)` of Proposition 7 (`theolat`): `Ŷ_n = 0` forces the last `p`
arrivals to be `none`, without any upper bound hypothesis on the earlier state `y`. -/
theorem srsStepN_infServerLatencyStep_eq_zero_imp {p : ℕ} {ε : ℝ} (hε0 : 0 < ε)
    (v : ℤ → Option V) (n : ℤ) (y : ℝ≥0)
    (h0 : srsStepN (infServerLatencyStep p ε) v (n - (p : ℤ)) p y = 0) :
    ∀ k : Fin p, v (n - 1 - (k.1 : ℤ)) = none := by
  intro k
  by_contra hne
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hne
  let t : ℕ := p - 1 - k.1
  have htp : t + 1 + k.1 = p := by omega
  have hidx : (n - (p : ℤ)) + (t : ℤ) = n - 1 - (k.1 : ℤ) := by
    dsimp [t]; omega
  have hstep1 : (p : ℝ) + ε - 1 ≤
      ((srsStepN (infServerLatencyStep p ε) v (n - (p : ℤ)) (t + 1) y : ℝ≥0) : ℝ) := by
    rw [srsStepN_succ, hidx, hc, infServerLatencyStep_apply, NNReal.coe_sub_def, NNReal.coe_one,
      NNReal.coe_max, latencyPatience_some_coe hε0.le c]
    exact le_trans (sub_le_sub_right (le_max_right _ _) 1) (le_max_left _ _)
  have hge := srsStepN_infServerLatencyStep_ge_sub p ε v (n - (p : ℤ) + ((t + 1 : ℕ) : ℤ)) k.1
    (srsStepN (infServerLatencyStep p ε) v (n - (p : ℤ)) (t + 1) y)
  rw [← srsStepN_add, htp, h0, NNReal.coe_zero] at hge
  have hk_le : (k.1 : ℝ) ≤ (p : ℝ) - 1 := by
    have : (k.1 : ℝ) + 1 ≤ p := by exact_mod_cast k.isLt
    linarith
  linarith

/-- Converse direction `(ii) ⇒ (i)` of Proposition 7 (`theolat`) under the standing invariant
`y ≤ p + ε - 1` at time `n - p`. -/
theorem srsStepN_infServerLatencyStep_eq_zero_of_all_none {p : ℕ}
    {ε : ℝ} (hε1 : ε < 1) (v : ℤ → Option V) (n : ℤ) (y : ℝ≥0)
    (hy : (y : ℝ) ≤ (p : ℝ) + ε - 1) (hall : ∀ k : Fin p, v (n - 1 - (k.1 : ℤ)) = none) :
    srsStepN (infServerLatencyStep p ε) v (n - (p : ℤ)) p y = 0 := by
  have hsub : ∀ r ≤ p, srsStepN (infServerLatencyStep p ε) v (n - (p : ℤ)) r y ≤ y - (r : ℝ≥0) := by
    intro r hr
    induction r with
    | zero => simp
    | succ r ih =>
      have hk : (⟨p - 1 - r, by omega⟩ : Fin p).1 = p - 1 - r := rfl
      have hidx : (n - (p : ℤ)) + (r : ℤ) = n - 1 - ((⟨p - 1 - r, by omega⟩ : Fin p).1 : ℤ) := by
        rw [hk]; omega
      rw [srsStepN_succ, hidx, hall ⟨p - 1 - r, by omega⟩, infServerLatencyStep_apply,
        latencyPatience_none, max_eq_left zero_le]
      have hle := tsub_le_tsub_right (ih (Nat.le_of_succ_le hr)) 1
      rwa [tsub_tsub, ← Nat.cast_succ] at hle
  have hle_p := hsub p le_rfl
  have hyp : y ≤ (p : ℝ≥0) := by
    rw [← NNReal.coe_le_coe, NNReal.coe_natCast]
    linarith
  rwa [tsub_eq_zero_of_le hyp, le_zero_iff] at hle_p

/-- **Proposition 7 (`theolat`, L1658–1704)**: for `0 < ε < 1` and any state `y` at
time `n - p` satisfying the standing bound `(y : ℝ) ≤ p + ε - 1` (which also forces `0 < p`),
`Ŷ_n = 0` holds if and only if the last `p` arrivals before `n` are all latency (`none`). -/
theorem theolat {p : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (v : ℤ → Option V) (n : ℤ) (y : ℝ≥0) (hy : (y : ℝ) ≤ (p : ℝ) + ε - 1) :
    srsStepN (infServerLatencyStep p ε) v (n - (p : ℤ)) p y = 0 ↔
      ∀ k : Fin p, v (n - 1 - (k.1 : ℤ)) = none :=
  ⟨srsStepN_infServerLatencyStep_eq_zero_imp hε0 v n y,
   srsStepN_infServerLatencyStep_eq_zero_of_all_none hε1 v n y hy⟩

/-- Two-sided / bounded-trajectory form of Proposition 7 (`theolat`): along any trajectory started
at `0` at time `k ≤ n - p`, `srsPath (infServerLatencyStep p ε) v k n 0 = 0` holds iff the last
`p` arrivals before `n` are all `none`. -/
theorem theolat_from_zero {p : ℕ} (hp : 0 < p) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (v : ℤ → Option V) {k n : ℤ} (hkn : k ≤ n - (p : ℤ)) :
    srsPath (infServerLatencyStep p ε) v k n 0 = 0 ↔
      ∀ j : Fin p, v (n - 1 - (j.1 : ℤ)) = none := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hcoc := srsPath_comp hkn (show n - (p : ℤ) ≤ n by omega) (f := infServerLatencyStep p ε)
    (v := v) (0 : ℝ≥0)
  rw [← hcoc, srsPath_def (n := n)]
  have hto : (n - (n - (p : ℤ))).toNat = p := by omega
  rw [hto]
  refine theolat hε0 hε1 v n _ ?_
  rw [srsPath_def]
  exact srsStepN_infServerLatencyStep_le_bound hp hε0.le (by rw [NNReal.coe_zero]; linarith) v k _

/-- Counterexample showing why the standing invariant `y ≤ p + ε - 1` in Proposition 7 (`theolat`)
cannot be dropped when starting `srsStepN` at `n - p` from an arbitrary `y : ℝ≥0`: with `p = 1`,
`ε = 1 / 2`, `y = 2`, and `v _ = none`, all last `p` arrivals are `none`, yet `Ŷ_0 = 1 ≠ 0`. -/
theorem not_theolat_arbitrary_y :
    let v : ℤ → Option Unit := fun _ ↦ none
    (∀ k : Fin 1, v ((0 : ℤ) - 1 - (k.1 : ℤ)) = none) ∧
      srsStepN (infServerLatencyStep 1 (1 / 2)) v ((0 : ℤ) - (1 : ℕ)) 1 2 = 1 ∧
      srsStepN (infServerLatencyStep 1 (1 / 2)) v ((0 : ℤ) - (1 : ℕ)) 1 2 ≠ 0 := by
  refine ⟨fun _ ↦ rfl, ?_, ?_⟩
  · rw [srsStepN_succ, srsStepN_zero, infServerLatencyStep_apply, latencyPatience_none,
      max_eq_left zero_le]
    ext
    norm_num
  · rw [srsStepN_succ, srsStepN_zero, infServerLatencyStep_apply, latencyPatience_none,
      max_eq_left zero_le]
    intro h
    have hc := congrArg NNReal.toReal h
    norm_num at hc

/-- Almost-sure finiteness of the hitting time of `0` for `infServerLatencyStep` from any `y`
satisfying `y ≤ p + ε - 1` whenever `0 < μ {none}` (via `p`-blocks of latency arrivals and the
second Borel–Cantelli lemma). -/
theorem twoSidedIID_infServerLatencyStep_hittingSteps_lt_top [MeasurableSpace V]
    {p : ℕ} (hp : 0 < p) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (μ : Measure (Option V)) [IsProbabilityMeasure μ] (hpos : 0 < μ {none})
    {y : ℝ≥0} (hy : (y : ℝ) ≤ (p : ℝ) + ε - 1) :
    twoSidedIID μ {v | srsHittingSteps (infServerLatencyStep p ε) v 0 0 y < ⊤} = 1 := by
  let S₀ : Set (Option V) := {none}
  have hS_meas : MeasurableSet S₀ := Option.measurableSet_none
  let coord : ℕ × Fin p → ℤ := fun q ↦ ((q.1 * p + q.2.1 : ℕ) : ℤ)
  have hcoord_inj : Function.Injective coord := by
    rintro ⟨k₁, j₁⟩ ⟨k₂, j₂⟩ heq
    have hnat : k₁ * p + j₁.1 = k₂ * p + j₂.1 := by dsimp only [coord] at heq; exact_mod_cast heq
    have hk : k₁ = k₂ := by
      have hdiv : ∀ (k : ℕ) (j : Fin p), (k * p + j.1) / p = k := fun k j ↦ by
        rw [Nat.mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt j.2, add_zero]
      rw [← hdiv k₁ j₁, ← hdiv k₂ j₂, hnat]
    subst hk
    exact Prod.ext rfl (Fin.ext (Nat.add_left_cancel hnat))
  let E : ℕ → Set (ℤ → Option V) := fun k ↦ ⋂ j : Fin p, {v | v (coord (k, j)) ∈ S₀}
  have hE_meas : ∀ k : ℕ, MeasurableSet (E k) := fun k ↦
    MeasurableSet.iInter fun j ↦ hS_meas.preimage (measurable_pi_apply (coord (k, j)))
  have hgrid := ((isTwoSidedIID_iff _ _ _).mp (isTwoSidedIID_eval μ)).1.precomp hcoord_inj
  have hbiInter : ∀ s : Finset ℕ, twoSidedIID μ (⋂ k ∈ s, E k) = ∏ k ∈ s, (μ S₀) ^ p := by
    intro s
    have hset : (⋂ k ∈ s, E k) = ⋂ q ∈ (s ×ˢ (Finset.univ : Finset (Fin p))),
        (fun v : ℤ → Option V ↦ v (coord q)) ⁻¹' S₀ := by
      ext v
      simp only [E, Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq, Finset.mem_product,
        Finset.mem_univ, and_true, Prod.forall]
      exact ⟨fun h a b ha ↦ h a ha b, fun h a ha b ↦ h a b ha⟩
    have hpre : ∀ z : ℤ, twoSidedIID μ ((fun v : ℤ → Option V ↦ v z) ⁻¹' S₀) = μ S₀ :=
      fun z ↦ by
        rw [← Measure.map_apply (measurable_pi_apply z) hS_meas, twoSidedIID_def,
          Measure.infinitePi_map_eval]
    rw [hset, hgrid.measure_inter_preimage_eq_mul (s ×ˢ Finset.univ) (sets := fun _ ↦ S₀)
      (fun _ _ ↦ hS_meas)]
    simp_rw [hpre]
    rw [Finset.prod_product]
    simp
  have hE_prob : ∀ k : ℕ, twoSidedIID μ (E k) = (μ S₀) ^ p := fun k ↦ by simpa using hbiInter {k}
  have hlimsup1 : twoSidedIID μ (limsup E atTop) = 1 :=
    measure_limsup_eq_one hE_meas
      ((iIndepSet_iff_meas_biInter hE_meas).mpr fun s ↦ by simp_rw [hE_prob]; exact hbiInter s)
      (by simp_rw [hE_prob]; exact ENNReal.tsum_const_eq_top_of_ne_zero (pow_ne_zero p hpos.ne'))
  have hlimsup_meas : MeasurableSet (limsup E atTop) := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion]
    exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun k ↦
      MeasurableSet.iUnion fun _ ↦ hE_meas k
  have hae_hit : ∀ᵐ v ∂twoSidedIID μ, srsHittingSteps (infServerLatencyStep p ε) v 0 0 y < ⊤ := by
    filter_upwards [ae_iff.mpr ((prob_compl_eq_zero_iff hlimsup_meas).mpr hlimsup1)] with v hlim
    rw [Filter.limsup_eq_iInf_iSup_of_nat] at hlim
    simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion] at hlim
    obtain ⟨k, _, hvk⟩ := hlim 0
    rw [srsHittingSteps_lt_top_iff]
    refine ⟨k * p + p, ?_⟩
    rw [srsStepN_add, zero_add]
    have hidx : ((k * p : ℕ) : ℤ) = (((k * p + p : ℕ) : ℤ) - (p : ℤ)) := by push_cast; omega
    rw [hidx]
    refine srsStepN_infServerLatencyStep_eq_zero_of_all_none hε1 v _ _
      (srsStepN_infServerLatencyStep_le_bound hp hε0.le hy v 0 (k * p)) fun j ↦ ?_
    have hvj := Set.mem_iInter.mp hvk ⟨p - 1 - j.1, by omega⟩
    simp only [Set.mem_ofPred_eq, coord, S₀, Set.mem_singleton_iff] at hvj
    rwa [show ((k * p + p : ℕ) : ℤ) - 1 - (j.1 : ℤ) = ((k * p + (p - 1 - j.1) : ℕ) : ℤ) by
      omega]
  exact (prob_compl_eq_zero_iff
    (measurableSet_srsHittingSteps_lt_top (measurable_uncurry_infServerLatencyStep p ε) 0 0 y)).mp
    (ae_iff.mp hae_hit)

/-- Almost-sure termination of Algorithm 2 in the latency model (L1705–1706) whenever `0 < μ {none}`
and the initial state satisfies `y ≤ p + ε - 1`. -/
theorem algo2Latency_terminates [MeasurableSpace V] {p : ℕ} (hp : 0 < p) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1) (μ : Measure (Option V)) [IsProbabilityMeasure μ] (hpos : 0 < μ {none})
    {y : ℝ≥0} (hy : (y : ℝ) ≤ (p : ℝ) + ε - 1) :
    twoSidedIID μ
      {v | Algo1Terminates (infServerLatencyStep p ε) (fun _ : Fin 1 ↦ (0 : ℝ≥0)) y v} = 1 :=
  twoSidedIID_algo1Terminates_eq_one (measurable_uncurry_infServerLatencyStep p ε) μ
    ⟨0, twoSidedIID_infServerLatencyStep_hittingSteps_lt_top hp hε0 hε1 μ hpos hy⟩

/-- Canonical latency arrival distribution on `Option V`: `γ` mass at `none` (latency) and `1 - γ`
mass pushed forward from class distribution `μ` via `some` (`subsec:latency`, L1625–1632). -/
noncomputable def latencyArrivalMeasure [MeasurableSpace V] (μ : Measure V) (γ : ℝ≥0∞) :
    Measure (Option V) :=
  γ • Measure.dirac none + (1 - γ) • μ.map some

/-- `latencyArrivalMeasure μ γ` is a probability measure whenever `μ` is a probability measure and
`γ ≤ 1`. -/
theorem isProbabilityMeasure_latencyArrivalMeasure [MeasurableSpace V] (μ : Measure V)
    [IsProbabilityMeasure μ] {γ : ℝ≥0∞} (hγ : γ ≤ 1) :
    IsProbabilityMeasure (latencyArrivalMeasure μ γ) := by
  refine ⟨?_⟩
  simp only [latencyArrivalMeasure, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
    Measure.map_apply Option.measurable_some MeasurableSet.univ, Set.preimage_univ]
  exact add_tsub_cancel_of_le hγ

/-- Whenever `0 < γ`, `latencyArrivalMeasure μ γ` assigns positive mass to latency `none`. -/
theorem latencyArrivalMeasure_singleton_none_pos [MeasurableSpace V] (μ : Measure V)
    {γ : ℝ≥0∞} (hγ : 0 < γ) :
    0 < latencyArrivalMeasure μ γ {none} := by
  simp only [latencyArrivalMeasure, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_singleton _), mul_one]
  exact lt_of_lt_of_le hγ le_self_add

/-- Lifted `(ℝ≥0 × Option V)` arrival law associating patience `latencyPatience p ε a` to every
arrival `a : Option V`. -/
noncomputable def latencyPatienceLaw [MeasurableSpace V] (p : ℕ) (ε : ℝ)
    (μ : Measure (Option V)) : Measure (ℝ≥0 × Option V) :=
  μ.map (fun a ↦ (latencyPatience p ε a, a))

/-- Definitional unfolding of `latencyPatienceLaw`. -/
theorem latencyPatienceLaw_def [MeasurableSpace V] (p : ℕ) (ε : ℝ) (μ : Measure (Option V)) :
    latencyPatienceLaw p ε μ = μ.map (fun a ↦ (latencyPatience p ε a, a)) := by
  rfl

/-- `latencyPatienceLaw` is a probability measure whenever `μ` is. -/
theorem isProbabilityMeasure_latencyPatienceLaw [MeasurableSpace V] (p : ℕ) (ε : ℝ)
    (μ : Measure (Option V)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (latencyPatienceLaw p ε μ) := by
  have hm : Measurable (fun a : Option V ↦ (latencyPatience p ε a, a)) :=
    (Option.measurable_iff.mpr measurable_const).prodMk measurable_id
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance

/-- **Theorem 2 (`thm:perfectmatching` / `algo2`) in the deterministic model with latency**:
whenever `0 < p`, `0 < ε < 1`, and `0 < μ {none}`, the latency queue started from
`latencyBound p ε` and Algorithm 2 on `latencyPatienceLaw p ε μ` terminate a.s., and Algorithm 2
outputs a sample from the unique stationary probability measure of
`srsKernel (matchingStep Φ) _ (latencyPatienceLaw p ε μ)`. -/
theorem thm_perfectmatching_latency [MeasurableSpace V] {p : ℕ} (hp : 0 < p) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    {Φ : MatchingProfile (Option V) → Option V → Option ℕ}
    (hΦ : Measurable (Function.uncurry Φ))
    (μ : Measure (Option V)) [IsProbabilityMeasure μ] (hpos : 0 < μ {none}) :
    let μ_lat := latencyPatienceLaw p ε μ
    let m : ℝ≥0 := Real.toNNReal ((p : ℝ) + ε)
    have : IsProbabilityMeasure μ_lat := isProbabilityMeasure_latencyPatienceLaw p ε μ
    twoSidedIID μ
        {v | Algo1Terminates (infServerLatencyStep p ε) (fun _ : Fin 1 ↦ (0 : ℝ≥0))
          (latencyBound p ε) v} = 1 ∧
      twoSidedIID μ_lat {v | Algo1Terminates infServerStep (fun _ : Fin 1 ↦ (0 : ℝ≥0)) m v} = 1 ∧
      ∃ π : Measure (MatchingProfile (Option V)), IsProbabilityMeasure π ∧
        (srsKernel (matchingStep Φ) (measurable_uncurry_matchingStep hΦ) μ_lat).Invariant π ∧
        (∀ π' : Measure (MatchingProfile (Option V)), IsProbabilityMeasure π' →
          (srsKernel (matchingStep Φ) (measurable_uncurry_matchingStep hΦ) μ_lat).Invariant π' →
          π' = π) ∧
        HasLaw (fun v ↦ (algo1Output (boundedMatchingStep Φ m) infServerStep
          (fun _ : Fin 1 ↦ (⟨[], by simp⟩ : BoundedProfile (Option V) m))
          (fun _ : Fin 1 ↦ (0 : ℝ≥0)) m ⟨[], by simp⟩ v).1) π (twoSidedIID μ_lat) := by
  intro μ_lat m
  have hlat_term : twoSidedIID μ
      {v | Algo1Terminates (infServerLatencyStep p ε) (fun _ : Fin 1 ↦ (0 : ℝ≥0))
        (latencyBound p ε) v} = 1 :=
    algo2Latency_terminates hp hε0 hε1 μ hpos (latencyBound_coe hp hε0.le).le
  have : IsProbabilityMeasure μ_lat := isProbabilityMeasure_latencyPatienceLaw p ε μ
  have hm_map : Measurable (fun a : Option V ↦ (latencyPatience p ε a, a)) :=
    (Option.measurable_iff.mpr measurable_const).prodMk measurable_id
  have hbd : μ_lat {inp : ℝ≥0 × Option V | inp.1 ≤ m} = 1 := by
    have hpre : (fun a : Option V ↦ (latencyPatience p ε a, a)) ⁻¹'
        {inp : ℝ≥0 × Option V | inp.1 ≤ m} = Set.univ := by
      ext a
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      rw [← NNReal.coe_le_coe]
      simpa [m, Real.coe_toNNReal', max_eq_left (by positivity : 0 ≤ (p : ℝ) + ε)] using
        latencyPatience_coe_le hε0.le a
    rw [show μ_lat = latencyPatienceLaw p ε μ from rfl, latencyPatienceLaw_def,
      Measure.map_apply hm_map (measurableSet_le measurable_fst measurable_const), hpre,
      measure_univ]
  have hpos1 : 0 < μ_lat {inp : ℝ≥0 × Option V | inp.1 ≤ 1} := by
    have hsub : ({none} : Set (Option V)) ⊆
        (fun a : Option V ↦ (latencyPatience p ε a, a)) ⁻¹'
          {inp : ℝ≥0 × Option V | inp.1 ≤ 1} := by
      intro a ha
      rw [Set.mem_singleton_iff] at ha
      subst ha
      simp [latencyPatience_none]
    rw [show μ_lat = latencyPatienceLaw p ε μ from rfl, latencyPatienceLaw_def,
      Measure.map_apply hm_map (measurableSet_le measurable_fst measurable_const)]
    exact lt_of_lt_of_le hpos (measure_mono hsub)
  exact ⟨hlat_term, thm_perfectmatching_bounded hΦ μ_lat hbd hpos1⟩

end LatencyQueue

section LatencyWordModel

variable {V : Type*}

/-- Three-state slot alphabet `V ∪ {0, -1}` of the latency word-profile (`subsec:latency`,
L1638–1647): an unmatched item `.item v`, a matched/cleared slot `.matched` (`0`), or a latency
arrival `.absent` (`-1`). -/
inductive LatencySlot (V : Type*) : Type _
  | item (v : V)
  | matched
  | absent
deriving DecidableEq

/-- Default inhabitant `.matched` for `LatencySlot V`. -/
scoped instance instInhabitedLatencySlot (V : Type*) : Inhabited (LatencySlot V) := ⟨.matched⟩

/-- Explicit bijection `LatencySlot V ≃ V ⊕ Bool`. -/
def latencySlotEquiv (V : Type*) : LatencySlot V ≃ V ⊕ Bool where
  toFun
    | .item v => .inl v
    | .matched => .inr true
    | .absent => .inr false
  invFun
    | .inl v => .item v
    | .inr true => .matched
    | .inr false => .absent
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with v | b
    · rfl
    · cases b <;> rfl

/-- `Fintype` instance on `LatencySlot V` transferred from `V ⊕ Bool`. -/
scoped instance instFintypeLatencySlot [Fintype V] : Fintype (LatencySlot V) :=
  Fintype.ofEquiv _ (latencySlotEquiv V).symm

/-- `Finite` instance on `LatencySlot V` transferred from `V ⊕ Bool`. -/
scoped instance instFiniteLatencySlot [Finite V] : Finite (LatencySlot V) :=
  Finite.of_equiv _ (latencySlotEquiv V).symm

/-- Discrete measurable space on `LatencySlot V`. -/
scoped instance instMeasurableSpaceLatencySlot (V : Type*) : MeasurableSpace (LatencySlot V) := ⊤

/-- `LatencySlot V` carries the discrete σ-algebra. -/
scoped instance instDiscreteMeasurableSpaceLatencySlot (V : Type*) :
    DiscreteMeasurableSpace (LatencySlot V) := ⟨fun _ ↦ trivial⟩

/-- Slotwise projection `\overset{\circ}{x}_i = x_i 1_{x_i ≠ -1}` collapsing both `.matched` (`0`)
and `.absent` (`-1`) to `none` (`subsec:latency`, L1709). -/
@[expose] def stripLatencySlot : LatencySlot V → Option V
  | .item v => some v
  | .matched => none
  | .absent => none

@[simp]
theorem stripLatencySlot_item (v : V) : stripLatencySlot (.item v) = some v := rfl

@[simp]
theorem stripLatencySlot_matched : stripLatencySlot (.matched : LatencySlot V) = none := rfl

@[simp]
theorem stripLatencySlot_absent : stripLatencySlot (.absent : LatencySlot V) = none := rfl

/-- Projection `\overset{\circ}{x}` from latency word-profiles to `(V ∪ {0})^p` (`L1709`). -/
@[expose] def stripLatency {p : ℕ} (x : Fin p → LatencySlot V) : Fin p → Option V :=
  fun i ↦ stripLatencySlot (x i)

/-- Definitional unfolding of `stripLatency`. -/
theorem stripLatency_def {p : ℕ} :
    (stripLatency (V := V) (p := p)) = fun x i ↦ stripLatencySlot (x i) := rfl

/-- Pointwise evaluation of `stripLatency`. -/
@[simp]
theorem stripLatency_apply {p : ℕ} (x : Fin p → LatencySlot V) (i : Fin p) :
    stripLatency x i = stripLatencySlot (x i) := rfl

/-- Canonical section embedding `Fin p → Option V` into `Fin p → LatencySlot V` (`none ↦ .matched`).
-/
@[expose] def embedOptionBuffer {p : ℕ} (y : Fin p → Option V) : Fin p → LatencySlot V :=
  fun i ↦ match y i with
    | some v => .item v
    | none => .matched

/-- `stripLatency` is left inverse to `embedOptionBuffer`. -/
@[simp]
theorem stripLatency_embedOptionBuffer {p : ℕ} (y : Fin p → Option V) :
    stripLatency (embedOptionBuffer y) = y := by
  funext i; cases h : y i <;> simp [embedOptionBuffer, h]

/-- Empty `p`-slot latency buffer `(0, …, 0)`. -/
@[expose] def emptyLatencyBuffer (V : Type*) (p : ℕ) : Fin p → LatencySlot V :=
  fun _ ↦ .matched

@[simp]
theorem emptyLatencyBuffer_apply (V : Type*) (p : ℕ) (i : Fin p) :
    emptyLatencyBuffer V p i = .matched := rfl

@[simp]
theorem stripLatency_emptyLatencyBuffer (V : Type*) (p : ℕ) :
    stripLatency (emptyLatencyBuffer V p) = emptyBuffer V p := rfl

/-- One-step transition of the latency word-profile SRS (`subsec:latency`): an arrival `none`
(`-1`) matches no existing item and appends `.absent`, while `some v` invokes `Φ x v`. -/
@[expose] def latencyWordStep {p : ℕ} (Φ : (Fin p → LatencySlot V) → V → Option (Fin p))
    (x : Fin p → LatencySlot V) (a : Option V) : Fin p → LatencySlot V :=
  match a with
  | none => fun i ↦ if h : i.1 + 1 < p then x ⟨i.1 + 1, h⟩ else .absent
  | some v =>
    let x' : Fin p → LatencySlot V := match Φ x v with
      | some idx => fun i ↦ if i = idx then .matched else x i
      | none => x
    let tail : LatencySlot V := match Φ x v with
      | some _ => .matched
      | none => .item v
    fun i ↦ if h : i.1 + 1 < p then x' ⟨i.1 + 1, h⟩ else tail

/-- Definitional unfolding of `latencyWordStep`. -/
theorem latencyWordStep_def {p : ℕ} (Φ : (Fin p → LatencySlot V) → V → Option (Fin p))
    (x : Fin p → LatencySlot V) (a : Option V) :
    latencyWordStep Φ x a =
      match a with
      | none => fun i ↦ if h : i.1 + 1 < p then x ⟨i.1 + 1, h⟩ else .absent
      | some v =>
        let x' : Fin p → LatencySlot V := match Φ x v with
          | some idx => fun i ↦ if i = idx then .matched else x i
          | none => x
        let tail : LatencySlot V := match Φ x v with
          | some _ => .matched
          | none => .item v
        fun i ↦ if h : i.1 + 1 < p then x' ⟨i.1 + 1, h⟩ else tail := rfl

@[simp]
theorem latencyWordStep_none {p : ℕ} (Φ : (Fin p → LatencySlot V) → V → Option (Fin p))
    (x : Fin p → LatencySlot V) :
    latencyWordStep Φ x none =
      fun i ↦ if h : i.1 + 1 < p then x ⟨i.1 + 1, h⟩ else .absent := rfl

theorem latencyWordStep_some {p : ℕ} (Φ : (Fin p → LatencySlot V) → V → Option (Fin p))
    (x : Fin p → LatencySlot V) (v : V) :
    latencyWordStep Φ x (some v) =
      let x' : Fin p → LatencySlot V := match Φ x v with
        | some idx => fun i ↦ if i = idx then .matched else x i
        | none => x
      let tail : LatencySlot V := match Φ x v with
        | some _ => .matched
        | none => .item v
      fun i ↦ if h : i.1 + 1 < p then x' ⟨i.1 + 1, h⟩ else tail := rfl

/-- Iterated evaluation `W^Φ(x, w)` of an arrival word `w : List (Option V)` in the latency
word-profile model. -/
@[expose] def latencyWordEval {p : ℕ} (Φ : (Fin p → LatencySlot V) → V → Option (Fin p))
    (x : Fin p → LatencySlot V) (w : List (Option V)) : Fin p → LatencySlot V :=
  w.foldl (latencyWordStep Φ) x

@[simp]
theorem latencyWordEval_nil {p : ℕ} (Φ : (Fin p → LatencySlot V) → V → Option (Fin p))
    (x : Fin p → LatencySlot V) : latencyWordEval Φ x [] = x := rfl

@[simp]
theorem latencyWordEval_cons {p : ℕ} (Φ : (Fin p → LatencySlot V) → V → Option (Fin p))
    (x : Fin p → LatencySlot V) (a : Option V) (w : List (Option V)) :
    latencyWordEval Φ x (a :: w) = latencyWordEval Φ (latencyWordStep Φ x a) w := rfl

theorem latencyWordEval_append {p : ℕ} (Φ : (Fin p → LatencySlot V) → V → Option (Fin p))
    (x : Fin p → LatencySlot V) (u v : List (Option V)) :
    latencyWordEval Φ x (u ++ v) = latencyWordEval Φ (latencyWordEval Φ x u) v := by
  simp only [latencyWordEval, List.foldl_append]

/-- Reachability of a latency buffer from `emptyLatencyBuffer V p`. -/
def IsReachableLatencyBuffer {p : ℕ} (Φ : (Fin p → LatencySlot V) → V → Option (Fin p))
    (x : Fin p → LatencySlot V) : Prop :=
  ∃ w : List (Option V), latencyWordEval Φ (emptyLatencyBuffer V p) w = x

/-- Admissible matching policy on latency word-profiles (`def:admissible` / `subsec:latency`):
matches `v` with a slot holding a compatible `.item u` whenever one exists, and `none` otherwise.
-/
def IsValidLatencyPolicy (G : SimpleGraph V) (p : ℕ)
    (Φ : (Fin p → LatencySlot V) → V → Option (Fin p)) : Prop :=
  ∀ (x : Fin p → LatencySlot V) (v : V),
    (∀ idx : Fin p, Φ x v = some idx → ∃ u : V, x idx = .item u ∧ G.Adj u v) ∧
      (Φ x v = none → ∀ (idx : Fin p) (u : V), x idx = .item u → ¬ G.Adj u v)

/-- Definitional unfolding of `IsValidLatencyPolicy`. -/
theorem isValidLatencyPolicy_def (G : SimpleGraph V) (p : ℕ)
    (Φ : (Fin p → LatencySlot V) → V → Option (Fin p)) :
    IsValidLatencyPolicy G p Φ =
      ∀ (x : Fin p → LatencySlot V) (v : V),
        (∀ idx : Fin p, Φ x v = some idx → ∃ u : V, x idx = .item u ∧ G.Adj u v) ∧
          (Φ x v = none → ∀ (idx : Fin p) (u : V), x idx = .item u → ¬ G.Adj u v) := by rfl

/-- Equivalence characterization for `IsValidLatencyPolicy`. -/
@[simp]
theorem isValidLatencyPolicy_iff (G : SimpleGraph V) (p : ℕ)
    (Φ : (Fin p → LatencySlot V) → V → Option (Fin p)) :
    IsValidLatencyPolicy G p Φ ↔
      ∀ (x : Fin p → LatencySlot V) (v : V),
        (∀ idx : Fin p, Φ x v = some idx → ∃ u : V, x idx = .item u ∧ G.Adj u v) ∧
          (Φ x v = none → ∀ (idx : Fin p) (u : V), x idx = .item u → ¬ G.Adj u v) := Iff.rfl

/-- Compatible-slot equivalence of latency word-profiles relative to `v : V`. -/
def CompatibleLatencyViewEq (G : SimpleGraph V) {p : ℕ} (v : V)
    (x y : Fin p → LatencySlot V) : Prop :=
  ∀ i : Fin p,
    ((∃ u : V, x i = .item u ∧ G.Adj u v) ∨ (∃ u : V, y i = .item u ∧ G.Adj u v)) → x i = y i

/-- Definitional unfolding of `CompatibleLatencyViewEq`. -/
theorem compatibleLatencyViewEq_def (G : SimpleGraph V) {p : ℕ} (v : V)
    (x y : Fin p → LatencySlot V) :
    CompatibleLatencyViewEq G v x y =
      ∀ i : Fin p,
        ((∃ u : V, x i = .item u ∧ G.Adj u v) ∨ (∃ u : V, y i = .item u ∧ G.Adj u v)) →
          x i = y i := by rfl

/-- If `stripLatency x = stripLatency y`, then `x` and `y` expose the exact same compatible items.
-/
theorem compatibleLatencyViewEq_of_stripLatency_eq (G : SimpleGraph V) {p : ℕ} (v : V)
    {x y : Fin p → LatencySlot V} (hxy : stripLatency x = stripLatency y) :
    CompatibleLatencyViewEq G v x y := by
  intro i hi
  have hi' : stripLatencySlot (x i) = stripLatencySlot (y i) := congrFun hxy i
  rcases hi with ⟨u, hxi, _⟩ | ⟨u, hyi, _⟩
  · rw [hxi] at hi'
    cases hy : y i with
    | item w =>
      rw [hy] at hi'
      simp only [stripLatencySlot_item, Option.some.injEq] at hi'
      simp [hxi, hi']
    | matched => simp [hy] at hi'
    | absent => simp [hy] at hi'
  · rw [hyi] at hi'
    cases hx : x i with
    | item w =>
      rw [hx] at hi'
      simp only [stripLatencySlot_item, Option.some.injEq] at hi'
      simp [hyi, hi']
    | matched => simp [hx] at hi'
    | absent => simp [hx] at hi'

/-- Compatible-only admissibility condition on latency word-profiles: `Φ x v` depends only on the
compatible `.item` slots of `x` (and in particular is invariant under `stripLatency`). -/
def IsCompatibleOnlyLatencyPolicy (G : SimpleGraph V) (p : ℕ)
    (Φ : (Fin p → LatencySlot V) → V → Option (Fin p)) : Prop :=
  ∀ (x y : Fin p → LatencySlot V) (v : V), CompatibleLatencyViewEq G v x y → Φ x v = Φ y v

/-- Definitional unfolding of `IsCompatibleOnlyLatencyPolicy`. -/
theorem isCompatibleOnlyLatencyPolicy_def (G : SimpleGraph V) (p : ℕ)
    (Φ : (Fin p → LatencySlot V) → V → Option (Fin p)) :
    IsCompatibleOnlyLatencyPolicy G p Φ =
      ∀ (x y : Fin p → LatencySlot V) (v : V), CompatibleLatencyViewEq G v x y → Φ x v = Φ y v :=
  by rfl

/-- Equivalence characterization for `IsCompatibleOnlyLatencyPolicy`. -/
@[simp]
theorem isCompatibleOnlyLatencyPolicy_iff (G : SimpleGraph V) (p : ℕ)
    (Φ : (Fin p → LatencySlot V) → V → Option (Fin p)) :
    IsCompatibleOnlyLatencyPolicy G p Φ ↔
      ∀ (x y : Fin p → LatencySlot V) (v : V), CompatibleLatencyViewEq G v x y → Φ x v = Φ y v :=
  Iff.rfl

/-- Any compatible-only latency policy depends on `x` only through `stripLatency x`. -/
theorem IsCompatibleOnlyLatencyPolicy.eq_of_stripLatency_eq {G : SimpleGraph V} {p : ℕ}
    {Φ : (Fin p → LatencySlot V) → V → Option (Fin p)}
    (hcompat : IsCompatibleOnlyLatencyPolicy G p Φ) {x y : Fin p → LatencySlot V}
    (hxy : stripLatency x = stripLatency y) (v : V) : Φ x v = Φ y v :=
  hcompat x y v (compatibleLatencyViewEq_of_stripLatency_eq G v hxy)

/-- Synchronizing word in the latency model (`subsec:latency`, L1715–1718):
`\overset{\circ}{W^Φ(x, w)}` is independent of `x`. -/
def IsSynchronizingLatencyWord {p : ℕ}
    (Φ : (Fin p → LatencySlot V) → V → Option (Fin p)) (w : List (Option V)) : Prop :=
  ∃ z : Fin p → Option V, ∀ x : Fin p → LatencySlot V, stripLatency (latencyWordEval Φ x w) = z

/-- Equivalence characterization for `IsSynchronizingLatencyWord`. -/
@[simp]
theorem isSynchronizingLatencyWord_iff {p : ℕ}
    (Φ : (Fin p → LatencySlot V) → V → Option (Fin p)) (w : List (Option V)) :
    IsSynchronizingLatencyWord Φ w ↔
      ∃ z : Fin p → Option V,
        ∀ x : Fin p → LatencySlot V, stripLatency (latencyWordEval Φ x w) = z := Iff.rfl

/-- Latency compatibility relation (`L1721`): `a` and `b` are adjacent in `G` when both are
present (`some u`, `some v`), and `none` (`-1`) is incompatible with everything. -/
def LatencyCompat (G : SimpleGraph V) (a b : Option V) : Prop :=
  ∃ u v : V, a = some u ∧ b = some v ∧ G.Adj u v

/-- Equivalence characterization for `LatencyCompat`. -/
@[simp]
theorem latencyCompat_iff (G : SimpleGraph V) (a b : Option V) :
    LatencyCompat G a b ↔ ∃ u v : V, a = some u ∧ b = some v ∧ G.Adj u v := Iff.rfl

/-- Strong synchronization condition in the latency model (`L1719–1722`). -/
def IsStronglySynchronizingLatency (G : SimpleGraph V) (p : ℕ) (w : List (Option V)) : Prop :=
  w.length = 2 * p ∧
    ∀ (i : Fin p) (j : Fin (i.1 + 1)) (hi : i.1 < w.length) (hj : p + j.1 < w.length),
      ¬ LatencyCompat G w[i.1] w[p + j.1]

/-- Equivalence characterization for `IsStronglySynchronizingLatency`. -/
@[simp]
theorem isStronglySynchronizingLatency_iff (G : SimpleGraph V) (p : ℕ) (w : List (Option V)) :
    IsStronglySynchronizingLatency G p w ↔
      w.length = 2 * p ∧
        ∀ (i : Fin p) (j : Fin (i.1 + 1)) (hi : i.1 < w.length) (hj : p + j.1 < w.length),
          ¬ LatencyCompat G w[i.1] w[p + j.1] := Iff.rfl

/-- Any word of length `2 * p` whose first `p` entries are `none` (`-1`) is strongly synchronizing
(remark after Prop. 8, L1737). -/
theorem isStronglySynchronizingLatency_of_prefix_none (G : SimpleGraph V) {p : ℕ}
    {w : List (Option V)} (hw : w.length = 2 * p)
    (hpre : ∀ i : Fin p, w[i.1]'(by omega) = none) :
    IsStronglySynchronizingLatency G p w := by
  refine ⟨hw, fun i _ _ _ ⟨u, _, hu, _, _⟩ ↦ ?_⟩
  rw [hpre i] at hu
  cases hu

/-- Any word of length `2 * p` whose last `p` entries are `none` (`-1`) is strongly synchronizing
(remark after Prop. 8, L1737). -/
theorem isStronglySynchronizingLatency_of_suffix_none (G : SimpleGraph V) {p : ℕ}
    {w : List (Option V)} (hw : w.length = 2 * p)
    (hsuf : ∀ j : Fin p, w[p + j.1]'(by omega) = none) :
    IsStronglySynchronizingLatency G p w := by
  refine ⟨hw, fun i j _ _ ⟨_, v, _, hv, _⟩ ↦ ?_⟩
  rw [hsuf ⟨j.1, by omega⟩] at hv
  cases hv

/-- Compatibility graph `latencyGraph G : SimpleGraph (Option V)` obtained by adjoining an
isolated latency vertex `none` to `G`. -/
@[expose] def latencyGraph (G : SimpleGraph V) : SimpleGraph (Option V) where
  Adj a b := match a, b with
    | some u, some v => G.Adj u v
    | _, _ => False
  symm := ⟨fun a b h ↦ by
    cases a <;> cases b
    · exact h
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨fun a h ↦ by
    cases a
    · exact h
    · exact G.loopless.irrefl _ h⟩

/-- Decidable adjacency for `latencyGraph G`. -/
scoped instance instDecidableRelLatencyGraphAdj (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (latencyGraph G).Adj := fun a b ↦
  match a, b with
  | some u, some v => inferInstanceAs (Decidable (G.Adj u v))
  | none, _ => isFalse id
  | some _, none => isFalse id

/-- Adjacency in `latencyGraph G` is equivalent to `LatencyCompat G`. -/
theorem latencyGraph_adj_iff (G : SimpleGraph V) (a b : Option V) :
    (latencyGraph G).Adj a b ↔ LatencyCompat G a b := by
  cases a <;> cases b <;> simp [latencyGraph]

/-- Strong synchronization in the latency model is identical to strong synchronization on
`latencyGraph G`. -/
theorem isStronglySynchronizing_latencyGraph_iff (G : SimpleGraph V) (p : ℕ)
    (w : List (Option V)) :
    IsStronglySynchronizingLatency G p w ↔ IsStronglySynchronizing (latencyGraph G) p w := by
  simp only [isStronglySynchronizingLatency_iff, isStronglySynchronizing_iff, latencyGraph_adj_iff]

/-- First Come First Matched (`FCFM`) policy on latency word-profiles. -/
@[expose] def latencyFCFM (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℕ)
    (x : Fin p → LatencySlot V) (v : V) : Option (Fin p) :=
  fcfmWordPolicy G p (stripLatency x) v

/-- `latencyFCFM` is a valid admissible latency matching policy. -/
theorem isValidLatencyPolicy_fcfm (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℕ) :
    IsValidLatencyPolicy G p (latencyFCFM G p) := by
  intro x v
  have h := (isValidWordPolicy_def G p (fcfmWordPolicy G p)).mp
    (isValidWordPolicy_fcfm G p) (stripLatency x) v
  refine ⟨fun idx hidx ↦ ?_, fun hnone idx u hxu ↦ ?_⟩
  · obtain ⟨u, hxu, hadj⟩ := h.1 idx hidx
    cases hx : x idx with
    | item w =>
      rw [stripLatency_apply, hx, stripLatencySlot_item, Option.some.injEq] at hxu
      exact ⟨w, rfl, hxu ▸ hadj⟩
    | matched => rw [stripLatency_apply, hx] at hxu; cases hxu
    | absent => rw [stripLatency_apply, hx] at hxu; cases hxu
  · exact h.2 hnone idx u (by simp [hxu])

/-- `latencyFCFM` is a compatible-only latency matching policy. -/
theorem isCompatibleOnlyLatencyPolicy_fcfm (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℕ) :
    IsCompatibleOnlyLatencyPolicy G p (latencyFCFM G p) := by
  intro x y v hview
  have hview' : CompatibleViewEq G v (stripLatency x) (stripLatency y) := by
    rw [compatibleViewEq_def]
    intro i hi
    have hi' : (∃ u, x i = .item u ∧ G.Adj u v) ∨ (∃ u, y i = .item u ∧ G.Adj u v) := by
      rcases hi with ⟨u, hxi, hadj⟩ | ⟨u, hyi, hadj⟩
      · left
        cases hx : x i with
        | item w =>
          rw [stripLatency_apply, hx, stripLatencySlot_item, Option.some.injEq] at hxi
          exact ⟨w, rfl, hxi ▸ hadj⟩
        | matched => rw [stripLatency_apply, hx] at hxi; cases hxi
        | absent => rw [stripLatency_apply, hx] at hxi; cases hxi
      · right
        cases hy : y i with
        | item w =>
          rw [stripLatency_apply, hy, stripLatencySlot_item, Option.some.injEq] at hyi
          exact ⟨w, rfl, hyi ▸ hadj⟩
        | matched => rw [stripLatency_apply, hy] at hyi; cases hyi
        | absent => rw [stripLatency_apply, hy] at hyi; cases hyi
    exact congrArg stripLatencySlot (hview i hi')
  exact (isCompatibleOnlyPolicy_def G p (fcfmWordPolicy G p)).mp
    (isCompatibleOnlyPolicy_fcfm G p) (stripLatency x) (stripLatency y) v hview'

end LatencyWordModel

section Proposition10AndAlgo3

variable {V : Type*}

/-- Canonical bijection `LatencySlot V ≃ Option (Option V)` mapping `.item v ↦ some (some v)`,
`.absent ↦ some none`, and `.matched ↦ none`. -/
@[expose] def toOptOptSlot : LatencySlot V ≃ Option (Option V) where
  toFun
    | .item v => some (some v)
    | .absent => some none
    | .matched => none
  invFun
    | some (some v) => .item v
    | some none => .absent
    | none => .matched
  left_inv x := by cases x <;> rfl
  right_inv y := by
    rcases y with _ | (_ | _)
    · rfl
    · rfl
    · rfl

/-- Buffer-level bijection `(Fin p → LatencySlot V) ≃ (Fin p → Option (Option V))`. -/
@[expose] def toOptOptBuffer {p : ℕ} :
    (Fin p → LatencySlot V) ≃ (Fin p → Option (Option V)) where
  toFun x i := toOptOptSlot (x i)
  invFun y i := toOptOptSlot.symm (y i)
  left_inv x := funext fun i ↦ toOptOptSlot.left_inv (x i)
  right_inv y := funext fun i ↦ toOptOptSlot.right_inv (y i)

/-- Induced matching policy on `(Fin p → Option (Option V))` over `Option V`. -/
@[expose] def optOptWordPolicy {p : ℕ} (Φ : (Fin p → LatencySlot V) → V → Option (Fin p))
    (y : Fin p → Option (Option V)) (a : Option V) : Option (Fin p) :=
  match a with
  | some v => Φ (toOptOptBuffer.symm y) v
  | none => none

private lemma toOptOptBuffer_latencyWordStep {p : ℕ}
    (Φ : (Fin p → LatencySlot V) → V → Option (Fin p))
    (x : Fin p → LatencySlot V) (a : Option V) :
    toOptOptBuffer (latencyWordStep Φ x a) =
      wordStep (optOptWordPolicy Φ) (toOptOptBuffer x) a := by
  funext i
  cases a with
  | none =>
    simp only [latencyWordStep_none, wordStep_def, optOptWordPolicy, toOptOptBuffer,
      Equiv.coe_fn_mk]
    by_cases hlt : i.1 + 1 < p <;> simp [hlt, toOptOptSlot]
  | some v =>
    have hphi : optOptWordPolicy Φ (toOptOptBuffer x) (some v) = Φ x v := by
      simp [optOptWordPolicy]
    rw [latencyWordStep_some, wordStep_def]
    dsimp only
    rw [hphi]
    simp only [toOptOptBuffer, Equiv.coe_fn_mk]
    cases Φ x v with
    | none =>
      by_cases hlt : i.1 + 1 < p <;> simp [hlt, toOptOptSlot]
    | some idx =>
      by_cases hlt : i.1 + 1 < p
      · simp only [hlt, ↓reduceDIte]
        by_cases hmi : (⟨i.1 + 1, hlt⟩ : Fin p) = idx <;> simp [hmi, toOptOptSlot]
      · simp [hlt, toOptOptSlot]

private lemma toOptOptBuffer_latencyWordEval {p : ℕ}
    (Φ : (Fin p → LatencySlot V) → V → Option (Fin p))
    (x : Fin p → LatencySlot V) (w : List (Option V)) :
    toOptOptBuffer (latencyWordEval Φ x w) =
      wordEval (optOptWordPolicy Φ) (toOptOptBuffer x) w := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    rw [latencyWordEval_cons, wordEval_cons, ← toOptOptBuffer_latencyWordStep, ih]

private lemma optOptWordPolicy_isCompatibleOnly {G : SimpleGraph V} {p : ℕ}
    {Φ : (Fin p → LatencySlot V) → V → Option (Fin p)}
    (hcompat : IsCompatibleOnlyLatencyPolicy G p Φ) :
    IsCompatibleOnlyPolicy (latencyGraph G) p (optOptWordPolicy Φ) := by
  rw [isCompatibleOnlyPolicy_def]
  intro y₁ y₂ a hview
  cases a with
  | none => rfl
  | some v =>
    refine hcompat (toOptOptBuffer.symm y₁) (toOptOptBuffer.symm y₂) v ?_
    rw [compatibleLatencyViewEq_def]
    intro i hi
    have hi' : (∃ w : Option V, y₁ i = some w ∧ (latencyGraph G).Adj w (some v)) ∨
        (∃ w : Option V, y₂ i = some w ∧ (latencyGraph G).Adj w (some v)) := by
      rcases hi with ⟨u, h1, hadj⟩ | ⟨u, h2, hadj⟩
      · left
        have hy1 : y₁ i = some (some u) :=
          (toOptOptSlot.apply_symm_apply (y₁ i)).symm.trans (congrArg toOptOptSlot h1)
        exact ⟨some u, hy1, hadj⟩
      · right
        have hy2 : y₂ i = some (some u) :=
          (toOptOptSlot.apply_symm_apply (y₂ i)).symm.trans (congrArg toOptOptSlot h2)
        exact ⟨some u, hy2, hadj⟩
    have hy_eq : y₁ i = y₂ i := (compatibleViewEq_def _ _ _ _).mp hview i hi'
    simp [toOptOptBuffer, hy_eq]

private lemma optOptWordPolicy_latencyFCFM (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℕ) :
    optOptWordPolicy (latencyFCFM G p) = fcfmWordPolicy (latencyGraph G) p := by
  funext y a
  cases a with
  | none =>
    dsimp only [optOptWordPolicy]
    rw [fcfmWordPolicy_def]
    symm
    rw [List.find?_eq_none]
    intro i _
    cases y i <;> simp [latencyGraph]
  | some v =>
    dsimp only [optOptWordPolicy, latencyFCFM]
    rw [fcfmWordPolicy_def, fcfmWordPolicy_def]
    congr 1
    funext i
    rcases hyi : y i with _ | (_ | u)
    · simp [toOptOptBuffer, toOptOptSlot, stripLatency_apply, hyi]
    · simp [toOptOptBuffer, toOptOptSlot, stripLatency_apply, hyi]
      simp [latencyGraph]
    · simp [toOptOptBuffer, toOptOptSlot, stripLatency_apply, hyi]
      simp [latencyGraph]

/-- **Repaired Proposition 8 (`theosync`, forward direction — full coalescence)**: under
`IsCompatibleOnlyLatencyPolicy G p Φ`, any strongly synchronizing latency word `w` resets the
latency buffer to `latencyWordEval Φ (emptyLatencyBuffer V p) (w.drop p)` regardless of `x`. -/
theorem latencyWordEval_eq_emptyLatencyBuffer_of_isStronglySynchronizingLatency
    {G : SimpleGraph V} {p : ℕ} {Φ : (Fin p → LatencySlot V) → V → Option (Fin p)}
    (hcompat : IsCompatibleOnlyLatencyPolicy G p Φ)
    {w : List (Option V)} (hs : IsStronglySynchronizingLatency G p w)
    (x : Fin p → LatencySlot V) :
    latencyWordEval Φ x w = latencyWordEval Φ (emptyLatencyBuffer V p) (w.drop p) := by
  have hs' : IsStronglySynchronizing (latencyGraph G) p w :=
    (isStronglySynchronizing_latencyGraph_iff G p w).mp hs
  have heq := wordEval_eq_emptyBuffer_of_isStronglySynchronizing
    (optOptWordPolicy_isCompatibleOnly hcompat) hs' (toOptOptBuffer x)
  have h0 : toOptOptBuffer (emptyLatencyBuffer V p) = emptyBuffer (Option V) p := by
    funext i; rfl
  rw [← h0, ← toOptOptBuffer_latencyWordEval, ← toOptOptBuffer_latencyWordEval] at heq
  exact toOptOptBuffer.injective heq

/-- **Repaired Proposition 8 (`theosync`, forward direction)**: under
`IsCompatibleOnlyLatencyPolicy G p Φ`, every strongly synchronizing latency word is
synchronizing. -/
theorem theosync_forward {G : SimpleGraph V} {p : ℕ}
    {Φ : (Fin p → LatencySlot V) → V → Option (Fin p)}
    (hcompat : IsCompatibleOnlyLatencyPolicy G p Φ)
    {w : List (Option V)} (hs : IsStronglySynchronizingLatency G p w) :
    IsSynchronizingLatencyWord Φ w :=
  ⟨stripLatency (latencyWordEval Φ (emptyLatencyBuffer V p) (w.drop p)), fun x ↦
    congrArg stripLatency
      (latencyWordEval_eq_emptyLatencyBuffer_of_isStronglySynchronizingLatency hcompat hs x)⟩

private lemma latencyWordEval_take_prefix_absent {G : SimpleGraph V} {p : ℕ}
    {Φ : (Fin p → LatencySlot V) → V → Option (Fin p)}
    (hval : IsValidLatencyPolicy G p Φ)
    (y : Fin p → LatencySlot V) (u : List (Option V)) (hu : u.length = p) :
    ∀ k ≤ p, ∀ i : Fin p, p ≤ i.1 + k → ∀ hi_len : i.1 + k - p < u.length,
      (u[i.1 + k - p] = none → latencyWordEval Φ y (u.take k) i = .absent) ∧
      (∀ v : V, u[i.1 + k - p] = some v →
        latencyWordEval Φ y (u.take k) i = .item v ∨
          latencyWordEval Φ y (u.take k) i = .matched) := by
  intro k hk
  induction k with
  | zero =>
    intro i hi _
    exact (by omega : False).elim
  | succ k ih =>
    intro i hi hi_len
    have hk_lt : k < u.length := by omega
    have htake : u.take (k + 1) = u.take k ++ [u[k]] := List.take_succ_eq_append_getElem hk_lt
    rw [htake, latencyWordEval_append, latencyWordEval_cons, latencyWordEval_nil]
    set z := latencyWordEval Φ y (u.take k)
    by_cases hlt : i.1 + 1 < p
    · have hi' : p ≤ (i.1 + 1) + k := by omega
      have hi'_len : (i.1 + 1) + k - p < u.length := by omega
      have hidx_eq : i.1 + (k + 1) - p = (i.1 + 1) + k - p := by omega
      have ih' := ih (by omega) ⟨i.1 + 1, hlt⟩ hi' hi'_len
      cases huk : u[k] with
      | none =>
        rw [latencyWordStep_none]
        simp only [hlt, ↓reduceDIte]
        exact ⟨fun hn ↦ ih'.1 (by simpa [hidx_eq] using hn),
          fun v hv ↦ ih'.2 v (by simpa [hidx_eq] using hv)⟩
      | some a =>
        rw [latencyWordStep_some]
        dsimp only
        simp only [hlt, ↓reduceDIte]
        cases hphi : Φ z a with
        | none =>
          exact ⟨fun hn ↦ ih'.1 (by simpa [hidx_eq] using hn),
            fun v hv ↦ ih'.2 v (by simpa [hidx_eq] using hv)⟩
        | some idx =>
          have hitem : ∃ u₀ : V, z idx = .item u₀ ∧ G.Adj u₀ a := (hval z a).1 idx hphi
          constructor
          · intro hn
            have habs : z ⟨i.1 + 1, hlt⟩ = .absent := ih'.1 (by simpa [hidx_eq] using hn)
            have hne : (⟨i.1 + 1, hlt⟩ : Fin p) ≠ idx := by
              rintro rfl
              obtain ⟨u₀, hu₀, _⟩ := hitem
              rw [habs] at hu₀
              cases hu₀
            simp [hne, habs]
          · intro v hv
            by_cases hmi : (⟨i.1 + 1, hlt⟩ : Fin p) = idx
            · right; simp [hmi]
            · simp only [hmi, ↓reduceIte]
              exact ih'.2 v (by simpa [hidx_eq] using hv)
    · have hik : i.1 + (k + 1) - p = k := by omega
      simp_rw [hik]
      cases huk : u[k] with
      | none =>
        rw [latencyWordStep_none]
        simp only [hlt, ↓reduceDIte]
        constructor
        · intro _; trivial
        · intro v hv; cases hv
      | some a =>
        rw [latencyWordStep_some]
        dsimp only
        simp only [hlt, ↓reduceDIte]
        cases hphi : Φ z a with
        | none =>
          constructor
          · intro hn; cases hn
          · intro v hv; cases hv; left; rfl
        | some idx =>
          constructor
          · intro hn; cases hn
          · intro v _; right; rfl

private lemma latencyWordEval_eq_of_stripLatency_eq {G : SimpleGraph V} {p : ℕ}
    {Φ : (Fin p → LatencySlot V) → V → Option (Fin p)}
    (hval : IsValidLatencyPolicy G p Φ) {w : List (Option V)} (hw : p ≤ w.length)
    {x₁ x₂ : Fin p → LatencySlot V}
    (hstrip : stripLatency (latencyWordEval Φ x₁ w) = stripLatency (latencyWordEval Φ x₂ w)) :
    latencyWordEval Φ x₁ w = latencyWordEval Φ x₂ w := by
  have hsplit : w = w.take (w.length - p) ++ w.drop (w.length - p) :=
    (List.take_append_drop (w.length - p) w).symm
  let u := w.drop (w.length - p)
  have hu_len : u.length = p := by simp [u, List.length_drop]; omega
  have htake : u.take p = u := List.take_of_length_le hu_len.le
  funext i
  have heval : ∀ x : Fin p → LatencySlot V,
      latencyWordEval Φ x w = latencyWordEval Φ (latencyWordEval Φ x (w.take (w.length - p)))
        (u.take p) := fun x ↦ by
    conv_lhs => rw [hsplit, latencyWordEval_append]
    rw [htake]
  have h1 := latencyWordEval_take_prefix_absent hval (latencyWordEval Φ x₁ (w.take (w.length - p)))
    u hu_len p le_rfl i (by omega) (by omega)
  have h2 := latencyWordEval_take_prefix_absent hval (latencyWordEval Φ x₂ (w.take (w.length - p)))
    u hu_len p le_rfl i (by omega) (by omega)
  rw [← heval x₁] at h1
  rw [← heval x₂] at h2
  have hs := congrFun hstrip i
  simp only [stripLatency_apply] at hs
  cases hu : u[i.1 + p - p]'(by omega) with
  | none => exact (h1.1 hu).trans (h2.1 hu).symm
  | some v =>
    rcases h1.2 v hu with ha | ha <;> rcases h2.2 v hu with hb | hb
    · exact ha.trans hb.symm
    · rw [ha, hb] at hs; simp at hs
    · rw [ha, hb] at hs; simp at hs
    · exact ha.trans hb.symm

/-- **Proposition 8 (`theosync`, `FCFM` converse)**: under `latencyFCFM G p`, every synchronizing
latency word `w` of length `2 * p` is strongly synchronizing. -/
theorem theosync_converse (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℕ)
    {w : List (Option V)} (hw : w.length = 2 * p)
    (hsync : IsSynchronizingLatencyWord (latencyFCFM G p) w) :
    IsStronglySynchronizingLatency G p w := by
  rw [isSynchronizingLatencyWord_iff] at hsync
  obtain ⟨z, hz⟩ := hsync
  rw [isStronglySynchronizing_latencyGraph_iff, thm_fcfm (latencyGraph G) p hw,
    isSynchronizingWord_iff, ← optOptWordPolicy_latencyFCFM G p]
  refine ⟨toOptOptBuffer (latencyWordEval (latencyFCFM G p) (emptyLatencyBuffer V p) w), fun y ↦ ?_⟩
  have heq := latencyWordEval_eq_of_stripLatency_eq (isValidLatencyPolicy_fcfm G p)
    (by omega : p ≤ w.length)
    ((hz (toOptOptBuffer.symm y)).trans (hz (emptyLatencyBuffer V p)).symm)
  rw [← toOptOptBuffer.apply_symm_apply y, ← toOptOptBuffer_latencyWordEval]
  exact congrArg toOptOptBuffer heq

/-- **Combined Proposition 8 (`theosync`) under `FCFM`**: a latency word `w` of length `2 * p` is
strongly synchronizing iff it is synchronizing for `latencyFCFM G p`. -/
theorem theosync_fcfm (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℕ)
    {w : List (Option V)} (hw : w.length = 2 * p) :
    IsStronglySynchronizingLatency G p w ↔ IsSynchronizingLatencyWord (latencyFCFM G p) w :=
  ⟨theosync_forward (isCompatibleOnlyLatencyPolicy_fcfm G p), theosync_converse G p hw⟩

/-- Lifted `(p4Graph, 3)` counterexample policy on latency word-profiles: factors through
`stripLatency`, yet inspects incompatible `.item` slots. -/
@[expose] def p4LatencyCounterPolicy (x : Fin 3 → LatencySlot (Fin 4)) (v : Fin 4) :
    Option (Fin 3) :=
  p4CounterPolicy (stripLatency x) v

/-- Lifted counterexample word `[some 0, some 0, some 3, some 0, some 0, some 1]` on
`Option (Fin 4)`. -/
@[expose] def p4LatencyCounterWord : List (Option (Fin 4)) :=
  p4CounterWord.map some

private lemma stripLatency_latencyWordStep_p4 (x : Fin 3 → LatencySlot (Fin 4)) (v : Fin 4) :
    stripLatency (latencyWordStep p4LatencyCounterPolicy x (some v)) =
      wordStep p4CounterPolicy (stripLatency x) v := by
  funext i
  rw [stripLatency_apply, latencyWordStep_some, wordStep_def]
  dsimp only [p4LatencyCounterPolicy]
  by_cases hlt : i.1 + 1 < 3
  · simp only [hlt, ↓reduceDIte]
    cases p4CounterPolicy (stripLatency x) v with
    | none => rfl
    | some idx =>
      by_cases hmi : (⟨i.1 + 1, hlt⟩ : Fin 3) = idx <;> simp [hmi]
  · simp only [hlt, ↓reduceDIte]
    cases p4CounterPolicy (stripLatency x) v <;> rfl

private lemma stripLatency_latencyWordEval_p4 (x : Fin 3 → LatencySlot (Fin 4)) (w : List (Fin 4)) :
    stripLatency (latencyWordEval p4LatencyCounterPolicy x (w.map some)) =
      wordEval p4CounterPolicy (stripLatency x) w := by
  induction w generalizing x with
  | nil => rfl
  | cons v w ih =>
    simp only [List.map_cons, latencyWordEval_cons, wordEval_cons]
    rw [ih, stripLatency_latencyWordStep_p4]

/-- **Refutation of literal Proposition 8 (`theosync`, forward direction) for arbitrary
Definition-6 admissible latency policies**: on `(p4Graph, 3)`, `p4LatencyCounterPolicy` is valid
and `p4LatencyCounterWord` is strongly synchronizing, yet produces distinct stripped outputs from
two reachable latency buffers `emptyLatencyBuffer` and `latencyWordStep ... (some 2)`. -/
theorem not_theosync_general_admissible :
    IsValidLatencyPolicy p4Graph 3 p4LatencyCounterPolicy ∧
      IsStronglySynchronizingLatency p4Graph 3 p4LatencyCounterWord ∧
      ∃ x₁ x₂ : Fin 3 → LatencySlot (Fin 4),
        IsReachableLatencyBuffer p4LatencyCounterPolicy x₁ ∧
        IsReachableLatencyBuffer p4LatencyCounterPolicy x₂ ∧
        stripLatency (latencyWordEval p4LatencyCounterPolicy x₁ p4LatencyCounterWord) ≠
          stripLatency (latencyWordEval p4LatencyCounterPolicy x₂ p4LatencyCounterWord) ∧
        ¬ IsSynchronizingLatencyWord p4LatencyCounterPolicy p4LatencyCounterWord := by
  obtain ⟨hval, hs, _, _, _, _, _, _⟩ := not_thm_sufficient_general_admissible
  have hval_lat : IsValidLatencyPolicy p4Graph 3 p4LatencyCounterPolicy := by
    intro x v
    have h := (isValidWordPolicy_def p4Graph 3 p4CounterPolicy).mp hval (stripLatency x) v
    refine ⟨fun idx hidx ↦ ?_, fun hnone idx u hxu ↦ ?_⟩
    · obtain ⟨u, hxu, hadj⟩ := h.1 idx hidx
      cases hx : x idx with
      | item w =>
        rw [stripLatency_apply, hx, stripLatencySlot_item, Option.some.injEq] at hxu
        exact ⟨w, rfl, hxu ▸ hadj⟩
      | matched => rw [stripLatency_apply, hx] at hxu; cases hxu
      | absent => rw [stripLatency_apply, hx] at hxu; cases hxu
    · exact h.2 hnone idx u (by simp [hxu])
  have hs_lat : IsStronglySynchronizingLatency p4Graph 3 p4LatencyCounterWord := by
    rw [isStronglySynchronizing_iff] at hs
    rw [isStronglySynchronizingLatency_iff]
    refine ⟨by simp [p4LatencyCounterWord, hs.1], fun i j hi hj ⟨u, v, hu, hv, hadj⟩ ↦ ?_⟩
    simp only [p4LatencyCounterWord, List.getElem_map, Option.some.injEq] at hu hv
    subst hu; subst hv
    exact hs.2 i j (by simpa [p4LatencyCounterWord] using hi)
      (by simpa [p4LatencyCounterWord] using hj) hadj
  let x₁ : Fin 3 → LatencySlot (Fin 4) := emptyLatencyBuffer (Fin 4) 3
  let x₂ : Fin 3 → LatencySlot (Fin 4) :=
    latencyWordStep p4LatencyCounterPolicy (emptyLatencyBuffer (Fin 4) 3) (some 2)
  have hne : stripLatency (latencyWordEval p4LatencyCounterPolicy x₁ p4LatencyCounterWord) ≠
      stripLatency (latencyWordEval p4LatencyCounterPolicy x₂ p4LatencyCounterWord) := by
    rw [p4LatencyCounterWord, stripLatency_latencyWordEval_p4, stripLatency_latencyWordEval_p4]
    have hx1 : stripLatency x₁ = emptyBuffer (Fin 4) 3 := rfl
    have hx2 : stripLatency x₂ = wordStep p4CounterPolicy (emptyBuffer (Fin 4) 3) 2 :=
      stripLatency_latencyWordStep_p4 _ 2
    rw [hx1, hx2]
    intro heq
    have hc : wordEval p4CounterPolicy (emptyBuffer (Fin 4) 3) p4CounterWord 1 =
        wordEval p4CounterPolicy (wordStep p4CounterPolicy (emptyBuffer (Fin 4) 3) 2)
          p4CounterWord 1 := congrFun heq 1
    exact (by decide :
      wordEval p4CounterPolicy (emptyBuffer (Fin 4) 3) p4CounterWord 1 ≠
        wordEval p4CounterPolicy (wordStep p4CounterPolicy (emptyBuffer (Fin 4) 3) 2)
          p4CounterWord 1) hc
  refine ⟨hval_lat, hs_lat, x₁, x₂, ⟨[], rfl⟩, ⟨[some 2], rfl⟩, hne, ?_⟩
  rintro ⟨z, hz⟩
  exact hne ((hz x₁).trans (hz x₂).symm)

/-- Under `IsCompatibleOnlyLatencyPolicy G p Φ`, the last-`2p` arrival window SRS
`tildeG (Option V) p` controls `latencyWordStep Φ` over any family `b` of strongly synchronizing
latency words. -/
theorem isControlledBy_latencyWordStep_tildeG {G : SimpleGraph V} {p : ℕ}
    {Φ : (Fin p → LatencySlot V) → V → Option (Fin p)}
    (hcompat : IsCompatibleOnlyLatencyPolicy G p Φ) {q : ℕ} (b : Fin q → tildeY (Option V) p)
    (hb : ∀ i : Fin q, IsStronglySynchronizingLatency G p (b i).1) :
    IsControlledBy (latencyWordStep Φ) (tildeG (Option V) p)
      (fun i ↦ latencyWordEval Φ (emptyLatencyBuffer V p) ((b i).1.drop p))
      b (tildeYEmpty (Option V) p) := by
  have hbi_opt : ∀ i : Fin q, IsStronglySynchronizing (latencyGraph G) p (b i).1 :=
    fun i ↦ (isStronglySynchronizing_latencyGraph_iff G p _).mp (hb i)
  have hctrl := isControlledBy_wordStep_tildeG (optOptWordPolicy_isCompatibleOnly hcompat) b hbi_opt
  rw [isControlledBy_iff]
  intro v
  rw [isControlledByAt_iff]
  intro i k n hhit x
  have heval := (isControlledByAt_iff _ _ _ _ _ _).mp
    ((isControlledBy_iff _ _ _ _ _).mp hctrl v) i k n hhit (toOptOptBuffer x)
  have hs_n : ∀ (m : ℕ) (z : Fin p → LatencySlot V),
      toOptOptBuffer (srsStepN (latencyWordStep Φ) v k m z) =
        srsStepN (wordStep (optOptWordPolicy Φ)) v k m (toOptOptBuffer z) := by
    intro m z
    induction m with
    | zero => simp only [srsStepN_zero]
    | succ m ih =>
      rw [srsStepN_succ, srsStepN_succ, toOptOptBuffer_latencyWordStep, ih]
  have hs_0 : toOptOptBuffer (emptyLatencyBuffer V p) = emptyBuffer (Option V) p := by
    funext j; rfl
  rw [← hs_n, ← hs_0, ← toOptOptBuffer_latencyWordEval] at heval
  exact toOptOptBuffer.injective heval

/-- Measurability of `Function.uncurry (latencyWordStep Φ)` for finite `V`. -/
theorem measurable_uncurry_latencyWordStep [Finite V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {p : ℕ} (Φ : (Fin p → LatencySlot V) → V → Option (Fin p)) :
    Measurable (Function.uncurry (latencyWordStep Φ)) := by
  let : Fintype V := Fintype.ofFinite V
  have hsing_opt : MeasurableSingletonClass (Option V) := by
    refine ⟨fun x ↦ ?_⟩
    cases x with
    | none => exact Option.measurableSet_none
    | some v =>
      rw [show ({some v} : Set (Option V)) = some '' ({v} : Set V) by ext; simp]
      exact Option.measurableEmbedding_some.measurableSet_image.mpr (measurableSet_singleton v)
  have hsing_prod : MeasurableSingletonClass ((Fin p → LatencySlot V) × Option V) := by
    refine ⟨fun q ↦ ?_⟩
    rw [show ({q} : Set ((Fin p → LatencySlot V) × Option V)) = ({q.1} ×ˢ {q.2}) by
      ext ⟨a, b⟩; simp [Prod.ext_iff]]
    exact (measurableSet_singleton q.1).prod (measurableSet_singleton q.2)
  exact measurable_of_countable _

/-- **Algorithm 3 in the latency model (`L1735`, repaired under `IsCompatibleOnlyLatencyPolicy`)**:
for any finite graph `G`, `p ≥ 1`, compatible-only latency policy `Φ`, and arrival law `μ` on
`Option V`, `srsKernel (latencyWordStep Φ) _ μ` is unichain with a unique stationary law `π`, and
Algorithm 3 (and Algorithm 1) with `strongSynchroEnum (latencyGraph G) p` terminates a.s. and
samples from `π`. -/
theorem prop_latency_algo3 [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) (p : ℕ) [NeZero p]
    {Φ : (Fin p → LatencySlot V) → V → Option (Fin p)}
    (hcompat : IsCompatibleOnlyLatencyPolicy G p Φ)
    (μ : Measure (Option V)) [IsProbabilityMeasure μ] :
    let κ := srsKernel (latencyWordStep Φ) (measurable_uncurry_latencyWordStep Φ) μ
    let b := strongSynchroEnum (latencyGraph G) p
    let a : Fin (strongSynchroCount (latencyGraph G) p) → (Fin p → LatencySlot V) :=
      fun i ↦ latencyWordEval Φ (emptyLatencyBuffer V p) ((b i).1.drop p)
    ∃ hU : IsUnichainKernel κ,
      (∃ z : Fin p → LatencySlot V, κ.IsPositiveRecurrent z) ∧
      (∀ z ∈ hU.uniqueClosedClass, κ.IsPositiveRecurrent z) ∧
      twoSidedIID μ {v | Algo1Terminates (tildeG (Option V) p) b (tildeYEmpty (Option V) p) v} =
        1 ∧
      twoSidedIID μ {v | Algo3Terminates p (tildeG (Option V) p) b (tildeYEmpty (Option V) p) v} =
        1 ∧
      algo3Output p (latencyWordStep Φ) (tildeG (Option V) p) a b
          (tildeYEmpty (Option V) p) (emptyLatencyBuffer V p) =ᵐ[twoSidedIID μ]
        algo1Output (latencyWordStep Φ) (tildeG (Option V) p) a b
          (tildeYEmpty (Option V) p) (emptyLatencyBuffer V p) ∧
      ∃ π : Measure (Fin p → LatencySlot V),
        IsProbabilityMeasure π ∧ κ.Invariant π ∧
        (∀ π' : Measure (Fin p → LatencySlot V),
          IsProbabilityMeasure π' → κ.Invariant π' → π' = π) ∧
        HasLaw (algo1Output (latencyWordStep Φ) (tildeG (Option V) p) a b
          (tildeYEmpty (Option V) p) (emptyLatencyBuffer V p)) π (twoSidedIID μ) ∧
        HasLaw (algo3Output p (latencyWordStep Φ) (tildeG (Option V) p) a b
          (tildeYEmpty (Option V) p) (emptyLatencyBuffer V p)) π (twoSidedIID μ) := by
  intro κ b a
  have hsing_opt : MeasurableSingletonClass (Option V) := by
    refine ⟨fun x ↦ ?_⟩
    cases x with
    | none => exact Option.measurableSet_none
    | some v =>
      rw [show ({some v} : Set (Option V)) = some '' ({v} : Set V) by ext; simp]
      exact Option.measurableEmbedding_some.measurableSet_image.mpr (measurableSet_singleton v)
  have hsing_tilde : MeasurableSingletonClass (tildeY (Option V) p × Option V) := by
    refine ⟨fun q ↦ ?_⟩
    rw [show ({q} : Set (tildeY (Option V) p × Option V)) = ({q.1} ×ˢ {q.2}) by
      ext ⟨u, v⟩; simp [Prod.ext_iff]]
    exact (measurableSet_singleton q.1).prod (measurableSet_singleton q.2)
  have hf : Measurable (Function.uncurry (latencyWordStep Φ)) :=
    measurable_uncurry_latencyWordStep Φ
  have hg : Measurable (Function.uncurry (tildeG (Option V) p)) := measurable_of_countable _
  have hctrl := isControlledBy_latencyWordStep_tildeG hcompat b fun i ↦
    (isStronglySynchronizing_latencyGraph_iff G p _).mpr
      (isStronglySynchronizing_strongSynchroEnum (latencyGraph G) p i)
  have hrec : ∃ i : Fin (strongSynchroCount (latencyGraph G) p), twoSidedIID μ
      {v | srsHittingSteps (tildeG (Option V) p) v (b i) 0 (tildeYEmpty (Option V) p) < ⊤} = 1 := by
    have hnone_pos : ∃ u₀ : Option V, 0 < μ {u₀} := by
      have hsum : ∑ u : Option V, μ {u} = 1 := by
        rw [← measure_biUnion_finset (fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr h)
          (fun _ _ ↦ measurableSet_singleton _),
          show (⋃ u ∈ (Finset.univ : Finset (Option V)), ({u} : Set (Option V))) = Set.univ from
            by ext x; simp,
          measure_univ]
      by_contra hall; push Not at hall
      have h0 : ∀ u : Option V, μ {u} = 0 := fun u ↦ le_antisymm (hall u) zero_le
      simp [h0] at hsum
    obtain ⟨u₀, hu₀⟩ := hnone_pos
    let w₁ : tildeY (Option V) p := tildeY.mk (List.replicate (2 * p) u₀) (by simp)
    have hs1 : IsStronglySynchronizing (latencyGraph G) p w₁.1 :=
      isStronglySynchronizing_replicate (latencyGraph G) p u₀
    obtain ⟨i₁, hi₁⟩ := exists_strongSynchroEnum_eq (latencyGraph G) p hs1
    refine ⟨i₁, ?_⟩
    rw [show b i₁ = w₁ from hi₁]
    exact twoSidedIID_srsHittingSteps_tildeG_lt_top p μ w₁ (by simp [w₁])
      fun u hu ↦ (List.eq_of_mem_replicate hu) ▸ hu₀
  have ht1 := twoSidedIID_algo1Terminates_eq_one hg μ hrec
  have ht3 := twoSidedIID_algo3Terminates_eq_one hg p μ hrec
  have hae : algo3Output p (latencyWordStep Φ) (tildeG (Option V) p) a b
      (tildeYEmpty (Option V) p) (emptyLatencyBuffer V p) =ᵐ[twoSidedIID μ]
      algo1Output (latencyWordStep Φ) (tildeG (Option V) p) a b
        (tildeYEmpty (Option V) p) (emptyLatencyBuffer V p) := by
    filter_upwards
      [ae_iff.mpr ((prob_compl_eq_zero_iff (measurableSet_algo1Terminates hg b _)).mpr ht1),
       ae_iff.mpr ((prob_compl_eq_zero_iff (measurableSet_algo3Terminates hg p b _)).mpr ht3)]
      with v hv1 hv3
    exact algo3Output_eq_algo1Output ((isControlledBy_iff _ _ _ _ _).mp hctrl v) hv1 hv3
  let π₀ := algo1OutputLaw (latencyWordStep Φ) (tildeG (Option V) p) a b
    (tildeYEmpty (Option V) p) (emptyLatencyBuffer V p) μ
  have hprob0 := isProbabilityMeasure_algo1OutputLaw hf hg a b
    (tildeYEmpty (Option V) p) (emptyLatencyBuffer V p) μ
  have hinv0 := invariant_algo1OutputLaw hf hg (emptyLatencyBuffer V p) μ hctrl hrec
  have hU : IsUnichainKernel κ :=
    (isUnichainKernel_iff_existsUnique_invariant_probabilityMeasure κ).mpr
      ⟨π₀, ⟨hprob0, hinv0⟩, fun _ ⟨_, hinv'⟩ ↦
        eq_algo1OutputLaw_of_invariant hf hg (emptyLatencyBuffer V p) μ hctrl hrec hinv'⟩
  have hpos_mem : ∀ z ∈ hU.uniqueClosedClass, κ.IsPositiveRecurrent z :=
    fun _ hz ↦ hU.isPositiveRecurrent_of_mem_uniqueClosedClass hz
  obtain ⟨z₀, hz₀⟩ := hU.nonempty_uniqueClosedClass
  have hlaw1 : HasLaw (algo1Output (latencyWordStep Φ) (tildeG (Option V) p) a b
      (tildeYEmpty (Option V) p) (emptyLatencyBuffer V p)) π₀ (twoSidedIID μ) :=
    ⟨(measurable_algo1Output hf hg a b (tildeYEmpty (Option V) p)
      (emptyLatencyBuffer V p)).aemeasurable, (algo1OutputLaw_def _ _ _ _ _ _ _).symm⟩
  refine ⟨hU, ⟨z₀, hpos_mem z₀ hz₀⟩, hpos_mem, ht1, ht3, hae, π₀, hprob0, hinv0,
    fun _ _ hinv' ↦
      eq_algo1OutputLaw_of_invariant hf hg (emptyLatencyBuffer V p) μ hctrl hrec hinv',
    hlaw1, ⟨hlaw1.aemeasurable.congr hae.symm, (Measure.map_congr hae).trans hlaw1.map_eq⟩⟩

end Proposition10AndAlgo3

end Papers.arxiv_2202_09341
