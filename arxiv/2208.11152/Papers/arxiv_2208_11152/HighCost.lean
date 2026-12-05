module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huacheng Yu, "Strong XOR Lemma for
   Communication with Bounded Rounds", arXiv:2208.11152, https://arxiv.org/abs/2208.11152.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_11152.InductionSetup
public import Papers.arxiv_2208_11152.ResolveEvent
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# High-Cost Case of the Induction Step (`high_cost.tex`)

This module formalizes Section 6.2 (`high_cost.tex:1-254`) of Huacheng Yu, *Strong XOR Lemma for
Communication with Bounded Rounds* (`arXiv:2208.11152`), together with the shared parameter
constant `cMain`, the five-way partition of `(X_k, Y_{<k}, M)` into `S_high_theta`, `S_high_chiA`,
`S_high_chiB`, `S_good`, and `S_low_prob`, and the event-resolution bridge turning a resolved
sub-event `G_b` of `π_{<k}` into a new `(k - 1)`-copy protocol and rectangle event:

* `cMain`: explicit constant `8192` satisfying every asymptotic requirement of Sections 4 and 6.
* `InductionTarget`: conclusion predicate of Lemma `lem_induction` (`setup.tex:136-141`).
* `resolve_piLt_bridge`: common bridge shared by `lem_high_cost` and `lem_low_cost`.
* `cl_high_cost` and `lem_high_cost` (`high_cost.tex:100-254`).
-/

public section

namespace Papers.arxiv_2208_11152

open Finset Cslib.Probability
open scoped BigOperators ENNReal

/-! ### Explicit Constant `cMain` and Parameter Inequalities -/

section ParamBounds

/-- Explicit sufficiently large constant `c` used throughout Sections 4 and 6 (`intro.tex:68`,
`setup.tex:30`, `high_cost.tex:208`, `low_cost.tex:188`, `proof_induction.tex:62`). -/
@[expose] def cMain : ℝ := 8192

/-- Numerical value of `cMain`. -/
theorem cMain_eq : cMain = 8192 := by rfl

/-- For `r ≥ 2` and `0 < α < r ^ (-cMain * r)`, we have `α < 1`. -/
theorem cMain_alpha_lt_one {r : ℕ} (hr : 2 ≤ r) {α : ℝ}
    (hα_ub : α < (r : ℝ) ^ (-(cMain * (r : ℝ)))) : α < 1 := by
  have hr1 : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 1 < r)
  have hexp : -(cMain * (r : ℝ)) < 0 := by
    have hr0 : (0 : ℝ) < (r : ℝ) := by positivity
    unfold cMain; nlinarith
  have hlt1 : (r : ℝ) ^ (-(cMain * (r : ℝ))) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hr1 hexp
  exact hα_ub.trans hlt1

/-- `log₂(1 / α) > cMain * r * log₂ r` whenever `r ≥ 2` and `0 < α < r ^ (-cMain * r)`. -/
theorem cMain_log_alpha_gt {r : ℕ} (hr : 2 ≤ r) {α : ℝ} (hα0 : 0 < α)
    (hα_ub : α < (r : ℝ) ^ (-(cMain * (r : ℝ)))) :
    cMain * (r : ℝ) * Real.logb 2 (r : ℝ) < Real.logb 2 (1 / α) := by
  have hr0 : (0 : ℝ) < (r : ℝ) := by positivity
  have h1 : (r : ℝ) ^ (cMain * (r : ℝ)) < 1 / α := by
    rw [lt_div_iff₀ hα0]
    have hmul : α * (r : ℝ) ^ (cMain * (r : ℝ)) <
        (r : ℝ) ^ (-(cMain * (r : ℝ))) * (r : ℝ) ^ (cMain * (r : ℝ)) :=
      mul_lt_mul_of_pos_right hα_ub (Real.rpow_pos_of_pos hr0 _)
    rw [← Real.rpow_add hr0, neg_add_cancel, Real.rpow_zero] at hmul
    linarith
  have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (Real.rpow_pos_of_pos hr0 _) h1
  rwa [Real.logb_rpow_eq_mul_logb_of_pos hr0] at hlog

/-- Numerical lower bound `16384 < log₂(1 / α)` for `r ≥ 2` and `0 < α < r ^ (-cMain * r)`. -/
theorem cMain_log_alpha_gt_const {r : ℕ} (hr : 2 ≤ r) {α : ℝ} (hα0 : 0 < α)
    (hα_ub : α < (r : ℝ) ^ (-(cMain * (r : ℝ)))) :
    (16384 : ℝ) < Real.logb 2 (1 / α) := by
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hlogr : (1 : ℝ) ≤ Real.logb 2 (r : ℝ) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hr2
  have hgt := cMain_log_alpha_gt hr hα0 hα_ub
  unfold cMain at hgt
  nlinarith

/-- `log₂(1 / α) ≤ log₂(r / α) ≤ 2 * log₂(1 / α)` for `r ≥ 2` and
`0 < α < r ^ (-cMain * r)`. -/
theorem cMain_log_r_div_alpha_bounds {r : ℕ} (hr : 2 ≤ r) {α : ℝ} (hα0 : 0 < α)
    (hα_ub : α < (r : ℝ) ^ (-(cMain * (r : ℝ)))) :
    Real.logb 2 (1 / α) ≤ Real.logb 2 ((r : ℝ) / α) ∧
      Real.logb 2 ((r : ℝ) / α) ≤ 2 * Real.logb 2 (1 / α) := by
  have hr0 : (0 : ℝ) < (r : ℝ) := by positivity
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hsplit : Real.logb 2 ((r : ℝ) / α) = Real.logb 2 (r : ℝ) + Real.logb 2 (1 / α) := by
    rw [show (r : ℝ) / α = (r : ℝ) * (1 / α) by ring,
      Real.logb_mul hr0.ne' (one_div_pos.mpr hα0).ne']
  have hlogr_nn : 0 ≤ Real.logb 2 (r : ℝ) := Real.logb_nonneg (by norm_num) (by linarith)
  have hgt := cMain_log_alpha_gt hr hα0 hα_ub
  unfold cMain at hgt
  constructor <;> nlinarith

/-- Under `2 * cMain * log₂(r / α) ≤ C`, we have
`cMain * log₂(r / α) ≤ C - cMain * log₂(r / α)`
and `log₂(1 / α) ≤ C - cMain * log₂(r / α)`. -/
theorem cMain_budget_sub_ge {r : ℕ} (hr : 2 ≤ r) {α C : ℝ} (hα0 : 0 < α)
    (hα_ub : α < (r : ℝ) ^ (-(cMain * (r : ℝ))))
    (hC : 2 * cMain * Real.logb 2 ((r : ℝ) / α) ≤ C) :
    cMain * Real.logb 2 ((r : ℝ) / α) ≤ C - cMain * Real.logb 2 ((r : ℝ) / α) ∧
      Real.logb 2 (1 / α) ≤ C - cMain * Real.logb 2 ((r : ℝ) / α) := by
  have h1 : cMain * Real.logb 2 ((r : ℝ) / α) ≤ C - cMain * Real.logb 2 ((r : ℝ) / α) := by
    linarith
  have h2 := (cMain_log_r_div_alpha_bounds hr hα0 hα_ub).1
  have h3 := cMain_log_alpha_gt_const hr hα0 hα_ub
  refine ⟨h1, ?_⟩
  unfold cMain at h1
  linarith

/-- The additive cost overhead from `lem_resolve_event` (`γ = 2⁻¹²`) is at most
`(1 / 32) * log₂(1 / α)`. -/
theorem cMain_resolve_overhead_le {r : ℕ} (hr : 2 ≤ r) {α : ℝ} (hα0 : 0 < α)
    (hα_ub : α < (r : ℝ) ^ (-(cMain * (r : ℝ)))) :
    ((r : ℝ) + 3) * Real.logb 2 (((r : ℝ) + 3) / (2 : ℝ) ^ (-12 : ℤ)) +
      3 * Real.logb 2 (1 / (1 - (2 : ℝ) ^ (-12 : ℤ))) ≤
      (1 / 32) * Real.logb 2 (1 / α) := by
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < (r : ℝ) := by positivity
  have hlogr_ge1 : (1 : ℝ) ≤ Real.logb 2 (r : ℝ) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hr2
  have harg_le : ((r : ℝ) + 3) / (2 : ℝ) ^ (-12 : ℤ) ≤ (r : ℝ) ^ (15 : ℕ) := by
    have hpow2 : (2 : ℝ) ^ (14 : ℕ) ≤ (r : ℝ) ^ (14 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) hr2 14
    have hval : ((r : ℝ) + 3) / (2 : ℝ) ^ (-12 : ℤ) = ((r : ℝ) + 3) * 4096 := by
      norm_num; ring
    rw [hval]
    calc
      ((r : ℝ) + 3) * 4096 ≤ (4 * (r : ℝ)) * 4096 := by nlinarith
      _ = (2 : ℝ) ^ (14 : ℕ) * (r : ℝ) := by norm_num; ring
      _ ≤ (r : ℝ) ^ (14 : ℕ) * (r : ℝ) := mul_le_mul_of_nonneg_right hpow2 hr0.le
      _ = (r : ℝ) ^ (15 : ℕ) := by ring
  have hlog_arg :
      Real.logb 2 (((r : ℝ) + 3) / (2 : ℝ) ^ (-12 : ℤ)) ≤ 15 * Real.logb 2 (r : ℝ) := by
    calc
      Real.logb 2 (((r : ℝ) + 3) / (2 : ℝ) ^ (-12 : ℤ))
        ≤ Real.logb 2 ((r : ℝ) ^ (15 : ℕ)) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) harg_le
      _ = 15 * Real.logb 2 (r : ℝ) := by rw [Real.logb_pow]; push_cast; ring
  have hlog_inv : Real.logb 2 (1 / (1 - (2 : ℝ) ^ (-12 : ℤ))) ≤ 1 := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
  have hgt := cMain_log_alpha_gt hr hα0 hα_ub
  unfold cMain at hgt
  nlinarith

end ParamBounds

/-! ### Target Conclusion of Lemma `lem_induction` and Partition Sets -/

section PartitionDefs

variable {X Y : Type*} [Fintype X] [Fintype Y] {r k : ℕ} {Msg : Fin (r + 1) → Type*}
  [∀ i, Fintype (Msg i)]

/-- Conclusion of Lemma `lem_induction` (`setup.tex:136-141`) for a `(k + 1)`-copy protocol `π`
and rectangle event `V`: existence of a `k`-copy protocol `π_new` on `MsgLt X r Msg` with
`HasRectProp`, a rectangle event `V_new` with `π_new(V_new) ≥ 2⁻¹²`, positive expected
advantage, and potential drop
`φ_k(π_new | V_new) ≤ φ_{k+1}(π | V) - (1 / 16) log₂(1 / α)`. -/
@[expose] def InductionTarget (C_A C_B α : ℝ)
    (π : GenProtocol (Fin (k + 1) → X) (Fin (k + 1) → Y) r Msg) (μ : PMF (X × Y))
    (f : X → Y → Bool)
    (V : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg)) : Prop :=
  ∃ (π_new : GenProtocol (Fin k → X) (Fin k → Y) r (MsgLt X r Msg))
    (V_new : Set ((Fin k → X) × (Fin k → Y) × Transcript r (MsgLt X r Msg))),
    HasRectProp π_new (prodDist μ k) ∧
    IsRectEvent π_new.toView V_new ∧
    (2 : ℝ) ^ (-12 : ℤ) ≤ evProb π_new V_new ∧
    0 < expectedAdvOn π_new (fun p => xorFun f k p.1 p.2.1) (fun p => p.2.2) V_new ∧
    phi C_A C_B α cMain π_new.toView μ f V_new ≤
      phi C_A C_B α cMain π.toView μ f V - (1 / 16) * Real.logb 2 (1 / α)

/-- Conditional expectation of `π_k`'s pointwise `θ`-cost over `Y_k` given
`(X_k, Y_{<k}, M, U)`. -/
@[expose] noncomputable def condExpTheta
    (π : GenProtocol (Fin (k + 1) → X) (Fin (k + 1) → Y) r Msg) (μ : PMF (X × Y))
    (U : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg))
    (t : X × (Fin k → Y) × Transcript r Msg) : ℝ :=
  condExpectMid π U
    (fun xk yk ylt m => thetaCostAt (piLastView π).toGenProtocol μ xk yk (msgToLast ylt m))
    t.1 t.2.1 t.2.2

/-- Conditional expectation of `π_k`'s pointwise `χ²_A`-cost over `Y_k` given
`(X_k, Y_{<k}, M, U)`. -/
@[expose] noncomputable def condExpChiA
    (π : GenProtocol (Fin (k + 1) → X) (Fin (k + 1) → Y) r Msg) (μ : PMF (X × Y))
    (U : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg))
    (t : X × (Fin k → Y) × Transcript r Msg) : ℝ :=
  condExpectMid π U
    (fun xk yk ylt m => chiSqCostAAt (piLastView π).toGenProtocol μ xk yk (msgToLast ylt m))
    t.1 t.2.1 t.2.2

/-- Conditional expectation of `π_k`'s pointwise `χ²_B`-cost over `Y_k` given
`(X_k, Y_{<k}, M, U)`. -/
@[expose] noncomputable def condExpChiB
    (π : GenProtocol (Fin (k + 1) → X) (Fin (k + 1) → Y) r Msg) (μ : PMF (X × Y))
    (U : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg))
    (t : X × (Fin k → Y) × Transcript r Msg) : ℝ :=
  condExpectMid π U
    (fun xk yk ylt m => chiSqCostBAt (piLastView π).toGenProtocol μ xk yk (msgToLast ylt m))
    t.1 t.2.1 t.2.2

/-- Set of triples `S_{θ↓}` with high `θ`-cost and not-too-low `χ²`-costs
(`high_cost.tex:8-17`). -/
@[expose] def highThetaMid (C_A C_B α : ℝ)
    (π : GenProtocol (Fin (k + 1) → X) (Fin (k + 1) → Y) r Msg) (μ : PMF (X × Y))
    (U : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg)) :
    Set (X × (Fin k → Y) × Transcript r Msg) :=
  {t | α ^ (-(1 / 2 : ℝ)) ≤ condExpTheta π μ U t ∧
       (2 : ℝ) ^ (-(1 / 32 : ℝ) * (C_A - cMain * Real.logb 2 ((r : ℝ) / α))) *
         evProb π U ≤ condExpChiA π μ U t ∧
       (2 : ℝ) ^ (-(1 / 32 : ℝ) * (C_B - cMain * Real.logb 2 ((r : ℝ) / α))) *
         evProb π U ≤ condExpChiB π μ U t}

/-- Set of triples `S_{χ_A↓}` with high `χ²_A`-cost and bounded `θ`-cost
(`high_cost.tex:37-44`). -/
@[expose] def highChiAMid (C_A C_B α : ℝ)
    (π : GenProtocol (Fin (k + 1) → X) (Fin (k + 1) → Y) r Msg) (μ : PMF (X × Y))
    (U : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg)) :
    Set (X × (Fin k → Y) × Transcript r Msg) :=
  {t | α ^ ((1 / 32 : ℝ)) * evProb π U ≤ condExpTheta π μ U t ∧
       condExpTheta π μ U t < α ^ (-(1 / 2 : ℝ)) ∧
       (2 : ℝ) ^ (C_A - cMain * Real.logb 2 ((r : ℝ) / α)) ≤ condExpChiA π μ U t ∧
       (2 : ℝ) ^ (-(1 / 32 : ℝ) * (C_B - cMain * Real.logb 2 ((r : ℝ) / α))) *
         evProb π U ≤ condExpChiB π μ U t}

/-- Set of triples `S_{χ_B↓}` with high `χ²_B`-cost and bounded `θ, χ²_A`-costs
(`high_cost.tex:64-72`). -/
@[expose] def highChiBMid (C_A C_B α : ℝ)
    (π : GenProtocol (Fin (k + 1) → X) (Fin (k + 1) → Y) r Msg) (μ : PMF (X × Y))
    (U : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg)) :
    Set (X × (Fin k → Y) × Transcript r Msg) :=
  {t | α ^ ((1 / 32 : ℝ)) * evProb π U ≤ condExpTheta π μ U t ∧
       condExpTheta π μ U t < α ^ (-(1 / 2 : ℝ)) ∧
       (2 : ℝ) ^ (-(1 / 32 : ℝ) * (C_A - cMain * Real.logb 2 ((r : ℝ) / α))) *
         evProb π U ≤ condExpChiA π μ U t ∧
       condExpChiA π μ U t < (2 : ℝ) ^ (C_A - cMain * Real.logb 2 ((r : ℝ) / α)) ∧
       (2 : ℝ) ^ (C_B - cMain * Real.logb 2 ((r : ℝ) / α)) ≤ condExpChiB π μ U t}

/-- Set of triples `S_good` with all three costs bounded above and not too low
(`low_cost.tex:5-14`). -/
@[expose] def goodMid (C_A C_B α : ℝ)
    (π : GenProtocol (Fin (k + 1) → X) (Fin (k + 1) → Y) r Msg) (μ : PMF (X × Y))
    (U : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg)) :
    Set (X × (Fin k → Y) × Transcript r Msg) :=
  {t | α ^ ((1 / 32 : ℝ)) * evProb π U ≤ condExpTheta π μ U t ∧
       condExpTheta π μ U t < α ^ (-(1 / 2 : ℝ)) ∧
       (2 : ℝ) ^ (-(1 / 32 : ℝ) * (C_A - cMain * Real.logb 2 ((r : ℝ) / α))) *
         evProb π U ≤ condExpChiA π μ U t ∧
       condExpChiA π μ U t < (2 : ℝ) ^ (C_A - cMain * Real.logb 2 ((r : ℝ) / α)) ∧
       (2 : ℝ) ^ (-(1 / 32 : ℝ) * (C_B - cMain * Real.logb 2 ((r : ℝ) / α))) *
         evProb π U ≤ condExpChiB π μ U t ∧
       condExpChiB π μ U t < (2 : ℝ) ^ (C_B - cMain * Real.logb 2 ((r : ℝ) / α))}

/-- Set of triples `S_lowprob` where at least one cost expectation is unusually small
(`proof_induction.tex:25-31`). -/
@[expose] def lowProbMid (C_A C_B α : ℝ)
    (π : GenProtocol (Fin (k + 1) → X) (Fin (k + 1) → Y) r Msg) (μ : PMF (X × Y))
    (U : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg)) :
    Set (X × (Fin k → Y) × Transcript r Msg) :=
  {t | condExpTheta π μ U t < α ^ ((1 / 32 : ℝ)) * evProb π U ∨
       condExpChiA π μ U t <
         (2 : ℝ) ^ (-(1 / 32 : ℝ) * (C_A - cMain * Real.logb 2 ((r : ℝ) / α))) *
           evProb π U ∨
       condExpChiB π μ U t <
         (2 : ℝ) ^ (-(1 / 32 : ℝ) * (C_B - cMain * Real.logb 2 ((r : ℝ) / α))) *
           evProb π U}

/-- Lift a mid-triple set `SMid` to an event on `(X, Y, M)`. -/
@[expose] def liftMid (SMid : Set (X × (Fin k → Y) × Transcript r Msg)) :
    Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg) :=
  {p | (lastCoord p.1, initVec p.2.1, p.2.2) ∈ SMid}

omit [Fintype X] [Fintype Y] [(i : Fin (r + 1)) → Fintype (Msg i)] in
/-- Membership characterization of `liftMid`. -/
theorem mem_liftMid_iff (SMid : Set (X × (Fin k → Y) × Transcript r Msg))
    (p : (Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg) :
    p ∈ liftMid SMid ↔ (lastCoord p.1, initVec p.2.1, p.2.2) ∈ SMid := by rfl

/-- Combined high-cost event `S_cost↓ = S_{θ↓} ∪ S_{χ_A↓} ∪ S_{χ_B↓}`
(`high_cost.tex:101`). -/
@[expose] def highCostEvent (C_A C_B α : ℝ)
    (π : GenProtocol (Fin (k + 1) → X) (Fin (k + 1) → Y) r Msg) (μ : PMF (X × Y))
    (U : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg)) :
    Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg) :=
  liftMid (highThetaMid C_A C_B α π μ U) ∪ liftMid (highChiAMid C_A C_B α π μ U) ∪
    liftMid (highChiBMid C_A C_B α π μ U)

/-- The three high-cost events `S_{θ↓}`, `S_{χ_A↓}`, `S_{χ_B↓}` are pairwise disjoint. -/
theorem highCost_pairwise_disjoint (C_A C_B α : ℝ)
    (π : GenProtocol (Fin (k + 1) → X) (Fin (k + 1) → Y) r Msg) (μ : PMF (X × Y))
    (U : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg)) :
    Disjoint (liftMid (highThetaMid C_A C_B α π μ U))
      (liftMid (highChiAMid C_A C_B α π μ U)) ∧
    Disjoint (liftMid (highThetaMid C_A C_B α π μ U))
      (liftMid (highChiBMid C_A C_B α π μ U)) ∧
    Disjoint (liftMid (highChiAMid C_A C_B α π μ U))
      (liftMid (highChiBMid C_A C_B α π μ U)) := by
  refine ⟨Set.disjoint_left.mpr fun p h1 h2 => ?_, Set.disjoint_left.mpr fun p h1 h2 => ?_,
    Set.disjoint_left.mpr fun p h1 h2 => ?_⟩
  · linarith [h1.1, h2.2.1]
  · linarith [h1.1, h2.2.1]
  · linarith [h1.2.2.1, h2.2.2.2.1]

/-- `highCostEvent`, `liftMid (goodMid ...)`, and `liftMid (lowProbMid ...)` partition `Set.univ`
under the standing parameter bounds. -/
theorem partition_highCost_good_lowProb {r : ℕ} (hr : 2 ≤ r) {Msg : Fin (r + 1) → Type*}
    [∀ i, Fintype (Msg i)] {C_A C_B α : ℝ} (hα0 : 0 < α)
    (hα_ub : α < (r : ℝ) ^ (-(cMain * (r : ℝ))))
    (hCA : 2 * cMain * Real.logb 2 ((r : ℝ) / α) ≤ C_A)
    (hCB : 2 * cMain * Real.logb 2 ((r : ℝ) / α) ≤ C_B)
    (π : GenProtocol (Fin (k + 1) → X) (Fin (k + 1) → Y) r Msg) (μ : PMF (X × Y))
    (U : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg)) :
    highCostEvent C_A C_B α π μ U ∪ liftMid (goodMid C_A C_B α π μ U) ∪
      liftMid (lowProbMid C_A C_B α π μ U) = Set.univ ∧
    Disjoint (highCostEvent C_A C_B α π μ U) (liftMid (goodMid C_A C_B α π μ U)) ∧
    Disjoint (highCostEvent C_A C_B α π μ U) (liftMid (lowProbMid C_A C_B α π μ U)) ∧
    Disjoint (liftMid (goodMid C_A C_B α π μ U)) (liftMid (lowProbMid C_A C_B α π μ U)) := by
  have hα1 : α < 1 := cMain_alpha_lt_one hr hα_ub
  have hU1 : evProb π U ≤ 1 := evProb_le_one π U
  have hlog_pos : 0 < Real.logb 2 (1 / α) :=
    lt_trans (by norm_num) (cMain_log_alpha_gt_const hr hα0 hα_ub)
  have hCA_pos : 0 < C_A - cMain * Real.logb 2 ((r : ℝ) / α) :=
    lt_of_lt_of_le hlog_pos (cMain_budget_sub_ge hr hα0 hα_ub hCA).2
  have hCB_pos : 0 < C_B - cMain * Real.logb 2 ((r : ℝ) / α) :=
    lt_of_lt_of_le hlog_pos (cMain_budget_sub_ge hr hα0 hα_ub hCB).2
  have ht_lo_lt_hi : α ^ ((1 / 32 : ℝ)) * evProb π U < α ^ (-(1 / 2 : ℝ)) := by
    have h1 : α ^ ((1 / 32 : ℝ)) < 1 := Real.rpow_lt_one hα0.le hα1 (by norm_num)
    have h2 : (1 : ℝ) < α ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg hα0.le, one_lt_inv₀ (Real.rpow_pos_of_pos hα0 _)]
      exact Real.rpow_lt_one hα0.le hα1 (by norm_num)
    have h3 : α ^ ((1 / 32 : ℝ)) * evProb π U ≤ α ^ ((1 / 32 : ℝ)) :=
      mul_le_of_le_one_right (Real.rpow_nonneg hα0.le _) hU1
    linarith
  have hA_lo_lt_hi :
      (2 : ℝ) ^ (-(1 / 32 : ℝ) * (C_A - cMain * Real.logb 2 ((r : ℝ) / α))) * evProb π U <
        (2 : ℝ) ^ (C_A - cMain * Real.logb 2 ((r : ℝ) / α)) := by
    have h1 : (2 : ℝ) ^ (-(1 / 32 : ℝ) * (C_A - cMain * Real.logb 2 ((r : ℝ) / α))) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have h2 : (1 : ℝ) < (2 : ℝ) ^ (C_A - cMain * Real.logb 2 ((r : ℝ) / α)) :=
      Real.one_lt_rpow (by norm_num) hCA_pos
    have h3 : (2 : ℝ) ^ (-(1 / 32 : ℝ) * (C_A - cMain * Real.logb 2 ((r : ℝ) / α))) *
        evProb π U ≤
        (2 : ℝ) ^ (-(1 / 32 : ℝ) * (C_A - cMain * Real.logb 2 ((r : ℝ) / α))) :=
      mul_le_of_le_one_right (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) hU1
    linarith
  have hB_lo_lt_hi :
      (2 : ℝ) ^ (-(1 / 32 : ℝ) * (C_B - cMain * Real.logb 2 ((r : ℝ) / α))) * evProb π U <
        (2 : ℝ) ^ (C_B - cMain * Real.logb 2 ((r : ℝ) / α)) := by
    have h1 : (2 : ℝ) ^ (-(1 / 32 : ℝ) * (C_B - cMain * Real.logb 2 ((r : ℝ) / α))) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have h2 : (1 : ℝ) < (2 : ℝ) ^ (C_B - cMain * Real.logb 2 ((r : ℝ) / α)) :=
      Real.one_lt_rpow (by norm_num) hCB_pos
    have h3 : (2 : ℝ) ^ (-(1 / 32 : ℝ) * (C_B - cMain * Real.logb 2 ((r : ℝ) / α))) *
        evProb π U ≤
        (2 : ℝ) ^ (-(1 / 32 : ℝ) * (C_B - cMain * Real.logb 2 ((r : ℝ) / α))) :=
      mul_le_of_le_one_right (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) hU1
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext p
    simp only [Set.mem_union, Set.mem_univ, iff_true, highCostEvent, liftMid, highThetaMid,
      highChiAMid, highChiBMid, goodMid, lowProbMid, Set.mem_ofPred_eq]
    by_cases hlow :
        condExpTheta π μ U (lastCoord p.1, initVec p.2.1, p.2.2) <
          α ^ ((1 / 32 : ℝ)) * evProb π U ∨
        condExpChiA π μ U (lastCoord p.1, initVec p.2.1, p.2.2) <
          (2 : ℝ) ^ (-(1 / 32 : ℝ) * (C_A - cMain * Real.logb 2 ((r : ℝ) / α))) *
            evProb π U ∨
        condExpChiB π μ U (lastCoord p.1, initVec p.2.1, p.2.2) <
          (2 : ℝ) ^ (-(1 / 32 : ℝ) * (C_B - cMain * Real.logb 2 ((r : ℝ) / α))) *
            evProb π U
    · exact Or.inr hlow
    · push Not at hlow
      rcases hlow with ⟨hth_lo, hA_lo, hB_lo⟩
      left
      by_cases hth_hi :
          α ^ (-(1 / 2 : ℝ)) ≤ condExpTheta π μ U (lastCoord p.1, initVec p.2.1, p.2.2)
      · exact Or.inl (Or.inl (Or.inl ⟨hth_hi, hA_lo, hB_lo⟩))
      · push Not at hth_hi
        by_cases hA_hi : (2 : ℝ) ^ (C_A - cMain * Real.logb 2 ((r : ℝ) / α)) ≤
            condExpChiA π μ U (lastCoord p.1, initVec p.2.1, p.2.2)
        · exact Or.inl (Or.inl (Or.inr ⟨hth_lo, hth_hi, hA_hi, hB_lo⟩))
        · push Not at hA_hi
          by_cases hB_hi : (2 : ℝ) ^ (C_B - cMain * Real.logb 2 ((r : ℝ) / α)) ≤
              condExpChiB π μ U (lastCoord p.1, initVec p.2.1, p.2.2)
          · exact Or.inl (Or.inr ⟨hth_lo, hth_hi, hA_lo, hA_hi, hB_hi⟩)
          · push Not at hB_hi
            exact Or.inr ⟨hth_lo, hth_hi, hA_lo, hA_hi, hB_lo, hB_hi⟩
  · rw [Set.disjoint_left]
    intro p h1 h2
    rcases h1 with (hθ | hA) | hB
    · linarith [hθ.1, h2.2.1]
    · linarith [hA.2.2.1, h2.2.2.2.1]
    · linarith [hB.2.2.2.2, h2.2.2.2.2.2]
  · rw [Set.disjoint_left]
    intro p h1 h2
    rcases h1 with (hθ | hA) | hB
    · rcases h2 with h2θ | h2A | h2B
      · linarith [hθ.1, ht_lo_lt_hi, h2θ]
      · linarith [hθ.2.1, h2A]
      · linarith [hθ.2.2, h2B]
    · rcases h2 with h2θ | h2A | h2B
      · linarith [hA.1, h2θ]
      · linarith [hA.2.2.1, hA_lo_lt_hi, h2A]
      · linarith [hA.2.2.2, h2B]
    · rcases h2 with h2θ | h2A | h2B
      · linarith [hB.1, h2θ]
      · linarith [hB.2.2.1, h2A]
      · linarith [hB.2.2.2.2, hB_lo_lt_hi, h2B]
  · rw [Set.disjoint_left]
    intro p h1 h2
    rcases h2 with h2θ | h2A | h2B
    · linarith [h1.1, h2θ]
    · linarith [h1.2.2.1, h2A]
    · linarith [h1.2.2.2.2.1, h2B]

end PartitionDefs

/-! ### Shared Event-Resolution Bridge for `π_{<k}` -/

section ResolveBridge

variable {X Y : Type*} [Fintype X] [Fintype Y] {r k : ℕ} {Msg : Fin (r + 1) → Type*}
  [∀ i, Fintype (Msg i)]

/-- Pushing `p.filter G` forward by `φ` preserves `probEqOn` on preimage events up to
division by `evProb p G`. -/
private theorem probEqOn_map_filter {Ω Ω' α : Type*} [Fintype Ω] [Fintype Ω']
    (p : PMF Ω) (G : Set Ω) (hG : ∃ ω ∈ G, ω ∈ p.support)
    (φ : Ω → Ω') (E : Set Ω') (g : Ω' → α) (a : α) :
    probEqOn ((p.filter G hG).map φ) E g a =
      probEqOn p (G ∩ φ ⁻¹' E) (g ∘ φ) a / evProb p G := by
  classical
  rw [probEqOn_eq_evProb, evProb_eq_toOuterMeasure, PMF.toOuterMeasure_map_apply,
    ← evProb_eq_toOuterMeasure, evProb_filter_inter_left]
  congr 1
  rw [probEqOn_eq_evProb]
  congr 1
  ext ω; simp [Set.mem_preimage, Set.mem_inter_iff]; tauto

/-- Pushing `p.filter G` forward by `φ` preserves `expectedAdvOn` on preimage events of positive
probability. -/
theorem expectedAdvOn_map_filter {Ω Ω' α : Type*} [Fintype Ω] [Fintype Ω'] [Fintype α]
    (p : PMF Ω) (G : Set Ω) (hG : ∃ ω ∈ G, ω ∈ p.support)
    (φ : Ω → Ω') (E : Set Ω') (h : Ω' → Bool) (R : Ω' → α)
    (hEpos : 0 < evProb p (G ∩ φ ⁻¹' E)) :
    expectedAdvOn ((p.filter G hG).map φ) h R E =
      expectedAdvOn p (h ∘ φ) (R ∘ φ) (G ∩ φ ⁻¹' E) := by
  have hGpos : 0 < evProb p G := (evProb_pos_iff p G).mpr hG
  have hev : evProb ((p.filter G hG).map φ) E = evProb p (G ∩ φ ⁻¹' E) / evProb p G := by
    rw [evProb_eq_toOuterMeasure, PMF.toOuterMeasure_map_apply, ← evProb_eq_toOuterMeasure,
      evProb_filter_inter_left]
  have hEpos' : 0 < evProb ((p.filter G hG).map φ) E := by rw [hev]; exact div_pos hEpos hGpos
  have hwt : weightedAdvOn ((p.filter G hG).map φ) h R E =
      weightedAdvOn p (h ∘ φ) (R ∘ φ) (G ∩ φ ⁻¹' E) / evProb p G := by
    rw [weightedAdvOn_eq_sum_abs, weightedAdvOn_eq_sum_abs, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [probEqOn_map_filter, probEqOn_map_filter]
    have h1 : 2 * (probEqOn p (G ∩ φ ⁻¹' E) ((fun z => (h z, R z)) ∘ φ) (true, a) /
          evProb p G) -
        probEqOn p (G ∩ φ ⁻¹' E) (R ∘ φ) a / evProb p G =
        (2 * probEqOn p (G ∩ φ ⁻¹' E) ((fun z => (h z, R z)) ∘ φ) (true, a) -
          probEqOn p (G ∩ φ ⁻¹' E) (R ∘ φ) a) / evProb p G := by ring
    rw [h1, abs_div, abs_of_pos hGpos]
    rfl
  rw [expectedAdvOn_eq_div _ _ _ hEpos', expectedAdvOn_eq_div _ _ _ hEpos, hwt, hev,
    div_div_div_cancel_right₀ hGpos.ne']

omit [Fintype X] [Fintype Y] [(i : Fin (r + 1)) → Fintype (Msg i)] in
/-- Pushing `v.filterView G` forward to a `GenProtocol` preserves `HasRectProp` whenever `v | G`
has `HasRectPropOn`. -/
theorem hasRectProp_filterView_toGenProtocol {Ω : Type*} [Fintype Ω]
    [Finite X] [Finite Y] [∀ i, Finite (Msg i)]
    (v : ProtocolView Ω X Y r Msg) (μ : PMF (X × Y))
    (G : Set Ω) (hG : ∃ ω ∈ G, ω ∈ v.law.support)
    (hrect : HasRectPropOn v μ G) :
    HasRectProp (v.filterView G hG).toGenProtocol μ := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  let _ : ∀ i, Fintype (Msg i) := fun i => Fintype.ofFinite (Msg i)
  rcases hrect with ⟨g₁, g₂, hg₁, hg₂, hfac⟩
  refine ⟨g₁, g₂, hg₁, hg₂, fun x y m => ?_⟩
  rw [← hfac x y m, ProtocolView.filterView_toGenProtocol, ← probEq_id,
    ← probEqOn_univ, probEqOn_map_filter]
  congr 1
  rw [Set.preimage_univ, Set.inter_univ]
  rfl

/-- Shared event-resolution bridge (`high_cost.tex:150-252`, `low_cost.tex:63-157`):
given `res : ResolveResult (piLtView π) (S ∩ U) (prodDist μ k) (xorFun f k) 2⁻¹²` and
a bit `b` carrying at least `2⁻⁶` of `U`'s weighted advantage on
`G_b := res.G ∩ {p | (y_lt, m_lt) ∈ E b}`, constructs
`π_new := ((piLtView π).filterView res.G res.G_supp).toGenProtocol` and
`V_new := {q | (q.2.1, q.2.2) ∈ res.E b}` and proves all structural, probability, majority,
cost-potential, and advantage-equivalence facts. -/
theorem resolve_piLt_bridge (hr : 2 ≤ r) {C_A C_B α : ℝ} (hα0 : 0 < α)
    (hα_ub : α < (r : ℝ) ^ (-(cMain * (r : ℝ))))
    (hCA : 2 * cMain * Real.logb 2 ((r : ℝ) / α) ≤ C_A)
    (hCB : 2 * cMain * Real.logb 2 ((r : ℝ) / α) ≤ C_B)
    (π : GenProtocol (Fin (k + 1) → X) (Fin (k + 1) → Y) r Msg) (μ : PMF (X × Y))
    (f : X → Y → Bool) (hrect : HasRectProp π (prodDist μ (k + 1)))
    {V U S : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg)}
    (hVrect : IsRectEvent π.toView V) (hVpos : (2 : ℝ) ^ (-12 : ℤ) ≤ evProb π V)
    (hVadv : 0 < expectedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1) (fun p => p.2.2) V)
    (hU : IsMaxU π f V U) (hS : IsPartialRectEvent S)
    (res : ResolveResult (piLtView π) (S ∩ U) (prodDist μ k) (xorFun f k)
      ((2 : ℝ) ^ (-12 : ℤ)))
    (b : Bool)
    (hGb_adv : (2 : ℝ) ^ (-6 : ℤ) *
        weightedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1)
          (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) U ≤
        weightedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1)
          (fun p => (lastCoord p.1, initVec p.2.1, p.2.2))
          (res.G ∩ {p | ((piLtView π).yOf p, (piLtView π).mOf p) ∈ res.E b})) :
    let Gb := res.G ∩ {p | ((piLtView π).yOf p, (piLtView π).mOf p) ∈ res.E b}
    let vG := (piLtView π).filterView res.G res.G_supp
    let π_new := vG.toGenProtocol
    let V_new : Set ((Fin k → X) × (Fin k → Y) × Transcript r (MsgLt X r Msg)) :=
      {q | (q.2.1, q.2.2) ∈ res.E b}
    IsPartialRectEvent Gb ∧
    Gb ⊆ S ∩ U ∧
    (2 : ℝ) ^ (-12 : ℤ) ≤ evProbCond π Gb U ∧
    0 < evProb π Gb ∧
    HasRectProp π_new (prodDist μ k) ∧
    IsRectEvent π_new.toView V_new ∧
    (2 : ℝ) ^ (-12 : ℤ) ≤ evProb π_new V_new ∧
    phiCost C_A C_B α cMain π_new.toView μ V_new ≤
      phiCost C_A C_B α cMain (piLtView π) μ (S ∩ U) +
        (1 / 32) * Real.logb 2 (1 / α) + 3 * Real.logb 2 (1 / evProb π Gb) ∧
    expectedAdvOn π_new (fun p => xorFun f k p.1 p.2.1) (fun p => p.2.2) V_new =
      expectedAdvOn π (fun p => xorFun f k (initVec p.1) (initVec p.2.1))
        (fun p => (piLtView π).mOf p) Gb ∧
    (∀ xk ylt m,
      0 < probEqOn π Gb (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) (xk, ylt, m) →
      1 / 2 ≤ condProbEqOn π Gb (fun p => xorFun f k (initVec p.1) (initVec p.2.1))
        (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) b (xk, ylt, m)) := by
  intro Gb vG π_new V_new
  have hVpos0 : 0 < evProb π V := lt_of_lt_of_le (by norm_num) hVpos
  have hVpt : IsPartialRectEvent V := prop_cs_partial_iii hVrect
  obtain ⟨hUpos, hUadv⟩ := max_U_pos π f hVpt hVpos0 hVadv hU
  have hSUpt : IsPartialRectEvent (S ∩ U) := prop_cs_partial_iv_pt hS hU.1
  obtain ⟨SG, hSG_rect, hG_eq⟩ := res.G_rect
  have hG_pt : IsPartialRectEvent res.G := by
    rw [hG_eq]; exact prop_cs_partial_iv_pt hSUpt (prop_pi_lt_S_rect π hSG_rect)
  have hEb_rect :
      IsRectEvent (piLtView π) {p | ((piLtView π).yOf p, (piLtView π).mOf p) ∈ res.E b} :=
    ⟨Set.univ, res.E b, by ext p; simp⟩
  have hGb_pt : IsPartialRectEvent Gb := prop_cs_partial_iv_pt hG_pt (prop_pi_lt_S_rect π hEb_rect)
  have hG_sub_SU : res.G ⊆ S ∩ U := by rw [hG_eq]; exact Set.inter_subset_left
  have hGb_sub_G : Gb ⊆ res.G := Set.inter_subset_left
  have hGb_sub_SU : Gb ⊆ S ∩ U := hGb_sub_G.trans hG_sub_SU
  have hGb_sub_U : Gb ⊆ U := hGb_sub_SU.trans Set.inter_subset_right
  have hUw_pos : 0 < weightedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1)
      (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) U := by
    rw [weightedAdvOn_eq_evProb_mul_expectedAdvOn]; exact mul_pos hUpos hUadv
  have hsqrt_ge : (2 : ℝ) ^ (-6 : ℤ) ≤ Real.sqrt (evProbCond π Gb U) := by
    have hmax := prop_max_U_part1 π f hU hUpos hGb_pt hGb_sub_U
    have hcomb := hGb_adv.trans hmax
    exact le_of_mul_le_mul_right hcomb hUw_pos
  have hGb_cond_ge : (2 : ℝ) ^ (-12 : ℤ) ≤ evProbCond π Gb U := by
    have hsq := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ (2 : ℝ) ^ (-6 : ℤ)) hsqrt_ge
    rw [Real.mul_self_sqrt (evProbCond_nonneg ..)] at hsq
    have hpow : (2 : ℝ) ^ (-12 : ℤ) = (2 : ℝ) ^ (-6 : ℤ) * (2 : ℝ) ^ (-6 : ℤ) := by
      norm_num
    exact hpow.le.trans hsq
  have hGb_pos : 0 < evProb π Gb := by
    have h1 : (2 : ℝ) ^ (-12 : ℤ) * evProb π U ≤ evProb π Gb := by
      rw [evProbCond_eq_div, Set.inter_eq_left.mpr hGb_sub_U, le_div_iff₀ hUpos] at hGb_cond_ge
      exact hGb_cond_ge
    exact lt_of_lt_of_le (mul_pos (by norm_num) hUpos) h1
  have hG_pos : 0 < evProb π res.G := lt_of_lt_of_le hGb_pos (evProb_mono π hGb_sub_G)
  have hG_rect_on : HasRectPropOn (piLtView π) (prodDist μ k) res.G :=
    prop_pi_lt_rect π μ res.G (prop_cs_partial_ii hrect.hasPartialRectProp hG_pt hG_pos)
  have hπ_new_rect : HasRectProp π_new (prodDist μ k) :=
    hasRectProp_filterView_toGenProtocol (piLtView π) (prodDist μ k) res.G res.G_supp hG_rect_on
  have hV_new_rect : IsRectEvent π_new.toView V_new :=
    ⟨Set.univ, res.E b, by ext q; simp [V_new, GenProtocol.toView_yOf, GenProtocol.toView_mOf]⟩
  have hpre_Vnew :
      (fun p => (vG.xOf p, vG.yOf p, vG.mOf p)) ⁻¹' V_new =
        {p | ((piLtView π).yOf p, (piLtView π).mOf p) ∈ res.E b} := by
    ext p; rfl
  have hev_Vnew : evProb π_new V_new = evProb π Gb / evProb π res.G := by
    change evProb (((piLtView π).law.filter res.G res.G_supp).map
      fun p => (vG.xOf p, vG.yOf p, vG.mOf p)) V_new = _
    rw [evProb_eq_toOuterMeasure, PMF.toOuterMeasure_map_apply, ← evProb_eq_toOuterMeasure,
      evProb_filter_inter_left, hpre_Vnew]
    rfl
  have hVnew_ge : (2 : ℝ) ^ (-12 : ℤ) ≤ evProb π_new V_new := by
    rw [hev_Vnew]
    have hG_le_U : evProb π res.G ≤ evProb π U :=
      evProb_mono π (hG_sub_SU.trans Set.inter_subset_right)
    have hdiv : evProbCond π Gb U ≤ evProb π Gb / evProb π res.G := by
      rw [evProbCond_eq_div, Set.inter_eq_left.mpr hGb_sub_U]
      exact div_le_div_of_nonneg_left hGb_pos.le hG_pos hG_le_U
    exact hGb_cond_ge.trans hdiv
  have hphiCost_eq : phiCost C_A C_B α cMain π_new.toView μ V_new =
      phiCost C_A C_B α cMain vG μ Gb := by
    have hExp_eq :
        ∀ fn : ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg) → ℝ,
        expectCond vG.law {p | ((piLtView π).yOf p, (piLtView π).mOf p) ∈ res.E b} fn =
          expectCond vG.law Gb fn := fun fn => by
      change expectCond ((piLtView π).law.filter res.G res.G_supp)
          {p | ((piLtView π).yOf p, (piLtView π).mOf p) ∈ res.E b} fn =
        expectCond ((piLtView π).law.filter res.G res.G_supp) Gb fn
      rw [expectCond_filter_eq_inter, expectCond_filter_eq_inter,
        Set.inter_eq_right.mpr hGb_sub_G]
    have hth : thetaCostView π_new.toView (prodDist μ k) V_new =
        thetaCostView vG (prodDist μ k) Gb := by
      rw [thetaCostView_toGenProtocol_preimage vG (prodDist μ k) V_new, hpre_Vnew,
        thetaCostView_eq, thetaCostView_eq]
      exact hExp_eq _
    have hA : chiSqCostAView π_new.toView (prodDist μ k) V_new =
        chiSqCostAView vG (prodDist μ k) Gb := by
      rw [chiSqCostAView_toGenProtocol_preimage vG (prodDist μ k) V_new, hpre_Vnew,
        chiSqCostAView_eq, chiSqCostAView_eq]
      exact hExp_eq _
    have hB : chiSqCostBView π_new.toView (prodDist μ k) V_new =
        chiSqCostBView vG (prodDist μ k) Gb := by
      rw [chiSqCostBView_toGenProtocol_preimage vG (prodDist μ k) V_new, hpre_Vnew,
        chiSqCostBView_eq, chiSqCostBView_eq]
      exact hExp_eq _
    rw [phiCost_eq, phiCost_eq, hth, hA, hB]
  have hphiCost_le : phiCost C_A C_B α cMain π_new.toView μ V_new ≤
      phiCost C_A C_B α cMain (piLtView π) μ (S ∩ U) +
        (1 / 32) * Real.logb 2 (1 / α) + 3 * Real.logb 2 (1 / evProb π Gb) := by
    rw [hphiCost_eq]
    have hGb_vG_pos : 0 < evProb vG.law Gb := by
      change 0 < evProb ((piLtView π).law.filter res.G res.G_supp) Gb
      rw [evProb_filter_inter_left, Set.inter_eq_right.mpr hGb_sub_G]
      exact div_pos hGb_pos hG_pos
    have hth_pos : 0 < thetaCostView vG (prodDist μ k) Gb :=
      lt_of_lt_of_le hGb_vG_pos
        (evProb_le_thetaCostView_view vG (prodDist μ k) hπ_new_rect hGb_vG_pos)
    have hA_pos : 0 < chiSqCostAView vG (prodDist μ k) Gb :=
      lt_of_lt_of_le hGb_vG_pos
        (evProb_le_chiSqCostAView_view vG (prodDist μ k) hπ_new_rect hGb_vG_pos)
    have hB_pos : 0 < chiSqCostBView vG (prodDist μ k) Gb :=
      lt_of_lt_of_le hGb_vG_pos
        (evProb_le_chiSqCostBView_view vG (prodDist μ k) hπ_new_rect hGb_vG_pos)
    have hlog_th := res.log_theta_le (by norm_num) (by norm_num) b hGb_pos hth_pos
    have hlog_A := res.log_chiA_le (by norm_num) (by norm_num) b hGb_pos hA_pos
    have hlog_B := res.log_chiB_le (by norm_num) (by norm_num) b hGb_pos hB_pos
    have hGb_law :
        evProb (piLtView π).law
          (res.G ∩ {ω | ((piLtView π).yOf ω, (piLtView π).mOf ω) ∈ res.E b}) =
        evProb π Gb := rfl
    have hlog_split :
        Real.logb 2 (1 / ((1 - (2 : ℝ) ^ (-12 : ℤ)) * evProb π Gb)) =
          Real.logb 2 (1 / (1 - (2 : ℝ) ^ (-12 : ℤ))) + Real.logb 2 (1 / evProb π Gb) := by
      rw [show 1 / ((1 - (2 : ℝ) ^ (-12 : ℤ)) * evProb π Gb) =
          (1 / (1 - (2 : ℝ) ^ (-12 : ℤ))) * (1 / evProb π Gb) by ring,
        Real.logb_mul (by norm_num) (one_div_pos.mpr hGb_pos).ne']
    rw [hGb_law, hlog_split] at hlog_th hlog_A hlog_B
    have hlogα_pos : 0 < Real.logb 2 (1 / α) :=
      lt_trans (by norm_num) (cMain_log_alpha_gt_const hr hα0 hα_ub)
    have hCA_sub := (cMain_budget_sub_ge hr hα0 hα_ub hCA).2
    have hCB_sub := (cMain_budget_sub_ge hr hα0 hα_ub hCB).2
    have hCA_pos : 0 < C_A - cMain * Real.logb 2 ((r : ℝ) / α) :=
      lt_of_lt_of_le hlogα_pos hCA_sub
    have hCB_pos : 0 < C_B - cMain * Real.logb 2 ((r : ℝ) / α) :=
      lt_of_lt_of_le hlogα_pos hCB_sub
    have hwA0 : 0 ≤ Real.logb 2 (1 / α) / (C_A - cMain * Real.logb 2 ((r : ℝ) / α)) :=
      div_nonneg hlogα_pos.le hCA_pos.le
    have hwA1 : Real.logb 2 (1 / α) / (C_A - cMain * Real.logb 2 ((r : ℝ) / α)) ≤ 1 :=
      (div_le_one hCA_pos).mpr hCA_sub
    have hwB0 : 0 ≤ Real.logb 2 (1 / α) / (C_B - cMain * Real.logb 2 ((r : ℝ) / α)) :=
      div_nonneg hlogα_pos.le hCB_pos.le
    have hwB1 : Real.logb 2 (1 / α) / (C_B - cMain * Real.logb 2 ((r : ℝ) / α)) ≤ 1 :=
      (div_le_one hCB_pos).mpr hCB_sub
    have hterm_nn : 0 ≤ Real.logb 2 (((r : ℝ) + 3) / (2 : ℝ) ^ (-12 : ℤ)) +
        (Real.logb 2 (1 / (1 - (2 : ℝ) ^ (-12 : ℤ))) + Real.logb 2 (1 / evProb π Gb)) := by
      have h1 : 0 ≤ Real.logb 2 (((r : ℝ) + 3) / (2 : ℝ) ^ (-12 : ℤ)) :=
        Real.logb_nonneg (by norm_num) (by
          have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
          norm_num; linarith)
      have h2 : 0 ≤ Real.logb 2 (1 / (1 - (2 : ℝ) ^ (-12 : ℤ))) :=
        Real.logb_nonneg (by norm_num) (by norm_num)
      have h3 : 0 ≤ Real.logb 2 (1 / evProb π Gb) :=
        Real.logb_nonneg (by norm_num) ((one_le_div hGb_pos).mpr (evProb_le_one π Gb))
      linarith
    have hA_mul : (Real.logb 2 (1 / α) / (C_A - cMain * Real.logb 2 ((r : ℝ) / α))) *
        Real.logb 2 (chiSqCostAView vG (prodDist μ k) Gb) ≤
        (Real.logb 2 (1 / α) / (C_A - cMain * Real.logb 2 ((r : ℝ) / α))) *
          Real.logb 2 (chiSqCostAView (piLtView π) (prodDist μ k) (S ∩ U)) +
        (Real.logb 2 (((r : ℝ) + 3) / (2 : ℝ) ^ (-12 : ℤ)) +
          Real.logb 2 (1 / (1 - (2 : ℝ) ^ (-12 : ℤ))) + Real.logb 2 (1 / evProb π Gb)) := by
      calc
        _ ≤ (Real.logb 2 (1 / α) / (C_A - cMain * Real.logb 2 ((r : ℝ) / α))) *
              (Real.logb 2 (chiSqCostAView (piLtView π) (prodDist μ k) (S ∩ U)) +
                (Real.logb 2 (((r : ℝ) + 3) / (2 : ℝ) ^ (-12 : ℤ)) +
                  (Real.logb 2 (1 / (1 - (2 : ℝ) ^ (-12 : ℤ))) +
                    Real.logb 2 (1 / evProb π Gb)))) :=
            mul_le_mul_of_nonneg_left (by linarith) hwA0
        _ ≤ _ := by nlinarith [mul_le_of_le_one_left hterm_nn hwA1]
    have hB_mul : (Real.logb 2 (1 / α) / (C_B - cMain * Real.logb 2 ((r : ℝ) / α))) *
        Real.logb 2 (chiSqCostBView vG (prodDist μ k) Gb) ≤
        (Real.logb 2 (1 / α) / (C_B - cMain * Real.logb 2 ((r : ℝ) / α))) *
          Real.logb 2 (chiSqCostBView (piLtView π) (prodDist μ k) (S ∩ U)) +
        (Real.logb 2 (((r : ℝ) + 3) / (2 : ℝ) ^ (-12 : ℤ)) +
          Real.logb 2 (1 / (1 - (2 : ℝ) ^ (-12 : ℤ))) + Real.logb 2 (1 / evProb π Gb)) := by
      calc
        _ ≤ (Real.logb 2 (1 / α) / (C_B - cMain * Real.logb 2 ((r : ℝ) / α))) *
              (Real.logb 2 (chiSqCostBView (piLtView π) (prodDist μ k) (S ∩ U)) +
                (Real.logb 2 (((r : ℝ) + 3) / (2 : ℝ) ^ (-12 : ℤ)) +
                  (Real.logb 2 (1 / (1 - (2 : ℝ) ^ (-12 : ℤ))) +
                    Real.logb 2 (1 / evProb π Gb)))) :=
            mul_le_mul_of_nonneg_left (by linarith) hwB0
        _ ≤ _ := by nlinarith [mul_le_of_le_one_left hterm_nn hwB1]
    have hov := cMain_resolve_overhead_le hr hα0 hα_ub
    rw [phiCost_eq, phiCost_eq]
    linarith
  have hadv_eq : expectedAdvOn π_new (fun p => xorFun f k p.1 p.2.1) (fun p => p.2.2) V_new =
      expectedAdvOn π (fun p => xorFun f k (initVec p.1) (initVec p.2.1))
        (fun p => (piLtView π).mOf p) Gb := by
    have hpre_eq : res.G ∩ (fun p => (vG.xOf p, vG.yOf p, vG.mOf p)) ⁻¹' V_new = Gb := by
      rw [hpre_Vnew]
    have h := expectedAdvOn_map_filter (piLtView π).law res.G res.G_supp
      (fun p => (vG.xOf p, vG.yOf p, vG.mOf p)) V_new
      (fun q => xorFun f k q.1 q.2.1) (fun q => q.2.2) (by rw [hpre_eq]; exact hGb_pos)
    rw [hpre_eq] at h
    exact h
  have hmaj : ∀ xk ylt m,
      0 < probEqOn π Gb (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) (xk, ylt, m) →
      1 / 2 ≤ condProbEqOn π Gb (fun p => xorFun f k (initVec p.1) (initVec p.2.1))
        (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) b (xk, ylt, m) := by
    intro xk ylt m hpos
    have heq_obs : ∀ p : (Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg,
        ((piLtView π).yOf p, (piLtView π).mOf p) = (ylt, msgToLt xk m) ↔
          (lastCoord p.1, initVec p.2.1, p.2.2) = (xk, ylt, m) := fun p => by
      simp only [piLtView_yOf, piLtView_mOf, Prod.mk.injEq]
      constructor
      · rintro ⟨hy, hm⟩
        have hx : lastCoord p.1 = xk :=
          congrArg (fun q : Transcript r (MsgLt X r Msg) => (q 0).2) hm
        have hm' : p.2.2 = m := funext fun i => by
          cases i with
          | mk t ht =>
            cases t with
            | zero => exact congrArg (fun q : Transcript r (MsgLt X r Msg) => (q ⟨0, ht⟩).1) hm
            | succ n =>
              exact congrArg (fun q : Transcript r (MsgLt X r Msg) => (q ⟨n + 1, ht⟩).down) hm
        exact ⟨hx, hy, hm'⟩
      · rintro ⟨hx, hy, hm⟩; exact ⟨hy, by rw [hx, hm]⟩
    have hpos' : 0 < probEqOn π Gb (fun p => ((piLtView π).yOf p, (piLtView π).mOf p))
        (ylt, msgToLt xk m) := by
      have hcongr : probEqOn π Gb (fun p => ((piLtView π).yOf p, (piLtView π).mOf p))
          (ylt, msgToLt xk m) =
          probEqOn π Gb (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) (xk, ylt, m) :=
        probEqOn_congr π fun p => by simp only [heq_obs]
      rwa [hcongr]
    have hres : 1 / 2 ≤ condProbEqOn π Gb
        (fun p => xorFun f k (initVec p.1) (initVec p.2.1))
        (fun p => ((piLtView π).yOf p, (piLtView π).mOf p)) b (ylt, msgToLt xk m) :=
      res.majority_ge b ylt (msgToLt xk m) hpos'
    have hcond_eq : condProbEqOn π Gb (fun p => xorFun f k (initVec p.1) (initVec p.2.1))
        (fun p => ((piLtView π).yOf p, (piLtView π).mOf p)) b (ylt, msgToLt xk m) =
        condProbEqOn π Gb (fun p => xorFun f k (initVec p.1) (initVec p.2.1))
          (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) b (xk, ylt, m) := by
      rw [condProbEqOn_eq_div, condProbEqOn_eq_div]
      congr 1
      · exact probEqOn_congr π fun p => by simp only [Prod.mk.injEq, heq_obs]
      · exact probEqOn_congr π fun p => by simp only [heq_obs]
    rwa [hcond_eq] at hres
  exact ⟨hGb_pt, hGb_sub_SU, hGb_cond_ge, hGb_pos, hπ_new_rect, hV_new_rect, hVnew_ge,
    hphiCost_le, hadv_eq, hmaj⟩

end ResolveBridge

/-! ### Cost-Drop Potential Inequalities and Lemma `lem_high_cost` -/

section HighCostProof

variable {X Y : Type*} [Fintype X] [Fintype Y] {r k : ℕ} {Msg : Fin (r + 1) → Type*}
  [∀ i, Fintype (Msg i)]

/-- Equations `(eqn_reducetheta)`, `(eqn_reducechisA)`, `(eqn_reducechisB)`, and `(eqn_cost_decs)`
(`high_cost.tex:31-97`): on any of the three high-cost events `S_β`
(`β ∈ {θ↓, χ_A↓, χ_B↓}`), `φ_{k-1}^cost(π_{<k} | S_β ∩ U)` is at most
`φ_k^cost(π | U) + 3 log₂(1 / π(S_β ∩ U)) - (1 / 4) log₂(1 / α)`. -/
theorem phiCost_highCost_drop (hr : 2 ≤ r) {C_A C_B α : ℝ} (hα0 : 0 < α)
    (hα_ub : α < (r : ℝ) ^ (-(cMain * (r : ℝ))))
    (hCA : 2 * cMain * Real.logb 2 ((r : ℝ) / α) ≤ C_A)
    (hCB : 2 * cMain * Real.logb 2 ((r : ℝ) / α) ≤ C_B)
    (π : GenProtocol (Fin (k + 1) → X) (Fin (k + 1) → Y) r Msg) (μ : PMF (X × Y))
    (hrect : HasRectProp π (prodDist μ (k + 1)))
    {U : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg)}
    (hU : IsPartialRectEvent U)
    (SMid : Set (X × (Fin k → Y) × Transcript r Msg))
    (hcase : SMid = highThetaMid C_A C_B α π μ U ∨
             SMid = highChiAMid C_A C_B α π μ U ∨
             SMid = highChiBMid C_A C_B α π μ U)
    (hSUpos : 0 < evProb π (liftMid SMid ∩ U)) :
    phiCost C_A C_B α cMain (piLtView π) μ (liftMid SMid ∩ U) ≤
      phiCost C_A C_B α cMain π.toView μ U +
        3 * Real.logb 2 (1 / evProb π (liftMid SMid ∩ U)) -
        (1 / 4) * Real.logb 2 (1 / α) := by
  have hr1 : 1 ≤ r := by omega
  have hUpos : 0 < evProb π U := lt_of_lt_of_le hSUpos (evProb_mono π Set.inter_subset_right)
  have hlogα_pos : 0 < Real.logb 2 (1 / α) :=
    lt_trans (by norm_num) (cMain_log_alpha_gt_const hr hα0 hα_ub)
  have hCA_sub := (cMain_budget_sub_ge hr hα0 hα_ub hCA).2
  have hCB_sub := (cMain_budget_sub_ge hr hα0 hα_ub hCB).2
  have hCA_pos : 0 < C_A - cMain * Real.logb 2 ((r : ℝ) / α) := lt_of_lt_of_le hlogα_pos hCA_sub
  have hCB_pos : 0 < C_B - cMain * Real.logb 2 ((r : ℝ) / α) := lt_of_lt_of_le hlogα_pos hCB_sub
  have hwA0 : 0 ≤ Real.logb 2 (1 / α) / (C_A - cMain * Real.logb 2 ((r : ℝ) / α)) :=
    div_nonneg hlogα_pos.le hCA_pos.le
  have hwA1 : Real.logb 2 (1 / α) / (C_A - cMain * Real.logb 2 ((r : ℝ) / α)) ≤ 1 :=
    (div_le_one hCA_pos).mpr hCA_sub
  have hwB0 : 0 ≤ Real.logb 2 (1 / α) / (C_B - cMain * Real.logb 2 ((r : ℝ) / α)) :=
    div_nonneg hlogα_pos.le hCB_pos.le
  have hwB1 : Real.logb 2 (1 / α) / (C_B - cMain * Real.logb 2 ((r : ℝ) / α)) ≤ 1 :=
    (div_le_one hCB_pos).mpr hCB_sub
  have hcond_pos : 0 < evProbCond π (liftMid SMid) U := by
    rw [evProbCond_eq_div]; exact div_pos hSUpos hUpos
  have hlog_cond_nn : 0 ≤ Real.logb 2 (1 / evProbCond π (liftMid SMid) U) :=
    Real.logb_nonneg (by norm_num) ((one_le_div hcond_pos).mpr (evProbCond_le_one ..))
  have hlog_U_nn : 0 ≤ Real.logb 2 (1 / evProb π U) :=
    Real.logb_nonneg (by norm_num) ((one_le_div hUpos).mpr (evProb_le_one ..))
  have hlog_SU_eq : Real.logb 2 (1 / evProb π (liftMid SMid ∩ U)) =
      Real.logb 2 (1 / evProbCond π (liftMid SMid) U) + Real.logb 2 (1 / evProb π U) := by
    rw [evProbCond_eq_div, one_div_div,
      show 1 / evProb π (liftMid SMid ∩ U) =
        (evProb π U / evProb π (liftMid SMid ∩ U)) * (1 / evProb π U) by
          field_simp [hUpos.ne', hSUpos.ne'],
      Real.logb_mul (div_pos hUpos hSUpos).ne' (one_div_pos.mpr hUpos).ne']
  have hlog_a_neg_half : Real.logb 2 (α ^ (-(1 / 2 : ℝ))) = (1 / 2) * Real.logb 2 (1 / α) := by
    rw [Real.logb_rpow_eq_mul_logb_of_pos hα0, Real.logb_div one_ne_zero hα0.ne',
      Real.logb_one, zero_sub]
    ring
  have hlog_a_lo : Real.logb 2 (α ^ ((1 / 32 : ℝ)) * evProb π U) =
      -(1 / 32) * Real.logb 2 (1 / α) - Real.logb 2 (1 / evProb π U) := by
    rw [Real.logb_mul (Real.rpow_pos_of_pos hα0 _).ne' hUpos.ne',
      Real.logb_rpow_eq_mul_logb_of_pos hα0, Real.logb_div one_ne_zero hα0.ne',
      Real.logb_div one_ne_zero hUpos.ne', Real.logb_one, zero_sub, zero_sub]
    ring
  have hlog_A_hi :
      Real.logb 2 ((2 : ℝ) ^ (C_A - cMain * Real.logb 2 ((r : ℝ) / α))) =
        C_A - cMain * Real.logb 2 ((r : ℝ) / α) :=
    Real.logb_rpow (by norm_num) (by norm_num)
  have hlog_A_lo :
      Real.logb 2 ((2 : ℝ) ^ (-(1 / 32 : ℝ) * (C_A - cMain * Real.logb 2 ((r : ℝ) / α))) *
          evProb π U) =
        -(1 / 32) * (C_A - cMain * Real.logb 2 ((r : ℝ) / α)) -
          Real.logb 2 (1 / evProb π U) := by
    rw [Real.logb_mul (Real.rpow_pos_of_pos two_pos _).ne' hUpos.ne',
      Real.logb_rpow (by norm_num) (by norm_num), Real.logb_div one_ne_zero hUpos.ne',
      Real.logb_one, zero_sub]
    ring
  have hlog_B_hi :
      Real.logb 2 ((2 : ℝ) ^ (C_B - cMain * Real.logb 2 ((r : ℝ) / α))) =
        C_B - cMain * Real.logb 2 ((r : ℝ) / α) :=
    Real.logb_rpow (by norm_num) (by norm_num)
  have hlog_B_lo :
      Real.logb 2 ((2 : ℝ) ^ (-(1 / 32 : ℝ) * (C_B - cMain * Real.logb 2 ((r : ℝ) / α))) *
          evProb π U) =
        -(1 / 32) * (C_B - cMain * Real.logb 2 ((r : ℝ) / α)) -
          Real.logb 2 (1 / evProb π U) := by
    rw [Real.logb_mul (Real.rpow_pos_of_pos two_pos _).ne' hUpos.ne',
      Real.logb_rpow (by norm_num) (by norm_num), Real.logb_div one_ne_zero hUpos.ne',
      Real.logb_one, zero_sub]
    ring
  rw [phiCost_eq, phiCost_eq, hlog_SU_eq]
  rcases hcase with rfl | rfl | rfl
  · -- Case 1: High `θ`-cost (`high_cost.tex:22-34`).
    have hth : Real.logb 2 (thetaCostView (piLtView π) (prodDist μ k)
        (liftMid (highThetaMid C_A C_B α π μ U) ∩ U)) ≤
        Real.logb 2 (thetaCostView π.toView (prodDist μ (k + 1)) U) +
          Real.logb 2 (1 / evProbCond π (liftMid (highThetaMid C_A C_B α π μ U)) U) -
          Real.logb 2 (α ^ (-(1 / 2 : ℝ))) :=
      lem_cost_drop_thec hr1 π μ hrect hU (highThetaMid C_A C_B α π μ U) hSUpos
        (Real.rpow_pos_of_pos hα0 _) (fun xk ylt m hm => hm.1)
    have hA : Real.logb 2 (chiSqCostAView (piLtView π) (prodDist μ k)
        (liftMid (highThetaMid C_A C_B α π μ U) ∩ U)) ≤
        Real.logb 2 (chiSqCostAView π.toView (prodDist μ (k + 1)) U) +
          Real.logb 2 (1 / evProbCond π (liftMid (highThetaMid C_A C_B α π μ U)) U) -
          Real.logb 2
            ((2 : ℝ) ^ (-(1 / 32 : ℝ) * (C_A - cMain * Real.logb 2 ((r : ℝ) / α))) *
              evProb π U) :=
      lem_cost_drop_chis_A hr1 π μ hrect hU (highThetaMid C_A C_B α π μ U) hSUpos
        (mul_pos (Real.rpow_pos_of_pos two_pos _) hUpos) (fun xk ylt m hm => hm.2.1)
    have hB : Real.logb 2 (chiSqCostBView (piLtView π) (prodDist μ k)
        (liftMid (highThetaMid C_A C_B α π μ U) ∩ U)) ≤
        Real.logb 2 (chiSqCostBView π.toView (prodDist μ (k + 1)) U) +
          Real.logb 2 (1 / evProbCond π (liftMid (highThetaMid C_A C_B α π μ U)) U) -
          Real.logb 2
            ((2 : ℝ) ^ (-(1 / 32 : ℝ) * (C_B - cMain * Real.logb 2 ((r : ℝ) / α))) *
              evProb π U) :=
      lem_cost_drop_chis_B hr1 π μ hrect hU (highThetaMid C_A C_B α π μ U) hSUpos
        (mul_pos (Real.rpow_pos_of_pos two_pos _) hUpos) (fun xk ylt m hm => hm.2.2)
    rw [hlog_a_neg_half] at hth
    rw [hlog_A_lo] at hA
    rw [hlog_B_lo] at hB
    have hA_w : (Real.logb 2 (1 / α) / (C_A - cMain * Real.logb 2 ((r : ℝ) / α))) *
        Real.logb 2 (chiSqCostAView (piLtView π) (prodDist μ k)
          (liftMid (highThetaMid C_A C_B α π μ U) ∩ U)) ≤
        (Real.logb 2 (1 / α) / (C_A - cMain * Real.logb 2 ((r : ℝ) / α))) *
          Real.logb 2 (chiSqCostAView π.toView (prodDist μ (k + 1)) U) +
        Real.logb 2 (1 / evProbCond π (liftMid (highThetaMid C_A C_B α π μ U)) U) +
        (1 / 32) * Real.logb 2 (1 / α) + Real.logb 2 (1 / evProb π U) := by
      have hcancel : (Real.logb 2 (1 / α) / (C_A - cMain * Real.logb 2 ((r : ℝ) / α))) *
          ((1 / 32) * (C_A - cMain * Real.logb 2 ((r : ℝ) / α))) =
          (1 / 32) * Real.logb 2 (1 / α) := by field_simp [hCA_pos.ne']
      calc
        _ ≤ (Real.logb 2 (1 / α) / (C_A - cMain * Real.logb 2 ((r : ℝ) / α))) *
              (Real.logb 2 (chiSqCostAView π.toView (prodDist μ (k + 1)) U) +
                Real.logb 2 (1 / evProbCond π (liftMid (highThetaMid C_A C_B α π μ U)) U) +
                (1 / 32) * (C_A - cMain * Real.logb 2 ((r : ℝ) / α)) +
                Real.logb 2 (1 / evProb π U)) :=
            mul_le_mul_of_nonneg_left (by linarith) hwA0
        _ = (Real.logb 2 (1 / α) / (C_A - cMain * Real.logb 2 ((r : ℝ) / α))) *
              Real.logb 2 (chiSqCostAView π.toView (prodDist μ (k + 1)) U) +
            (Real.logb 2 (1 / α) / (C_A - cMain * Real.logb 2 ((r : ℝ) / α))) *
              Real.logb 2 (1 / evProbCond π (liftMid (highThetaMid C_A C_B α π μ U)) U) +
            (1 / 32) * Real.logb 2 (1 / α) +
            (Real.logb 2 (1 / α) / (C_A - cMain * Real.logb 2 ((r : ℝ) / α))) *
              Real.logb 2 (1 / evProb π U) := by
            rw [mul_add, mul_add, mul_add, hcancel]
        _ ≤ _ := by
            linarith [mul_le_of_le_one_left hlog_cond_nn hwA1,
              mul_le_of_le_one_left hlog_U_nn hwA1]
    have hB_w : (Real.logb 2 (1 / α) / (C_B - cMain * Real.logb 2 ((r : ℝ) / α))) *
        Real.logb 2 (chiSqCostBView (piLtView π) (prodDist μ k)
          (liftMid (highThetaMid C_A C_B α π μ U) ∩ U)) ≤
        (Real.logb 2 (1 / α) / (C_B - cMain * Real.logb 2 ((r : ℝ) / α))) *
          Real.logb 2 (chiSqCostBView π.toView (prodDist μ (k + 1)) U) +
        Real.logb 2 (1 / evProbCond π (liftMid (highThetaMid C_A C_B α π μ U)) U) +
        (1 / 32) * Real.logb 2 (1 / α) + Real.logb 2 (1 / evProb π U) := by
      have hcancel : (Real.logb 2 (1 / α) / (C_B - cMain * Real.logb 2 ((r : ℝ) / α))) *
          ((1 / 32) * (C_B - cMain * Real.logb 2 ((r : ℝ) / α))) =
          (1 / 32) * Real.logb 2 (1 / α) := by field_simp [hCB_pos.ne']
      calc
        _ ≤ (Real.logb 2 (1 / α) / (C_B - cMain * Real.logb 2 ((r : ℝ) / α))) *
              (Real.logb 2 (chiSqCostBView π.toView (prodDist μ (k + 1)) U) +
                Real.logb 2 (1 / evProbCond π (liftMid (highThetaMid C_A C_B α π μ U)) U) +
                (1 / 32) * (C_B - cMain * Real.logb 2 ((r : ℝ) / α)) +
                Real.logb 2 (1 / evProb π U)) :=
            mul_le_mul_of_nonneg_left (by linarith) hwB0
        _ = (Real.logb 2 (1 / α) / (C_B - cMain * Real.logb 2 ((r : ℝ) / α))) *
              Real.logb 2 (chiSqCostBView π.toView (prodDist μ (k + 1)) U) +
            (Real.logb 2 (1 / α) / (C_B - cMain * Real.logb 2 ((r : ℝ) / α))) *
              Real.logb 2 (1 / evProbCond π (liftMid (highThetaMid C_A C_B α π μ U)) U) +
            (1 / 32) * Real.logb 2 (1 / α) +
            (Real.logb 2 (1 / α) / (C_B - cMain * Real.logb 2 ((r : ℝ) / α))) *
              Real.logb 2 (1 / evProb π U) := by
            rw [mul_add, mul_add, mul_add, hcancel]
        _ ≤ _ := by
            linarith [mul_le_of_le_one_left hlog_cond_nn hwB1,
              mul_le_of_le_one_left hlog_U_nn hwB1]
    linarith
  · -- Case 2: High `χ²_A`-cost (`high_cost.tex:49-61`).
    have hth : Real.logb 2 (thetaCostView (piLtView π) (prodDist μ k)
        (liftMid (highChiAMid C_A C_B α π μ U) ∩ U)) ≤
        Real.logb 2 (thetaCostView π.toView (prodDist μ (k + 1)) U) +
          Real.logb 2 (1 / evProbCond π (liftMid (highChiAMid C_A C_B α π μ U)) U) -
          Real.logb 2 (α ^ ((1 / 32 : ℝ)) * evProb π U) :=
      lem_cost_drop_thec hr1 π μ hrect hU (highChiAMid C_A C_B α π μ U) hSUpos
        (mul_pos (Real.rpow_pos_of_pos hα0 _) hUpos) (fun xk ylt m hm => hm.1)
    have hA : Real.logb 2 (chiSqCostAView (piLtView π) (prodDist μ k)
        (liftMid (highChiAMid C_A C_B α π μ U) ∩ U)) ≤
        Real.logb 2 (chiSqCostAView π.toView (prodDist μ (k + 1)) U) +
          Real.logb 2 (1 / evProbCond π (liftMid (highChiAMid C_A C_B α π μ U)) U) -
          Real.logb 2 ((2 : ℝ) ^ (C_A - cMain * Real.logb 2 ((r : ℝ) / α))) :=
      lem_cost_drop_chis_A hr1 π μ hrect hU (highChiAMid C_A C_B α π μ U) hSUpos
        (Real.rpow_pos_of_pos two_pos _) (fun xk ylt m hm => hm.2.2.1)
    have hB : Real.logb 2 (chiSqCostBView (piLtView π) (prodDist μ k)
        (liftMid (highChiAMid C_A C_B α π μ U) ∩ U)) ≤
        Real.logb 2 (chiSqCostBView π.toView (prodDist μ (k + 1)) U) +
          Real.logb 2 (1 / evProbCond π (liftMid (highChiAMid C_A C_B α π μ U)) U) -
          Real.logb 2
            ((2 : ℝ) ^ (-(1 / 32 : ℝ) * (C_B - cMain * Real.logb 2 ((r : ℝ) / α))) *
              evProb π U) :=
      lem_cost_drop_chis_B hr1 π μ hrect hU (highChiAMid C_A C_B α π μ U) hSUpos
        (mul_pos (Real.rpow_pos_of_pos two_pos _) hUpos) (fun xk ylt m hm => hm.2.2.2)
    rw [hlog_a_lo] at hth
    rw [hlog_A_hi] at hA
    rw [hlog_B_lo] at hB
    have hA_w : (Real.logb 2 (1 / α) / (C_A - cMain * Real.logb 2 ((r : ℝ) / α))) *
        Real.logb 2 (chiSqCostAView (piLtView π) (prodDist μ k)
          (liftMid (highChiAMid C_A C_B α π μ U) ∩ U)) ≤
        (Real.logb 2 (1 / α) / (C_A - cMain * Real.logb 2 ((r : ℝ) / α))) *
          Real.logb 2 (chiSqCostAView π.toView (prodDist μ (k + 1)) U) +
        Real.logb 2 (1 / evProbCond π (liftMid (highChiAMid C_A C_B α π μ U)) U) -
        Real.logb 2 (1 / α) := by
      have hcancel : (Real.logb 2 (1 / α) / (C_A - cMain * Real.logb 2 ((r : ℝ) / α))) *
          (C_A - cMain * Real.logb 2 ((r : ℝ) / α)) = Real.logb 2 (1 / α) := by
        field_simp [hCA_pos.ne']
      calc
        _ ≤ (Real.logb 2 (1 / α) / (C_A - cMain * Real.logb 2 ((r : ℝ) / α))) *
              (Real.logb 2 (chiSqCostAView π.toView (prodDist μ (k + 1)) U) +
                Real.logb 2 (1 / evProbCond π (liftMid (highChiAMid C_A C_B α π μ U)) U) -
                (C_A - cMain * Real.logb 2 ((r : ℝ) / α))) :=
            mul_le_mul_of_nonneg_left hA hwA0
        _ = (Real.logb 2 (1 / α) / (C_A - cMain * Real.logb 2 ((r : ℝ) / α))) *
              Real.logb 2 (chiSqCostAView π.toView (prodDist μ (k + 1)) U) +
            (Real.logb 2 (1 / α) / (C_A - cMain * Real.logb 2 ((r : ℝ) / α))) *
              Real.logb 2 (1 / evProbCond π (liftMid (highChiAMid C_A C_B α π μ U)) U) -
            Real.logb 2 (1 / α) := by
            rw [mul_sub, mul_add, hcancel]
        _ ≤ _ := by linarith [mul_le_of_le_one_left hlog_cond_nn hwA1]
    have hB_w : (Real.logb 2 (1 / α) / (C_B - cMain * Real.logb 2 ((r : ℝ) / α))) *
        Real.logb 2 (chiSqCostBView (piLtView π) (prodDist μ k)
          (liftMid (highChiAMid C_A C_B α π μ U) ∩ U)) ≤
        (Real.logb 2 (1 / α) / (C_B - cMain * Real.logb 2 ((r : ℝ) / α))) *
          Real.logb 2 (chiSqCostBView π.toView (prodDist μ (k + 1)) U) +
        Real.logb 2 (1 / evProbCond π (liftMid (highChiAMid C_A C_B α π μ U)) U) +
        (1 / 32) * Real.logb 2 (1 / α) + Real.logb 2 (1 / evProb π U) := by
      have hcancel : (Real.logb 2 (1 / α) / (C_B - cMain * Real.logb 2 ((r : ℝ) / α))) *
          ((1 / 32) * (C_B - cMain * Real.logb 2 ((r : ℝ) / α))) =
          (1 / 32) * Real.logb 2 (1 / α) := by field_simp [hCB_pos.ne']
      calc
        _ ≤ (Real.logb 2 (1 / α) / (C_B - cMain * Real.logb 2 ((r : ℝ) / α))) *
              (Real.logb 2 (chiSqCostBView π.toView (prodDist μ (k + 1)) U) +
                Real.logb 2 (1 / evProbCond π (liftMid (highChiAMid C_A C_B α π μ U)) U) +
                (1 / 32) * (C_B - cMain * Real.logb 2 ((r : ℝ) / α)) +
                Real.logb 2 (1 / evProb π U)) :=
            mul_le_mul_of_nonneg_left (by linarith) hwB0
        _ = (Real.logb 2 (1 / α) / (C_B - cMain * Real.logb 2 ((r : ℝ) / α))) *
              Real.logb 2 (chiSqCostBView π.toView (prodDist μ (k + 1)) U) +
            (Real.logb 2 (1 / α) / (C_B - cMain * Real.logb 2 ((r : ℝ) / α))) *
              Real.logb 2 (1 / evProbCond π (liftMid (highChiAMid C_A C_B α π μ U)) U) +
            (1 / 32) * Real.logb 2 (1 / α) +
            (Real.logb 2 (1 / α) / (C_B - cMain * Real.logb 2 ((r : ℝ) / α))) *
              Real.logb 2 (1 / evProb π U) := by
            rw [mul_add, mul_add, mul_add, hcancel]
        _ ≤ _ := by
            linarith [mul_le_of_le_one_left hlog_cond_nn hwB1,
              mul_le_of_le_one_left hlog_U_nn hwB1]
    linarith
  · -- Case 3: High `χ²_B`-cost (`high_cost.tex:76-88`).
    have hth : Real.logb 2 (thetaCostView (piLtView π) (prodDist μ k)
        (liftMid (highChiBMid C_A C_B α π μ U) ∩ U)) ≤
        Real.logb 2 (thetaCostView π.toView (prodDist μ (k + 1)) U) +
          Real.logb 2 (1 / evProbCond π (liftMid (highChiBMid C_A C_B α π μ U)) U) -
          Real.logb 2 (α ^ ((1 / 32 : ℝ)) * evProb π U) :=
      lem_cost_drop_thec hr1 π μ hrect hU (highChiBMid C_A C_B α π μ U) hSUpos
        (mul_pos (Real.rpow_pos_of_pos hα0 _) hUpos) (fun xk ylt m hm => hm.1)
    have hA : Real.logb 2 (chiSqCostAView (piLtView π) (prodDist μ k)
        (liftMid (highChiBMid C_A C_B α π μ U) ∩ U)) ≤
        Real.logb 2 (chiSqCostAView π.toView (prodDist μ (k + 1)) U) +
          Real.logb 2 (1 / evProbCond π (liftMid (highChiBMid C_A C_B α π μ U)) U) -
          Real.logb 2
            ((2 : ℝ) ^ (-(1 / 32 : ℝ) * (C_A - cMain * Real.logb 2 ((r : ℝ) / α))) *
              evProb π U) :=
      lem_cost_drop_chis_A hr1 π μ hrect hU (highChiBMid C_A C_B α π μ U) hSUpos
        (mul_pos (Real.rpow_pos_of_pos two_pos _) hUpos) (fun xk ylt m hm => hm.2.2.1)
    have hB : Real.logb 2 (chiSqCostBView (piLtView π) (prodDist μ k)
        (liftMid (highChiBMid C_A C_B α π μ U) ∩ U)) ≤
        Real.logb 2 (chiSqCostBView π.toView (prodDist μ (k + 1)) U) +
          Real.logb 2 (1 / evProbCond π (liftMid (highChiBMid C_A C_B α π μ U)) U) -
          Real.logb 2 ((2 : ℝ) ^ (C_B - cMain * Real.logb 2 ((r : ℝ) / α))) :=
      lem_cost_drop_chis_B hr1 π μ hrect hU (highChiBMid C_A C_B α π μ U) hSUpos
        (Real.rpow_pos_of_pos two_pos _) (fun xk ylt m hm => hm.2.2.2.2)
    rw [hlog_a_lo] at hth
    rw [hlog_A_lo] at hA
    rw [hlog_B_hi] at hB
    have hA_w : (Real.logb 2 (1 / α) / (C_A - cMain * Real.logb 2 ((r : ℝ) / α))) *
        Real.logb 2 (chiSqCostAView (piLtView π) (prodDist μ k)
          (liftMid (highChiBMid C_A C_B α π μ U) ∩ U)) ≤
        (Real.logb 2 (1 / α) / (C_A - cMain * Real.logb 2 ((r : ℝ) / α))) *
          Real.logb 2 (chiSqCostAView π.toView (prodDist μ (k + 1)) U) +
        Real.logb 2 (1 / evProbCond π (liftMid (highChiBMid C_A C_B α π μ U)) U) +
        (1 / 32) * Real.logb 2 (1 / α) + Real.logb 2 (1 / evProb π U) := by
      have hcancel : (Real.logb 2 (1 / α) / (C_A - cMain * Real.logb 2 ((r : ℝ) / α))) *
          ((1 / 32) * (C_A - cMain * Real.logb 2 ((r : ℝ) / α))) =
          (1 / 32) * Real.logb 2 (1 / α) := by field_simp [hCA_pos.ne']
      calc
        _ ≤ (Real.logb 2 (1 / α) / (C_A - cMain * Real.logb 2 ((r : ℝ) / α))) *
              (Real.logb 2 (chiSqCostAView π.toView (prodDist μ (k + 1)) U) +
                Real.logb 2 (1 / evProbCond π (liftMid (highChiBMid C_A C_B α π μ U)) U) +
                (1 / 32) * (C_A - cMain * Real.logb 2 ((r : ℝ) / α)) +
                Real.logb 2 (1 / evProb π U)) :=
            mul_le_mul_of_nonneg_left (by linarith) hwA0
        _ = (Real.logb 2 (1 / α) / (C_A - cMain * Real.logb 2 ((r : ℝ) / α))) *
              Real.logb 2 (chiSqCostAView π.toView (prodDist μ (k + 1)) U) +
            (Real.logb 2 (1 / α) / (C_A - cMain * Real.logb 2 ((r : ℝ) / α))) *
              Real.logb 2 (1 / evProbCond π (liftMid (highChiBMid C_A C_B α π μ U)) U) +
            (1 / 32) * Real.logb 2 (1 / α) +
            (Real.logb 2 (1 / α) / (C_A - cMain * Real.logb 2 ((r : ℝ) / α))) *
              Real.logb 2 (1 / evProb π U) := by
            rw [mul_add, mul_add, mul_add, hcancel]
        _ ≤ _ := by
            linarith [mul_le_of_le_one_left hlog_cond_nn hwA1,
              mul_le_of_le_one_left hlog_U_nn hwA1]
    have hB_w : (Real.logb 2 (1 / α) / (C_B - cMain * Real.logb 2 ((r : ℝ) / α))) *
        Real.logb 2 (chiSqCostBView (piLtView π) (prodDist μ k)
          (liftMid (highChiBMid C_A C_B α π μ U) ∩ U)) ≤
        (Real.logb 2 (1 / α) / (C_B - cMain * Real.logb 2 ((r : ℝ) / α))) *
          Real.logb 2 (chiSqCostBView π.toView (prodDist μ (k + 1)) U) +
        Real.logb 2 (1 / evProbCond π (liftMid (highChiBMid C_A C_B α π μ U)) U) -
        Real.logb 2 (1 / α) := by
      have hcancel : (Real.logb 2 (1 / α) / (C_B - cMain * Real.logb 2 ((r : ℝ) / α))) *
          (C_B - cMain * Real.logb 2 ((r : ℝ) / α)) = Real.logb 2 (1 / α) := by
        field_simp [hCB_pos.ne']
      calc
        _ ≤ (Real.logb 2 (1 / α) / (C_B - cMain * Real.logb 2 ((r : ℝ) / α))) *
              (Real.logb 2 (chiSqCostBView π.toView (prodDist μ (k + 1)) U) +
                Real.logb 2 (1 / evProbCond π (liftMid (highChiBMid C_A C_B α π μ U)) U) -
                (C_B - cMain * Real.logb 2 ((r : ℝ) / α))) :=
            mul_le_mul_of_nonneg_left hB hwB0
        _ = (Real.logb 2 (1 / α) / (C_B - cMain * Real.logb 2 ((r : ℝ) / α))) *
              Real.logb 2 (chiSqCostBView π.toView (prodDist μ (k + 1)) U) +
            (Real.logb 2 (1 / α) / (C_B - cMain * Real.logb 2 ((r : ℝ) / α))) *
              Real.logb 2 (1 / evProbCond π (liftMid (highChiBMid C_A C_B α π μ U)) U) -
            Real.logb 2 (1 / α) := by
            rw [mul_sub, mul_add, hcancel]
        _ ≤ _ := by linarith [mul_le_of_le_one_left hlog_cond_nn hwB1]
    linarith

/-- Claim `cl_high_cost` (`high_cost.tex:160-253`): if a resolved piece `G_{β, b}` of one of the
three high-cost sets `S_β` carries at least `2⁻⁶` of `U`'s weighted advantage, then
`((π_{<k}) | G_β, E_{β, b})` witnesses `InductionTarget`. -/
theorem cl_high_cost (hr : 2 ≤ r) {C_A C_B α : ℝ} (hα0 : 0 < α)
    (hα_ub : α < (r : ℝ) ^ (-(cMain * (r : ℝ))))
    (hCA : 2 * cMain * Real.logb 2 ((r : ℝ) / α) ≤ C_A)
    (hCB : 2 * cMain * Real.logb 2 ((r : ℝ) / α) ≤ C_B)
    (π : GenProtocol (Fin (k + 1) → X) (Fin (k + 1) → Y) r Msg) (μ : PMF (X × Y))
    (f : X → Y → Bool) (hrect : HasRectProp π (prodDist μ (k + 1)))
    {V U : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg)}
    (hVrect : IsRectEvent π.toView V) (hVpos : (2 : ℝ) ^ (-12 : ℤ) ≤ evProb π V)
    (hVadv : 0 < expectedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1) (fun p => p.2.2) V)
    (hU : IsMaxU π f V U)
    (SMid : Set (X × (Fin k → Y) × Transcript r Msg))
    (hcase : SMid = highThetaMid C_A C_B α π μ U ∨
             SMid = highChiAMid C_A C_B α π μ U ∨
             SMid = highChiBMid C_A C_B α π μ U)
    (res : ResolveResult (piLtView π) (liftMid SMid ∩ U) (prodDist μ k) (xorFun f k)
      ((2 : ℝ) ^ (-12 : ℤ)))
    (b : Bool)
    (hGb_adv : (2 : ℝ) ^ (-6 : ℤ) *
        weightedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1)
          (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) U ≤
        weightedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1)
          (fun p => (lastCoord p.1, initVec p.2.1, p.2.2))
          (res.G ∩ {p | ((piLtView π).yOf p, (piLtView π).mOf p) ∈ res.E b})) :
    InductionTarget C_A C_B α π μ f V := by
  have hS : IsPartialRectEvent (liftMid SMid) := isPartialRectEvent_of_mid SMid
  have hbridge := resolve_piLt_bridge hr hα0 hα_ub hCA hCB π μ f hrect hVrect hVpos hVadv hU
    hS res b hGb_adv
  set Gb := res.G ∩ {p | ((piLtView π).yOf p, (piLtView π).mOf p) ∈ res.E b}
  set vG := (piLtView π).filterView res.G res.G_supp
  set π_new := vG.toGenProtocol
  set V_new : Set ((Fin k → X) × (Fin k → Y) × Transcript r (MsgLt X r Msg)) :=
    {q | (q.2.1, q.2.2) ∈ res.E b}
  rcases hbridge with ⟨hGb_pt, hGb_sub_SU, _, hGb_pos, hπ_new_rect, hV_new_rect, hVnew_ge,
    hphiCost_res, hadv_eq, hmaj⟩
  have hVpos0 : 0 < evProb π V := lt_of_lt_of_le (by norm_num) hVpos
  obtain ⟨hUpos, hUadv⟩ := max_U_pos π f (prop_cs_partial_iii hVrect) hVpos0 hVadv hU
  have hSUpos : 0 < evProb π (liftMid SMid ∩ U) :=
    lt_of_lt_of_le hGb_pos (evProb_mono π hGb_sub_SU)
  have hGb_sub_U : Gb ⊆ U := hGb_sub_SU.trans Set.inter_subset_right
  have hcost_drop := phiCost_highCost_drop hr hα0 hα_ub hCA hCB π μ hrect hU.1 SMid hcase hSUpos
  have hlog_SU_le_Gb :
      Real.logb 2 (1 / evProb π (liftMid SMid ∩ U)) ≤ Real.logb 2 (1 / evProb π Gb) :=
    Real.logb_le_logb_of_le (by norm_num) (one_div_pos.mpr hSUpos)
      (one_div_le_one_div_of_le hGb_pos (evProb_mono π hGb_sub_SU))
  have hcost_tot : phiCost C_A C_B α cMain π_new.toView μ V_new ≤
      phiCost C_A C_B α cMain π.toView μ U + 6 * Real.logb 2 (1 / evProb π Gb) -
        (1 / 8) * Real.logb 2 (1 / α) := by
    have hlogα_pos := cMain_log_alpha_gt_const hr hα0 hα_ub
    linarith
  have hGb_adv_pos : 0 < expectedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1)
      (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) Gb := by
    have hUw : 0 < weightedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1)
        (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) U := by
      rw [weightedAdvOn_eq_evProb_mul_expectedAdvOn]; exact mul_pos hUpos hUadv
    have hGw : 0 < weightedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1)
        (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) Gb :=
      lt_of_lt_of_le (mul_pos (by norm_num) hUw) hGb_adv
    rw [weightedAdvOn_eq_evProb_mul_expectedAdvOn] at hGw
    exact (mul_pos_iff_of_pos_left hGb_pos).mp hGw
  have hGb_inter_U : Gb ∩ U = Gb := Set.inter_eq_left.mpr hGb_sub_U
  have hadv_decs : expectedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1)
      (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) Gb ≤
      expectedAdvOn π_new (fun p => xorFun f k p.1 p.2.1) (fun p => p.2.2) V_new := by
    rw [hadv_eq]
    have h1 := lem_cost_decs_adv_part1 π μ f hrect.hasPartialRectProp hGb_pt hU.1
      (by rwa [hGb_inter_U]) b (by simpa only [hGb_inter_U] using hmaj)
    simpa only [hGb_inter_U] using h1
  have hnew_adv_pos : 0 < expectedAdvOn π_new (fun p => xorFun f k p.1 p.2.1)
      (fun p => p.2.2) V_new := lt_of_lt_of_le hGb_adv_pos hadv_decs
  have hphiAdv_le : phiAdv π_new.toView f V_new ≤ phiPtAdv π f Gb := by
    rw [phiAdv_eq, phiPtAdv_eq]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact Real.logb_le_logb_of_le (by norm_num) (inv_pos.mpr hnew_adv_pos)
      (inv_anti₀ hGb_adv_pos hadv_decs)
  have hmaxU := (lem_max_U hα0 (cMain_alpha_lt_one hr hα_ub)
    (cMain_budget_sub_ge hr hα0 hα_ub hCA).2 (cMain_budget_sub_ge hr hα0 hα_ub hCB).2
    π μ f hrect hVrect hVpos0 hVadv hU).2
  have hcond_UV_pos : 0 < evProbCond π U V := by
    rw [evProbCond_eq_div, Set.inter_eq_left.mpr hU.2.1]; exact div_pos hUpos hVpos0
  have hlog_UV_nn : 0 ≤ Real.logb 2 (1 / evProbCond π U V) :=
    Real.logb_nonneg (by norm_num) ((one_le_div hcond_UV_pos).mpr (evProbCond_le_one ..))
  have hlog_UV_eq : Real.logb 2 (1 / evProbCond π U V) =
      Real.logb 2 (1 / evProb π U) - Real.logb 2 (1 / evProb π V) := by
    rw [evProbCond_eq_div, Set.inter_eq_left.mpr hU.2.1, one_div_div,
      show evProb π V / evProb π U = (1 / evProb π U) / (1 / evProb π V) by
        field_simp [hUpos.ne', hVpos0.ne'],
      Real.logb_div (one_div_pos.mpr hUpos).ne' (one_div_pos.mpr hVpos0).ne']
  have hlog_V_le : Real.logb 2 (1 / evProb π V) ≤ 12 := by
    have h1 : 1 / evProb π V ≤ (2 : ℝ) ^ (12 : ℕ) := by
      rw [div_le_iff₀ hVpos0]
      have : (2 : ℝ) ^ (-12 : ℤ) * (2 : ℝ) ^ (12 : ℕ) = 1 := by norm_num
      nlinarith
    calc
      Real.logb 2 (1 / evProb π V) ≤ Real.logb 2 ((2 : ℝ) ^ (12 : ℕ)) :=
        Real.logb_le_logb_of_le (by norm_num) (one_div_pos.mpr hVpos0) h1
      _ = 12 := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
  have hp2 := prop_max_U_part2 π f hGb_sub_U hUpos hUadv (s := (2 : ℝ) ^ (6 : ℕ)) (t := 6)
    (by norm_num) (by norm_num) (by
      have hmul := mul_le_mul_of_nonneg_left hGb_adv
        (by norm_num : (0 : ℝ) ≤ (2 : ℝ) ^ (6 : ℕ))
      rw [← mul_assoc, show (2 : ℝ) ^ (6 : ℕ) * (2 : ℝ) ^ (-6 : ℤ) = 1 by norm_num,
        one_mul] at hmul
      exact hmul)
  have hlog_s : Real.logb 2 ((2 : ℝ) ^ (6 : ℕ)) = 6 := by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
  rw [hlog_s] at hp2
  have hlogα_gt := cMain_log_alpha_gt_const hr hα0 hα_ub
  refine ⟨π_new, V_new, hπ_new_rect, hV_new_rect, hVnew_ge, hnew_adv_pos, ?_⟩
  rw [phi_eq]
  rw [phiPt_eq] at hmaxU
  linarith

/-- Helper: resolving a single partial-rectangle sub-event `S ∩ U` when neither `G_0` nor `G_1`
achieves `2⁻⁶` of `U`'s weighted advantage bounds the total weighted advantage of `S ∩ U` by
`2⁻⁴` of `U`'s weighted advantage (`high_cost.tex:172-187`, `low_cost.tex:83-100`). -/
theorem resolve_weightedAdv_lt_of_small_pieces
    (π : GenProtocol (Fin (k + 1) → X) (Fin (k + 1) → Y) r Msg) (μ : PMF (X × Y))
    (f : X → Y → Bool)
    {V U S : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg)}
    (hU : IsMaxU π f V U) (hUpos : 0 < evProb π U) (hS : IsPartialRectEvent S)
    (res : ResolveResult (piLtView π) (S ∩ U) (prodDist μ k) (xorFun f k)
      ((2 : ℝ) ^ (-12 : ℤ)))
    (hsmall : ∀ b : Bool,
      weightedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1)
        (fun p => (lastCoord p.1, initVec p.2.1, p.2.2))
        (res.G ∩ {p | ((piLtView π).yOf p, (piLtView π).mOf p) ∈ res.E b}) <
      (2 : ℝ) ^ (-6 : ℤ) *
        weightedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1)
          (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) U) :
    weightedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1)
      (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) (S ∩ U) <
    (2 : ℝ) ^ (-4 : ℤ) *
      weightedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1)
        (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) U := by
  let g := fun p : (Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg =>
    xorFun f (k + 1) p.1 p.2.1
  let R := fun p : (Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg =>
    (lastCoord p.1, initVec p.2.1, p.2.2)
  let G0 := res.G ∩ {p | ((piLtView π).yOf p, (piLtView π).mOf p) ∈ res.E false}
  let G1 := res.G ∩ {p | ((piLtView π).yOf p, (piLtView π).mOf p) ∈ res.E true}
  have hG_split : G0 ∪ G1 = res.G := by
    ext p
    simp only [G0, G1, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨hG, _⟩ | ⟨hG, _⟩) <;> exact hG
    · intro hG
      have hmem : ((piLtView π).yOf p, (piLtView π).mOf p) ∈ res.E false ∪ res.E true := by
        rw [res.E_union]; exact Set.mem_univ _
      rcases hmem with h0 | h1
      · exact Or.inl ⟨hG, h0⟩
      · exact Or.inr ⟨hG, h1⟩
  have hG_disj : Disjoint G0 G1 := by
    rw [Set.disjoint_left]
    intro p h0 h1
    exact Set.disjoint_left.mp res.E_disj h0.2 h1.2
  have hSUpt : IsPartialRectEvent (S ∩ U) := prop_cs_partial_iv_pt hS hU.1
  have hB0_pt : IsPartialRectEvent res.B₀ := by
    obtain ⟨SB, hSB, hEq⟩ := res.B₀_rect
    rw [hEq]; exact prop_cs_partial_iv_pt hSUpt (prop_pi_lt_S_rect π hSB)
  have hB1_pt : IsPartialRectEvent res.B₁ := by
    obtain ⟨SB, hSB, hEq⟩ := res.B₁_rect
    rw [hEq]; exact prop_cs_partial_iv_pt hSUpt (prop_pi_lt_S_rect π hSB)
  have hB0_sub : res.B₀ ⊆ S ∩ U := by
    obtain ⟨_, _, hEq⟩ := res.B₀_rect; rw [hEq]; exact Set.inter_subset_left
  have hB1_sub : res.B₁ ⊆ S ∩ U := by
    obtain ⟨_, _, hEq⟩ := res.B₁_rect; rw [hEq]; exact Set.inter_subset_left
  have hB_le : ∀ B : Set _, B ⊆ res.B₀ ∪ res.B₁ → B ⊆ U → IsPartialRectEvent B →
      weightedAdvOn π g R B ≤ (2 : ℝ) ^ (-6 : ℤ) * weightedAdvOn π g R U := by
    intro B hB_sub_union hBU hBpt
    have hcond_le : evProbCond π B U ≤ (2 : ℝ) ^ (-12 : ℤ) := by
      have hbad : evProbCond π (res.B₀ ∪ res.B₁) (S ∩ U) ≤ (2 : ℝ) ^ (-12 : ℤ) :=
        res.bad_prob_le
      have hSUpos : 0 < evProb π (S ∩ U) := by
        obtain ⟨ω, hGω, hωs⟩ := res.G_supp
        obtain ⟨_, _, hGeq⟩ := res.G_rect
        rw [hGeq] at hGω
        exact (evProb_pos_iff π (S ∩ U)).mpr ⟨ω, hGω.1, hωs⟩
      have h1 : evProb π B ≤ (2 : ℝ) ^ (-12 : ℤ) * evProb π (S ∩ U) := by
        have hsub : (res.B₀ ∪ res.B₁) ⊆ S ∩ U := Set.union_subset hB0_sub hB1_sub
        rw [evProbCond_eq_div, Set.inter_eq_left.mpr hsub, div_le_iff₀ hSUpos] at hbad
        exact (evProb_mono π hB_sub_union).trans hbad
      rw [evProbCond_eq_div, Set.inter_eq_left.mpr hBU, div_le_iff₀ hUpos]
      exact h1.trans
        (mul_le_mul_of_nonneg_left (evProb_mono π Set.inter_subset_right) (by norm_num))
    have hsqrt_le : Real.sqrt (evProbCond π B U) ≤ (2 : ℝ) ^ (-6 : ℤ) := by
      calc
        Real.sqrt (evProbCond π B U) ≤ Real.sqrt ((2 : ℝ) ^ (-12 : ℤ)) :=
          Real.sqrt_le_sqrt hcond_le
        _ = (2 : ℝ) ^ (-6 : ℤ) := by
          rw [show (2 : ℝ) ^ (-12 : ℤ) = ((2 : ℝ) ^ (-6 : ℤ)) ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
    exact (prop_max_U_part1 π f hU hUpos hBpt hBU).trans
      (mul_le_mul_of_nonneg_right hsqrt_le (weightedAdvOn_nonneg ..))
  have hB0_adv := hB_le res.B₀ Set.subset_union_left (hB0_sub.trans Set.inter_subset_right) hB0_pt
  have hB1_adv :=
    hB_le res.B₁ Set.subset_union_right (hB1_sub.trans Set.inter_subset_right) hB1_pt
  have hadd1 :=
    lem_adv_super_additivity π g R (Disjoint.union_left res.disj_G_B₁ res.disj_B₀_B₁)
  rw [res.union_eq] at hadd1
  have hadd2 := lem_adv_super_additivity π g R res.disj_G_B₀
  have hadd3 := lem_adv_super_additivity π g R hG_disj
  rw [hG_split] at hadd3
  have hG0 :
      weightedAdvOn π g R G0 < (2 : ℝ) ^ (-6 : ℤ) * weightedAdvOn π g R U := hsmall false
  have hG1 :
      weightedAdvOn π g R G1 < (2 : ℝ) ^ (-6 : ℤ) * weightedAdvOn π g R U := hsmall true
  have h4 : (2 : ℝ) ^ (-4 : ℤ) * weightedAdvOn π g R U =
      4 * ((2 : ℝ) ^ (-6 : ℤ) * weightedAdvOn π g R U) := by norm_num; ring
  change weightedAdvOn π g R (S ∩ U) < (2 : ℝ) ^ (-4 : ℤ) * weightedAdvOn π g R U
  linarith

/-- Lemma `lem_high_cost` (`high_cost.tex:100-254`): if the high-cost union `S_cost↓` contributes
at least `1 / 3` of `U`'s weighted advantage, then `InductionTarget` holds. -/
theorem lem_high_cost (hr : 2 ≤ r) {C_A C_B α : ℝ} (hα0 : 0 < α)
    (hα_ub : α < (r : ℝ) ^ (-(cMain * (r : ℝ))))
    (hCA : 2 * cMain * Real.logb 2 ((r : ℝ) / α) ≤ C_A)
    (hCB : 2 * cMain * Real.logb 2 ((r : ℝ) / α) ≤ C_B)
    (π : GenProtocol (Fin (k + 1) → X) (Fin (k + 1) → Y) r Msg) (μ : PMF (X × Y))
    (f : X → Y → Bool) (hrect : HasRectProp π (prodDist μ (k + 1)))
    {V U : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg)}
    (hVrect : IsRectEvent π.toView V) (hVpos : (2 : ℝ) ^ (-12 : ℤ) ≤ evProb π V)
    (hVadv : 0 < expectedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1) (fun p => p.2.2) V)
    (hU : IsMaxU π f V U)
    (hprem : (1 / 3 : ℝ) *
        weightedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1)
          (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) U ≤
      weightedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1)
        (fun p => (lastCoord p.1, initVec p.2.1, p.2.2))
        (highCostEvent C_A C_B α π μ U ∩ U)) :
    InductionTarget C_A C_B α π μ f V := by
  have hVpos0 : 0 < evProb π V := lt_of_lt_of_le (by norm_num) hVpos
  obtain ⟨hUpos, hUadv⟩ := max_U_pos π f (prop_cs_partial_iii hVrect) hVpos0 hVadv hU
  let g := fun p : (Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg =>
    xorFun f (k + 1) p.1 p.2.1
  let R := fun p : (Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg =>
    (lastCoord p.1, initVec p.2.1, p.2.2)
  have hUw_pos : 0 < weightedAdvOn π g R U := by
    rw [weightedAdvOn_eq_evProb_mul_expectedAdvOn]; exact mul_pos hUpos hUadv
  -- For each of the three high-cost components `SMid`, either `InductionTarget` holds or
  -- its weighted advantage on `liftMid SMid ∩ U` is strictly below `2⁻⁴` of `U`'s.
  have hpiece : ∀ SMid : Set (X × (Fin k → Y) × Transcript r Msg),
      (SMid = highThetaMid C_A C_B α π μ U ∨ SMid = highChiAMid C_A C_B α π μ U ∨
        SMid = highChiBMid C_A C_B α π μ U) →
      InductionTarget C_A C_B α π μ f V ∨
      weightedAdvOn π g R (liftMid SMid ∩ U) <
        (2 : ℝ) ^ (-4 : ℤ) * weightedAdvOn π g R U := by
    intro SMid hcase
    by_cases hpos : 0 < evProb π (liftMid SMid ∩ U)
    · obtain ⟨res⟩ := lem_resolve_event (piLtView π) (liftMid SMid ∩ U) hpos
        (prodDist μ k) (xorFun f k) (γ := (2 : ℝ) ^ (-12 : ℤ)) (by norm_num) (by norm_num)
      by_cases hbig : ∃ b : Bool, (2 : ℝ) ^ (-6 : ℤ) * weightedAdvOn π g R U ≤
          weightedAdvOn π g R
            (res.G ∩ {p | ((piLtView π).yOf p, (piLtView π).mOf p) ∈ res.E b})
      · obtain ⟨b, hb⟩ := hbig
        exact Or.inl (cl_high_cost hr hα0 hα_ub hCA hCB π μ f hrect hVrect hVpos hVadv hU
          SMid hcase res b hb)
      · push Not at hbig
        exact Or.inr (resolve_weightedAdv_lt_of_small_pieces π μ f hU hUpos
          (isPartialRectEvent_of_mid SMid) res hbig)
    · have h0 : evProb π (liftMid SMid ∩ U) = 0 :=
        le_antisymm (not_lt.mp hpos) (evProb_nonneg ..)
      have hw0 : weightedAdvOn π g R (liftMid SMid ∩ U) = 0 := by
        rw [weightedAdvOn_eq_evProb_mul_expectedAdvOn, h0, zero_mul]
      exact Or.inr (by rw [hw0]; positivity)
  rcases hpiece (highThetaMid C_A C_B α π μ U) (Or.inl rfl) with h | hθ
  · exact h
  rcases hpiece (highChiAMid C_A C_B α π μ U) (Or.inr (Or.inl rfl)) with h | hA
  · exact h
  rcases hpiece (highChiBMid C_A C_B α π μ U) (Or.inr (Or.inr rfl)) with h | hB
  · exact h
  exfalso
  obtain ⟨hd1, hd2, hd3⟩ := highCost_pairwise_disjoint C_A C_B α π μ U
  have hEq : highCostEvent C_A C_B α π μ U ∩ U =
      (liftMid (highThetaMid C_A C_B α π μ U) ∩ U ∪
        liftMid (highChiAMid C_A C_B α π μ U) ∩ U) ∪
      liftMid (highChiBMid C_A C_B α π μ U) ∩ U := by
    unfold highCostEvent; ext p; simp; tauto
  have hdisj1 : Disjoint (liftMid (highThetaMid C_A C_B α π μ U) ∩ U)
      (liftMid (highChiAMid C_A C_B α π μ U) ∩ U) :=
    hd1.mono Set.inter_subset_left Set.inter_subset_left
  have hdisj2 : Disjoint
      (liftMid (highThetaMid C_A C_B α π μ U) ∩ U ∪
        liftMid (highChiAMid C_A C_B α π μ U) ∩ U)
      (liftMid (highChiBMid C_A C_B α π μ U) ∩ U) :=
    Disjoint.union_left (hd2.mono Set.inter_subset_left Set.inter_subset_left)
      (hd3.mono Set.inter_subset_left Set.inter_subset_left)
  have hsum1 := lem_adv_super_additivity π g R hdisj2
  have hsum2 := lem_adv_super_additivity π g R hdisj1
  rw [← hEq] at hsum1
  have hprem' : (1 / 3 : ℝ) * weightedAdvOn π g R U ≤
      weightedAdvOn π g R (highCostEvent C_A C_B α π μ U ∩ U) := hprem
  have hsum3 := add_lt_add (add_lt_add hθ hA) hB
  rw [show (2 : ℝ) ^ (-4 : ℤ) * weightedAdvOn π g R U +
        (2 : ℝ) ^ (-4 : ℤ) * weightedAdvOn π g R U +
        (2 : ℝ) ^ (-4 : ℤ) * weightedAdvOn π g R U =
      3 * ((2 : ℝ) ^ (-4 : ℤ) * weightedAdvOn π g R U) by ring] at hsum3
  have hlt : 3 * ((2 : ℝ) ^ (-4 : ℤ) * weightedAdvOn π g R U) <
      (1 / 3 : ℝ) * weightedAdvOn π g R U := by
    have hcoeff : 3 * (2 : ℝ) ^ (-4 : ℤ) < 1 / 3 := by norm_num
    nlinarith
  exact not_lt.mpr hprem' (lt_of_le_of_lt (hsum1.trans (add_le_add hsum2 le_rfl)) (hsum3.trans hlt))

end HighCostProof

end Papers.arxiv_2208_11152
