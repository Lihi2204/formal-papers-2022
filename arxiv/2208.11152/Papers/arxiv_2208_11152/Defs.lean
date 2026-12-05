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

public import Papers.arxiv_2208_11152.Prob
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized Protocols, Advantage, Costs, and Rectangle Properties

This module formalizes the remaining definitions and structural propositions of Section 3
(`notations.tex`) of Huacheng Yu, *Strong XOR Lemma for Communication with Bounded Rounds*
(`arXiv:2208.11152`):

* Generalized $r$-round protocols (`GenProtocol`, `ProtocolView`), transcript prefixes/suffixes
  (`msgLt`, `msgLe`, `msgGt`), and conditional advantage (`advOn`, `adv`, `expectedAdvOn`,
  `weightedAdvOn`).
* `lem_adv_super_additivity` and `prop_adv_know_more`.
* Pointwise and expected $\theta$-cost and $\chi^2$-costs (`thetaCostAt`, `thetaCost`,
  `thetaCostView`, `chiSqCostAAt`, `chiSqCostBAt`, `chiSqCostA`, `chiSqCostB`, `chiSqCostAView`,
  `chiSqCostBView`), together with `prop_expect_theta_inv_le`, `prop_thec_condition_increase`,
  `prop_expect_chis_inv_A_le`, `prop_expect_chis_inv_B_le`, and `prop_chis_condition_increase_A/B`.
* Formalization Note counterexamples `prop_expect_theta_inv_counterexample` and
  `prop_expect_chis_inv_counterexample` demonstrating that Propositions `prop_expect_theta_inv`
  and `prop_expect_chis_inv` hold with `≤ 1` in general and can be strictly `< 1`.
* Rectangle property (`HasRectProp`, `HasRectPropOn`), partial rectangle property
  (`HasPartialRectProp`, `HasPartialRectPropOn`), `prop_independent_x_lt_k_y_k`, event families
  `IsRectEvent` ($\mathcal{S}_{\mathrm{rec}}$) and `IsPartialRectEvent`
  ($\mathcal{S}_{\mathrm{pt}}$), and `prop_cs_partial`.
-/

public section

namespace Papers.arxiv_2208_11152

open Finset Cslib.Probability
open scoped BigOperators ENNReal

/-! ### Generalized protocols, transcripts, and advantage -/

section GenProtocols

/-- Transcript of an $r$-round protocol: `(M_0, M_1, ..., M_r)`. -/
abbrev Transcript (r : ℕ) (Msg : Fin (r + 1) → Type*) : Type _ :=
  ∀ i : Fin (r + 1), Msg i

/-- Prefix $M_{<i}$ of a transcript. -/
@[expose] def msgLt {r : ℕ} {Msg : Fin (r + 1) → Type*} (m : Transcript r Msg) (i : Fin (r + 1)) :
    ∀ j : {k : Fin (r + 1) // k < i}, Msg j.1 :=
  fun j => m j.1

/-- Evaluation of `msgLt` at a strict prefix index. -/
theorem msgLt_apply {r : ℕ} {Msg : Fin (r + 1) → Type*} (m : Transcript r Msg)
    (i : Fin (r + 1)) (j : {k : Fin (r + 1) // k < i}) :
    msgLt m i j = m j.1 := by rfl

/-- Prefix $M_{\le i}$ of a transcript. -/
@[expose] def msgLe {r : ℕ} {Msg : Fin (r + 1) → Type*} (m : Transcript r Msg) (i : Fin (r + 1)) :
    ∀ j : {k : Fin (r + 1) // k ≤ i}, Msg j.1 :=
  fun j => m j.1

/-- Suffix $M_{>i}$ of a transcript. -/
@[expose] def msgGt {r : ℕ} {Msg : Fin (r + 1) → Type*} (m : Transcript r Msg) (i : Fin (r + 1)) :
    ∀ j : {k : Fin (r + 1) // i < k}, Msg j.1 :=
  fun j => m j.1

/-- Generalized $r$-round protocol (`notations.tex:100-106`): a distribution over triples
`(X, Y, M)`. -/
abbrev GenProtocol (X Y : Type*) (r : ℕ) (Msg : Fin (r + 1) → Type*) : Type _ :=
  PMF (X × Y × Transcript r Msg)

/-- View of a probability distribution `law` on an ambient space `Ω` as an $r$-round generalized
protocol with inputs `(xOf ω, yOf ω)` and transcript `mOf ω`. Allows `π`, `π_{<k}`, and `π_k`
to share the exact same ambient sample space and events (`decompose.tex:22`). -/
@[ext]
structure ProtocolView (Ω X Y : Type*) (r : ℕ) (Msg : Fin (r + 1) → Type*) where
  /-- Ambient joint distribution. -/
  law : PMF Ω
  /-- Alice's input projection. -/
  xOf : Ω → X
  /-- Bob's input projection. -/
  yOf : Ω → Y
  /-- Transcript projection. -/
  mOf : Ω → Transcript r Msg

/-- Pushforward of a `ProtocolView` to its induced `GenProtocol`. -/
@[expose] noncomputable def ProtocolView.toGenProtocol {Ω X Y : Type*} {r : ℕ}
    {Msg : Fin (r + 1) → Type*} (v : ProtocolView Ω X Y r Msg) :
    GenProtocol X Y r Msg :=
  v.law.map fun ω => (v.xOf ω, v.yOf ω, v.mOf ω)

/-- Pushforward characterization of `ProtocolView.toGenProtocol`. -/
theorem ProtocolView.toGenProtocol_eq_map {Ω X Y : Type*} {r : ℕ}
    {Msg : Fin (r + 1) → Type*} (v : ProtocolView Ω X Y r Msg) :
    v.toGenProtocol = v.law.map fun ω => (v.xOf ω, v.yOf ω, v.mOf ω) := by rfl

/-- Canonical `ProtocolView` of a `GenProtocol` on its own sample space `X × Y × Transcript`. -/
@[expose] def GenProtocol.toView {X Y : Type*} {r : ℕ} {Msg : Fin (r + 1) → Type*}
    (π : GenProtocol X Y r Msg) : ProtocolView (X × Y × Transcript r Msg) X Y r Msg where
  law := π
  xOf := Prod.fst
  yOf := fun p => p.2.1
  mOf := fun p => p.2.2

/-- Ambient distribution of `π.toView` is `π`. -/
theorem GenProtocol.toView_law {X Y : Type*} {r : ℕ} {Msg : Fin (r + 1) → Type*}
    (π : GenProtocol X Y r Msg) : π.toView.law = π := by rfl

/-- Alice's input projection of `π.toView` is `Prod.fst`. -/
theorem GenProtocol.toView_xOf {X Y : Type*} {r : ℕ} {Msg : Fin (r + 1) → Type*}
    (π : GenProtocol X Y r Msg) (p : X × Y × Transcript r Msg) :
    π.toView.xOf p = p.1 := by rfl

/-- Bob's input projection of `π.toView` is `fun p => p.2.1`. -/
theorem GenProtocol.toView_yOf {X Y : Type*} {r : ℕ} {Msg : Fin (r + 1) → Type*}
    (π : GenProtocol X Y r Msg) (p : X × Y × Transcript r Msg) :
    π.toView.yOf p = p.2.1 := by rfl

/-- Transcript projection of `π.toView` is `fun p => p.2.2`. -/
theorem GenProtocol.toView_mOf {X Y : Type*} {r : ℕ} {Msg : Fin (r + 1) → Type*}
    (π : GenProtocol X Y r Msg) :
    π.toView.mOf = fun p => p.2.2 := by rfl

/-- Round-trip identity `π.toView.toGenProtocol = π`. -/
theorem GenProtocol.toView_toGenProtocol {X Y : Type*} {r : ℕ} {Msg : Fin (r + 1) → Type*}
    (π : GenProtocol X Y r Msg) : π.toView.toGenProtocol = π := by
  change PMF.map id π = π
  exact PMF.map_id π

/-- Advantage of a binary random variable `f` conditioned on `R = val` and event `W`:
`|2 * Pr[f = true | R = val, W] - 1|`. -/
noncomputable def advOn {Ω α : Type*} [Fintype Ω] (p : PMF Ω) (f : Ω → Bool)
    (R : Ω → α) (W : Set Ω) (val : α) : ℝ :=
  |2 * condProbEqOn p W f R true val - 1|

/-- Advantage without an extra conditioning event `W` (`W = Set.univ`). -/
noncomputable def adv {Ω α : Type*} [Fintype Ω] (p : PMF Ω) (f : Ω → Bool)
    (R : Ω → α) (val : α) : ℝ :=
  advOn p f R Set.univ val

/-- Expected advantage `E_{ω ~ p | W}[adv(f | R(ω), W)]`. -/
noncomputable def expectedAdvOn {Ω α : Type*} [Fintype Ω] [Fintype α] (p : PMF Ω)
    (f : Ω → Bool) (R : Ω → α) (W : Set Ω) : ℝ :=
  (∑ a, probEqOn p W R a * advOn p f R W a) / evProb p W

/-- Weighted expected advantage `p(W) * E_{p | W}[adv(f | R, W)]`. -/
noncomputable def weightedAdvOn {Ω α : Type*} [Fintype Ω] [Fintype α] (p : PMF Ω)
    (f : Ω → Bool) (R : Ω → α) (W : Set Ω) : ℝ :=
  ∑ a, probEqOn p W R a * advOn p f R W a

/-- Symmetry of advantage between `true` and `false`. -/
theorem advOn_eq_false {Ω α : Type*} [Fintype Ω] (p : PMF Ω) (f : Ω → Bool)
    (R : Ω → α) (W : Set Ω) {val : α} (hval : 0 < probEqOn p W R val) :
    advOn p f R W val = |2 * condProbEqOn p W f R false val - 1| := by
  have hsum : condProbEqOn p W f R false val + condProbEqOn p W f R true val = 1 := by
    have := sum_condProbEqOn p W f R hval
    simpa [Fintype.sum_bool, add_comm] using this
  unfold advOn
  rw [show 2 * condProbEqOn p W f R true val - 1 =
      -(2 * condProbEqOn p W f R false val - 1) by linarith, abs_neg]

/-- Nonnegativity of `advOn`. -/
theorem advOn_nonneg {Ω α : Type*} [Fintype Ω] (p : PMF Ω) (f : Ω → Bool)
    (R : Ω → α) (W : Set Ω) (val : α) : 0 ≤ advOn p f R W val :=
  abs_nonneg _

/-- Upper bound `advOn ≤ 1`. -/
theorem advOn_le_one {Ω α : Type*} [Fintype Ω] (p : PMF Ω) (f : Ω → Bool)
    (R : Ω → α) (W : Set Ω) (val : α) : advOn p f R W val ≤ 1 := by
  unfold advOn
  rw [abs_le]
  constructor <;> linarith [condProbEqOn_nonneg p W f R true val,
    condProbEqOn_le_one p W f R true val]

/-- Sum-of-absolute-values expression for `weightedAdvOn`. -/
theorem weightedAdvOn_eq_sum_abs {Ω α : Type*} [Fintype Ω] [Fintype α] (p : PMF Ω)
    (f : Ω → Bool) (R : Ω → α) (W : Set Ω) :
    weightedAdvOn p f R W =
      ∑ a, |2 * probEqOn p W (fun ω => (f ω, R ω)) (true, a) - probEqOn p W R a| := by
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold advOn
  conv_lhs => rw [← abs_of_nonneg (probEqOn_nonneg p W R a), ← abs_mul]
  congr 1
  rw [mul_sub, mul_one, mul_left_comm, probEqOn_mul_condProbEqOn]

/-- Relation between `weightedAdvOn` and `expectedAdvOn`. -/
theorem weightedAdvOn_eq_evProb_mul_expectedAdvOn {Ω α : Type*} [Fintype Ω] [Fintype α]
    (p : PMF Ω) (f : Ω → Bool) (R : Ω → α) (W : Set Ω) :
    weightedAdvOn p f R W = evProb p W * expectedAdvOn p f R W := by
  unfold expectedAdvOn weightedAdvOn
  by_cases hW : evProb p W = 0
  · have hzero : ∀ a, probEqOn p W R a = 0 := fun a =>
      le_antisymm (hW ▸ probEqOn_le_evProb p W R a) (probEqOn_nonneg p _ _ _)
    simp [hW, hzero]
  · exact (mul_div_cancel₀ _ hW).symm

/-- Nonnegativity of `expectedAdvOn`. -/
theorem expectedAdvOn_nonneg {Ω α : Type*} [Fintype Ω] [Fintype α] (p : PMF Ω)
    (f : Ω → Bool) (R : Ω → α) (W : Set Ω) : 0 ≤ expectedAdvOn p f R W :=
  div_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg (probEqOn_nonneg p _ _ _) (advOn_nonneg ..))
    (evProb_nonneg p W)

/-- Upper bound `expectedAdvOn ≤ 1`. -/
theorem expectedAdvOn_le_one {Ω α : Type*} [Fintype Ω] [Fintype α] (p : PMF Ω)
    (f : Ω → Bool) (R : Ω → α) (W : Set Ω) : expectedAdvOn p f R W ≤ 1 := by
  unfold expectedAdvOn
  by_cases hW : evProb p W = 0
  · simp [hW]
  · rw [div_le_one (lt_of_le_of_ne (evProb_nonneg p W) (Ne.symm hW)), ← sum_probEqOn p W R]
    exact Finset.sum_le_sum fun a _ =>
      mul_le_of_le_one_right (probEqOn_nonneg p W R a) (advOn_le_one ..)

/-- Nonnegativity of `weightedAdvOn`. -/
theorem weightedAdvOn_nonneg {Ω α : Type*} [Fintype Ω] [Fintype α] (p : PMF Ω)
    (f : Ω → Bool) (R : Ω → α) (W : Set Ω) : 0 ≤ weightedAdvOn p f R W :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (probEqOn_nonneg p _ _ _) (advOn_nonneg ..)

/-- Upper bound `weightedAdvOn ≤ evProb p W`. -/
theorem weightedAdvOn_le_evProb {Ω α : Type*} [Fintype Ω] [Fintype α] (p : PMF Ω)
    (f : Ω → Bool) (R : Ω → α) (W : Set Ω) : weightedAdvOn p f R W ≤ evProb p W := by
  rw [weightedAdvOn_eq_evProb_mul_expectedAdvOn]
  exact mul_le_of_le_one_right (evProb_nonneg p W) (expectedAdvOn_le_one p f R W)

/-- Invariance of `weightedAdvOn` under post-composition by an equivalence. -/
theorem weightedAdvOn_comp_equiv {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    (p : PMF Ω) (f : Ω → Bool) (R : Ω → α) (e : α ≃ β) (W : Set Ω) :
    weightedAdvOn p f (e ∘ R) W = weightedAdvOn p f R W := by
  rw [weightedAdvOn_eq_sum_abs, weightedAdvOn_eq_sum_abs]
  refine Fintype.sum_equiv e.symm _ _ fun b => ?_
  have h1 : probEqOn p W (fun ω => (f ω, (e ∘ R) ω)) (true, b) =
      probEqOn p W (fun ω => (f ω, R ω)) (true, e.symm b) :=
    probEqOn_congr p fun ω => by
      simp only [Prod.mk.injEq, Function.comp_apply, ← Equiv.eq_symm_apply]
  have h2 : probEqOn p W (e ∘ R) b = probEqOn p W R (e.symm b) :=
    probEqOn_congr p fun ω => by
      simp only [Function.comp_apply, ← Equiv.eq_symm_apply]
  rw [h1, h2]

/-- Invariance of `expectedAdvOn` under post-composition by an equivalence. -/
theorem expectedAdvOn_comp_equiv {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    (p : PMF Ω) (f : Ω → Bool) (R : Ω → α) (e : α ≃ β) (W : Set Ω) :
    expectedAdvOn p f (e ∘ R) W = expectedAdvOn p f R W := by
  change weightedAdvOn p f (e ∘ R) W / evProb p W = weightedAdvOn p f R W / evProb p W
  rw [weightedAdvOn_comp_equiv]

/-- Lemma `lem_adv_super_additivity` (`notations.tex:137-155`): weighted expected advantage is
subadditive over disjoint events. -/
theorem lem_adv_super_additivity {Ω α : Type*} [Fintype Ω] [Fintype α] (p : PMF Ω)
    (f : Ω → Bool) (R : Ω → α) {W₁ W₂ : Set Ω} (hdisj : Disjoint W₁ W₂) :
    weightedAdvOn p f R (W₁ ∪ W₂) ≤ weightedAdvOn p f R W₁ + weightedAdvOn p f R W₂ := by
  rw [weightedAdvOn_eq_sum_abs, weightedAdvOn_eq_sum_abs, weightedAdvOn_eq_sum_abs,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [probEqOn_union_of_disjoint p hdisj, probEqOn_union_of_disjoint p hdisj]
  have : 2 * (probEqOn p W₁ (fun ω => (f ω, R ω)) (true, a) +
      probEqOn p W₂ (fun ω => (f ω, R ω)) (true, a)) -
      (probEqOn p W₁ R a + probEqOn p W₂ R a) =
      (2 * probEqOn p W₁ (fun ω => (f ω, R ω)) (true, a) - probEqOn p W₁ R a) +
      (2 * probEqOn p W₂ (fun ω => (f ω, R ω)) (true, a) - probEqOn p W₂ R a) := by ring
  rw [this]
  exact abs_add_le _ _

/-- Proposition `prop_adv_know_more` (`notations.tex:158-174`): conditioning on more information
can only increase the weighted expected advantage. -/
theorem prop_adv_know_more {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β] (p : PMF Ω)
    (f : Ω → Bool) (R₁ : Ω → α) (R₂ : Ω → β) (W : Set Ω) :
    weightedAdvOn p f R₁ W ≤ weightedAdvOn p f (fun ω => (R₁ ω, R₂ ω)) W := by
  rw [weightedAdvOn_eq_sum_abs, weightedAdvOn_eq_sum_abs, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun a _ => ?_
  have h1 : probEqOn p W (fun ω => (f ω, R₁ ω)) (true, a) =
      ∑ b, probEqOn p W (fun ω => (f ω, (R₁ ω, R₂ ω))) (true, (a, b)) := by
    have h := sum_probEqOn_pair p W (fun ω => (f ω, R₁ ω)) R₂ (true, a)
    rw [← h]
    refine Finset.sum_congr rfl fun b _ => probEqOn_congr p fun ω => by
      simp only [Prod.mk.injEq]; tauto
  have h2 : probEqOn p W R₁ a = ∑ b, probEqOn p W (fun ω => (R₁ ω, R₂ ω)) (a, b) := by
    have h := sum_probEqOn_pair p W R₁ R₂ a
    rw [← h]
    refine Finset.sum_congr rfl fun b _ => probEqOn_congr p fun ω => by
      simp only [Prod.mk.injEq]; tauto
  rw [h1, h2, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _

/-- Monotonicity of `expectedAdvOn` under revealing additional side information. -/
theorem expectedAdvOn_know_more {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β] (p : PMF Ω)
    (f : Ω → Bool) (R₁ : Ω → α) (R₂ : Ω → β) (W : Set Ω) :
    expectedAdvOn p f R₁ W ≤ expectedAdvOn p f (fun ω => (R₁ ω, R₂ ω)) W :=
  div_le_div_of_nonneg_right (prop_adv_know_more p f R₁ R₂ W) (evProb_nonneg p W)

/-- `expectedAdvOn` under a filtered `PMF` equals `expectedAdvOn` on the intersection. -/
theorem expectedAdvOn_filter {Ω α : Type*} [Fintype Ω] [Fintype α] (p : PMF Ω)
    (f : Ω → Bool) (R : Ω → α) (G W : Set Ω) (hG : ∃ ω ∈ G, ω ∈ p.support) :
    expectedAdvOn (p.filter G hG) f R W = expectedAdvOn p f R (G ∩ W) := by
  have hGpos : 0 < evProb p G := (evProb_pos_iff p G).mpr hG
  change weightedAdvOn (p.filter G hG) f R W / evProb (p.filter G hG) W =
    weightedAdvOn p f R (G ∩ W) / evProb p (G ∩ W)
  rw [evProb_filter_apply, evProbCond_eq_div, Set.inter_comm W G]
  have hW : weightedAdvOn (p.filter G hG) f R W = weightedAdvOn p f R (G ∩ W) / evProb p G := by
    rw [weightedAdvOn_eq_sum_abs, weightedAdvOn_eq_sum_abs, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [probEqOn_filter p G W hG, probEqOn_filter p G W hG, ← mul_div_assoc, ← sub_div, abs_div,
      abs_of_pos hGpos]
  rw [hW, div_div_div_cancel_right₀ hGpos.ne']

end GenProtocols

/-! ### $\theta$-cost and $\chi^2$-costs -/

section Costs

variable {Ω X Y : Type*} {r : ℕ} {Msg : Fin (r + 1) → Type*}

/-- Round index `i : Fin (r + 1)` belongs to Alice iff `i.val` is odd. -/
@[expose] def isOddRound (i : Fin (r + 1)) : Bool := decide (i.val % 2 = 1)

/-- Round index `i : Fin (r + 1)` belongs to Bob iff `0 < i.val` and `i.val` is even. -/
@[expose] def isEvenRound (i : Fin (r + 1)) : Bool := decide (0 < i.val ∧ i.val % 2 = 0)

/-- Characterization of `isOddRound` as a `Bool` decision. -/
theorem isOddRound_eq_decide (i : Fin (r + 1)) : isOddRound i = decide (i.val % 2 = 1) := by rfl

/-- Characterization of `isEvenRound` as a `Bool` decision. -/
theorem isEvenRound_eq_decide (i : Fin (r + 1)) :
    isEvenRound i = decide (0 < i.val ∧ i.val % 2 = 0) := by rfl

/-- The denominator `τ(x, y, m)` obtained by "making `π` standard" (`notations.tex:210-219`):
`π(M_0) * μ(x, y) * ∏_{odd i} π(M_i | x, M_{<i}) * ∏_{even i} π(M_i | y, M_{<i})`. -/
noncomputable def standardizeWeight [Fintype X] [Fintype Y] [∀ i, Fintype (Msg i)]
    (π : GenProtocol X Y r Msg) (μ : PMF (X × Y))
    (x : X) (y : Y) (m : Transcript r Msg) : ℝ :=
  probEq π (fun p => p.2.2 0) (m 0) * (μ (x, y)).toReal *
    (∏ i : Fin (r + 1),
      if isOddRound i then
        condProbEq π (fun p => p.2.2 i) (fun p => (p.1, msgLt p.2.2 i)) (m i) (x, msgLt m i)
      else if isEvenRound i then
        condProbEq π (fun p => p.2.2 i) (fun p => (p.2.1, msgLt p.2.2 i)) (m i) (y, msgLt m i)
      else 1)

/-- Pointwise $\theta$-cost $\theta_\mu(\pi @ x, y, m)$ (`notations.tex:179-190`). -/
noncomputable def thetaCostAt [Fintype X] [Fintype Y] [∀ i, Fintype (Msg i)]
    (π : GenProtocol X Y r Msg) (μ : PMF (X × Y))
    (x : X) (y : Y) (m : Transcript r Msg) : ℝ :=
  (π (x, y, m)).toReal / standardizeWeight π μ x y m

/-- Overall $\theta$-cost $\theta_\mu(\pi)$ (`notations.tex:190-193`). -/
noncomputable def thetaCost [Fintype X] [Fintype Y] [∀ i, Fintype (Msg i)]
    (π : GenProtocol X Y r Msg) (μ : PMF (X × Y)) : ℝ :=
  expect π fun p => thetaCostAt π μ p.1 p.2.1 p.2.2

/-- Conditional $\theta$-cost $\theta_\mu(\pi \mid W)$ on an ambient view (`notations.tex:198`). -/
noncomputable def thetaCostView [Fintype Ω] [Fintype X] [Fintype Y] [∀ i, Fintype (Msg i)]
    (v : ProtocolView Ω X Y r Msg) (μ : PMF (X × Y)) (W : Set Ω) : ℝ :=
  expectCond v.law W fun ω => thetaCostAt v.toGenProtocol μ (v.xOf ω) (v.yOf ω) (v.mOf ω)

/-- Pointwise $\chi^2$-cost by Alice: $\pi(x \mid m, y) / \mu(x \mid y)$
(`notations.tex:255-260`). -/
noncomputable def chiSqCostAAt [Fintype X] [Fintype Y] [∀ i, Fintype (Msg i)]
    (π : GenProtocol X Y r Msg) (μ : PMF (X × Y))
    (x : X) (y : Y) (m : Transcript r Msg) : ℝ :=
  condProbEq π Prod.fst (fun p => (p.2.1, p.2.2)) x (y, m) /
    condProbEq μ Prod.fst Prod.snd x y

/-- Pointwise $\chi^2$-cost by Bob: $\pi(y \mid m, x) / \mu(y \mid x)$
(`notations.tex:261-264`). -/
noncomputable def chiSqCostBAt [Fintype X] [Fintype Y] [∀ i, Fintype (Msg i)]
    (π : GenProtocol X Y r Msg) (μ : PMF (X × Y))
    (x : X) (y : Y) (m : Transcript r Msg) : ℝ :=
  condProbEq π (fun p => p.2.1) (fun p => (p.1, p.2.2)) y (x, m) /
    condProbEq μ Prod.snd Prod.fst y x

/-- Overall $\chi^2$-cost by Alice (`notations.tex:267`). -/
noncomputable def chiSqCostA [Fintype X] [Fintype Y] [∀ i, Fintype (Msg i)]
    (π : GenProtocol X Y r Msg) (μ : PMF (X × Y)) : ℝ :=
  expect π fun p => chiSqCostAAt π μ p.1 p.2.1 p.2.2

/-- Overall $\chi^2$-cost by Bob (`notations.tex:268`). -/
noncomputable def chiSqCostB [Fintype X] [Fintype Y] [∀ i, Fintype (Msg i)]
    (π : GenProtocol X Y r Msg) (μ : PMF (X × Y)) : ℝ :=
  expect π fun p => chiSqCostBAt π μ p.1 p.2.1 p.2.2

/-- Conditional $\chi^2$-cost by Alice on an ambient view (`notations.tex:272`). -/
noncomputable def chiSqCostAView [Fintype Ω] [Fintype X] [Fintype Y] [∀ i, Fintype (Msg i)]
    (v : ProtocolView Ω X Y r Msg) (μ : PMF (X × Y)) (W : Set Ω) : ℝ :=
  expectCond v.law W fun ω => chiSqCostAAt v.toGenProtocol μ (v.xOf ω) (v.yOf ω) (v.mOf ω)

/-- Conditional $\chi^2$-cost by Bob on an ambient view (`notations.tex:273`). -/
noncomputable def chiSqCostBView [Fintype Ω] [Fintype X] [Fintype Y] [∀ i, Fintype (Msg i)]
    (v : ProtocolView Ω X Y r Msg) (μ : PMF (X × Y)) (W : Set Ω) : ℝ :=
  expectCond v.law W fun ω => chiSqCostBAt v.toGenProtocol μ (v.xOf ω) (v.yOf ω) (v.mOf ω)

/-- Product expansion of `standardizeWeight`. -/
theorem standardizeWeight_eq [Fintype X] [Fintype Y] [∀ i, Fintype (Msg i)]
    (π : GenProtocol X Y r Msg) (μ : PMF (X × Y)) (x : X) (y : Y) (m : Transcript r Msg) :
    standardizeWeight π μ x y m =
      probEq π (fun p => p.2.2 0) (m 0) * (μ (x, y)).toReal *
        (∏ i : Fin (r + 1),
          if isOddRound i then
            condProbEq π (fun p => p.2.2 i) (fun p => (p.1, msgLt p.2.2 i)) (m i) (x, msgLt m i)
          else if isEvenRound i then
            condProbEq π (fun p => p.2.2 i) (fun p => (p.2.1, msgLt p.2.2 i)) (m i) (y, msgLt m i)
          else 1) := by
  unfold standardizeWeight; rfl

/-- Ratio expansion of `thetaCostAt`. -/
theorem thetaCostAt_eq [Fintype X] [Fintype Y] [∀ i, Fintype (Msg i)]
    (π : GenProtocol X Y r Msg) (μ : PMF (X × Y)) (x : X) (y : Y) (m : Transcript r Msg) :
    thetaCostAt π μ x y m = (π (x, y, m)).toReal / standardizeWeight π μ x y m := by
  unfold thetaCostAt; rfl

/-- Expectation expansion of `thetaCost`. -/
theorem thetaCost_eq [Fintype X] [Fintype Y] [∀ i, Fintype (Msg i)]
    (π : GenProtocol X Y r Msg) (μ : PMF (X × Y)) :
    thetaCost π μ = expect π fun p => thetaCostAt π μ p.1 p.2.1 p.2.2 := by
  unfold thetaCost; rfl

/-- Conditional expectation expansion of `thetaCostView`. -/
theorem thetaCostView_eq [Fintype Ω] [Fintype X] [Fintype Y] [∀ i, Fintype (Msg i)]
    (v : ProtocolView Ω X Y r Msg) (μ : PMF (X × Y)) (W : Set Ω) :
    thetaCostView v μ W =
      expectCond v.law W fun ω => thetaCostAt v.toGenProtocol μ (v.xOf ω) (v.yOf ω) (v.mOf ω) := by
  unfold thetaCostView; rfl

/-- Ratio expansion of `chiSqCostAAt`. -/
theorem chiSqCostAAt_eq [Fintype X] [Fintype Y] [∀ i, Fintype (Msg i)]
    (π : GenProtocol X Y r Msg) (μ : PMF (X × Y)) (x : X) (y : Y) (m : Transcript r Msg) :
    chiSqCostAAt π μ x y m =
      condProbEq π Prod.fst (fun p => (p.2.1, p.2.2)) x (y, m) /
        condProbEq μ Prod.fst Prod.snd x y := by
  unfold chiSqCostAAt; rfl

/-- Ratio expansion of `chiSqCostBAt`. -/
theorem chiSqCostBAt_eq [Fintype X] [Fintype Y] [∀ i, Fintype (Msg i)]
    (π : GenProtocol X Y r Msg) (μ : PMF (X × Y)) (x : X) (y : Y) (m : Transcript r Msg) :
    chiSqCostBAt π μ x y m =
      condProbEq π (fun p => p.2.1) (fun p => (p.1, p.2.2)) y (x, m) /
        condProbEq μ Prod.snd Prod.fst y x := by
  unfold chiSqCostBAt; rfl

/-- Expectation expansion of `chiSqCostA`. -/
theorem chiSqCostA_eq [Fintype X] [Fintype Y] [∀ i, Fintype (Msg i)]
    (π : GenProtocol X Y r Msg) (μ : PMF (X × Y)) :
    chiSqCostA π μ = expect π fun p => chiSqCostAAt π μ p.1 p.2.1 p.2.2 := by
  unfold chiSqCostA; rfl

/-- Expectation expansion of `chiSqCostB`. -/
theorem chiSqCostB_eq [Fintype X] [Fintype Y] [∀ i, Fintype (Msg i)]
    (π : GenProtocol X Y r Msg) (μ : PMF (X × Y)) :
    chiSqCostB π μ = expect π fun p => chiSqCostBAt π μ p.1 p.2.1 p.2.2 := by
  unfold chiSqCostB; rfl

/-- Conditional expectation expansion of `chiSqCostAView`. -/
theorem chiSqCostAView_eq [Fintype Ω] [Fintype X] [Fintype Y] [∀ i, Fintype (Msg i)]
    (v : ProtocolView Ω X Y r Msg) (μ : PMF (X × Y)) (W : Set Ω) :
    chiSqCostAView v μ W =
      expectCond v.law W fun ω => chiSqCostAAt v.toGenProtocol μ (v.xOf ω) (v.yOf ω) (v.mOf ω) := by
  unfold chiSqCostAView; rfl

/-- Conditional expectation expansion of `chiSqCostBView`. -/
theorem chiSqCostBView_eq [Fintype Ω] [Fintype X] [Fintype Y] [∀ i, Fintype (Msg i)]
    (v : ProtocolView Ω X Y r Msg) (μ : PMF (X × Y)) (W : Set Ω) :
    chiSqCostBView v μ W =
      expectCond v.law W fun ω => chiSqCostBAt v.toGenProtocol μ (v.xOf ω) (v.yOf ω) (v.mOf ω) := by
  unfold chiSqCostBView; rfl

/-- Nonnegativity of `standardizeWeight`. -/
theorem standardizeWeight_nonneg [Fintype X] [Fintype Y] [∀ i, Fintype (Msg i)]
    (π : GenProtocol X Y r Msg) (μ : PMF (X × Y)) (x : X) (y : Y) (m : Transcript r Msg) :
    0 ≤ standardizeWeight π μ x y m := by
  unfold standardizeWeight
  refine mul_nonneg (mul_nonneg (probEq_nonneg ..) ENNReal.toReal_nonneg)
    (Finset.prod_nonneg fun i _ => ?_)
  split_ifs <;> simp [condProbEq_nonneg]

/-- Nonnegativity of `thetaCostAt`. -/
theorem thetaCostAt_nonneg [Fintype X] [Fintype Y] [∀ i, Fintype (Msg i)]
    (π : GenProtocol X Y r Msg) (μ : PMF (X × Y)) (x : X) (y : Y) (m : Transcript r Msg) :
    0 ≤ thetaCostAt π μ x y m :=
  div_nonneg ENNReal.toReal_nonneg (standardizeWeight_nonneg ..)

/-- Nonnegativity of `chiSqCostAAt`. -/
theorem chiSqCostAAt_nonneg [Fintype X] [Fintype Y] [∀ i, Fintype (Msg i)]
    (π : GenProtocol X Y r Msg) (μ : PMF (X × Y)) (x : X) (y : Y) (m : Transcript r Msg) :
    0 ≤ chiSqCostAAt π μ x y m :=
  div_nonneg (condProbEq_nonneg ..) (condProbEq_nonneg ..)

/-- Nonnegativity of `chiSqCostBAt`. -/
theorem chiSqCostBAt_nonneg [Fintype X] [Fintype Y] [∀ i, Fintype (Msg i)]
    (π : GenProtocol X Y r Msg) (μ : PMF (X × Y)) (x : X) (y : Y) (m : Transcript r Msg) :
    0 ≤ chiSqCostBAt π μ x y m :=
  div_nonneg (condProbEq_nonneg ..) (condProbEq_nonneg ..)

/-- Helper: index `0 : Fin (r + 1)` viewed inside `{t : Fin (r + 1) // t.val ≤ k}`. -/
private abbrev zeroSub (r k : ℕ) : {t : Fin (r + 1) // t.val ≤ k} :=
  ⟨0, by rw [Fin.val_zero]; exact Nat.zero_le k⟩

/-- Prefix-product bound: summing a sequence of conditional message probabilities over
transcripts yields at most `1`. -/
private theorem sum_standardize_prod_le_one [Fintype X] [Fintype Y] [∀ i, Fintype (Msg i)]
    (π : GenProtocol X Y r Msg) (x : X) (y : Y) :
    ∀ k : ℕ, (hk : k ≤ r) →
      (∑ m : ∀ j : {t : Fin (r + 1) // t.val ≤ k}, Msg j.1,
        probEq π (fun p => p.2.2 0) (m (zeroSub r k)) *
        ∏ j : {t : Fin (r + 1) // t.val ≤ k},
          if isOddRound j.1 then
            condProbEq π (fun p => p.2.2 j.1) (fun p => (p.1, msgLt p.2.2 j.1))
              (m j) (x, fun s => m ⟨s.1, le_trans (le_of_lt s.2) j.2⟩)
          else if isEvenRound j.1 then
            condProbEq π (fun p => p.2.2 j.1) (fun p => (p.2.1, msgLt p.2.2 j.1))
              (m j) (y, fun s => m ⟨s.1, le_trans (le_of_lt s.2) j.2⟩)
          else 1) ≤ 1 := by
  intro k
  induction k with
  | zero =>
    intro _
    let e : (∀ j : {t : Fin (r + 1) // t.val ≤ 0}, Msg j.1) ≃ Msg 0 :=
      { toFun := fun m => m (zeroSub r 0)
        invFun := fun a j => by
          have hj : j.1 = 0 := Fin.ext (Nat.eq_zero_of_le_zero j.2)
          exact hj ▸ a
        left_inv := fun m => by
          funext j
          have hj : j = zeroSub r 0 := Subtype.ext (Fin.ext (Nat.eq_zero_of_le_zero j.2))
          subst hj; rfl
        right_inv := fun _ => rfl }
    rw [Fintype.sum_equiv e _ (fun a => probEq π (fun p => p.2.2 0) a)]
    · exact (sum_probEq π (fun p => p.2.2 0)).le
    · intro m
      have hprod : ∀ j : {t : Fin (r + 1) // t.val ≤ 0},
          (if isOddRound j.1 then
            condProbEq π (fun p => p.2.2 j.1) (fun p => (p.1, msgLt p.2.2 j.1))
              (m j) (x, fun s => m ⟨s.1, le_trans (le_of_lt s.2) j.2⟩)
          else if isEvenRound j.1 then
            condProbEq π (fun p => p.2.2 j.1) (fun p => (p.2.1, msgLt p.2.2 j.1))
              (m j) (y, fun s => m ⟨s.1, le_trans (le_of_lt s.2) j.2⟩)
          else 1) = 1 := by
        intro j
        have hj0 : j.1.val = 0 := Nat.eq_zero_of_le_zero j.2
        simp [isOddRound, isEvenRound, hj0]
      simp [hprod]; rfl
  | succ k ih =>
    intro hk
    let top : Fin (r + 1) := ⟨k + 1, Nat.lt_succ_of_le hk⟩
    let e : (∀ j : {t : Fin (r + 1) // t.val ≤ k + 1}, Msg j.1) ≃
        (∀ j : {t : Fin (r + 1) // t.val ≤ k}, Msg j.1) × Msg top :=
      { toFun := fun m => (fun j => m ⟨j.1, Nat.le_succ_of_le j.2⟩, m ⟨top, le_rfl⟩)
        invFun := fun p j =>
          if hj : j.1.val ≤ k then p.1 ⟨j.1, hj⟩
          else
            have heq : j.1 = top := Fin.ext (by change j.1.val = k + 1; have := j.2; omega)
            heq ▸ p.2
        left_inv := fun m => by
          funext j
          by_cases hj : j.1.val ≤ k
          · simp [hj]
          · have heq : j.1 = top := Fin.ext (by change j.1.val = k + 1; have := j.2; omega)
            simp only [hj, ↓reduceDIte]
            cases j with | mk t ht =>
            dsimp only at heq
            subst heq
            rfl
        right_inv := fun ⟨m', a⟩ => by
          ext j
          · simp [j.2]
          · have hnot : ¬ (top.val ≤ k) := by simp [top]
            simp [hnot] }
    rw [Fintype.sum_equiv e _ (fun p =>
        (probEq π (fun p' => p'.2.2 0) (p.1 (zeroSub r k)) *
          ∏ j : {t : Fin (r + 1) // t.val ≤ k},
            if isOddRound j.1 then
              condProbEq π (fun p' => p'.2.2 j.1) (fun p' => (p'.1, msgLt p'.2.2 j.1))
                (p.1 j) (x, fun s => p.1 ⟨s.1, le_trans (le_of_lt s.2) j.2⟩)
            else if isEvenRound j.1 then
              condProbEq π (fun p' => p'.2.2 j.1) (fun p' => (p'.2.1, msgLt p'.2.2 j.1))
                (p.1 j) (y, fun s => p.1 ⟨s.1, le_trans (le_of_lt s.2) j.2⟩)
            else 1) *
        (if isOddRound top then
          condProbEq π (fun p' => p'.2.2 top) (fun p' => (p'.1, msgLt p'.2.2 top))
            p.2 (x, fun s => p.1 ⟨s.1, Nat.le_of_lt_succ s.2⟩)
        else if isEvenRound top then
          condProbEq π (fun p' => p'.2.2 top) (fun p' => (p'.2.1, msgLt p'.2.2 top))
            p.2 (y, fun s => p.1 ⟨s.1, Nat.le_of_lt_succ s.2⟩)
        else 1))]
    · rw [Fintype.sum_prod_type]
      refine le_trans (Finset.sum_le_sum fun m' _ => ?_) (ih (Nat.le_of_succ_le hk))
      dsimp only
      rw [← Finset.mul_sum]
      refine mul_le_of_le_one_right ?_ ?_
      · refine mul_nonneg (probEq_nonneg ..) (Finset.prod_nonneg fun j _ => ?_)
        split_ifs <;> simp [condProbEq_nonneg]
      · by_cases hodd : isOddRound top
        · simp only [hodd, ↓reduceIte]
          exact sum_condProbEq_le_one π _ _ _
        · have heven : isEvenRound top := by
            simp only [isOddRound, decide_eq_true_eq, top] at hodd
            simp only [isEvenRound, decide_eq_true_eq, top]
            omega
          simp only [hodd, Bool.false_eq_true, ↓reduceIte, heven]
          exact sum_condProbEq_le_one π _ _ _
    · intro m
      dsimp only [e]
      have htop_mem : (⟨top, le_rfl⟩ : {t : Fin (r + 1) // t.val ≤ k + 1}) ∈ Finset.univ :=
        Finset.mem_univ _
      rw [← Finset.prod_erase_mul _ _ htop_mem, mul_assoc]
      congr 2
      refine (Finset.prod_nbij
        (fun j : {t : Fin (r + 1) // t.val ≤ k} =>
          (⟨j.1, Nat.le_succ_of_le j.2⟩ : {t : Fin (r + 1) // t.val ≤ k + 1}))
        (fun j _ => Finset.mem_erase.mpr ⟨fun h => by
          have := congrArg (fun z => z.1.val) h
          dsimp [top] at this; omega, Finset.mem_univ _⟩)
        (fun j₁ _ j₂ _ h => Subtype.ext (by simpa using h))
        (fun j hj => by
          have hne : j.1.val ≠ k + 1 := fun heq =>
            (Finset.mem_erase.mp hj).1 (Subtype.ext (Fin.ext heq))
          have hle : j.1.val ≤ k := by have := j.2; omega
          exact ⟨⟨j.1, hle⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)).symm

/-- The sum of `standardizeWeight π μ x y m` over all `(x, y, m)` is at most `1`. -/
theorem sum_standardizeWeight_le_one [Fintype X] [Fintype Y] [∀ i, Fintype (Msg i)]
    (π : GenProtocol X Y r Msg) (μ : PMF (X × Y)) :
    ∑ p : X × Y × Transcript r Msg, standardizeWeight π μ p.1 p.2.1 p.2.2 ≤ 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  calc
    ∑ x, ∑ y, ∑ m, standardizeWeight π μ x y m
      ≤ ∑ x, ∑ y, (μ (x, y)).toReal := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        have hstep := sum_standardize_prod_le_one π x y r le_rfl
        let e : Transcript r Msg ≃ ∀ j : {t : Fin (r + 1) // t.val ≤ r}, Msg j.1 :=
          { toFun := fun m j => m j.1
            invFun := fun m i => m ⟨i, Nat.le_of_lt_succ i.isLt⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        have hsum : ∑ m : Transcript r Msg, standardizeWeight π μ x y m =
            (μ (x, y)).toReal *
              ∑ m : ∀ j : {t : Fin (r + 1) // t.val ≤ r}, Msg j.1,
                probEq π (fun p => p.2.2 0) (m (zeroSub r r)) *
                ∏ j : {t : Fin (r + 1) // t.val ≤ r},
                  if isOddRound j.1 then
                    condProbEq π (fun p => p.2.2 j.1) (fun p => (p.1, msgLt p.2.2 j.1))
                      (m j) (x, fun s => m ⟨s.1, le_trans (le_of_lt s.2) j.2⟩)
                  else if isEvenRound j.1 then
                    condProbEq π (fun p => p.2.2 j.1) (fun p => (p.2.1, msgLt p.2.2 j.1))
                      (m j) (y, fun s => m ⟨s.1, le_trans (le_of_lt s.2) j.2⟩)
                  else 1 := by
          rw [Finset.mul_sum, Fintype.sum_equiv e]
          intro m
          unfold standardizeWeight
          rw [mul_comm (probEq π (fun p => p.2.2 0) (m 0)), mul_assoc]
          refine congrArg ((μ (x, y)).toReal * ·)
            (congrArg (probEq π (fun p => p.2.2 0) (m 0) * ·) ?_)
          exact Finset.prod_nbij
            (fun i : Fin (r + 1) =>
              (⟨i, Nat.le_of_lt_succ i.isLt⟩ : {t : Fin (r + 1) // t.val ≤ r}))
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun j _ => ⟨j.1, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)
        rw [hsum]
        exact mul_le_of_le_one_right ENNReal.toReal_nonneg hstep
    _ = 1 := by
        rw [← Fintype.sum_prod_type (fun p : X × Y => (μ p).toReal)]
        exact Cslib.Probability.PMF.sum_toReal μ

/-- Proposition `prop_expect_theta_inv` (sharp repaired form, `notations.tex:222-235`):
for any generalized protocol `π` and input distribution `μ`,
`E_π[θ_μ(π @ X, Y, M)⁻¹] ≤ 1`. -/
theorem prop_expect_theta_inv_le [Fintype X] [Fintype Y] [∀ i, Fintype (Msg i)]
    (π : GenProtocol X Y r Msg) (μ : PMF (X × Y)) :
    expect π (fun p => (thetaCostAt π μ p.1 p.2.1 p.2.2)⁻¹) ≤ 1 := by
  rw [expect_eq_sum]
  refine le_trans (Finset.sum_le_sum fun p _ => ?_) (sum_standardizeWeight_le_one π μ)
  unfold thetaCostAt
  rw [inv_div]
  by_cases h : (π p).toReal = 0
  · simp [h, standardizeWeight_nonneg]
  · rw [mul_div_cancel₀ _ h]

/-- Proposition `prop_thec_condition_increase` (`notations.tex:238-252`). -/
theorem prop_thec_condition_increase [Fintype Ω] [Fintype X] [Fintype Y] [∀ i, Fintype (Msg i)]
    (v : ProtocolView Ω X Y r Msg) (μ : PMF (X × Y)) {W₁ W₂ : Set Ω}
    (hW : 0 < evProb v.law (W₁ ∩ W₂)) :
    thetaCostView v μ (W₁ ∩ W₂) ≤ thetaCostView v μ W₁ / evProbCond v.law W₂ W₁ :=
  expectCond_mono_event v.law (fun _ _ => thetaCostAt_nonneg ..) hW

/-- Proposition `prop_expect_chis_inv` for Alice (sharp repaired form, `notations.tex:287-296`):
`E_π[χ²_{μ, A}(π @ X, Y, M)⁻¹] ≤ 1`. -/
theorem prop_expect_chis_inv_A_le [Fintype X] [Fintype Y] [∀ i, Fintype (Msg i)]
    (π : GenProtocol X Y r Msg) (μ : PMF (X × Y)) :
    expect π (fun p => (chiSqCostAAt π μ p.1 p.2.1 p.2.2)⁻¹) ≤ 1 := by
  rw [expect_eq_sum]
  calc
    ∑ p : X × Y × Transcript r Msg, (π p).toReal * (chiSqCostAAt π μ p.1 p.2.1 p.2.2)⁻¹
      ≤ ∑ p : X × Y × Transcript r Msg,
          probEq π (fun q => (q.2.1, q.2.2)) (p.2.1, p.2.2) *
            condProbEq μ Prod.fst Prod.snd p.1 p.2.1 := by
        refine Finset.sum_le_sum fun ⟨x, y, m⟩ _ => ?_
        dsimp only
        unfold chiSqCostAAt
        rw [inv_div]
        have hchain : probEq π (fun q => (q.2.1, q.2.2)) (y, m) *
            condProbEq π Prod.fst (fun q => (q.2.1, q.2.2)) x (y, m) =
            (π (x, y, m)).toReal := by
          rw [probEq_mul_condProbEq]
          have hpair : probEq π (fun q => (q.1, (q.2.1, q.2.2))) (x, (y, m)) =
              probEq π id (x, y, m) :=
            probEq_congr π fun ⟨a, b, c⟩ => by simp
          rw [hpair, probEq_id]
        by_cases hc : condProbEq π Prod.fst (fun q => (q.2.1, q.2.2)) x (y, m) = 0
        · rw [hc, div_zero, mul_zero]
          exact mul_nonneg (probEq_nonneg ..) (condProbEq_nonneg ..)
        · rw [← hchain]
          have : probEq π (fun q => (q.2.1, q.2.2)) (y, m) *
              condProbEq π Prod.fst (fun q => (q.2.1, q.2.2)) x (y, m) *
              (condProbEq μ Prod.fst Prod.snd x y /
                condProbEq π Prod.fst (fun q => (q.2.1, q.2.2)) x (y, m)) =
              probEq π (fun q => (q.2.1, q.2.2)) (y, m) *
                condProbEq μ Prod.fst Prod.snd x y := by
            field_simp [hc]
          exact this.le
    _ = ∑ ym : Y × Transcript r Msg,
          probEq π (fun q => (q.2.1, q.2.2)) ym *
            ∑ x : X, condProbEq μ Prod.fst Prod.snd x ym.1 := by
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_comm]
    _ ≤ ∑ ym : Y × Transcript r Msg, probEq π (fun q => (q.2.1, q.2.2)) ym := by
        refine Finset.sum_le_sum fun ym _ =>
          mul_le_of_le_one_right (probEq_nonneg ..) (sum_condProbEq_le_one μ Prod.fst Prod.snd ym.1)
    _ = 1 := sum_probEq π _

/-- Proposition `prop_expect_chis_inv` for Bob (sharp repaired form, `notations.tex:287-296`):
`E_π[χ²_{μ, B}(π @ X, Y, M)⁻¹] ≤ 1`. -/
theorem prop_expect_chis_inv_B_le [Fintype X] [Fintype Y] [∀ i, Fintype (Msg i)]
    (π : GenProtocol X Y r Msg) (μ : PMF (X × Y)) :
    expect π (fun p => (chiSqCostBAt π μ p.1 p.2.1 p.2.2)⁻¹) ≤ 1 := by
  rw [expect_eq_sum]
  calc
    ∑ p : X × Y × Transcript r Msg, (π p).toReal * (chiSqCostBAt π μ p.1 p.2.1 p.2.2)⁻¹
      ≤ ∑ p : X × Y × Transcript r Msg,
          probEq π (fun q => (q.1, q.2.2)) (p.1, p.2.2) *
            condProbEq μ Prod.snd Prod.fst p.2.1 p.1 := by
        refine Finset.sum_le_sum fun ⟨x, y, m⟩ _ => ?_
        dsimp only
        unfold chiSqCostBAt
        rw [inv_div]
        have hchain : probEq π (fun q => (q.1, q.2.2)) (x, m) *
            condProbEq π (fun q => q.2.1) (fun q => (q.1, q.2.2)) y (x, m) =
            (π (x, y, m)).toReal := by
          rw [probEq_mul_condProbEq]
          have hpair : probEq π (fun q => (q.2.1, (q.1, q.2.2))) (y, (x, m)) =
              probEq π id (x, y, m) :=
            probEq_congr π fun ⟨a, b, c⟩ => by simp [and_left_comm]
          rw [hpair, probEq_id]
        by_cases hc : condProbEq π (fun q => q.2.1) (fun q => (q.1, q.2.2)) y (x, m) = 0
        · rw [hc, div_zero, mul_zero]
          exact mul_nonneg (probEq_nonneg ..) (condProbEq_nonneg ..)
        · rw [← hchain]
          have : probEq π (fun q => (q.1, q.2.2)) (x, m) *
              condProbEq π (fun q => q.2.1) (fun q => (q.1, q.2.2)) y (x, m) *
              (condProbEq μ Prod.snd Prod.fst y x /
                condProbEq π (fun q => q.2.1) (fun q => (q.1, q.2.2)) y (x, m)) =
              probEq π (fun q => (q.1, q.2.2)) (x, m) *
                condProbEq μ Prod.snd Prod.fst y x := by
            field_simp [hc]
          exact this.le
    _ = ∑ xm : X × Transcript r Msg,
          probEq π (fun q => (q.1, q.2.2)) xm *
            ∑ y : Y, condProbEq μ Prod.snd Prod.fst y xm.1 := by
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ ≤ ∑ xm : X × Transcript r Msg, probEq π (fun q => (q.1, q.2.2)) xm := by
        refine Finset.sum_le_sum fun xm _ =>
          mul_le_of_le_one_right (probEq_nonneg ..) (sum_condProbEq_le_one μ Prod.snd Prod.fst xm.1)
    _ = 1 := sum_probEq π _

/-- Proposition `prop_chis_condition_increase` for Alice (`notations.tex:298-307`). -/
theorem prop_chis_condition_increase_A [Fintype Ω] [Fintype X] [Fintype Y]
    [∀ i, Fintype (Msg i)] (v : ProtocolView Ω X Y r Msg) (μ : PMF (X × Y))
    {W₁ W₂ : Set Ω} (hW : 0 < evProb v.law (W₁ ∩ W₂)) :
    chiSqCostAView v μ (W₁ ∩ W₂) ≤ chiSqCostAView v μ W₁ / evProbCond v.law W₂ W₁ :=
  expectCond_mono_event v.law (fun _ _ => chiSqCostAAt_nonneg ..) hW

/-- Proposition `prop_chis_condition_increase` for Bob (`notations.tex:298-307`). -/
theorem prop_chis_condition_increase_B [Fintype Ω] [Fintype X] [Fintype Y]
    [∀ i, Fintype (Msg i)] (v : ProtocolView Ω X Y r Msg) (μ : PMF (X × Y))
    {W₁ W₂ : Set Ω} (hW : 0 < evProb v.law (W₁ ∩ W₂)) :
    chiSqCostBView v μ (W₁ ∩ W₂) ≤ chiSqCostBView v μ W₁ / evProbCond v.law W₂ W₁ :=
  expectCond_mono_event v.law (fun _ _ => chiSqCostBAt_nonneg ..) hW

end Costs

/-! ### Rectangle properties and event families -/

section RectangleProp

variable {Ω X Y : Type*} {r : ℕ} {Msg : Fin (r + 1) → Type*}

/-- Rectangle property (`notations.tex:312-321`): `π(x, y, m) = μ(x, y) * g₁(x, m) * g₂(y, m)`
for nonnegative `g₁, g₂`. -/
@[expose] def HasRectProp (π : GenProtocol X Y r Msg) (μ : PMF (X × Y)) : Prop :=
  ∃ (g₁ : X → Transcript r Msg → ℝ) (g₂ : Y → Transcript r Msg → ℝ),
    (∀ x m, 0 ≤ g₁ x m) ∧ (∀ y m, 0 ≤ g₂ y m) ∧
    ∀ x y m, (π (x, y, m)).toReal = (μ (x, y)).toReal * g₁ x m * g₂ y m

/-- Conditional rectangle property for `v` conditioned on `W` (`notations.tex:317-320`). -/
@[expose] def HasRectPropOn [Fintype Ω]
    (v : ProtocolView Ω X Y r Msg) (μ : PMF (X × Y)) (W : Set Ω) : Prop :=
  ∃ (g₁ : X → Transcript r Msg → ℝ) (g₂ : Y → Transcript r Msg → ℝ),
    (∀ x m, 0 ≤ g₁ x m) ∧ (∀ y m, 0 ≤ g₂ y m) ∧
    ∀ x y m, probEqOn v.law W (fun ω => (v.xOf ω, v.yOf ω, v.mOf ω)) (x, y, m) /
        evProb v.law W = (μ (x, y)).toReal * g₁ x m * g₂ y m

/-- Prefix projection `X_{<k} : Fin k → X` of `X : Fin (k + 1) → X`. -/
@[expose] def initVec {α : Type*} {k : ℕ} (v : Fin (k + 1) → α) : Fin k → α :=
  fun i => v i.castSucc

/-- Last coordinate `X_k : X` of `X : Fin (k + 1) → X`. -/
@[expose] def lastCoord {α : Type*} {k : ℕ} (v : Fin (k + 1) → α) : α :=
  v (Fin.last k)

/-- Splitting equivalence `(Fin (k + 1) → α) ≃ (Fin k → α) × α`. -/
@[expose] def splitLastEquiv (α : Type*) (k : ℕ) : (Fin (k + 1) → α) ≃ (Fin k → α) × α where
  toFun v := (initVec v, lastCoord v)
  invFun p i := Fin.lastCases p.2 p.1 i
  left_inv v := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [initVec, lastCoord]
  right_inv p := by
    ext i
    · simp [initVec]
    · simp [lastCoord]

/-- Prefix of `splitLastEquiv.symm (a, b)` equals `a`. -/
theorem initVec_splitLastEquiv_symm {α : Type*} {k : ℕ} (a : Fin k → α) (b : α) :
    initVec ((splitLastEquiv α k).symm (a, b)) = a := by
  funext i; simp [splitLastEquiv, initVec]

/-- Last coordinate of `splitLastEquiv.symm (a, b)` equals `b`. -/
theorem lastCoord_splitLastEquiv_symm {α : Type*} {k : ℕ} (a : Fin k → α) (b : α) :
    lastCoord ((splitLastEquiv α k).symm (a, b)) = b := by
  simp [splitLastEquiv, lastCoord]

/-- Product distribution factorization between the first `k` coordinates and the last coordinate. -/
theorem prodDist_succ_toReal (μ : PMF (X × Y)) (k : ℕ)
    (x : Fin (k + 1) → X) (y : Fin (k + 1) → Y) :
    (prodDist μ (k + 1) (x, y)).toReal =
      (prodDist μ k (initVec x, initVec y)).toReal * (μ (lastCoord x, lastCoord y)).toReal := by
  rw [prodDist_apply_toReal, prodDist_apply_toReal, Fin.prod_univ_castSucc]
  rfl

/-- Partial rectangle property (`notations.tex:328-338`) for `(k + 1)`-copy protocols:
`π(x, y, m) = μ^{k+1}(x, y) * g₁(x, m) * g₂(y, m) * g₃(x_k, y_{<k}, m)`. -/
@[expose] def HasPartialRectProp {k : ℕ}
    (π : GenProtocol (Fin (k + 1) → X) (Fin (k + 1) → Y) r Msg) (μ : PMF (X × Y)) : Prop :=
  ∃ (g₁ : (Fin (k + 1) → X) → Transcript r Msg → ℝ)
    (g₂ : (Fin (k + 1) → Y) → Transcript r Msg → ℝ)
    (g₃ : X → (Fin k → Y) → Transcript r Msg → ℝ),
    (∀ x m, 0 ≤ g₁ x m) ∧ (∀ y m, 0 ≤ g₂ y m) ∧ (∀ xk ylt m, 0 ≤ g₃ xk ylt m) ∧
    ∀ x y m, (π (x, y, m)).toReal =
      (prodDist μ (k + 1) (x, y)).toReal * g₁ x m * g₂ y m * g₃ (lastCoord x) (initVec y) m

/-- Conditional partial rectangle property (`notations.tex:334-337`). -/
@[expose] def HasPartialRectPropOn {k : ℕ} [Fintype X] [Fintype Y] [∀ i, Fintype (Msg i)]
    (π : GenProtocol (Fin (k + 1) → X) (Fin (k + 1) → Y) r Msg) (μ : PMF (X × Y))
    (W : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg)) : Prop :=
  ∃ (g₁ : (Fin (k + 1) → X) → Transcript r Msg → ℝ)
    (g₂ : (Fin (k + 1) → Y) → Transcript r Msg → ℝ)
    (g₃ : X → (Fin k → Y) → Transcript r Msg → ℝ),
    (∀ x m, 0 ≤ g₁ x m) ∧ (∀ y m, 0 ≤ g₂ y m) ∧ (∀ xk ylt m, 0 ≤ g₃ xk ylt m) ∧
    ∀ x y m,
      let _ := Classical.decPred (· ∈ W)
      (if (x, y, m) ∈ W then (π (x, y, m)).toReal else 0) / evProb π W =
        (prodDist μ (k + 1) (x, y)).toReal * g₁ x m * g₂ y m * g₃ (lastCoord x) (initVec y) m

/-- Full rectangle property implies the partial rectangle property. -/
theorem HasRectProp.hasPartialRectProp {k : ℕ}
    {π : GenProtocol (Fin (k + 1) → X) (Fin (k + 1) → Y) r Msg} {μ : PMF (X × Y)}
    (h : HasRectProp π (prodDist μ (k + 1))) : HasPartialRectProp π μ := by
  rcases h with ⟨g₁, g₂, h₁, h₂, hπ⟩
  exact ⟨g₁, g₂, fun _ _ _ => 1, h₁, h₂, fun _ _ _ => zero_le_one, fun x y m => by
    rw [mul_one]; exact hπ x y m⟩

/-- Support inclusion implied by the rectangle property: `π(x, y, m) > 0 → μ(x, y) > 0`. -/
theorem HasRectProp.pos_input_of_pos {π : GenProtocol X Y r Msg} {μ : PMF (X × Y)}
    (h : HasRectProp π μ) {x : X} {y : Y} {m : Transcript r Msg}
    (hpos : 0 < (π (x, y, m)).toReal) : 0 < (μ (x, y)).toReal := by
  rcases h with ⟨g₁, g₂, -, -, hπ⟩
  have hne : (μ (x, y)).toReal ≠ 0 := by
    intro h0
    rw [hπ, h0, zero_mul, zero_mul] at hpos
    exact lt_irrefl 0 hpos
  exact lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)

/-- Event family $\mathcal{S}_{\mathrm{rec}}$ (`notations.tex:363-373`) on an ambient view:
`S = {ω | (xOf ω, mOf ω) ∈ S_{X, M} ∧ (yOf ω, mOf ω) ∈ S_{Y, M}}`. -/
@[expose] def IsRectEvent (v : ProtocolView Ω X Y r Msg) (S : Set Ω) : Prop :=
  ∃ (SXM : Set (X × Transcript r Msg)) (SYM : Set (Y × Transcript r Msg)),
    S = {ω | (v.xOf ω, v.mOf ω) ∈ SXM ∧ (v.yOf ω, v.mOf ω) ∈ SYM}

/-- Event family $\mathcal{S}_{\mathrm{pt}}$ (`notations.tex:370`) for `(k + 1)`-copy protocols:
`S = {(x, y, m) | (x, m) ∈ S_{X,M} ∧ (y, m) ∈ S_{Y,M} ∧ (x_k, y_{<k}, m) ∈ S_{X_k,Y_{<k},M}}`. -/
@[expose] def IsPartialRectEvent {k : ℕ}
    (S : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg)) : Prop :=
  ∃ (SXM : Set ((Fin (k + 1) → X) × Transcript r Msg))
    (SYM : Set ((Fin (k + 1) → Y) × Transcript r Msg))
    (SMid : Set (X × (Fin k → Y) × Transcript r Msg)),
    S = {p | (p.1, p.2.2) ∈ SXM ∧ (p.2.1, p.2.2) ∈ SYM ∧
      (lastCoord p.1, initVec p.2.1, p.2.2) ∈ SMid}

/-- Proposition `prop_independent_x<k_yk` (`notations.tex:340-358`): if `π | W` has the partial
rectangle property, then `X_{<k}` and `Y_k` are independent conditioned on `(X_k, Y_{<k}, M, W)`. -/
theorem prop_independent_x_lt_k_y_k {k : ℕ} [Fintype X] [Fintype Y] [∀ i, Fintype (Msg i)]
    (π : GenProtocol (Fin (k + 1) → X) (Fin (k + 1) → Y) r Msg) (μ : PMF (X × Y))
    (W : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg))
    (hrect : HasPartialRectPropOn π μ W) (hW : 0 < evProb π W)
    (xlt : Fin k → X) (yk : Y) (xk : X) (ylt : Fin k → Y) (m : Transcript r Msg) :
    condProbEqOn π W
      (fun p => (initVec p.1, lastCoord p.2.1))
      (fun p => (lastCoord p.1, initVec p.2.1, p.2.2))
      (xlt, yk) (xk, ylt, m) =
    condProbEqOn π W (fun p => initVec p.1)
      (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) xlt (xk, ylt, m) *
    condProbEqOn π W (fun p => lastCoord p.2.1)
      (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) yk (xk, ylt, m) := by
  classical
  rcases hrect with ⟨g₁, g₂, g₃, hg₁, hg₂, hg₃, hfac⟩
  let xOf : (Fin k → X) → (Fin (k + 1) → X) := fun a => (splitLastEquiv X k).symm (a, xk)
  let yOf : Y → (Fin (k + 1) → Y) := fun b => (splitLastEquiv Y k).symm (ylt, b)
  let A : (Fin k → X) → ℝ := fun a =>
    (prodDist μ k (a, ylt)).toReal * g₁ (xOf a) m
  let B : Y → ℝ := fun b =>
    (μ (xk, b)).toReal * g₂ (yOf b) m * g₃ xk ylt m
  have hjoint_ab : ∀ a b, probEqOn π W
      (fun p => ((initVec p.1, lastCoord p.2.1), (lastCoord p.1, initVec p.2.1, p.2.2)))
      ((a, b), (xk, ylt, m)) = evProb π W * (A a * B b) := by
    intro a b
    have hpt : (if (xOf a, yOf b, m) ∈ W then (π (xOf a, yOf b, m)).toReal else 0) =
        evProb π W * (A a * B b) := by
      have h := hfac (xOf a) (yOf b) m
      rw [prodDist_succ_toReal, initVec_splitLastEquiv_symm, lastCoord_splitLastEquiv_symm,
        initVec_splitLastEquiv_symm, lastCoord_splitLastEquiv_symm] at h
      have hmul := (div_eq_iff hW.ne').mp h
      calc
        (if (xOf a, yOf b, m) ∈ W then (π (xOf a, yOf b, m)).toReal else 0)
          = ((prodDist μ k (a, ylt)).toReal * (μ (xk, b)).toReal *
              g₁ (xOf a) m * g₂ (yOf b) m * g₃ xk ylt m) * evProb π W := by
            convert hmul using 2
        _ = evProb π W * (A a * B b) := by dsimp only [A, B]; ring
    rw [probEqOn_eq_sum, Finset.sum_eq_single (xOf a, yOf b, m)]
    · simp only [xOf, yOf, initVec_splitLastEquiv_symm, lastCoord_splitLastEquiv_symm, and_true]
      exact hpt
    · rintro ⟨x, y, m'⟩ _ hne
      rw [ite_eq_right]
      rintro ⟨-, heq⟩
      simp only [Prod.mk.injEq] at heq
      obtain ⟨⟨h1, h2⟩, h3, h4, rfl⟩ := heq
      apply hne
      refine Prod.ext ?_ (Prod.ext ?_ rfl)
      · exact (splitLastEquiv X k).injective
          (Prod.ext
            (show initVec x = initVec (xOf a) by rw [h1, initVec_splitLastEquiv_symm])
            (show lastCoord x = lastCoord (xOf a) by rw [h3, lastCoord_splitLastEquiv_symm]))
      · exact (splitLastEquiv Y k).injective
          (Prod.ext
            (show initVec y = initVec (yOf b) by rw [h4, initVec_splitLastEquiv_symm])
            (show lastCoord y = lastCoord (yOf b) by rw [h2, lastCoord_splitLastEquiv_symm]))
    · simp
  have hmarg_x : probEqOn π W
      (fun p => (initVec p.1, (lastCoord p.1, initVec p.2.1, p.2.2)))
      (xlt, (xk, ylt, m)) = evProb π W * (A xlt * ∑ b, B b) := by
    rw [← sum_probEqOn_pair π W (fun p => (initVec p.1, (lastCoord p.1, initVec p.2.1, p.2.2)))
      (fun p => lastCoord p.2.1), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have heq : probEqOn π W
        (fun p => (lastCoord p.2.1, (initVec p.1, (lastCoord p.1, initVec p.2.1, p.2.2))))
        (b, (xlt, (xk, ylt, m))) =
        probEqOn π W
          (fun p => ((initVec p.1, lastCoord p.2.1), (lastCoord p.1, initVec p.2.1, p.2.2)))
          ((xlt, b), (xk, ylt, m)) :=
      probEqOn_congr π fun ⟨x, y, m'⟩ => by simp only [Prod.mk.injEq]; tauto
    rw [heq, hjoint_ab xlt b]
  have hmarg_y_gen : ∀ b, probEqOn π W
      (fun p => (lastCoord p.2.1, (lastCoord p.1, initVec p.2.1, p.2.2)))
      (b, (xk, ylt, m)) = evProb π W * ((∑ a, A a) * B b) := by
    intro b
    rw [← sum_probEqOn_pair π W (fun p => (lastCoord p.2.1, (lastCoord p.1, initVec p.2.1, p.2.2)))
      (fun p => initVec p.1), Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have heq : probEqOn π W
        (fun p => (initVec p.1, (lastCoord p.2.1, (lastCoord p.1, initVec p.2.1, p.2.2))))
        (a, (b, (xk, ylt, m))) =
        probEqOn π W
          (fun p => ((initVec p.1, lastCoord p.2.1), (lastCoord p.1, initVec p.2.1, p.2.2)))
          ((a, b), (xk, ylt, m)) :=
      probEqOn_congr π fun ⟨x, y, m'⟩ => by simp only [Prod.mk.injEq]; tauto
    rw [heq, hjoint_ab a b]
  have hmarg : probEqOn π W (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) (xk, ylt, m) =
      evProb π W * ((∑ a, A a) * (∑ b, B b)) := by
    rw [← sum_probEqOn_pair π W (fun p => (lastCoord p.1, initVec p.2.1, p.2.2))
      (fun p => lastCoord p.2.1)]
    simp_rw [hmarg_y_gen, ← Finset.mul_sum]
  rw [condProbEqOn_eq_div, condProbEqOn_eq_div, condProbEqOn_eq_div, hjoint_ab xlt yk, hmarg_x,
    hmarg_y_gen yk, hmarg]
  by_cases hA : ∑ a, A a = 0
  · have hnn : ∀ a, 0 ≤ A a := fun a => mul_nonneg ENNReal.toReal_nonneg (hg₁ (xOf a) m)
    have hAx : A xlt = 0 :=
      le_antisymm (hA ▸ Finset.single_le_sum (fun a _ => hnn a) (Finset.mem_univ xlt)) (hnn xlt)
    simp [hA, hAx]
  · by_cases hB : ∑ b, B b = 0
    · have hnn : ∀ b, 0 ≤ B b := fun b =>
        mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (hg₂ (yOf b) m)) (hg₃ xk ylt m)
      have hBy : B yk = 0 :=
        le_antisymm (hB ▸ Finset.single_le_sum (fun b _ => hnn b) (Finset.mem_univ yk)) (hnn yk)
      simp [hB, hBy]
    · field_simp [hW.ne', hA, hB]

/-- Proposition `prop_cs_partial` (i) (`notations.tex:381`): conditioning a protocol with the
rectangle property on `S ∈ S_rec` preserves the rectangle property. -/
theorem prop_cs_partial_i [Fintype X] [Fintype Y] [∀ i, Fintype (Msg i)]
    {π : GenProtocol X Y r Msg} {μ : PMF (X × Y)}
    (hrect : HasRectProp π μ) {S : Set (X × Y × Transcript r Msg)}
    (hS : IsRectEvent π.toView S) (hSpos : 0 < evProb π S) :
    HasRectPropOn π.toView μ S := by
  classical
  have _ := hSpos
  rcases hrect with ⟨g₁, g₂, hg₁, hg₂, hπ⟩
  rcases hS with ⟨SXM, SYM, rfl⟩
  let S₀ : Set (X × Y × Transcript r Msg) := {ω | (ω.1, ω.2.2) ∈ SXM ∧ (ω.2.1, ω.2.2) ∈ SYM}
  refine ⟨fun x m => (if (x, m) ∈ SXM then g₁ x m else 0) * (evProb π S₀)⁻¹,
    fun y m => if (y, m) ∈ SYM then g₂ y m else 0,
    fun x m => mul_nonneg (by split_ifs; exacts [hg₁ x m, le_rfl])
      (inv_nonneg.mpr (evProb_nonneg π S₀)),
    fun y m => by dsimp only; split_ifs; exacts [hg₂ y m, le_rfl],
    fun x y m => ?_⟩
  have hsingle : probEqOn π S₀ (fun ω => (ω.1, ω.2.1, ω.2.2)) (x, y, m) =
      if (x, m) ∈ SXM ∧ (y, m) ∈ SYM then (π (x, y, m)).toReal else 0 := by
    rw [probEqOn_eq_sum, Finset.sum_eq_single (x, y, m)]
    · simp [S₀]
    · intro p _ hp; rw [ite_eq_right]; rintro ⟨-, heq⟩; exact hp heq
    · simp
  change probEqOn π S₀ (fun ω => (ω.1, ω.2.1, ω.2.2)) (x, y, m) / evProb π S₀ = _
  rw [hsingle, hπ]
  by_cases hx : (x, m) ∈ SXM <;> by_cases hy : (y, m) ∈ SYM <;> simp [hx, hy, div_eq_mul_inv]
  ring

/-- Proposition `prop_cs_partial` (ii) (`notations.tex:382`): conditioning a protocol with the
partial rectangle property on `S ∈ S_pt` preserves the partial rectangle property. -/
theorem prop_cs_partial_ii {k : ℕ} [Fintype X] [Fintype Y] [∀ i, Fintype (Msg i)]
    {π : GenProtocol (Fin (k + 1) → X) (Fin (k + 1) → Y) r Msg} {μ : PMF (X × Y)}
    (hrect : HasPartialRectProp π μ)
    {S : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg)}
    (hS : IsPartialRectEvent S) (hSpos : 0 < evProb π S) :
    HasPartialRectPropOn π μ S := by
  classical
  have _ := hSpos
  rcases hrect with ⟨g₁, g₂, g₃, hg₁, hg₂, hg₃, hπ⟩
  rcases hS with ⟨SXM, SYM, SMid, rfl⟩
  let S₀ : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg) :=
    {p | (p.1, p.2.2) ∈ SXM ∧ (p.2.1, p.2.2) ∈ SYM ∧ (lastCoord p.1, initVec p.2.1, p.2.2) ∈ SMid}
  refine ⟨fun x m => (if (x, m) ∈ SXM then g₁ x m else 0) * (evProb π S₀)⁻¹,
    fun y m => if (y, m) ∈ SYM then g₂ y m else 0,
    fun xk ylt m => if (xk, ylt, m) ∈ SMid then g₃ xk ylt m else 0,
    fun x m => mul_nonneg (by split_ifs; exacts [hg₁ x m, le_rfl])
      (inv_nonneg.mpr (evProb_nonneg π S₀)),
    fun y m => by dsimp only; split_ifs; exacts [hg₂ y m, le_rfl],
    fun xk ylt m => by dsimp only; split_ifs; exacts [hg₃ xk ylt m, le_rfl],
    fun x y m => ?_⟩
  dsimp only
  rw [hπ]
  by_cases hx : (x, m) ∈ SXM <;> by_cases hy : (y, m) ∈ SYM <;>
    by_cases hm : (lastCoord x, initVec y, m) ∈ SMid <;>
    simp [S₀, hx, hy, hm, div_eq_mul_inv]
  ring

/-- Proposition `prop_cs_partial` (iii) (`notations.tex:383`): `S_rec ⊆ S_pt`. -/
theorem prop_cs_partial_iii {k : ℕ}
    {π : GenProtocol (Fin (k + 1) → X) (Fin (k + 1) → Y) r Msg}
    {S : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg)}
    (hS : IsRectEvent π.toView S) : IsPartialRectEvent S := by
  rcases hS with ⟨SXM, SYM, rfl⟩
  exact ⟨SXM, SYM, Set.univ, by ext p; simp [GenProtocol.toView]⟩

/-- Proposition `prop_cs_partial` (iv) for `S_rec` (`notations.tex:384`): `S_rec` is closed
under intersection. -/
theorem prop_cs_partial_iv_rect {v : ProtocolView Ω X Y r Msg} {S₁ S₂ : Set Ω}
    (h₁ : IsRectEvent v S₁) (h₂ : IsRectEvent v S₂) : IsRectEvent v (S₁ ∩ S₂) := by
  rcases h₁ with ⟨A₁, B₁, rfl⟩
  rcases h₂ with ⟨A₂, B₂, rfl⟩
  exact ⟨A₁ ∩ A₂, B₁ ∩ B₂, by ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto⟩

/-- Proposition `prop_cs_partial` (iv) for `S_pt` (`notations.tex:384`): `S_pt` is closed
under intersection. -/
theorem prop_cs_partial_iv_pt {k : ℕ}
    {S₁ S₂ : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg)}
    (h₁ : IsPartialRectEvent S₁) (h₂ : IsPartialRectEvent S₂) :
    IsPartialRectEvent (S₁ ∩ S₂) := by
  rcases h₁ with ⟨A₁, B₁, C₁, rfl⟩
  rcases h₂ with ⟨A₂, B₂, C₂, rfl⟩
  exact ⟨A₁ ∩ A₂, B₁ ∩ B₂, C₁ ∩ C₂, by
    ext p; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto⟩

/-- The full event `Set.univ` belongs to `IsRectEvent`. -/
theorem isRectEvent_univ (v : ProtocolView Ω X Y r Msg) : IsRectEvent v Set.univ :=
  ⟨Set.univ, Set.univ, by ext ω; simp⟩

/-- Any event depending only on `(X_k, Y_{<k}, M)` belongs to `IsPartialRectEvent`. -/
theorem isPartialRectEvent_of_mid {k : ℕ}
    (SMid : Set (X × (Fin k → Y) × Transcript r Msg)) :
    IsPartialRectEvent {p : (Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg |
      (lastCoord p.1, initVec p.2.1, p.2.2) ∈ SMid} :=
  ⟨Set.univ, Set.univ, SMid, by ext p; simp⟩

end RectangleProp

/-! ### Formalization Note Counterexamples (`prop_expect_theta_inv`, `prop_expect_chis_inv`) -/

section Counterexamples

private def cxMsg (b : Bool) : Transcript 2 (fun _ => Bool) :=
  fun i => if i = 1 then b else false

private lemma cxMsg_injective : Function.Injective cxMsg := by
  intro a b h
  have := congrFun h 1
  simpa [cxMsg] using this

/-- Concrete 2-round protocol on `Bool × Bool` with uniform `μ` and full rectangle property
demonstrating that `E_π[θ_μ⁻¹] = 1/2 < 1` and `E_π[χ²_{μ,A}⁻¹] = E_π[χ²_{μ,B}⁻¹] = 1/2 < 1`
when `supp(π)` is a strict subset of the standardized protocol's support. -/
private noncomputable def counterexamplePi :
    GenProtocol Bool Bool 2 (fun _ => Bool) :=
  (PMF.uniformOfFintype Bool).map fun b => (b, b, cxMsg b)

private lemma counterexamplePi_apply (p : Bool × Bool × Transcript 2 (fun _ => Bool)) :
    (counterexamplePi p).toReal =
      if p = (false, false, cxMsg false) ∨ p = (true, true, cxMsg true) then 1 / 2 else 0 := by
  classical
  unfold counterexamplePi
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat]
  by_cases h0 : p = (false, false, cxMsg false)
  · subst h0
    have hne : (false, false, cxMsg false) ≠ (true, true, cxMsg true) := by decide
    simp [hne, ENNReal.toReal_inv]
  · by_cases h1 : p = (true, true, cxMsg true)
    · subst h1
      have hne : (true, true, cxMsg true) ≠ (false, false, cxMsg false) := by decide
      simp [hne, ENNReal.toReal_inv]
    · simp [h0, h1]

private lemma counterexamplePi_hasRectProp :
    HasRectProp counterexamplePi (PMF.uniformOfFintype (Bool × Bool)) := by
  classical
  refine ⟨fun x m => if m = cxMsg x then 2 else 0,
    fun y m => if m = cxMsg y then 1 else 0,
    fun x m => by dsimp only; split_ifs <;> norm_num,
    fun y m => by dsimp only; split_ifs <;> norm_num,
    fun x y m => ?_⟩
  dsimp only
  have hcard : ((PMF.uniformOfFintype (Bool × Bool) (x, y)).toReal) = 1 / 4 := by
    simp [PMF.uniformOfFintype_apply, ENNReal.toReal_inv]
  rw [hcard, counterexamplePi_apply]
  by_cases hx : m = cxMsg x <;> by_cases hy : m = cxMsg y
  · have hxy : x = y := cxMsg_injective (hx.symm.trans hy)
    subst hxy; subst hx
    cases x <;> simp <;> norm_num
  · have hne : x ≠ y := fun h => hy (h ▸ hx)
    cases x <;> cases y <;> simp_all
  · have hne : x ≠ y := fun h => hx (h ▸ hy)
    cases x <;> cases y <;> simp_all
  · have hnot : ¬ ((x, y, m) = (false, false, cxMsg false) ∨
        (x, y, m) = (true, true, cxMsg true)) := by
      rintro (h | h) <;> simp only [Prod.mk.injEq] at h <;> rcases h with ⟨rfl, rfl, rfl⟩
      · exact hx rfl
      · exact hx rfl
    rw [ite_eq_right hnot]
    simp [hx, hy]

/-- Formalization Note witness for Proposition `prop_expect_theta_inv` (`notations.tex:222-235`):
there exists a 2-round generalized protocol `π` satisfying the rectangle property with respect to
the uniform distribution `μ` on `Bool × Bool` for which `E_π[θ_μ(π @ X, Y, M)⁻¹] = 1/2 ≠ 1`. -/
theorem prop_expect_theta_inv_counterexample :
    ∃ (π : GenProtocol Bool Bool 2 (fun _ => Bool)),
      HasRectProp π (PMF.uniformOfFintype (Bool × Bool)) ∧
      expect π (fun p => (thetaCostAt π (PMF.uniformOfFintype (Bool × Bool)) p.1 p.2.1 p.2.2)⁻¹) ≠
        1 := by
  refine ⟨counterexamplePi, counterexamplePi_hasRectProp, ?_⟩
  have hval : expect counterexamplePi
      (fun p => (thetaCostAt counterexamplePi
        (PMF.uniformOfFintype (Bool × Bool)) p.1 p.2.1 p.2.2)⁻¹) = 1 / 2 := by
    classical
    have hsw : ∀ b : Bool,
        standardizeWeight counterexamplePi (PMF.uniformOfFintype (Bool × Bool)) b b (cxMsg b) =
          1 / 4 := by
      intro b
      unfold standardizeWeight
      have hm0 : probEq counterexamplePi (fun p => p.2.2 0) (cxMsg b 0) = 1 := by
        rw [probEq_eq_sum]
        have : ∀ p, (if p.2.2 0 = cxMsg b 0 then (counterexamplePi p).toReal else 0) =
            (counterexamplePi p).toReal := by
          intro p
          by_cases h1 : p.2.2 0 = cxMsg b 0
          · rw [ite_eq_left h1]
          · rw [ite_eq_right h1, counterexamplePi_apply p]
            symm
            rw [ite_eq_right]
            rintro (rfl | rfl) <;> simp [cxMsg] at h1
        simp_rw [this]
        exact Cslib.Probability.PMF.sum_toReal counterexamplePi
      have hμ : ((PMF.uniformOfFintype (Bool × Bool) (b, b)).toReal) = 1 / 4 := by
        simp [PMF.uniformOfFintype_apply, ENNReal.toReal_inv]
      have hprod : (∏ i : Fin 3,
          if isOddRound i then
            condProbEq counterexamplePi (fun p => p.2.2 i) (fun p => (p.1, msgLt p.2.2 i))
              (cxMsg b i) (b, msgLt (cxMsg b) i)
          else if isEvenRound i then
            condProbEq counterexamplePi (fun p => p.2.2 i) (fun p => (p.2.1, msgLt p.2.2 i))
              (cxMsg b i) (b, msgLt (cxMsg b) i)
          else 1) = 1 := by
        rw [Fin.prod_univ_three]
        have h0 : isOddRound (0 : Fin 3) = false ∧ isEvenRound (0 : Fin 3) = false := by decide
        have h1 : isOddRound (1 : Fin 3) = true := by decide
        have h2 : isOddRound (2 : Fin 3) = false ∧ isEvenRound (2 : Fin 3) = true := by decide
        simp only [h0.1, h0.2, h1, h2.1, h2.2, Bool.false_eq_true, ↓reduceIte, one_mul]
        have hsing : ∀ {α : Type} [DecidableEq α]
            (φ : Bool × Bool × Transcript 2 (fun _ => Bool) → α),
            φ (false, false, cxMsg false) ≠ φ (true, true, cxMsg true) →
            probEq counterexamplePi φ (φ (b, b, cxMsg b)) = 1 / 2 := by
          intro α _ φ hne
          rw [probEq_eq_sum, Finset.sum_eq_single (b, b, cxMsg b)]
          · cases b <;> simp [counterexamplePi_apply]
          · intro p _ hp
            rw [counterexamplePi_apply p]
            split_ifs with hc hor
            · exfalso
              rcases hor with rfl | rfl <;> cases b
              · exact hp rfl
              · exact hne hc
              · exact hne hc.symm
              · exact hp rfl
            · rfl
            · rfl
          · simp
        have hc1 : condProbEq counterexamplePi (fun p => p.2.2 1)
            (fun p => (p.1, msgLt p.2.2 1)) (cxMsg b 1) (b, msgLt (cxMsg b) 1) = 1 := by
          rw [condProbEq_eq_div,
            hsing (fun p => (p.2.2 1, (p.1, msgLt p.2.2 1))) (by
              intro h; have := congrArg Prod.fst h; simp [cxMsg] at this),
            hsing (fun p => (p.1, msgLt p.2.2 1)) (by
              intro h; have := congrArg Prod.fst h; simp at this),
            div_self (by norm_num)]
        have hc2 : condProbEq counterexamplePi (fun p => p.2.2 2)
            (fun p => (p.2.1, msgLt p.2.2 2)) (cxMsg b 2) (b, msgLt (cxMsg b) 2) = 1 := by
          rw [condProbEq_eq_div,
            hsing (fun p => (p.2.2 2, (p.2.1, msgLt p.2.2 2))) (by
              intro h; have := congrArg (fun z => z.2.1) h; simp at this),
            hsing (fun p => (p.2.1, msgLt p.2.2 2)) (by
              intro h; have := congrArg Prod.fst h; simp at this),
            div_self (by norm_num)]
        rw [hc1, hc2, mul_one]
      rw [hm0, hμ, hprod]; ring
    rw [expect_eq_sum, Finset.sum_eq_add (false, false, cxMsg false) (true, true, cxMsg true)]
    · simp only [thetaCostAt, inv_div, counterexamplePi_apply, hsw]
      norm_num
    · decide
    · rintro p _ ⟨h1, h2⟩
      rw [counterexamplePi_apply p, ite_eq_right (not_or.mpr ⟨h1, h2⟩), zero_mul]
    · simp
    · simp
  linarith

/-- Formalization Note witness for Proposition `prop_expect_chis_inv` (`notations.tex:287-296`):
on the same 2-round protocol satisfying the rectangle property with respect to uniform `μ`,
both `E_π[χ²_{μ,A}⁻¹]` and `E_π[χ²_{μ,B}⁻¹]` equal `1/2 ≠ 1`. -/
theorem prop_expect_chis_inv_counterexample :
    ∃ (π : GenProtocol Bool Bool 2 (fun _ => Bool)),
      HasRectProp π (PMF.uniformOfFintype (Bool × Bool)) ∧
      expect π (fun p => (chiSqCostAAt π (PMF.uniformOfFintype (Bool × Bool)) p.1 p.2.1 p.2.2)⁻¹) ≠
        1 ∧
      expect π (fun p => (chiSqCostBAt π (PMF.uniformOfFintype (Bool × Bool)) p.1 p.2.1 p.2.2)⁻¹) ≠
        1 := by
  classical
  have hsing : ∀ (b : Bool) {α : Type} [DecidableEq α]
      (φ : Bool × Bool × Transcript 2 (fun _ => Bool) → α),
      φ (false, false, cxMsg false) ≠ φ (true, true, cxMsg true) →
      probEq counterexamplePi φ (φ (b, b, cxMsg b)) = 1 / 2 := by
    intro b α _ φ hne
    rw [probEq_eq_sum, Finset.sum_eq_single (b, b, cxMsg b)]
    · cases b <;> simp [counterexamplePi_apply]
    · intro p _ hp
      rw [counterexamplePi_apply p]
      split_ifs with hc hor
      · exfalso
        rcases hor with rfl | rfl <;> cases b
        · exact hp rfl
        · exact hne hc
        · exact hne hc.symm
        · exact hp rfl
      · rfl
      · rfl
    · simp
  refine ⟨counterexamplePi, counterexamplePi_hasRectProp, ?_, ?_⟩
  · have hchiA : ∀ b : Bool,
        chiSqCostAAt counterexamplePi (PMF.uniformOfFintype (Bool × Bool)) b b (cxMsg b) = 2 := by
      intro b
      rw [chiSqCostAAt_eq, condProbEq_eq_div, condProbEq_eq_div]
      have hnum := hsing b (fun p => (p.1, (p.2.1, p.2.2))) (by intro h; simp at h)
      have hden := hsing b (fun p => (p.2.1, p.2.2)) (by intro h; simp at h)
      have hμ1 : probEq (PMF.uniformOfFintype (Bool × Bool)) (fun p => (p.1, p.2)) (b, b) =
          1 / 4 := by
        rw [probEq_eq_sum, Finset.sum_eq_single (b, b)]
        · simp [PMF.uniformOfFintype_apply, ENNReal.toReal_inv]
        · intro p _ hp; simp [hp]
        · simp
      have hμ2 : probEq (PMF.uniformOfFintype (Bool × Bool)) Prod.snd b = 1 / 2 := by
        rw [probEq_eq_sum, Fintype.sum_prod_type, Fintype.sum_bool]
        simp [PMF.uniformOfFintype_apply, ENNReal.toReal_inv]; norm_num
      rw [hnum, hden, hμ1, hμ2]; norm_num
    have hval : expect counterexamplePi
        (fun p => (chiSqCostAAt counterexamplePi
          (PMF.uniformOfFintype (Bool × Bool)) p.1 p.2.1 p.2.2)⁻¹) = 1 / 2 := by
      rw [expect_eq_sum, Finset.sum_eq_add (false, false, cxMsg false) (true, true, cxMsg true)]
      · simp only [counterexamplePi_apply, hchiA]; norm_num
      · decide
      · rintro p _ ⟨h1, h2⟩
        rw [counterexamplePi_apply p, ite_eq_right (not_or.mpr ⟨h1, h2⟩), zero_mul]
      · simp
      · simp
    linarith
  · have hchiB : ∀ b : Bool,
        chiSqCostBAt counterexamplePi (PMF.uniformOfFintype (Bool × Bool)) b b (cxMsg b) = 2 := by
      intro b
      rw [chiSqCostBAt_eq, condProbEq_eq_div, condProbEq_eq_div]
      have hnum := hsing b (fun p => (p.2.1, (p.1, p.2.2))) (by intro h; simp at h)
      have hden := hsing b (fun p => (p.1, p.2.2)) (by intro h; simp at h)
      have hμ1 : probEq (PMF.uniformOfFintype (Bool × Bool)) (fun p => (p.2, p.1)) (b, b) =
          1 / 4 := by
        rw [probEq_eq_sum, Finset.sum_eq_single (b, b)]
        · simp [PMF.uniformOfFintype_apply, ENNReal.toReal_inv]
        · intro p _ hp
          rw [ite_eq_right]
          rintro h
          exact hp (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        · simp
      have hμ2 : probEq (PMF.uniformOfFintype (Bool × Bool)) Prod.fst b = 1 / 2 := by
        rw [probEq_eq_sum, Fintype.sum_prod_type, Fintype.sum_bool]
        cases b <;> simp [PMF.uniformOfFintype_apply, ENNReal.toReal_inv] <;> norm_num
      rw [hnum, hden, hμ1, hμ2]; norm_num
    have hval : expect counterexamplePi
        (fun p => (chiSqCostBAt counterexamplePi
          (PMF.uniformOfFintype (Bool × Bool)) p.1 p.2.1 p.2.2)⁻¹) = 1 / 2 := by
      rw [expect_eq_sum, Finset.sum_eq_add (false, false, cxMsg false) (true, true, cxMsg true)]
      · simp only [counterexamplePi_apply, hchiB]; norm_num
      · decide
      · rintro p _ ⟨h1, h2⟩
        rw [counterexamplePi_apply p, ite_eq_right (not_or.mpr ⟨h1, h2⟩), zero_mul]
      · simp
      · simp
    linarith

end Counterexamples

end Papers.arxiv_2208_11152
