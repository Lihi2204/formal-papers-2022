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

public import Papers.arxiv_2208_11152.Decompose
public import Papers.arxiv_2208_11152.Potential
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Induction Setup: Event Maximizer `U`, Cost-Drop, and Advantage-Transfer Lemmas

This module formalizes Section 6.1 (`induction.tex:1-288`) of Huacheng Yu, *Strong XOR Lemma for
Communication with Bounded Rounds* (`arXiv:2208.11152`):

* General `ProtocolView` cost lower bounds (`evProb_le_thetaCostView_view`,
  `evProb_le_chiSqCostAView_view`, `evProb_le_chiSqCostBView_view`).
* Maximizer event `U ∈ S_pt(π)`, `U ⊆ V` maximizing `π(U)^(1/2) * E_{π|U}[adv(f^{⊕(k+1)} |
  X_{k+1}, Y_{<k+1}, M, U)]` (`exists_max_U`, `lem_max_U`, `prop_max_U_part1`, `prop_max_U_part2`).
* Conditional cost-drop lemmas `lem_cost_drop_thec`, `lem_cost_drop_chis_A`, and
  `lem_cost_drop_chis_B` (`induction.tex:104-176`).
* Advantage-transfer lemmas `lem_cost_decs_adv_part1` and `lem_cost_decs_adv_part2`
  (`induction.tex:180-288`).
-/

public section

namespace Papers.arxiv_2208_11152

open Finset Cslib.Probability
open scoped BigOperators ENNReal

/-! ### Advantage sum-form and general `ProtocolView` cost positivity -/

section ViewPositivity

variable {Ω X Y : Type*} [Fintype Ω] [Fintype X] [Fintype Y]
  {r : ℕ} {Msg : Fin (r + 1) → Type*} [∀ i, Fintype (Msg i)]

/-- Sum-over-fibers expansion of `weightedAdvOn` derived from `weightedAdvOn_eq_sum_abs` and
`advOn_eq_false`. -/
theorem weightedAdvOn_eq_sum {α : Type*} [Fintype α] (p : PMF Ω)
    (f : Ω → Bool) (R : Ω → α) (W : Set Ω) :
    weightedAdvOn p f R W = ∑ a, probEqOn p W R a * advOn p f R W a := by
  rw [weightedAdvOn_eq_sum_abs]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h0 : probEqOn p W R a = 0
  · have hnum : probEqOn p W (fun ω => (f ω, R ω)) (true, a) = 0 := by
      refine le_antisymm ?_ (probEqOn_nonneg ..)
      rw [← h0, probEqOn_eq_evProb, probEqOn_eq_evProb]
      exact evProb_mono p fun ω ⟨hW, heq⟩ => ⟨hW, (Prod.mk.inj heq).2⟩
    simp [h0, hnum]
  · have hpos : 0 < probEqOn p W R a := lt_of_le_of_ne (probEqOn_nonneg ..) (Ne.symm h0)
    rw [advOn_eq_false p f R W hpos]
    have hsum : condProbEqOn p W f R false a + condProbEqOn p W f R true a = 1 := by
      have := sum_condProbEqOn p W f R hpos
      simpa [Fintype.sum_bool, add_comm] using this
    rw [show 2 * condProbEqOn p W f R false a - 1 = -(2 * condProbEqOn p W f R true a - 1)
      by linarith, abs_neg]
    conv_rhs => rw [← abs_of_nonneg hpos.le, ← abs_mul]
    congr 1; rw [mul_sub, mul_one, mul_left_comm, probEqOn_mul_condProbEqOn]

/-- Division form of `expectedAdvOn` on events of positive probability. -/
theorem expectedAdvOn_eq_div {α : Type*} [Fintype α] (p : PMF Ω)
    (f : Ω → Bool) (R : Ω → α) {W : Set Ω} (hW : 0 < evProb p W) :
    expectedAdvOn p f R W = weightedAdvOn p f R W / evProb p W := by
  rw [weightedAdvOn_eq_evProb_mul_expectedAdvOn, mul_div_cancel_left₀ _ hW.ne']

/-- Generic Jensen lower bound for conditional cost expectations on a `ProtocolView`. -/
private theorem evProb_le_expectCond_of_inv_le (v : ProtocolView Ω X Y r Msg)
    (g : X × Y × Transcript r Msg → ℝ) (hgnn : ∀ p, 0 ≤ g p)
    (hgpos : ∀ p ∈ v.toGenProtocol.support, 0 < g p)
    (hinv : expect v.toGenProtocol (fun p => (g p)⁻¹) ≤ 1)
    {W : Set Ω} (hW : 0 < evProb v.law W) :
    evProb v.law W ≤ expectCond v.law W (fun ω => g (v.xOf ω, v.yOf ω, v.mOf ω)) := by
  have hpos_pt : ∀ ω ∈ v.law.support, 0 < g (v.xOf ω, v.yOf ω, v.mOf ω) := fun ω hω =>
    hgpos _ (by rw [ProtocolView.toGenProtocol_eq_map, PMF.mem_support_map_iff]; exact ⟨ω, hω, rfl⟩)
  have h1 : (expectCond v.law W (fun ω => g (v.xOf ω, v.yOf ω, v.mOf ω)))⁻¹ ≤
      (evProb v.law W)⁻¹ := by
    calc
      (expectCond v.law W fun ω => g (v.xOf ω, v.yOf ω, v.mOf ω))⁻¹
        ≤ expectCond v.law W fun ω => (g (v.xOf ω, v.yOf ω, v.mOf ω))⁻¹ :=
          inv_expectCond_le_expectCond_inv v.law W hW (fun ω _ hω => hpos_pt ω hω)
      _ ≤ (evProb v.law W)⁻¹ * expect v.law (fun ω => (g (v.xOf ω, v.yOf ω, v.mOf ω))⁻¹) :=
          expectCond_le_inv_mul_expect v.law W (fun ω => inv_nonneg.mpr (hgnn _)) hW
      _ = (evProb v.law W)⁻¹ * expect v.toGenProtocol (fun p => (g p)⁻¹) := by
          congr 1; rw [ProtocolView.toGenProtocol_eq_map, expect_map]; rfl
      _ ≤ (evProb v.law W)⁻¹ * 1 := mul_le_mul_of_nonneg_left hinv (inv_nonneg.mpr hW.le)
      _ = (evProb v.law W)⁻¹ := mul_one _
  have hpos : 0 < expectCond v.law W (fun ω => g (v.xOf ω, v.yOf ω, v.mOf ω)) := by
    obtain ⟨ω₀, hω₀W, hω₀s⟩ := (evProb_pos_iff v.law W).mp hW
    classical
    rw [expectCond_eq_sum]
    refine div_pos ?_ hW
    have hterm : 0 < (v.law ω₀).toReal * g (v.xOf ω₀, v.yOf ω₀, v.mOf ω₀) :=
      mul_pos (ENNReal.toReal_pos ((PMF.mem_support_iff v.law ω₀).mp hω₀s) (v.law.apply_ne_top ω₀))
        (hpos_pt ω₀ hω₀s)
    refine lt_of_lt_of_le hterm ?_
    have hle := Finset.single_le_sum
      (f := fun ω => if ω ∈ W then (v.law ω).toReal * g (v.xOf ω, v.yOf ω, v.mOf ω) else 0)
      (fun ω _ => by split_ifs <;> simp [mul_nonneg ENNReal.toReal_nonneg (hgnn _)])
      (Finset.mem_univ ω₀)
    simpa [hω₀W] using hle
  exact (inv_le_inv₀ hpos hW).mp h1

/-- On any `ProtocolView` whose induced `GenProtocol` satisfies `HasRectProp`, `thetaCostView`
on an event `W` of positive probability is at least `evProb v.law W`. -/
theorem evProb_le_thetaCostView_view (v : ProtocolView Ω X Y r Msg) (μ : PMF (X × Y))
    (hrect : HasRectProp v.toGenProtocol μ) {W : Set Ω} (hW : 0 < evProb v.law W) :
    evProb v.law W ≤ thetaCostView v μ W := by
  rw [thetaCostView_eq]
  exact evProb_le_expectCond_of_inv_le v (fun p => thetaCostAt v.toGenProtocol μ p.1 p.2.1 p.2.2)
    (fun _ => thetaCostAt_nonneg ..) (fun _ hp => thetaCostAt_pos_of_mem_support hrect hp)
    (prop_expect_theta_inv_le v.toGenProtocol μ) hW

/-- On any `ProtocolView` whose induced `GenProtocol` satisfies `HasRectProp`, `chiSqCostAView`
on an event `W` of positive probability is at least `evProb v.law W`. -/
theorem evProb_le_chiSqCostAView_view (v : ProtocolView Ω X Y r Msg) (μ : PMF (X × Y))
    (hrect : HasRectProp v.toGenProtocol μ) {W : Set Ω} (hW : 0 < evProb v.law W) :
    evProb v.law W ≤ chiSqCostAView v μ W := by
  rw [chiSqCostAView_eq]
  exact evProb_le_expectCond_of_inv_le v (fun p => chiSqCostAAt v.toGenProtocol μ p.1 p.2.1 p.2.2)
    (fun _ => chiSqCostAAt_nonneg ..) (fun _ hp => chiSqCostAAt_pos_of_mem_support hrect hp)
    (prop_expect_chis_inv_A_le v.toGenProtocol μ) hW

/-- On any `ProtocolView` whose induced `GenProtocol` satisfies `HasRectProp`, `chiSqCostBView`
on an event `W` of positive probability is at least `evProb v.law W`. -/
theorem evProb_le_chiSqCostBView_view (v : ProtocolView Ω X Y r Msg) (μ : PMF (X × Y))
    (hrect : HasRectProp v.toGenProtocol μ) {W : Set Ω} (hW : 0 < evProb v.law W) :
    evProb v.law W ≤ chiSqCostBView v μ W := by
  rw [chiSqCostBView_eq]
  exact evProb_le_expectCond_of_inv_le v (fun p => chiSqCostBAt v.toGenProtocol μ p.1 p.2.1 p.2.2)
    (fun _ => chiSqCostBAt_nonneg ..) (fun _ hp => chiSqCostBAt_pos_of_mem_support hrect hp)
    (prop_expect_chis_inv_B_le v.toGenProtocol μ) hW

omit [Fintype X] [Fintype Y] [∀ i, Fintype (Msg i)] in
/-- `HasRectPropOn v μ Set.univ` implies `HasRectProp v.toGenProtocol μ`. -/
theorem hasRectProp_toGenProtocol_of_univ [Finite X] [Finite Y] [∀ i, Finite (Msg i)]
    (v : ProtocolView Ω X Y r Msg) (μ : PMF (X × Y))
    (h : HasRectPropOn v μ Set.univ) : HasRectProp v.toGenProtocol μ := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  let _ : ∀ i, Fintype (Msg i) := fun i => Fintype.ofFinite (Msg i)
  rcases h with ⟨g₁, g₂, h₁, h₂, hfac⟩
  refine ⟨g₁, g₂, h₁, h₂, fun x y m => ?_⟩
  have h0 := hfac x y m
  rw [probEqOn_univ, evProb_univ, div_one] at h0
  rw [← h0, ProtocolView.toGenProtocol_eq_map, ← probEq_id (v.law.map _), probEq_map]
  rfl

end ViewPositivity

/-! ### Event Maximizer `U` (`lem_max_U` and `prop_max_U`) -/

section MaxU

variable {X Y : Type*} [Fintype X] [Fintype Y] {r k : ℕ} {Msg : Fin (r + 1) → Type*}
  [∀ i, Fintype (Msg i)]

/-- Objective maximized by `U` (`induction.tex:12-14`):
`π(S)^(1/2) * E_{π | S}[adv_π(f^{⊕(k+1)}(X, Y) | X_{k+1}, Y_{<k+1}, M, S)]`. -/
noncomputable def maxUScore
    (π : GenProtocol (Fin (k + 1) → X) (Fin (k + 1) → Y) r Msg) (f : X → Y → Bool)
    (S : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg)) : ℝ :=
  Real.sqrt (evProb π S) *
    expectedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1)
      (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) S

/-- Definitional expansion of `maxUScore`. -/
theorem maxUScore_eq
    (π : GenProtocol (Fin (k + 1) → X) (Fin (k + 1) → Y) r Msg) (f : X → Y → Bool)
    (S : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg)) :
    maxUScore π f S = Real.sqrt (evProb π S) *
      expectedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1)
        (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) S := by rfl

/-- Predicate asserting that `U ∈ S_pt(π)`, `U ⊆ V`, maximizes `maxUScore π f` over all
`S ∈ S_pt(π)` with `S ⊆ V`. -/
@[expose] def IsMaxU (π : GenProtocol (Fin (k + 1) → X) (Fin (k + 1) → Y) r Msg)
    (f : X → Y → Bool)
    (V U : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg)) : Prop :=
  IsPartialRectEvent U ∧ U ⊆ V ∧
    ∀ S, IsPartialRectEvent S → S ⊆ V → maxUScore π f S ≤ maxUScore π f U

/-- Existence of a maximizer `U ∈ S_pt(π)` with `U ⊆ V` (`induction.tex:11-16`). -/
theorem exists_max_U (π : GenProtocol (Fin (k + 1) → X) (Fin (k + 1) → Y) r Msg)
    (f : X → Y → Bool)
    {V : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg)}
    (hV : IsPartialRectEvent V) :
    ∃ U, IsMaxU π f V U := by
  classical
  let Ω := (Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg
  let cands : Finset (Finset Ω) :=
    Finset.univ.filter fun F => IsPartialRectEvent (F : Set Ω) ∧ (F : Set Ω) ⊆ V
  have hne : cands.Nonempty := by
    refine ⟨V.toFinset, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · simpa [Set.coe_toFinset] using hV
    · simp [Set.coe_toFinset]
  obtain ⟨U₀, hU₀_mem, hU₀_max⟩ :=
    Finset.exists_max_image cands (fun F => maxUScore π f (F : Set Ω)) hne
  have hU₀ := (Finset.mem_filter.mp hU₀_mem).2
  refine ⟨(U₀ : Set Ω), hU₀.1, hU₀.2, fun S hS hSV => ?_⟩
  have hSmem : S.toFinset ∈ cands := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    simpa [Set.coe_toFinset] using hS, by simp [Set.coe_toFinset, hSV]⟩
  simpa [Set.coe_toFinset] using hU₀_max S.toFinset hSmem

/-- If `π(V) > 0` and the expected transcript advantage on `V` is positive, then the maximizer `U`
has `π(U) > 0` and strictly positive expected partial advantage. -/
theorem max_U_pos (π : GenProtocol (Fin (k + 1) → X) (Fin (k + 1) → Y) r Msg) (f : X → Y → Bool)
    {V U : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg)}
    (hVrect : IsPartialRectEvent V) (hVpos : 0 < evProb π V)
    (hVadv : 0 < expectedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1) (fun p => p.2.2) V)
    (hU : IsMaxU π f V U) :
    0 < evProb π U ∧
    0 < expectedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1)
      (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) U := by
  have hknow : expectedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1) (fun p => p.2.2) V ≤
      expectedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1)
        (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) V := by
    let e : (Transcript r Msg × (X × (Fin k → Y))) ≃ (X × (Fin k → Y) × Transcript r Msg) :=
      { toFun := fun q => (q.2.1, q.2.2, q.1)
        invFun := fun t => (t.2.2, (t.1, t.2.1))
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    have h1 := expectedAdvOn_know_more π (fun p => xorFun f (k + 1) p.1 p.2.1)
      (fun p => p.2.2) (fun p => (lastCoord p.1, initVec p.2.1)) V
    have h2 := expectedAdvOn_comp_equiv π (fun p => xorFun f (k + 1) p.1 p.2.1)
      (fun p => (p.2.2, (lastCoord p.1, initVec p.2.1))) e V
    exact h1.trans_eq h2.symm
  have hscore_pos : 0 < maxUScore π f U := by
    have hVscore : 0 < maxUScore π f V :=
      mul_pos (Real.sqrt_pos.mpr hVpos) (lt_of_lt_of_le hVadv hknow)
    exact lt_of_lt_of_le hVscore (hU.2.2 V hVrect subset_rfl)
  unfold maxUScore at hscore_pos
  have hUpos : 0 < evProb π U := by
    by_contra hle
    have h0 : evProb π U = 0 := le_antisymm (not_lt.mp hle) (evProb_nonneg ..)
    simp [h0] at hscore_pos
  have hUadv : 0 < expectedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1)
      (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) U := by
    by_contra hle
    have h0 : expectedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1)
        (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) U = 0 :=
      le_antisymm (not_lt.mp hle) (expectedAdvOn_nonneg ..)
    simp [h0] at hscore_pos
  exact ⟨hUpos, hUadv⟩

/-- Lemma `lem_max_U` (`induction.tex:18-54`): `π | U` has the partial rectangle property with
respect to `μ^{k+1}` and `φ_{k+1,pt}(π | U) ≤ φ_{k+1}(π | V) - 13 * log₂(1 / π(U | V))`. -/
theorem lem_max_U {C_A C_B α c : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hCA : Real.logb 2 (1 / α) ≤ C_A - c * Real.logb 2 ((r : ℝ) / α))
    (hCB : Real.logb 2 (1 / α) ≤ C_B - c * Real.logb 2 ((r : ℝ) / α))
    (π : GenProtocol (Fin (k + 1) → X) (Fin (k + 1) → Y) r Msg) (μ : PMF (X × Y))
    (f : X → Y → Bool) (hrect : HasRectProp π (prodDist μ (k + 1)))
    {V U : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg)}
    (hVrect : IsRectEvent π.toView V) (hVpos : 0 < evProb π V)
    (hVadv : 0 < expectedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1) (fun p => p.2.2) V)
    (hU : IsMaxU π f V U) :
    HasPartialRectPropOn π μ U ∧
    phiPt C_A C_B α c π μ f U ≤
      phi C_A C_B α c π.toView μ f V - 13 * Real.logb 2 (1 / evProbCond π U V) := by
  have hVpt : IsPartialRectEvent V := prop_cs_partial_iii hVrect
  obtain ⟨hUpos, hUadv⟩ := max_U_pos π f hVpt hVpos hVadv hU
  refine ⟨prop_cs_partial_ii hrect.hasPartialRectProp hU.1 hUpos, ?_⟩
  have hcond_pos : 0 < evProbCond π U V := by
    rw [evProbCond_eq_div, Set.inter_eq_left.mpr hU.2.1]
    exact div_pos hUpos hVpos
  have hcond_le1 : evProbCond π U V ≤ 1 := evProbCond_le_one π U V
  have hlog_cond_nn : 0 ≤ Real.logb 2 (1 / evProbCond π U V) :=
    Real.logb_nonneg (by norm_num) ((one_le_div hcond_pos).mpr hcond_le1)
  have hlogα_pos : 0 < Real.logb 2 (1 / α) :=
    Real.logb_pos (by norm_num) ((one_lt_div hα0).mpr hα1)
  have hCA_pos : 0 < C_A - c * Real.logb 2 ((r : ℝ) / α) := lt_of_lt_of_le hlogα_pos hCA
  have hCB_pos : 0 < C_B - c * Real.logb 2 ((r : ℝ) / α) := lt_of_lt_of_le hlogα_pos hCB
  have hwA_nn : 0 ≤ Real.logb 2 (1 / α) / (C_A - c * Real.logb 2 ((r : ℝ) / α)) :=
    div_nonneg hlogα_pos.le hCA_pos.le
  have hwA_le1 : Real.logb 2 (1 / α) / (C_A - c * Real.logb 2 ((r : ℝ) / α)) ≤ 1 :=
    (div_le_one hCA_pos).mpr hCA
  have hwB_nn : 0 ≤ Real.logb 2 (1 / α) / (C_B - c * Real.logb 2 ((r : ℝ) / α)) :=
    div_nonneg hlogα_pos.le hCB_pos.le
  have hwB_le1 : Real.logb 2 (1 / α) / (C_B - c * Real.logb 2 ((r : ℝ) / α)) ≤ 1 :=
    (div_le_one hCB_pos).mpr hCB
  have hUeq : V ∩ U = U := Set.inter_eq_right.mpr hU.2.1
  have hth_pos : 0 < thetaCostView π.toView (prodDist μ (k + 1)) U :=
    lt_of_lt_of_le hUpos (evProb_le_thetaCostView hrect hUpos)
  have hth_V_pos : 0 < thetaCostView π.toView (prodDist μ (k + 1)) V :=
    lt_of_lt_of_le hVpos (evProb_le_thetaCostView hrect hVpos)
  have hth_log : Real.logb 2 (thetaCostView π.toView (prodDist μ (k + 1)) U) ≤
      Real.logb 2 (thetaCostView π.toView (prodDist μ (k + 1)) V) +
        Real.logb 2 (1 / evProbCond π U V) := by
    have hinc := prop_thec_condition_increase π.toView (prodDist μ (k + 1)) (W₁ := V) (W₂ := U)
      (by rwa [hUeq])
    rw [hUeq] at hinc
    calc
      Real.logb 2 (thetaCostView π.toView (prodDist μ (k + 1)) U)
        ≤ Real.logb 2 (thetaCostView π.toView (prodDist μ (k + 1)) V / evProbCond π U V) :=
          Real.logb_le_logb_of_le (by norm_num) hth_pos hinc
      _ = Real.logb 2 (thetaCostView π.toView (prodDist μ (k + 1)) V * (1 / evProbCond π U V)) := by
          rw [mul_one_div]
      _ = Real.logb 2 (thetaCostView π.toView (prodDist μ (k + 1)) V) +
            Real.logb 2 (1 / evProbCond π U V) :=
          Real.logb_mul hth_V_pos.ne' (one_div_ne_zero hcond_pos.ne')
  have hchA_pos : 0 < chiSqCostAView π.toView (prodDist μ (k + 1)) U :=
    lt_of_lt_of_le hUpos (evProb_le_chiSqCostAView hrect hUpos)
  have hchA_V_pos : 0 < chiSqCostAView π.toView (prodDist μ (k + 1)) V :=
    lt_of_lt_of_le hVpos (evProb_le_chiSqCostAView hrect hVpos)
  have hchA_log : Real.logb 2 (chiSqCostAView π.toView (prodDist μ (k + 1)) U) ≤
      Real.logb 2 (chiSqCostAView π.toView (prodDist μ (k + 1)) V) +
        Real.logb 2 (1 / evProbCond π U V) := by
    have hinc := prop_chis_condition_increase_A π.toView (prodDist μ (k + 1)) (W₁ := V) (W₂ := U)
      (by rwa [hUeq])
    rw [hUeq] at hinc
    calc
      Real.logb 2 (chiSqCostAView π.toView (prodDist μ (k + 1)) U)
        ≤ Real.logb 2 (chiSqCostAView π.toView (prodDist μ (k + 1)) V / evProbCond π U V) :=
          Real.logb_le_logb_of_le (by norm_num) hchA_pos hinc
      _ = Real.logb 2 (chiSqCostAView π.toView (prodDist μ (k + 1)) V *
            (1 / evProbCond π U V)) := by rw [mul_one_div]
      _ = Real.logb 2 (chiSqCostAView π.toView (prodDist μ (k + 1)) V) +
            Real.logb 2 (1 / evProbCond π U V) :=
          Real.logb_mul hchA_V_pos.ne' (one_div_ne_zero hcond_pos.ne')
  have hchB_pos : 0 < chiSqCostBView π.toView (prodDist μ (k + 1)) U :=
    lt_of_lt_of_le hUpos (evProb_le_chiSqCostBView hrect hUpos)
  have hchB_V_pos : 0 < chiSqCostBView π.toView (prodDist μ (k + 1)) V :=
    lt_of_lt_of_le hVpos (evProb_le_chiSqCostBView hrect hVpos)
  have hchB_log : Real.logb 2 (chiSqCostBView π.toView (prodDist μ (k + 1)) U) ≤
      Real.logb 2 (chiSqCostBView π.toView (prodDist μ (k + 1)) V) +
        Real.logb 2 (1 / evProbCond π U V) := by
    have hinc := prop_chis_condition_increase_B π.toView (prodDist μ (k + 1)) (W₁ := V) (W₂ := U)
      (by rwa [hUeq])
    rw [hUeq] at hinc
    calc
      Real.logb 2 (chiSqCostBView π.toView (prodDist μ (k + 1)) U)
        ≤ Real.logb 2 (chiSqCostBView π.toView (prodDist μ (k + 1)) V / evProbCond π U V) :=
          Real.logb_le_logb_of_le (by norm_num) hchB_pos hinc
      _ = Real.logb 2 (chiSqCostBView π.toView (prodDist μ (k + 1)) V *
            (1 / evProbCond π U V)) := by rw [mul_one_div]
      _ = Real.logb 2 (chiSqCostBView π.toView (prodDist μ (k + 1)) V) +
            Real.logb 2 (1 / evProbCond π U V) :=
          Real.logb_mul hchB_V_pos.ne' (one_div_ne_zero hcond_pos.ne')
  have hknow : expectedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1) (fun p => p.2.2) V ≤
      expectedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1)
        (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) V := by
    let e : (Transcript r Msg × (X × (Fin k → Y))) ≃ (X × (Fin k → Y) × Transcript r Msg) :=
      { toFun := fun q => (q.2.1, q.2.2, q.1)
        invFun := fun t => (t.2.2, (t.1, t.2.1))
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    exact (expectedAdvOn_know_more π (fun p => xorFun f (k + 1) p.1 p.2.1)
      (fun p => p.2.2) (fun p => (lastCoord p.1, initVec p.2.1)) V).trans_eq
      (expectedAdvOn_comp_equiv π (fun p => xorFun f (k + 1) p.1 p.2.1)
        (fun p => (p.2.2, (lastCoord p.1, initVec p.2.1))) e V).symm
  have hmaxV := hU.2.2 V hVpt subset_rfl
  unfold maxUScore at hmaxV
  have hadv_ge : Real.sqrt (1 / evProbCond π U V) *
      expectedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1) (fun p => p.2.2) V ≤
      expectedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1)
        (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) U := by
    have hsqrt_eq : Real.sqrt (1 / evProbCond π U V) =
        Real.sqrt (evProb π V) / Real.sqrt (evProb π U) := by
      rw [evProbCond_eq_div, Set.inter_eq_left.mpr hU.2.1, one_div_div,
        Real.sqrt_div (evProb_nonneg ..)]
    rw [hsqrt_eq, div_mul_eq_mul_div, div_le_iff₀ (Real.sqrt_pos.mpr hUpos)]
    calc
      Real.sqrt (evProb π V) *
          expectedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1) (fun p => p.2.2) V
        ≤ Real.sqrt (evProb π V) * expectedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1)
            (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) V :=
          mul_le_mul_of_nonneg_left hknow (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt (evProb π U) * expectedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1)
            (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) U := hmaxV
      _ = expectedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1)
            (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) U * Real.sqrt (evProb π U) :=
          mul_comm _ _
  have hadv_log : phiPtAdv π f U ≤
      phiAdv π.toView f V - 16 * Real.logb 2 (1 / evProbCond π U V) := by
    rw [phiPtAdv_eq, phiAdv_eq]
    have hlhs_pos : 0 < Real.sqrt (1 / evProbCond π U V) *
        expectedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1) (fun p => p.2.2) V :=
      mul_pos (Real.sqrt_pos.mpr (one_div_pos.mpr hcond_pos)) hVadv
    have hinv_le : (expectedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1)
        (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) U)⁻¹ ≤
        (Real.sqrt (1 / evProbCond π U V))⁻¹ *
          (expectedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1) (fun p => p.2.2) V)⁻¹ := by
      rw [← mul_inv]
      exact inv_anti₀ hlhs_pos hadv_ge
    have hlog_inv : Real.logb 2 ((expectedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1)
          (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) U)⁻¹) ≤
        Real.logb 2 ((expectedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1) (fun p => p.2.2) V)⁻¹) -
          (1 / 2) * Real.logb 2 (1 / evProbCond π U V) := by
      calc
        Real.logb 2 ((expectedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1)
            (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) U)⁻¹)
          ≤ Real.logb 2 ((Real.sqrt (1 / evProbCond π U V))⁻¹ *
              (expectedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1) (fun p => p.2.2) V)⁻¹) :=
            Real.logb_le_logb_of_le (by norm_num) (inv_pos.mpr hUadv) hinv_le
        _ = Real.logb 2 ((Real.sqrt (1 / evProbCond π U V))⁻¹) +
              Real.logb 2 ((expectedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1)
                (fun p => p.2.2) V)⁻¹) :=
            Real.logb_mul (inv_ne_zero (Real.sqrt_pos.mpr (one_div_pos.mpr hcond_pos)).ne')
              (inv_ne_zero hVadv.ne')
        _ = -(1 / 2) * Real.logb 2 (1 / evProbCond π U V) +
              Real.logb 2 ((expectedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1)
                (fun p => p.2.2) V)⁻¹) := by
            rw [Real.logb_inv, Real.sqrt_eq_rpow, Real.logb_rpow_eq_mul_logb_of_pos
              (one_div_pos.mpr hcond_pos)]; ring
        _ = _ := by ring
    simp only [GenProtocol.toView_law, GenProtocol.toView_xOf, GenProtocol.toView_yOf,
      GenProtocol.toView_mOf]
    linarith
  rw [phiPt_eq, phi_eq, phiCost_eq, phiCost_eq]
  have hwA_mul : (Real.logb 2 (1 / α) / (C_A - c * Real.logb 2 ((r : ℝ) / α))) *
      Real.logb 2 (chiSqCostAView π.toView (prodDist μ (k + 1)) U) ≤
      (Real.logb 2 (1 / α) / (C_A - c * Real.logb 2 ((r : ℝ) / α))) *
        Real.logb 2 (chiSqCostAView π.toView (prodDist μ (k + 1)) V) +
      Real.logb 2 (1 / evProbCond π U V) := by
    calc
      _ ≤ (Real.logb 2 (1 / α) / (C_A - c * Real.logb 2 ((r : ℝ) / α))) *
            (Real.logb 2 (chiSqCostAView π.toView (prodDist μ (k + 1)) V) +
              Real.logb 2 (1 / evProbCond π U V)) := mul_le_mul_of_nonneg_left hchA_log hwA_nn
      _ = (Real.logb 2 (1 / α) / (C_A - c * Real.logb 2 ((r : ℝ) / α))) *
            Real.logb 2 (chiSqCostAView π.toView (prodDist μ (k + 1)) V) +
          (Real.logb 2 (1 / α) / (C_A - c * Real.logb 2 ((r : ℝ) / α))) *
            Real.logb 2 (1 / evProbCond π U V) := by ring
      _ ≤ _ := by linarith [mul_le_of_le_one_left hlog_cond_nn hwA_le1]
  have hwB_mul : (Real.logb 2 (1 / α) / (C_B - c * Real.logb 2 ((r : ℝ) / α))) *
      Real.logb 2 (chiSqCostBView π.toView (prodDist μ (k + 1)) U) ≤
      (Real.logb 2 (1 / α) / (C_B - c * Real.logb 2 ((r : ℝ) / α))) *
        Real.logb 2 (chiSqCostBView π.toView (prodDist μ (k + 1)) V) +
      Real.logb 2 (1 / evProbCond π U V) := by
    calc
      _ ≤ (Real.logb 2 (1 / α) / (C_B - c * Real.logb 2 ((r : ℝ) / α))) *
            (Real.logb 2 (chiSqCostBView π.toView (prodDist μ (k + 1)) V) +
              Real.logb 2 (1 / evProbCond π U V)) := mul_le_mul_of_nonneg_left hchB_log hwB_nn
      _ = (Real.logb 2 (1 / α) / (C_B - c * Real.logb 2 ((r : ℝ) / α))) *
            Real.logb 2 (chiSqCostBView π.toView (prodDist μ (k + 1)) V) +
          (Real.logb 2 (1 / α) / (C_B - c * Real.logb 2 ((r : ℝ) / α))) *
            Real.logb 2 (1 / evProbCond π U V) := by ring
      _ ≤ _ := by linarith [mul_le_of_le_one_left hlog_cond_nn hwB_le1]
  linarith

/-- Proposition `prop_max_U` (i) (`induction.tex:59-63`): for any `S ∈ S_pt(π)` with `S ⊆ U`,
the weighted advantage on `S` is at most `π(S | U)^(1/2)` times the weighted advantage on `U`. -/
theorem prop_max_U_part1 (π : GenProtocol (Fin (k + 1) → X) (Fin (k + 1) → Y) r Msg)
    (f : X → Y → Bool)
    {V U S : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg)}
    (hU : IsMaxU π f V U) (hUpos : 0 < evProb π U)
    (hS : IsPartialRectEvent S) (hSU : S ⊆ U) :
    weightedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1)
      (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) S ≤
    Real.sqrt (evProbCond π S U) *
      weightedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1)
        (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) U := by
  have hmax := hU.2.2 S hS (hSU.trans hU.2.1)
  unfold maxUScore at hmax
  rw [weightedAdvOn_eq_evProb_mul_expectedAdvOn, weightedAdvOn_eq_evProb_mul_expectedAdvOn,
    evProbCond_eq_div, Set.inter_eq_left.mpr hSU, Real.sqrt_div (evProb_nonneg ..)]
  have hsqS : evProb π S = Real.sqrt (evProb π S) * Real.sqrt (evProb π S) :=
    (Real.mul_self_sqrt (evProb_nonneg ..)).symm
  have hsqU : evProb π U = Real.sqrt (evProb π U) * Real.sqrt (evProb π U) :=
    (Real.mul_self_sqrt (evProb_nonneg ..)).symm
  have hsU : Real.sqrt (evProb π U) ≠ 0 := (Real.sqrt_pos.mpr hUpos).ne'
  have hrew : Real.sqrt (evProb π S) * Real.sqrt (evProb π U) =
      Real.sqrt (evProb π S) / Real.sqrt (evProb π U) * evProb π U := by
    calc
      Real.sqrt (evProb π S) * Real.sqrt (evProb π U)
        = Real.sqrt (evProb π S) / Real.sqrt (evProb π U) *
            (Real.sqrt (evProb π U) * Real.sqrt (evProb π U)) := by field_simp [hsU]
      _ = Real.sqrt (evProb π S) / Real.sqrt (evProb π U) * evProb π U := by rw [← hsqU]
  calc
    evProb π S * expectedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1)
        (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) S
      = Real.sqrt (evProb π S) * (Real.sqrt (evProb π S) *
          expectedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1)
            (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) S) := by rw [← mul_assoc, ← hsqS]
    _ ≤ Real.sqrt (evProb π S) * (Real.sqrt (evProb π U) *
          expectedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1)
            (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) U) :=
        mul_le_mul_of_nonneg_left hmax (Real.sqrt_nonneg _)
    _ = Real.sqrt (evProb π S) / Real.sqrt (evProb π U) * (evProb π U *
          expectedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1)
            (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) U) := by
        rw [← mul_assoc, hrew, mul_assoc]

/-- Proposition `prop_max_U` (ii) (`induction.tex:64-74`): if `S ⊆ U` carries at least `1 / s` of
`U`'s weighted advantage (`s ≥ 1`), then for any `t ≤ 32`,
`φ_{k+1,pt}^adv(π | S) + t log₂(1/π(S)) - 32 log₂ s ≤ φ_{k+1,pt}^adv(π | U) + t log₂(1/π(U))`. -/
theorem prop_max_U_part2 (π : GenProtocol (Fin (k + 1) → X) (Fin (k + 1) → Y) r Msg)
    (f : X → Y → Bool)
    {U S : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg)}
    (hSU : S ⊆ U) (hUpos : 0 < evProb π U)
    (hUadv : 0 < expectedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1)
      (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) U)
    {s t : ℝ} (hs : 1 ≤ s) (ht : t ≤ 32)
    (hprem : weightedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1)
        (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) U ≤
      s * weightedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1)
        (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) S) :
    phiPtAdv π f S + t * Real.logb 2 (1 / evProb π S) - 32 * Real.logb 2 s ≤
      phiPtAdv π f U + t * Real.logb 2 (1 / evProb π U) := by
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs
  rw [weightedAdvOn_eq_evProb_mul_expectedAdvOn,
    weightedAdvOn_eq_evProb_mul_expectedAdvOn] at hprem
  have hUw_pos : 0 < evProb π U * expectedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1)
      (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) U := mul_pos hUpos hUadv
  have hSw_pos : 0 < evProb π S * expectedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1)
      (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) S := by
    by_contra hle; nlinarith [not_lt.mp hle]
  have hSpos : 0 < evProb π S := by
    by_contra hle
    have h0 : evProb π S = 0 := le_antisymm (not_lt.mp hle) (evProb_nonneg ..)
    simp [h0] at hSw_pos
  have hSadv : 0 < expectedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1)
      (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) S := by
    by_contra hle
    have h0 : expectedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1)
        (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) S = 0 :=
      le_antisymm (not_lt.mp hle) (expectedAdvOn_nonneg ..)
    simp [h0] at hSw_pos
  have hlog_prem :
      Real.logb 2 (evProb π U * expectedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1)
        (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) U) ≤
      Real.logb 2 (s * (evProb π S * expectedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1)
        (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) S)) :=
    Real.logb_le_logb_of_le (by norm_num) hUw_pos hprem
  rw [Real.logb_mul hUpos.ne' hUadv.ne', Real.logb_mul hs_pos.ne' hSw_pos.ne',
    Real.logb_mul hSpos.ne' hSadv.ne'] at hlog_prem
  have hlog_inv_U : Real.logb 2 (1 / evProb π U) = -Real.logb 2 (evProb π U) := by
    rw [one_div, Real.logb_inv]
  have hlog_inv_S : Real.logb 2 (1 / evProb π S) = -Real.logb 2 (evProb π S) := by
    rw [one_div, Real.logb_inv]
  have hlog_le : Real.logb 2 (evProb π S) ≤ Real.logb 2 (evProb π U) :=
    Real.logb_le_logb_of_le (by norm_num) hSpos (evProb_mono π hSU)
  rw [phiPtAdv_eq, phiPtAdv_eq, Real.logb_inv, Real.logb_inv, hlog_inv_U, hlog_inv_S]
  have hdiff_nn : 0 ≤ (32 - t) * (-Real.logb 2 (evProb π S) - (-Real.logb 2 (evProb π U))) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

end MaxU

/-! ### Conditional Cost-Drop Lemmas (`lem_cost_drop_thec`, `lem_cost_drop_chis`) -/

section CostDrop

variable {X Y : Type*} [Fintype X] [Fintype Y] {r k : ℕ} {Msg : Fin (r + 1) → Type*}
  [∀ i, Fintype (Msg i)]

/-- Conditional expectation over `Y_k` given `(X_k, Y_{<k}, M) = (xk, ylt, m)` and event `U`. -/
noncomputable def condExpectMid
    (π : GenProtocol (Fin (k + 1) → X) (Fin (k + 1) → Y) r Msg)
    (U : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg))
    (g : X → Y → (Fin k → Y) → Transcript r Msg → ℝ)
    (xk : X) (ylt : Fin k → Y) (m : Transcript r Msg) : ℝ :=
  ∑ yk : Y, condProbEqOn π U (fun p => lastCoord p.2.1)
      (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) yk (xk, ylt, m) *
    g xk yk ylt m

/-- Definitional expansion of `condExpectMid`. -/
theorem condExpectMid_eq
    (π : GenProtocol (Fin (k + 1) → X) (Fin (k + 1) → Y) r Msg)
    (U : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg))
    (g : X → Y → (Fin k → Y) → Transcript r Msg → ℝ)
    (xk : X) (ylt : Fin k → Y) (m : Transcript r Msg) :
    condExpectMid π U g xk ylt m =
      ∑ yk : Y, condProbEqOn π U (fun p => lastCoord p.2.1)
          (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) yk (xk, ylt, m) *
        g xk yk ylt m := by rfl

/-- General conditional factorization bound (`induction.tex:118-145`): on `S ∩ U` where `S` depends
only on `(X_k, Y_{<k}, M)` and `U ∈ S_pt`, if `E_{Y_k | X_k, Y_{<k}, M, U}[gR] ≥ η` on `SMid`,
then `η * E_{π | S ∩ U}[gL] ≤ E_{π | S ∩ U}[gL * gR]`. -/
theorem expectCond_prod_mid_ge
    (π : GenProtocol (Fin (k + 1) → X) (Fin (k + 1) → Y) r Msg) (μ : PMF (X × Y))
    (hrect : HasPartialRectProp π μ)
    {U : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg)}
    (hU : IsPartialRectEvent U)
    (SMid : Set (X × (Fin k → Y) × Transcript r Msg))
    (hSUpos : 0 < evProb π ({p | (lastCoord p.1, initVec p.2.1, p.2.2) ∈ SMid} ∩ U))
    (gL : (Fin (k + 1) → X) → (Fin k → Y) → Transcript r Msg → ℝ)
    (hgL : ∀ x ylt m, 0 ≤ gL x ylt m)
    (gR : X → Y → (Fin k → Y) → Transcript r Msg → ℝ)
    {η : ℝ}
    (hη : ∀ xk ylt m, (xk, ylt, m) ∈ SMid → η ≤ condExpectMid π U gR xk ylt m) :
    η * expectCond π ({p | (lastCoord p.1, initVec p.2.1, p.2.2) ∈ SMid} ∩ U)
        (fun p => gL p.1 (initVec p.2.1) p.2.2) ≤
      expectCond π ({p | (lastCoord p.1, initVec p.2.1, p.2.2) ∈ SMid} ∩ U) (fun p =>
        gL p.1 (initVec p.2.1) p.2.2 *
          gR (lastCoord p.1) (lastCoord p.2.1) (initVec p.2.1) p.2.2) := by
  classical
  set S : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg) :=
    {p | (lastCoord p.1, initVec p.2.1, p.2.2) ∈ SMid}
  have hSpt : IsPartialRectEvent S := isPartialRectEvent_of_mid SMid
  have hSUpt : IsPartialRectEvent (S ∩ U) := prop_cs_partial_iv_pt hSpt hU
  have hSUrect : HasPartialRectPropOn π μ (S ∩ U) := prop_cs_partial_ii hrect hSUpt hSUpos
  let xOf : (Fin k → X) → X → (Fin (k + 1) → X) := fun a b => (splitLastEquiv X k).symm (a, b)
  let yOf : (Fin k → Y) → Y → (Fin (k + 1) → Y) := fun a b => (splitLastEquiv Y k).symm (a, b)
  have hpt_factor : ∀ xlt xk ylt yk m,
      (if (xOf xlt xk, yOf ylt yk, m) ∈ S ∩ U then (π (xOf xlt xk, yOf ylt yk, m)).toReal else 0) =
        probEqOn π (S ∩ U) (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) (xk, ylt, m) *
          condProbEqOn π (S ∩ U) (fun p => initVec p.1)
            (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) xlt (xk, ylt, m) *
          condProbEqOn π (S ∩ U) (fun p => lastCoord p.2.1)
            (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) yk (xk, ylt, m) := by
    intro xlt xk ylt yk m
    have hind := prop_independent_x_lt_k_y_k π μ (S ∩ U) hSUrect hSUpos xlt yk xk ylt m
    have hmul := congrArg (probEqOn π (S ∩ U)
      (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) (xk, ylt, m) * ·) hind
    rw [probEqOn_mul_condProbEqOn, ← mul_assoc] at hmul
    rw [← hmul, probEqOn_eq_sum, Finset.sum_eq_single (xOf xlt xk, yOf ylt yk, m)]
    · simp only [xOf, yOf, initVec_splitLastEquiv_symm, lastCoord_splitLastEquiv_symm, and_true]
    · rintro ⟨x, y, m'⟩ _ hne
      rw [ite_eq_right]
      rintro ⟨-, heq⟩
      simp only [Prod.mk.injEq] at heq
      obtain ⟨⟨h1, h2⟩, h3, h4, rfl⟩ := heq
      apply hne
      refine Prod.ext ?_ (Prod.ext ?_ rfl)
      · exact (splitLastEquiv X k).injective
          (Prod.ext
            (show initVec x = initVec (xOf xlt xk) by rw [h1, initVec_splitLastEquiv_symm])
            (show lastCoord x = lastCoord (xOf xlt xk) by rw [h3, lastCoord_splitLastEquiv_symm]))
      · exact (splitLastEquiv Y k).injective
          (Prod.ext
            (show initVec y = initVec (yOf ylt yk) by rw [h4, initVec_splitLastEquiv_symm])
            (show lastCoord y = lastCoord (yOf ylt yk) by rw [h2, lastCoord_splitLastEquiv_symm]))
    · simp
  have hcond_yk_eq : ∀ xk ylt m, (xk, ylt, m) ∈ SMid → ∀ yk : Y,
      condProbEqOn π (S ∩ U) (fun p => lastCoord p.2.1)
        (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) yk (xk, ylt, m) =
      condProbEqOn π U (fun p => lastCoord p.2.1)
        (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) yk (xk, ylt, m) := by
    intro xk ylt m hmem yk
    rw [condProbEqOn_eq_div, condProbEqOn_eq_div]
    congr 1
    · refine probEqOn_congr π fun p => ?_
      simp only [S, Set.mem_inter_iff, Set.mem_ofPred_eq, Prod.mk.injEq]
      exact ⟨fun ⟨⟨_, hU⟩, h1, h2, h3, h4⟩ => ⟨hU, h1, h2, h3, h4⟩,
        fun ⟨hU, h1, h2, h3, h4⟩ => ⟨⟨by rwa [h2, h3, h4], hU⟩, h1, h2, h3, h4⟩⟩
    · refine probEqOn_congr π fun p => ?_
      simp only [S, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun ⟨⟨_, hU⟩, h1⟩ => ⟨hU, h1⟩,
        fun ⟨hU, h1⟩ => ⟨⟨h1.symm ▸ hmem, hU⟩, h1⟩⟩
  have hsum_rew : ∀ (F : (Fin (k + 1) → X) → (Fin (k + 1) → Y) → Transcript r Msg → ℝ),
      (∑ p : (Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg,
        if p ∈ S ∩ U then (π p).toReal * F p.1 p.2.1 p.2.2 else 0) =
      ∑ xk : X, ∑ ylt : Fin k → Y, ∑ m : Transcript r Msg,
        ∑ xlt : Fin k → X, ∑ yk : Y,
          (if (xOf xlt xk, yOf ylt yk, m) ∈ S ∩ U then
            (π (xOf xlt xk, yOf ylt yk, m)).toReal else 0) * F (xOf xlt xk) (yOf ylt yk) m := by
    intro F
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Fintype.sum_equiv (splitLastEquiv X k) _
      (fun q : (Fin k → X) × X => ∑ y : Fin (k + 1) → Y, ∑ m : Transcript r Msg,
        (if (xOf q.1 q.2, y, m) ∈ S ∩ U then (π (xOf q.1 q.2, y, m)).toReal else 0) *
          F (xOf q.1 q.2) y m)
      (fun x => by
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun m _ => ?_
        have hx : xOf ((splitLastEquiv X k x).1) ((splitLastEquiv X k x).2) = x :=
          (splitLastEquiv X k).left_inv x
        change (if (x, y, m) ∈ S ∩ U then (π (x, y, m)).toReal * F x y m else 0) = _
        rw [hx]; split_ifs <;> ring)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun xk _ => ?_
    have hinner : ∀ xlt : Fin k → X,
        (∑ y : Fin (k + 1) → Y, ∑ m : Transcript r Msg,
          (if (xOf xlt xk, y, m) ∈ S ∩ U then (π (xOf xlt xk, y, m)).toReal else 0) *
            F (xOf xlt xk) y m) =
        ∑ ylt : Fin k → Y, ∑ m : Transcript r Msg, ∑ yk : Y,
          (if (xOf xlt xk, yOf ylt yk, m) ∈ S ∩ U then
            (π (xOf xlt xk, yOf ylt yk, m)).toReal else 0) * F (xOf xlt xk) (yOf ylt yk) m := by
      intro xlt
      rw [Fintype.sum_equiv (splitLastEquiv Y k) _
        (fun q : (Fin k → Y) × Y => ∑ m : Transcript r Msg,
          (if (xOf xlt xk, yOf q.1 q.2, m) ∈ S ∩ U then
            (π (xOf xlt xk, yOf q.1 q.2, m)).toReal else 0) *
            F (xOf xlt xk) (yOf q.1 q.2) m)
        (fun y => by
          have hy : yOf ((splitLastEquiv Y k y).1) ((splitLastEquiv Y k y).2) = y :=
            (splitLastEquiv Y k).left_inv y
          exact Finset.sum_congr rfl fun m _ => by rw [hy])]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ylt _ => Finset.sum_comm
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ylt _ => Finset.sum_comm
  rw [expectCond_eq_sum, expectCond_eq_sum, mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ hSUpos.le
  rw [hsum_rew (fun x y m => gL x (initVec y) m),
    hsum_rew (fun x y m => gL x (initVec y) m * gR (lastCoord x) (lastCoord y) (initVec y) m),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun xk _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun ylt _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ => ?_
  by_cases hmid :
      probEqOn π (S ∩ U) (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) (xk, ylt, m) = 0
  · have hzero : ∀ xlt yk,
        (if (xOf xlt xk, yOf ylt yk, m) ∈ S ∩ U then
          (π (xOf xlt xk, yOf ylt yk, m)).toReal else 0) = 0 := fun xlt yk => by
      rw [hpt_factor, hmid, zero_mul, zero_mul]
    simp_rw [hzero, zero_mul, Finset.sum_const_zero, mul_zero]
    exact le_rfl
  · have hmid_pos : 0 < probEqOn π (S ∩ U)
        (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) (xk, ylt, m) :=
      lt_of_le_of_ne (probEqOn_nonneg ..) (Ne.symm hmid)
    have hmem : (xk, ylt, m) ∈ SMid := by
      obtain ⟨p, ⟨⟨hS_p, _⟩, hp_eq⟩, _⟩ :=
        (evProb_pos_iff π _).mp (by rwa [← probEqOn_eq_evProb])
      exact hp_eq ▸ hS_p
    have hL_eq :
        (∑ xlt : Fin k → X, ∑ yk : Y,
          (if (xOf xlt xk, yOf ylt yk, m) ∈ S ∩ U then
            (π (xOf xlt xk, yOf ylt yk, m)).toReal else 0) *
            gL (xOf xlt xk) (initVec (yOf ylt yk)) m) =
        probEqOn π (S ∩ U) (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) (xk, ylt, m) *
          (∑ xlt : Fin k → X,
            condProbEqOn π (S ∩ U) (fun p => initVec p.1)
              (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) xlt (xk, ylt, m) *
            gL (xOf xlt xk) ylt m) := by
      simp_rw [hpt_factor, yOf, initVec_splitLastEquiv_symm]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun xlt _ => ?_
      have hsum_yk : ∑ yk : Y, condProbEqOn π (S ∩ U) (fun p => lastCoord p.2.1)
          (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) yk (xk, ylt, m) = 1 :=
        sum_condProbEqOn π (S ∩ U) (fun p => lastCoord p.2.1)
          (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) hmid_pos
      calc
        ∑ yk : Y,
            probEqOn π (S ∩ U) (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) (xk, ylt, m) *
              condProbEqOn π (S ∩ U) (fun p => initVec p.1)
                (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) xlt (xk, ylt, m) *
              condProbEqOn π (S ∩ U) (fun p => lastCoord p.2.1)
                (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) yk (xk, ylt, m) *
              gL (xOf xlt xk) ylt m
          = (probEqOn π (S ∩ U) (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) (xk, ylt, m) *
              (condProbEqOn π (S ∩ U) (fun p => initVec p.1)
                (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) xlt (xk, ylt, m) *
                gL (xOf xlt xk) ylt m)) *
              ∑ yk : Y, condProbEqOn π (S ∩ U) (fun p => lastCoord p.2.1)
                (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) yk (xk, ylt, m) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [hsum_yk, mul_one]
    have hR_eq :
        (∑ xlt : Fin k → X, ∑ yk : Y,
          (if (xOf xlt xk, yOf ylt yk, m) ∈ S ∩ U then
            (π (xOf xlt xk, yOf ylt yk, m)).toReal else 0) *
            (gL (xOf xlt xk) (initVec (yOf ylt yk)) m *
              gR (lastCoord (xOf xlt xk)) (lastCoord (yOf ylt yk)) (initVec (yOf ylt yk)) m)) =
        condExpectMid π U gR xk ylt m *
          (probEqOn π (S ∩ U) (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) (xk, ylt, m) *
            (∑ xlt : Fin k → X,
              condProbEqOn π (S ∩ U) (fun p => initVec p.1)
                (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) xlt (xk, ylt, m) *
              gL (xOf xlt xk) ylt m)) := by
      simp_rw [hpt_factor, xOf, yOf, initVec_splitLastEquiv_symm, lastCoord_splitLastEquiv_symm,
        hcond_yk_eq xk ylt m hmem]
      unfold condExpectMid
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun xlt _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun yk _ => by ring
    rw [hL_eq, hR_eq]
    have hnn :
        0 ≤ probEqOn π (S ∩ U) (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) (xk, ylt, m) *
        ∑ xlt : Fin k → X,
          condProbEqOn π (S ∩ U) (fun p => initVec p.1)
            (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) xlt (xk, ylt, m) *
          gL (xOf xlt xk) ylt m :=
      mul_nonneg (probEqOn_nonneg ..) (Finset.sum_nonneg fun xlt _ =>
        mul_nonneg (condProbEqOn_nonneg ..) (hgL _ _ _))
    exact mul_le_mul_of_nonneg_right (hη xk ylt m hmem) hnn

/-- Shared logarithmic cost-drop wrapper unifying `lem_cost_drop_thec` and `lem_cost_drop_chis`. -/
private theorem log_cost_drop_of_prod
    (π : GenProtocol (Fin (k + 1) → X) (Fin (k + 1) → Y) r Msg) (μ : PMF (X × Y))
    (hrect : HasRectProp π (prodDist μ (k + 1)))
    {U : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg)}
    (hU : IsPartialRectEvent U)
    (SMid : Set (X × (Fin k → Y) × Transcript r Msg))
    (hSUpos : 0 < evProb π ({p | (lastCoord p.1, initVec p.2.1, p.2.2) ∈ SMid} ∩ U))
    {η : ℝ} (hη0 : 0 < η)
    (gL : (Fin (k + 1) → X) → (Fin k → Y) → Transcript r Msg → ℝ)
    (hgL : ∀ x ylt m, 0 ≤ gL x ylt m)
    (gR : X → Y → (Fin k → Y) → Transcript r Msg → ℝ)
    (gFull : (Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg → ℝ)
    (hgFull_nn : ∀ p, 0 ≤ gFull p)
    (hprod : ∀ p ∈ π.support,
      gL p.1 (initVec p.2.1) p.2.2 *
        gR (lastCoord p.1) (lastCoord p.2.1) (initVec p.2.1) p.2.2 = gFull p)
    (hη : ∀ xk ylt m, (xk, ylt, m) ∈ SMid → η ≤ condExpectMid π U gR xk ylt m)
    {cLt cU : ℝ}
    (hcLt_eq : cLt = expectCond π ({p | (lastCoord p.1, initVec p.2.1, p.2.2) ∈ SMid} ∩ U)
      (fun p => gL p.1 (initVec p.2.1) p.2.2))
    (hcU_eq : cU = expectCond π U gFull)
    (hcLt_pos : 0 < cLt) (hcU_pos : 0 < cU) :
    Real.logb 2 cLt ≤
      Real.logb 2 cU +
        Real.logb 2 (1 / evProbCond π {p | (lastCoord p.1, initVec p.2.1, p.2.2) ∈ SMid} U) -
        Real.logb 2 η := by
  set S : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg) :=
    {p | (lastCoord p.1, initVec p.2.1, p.2.2) ∈ SMid}
  have hUpos : 0 < evProb π U := lt_of_lt_of_le hSUpos (evProb_mono π Set.inter_subset_right)
  have hcond_pos : 0 < evProbCond π S U := by rw [evProbCond_eq_div]; exact div_pos hSUpos hUpos
  have hfac := expectCond_prod_mid_ge π μ hrect.hasPartialRectProp hU SMid hSUpos gL hgL gR hη
  have hprod_eq : expectCond π (S ∩ U) (fun p =>
      gL p.1 (initVec p.2.1) p.2.2 * gR (lastCoord p.1) (lastCoord p.2.1) (initVec p.2.1) p.2.2) =
      expectCond π (S ∩ U) gFull := by
    classical
    rw [expectCond_eq_sum, expectCond_eq_sum]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hpW : p ∈ S ∩ U
    · by_cases hps : p ∈ π.support
      · rw [ite_eq_left hpW, ite_eq_left hpW, hprod p hps]
      · have hp0 : (π p).toReal = 0 := by rw [(PMF.apply_eq_zero_iff π p).mpr hps]; simp
        simp [hpW, hp0]
    · simp [hpW]
  have hmul_le : η * cLt ≤ cU / evProbCond π S U := by
    calc
      η * cLt = η * expectCond π (S ∩ U) (fun p => gL p.1 (initVec p.2.1) p.2.2) := by
          rw [hcLt_eq]
      _ ≤ expectCond π (S ∩ U) gFull := by rw [← hprod_eq]; exact hfac
      _ ≤ expectCond π U gFull / evProbCond π S U := by
          have hinc := expectCond_mono_event π (W₁ := U) (W₂ := S) (fun p _ => hgFull_nn p)
            (by rwa [Set.inter_comm])
          rwa [Set.inter_comm] at hinc
      _ = cU / evProbCond π S U := by rw [hcU_eq]
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (mul_pos hη0 hcLt_pos) hmul_le
  rw [Real.logb_mul hη0.ne' hcLt_pos.ne',
    show cU / evProbCond π S U = cU * (1 / evProbCond π S U) by rw [mul_one_div],
    Real.logb_mul hcU_pos.ne' (one_div_ne_zero hcond_pos.ne')] at hlog
  linarith

omit [Fintype X] [Fintype Y] [∀ i, Fintype (Msg i)] in
/-- Full rectangle property of `(piLtView π).toGenProtocol` inherited from `HasRectProp π`. -/
private theorem hasRectProp_piLt_toGenProtocol [Finite X] [Finite Y] [∀ i, Finite (Msg i)]
    (π : GenProtocol (Fin (k + 1) → X) (Fin (k + 1) → Y) r Msg) (μ : PMF (X × Y))
    (hrect : HasRectProp π (prodDist μ (k + 1))) :
    HasRectProp (piLtView π).toGenProtocol (prodDist μ k) := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  let _ : ∀ i, Fintype (Msg i) := fun i => Fintype.ofFinite (Msg i)
  exact hasRectProp_toGenProtocol_of_univ (piLtView π) (prodDist μ k)
    (prop_pi_lt_rect π μ Set.univ (prop_cs_partial_ii hrect.hasPartialRectProp
      ⟨Set.univ, Set.univ, Set.univ, by ext p; simp⟩ (by rw [evProb_univ]; exact zero_lt_one)))

/-- Lemma `lem_cost_drop_thec` (`induction.tex:104-155`): lower bound `η` on conditional
`θ`-cost of `π_k` over `SMid` drops the `θ`-cost of `π_{<k}` on `S ∩ U` by `log₂ η`. -/
theorem lem_cost_drop_thec (hr : 1 ≤ r)
    (π : GenProtocol (Fin (k + 1) → X) (Fin (k + 1) → Y) r Msg) (μ : PMF (X × Y))
    (hrect : HasRectProp π (prodDist μ (k + 1)))
    {U : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg)}
    (hU : IsPartialRectEvent U)
    (SMid : Set (X × (Fin k → Y) × Transcript r Msg))
    (hSUpos : 0 < evProb π ({p | (lastCoord p.1, initVec p.2.1, p.2.2) ∈ SMid} ∩ U))
    {η : ℝ} (hη0 : 0 < η)
    (hη : ∀ xk ylt m, (xk, ylt, m) ∈ SMid →
      η ≤ condExpectMid π U
        (fun xk yk ylt m => thetaCostAt (piLastView π).toGenProtocol μ xk yk (msgToLast ylt m))
        xk ylt m) :
    let S : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg) :=
      {p | (lastCoord p.1, initVec p.2.1, p.2.2) ∈ SMid}
    Real.logb 2 (thetaCostView (piLtView π) (prodDist μ k) (S ∩ U)) ≤
      Real.logb 2 (thetaCostView π.toView (prodDist μ (k + 1)) U) +
        Real.logb 2 (1 / evProbCond π S U) - Real.logb 2 η := by
  have hUpos : 0 < evProb π U := lt_of_lt_of_le hSUpos (evProb_mono π Set.inter_subset_right)
  have hpiLt_rect := hasRectProp_piLt_toGenProtocol π μ hrect
  exact log_cost_drop_of_prod π μ hrect hU SMid hSUpos hη0
    (fun x ylt m => thetaCostAt (piLtView π).toGenProtocol (prodDist μ k) (initVec x) ylt
      (msgToLt (lastCoord x) m)) (fun _ _ _ => thetaCostAt_nonneg ..)
    (fun xk yk ylt m => thetaCostAt (piLastView π).toGenProtocol μ xk yk (msgToLast ylt m))
    (fun p => thetaCostAt π (prodDist μ (k + 1)) p.1 p.2.1 p.2.2)
    (fun _ => thetaCostAt_nonneg ..)
    (fun _ hp => lem_sum_thetacost hr π μ hrect.hasPartialRectProp hp) hη
    (by rw [thetaCostView_eq]; rfl)
    (by rw [thetaCostView_eq, GenProtocol.toView_toGenProtocol]; rfl)
    (lt_of_lt_of_le hSUpos
      (evProb_le_thetaCostView_view (piLtView π) (prodDist μ k) hpiLt_rect hSUpos))
    (lt_of_lt_of_le hUpos (evProb_le_thetaCostView hrect hUpos))

/-- Lemma `lem_cost_drop_chis` for Alice (`induction.tex:158-167`). -/
theorem lem_cost_drop_chis_A (hr : 1 ≤ r)
    (π : GenProtocol (Fin (k + 1) → X) (Fin (k + 1) → Y) r Msg) (μ : PMF (X × Y))
    (hrect : HasRectProp π (prodDist μ (k + 1)))
    {U : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg)}
    (hU : IsPartialRectEvent U)
    (SMid : Set (X × (Fin k → Y) × Transcript r Msg))
    (hSUpos : 0 < evProb π ({p | (lastCoord p.1, initVec p.2.1, p.2.2) ∈ SMid} ∩ U))
    {η : ℝ} (hη0 : 0 < η)
    (hη : ∀ xk ylt m, (xk, ylt, m) ∈ SMid →
      η ≤ condExpectMid π U
        (fun xk yk ylt m => chiSqCostAAt (piLastView π).toGenProtocol μ xk yk (msgToLast ylt m))
        xk ylt m) :
    let S : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg) :=
      {p | (lastCoord p.1, initVec p.2.1, p.2.2) ∈ SMid}
    Real.logb 2 (chiSqCostAView (piLtView π) (prodDist μ k) (S ∩ U)) ≤
      Real.logb 2 (chiSqCostAView π.toView (prodDist μ (k + 1)) U) +
        Real.logb 2 (1 / evProbCond π S U) - Real.logb 2 η := by
  have hUpos : 0 < evProb π U := lt_of_lt_of_le hSUpos (evProb_mono π Set.inter_subset_right)
  have hpiLt_rect := hasRectProp_piLt_toGenProtocol π μ hrect
  exact log_cost_drop_of_prod π μ hrect hU SMid hSUpos hη0
    (fun x ylt m => chiSqCostAAt (piLtView π).toGenProtocol (prodDist μ k) (initVec x) ylt
      (msgToLt (lastCoord x) m)) (fun _ _ _ => chiSqCostAAt_nonneg ..)
    (fun xk yk ylt m => chiSqCostAAt (piLastView π).toGenProtocol μ xk yk (msgToLast ylt m))
    (fun p => chiSqCostAAt π (prodDist μ (k + 1)) p.1 p.2.1 p.2.2)
    (fun _ => chiSqCostAAt_nonneg ..)
    (fun _ hp => lem_sum_chicost_A hr π μ hrect.hasPartialRectProp hp) hη
    (by rw [chiSqCostAView_eq]; rfl)
    (by rw [chiSqCostAView_eq, GenProtocol.toView_toGenProtocol]; rfl)
    (lt_of_lt_of_le hSUpos
      (evProb_le_chiSqCostAView_view (piLtView π) (prodDist μ k) hpiLt_rect hSUpos))
    (lt_of_lt_of_le hUpos (evProb_le_chiSqCostAView hrect hUpos))

/-- Lemma `lem_cost_drop_chis` for Bob (`induction.tex:168-176`). -/
theorem lem_cost_drop_chis_B (hr : 1 ≤ r)
    (π : GenProtocol (Fin (k + 1) → X) (Fin (k + 1) → Y) r Msg) (μ : PMF (X × Y))
    (hrect : HasRectProp π (prodDist μ (k + 1)))
    {U : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg)}
    (hU : IsPartialRectEvent U)
    (SMid : Set (X × (Fin k → Y) × Transcript r Msg))
    (hSUpos : 0 < evProb π ({p | (lastCoord p.1, initVec p.2.1, p.2.2) ∈ SMid} ∩ U))
    {η : ℝ} (hη0 : 0 < η)
    (hη : ∀ xk ylt m, (xk, ylt, m) ∈ SMid →
      η ≤ condExpectMid π U
        (fun xk yk ylt m => chiSqCostBAt (piLastView π).toGenProtocol μ xk yk (msgToLast ylt m))
        xk ylt m) :
    let S : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg) :=
      {p | (lastCoord p.1, initVec p.2.1, p.2.2) ∈ SMid}
    Real.logb 2 (chiSqCostBView (piLtView π) (prodDist μ k) (S ∩ U)) ≤
      Real.logb 2 (chiSqCostBView π.toView (prodDist μ (k + 1)) U) +
        Real.logb 2 (1 / evProbCond π S U) - Real.logb 2 η := by
  have hUpos : 0 < evProb π U := lt_of_lt_of_le hSUpos (evProb_mono π Set.inter_subset_right)
  have hpiLt_rect := hasRectProp_piLt_toGenProtocol π μ hrect
  exact log_cost_drop_of_prod π μ hrect hU SMid hSUpos hη0
    (fun x ylt m => chiSqCostBAt (piLtView π).toGenProtocol (prodDist μ k) (initVec x) ylt
      (msgToLt (lastCoord x) m)) (fun _ _ _ => chiSqCostBAt_nonneg ..)
    (fun xk yk ylt m => chiSqCostBAt (piLastView π).toGenProtocol μ xk yk (msgToLast ylt m))
    (fun p => chiSqCostBAt π (prodDist μ (k + 1)) p.1 p.2.1 p.2.2)
    (fun _ => chiSqCostBAt_nonneg ..)
    (fun _ hp => lem_sum_chicost_B hr π μ hrect.hasPartialRectProp hp) hη
    (by rw [chiSqCostBView_eq]; rfl)
    (by rw [chiSqCostBView_eq, GenProtocol.toView_toGenProtocol]; rfl)
    (lt_of_lt_of_le hSUpos
      (evProb_le_chiSqCostBView_view (piLtView π) (prodDist μ k) hpiLt_rect hSUpos))
    (lt_of_lt_of_le hUpos (evProb_le_chiSqCostBView hrect hUpos))

end CostDrop

/-! ### Advantage-Transfer Lemma (`lem_cost_decs_adv`) -/

section CostDecsAdv

variable {X Y : Type*} [Fintype X] [Fintype Y] {r k : ℕ} {Msg : Fin (r + 1) → Type*}
  [∀ i, Fintype (Msg i)]

/-- Rewrite `weightedAdvOn` using the event `B = b` for either `b : Bool`. -/
private theorem weightedAdvOn_eq_sum_abs_bool {Ω α : Type*} [Fintype Ω] [Fintype α]
    (p : PMF Ω) (B : Ω → Bool) (R : Ω → α) (W : Set Ω) (b : Bool) :
    weightedAdvOn p B R W =
      ∑ a : α, |2 * probEqOn p W (fun ω => (B ω, R ω)) (b, a) - probEqOn p W R a| := by
  rw [weightedAdvOn_eq_sum_abs]
  refine Finset.sum_congr rfl fun a _ => ?_
  cases b
  · have hsum : probEqOn p W (fun ω => (B ω, R ω)) (false, a) +
        probEqOn p W (fun ω => (B ω, R ω)) (true, a) = probEqOn p W R a := by
      have h := sum_probEqOn_pair p W R B a
      simpa [Fintype.sum_bool, add_comm] using h
    rw [show 2 * probEqOn p W (fun ω => (B ω, R ω)) (true, a) - probEqOn p W R a =
        -(2 * probEqOn p W (fun ω => (B ω, R ω)) (false, a) - probEqOn p W R a) by linarith,
      abs_neg]
  · rfl

/-- Equation `(eqn_adv_xm_xym)` (`induction.tex:207-225`): when `f^{⊕k}` has uniform majority `b`
conditioned on `(X_{k+1}, Y_{<k+1}, M, W)`, revealing `Y_{<k+1}` does not change the expected
advantage of `f^{⊕k}` given `M^{(π_{<k})} = (X_{k+1}, M)`. -/
theorem expectedAdvOn_piLt_eq_mid
    (π : GenProtocol (Fin (k + 1) → X) (Fin (k + 1) → Y) r Msg) (f : X → Y → Bool)
    {W : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg)}
    (hW : 0 < evProb π W) (b : Bool)
    (hb : ∀ xk ylt m,
      0 < probEqOn π W (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) (xk, ylt, m) →
      1 / 2 ≤ condProbEqOn π W (fun p => xorFun f k (initVec p.1) (initVec p.2.1))
        (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) b (xk, ylt, m)) :
    expectedAdvOn π (fun p => xorFun f k (initVec p.1) (initVec p.2.1))
      (fun p => (piLtView π).mOf p) W =
    expectedAdvOn π (fun p => xorFun f k (initVec p.1) (initVec p.2.1))
      (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) W := by
  let eLt : (X × Transcript r Msg) ≃ Transcript r (MsgLt X r Msg) :=
    { toFun := fun p => msgToLt p.1 p.2
      invFun := msgFromLt
      left_inv := fun ⟨xk, m⟩ => Prod.ext rfl (funext fun ⟨t, ht⟩ => by cases t <;> rfl)
      right_inv := fun m => funext fun ⟨t, ht⟩ => by cases t <;> rfl }
  have hrew : expectedAdvOn π (fun p => xorFun f k (initVec p.1) (initVec p.2.1))
      (fun p => (piLtView π).mOf p) W =
      expectedAdvOn π (fun p => xorFun f k (initVec p.1) (initVec p.2.1))
        (fun p => (lastCoord p.1, p.2.2)) W :=
    expectedAdvOn_comp_equiv π (fun p => xorFun f k (initVec p.1) (initVec p.2.1))
      (fun p => (lastCoord p.1, p.2.2)) eLt W
  rw [hrew, expectedAdvOn_eq_div _ _ _ hW, expectedAdvOn_eq_div _ _ _ hW]
  congr 1
  rw [weightedAdvOn_eq_sum_abs_bool π _ (fun p => (lastCoord p.1, p.2.2)) W b,
    weightedAdvOn_eq_sum_abs_bool π _ (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) W b,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun xk _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hterm_nn : ∀ ylt : Fin k → Y,
      0 ≤ 2 * probEqOn π W (fun p => (xorFun f k (initVec p.1) (initVec p.2.1),
            (lastCoord p.1, initVec p.2.1, p.2.2))) (b, (xk, ylt, m)) -
          probEqOn π W (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) (xk, ylt, m) := by
    intro ylt
    by_cases h0 : probEqOn π W (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) (xk, ylt, m) = 0
    · have hnum : probEqOn π W (fun p => (xorFun f k (initVec p.1) (initVec p.2.1),
          (lastCoord p.1, initVec p.2.1, p.2.2))) (b, (xk, ylt, m)) = 0 := by
        refine le_antisymm ?_ (probEqOn_nonneg ..)
        rw [← h0, probEqOn_eq_evProb, probEqOn_eq_evProb]
        exact evProb_mono π fun p ⟨hW, heq⟩ => ⟨hW, (Prod.mk.inj heq).2⟩
      simp [h0, hnum]
    · have hpos : 0 < probEqOn π W (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) (xk, ylt, m) :=
        lt_of_le_of_ne (probEqOn_nonneg ..) (Ne.symm h0)
      have hge := hb xk ylt m hpos
      rw [condProbEqOn_eq_div, le_div_iff₀ hpos] at hge
      linarith
  have hsum_num : probEqOn π W (fun p => (xorFun f k (initVec p.1) (initVec p.2.1),
        (lastCoord p.1, p.2.2))) (b, (xk, m)) =
      ∑ ylt : Fin k → Y, probEqOn π W (fun p => (xorFun f k (initVec p.1) (initVec p.2.1),
        (lastCoord p.1, initVec p.2.1, p.2.2))) (b, (xk, ylt, m)) := by
    rw [← sum_probEqOn_pair π W (fun p => (xorFun f k (initVec p.1) (initVec p.2.1),
      (lastCoord p.1, p.2.2))) (fun p => initVec p.2.1)]
    refine Finset.sum_congr rfl fun ylt _ => probEqOn_congr π fun p => by
      simp only [Prod.mk.injEq]; tauto
  have hsum_den : probEqOn π W (fun p => (lastCoord p.1, p.2.2)) (xk, m) =
      ∑ ylt : Fin k → Y, probEqOn π W (fun p => (lastCoord p.1, initVec p.2.1, p.2.2))
        (xk, ylt, m) := by
    rw [← sum_probEqOn_pair π W (fun p => (lastCoord p.1, p.2.2)) (fun p => initVec p.2.1)]
    refine Finset.sum_congr rfl fun ylt _ => probEqOn_congr π fun p => by
      simp only [Prod.mk.injEq]; tauto
  rw [hsum_num, hsum_den, Finset.mul_sum, ← Finset.sum_sub_distrib,
    abs_of_nonneg (Finset.sum_nonneg fun ylt _ => hterm_nn ylt)]
  exact Finset.sum_congr rfl fun ylt _ => (abs_of_nonneg (hterm_nn ylt)).symm

/-- Equation `(eqn_adv_product)` (`induction.tex:226-234`): under `HasPartialRectPropOn π μ W`,
the advantage of `f^{⊕(k+1)}` conditioned on `(X_{k+1}, Y_{<k+1}, M, W)` equals the product of the
advantages of `f^{⊕k}` and `f(X_{k+1}, Y_{k+1})`. -/
theorem advOn_xor_product
    (π : GenProtocol (Fin (k + 1) → X) (Fin (k + 1) → Y) r Msg) (μ : PMF (X × Y))
    (f : X → Y → Bool)
    (W : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg))
    (hrect : HasPartialRectPropOn π μ W) (hW : 0 < evProb π W)
    (xk : X) (ylt : Fin k → Y) (m : Transcript r Msg)
    (hpos : 0 < probEqOn π W (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) (xk, ylt, m)) :
    advOn π (fun p => xorFun f (k + 1) p.1 p.2.1)
      (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) W (xk, ylt, m) =
    advOn π (fun p => xorFun f k (initVec p.1) (initVec p.2.1))
      (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) W (xk, ylt, m) *
    advOn π (fun p => f (lastCoord p.1) (lastCoord p.2.1))
      (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) W (xk, ylt, m) := by
  classical
  let E : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg) :=
    {p | p ∈ W ∧ (lastCoord p.1, initVec p.2.1, p.2.2) = (xk, ylt, m)}
  have hEpos : 0 < evProb π E := by rw [← probEqOn_eq_evProb]; exact hpos
  have hEsupp : ∃ p ∈ E, p ∈ π.support := (evProb_pos_iff π E).mp hEpos
  let q := π.filter E hEsupp
  let R₁ : (Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg → Bool :=
    fun p => xorFun f k (initVec p.1) (initVec p.2.1)
  let R₂ : (Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg → Bool :=
    fun p => f (lastCoord p.1) (lastCoord p.2.1)
  have hprob_q : ∀ {α : Type} (φ : _ → α) (a : α),
      probEq q φ a = condProbEqOn π W φ (fun p => (lastCoord p.1, initVec p.2.1, p.2.2))
        a (xk, ylt, m) := by
    intro α φ a
    rw [probEq_filter, condProbEqOn_eq_div]
    congr 1
    · rw [probEqOn_eq_evProb, probEqOn_eq_evProb]
      congr 1; ext p; simp only [E, Set.mem_ofPred_eq, Prod.mk.injEq]; tauto
    · exact (probEqOn_eq_evProb ..).symm
  have hindep : ∀ b₁ b₂ : Bool,
      probEq q (fun p => (R₁ p, R₂ p)) (b₁, b₂) = probEq q R₁ b₁ * probEq q R₂ b₂ := by
    intro b₁ b₂
    rw [hprob_q (fun p => (R₁ p, R₂ p)) (b₁, b₂), hprob_q R₁ b₁, hprob_q R₂ b₂]
    have hsum_pair : condProbEqOn π W (fun p => (R₁ p, R₂ p))
        (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) (b₁, b₂) (xk, ylt, m) =
        ∑ xlt : Fin k → X, ∑ yk : Y,
          if xorFun f k xlt ylt = b₁ ∧ f xk yk = b₂ then
            condProbEqOn π W (fun p => (initVec p.1, lastCoord p.2.1))
              (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) (xlt, yk) (xk, ylt, m)
          else 0 := by
      rw [condProbEqOn_eq_div]
      simp_rw [condProbEqOn_eq_div]
      have hdiv : ∀ xlt : Fin k → X,
          (∑ yk : Y, if xorFun f k xlt ylt = b₁ ∧ f xk yk = b₂ then
            probEqOn π W (fun p => ((initVec p.1, lastCoord p.2.1),
              (lastCoord p.1, initVec p.2.1, p.2.2))) ((xlt, yk), (xk, ylt, m)) /
            probEqOn π W (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) (xk, ylt, m) else 0) =
          (∑ yk : Y, if xorFun f k xlt ylt = b₁ ∧ f xk yk = b₂ then
            probEqOn π W (fun p => ((initVec p.1, lastCoord p.2.1),
              (lastCoord p.1, initVec p.2.1, p.2.2))) ((xlt, yk), (xk, ylt, m)) else 0) /
            probEqOn π W (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) (xk, ylt, m) := by
        intro xlt; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
      simp_rw [hdiv, ← Finset.sum_div]
      congr 1
      rw [probEqOn_eq_sum]
      simp_rw [probEqOn_eq_sum]
      trans ∑ p, ∑ xlt, ∑ yk,
        if xorFun f k xlt ylt = b₁ ∧ f xk yk = b₂ then
          if p ∈ W ∧ ((initVec p.1, lastCoord p.2.1), (lastCoord p.1, initVec p.2.1, p.2.2)) =
              ((xlt, yk), (xk, ylt, m)) then (π p).toReal else 0
        else 0
      · refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_eq_single (initVec p.1)]
        · rw [Finset.sum_eq_single (lastCoord p.2.1)]
          · by_cases hmid : (lastCoord p.1, initVec p.2.1, p.2.2) = (xk, ylt, m)
            · rcases Prod.mk.inj hmid with ⟨hxk', hylt_m⟩
              rcases Prod.mk.inj hylt_m with ⟨hylt', hm'⟩
              simp only [R₁, R₂, hxk', hylt', hm', Prod.mk.injEq, and_true]
              by_cases h1 : xorFun f k (initVec p.1) ylt = b₁ <;>
                by_cases h2 : f xk (lastCoord p.2.1) = b₂ <;>
                by_cases hW' : p ∈ W <;> simp [h1, h2, hW']
            · simp [hmid]
          · intro yk _ hyk; split_ifs with h1 h2
            · exact absurd (Prod.mk.inj (Prod.mk.inj h2.2).1).2 hyk.symm
            · rfl
            · rfl
          · simp
        · intro xlt _ hxlt
          exact Finset.sum_eq_zero fun yk _ => by
            split_ifs with h1 h2
            · exact absurd (Prod.mk.inj (Prod.mk.inj h2.2).1).1 hxlt.symm
            · rfl
            · rfl
        · simp
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun xlt _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun yk _ => by split_ifs <;> simp
    have hsum1 : condProbEqOn π W R₁
        (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) b₁ (xk, ylt, m) =
        ∑ xlt : Fin k → X, if xorFun f k xlt ylt = b₁ then
          condProbEqOn π W (fun p => initVec p.1)
            (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) xlt (xk, ylt, m) else 0 := by
      rw [condProbEqOn_eq_div]
      simp_rw [condProbEqOn_eq_div]
      trans (∑ xlt, if xorFun f k xlt ylt = b₁ then
          probEqOn π W (fun p => (initVec p.1, (lastCoord p.1, initVec p.2.1, p.2.2)))
            (xlt, (xk, ylt, m)) else 0) /
          probEqOn π W (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) (xk, ylt, m)
      · congr 1
        rw [probEqOn_eq_sum]; simp_rw [probEqOn_eq_sum]
        trans ∑ p, ∑ xlt, if xorFun f k xlt ylt = b₁ then
            if p ∈ W ∧ (initVec p.1, (lastCoord p.1, initVec p.2.1, p.2.2)) = (xlt, (xk, ylt, m))
            then (π p).toReal else 0 else 0
        · refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_eq_single (initVec p.1)]
          · by_cases hmid : (lastCoord p.1, initVec p.2.1, p.2.2) = (xk, ylt, m)
            · rcases Prod.mk.inj hmid with ⟨hxk', hylt_m⟩
              rcases Prod.mk.inj hylt_m with ⟨hylt', hm'⟩
              simp only [R₁, hxk', hylt', hm', Prod.mk.injEq, and_true]
              by_cases h1 : xorFun f k (initVec p.1) ylt = b₁ <;>
                by_cases hW' : p ∈ W <;> simp [h1, hW']
            · simp [hmid]
          · intro xlt _ hxlt; split_ifs with h1 h2
            · exact absurd (Prod.mk.inj h2.2).1 hxlt.symm
            · rfl
            · rfl
          · simp
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun xlt _ => by split_ifs <;> simp
      · rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
    have hsum2 : condProbEqOn π W R₂
        (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) b₂ (xk, ylt, m) =
        ∑ yk : Y, if f xk yk = b₂ then
          condProbEqOn π W (fun p => lastCoord p.2.1)
            (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) yk (xk, ylt, m) else 0 := by
      rw [condProbEqOn_eq_div]
      simp_rw [condProbEqOn_eq_div]
      trans (∑ yk, if f xk yk = b₂ then
          probEqOn π W (fun p => (lastCoord p.2.1, (lastCoord p.1, initVec p.2.1, p.2.2)))
            (yk, (xk, ylt, m)) else 0) /
          probEqOn π W (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) (xk, ylt, m)
      · congr 1
        rw [probEqOn_eq_sum]; simp_rw [probEqOn_eq_sum]
        trans ∑ p, ∑ yk, if f xk yk = b₂ then
            if p ∈ W ∧ (lastCoord p.2.1, (lastCoord p.1, initVec p.2.1, p.2.2)) = (yk, (xk, ylt, m))
            then (π p).toReal else 0 else 0
        · refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_eq_single (lastCoord p.2.1)]
          · by_cases hmid : (lastCoord p.1, initVec p.2.1, p.2.2) = (xk, ylt, m)
            · rcases Prod.mk.inj hmid with ⟨hxk', hylt_m⟩
              rcases Prod.mk.inj hylt_m with ⟨hylt', hm'⟩
              simp only [R₂, hxk', hylt', hm', Prod.mk.injEq, and_true]
              by_cases h2 : f xk (lastCoord p.2.1) = b₂ <;>
                by_cases hW' : p ∈ W <;> simp [h2, hW']
            · simp [hmid]
          · intro yk _ hyk; split_ifs with h1 h2
            · exact absurd (Prod.mk.inj h2.2).1 hyk.symm
            · rfl
            · rfl
          · simp
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun yk _ => by split_ifs <;> simp
      · rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
    rw [hsum_pair, hsum1, hsum2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun xlt _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun yk _ => ?_
    rw [prop_independent_x_lt_k_y_k π μ W hrect hW xlt yk xk ylt m]
    by_cases h1 : xorFun f k xlt ylt = b₁ <;> by_cases h2 : f xk yk = b₂ <;> simp [h1, h2]
  let σ₁ := 2 * probEq q R₁ false - 1
  let σ₂ := 2 * probEq q R₂ false - 1
  have hxor := prop_xor q R₁ R₂ hindep (σ₁ := σ₁) (σ₂ := σ₂) (by dsimp [σ₁]; ring)
    (by dsimp [σ₂]; ring)
  have hxor_eq : (fun p => xor (R₁ p) (R₂ p)) = (fun p => xorFun f (k + 1) p.1 p.2.1) := by
    funext p; exact (xorFun_succ_last f k p.1 p.2.1).symm
  rw [hxor_eq] at hxor
  rw [advOn_eq_false _ _ _ _ hpos, advOn_eq_false _ _ _ _ hpos, advOn_eq_false _ _ _ _ hpos,
    ← hprob_q (fun p => xorFun f (k + 1) p.1 p.2.1) false, ← hprob_q R₁ false, ← hprob_q R₂ false,
    hxor, ← abs_mul]
  congr 1
  dsimp only [σ₁, σ₂]; ring

/-- Lemma `lem_cost_decs_adv` (Part 1, `induction.tex:180-241`): when `f^{⊕k}` has uniform majority
bit `b` given `(X_{k+1}, Y_{<k+1}, M, S ∩ U)`, the expected advantage of `π_{<k}` on `S ∩ U` is at
least the partial expected advantage of `π` on `S ∩ U`. -/
theorem lem_cost_decs_adv_part1
    (π : GenProtocol (Fin (k + 1) → X) (Fin (k + 1) → Y) r Msg) (μ : PMF (X × Y))
    (f : X → Y → Bool) (hrect : HasPartialRectProp π μ)
    {U S : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg)}
    (hS : IsPartialRectEvent S) (hU : IsPartialRectEvent U)
    (hSUpos : 0 < evProb π (S ∩ U)) (b : Bool)
    (hb : ∀ xk ylt m,
      0 < probEqOn π (S ∩ U) (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) (xk, ylt, m) →
      1 / 2 ≤ condProbEqOn π (S ∩ U) (fun p => xorFun f k (initVec p.1) (initVec p.2.1))
        (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) b (xk, ylt, m)) :
    expectedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1)
      (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) (S ∩ U) ≤
    expectedAdvOn π (fun p => xorFun f k (initVec p.1) (initVec p.2.1))
      (fun p => (piLtView π).mOf p) (S ∩ U) := by
  rw [expectedAdvOn_piLt_eq_mid π f hSUpos b hb, expectedAdvOn_eq_div _ _ _ hSUpos,
    expectedAdvOn_eq_div _ _ _ hSUpos, weightedAdvOn_eq_sum, weightedAdvOn_eq_sum]
  have hSUrect : HasPartialRectPropOn π μ (S ∩ U) :=
    prop_cs_partial_ii hrect (prop_cs_partial_iv_pt hS hU) hSUpos
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun t _ => ?_) hSUpos.le
  rcases t with ⟨xk, ylt, m⟩
  by_cases h0 : probEqOn π (S ∩ U) (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) (xk, ylt, m) = 0
  · simp [h0]
  · have hpos : 0 < probEqOn π (S ∩ U) (fun p => (lastCoord p.1, initVec p.2.1, p.2.2))
        (xk, ylt, m) := lt_of_le_of_ne (probEqOn_nonneg ..) (Ne.symm h0)
    rw [advOn_xor_product π μ f (S ∩ U) hSUrect hSUpos xk ylt m hpos]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (advOn_nonneg ..) (advOn_le_one ..)) hpos.le

/-- Lemma `lem_cost_decs_adv` (Part 2, `induction.tex:190-288`): if additionally `π_k` has expected
advantage at most `η` on `S ∩ U` with `η^(1/4)` sufficiently small relative to `U`'s maximizer
score, then `π_{<k}` gains a factor of `(1/2) * η^(-1/2)` in expected advantage. -/
theorem lem_cost_decs_adv_part2
    (π : GenProtocol (Fin (k + 1) → X) (Fin (k + 1) → Y) r Msg) (μ : PMF (X × Y))
    (f : X → Y → Bool) (hrect : HasPartialRectProp π μ)
    {V U S : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg)}
    (hUmax : IsMaxU π f V U) (hS : IsPartialRectEvent S) (hSUpos : 0 < evProb π (S ∩ U))
    (b : Bool)
    (hb : ∀ xk ylt m,
      0 < probEqOn π (S ∩ U) (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) (xk, ylt, m) →
      1 / 2 ≤ condProbEqOn π (S ∩ U) (fun p => xorFun f k (initVec p.1) (initVec p.2.1))
        (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) b (xk, ylt, m))
    {η : ℝ} (hη0 : 0 < η)
    (hη_adv : expectedAdvOn π (fun p => f (lastCoord p.1) (lastCoord p.2.1))
      (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) (S ∩ U) ≤ η)
    (hη_small : η ^ ((1 : ℝ) / 4) * maxUScore π f U ≤ (1 / 2) * maxUScore π f (S ∩ U)) :
    (1 / 2) * η ^ (-((1 : ℝ) / 2)) *
      expectedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1)
        (fun p => (lastCoord p.1, initVec p.2.1, p.2.2)) (S ∩ U) ≤
    expectedAdvOn π (fun p => xorFun f k (initVec p.1) (initVec p.2.1))
      (fun p => (piLtView π).mOf p) (S ∩ U) := by
  classical
  rw [expectedAdvOn_piLt_eq_mid π f hSUpos b hb]
  have hSUpt : IsPartialRectEvent (S ∩ U) := prop_cs_partial_iv_pt hS hUmax.1
  have hSUrect : HasPartialRectPropOn π μ (S ∩ U) := prop_cs_partial_ii hrect hSUpt hSUpos
  let mid : (Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg →
      X × (Fin k → Y) × Transcript r Msg := fun p => (lastCoord p.1, initVec p.2.1, p.2.2)
  let TMid : Set (X × (Fin k → Y) × Transcript r Msg) :=
    {t | η ^ ((1 : ℝ) / 2) ≤ advOn π (fun p => f (lastCoord p.1) (lastCoord p.2.1)) mid (S ∩ U) t}
  let T : Set ((Fin (k + 1) → X) × (Fin (k + 1) → Y) × Transcript r Msg) := {p | mid p ∈ TMid}
  have hη_half_pos : 0 < η ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hη0 _
  have hη_quarter_sq : (η ^ ((1 : ℝ) / 4)) ^ 2 = η ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hη0.le]; norm_num
  have hη_half_sq : (η ^ ((1 : ℝ) / 2)) ^ 2 = η := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hη0.le]; norm_num
  have hmarkov : evProbCond π T (S ∩ U) ≤ η ^ ((1 : ℝ) / 2) := by
    rw [evProbCond_eq_div, div_le_iff₀ hSUpos]
    have hsum_T : evProb π (T ∩ (S ∩ U)) =
        ∑ t : X × (Fin k → Y) × Transcript r Msg,
          if t ∈ TMid then probEqOn π (S ∩ U) mid t else 0 := by
      rw [evProb_eq_sum]
      simp_rw [probEqOn_eq_sum]
      trans ∑ p, ∑ t, if t ∈ TMid then (if p ∈ S ∩ U ∧ mid p = t then (π p).toReal else 0) else 0
      · refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_eq_single (mid p)]
        · by_cases hp : p ∈ S ∩ U <;> by_cases ht : mid p ∈ TMid <;> simp [T, hp, ht]
        · intro t _ ht; split_ifs with h1 h2
          · exact absurd h2.2 ht.symm
          · rfl
          · rfl
        · simp
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => by split_ifs <;> simp
    have hmul : η ^ ((1 : ℝ) / 2) * evProb π (T ∩ (S ∩ U)) ≤
        weightedAdvOn π (fun p => f (lastCoord p.1) (lastCoord p.2.1)) mid (S ∩ U) := by
      rw [hsum_T, Finset.mul_sum, weightedAdvOn_eq_sum]
      refine Finset.sum_le_sum fun t _ => ?_
      by_cases ht : t ∈ TMid
      · rw [ite_eq_left ht, mul_comm]
        exact mul_le_mul_of_nonneg_left ht (probEqOn_nonneg ..)
      · rw [ite_eq_right ht, mul_zero]
        exact mul_nonneg (probEqOn_nonneg ..) (advOn_nonneg ..)
    have hw_le : weightedAdvOn π (fun p => f (lastCoord p.1) (lastCoord p.2.1)) mid (S ∩ U) ≤
        η * evProb π (S ∩ U) := by
      rw [weightedAdvOn_eq_evProb_mul_expectedAdvOn, mul_comm]
      exact mul_le_mul_of_nonneg_right hη_adv hSUpos.le
    have hle : η ^ ((1 : ℝ) / 2) * evProb π (T ∩ (S ∩ U)) ≤
        η ^ ((1 : ℝ) / 2) * (η ^ ((1 : ℝ) / 2) * evProb π (S ∩ U)) := by
      calc
        _ ≤ η * evProb π (S ∩ U) := hmul.trans hw_le
        _ = (η ^ ((1 : ℝ) / 2)) ^ 2 * evProb π (S ∩ U) := by rw [hη_half_sq]
        _ = η ^ ((1 : ℝ) / 2) * (η ^ ((1 : ℝ) / 2) * evProb π (S ∩ U)) := by ring
    exact le_of_mul_le_mul_left hle hη_half_pos
  have hT_contrib :
      (∑ t : X × (Fin k → Y) × Transcript r Msg,
        if t ∈ TMid then
          probEqOn π (S ∩ U) mid t *
            advOn π (fun p => xorFun f (k + 1) p.1 p.2.1) mid (S ∩ U) t
        else 0) ≤
      (1 / 2) * weightedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1) mid (S ∩ U) := by
    have hEq_T :
        (∑ t : X × (Fin k → Y) × Transcript r Msg,
          if t ∈ TMid then
            probEqOn π (S ∩ U) mid t *
              advOn π (fun p => xorFun f (k + 1) p.1 p.2.1) mid (S ∩ U) t
          else 0) =
        weightedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1) mid (T ∩ (S ∩ U)) := by
      rw [weightedAdvOn_eq_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases ht : t ∈ TMid
      · rw [ite_eq_left ht]
        have hp_eq : probEqOn π (T ∩ (S ∩ U)) mid t = probEqOn π (S ∩ U) mid t :=
          probEqOn_congr π fun p => by
            simp only [T, Set.mem_inter_iff, Set.mem_ofPred_eq]
            exact ⟨fun ⟨⟨_, hSU⟩, hm⟩ => ⟨hSU, hm⟩, fun ⟨hSU, hm⟩ => ⟨⟨hm.symm ▸ ht, hSU⟩, hm⟩⟩
        by_cases h0 : probEqOn π (S ∩ U) mid t = 0
        · simp [hp_eq, h0]
        · have hpos : 0 < probEqOn π (S ∩ U) mid t :=
            lt_of_le_of_ne (probEqOn_nonneg ..) (Ne.symm h0)
          have hpos' : 0 < probEqOn π (T ∩ (S ∩ U)) mid t := hp_eq.symm ▸ hpos
          rw [hp_eq, advOn_eq_false _ _ _ _ hpos, advOn_eq_false _ _ _ _ hpos']
          congr 3; congr 1
          rw [condProbEqOn_eq_div, condProbEqOn_eq_div, hp_eq]
          congr 1
          exact (probEqOn_congr π fun p => by
            simp only [T, Set.mem_inter_iff, Set.mem_ofPred_eq, Prod.mk.injEq]
            exact ⟨fun ⟨⟨_, hSU⟩, hf, hm⟩ => ⟨hSU, hf, hm⟩,
              fun ⟨hSU, hf, hm⟩ => ⟨⟨hm.symm ▸ ht, hSU⟩, hf, hm⟩⟩).symm
      · rw [ite_eq_right ht]
        have hp0 : probEqOn π (T ∩ (S ∩ U)) mid t = 0 := by
          rw [probEqOn_eq_evProb]
          have hemp : {p | p ∈ T ∩ (S ∩ U) ∧ mid p = t} = ∅ := by
            ext p; simp only [T, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
              iff_false]
            rintro ⟨⟨h1, _⟩, h2⟩; exact ht (h2 ▸ h1)
          rw [hemp, evProb_empty]
        simp [hp0]
    rw [hEq_T]
    have hTSUpt : IsPartialRectEvent (T ∩ (S ∩ U)) :=
      prop_cs_partial_iv_pt (isPartialRectEvent_of_mid TMid) hSUpt
    have hTSUsubV : T ∩ (S ∩ U) ⊆ V :=
      Set.inter_subset_right.trans (Set.inter_subset_right.trans hUmax.2.1)
    have hmaxT := hUmax.2.2 (T ∩ (S ∩ U)) hTSUpt hTSUsubV
    have hsqrt_T : Real.sqrt (evProb π (T ∩ (S ∩ U))) ≤
        η ^ ((1 : ℝ) / 4) * Real.sqrt (evProb π (S ∩ U)) := by
      have h1 : evProb π (T ∩ (S ∩ U)) ≤ η ^ ((1 : ℝ) / 2) * evProb π (S ∩ U) := by
        rw [evProbCond_eq_div, div_le_iff₀ hSUpos] at hmarkov; exact hmarkov
      calc
        Real.sqrt (evProb π (T ∩ (S ∩ U)))
          ≤ Real.sqrt (η ^ ((1 : ℝ) / 2) * evProb π (S ∩ U)) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt (η ^ ((1 : ℝ) / 2)) * Real.sqrt (evProb π (S ∩ U)) :=
            Real.sqrt_mul hη_half_pos.le _
        _ = η ^ ((1 : ℝ) / 4) * Real.sqrt (evProb π (S ∩ U)) := by
            rw [← hη_quarter_sq, Real.sqrt_sq (Real.rpow_nonneg hη0.le _)]
    calc
      weightedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1) mid (T ∩ (S ∩ U))
        = Real.sqrt (evProb π (T ∩ (S ∩ U))) * maxUScore π f (T ∩ (S ∩ U)) := by
            rw [weightedAdvOn_eq_evProb_mul_expectedAdvOn]; unfold maxUScore
            rw [← mul_assoc, Real.mul_self_sqrt (evProb_nonneg ..)]
      _ ≤ (η ^ ((1 : ℝ) / 4) * Real.sqrt (evProb π (S ∩ U))) * maxUScore π f U := by
            refine mul_le_mul hsqrt_T hmaxT ?_ (mul_nonneg (Real.rpow_nonneg hη0.le _)
              (Real.sqrt_nonneg _))
            exact mul_nonneg (Real.sqrt_nonneg _) (expectedAdvOn_nonneg ..)
      _ = Real.sqrt (evProb π (S ∩ U)) * (η ^ ((1 : ℝ) / 4) * maxUScore π f U) := by ring
      _ ≤ Real.sqrt (evProb π (S ∩ U)) * ((1 / 2) * maxUScore π f (S ∩ U)) :=
            mul_le_mul_of_nonneg_left hη_small (Real.sqrt_nonneg _)
      _ = (1 / 2) * weightedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1) mid (S ∩ U) := by
            rw [weightedAdvOn_eq_evProb_mul_expectedAdvOn]
            unfold maxUScore
            change Real.sqrt (evProb π (S ∩ U)) * ((1 / 2) * (Real.sqrt (evProb π (S ∩ U)) *
                expectedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1) mid (S ∩ U))) = _
            have hsq := Real.mul_self_sqrt (evProb_nonneg π (S ∩ U))
            calc
              _ = (1 / 2) * ((Real.sqrt (evProb π (S ∩ U)) * Real.sqrt (evProb π (S ∩ U))) *
                    expectedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1) mid (S ∩ U)) := by ring
              _ = _ := by rw [hsq]
  have hcomp_sum :
      (∑ t : X × (Fin k → Y) × Transcript r Msg,
        if t ∉ TMid then
          probEqOn π (S ∩ U) mid t *
            advOn π (fun p => xorFun f (k + 1) p.1 p.2.1) mid (S ∩ U) t
        else 0) ≤
      η ^ ((1 : ℝ) / 2) *
        weightedAdvOn π (fun p => xorFun f k (initVec p.1) (initVec p.2.1)) mid (S ∩ U) := by
    rw [weightedAdvOn_eq_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    by_cases ht : t ∈ TMid
    · rw [ite_eq_right (not_not.mpr ht)]
      exact mul_nonneg hη_half_pos.le (mul_nonneg (probEqOn_nonneg ..) (advOn_nonneg ..))
    · rw [ite_eq_left ht]
      by_cases h0 : probEqOn π (S ∩ U) mid t = 0
      · simp [h0]
      · have hpos : 0 < probEqOn π (S ∩ U) mid t :=
          lt_of_le_of_ne (probEqOn_nonneg ..) (Ne.symm h0)
        rcases t with ⟨xk, ylt, m⟩
        rw [advOn_xor_product π μ f (S ∩ U) hSUrect hSUpos xk ylt m hpos]
        have hlt : advOn π (fun p => f (lastCoord p.1) (lastCoord p.2.1)) mid (S ∩ U)
            (xk, ylt, m) ≤ η ^ ((1 : ℝ) / 2) := (not_le.mp ht).le
        calc
          probEqOn π (S ∩ U) mid (xk, ylt, m) *
              (advOn π (fun p => xorFun f k (initVec p.1) (initVec p.2.1))
                  mid (S ∩ U) (xk, ylt, m) *
               advOn π (fun p => f (lastCoord p.1) (lastCoord p.2.1)) mid (S ∩ U) (xk, ylt, m))
            ≤ probEqOn π (S ∩ U) mid (xk, ylt, m) *
                (advOn π (fun p => xorFun f k (initVec p.1) (initVec p.2.1)) mid (S ∩ U)
                  (xk, ylt, m) * η ^ ((1 : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hlt (advOn_nonneg ..)) hpos.le
          _ = η ^ ((1 : ℝ) / 2) * (probEqOn π (S ∩ U) mid (xk, ylt, m) *
                advOn π (fun p => xorFun f k (initVec p.1) (initVec p.2.1)) mid (S ∩ U)
                  (xk, ylt, m)) := by ring
  have hsplit :
      weightedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1) mid (S ∩ U) =
        (∑ t : X × (Fin k → Y) × Transcript r Msg,
          if t ∈ TMid then probEqOn π (S ∩ U) mid t *
            advOn π (fun p => xorFun f (k + 1) p.1 p.2.1) mid (S ∩ U) t else 0) +
        (∑ t : X × (Fin k → Y) × Transcript r Msg,
          if t ∉ TMid then probEqOn π (S ∩ U) mid t *
            advOn π (fun p => xorFun f (k + 1) p.1 p.2.1) mid (S ∩ U) t else 0) := by
    rw [← Finset.sum_add_distrib, weightedAdvOn_eq_sum]
    exact Finset.sum_congr rfl fun t _ => by by_cases ht : t ∈ TMid <;> simp [ht]
  have hhalf_w :
      (1 / 2) * weightedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1) mid (S ∩ U) ≤
        η ^ ((1 : ℝ) / 2) *
          weightedAdvOn π (fun p => xorFun f k (initVec p.1) (initVec p.2.1)) mid (S ∩ U) := by
    linarith
  rw [weightedAdvOn_eq_evProb_mul_expectedAdvOn,
    weightedAdvOn_eq_evProb_mul_expectedAdvOn] at hhalf_w
  have hhalf_e :
      (1 / 2) * expectedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1) mid (S ∩ U) ≤
        η ^ ((1 : ℝ) / 2) *
          expectedAdvOn π (fun p => xorFun f k (initVec p.1) (initVec p.2.1)) mid (S ∩ U) := by
    refine le_of_mul_le_mul_left ?_ hSUpos
    linarith
  rw [Real.rpow_neg hη0.le]
  calc
    (1 / 2) * (η ^ ((1 : ℝ) / 2))⁻¹ *
        expectedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1) mid (S ∩ U)
      = (η ^ ((1 : ℝ) / 2))⁻¹ *
          ((1 / 2) * expectedAdvOn π (fun p => xorFun f (k + 1) p.1 p.2.1) mid (S ∩ U)) := by ring
    _ ≤ (η ^ ((1 : ℝ) / 2))⁻¹ * (η ^ ((1 : ℝ) / 2) *
          expectedAdvOn π (fun p => xorFun f k (initVec p.1) (initVec p.2.1)) mid (S ∩ U)) :=
        mul_le_mul_of_nonneg_left hhalf_e (inv_nonneg.mpr hη_half_pos.le)
    _ = expectedAdvOn π (fun p => xorFun f k (initVec p.1) (initVec p.2.1)) mid (S ∩ U) :=
        inv_mul_cancel_left₀ hη_half_pos.ne' _

end CostDecsAdv

end Papers.arxiv_2208_11152
