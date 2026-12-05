module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian Wang, He Chen, "Age of Information in
   Reservation Multi-Access Networks with Stochastic Arrivals", arXiv:2206.00874 (v1),
   https://arxiv.org/abs/2206.00874. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2206_00874.FrameModel

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# FSA-RD Conditional Service Time Expectations and Independence

This module formalizes Eqs. (9) and (10) of Wang and Chen (arXiv:2206.00874v1), proving under
standard Lean axioms the conditional expectations of generation age `l_u`, transmission offset
`α_u`, and total service time `S_u = l_u + α_u` given successful transmission, together with the
conditional independence of `l_u` and `α_u` given successful transmission.
-/

public section

namespace Papers.arxiv_2206_00874

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

/-! ### Conditional Independence and Service Time Expectations (Eqs. (9) and (10)) -/

private lemma frameMeasure_split_arr_rest (N M V : ℕ) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (u : Fin N)
    (P : (Fin M → Bool) → Prop) [DecidablePred P] (hP : ∀ f, P f → hasPacketArr f = true)
    (Q : FrameOutcome N M V → Prop)
    (hQ : ∀ (a₁ a₂ : Fin N → Fin M → Bool) (b : Fin N → Bool) (c : Fin N → Fin V),
      hasPacketArr (a₁ u) = true → hasPacketArr (a₂ u) = true →
      (∀ i, i ≠ u → a₁ i = a₂ i) → (Q (a₁, b, c) ↔ Q (a₂, b, c))) :
    (frameMeasure N M V hV ρ hρ0 hρ1 γ hγ0 hγ1).real
        {ω | P (ω.1 u) ∧ Q ω} * packetAvailProb M ρ =
      (∑ f : Fin M → Bool, if P f then userArrWeight ρ f else 0) *
      (frameMeasure N M V hV ρ hρ0 hρ1 γ hγ0 hγ1).real
        {ω | hasPacket ω u = true ∧ Q ω} := by
  classical
  let splitArr :
      (Fin N → Fin M → Bool) ≃ (Fin M → Bool) × ({i : Fin N // i ≠ u} → Fin M → Bool) :=
    { toFun := fun a ↦ (a u, fun i ↦ a i.1)
      invFun := fun p i ↦ if h : i = u then p.1 else p.2 ⟨i, h⟩
      left_inv := fun a ↦ funext fun i ↦ by by_cases h : i = u <;> simp [h]
      right_inv := fun ⟨f, g⟩ ↦ by ext i <;> [simp; simp [i.2]] }
  have harr_split : ∀ (f : Fin M → Bool) (g : {i : Fin N // i ≠ u} → Fin M → Bool),
      arrWeight ρ (splitArr.symm (f, g)) =
        userArrWeight ρ f * ∏ i : {i : Fin N // i ≠ u}, userArrWeight ρ (g i) := by
    intro f g
    rw [arrWeight_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u)]
    congr 1
    · simp [splitArr]
    · rw [← Finset.prod_coe_sort (Finset.univ.erase u)]
      refine (Fintype.prod_equiv
        (Equiv.subtypeEquivRight fun i ↦ by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]) _ _ fun i ↦ ?_).symm
      simp [splitArr, i.2]
  by_cases hex : ∃ f₀ : Fin M → Bool, hasPacketArr f₀ = true
  · rcases hex with ⟨f₀, hf₀⟩
    let R : ℝ := ∑ g : {i : Fin N // i ≠ u} → Fin M → Bool,
      ∑ b : Fin N → Bool, ∑ c : Fin N → Fin V,
        if Q (splitArr.symm (f₀, g), b, c) then
          (∏ i : {i : Fin N // i ≠ u}, userArrWeight ρ (g i)) * coinWeight γ b * ((V : ℝ)⁻¹) ^ N
        else 0
    have hfac : ∀ (P' : (Fin M → Bool) → Prop) [DecidablePred P'],
        (∀ f, P' f → hasPacketArr f = true) →
        (frameMeasure N M V hV ρ hρ0 hρ1 γ hγ0 hγ1).real {ω | P' (ω.1 u) ∧ Q ω} =
          (∑ f : Fin M → Bool, if P' f then userArrWeight ρ f else 0) * R := by
      intro P' _ hP'
      rw [frameMeasure_real_eq_triple_sum, ← Equiv.sum_comp splitArr.symm]
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      by_cases hf : P' f
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hf h, Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
        have hQeq : Q (splitArr.symm (f, g), b, c) ↔ Q (splitArr.symm (f₀, g), b, c) :=
          hQ _ _ b c (by simpa [splitArr] using hP' f hf) (by simpa [splitArr] using hf₀)
            (fun i hi ↦ by simp [splitArr, hi])
        have hfst : splitArr.symm (f, g) u = f := by simp [splitArr]
        simp only [Set.indicator, Set.mem_ofPred_eq, hfst, hf, true_and, hQeq, harr_split]
        split_ifs <;> ring
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hf, zero_mul]
        refine Finset.sum_eq_zero fun g _ ↦ Finset.sum_eq_zero fun b _ ↦
          Finset.sum_eq_zero fun c _ ↦ ?_
        have hfst : splitArr.symm (f, g) u = f := by simp [splitArr]
        simp [Set.indicator, hfst, hf]
    have hpkt : {ω : FrameOutcome N M V | hasPacket ω u = true ∧ Q ω} =
        {ω | hasPacketArr (ω.1 u) = true ∧ Q ω} := by
      ext ω; simp only [Set.mem_ofPred_eq, hasPacket_eq_hasPacketArr]
    rw [hfac P hP, hpkt, hfac (fun f ↦ hasPacketArr f = true) (fun _ h ↦ h), sum_hasPacketArr]
    ring
  · have hPempty : ∀ f, ¬ P f := fun f hf ↦ hex ⟨f, hP f hf⟩
    have h0 : (frameMeasure N M V hV ρ hρ0 hρ1 γ hγ0 hγ1).real {ω | P (ω.1 u) ∧ Q ω} = 0 := by
      rw [frameMeasure_real_eq_triple_sum]; simp [Set.indicator, hPempty]
    have hsum0 : (∑ f : Fin M → Bool, if P f then userArrWeight ρ f else 0) = 0 :=
      Finset.sum_eq_zero fun f _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hPempty f)
    rw [h0, hsum0, zero_mul, zero_mul]

private lemma reserves_singletonMiniSlots_congr {N M V : ℕ} (u : Fin N)
    (a₁ a₂ : Fin N → Fin M → Bool) (b : Fin N → Bool) (c : Fin N → Fin V)
    (h1 : hasPacketArr (a₁ u) = true) (h2 : hasPacketArr (a₂ u) = true)
    (hoth : ∀ i, i ≠ u → a₁ i = a₂ i) :
    (∀ i : Fin N, reserves (a₁, b, c) i = reserves (a₂, b, c) i) ∧
    singletonMiniSlots (a₁, b, c) = singletonMiniSlots (a₂, b, c) := by
  have hres : ∀ i : Fin N, reserves (a₁, b, c) i = reserves (a₂, b, c) i := by
    intro i
    by_cases hi : i = u
    · subst hi
      have hp1 : hasPacket (a₁, b, c) i = true := by
        rw [hasPacket_eq_hasPacketArr]; exact h1
      have hp2 : hasPacket (a₂, b, c) i = true := by
        rw [hasPacket_eq_hasPacketArr]; exact h2
      simp [reserves_def, hp1, hp2]
    · simp [reserves_def, hasPacket_def, hoth i hi]
  exact ⟨hres, by ext v; simp [singletonMiniSlots_def, hres]⟩

private lemma geom_weighted_sum (M : ℕ) (ρ : ℝ) :
    ρ * ∑ l ∈ Finset.Icc 1 M, (1 - ρ) ^ (l - 1) * (l : ℝ) =
      (∑ k ∈ Finset.range M, (1 - ρ) ^ k) - (M : ℝ) * (1 - ρ) ^ M := by
  have hreindex : ∀ m : ℕ,
      ∑ l ∈ Finset.Icc 1 m, (1 - ρ) ^ (l - 1) * (l : ℝ) =
      ∑ k ∈ Finset.range m, (1 - ρ) ^ k * ((k : ℝ) + 1) := by
    intro m
    refine Finset.sum_bij (fun l _ ↦ l - 1)
      (fun l hl ↦ by rw [Finset.mem_Icc] at hl; rw [Finset.mem_range]; omega)
      (fun l₁ hl₁ l₂ hl₂ h ↦ by rw [Finset.mem_Icc] at hl₁ hl₂; omega)
      (fun k hk ↦ by rw [Finset.mem_range] at hk; exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega,
        by omega⟩, by omega⟩)
      (fun l hl ↦ by
        rw [Finset.mem_Icc] at hl
        have : ((l - 1 : ℕ) : ℝ) + 1 = (l : ℝ) := by exact_mod_cast (by omega : l - 1 + 1 = l)
        rw [this])
  rw [hreindex]
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih]
    push_cast; ring

private lemma sum_expected_genAge_formula (M : ℕ) (hM : 1 ≤ M) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    (∑ l ∈ Finset.Icc 1 M, ρ * (1 - ρ) ^ (l - 1) * (l : ℝ)) / packetAvailProb M ρ =
      1 / ρ - (M : ℝ) * (1 - ρ) ^ M / (1 - (1 - ρ) ^ M) := by
  have hp_ne : 1 - (1 - ρ) ^ M ≠ 0 := by
    rw [← packetAvailProb_def]; exact (packetAvailProb_pos hM hρ0 hρ1).ne'
  have hρ_ne : ρ ≠ 0 := hρ0.ne'
  have hgeom : ρ * ∑ k ∈ Finset.range M, (1 - ρ) ^ k = 1 - (1 - ρ) ^ M := by
    have h := geom_sum_mul_neg (1 - ρ) M; linarith
  have hsum :
      ρ * (∑ l ∈ Finset.Icc 1 M, ρ * (1 - ρ) ^ (l - 1) * (l : ℝ)) =
      (1 - (1 - ρ) ^ M) - ρ * (M : ℝ) * (1 - ρ) ^ M := by
    have hpull : ∑ l ∈ Finset.Icc 1 M, ρ * (1 - ρ) ^ (l - 1) * (l : ℝ) =
        ρ * ∑ l ∈ Finset.Icc 1 M, (1 - ρ) ^ (l - 1) * (l : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hpull, geom_weighted_sum, mul_sub, hgeom]; ring
  rw [packetAvailProb_def]; field_simp; linarith

private lemma mem_of_cond_real_singleton_ne_zero {Ω : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (μ : Measure Ω) (s : Set Ω) {ω : Ω}
    (hm : (μ[|s]).real {ω} ≠ 0) : ω ∈ s := by
  rw [cond_measureReal_apply] at hm
  by_contra hnot
  have hempty : s ∩ {ω} = ∅ := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
      iff_false, not_and]; rintro hx rfl; exact hnot hx
  simp [hempty] at hm

private lemma integral_natCast_eq_sum_Icc {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (X : Ω → ℕ) (a b : ℕ) (hsupp : ∀ ω, μ.real {ω} ≠ 0 → X ω ∈ Finset.Icc a b) :
    ∫ ω, (X ω : ℝ) ∂μ = ∑ k ∈ Finset.Icc a b, μ.real {ω | X ω = k} * (k : ℝ) := by
  classical
  have := Fintype.ofFinite Ω
  rw [integral_fintype (Integrable.of_finite)]
  have hfib :
      ∑ ω : Ω, μ.real {ω} • (X ω : ℝ) =
      ∑ k ∈ Finset.Icc a b, ∑ ω : Ω, if X ω = k then μ.real {ω} * (k : ℝ) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hm : μ.real {ω} = 0
    · simp [hm]
    · rw [Finset.sum_eq_single (X ω)]
      · simp
      · intro k _ hne; simp [Ne.symm hne]
      · intro hnot; exact absurd (hsupp ω hm) hnot
  rw [hfib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [measureReal_eq_sum_ind, Finset.sum_mul]
  exact Finset.sum_congr rfl fun ω _ ↦ by
    by_cases h : X ω = k <;> simp [Set.indicator, h]

/-- Eq. (9) (conditioned on packet availability): expected generation age of user `u`'s
transmitted packet given `hasPacket ω u = true`. -/
theorem expected_generationAge_cond_hasPacket (N M V : ℕ) (hM : 1 ≤ M) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (u : Fin N) :
    ∫ ω, (generationAge ω u : ℝ)
        ∂((frameMeasure N M V hV ρ hρ0.le hρ1 γ hγ0 hγ1)[| {ω | hasPacket ω u = true}]) =
      1 / ρ - (M : ℝ) * (1 - ρ) ^ M / (1 - (1 - ρ) ^ M) := by
  let μ := frameMeasure N M V hV ρ hρ0.le hρ1 γ hγ0 hγ1
  let s : Set (FrameOutcome N M V) := {ω | hasPacket ω u = true}
  rw [integral_natCast_eq_sum_Icc (μ[|s]) (fun ω ↦ generationAge ω u) 1 M
    (fun _ hm ↦ Finset.mem_Icc.mpr (generationAge_mem_Icc
      (mem_of_cond_real_singleton_ne_zero μ s hm)))]
  have hterm : ∀ l ∈ Finset.Icc 1 M,
      (μ[|s]).real {ω | generationAge ω u = l} * (l : ℝ) =
      (ρ * (1 - ρ) ^ (l - 1) * (l : ℝ)) / packetAvailProb M ρ := by
    intro l hl
    rw [cond_measureReal_apply]
    change μ.real {ω | hasPacket ω u = true ∧ generationAge ω u = l} /
      μ.real {ω | hasPacket ω u = true} * (l : ℝ) = _
    rw [prob_generationAge N M V hV ρ hρ0.le hρ1 γ hγ0 hγ1 u hl,
      prob_hasPacket N M V hV ρ hρ0.le hρ1 γ hγ0 hγ1 u]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  exact sum_expected_genAge_formula M hM ρ hρ0 hρ1

/-- Eq. (9) (conditioned on successful transmission): expected generation age of user `u`'s
successfully received packet equals `1 / ρ - M (1 - ρ)^M / (1 - (1 - ρ)^M)`. -/
theorem expected_generationAge_cond_succeeds (N M V : ℕ) (hM : 2 ≤ M) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hps : 0 < successProbFormula N M V ρ γ) (u : Fin N) :
    ∫ ω, (generationAge ω u : ℝ)
        ∂((frameMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1)[| {ω | succeeds ω u = true}]) =
      1 / ρ - (M : ℝ) * (1 - ρ) ^ M / (1 - (1 - ρ) ^ M) := by
  let μ := frameMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1
  let s : Set (FrameOutcome N M V) := {ω | succeeds ω u = true}
  have hp_pos : 0 < packetAvailProb M ρ := packetAvailProb_pos (by omega) hρ0 hρ1
  have hμs_pos : 0 < μ.real s := by
    change 0 < μ.real {ω | succeeds ω u = true}; rw [prob_succeeds]; positivity
  rw [integral_natCast_eq_sum_Icc (μ[|s]) (fun ω ↦ generationAge ω u) 1 M
    (fun _ hm ↦ Finset.mem_Icc.mpr (generationAge_mem_Icc
      (reserves_implies_hasPacket (succeeds_implies_reserves
        (mem_of_cond_real_singleton_ne_zero μ s hm)))))]
  have hterm : ∀ l ∈ Finset.Icc 1 M,
      (μ[|s]).real {ω | generationAge ω u = l} * (l : ℝ) =
      (ρ * (1 - ρ) ^ (l - 1) * (l : ℝ)) / packetAvailProb M ρ := by
    intro l hl
    rw [cond_measureReal_apply]
    have hsplit := frameMeasure_split_arr_rest N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1 u
      (fun f ↦ hasPacketArr f = true ∧ genAgeArr f = l) (fun _ h ↦ h.1)
      (fun ω ↦ succeeds ω u = true)
      (fun a₁ a₂ b c h1 h2 hoth ↦ by
        rcases reserves_singletonMiniSlots_congr u a₁ a₂ b c h1 h2 hoth with ⟨hr, hs⟩
        simp only [succeeds_def, miniSlotRank_def, hr, hs])
    have hset1 : {ω : FrameOutcome N M V | (hasPacketArr (ω.1 u) = true ∧ genAgeArr (ω.1 u) = l) ∧
        succeeds ω u = true} = s ∩ {ω | generationAge ω u = l} := by
      ext ω
      simp only [s, Set.mem_inter_iff, Set.mem_ofPred_eq, generationAge_eq_genAgeArr,
        ← hasPacket_eq_hasPacketArr]
      exact ⟨fun ⟨⟨_, hage⟩, hsucc⟩ ↦ ⟨hsucc, hage⟩, fun ⟨hsucc, hage⟩ ↦
        ⟨⟨reserves_implies_hasPacket (succeeds_implies_reserves hsucc), hage⟩, hsucc⟩⟩
    have hset2 : {ω : FrameOutcome N M V | hasPacket ω u = true ∧ succeeds ω u = true} = s := by
      ext ω; exact ⟨fun h ↦ h.2, fun h ↦ ⟨reserves_implies_hasPacket (succeeds_implies_reserves h),
        h⟩⟩
    rw [hset1, hset2, sum_genAgeArr M ρ hl] at hsplit
    have hμs_ne : μ.real s ≠ 0 := hμs_pos.ne'
    have hp_ne : packetAvailProb M ρ ≠ 0 := hp_pos.ne'
    have hdiv : μ.real (s ∩ {ω | generationAge ω u = l}) / μ.real s =
        ρ * (1 - ρ) ^ (l - 1) / packetAvailProb M ρ := by
      rw [div_eq_iff hμs_ne, div_mul_eq_mul_div, eq_div_iff hp_ne]; exact hsplit
    rw [hdiv]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  exact sum_expected_genAge_formula M (by omega) ρ hρ0 hρ1

/-- Expected transmission offset `E[α | I_a^u = 1]` of a successfully received packet. -/
theorem expected_transmissionOffset_cond_succeeds (N M V : ℕ) (hM : 2 ≤ M) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hps : 0 < successProbFormula N M V ρ γ) (u : Fin N) :
    ∫ ω, (transmissionOffset ω u : ℝ)
        ∂((frameMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1)[| {ω | succeeds ω u = true}]) =
      (∑ α ∈ Finset.Icc 2 M, dataSlotProbFormula N M V ρ γ α * (α : ℝ)) /
        successProbFormula N M V ρ γ := by
  let μ := frameMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1
  let s : Set (FrameOutcome N M V) := {ω | succeeds ω u = true}
  have hp_ne : packetAvailProb M ρ ≠ 0 := (packetAvailProb_pos (by omega) hρ0 hρ1).ne'
  have hγ_ne : γ ≠ 0 := hγ0.ne'
  have hps_ne : successProbFormula N M V ρ γ ≠ 0 := hps.ne'
  rw [integral_natCast_eq_sum_Icc (μ[|s]) (fun ω ↦ transmissionOffset ω u) 2 M
    (fun _ hm ↦ Finset.mem_Icc.mpr (transmissionOffset_mem_Icc
      (mem_of_cond_real_singleton_ne_zero μ s hm)))]
  have hterm : ∀ α ∈ Finset.Icc 2 M,
      (μ[|s]).real {ω | transmissionOffset ω u = α} * (α : ℝ) =
      (dataSlotProbFormula N M V ρ γ α * (α : ℝ)) / successProbFormula N M V ρ γ := by
    intro α hα
    rw [cond_measureReal_apply]
    change μ.real {ω | succeeds ω u = true ∧ transmissionOffset ω u = α} /
      μ.real {ω | succeeds ω u = true} * (α : ℝ) = _
    rw [prob_succeeds_and_offset N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1 u hα,
      prob_succeeds N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1 u]
    field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]

/-- Eq. (10): Expected service time `E[S] = E[l] + E[α]` of a successfully received packet. -/
theorem expected_serviceTime_cond_succeeds (N M V : ℕ) (hM : 2 ≤ M) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hps : 0 < successProbFormula N M V ρ γ) (u : Fin N) :
    ∫ ω, (serviceTime ω u : ℝ)
        ∂((frameMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1)[| {ω | succeeds ω u = true}]) =
      1 / ρ - (M : ℝ) * (1 - ρ) ^ M / (1 - (1 - ρ) ^ M) +
        (∑ α ∈ Finset.Icc 2 M, dataSlotProbFormula N M V ρ γ α * (α : ℝ)) /
          successProbFormula N M V ρ γ := by
  have hadd : (fun ω : FrameOutcome N M V ↦ (serviceTime ω u : ℝ)) =
      (fun ω ↦ (generationAge ω u : ℝ) + (transmissionOffset ω u : ℝ)) := by
    funext ω; simp [serviceTime_def]
  rw [hadd, integral_add (Integrable.of_finite) (Integrable.of_finite),
    expected_generationAge_cond_succeeds N M V hM hV ρ hρ0 hρ1 γ hγ0 hγ1 hps u,
    expected_transmissionOffset_cond_succeeds N M V hM hV ρ hρ0 hρ1 γ hγ0 hγ1 hps u]

/-- Conditioned on successful transmission, the generation age `l_u` and transmission offset `α_u`
are independent random variables. -/
theorem indepFun_generationAge_transmissionOffset_cond_succeeds (N M V : ℕ) (hM : 2 ≤ M)
    (hV : 1 ≤ V) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hps : 0 < successProbFormula N M V ρ γ) (u : Fin N) :
    ProbabilityTheory.IndepFun (fun ω ↦ (generationAge ω u : ℝ))
      (fun ω ↦ (transmissionOffset ω u : ℝ))
      ((frameMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1)[| {ω | succeeds ω u = true}]) := by
  classical
  let μ := frameMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1
  let s : Set (FrameOutcome N M V) := {ω | succeeds ω u = true}
  have hp_pos : 0 < packetAvailProb M ρ := packetAvailProb_pos (by omega) hρ0 hρ1
  have hμs_pos : 0 < μ.real s := by
    change 0 < μ.real {ω | succeeds ω u = true}; rw [prob_succeeds]; positivity
  rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul]
  intro t₁ t₂ _ _
  have hreal_eq :
      (μ[|s]).real ((fun ω ↦ (generationAge ω u : ℝ)) ⁻¹' t₁ ∩
        (fun ω ↦ (transmissionOffset ω u : ℝ)) ⁻¹' t₂) =
      (μ[|s]).real ((fun ω ↦ (generationAge ω u : ℝ)) ⁻¹' t₁) *
      (μ[|s]).real ((fun ω ↦ (transmissionOffset ω u : ℝ)) ⁻¹' t₂) := by
    rw [cond_measureReal_apply, cond_measureReal_apply, cond_measureReal_apply]
    have h1 := frameMeasure_split_arr_rest N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1 u
      (fun f ↦ hasPacketArr f = true ∧ (genAgeArr f : ℝ) ∈ t₁) (fun _ h ↦ h.1)
      (fun ω ↦ succeeds ω u = true ∧ (transmissionOffset ω u : ℝ) ∈ t₂)
      (fun a₁ a₂ b c ha₁ ha₂ hoth ↦ by
        rcases reserves_singletonMiniSlots_congr u a₁ a₂ b c ha₁ ha₂ hoth with ⟨hr, hs⟩
        simp only [succeeds_def, transmissionOffset_def, miniSlotRank_def, hr, hs])
    have h2 := frameMeasure_split_arr_rest N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1 u
      (fun f ↦ hasPacketArr f = true ∧ (genAgeArr f : ℝ) ∈ t₁) (fun _ h ↦ h.1)
      (fun ω ↦ succeeds ω u = true)
      (fun a₁ a₂ b c ha₁ ha₂ hoth ↦ by
        rcases reserves_singletonMiniSlots_congr u a₁ a₂ b c ha₁ ha₂ hoth with ⟨hr, hs⟩
        simp only [succeeds_def, miniSlotRank_def, hr, hs])
    have hs1 : {ω : FrameOutcome N M V |
        (hasPacketArr (ω.1 u) = true ∧ (genAgeArr (ω.1 u) : ℝ) ∈ t₁) ∧
        succeeds ω u = true ∧ (transmissionOffset ω u : ℝ) ∈ t₂} =
        s ∩ ((fun ω ↦ (generationAge ω u : ℝ)) ⁻¹' t₁ ∩
          (fun ω ↦ (transmissionOffset ω u : ℝ)) ⁻¹' t₂) := by
      ext ω
      simp only [s, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
        generationAge_eq_genAgeArr, ← hasPacket_eq_hasPacketArr]
      exact ⟨fun ⟨⟨_, h₁⟩, hsucc, h₂⟩ ↦ ⟨hsucc, h₁, h₂⟩, fun ⟨hsucc, h₁, h₂⟩ ↦
        ⟨⟨reserves_implies_hasPacket (succeeds_implies_reserves hsucc), h₁⟩, hsucc, h₂⟩⟩
    have hs2 : {ω : FrameOutcome N M V |
        hasPacket ω u = true ∧ succeeds ω u = true ∧ (transmissionOffset ω u : ℝ) ∈ t₂} =
        s ∩ (fun ω ↦ (transmissionOffset ω u : ℝ)) ⁻¹' t₂ := by
      ext ω; exact ⟨fun ⟨_, hsucc, h₂⟩ ↦ ⟨hsucc, h₂⟩, fun ⟨hsucc, h₂⟩ ↦
        ⟨reserves_implies_hasPacket (succeeds_implies_reserves hsucc), hsucc, h₂⟩⟩
    have hs3 : {ω : FrameOutcome N M V |
        (hasPacketArr (ω.1 u) = true ∧ (genAgeArr (ω.1 u) : ℝ) ∈ t₁) ∧ succeeds ω u = true} =
        s ∩ (fun ω ↦ (generationAge ω u : ℝ)) ⁻¹' t₁ := by
      ext ω
      simp only [s, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
        generationAge_eq_genAgeArr, ← hasPacket_eq_hasPacketArr]
      exact ⟨fun ⟨⟨_, h₁⟩, hsucc⟩ ↦ ⟨hsucc, h₁⟩, fun ⟨hsucc, h₁⟩ ↦
        ⟨⟨reserves_implies_hasPacket (succeeds_implies_reserves hsucc), h₁⟩, hsucc⟩⟩
    have hs4 : {ω : FrameOutcome N M V | hasPacket ω u = true ∧ succeeds ω u = true} = s := by
      ext ω; exact ⟨fun h ↦ h.2, fun h ↦ ⟨reserves_implies_hasPacket (succeeds_implies_reserves h),
        h⟩⟩
    rw [hs1, hs2] at h1; rw [hs3, hs4] at h2
    have hμs_ne : μ.real s ≠ 0 := hμs_pos.ne'
    have hp_ne : packetAvailProb M ρ ≠ 0 := hp_pos.ne'
    set W : ℝ := ∑ f : Fin M → Bool,
      if hasPacketArr f = true ∧ (genAgeArr f : ℝ) ∈ t₁ then userArrWeight ρ f else 0
    have hA : μ.real (s ∩ ((fun ω ↦ (generationAge ω u : ℝ)) ⁻¹' t₁ ∩
        (fun ω ↦ (transmissionOffset ω u : ℝ)) ⁻¹' t₂)) =
        W * μ.real (s ∩ (fun ω ↦ (transmissionOffset ω u : ℝ)) ⁻¹' t₂) / packetAvailProb M ρ := by
      rw [eq_div_iff hp_ne]; exact h1
    have hB : μ.real (s ∩ (fun ω ↦ (generationAge ω u : ℝ)) ⁻¹' t₁) =
        W * μ.real s / packetAvailProb M ρ := by
      rw [eq_div_iff hp_ne]; exact h2
    rw [hA, hB]; field_simp
  have hof : ∀ A : Set (FrameOutcome N M V), ENNReal.ofReal ((μ[|s]).real A) = (μ[|s]) A :=
    fun A ↦ by rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ A)]
  rw [← hof, hreal_eq, ENNReal.ofReal_mul measureReal_nonneg, hof, hof]

end Papers.arxiv_2206_00874
