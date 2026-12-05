module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Lenzen, Julian Loss, "Optimal
   Clock Synchronization with Signatures", arXiv:2203.02553, https://arxiv.org/abs/2203.02553.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2203_02553.ApproximateAgreement
public import Papers.arxiv_2203_02553.TimedCrusaderBroadcast

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Crusader Pulse Synchronization (`CPS`)

This module formalizes Section 3.2 (`fig:cps`, `lemma:apa_sim`, `cor:pulses`, `lemma:induction`,
`thm:sync`) and Section 1 (`cor:sync`) of Lenzen and Loss, *Optimal Clock Synchronization with
Signatures* (`arXiv:2203.02553`).

Key highlights:
- `lemma_apa_sim` (`main.tex:411-445`): Perturbed approximate agreement on pulse differences.
- `cor_pulses` (`main.tex:447-448`): Causal wait-time feasibility for Algorithm `CPS`.
- `lemma_induction` (`main.tex:450-458`): Inductive step on minimum period and skew.
- `counterexample_thm_sync_literal`: Compiling witness showing that the literal closed forms for
  `T` and `S` in `thm:sync` (`main.tex:463`, `467`) violate wait-time feasibility at `ϑ = 1.11`,
  `d = 1`, `u = 0` due to dropped polynomial coefficients when solving for `S` and `T`.
- `thm_sync_via_induction`: Repaired closed form via `lemma:induction` and `sharpDelta`.
- `thm_sync`: Sharp real-time cancellation theorem for the exact Algorithm `CPS`, valid whenever
  `5/2 - ϑ - ϑ^2 > 0` (covering all `1 < ϑ ≤ 1.11`, up to `ϑ < (√11 - 1) / 2 ≈ 1.1583`).
- `cor_sync` (`main.tex:197-198`): Full asymptotic `Θ`-bounds for all `1 < ϑ ≤ 1.11` with
  explicit universal constants.
-/

public section

namespace Papers.arxiv_2203_02553

/-! ### Perturbed Approximate Agreement (`lemma:apa_sim`, `main.tex:411-445`) -/

section ApaSim

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- Generalized perturbed approximate agreement on direct values `R : P → P → Option ℝ` with
separate honest error `δ_h` and faulty consistency error `δ_f`:
1. Sharp validity: `honestMin p ≤ M_v ≤ honestMax p + δ_h` for all `v ∈ H`.
2. Contraction: `spread M ≤ spread p / 2 + max δ_h δ_f`. -/
theorem perturbed_apa_bounds {H : Finset P} {hH : H.Nonempty}
    (hF : (Finset.univ \ H).card ≤ halfFaultBound (Fintype.card P))
    (p : P → ℝ) (δ_h δ_f : ℝ)
    (R : P → P → Option ℝ)
    (hhon : ∀ v ∈ H, ∀ w ∈ H, ∃ a : ℝ, R v w = some a ∧ p w ≤ a ∧ a ≤ p w + δ_h)
    (hfault : ∀ v ∈ H, ∀ w ∈ H, ∀ x : P, ∀ a b : ℝ,
      R v x = some a → R w x = some b → |a - b| ≤ δ_f) :
    let f := halfFaultBound (Fintype.card P)
    (∀ v ∈ H, honestMin H hH p ≤ apaMidpoint f (R v) ∧
      apaMidpoint f (R v) ≤ honestMax H hH p + δ_h) ∧
    spread H hH (fun v ↦ apaMidpoint f (R v)) ≤ spread H hH p / 2 + max δ_h δ_f := by
  classical
  set f := halfFaultBound (Fintype.card P)
  set δ := max δ_h δ_f
  have hn : 0 < Fintype.card P := Fintype.card_pos_iff.mpr ⟨hH.choose⟩
  have h2f : 2 * f < Fintype.card P := two_mul_halfFaultBound_lt hn
  have hH_card : Fintype.card P - f ≤ H.card := by
    have hdisj : (Finset.univ \ H).card + H.card = Fintype.card P := by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ H), Finset.card_univ]
    omega
  have hbot : ∀ v ∈ H, apaBotCount (R v) ≤ f := fun v hv ↦
    apaBotCount_le_of_honest hF fun w hw ↦ by
      obtain ⟨a, ha, _⟩ := hhon v hv w hw
      rw [ha]; rfl
  -- Part 1: Sharp validity using only δ_h
  have hval : ∀ v ∈ H, honestMin H hH p ≤ apaMidpoint f (R v) ∧
      apaMidpoint f (R v) ≤ honestMax H hH p + δ_h := by
    intro v hv
    have hcnt := countP_apaNonBotList_ge (H := H) (vals := R v)
      (lo := honestMin H hH p) (hi := honestMax H hH p + δ_h) fun w hw ↦ by
        obtain ⟨a, ha, hlo, hhi⟩ := hhon v hv w hw
        exact ⟨a, ⟨(honestMin_le H hH p hw).trans hlo,
          hhi.trans (by linarith [le_honestMax H hH p hw])⟩, ha⟩
    have hmem := apaMidpoint_mem_Icc h2f (hbot v hv) (hH_card.trans hcnt)
    exact ⟨hmem.1, hmem.2⟩
  -- Part 2: Build the exact baseline vector q : P → ℝ
  let q : P → ℝ := fun x ↦
    if x ∈ H then p x
    else if hne : (H.filter (fun u ↦ (R u x).isSome)).Nonempty then
      (H.filter (fun u ↦ (R u x).isSome)).inf' hne (fun u ↦ (R u x).getD 0)
    else 0
  let R₀ : P → P → Option ℝ := fun v x ↦
    if (R v x).isSome then some (q x) else none
  let R₁ : P → P → Option ℝ := fun v x ↦
    if (R v x).isSome then some (q x + δ) else none
  have hcb₀ : ∀ x : P, IsCrusaderBroadcastOutput H x (q x) (fun v ↦ R₀ v x) := by
    intro x
    constructor
    · intro hx w hw
      obtain ⟨a, ha, _⟩ := hhon w hw x hx
      simp only [R₀, ha, Option.isSome_some, ↓reduceIte]
    · intro u _ b hub w _
      simp only [R₀] at hub ⊢
      split_ifs at hub with hu_some
      · have hbq : q x = b := Option.some.inj hub
        split_ifs
        · exact Or.inr (congrArg some hbq)
        · exact Or.inl rfl
  have hsupp₀ : ∀ v x, R₀ v x = none ↔ R v x = none := fun v x ↦ by
    cases h : R v x <;> simp only [R₀, h, Option.isSome_none, Option.isSome_some,
      Bool.false_eq_true, ↓reduceIte, reduceCtorEq]
  have hsupp₁ : ∀ v x, R v x = none ↔ R₁ v x = none := fun v x ↦ by
    cases h : R v x <;> simp only [R₁, h, Option.isSome_none, Option.isSome_some,
      Bool.false_eq_true, ↓reduceIte, reduceCtorEq]
  have hbot₀ : ∀ v ∈ H, apaBotCount (R₀ v) ≤ f := fun v hv ↦ by
    rw [apaBotCount_eq_of_none_iff (hsupp₀ v)]
    exact hbot v hv
  have hsand : ∀ v ∈ H, ∀ x : P, ∀ a : ℝ, R v x = some a →
      q x ≤ a ∧ a ≤ q x + δ := by
    intro v hv x a ha
    by_cases hxH : x ∈ H
    · obtain ⟨a', ha', hlo, hhi⟩ := hhon v hv x hxH
      rw [ha] at ha'; have hae := Option.some.inj ha'; subst hae
      simp only [q, hxH, ↓reduceIte]
      exact ⟨hlo, hhi.trans (by linarith [le_max_left δ_h δ_f])⟩
    · have hv_mem : v ∈ H.filter (fun u ↦ (R u x).isSome) := by
        simp only [Finset.mem_filter, hv, ha, Option.isSome_some, and_self]
      have hne : (H.filter (fun u ↦ (R u x).isSome)).Nonempty := ⟨v, hv_mem⟩
      have hq_eq : q x = (H.filter (fun u ↦ (R u x).isSome)).inf' hne (fun u ↦ (R u x).getD 0) := by
        simp only [q, hxH, ↓reduceIte, hne, ↓reduceDIte]
      rw [hq_eq]
      constructor
      · have hle := Finset.inf'_le (fun u ↦ (R u x).getD 0) hv_mem
        simpa only [ha, Option.getD_some] using hle
      · obtain ⟨u, hu_mem, hu_eq⟩ := Finset.exists_mem_eq_inf' hne (fun u ↦ (R u x).getD 0)
        simp only [Finset.mem_filter] at hu_mem
        obtain ⟨b, hb_eq⟩ := Option.isSome_iff_exists.mp hu_mem.2
        have hdiff := (abs_sub_le_iff.mp (hfault v hv u hu_mem.1 x a b ha hb_eq)).1
        rw [hu_eq, hb_eq, Option.getD_some]
        linarith [le_max_right δ_h δ_f]
  have hq_spread : spread H hH q = spread H hH p := by
    have hq_hon : ∀ v ∈ H, q v = p v := fun v hv ↦ by simp only [q, hv, ↓reduceIte]
    apply le_antisymm
    · rw [spread_le_iff]; intro v hv w hw
      rw [hq_hon v hv, hq_hon w hw]; exact sub_le_spread H hH p hv hw
    · rw [spread_le_iff]; intro v hv w hw
      rw [← hq_hon v hv, ← hq_hon w hw]; exact sub_le_spread H hH q hv hw
  have hapa := (thm_apa_of_crusader (hH := hH) hF q R₀ hcb₀ (spread H hH p)).consistency
    (le_of_eq hq_spread)
  have hmid_sand : ∀ v ∈ H,
      apaMidpoint f (R₀ v) ≤ apaMidpoint f (R v) ∧
      apaMidpoint f (R v) ≤ apaMidpoint f (R₀ v) + δ := by
    intro v hv
    constructor
    · apply apaMidpoint_mono_of_same_support h2f (hbot₀ v hv) (hsupp₀ v)
      intro x a b ha hb
      simp only [R₀, hb, Option.isSome_some, ↓reduceIte, Option.some.injEq] at ha
      rw [← ha]
      exact (hsand v hv x b hb).1
    · have hR1_eq : R₁ v = fun x ↦ (R₀ v x).map (· + δ) := by
        funext x
        cases h : R v x <;> simp only [R₀, R₁, h, Option.isSome_none, Option.isSome_some,
          Bool.false_eq_true, ↓reduceIte, Option.map_none, Option.map_some]
      have hle1 : apaMidpoint f (R v) ≤ apaMidpoint f (R₁ v) := by
        apply apaMidpoint_mono_of_same_support h2f (hbot v hv) (hsupp₁ v)
        intro x a b ha hb
        simp only [R₁, ha, Option.isSome_some, ↓reduceIte, Option.some.injEq] at hb
        rw [← hb]
        exact (hsand v hv x a ha).2
      rw [hR1_eq, apaMidpoint_map_add h2f (hbot₀ v hv) δ] at hle1
      exact hle1
  refine ⟨hval, ?_⟩
  rw [spread_le_iff]
  intro v hv w hw
  have hdiff := (sub_le_spread H hH (fun u ↦ apaMidpoint f (R₀ u)) hv hw).trans hapa
  linarith [(hmid_sand v hv).2, (hmid_sand w hw).1]

/-- **Lemma `lemma:apa_sim` (`main.tex:411-445`)**: if each honest node `v ∈ H` holds pulse
difference estimates `Δ v w ∈ ℝ ∪ {⊥}` satisfying:
1. for `v, w ∈ H`, `Δ v w ∈ [p w - p v, p w - p v + δ]`,
2. for `v, w ∈ H` and `x : P` with `Δ v x = some a`, `Δ w x = some b`,
   `|a - b - (p w - p v)| ≤ δ`,
then `Δ_v := apaMidpoint (⌈n/2⌉ - 1) (Δ v)` satisfies:
1. `-‖p‖ ≤ Δ_v ≤ ‖p‖ + δ` for all `v ∈ H`,
2. `‖Δ + p‖ ≤ ‖p‖ / 2 + δ`. -/
theorem lemma_apa_sim {H : Finset P} {hH : H.Nonempty}
    (hF : (Finset.univ \ H).card ≤ halfFaultBound (Fintype.card P))
    (p : P → ℝ) (δ : ℝ) (Δ : P → P → Option ℝ)
    (hhon : ∀ v ∈ H, ∀ w ∈ H, ∃ a : ℝ, Δ v w = some a ∧ p w - p v ≤ a ∧ a ≤ p w - p v + δ)
    (hfault : ∀ v ∈ H, ∀ w ∈ H, ∀ x : P, ∀ a b : ℝ,
      Δ v x = some a → Δ w x = some b → |a - b - (p w - p v)| ≤ δ) :
    let f := halfFaultBound (Fintype.card P)
    (∀ v ∈ H, -spread H hH p ≤ apaMidpoint f (Δ v) ∧
      apaMidpoint f (Δ v) ≤ spread H hH p + δ) ∧
    spread H hH (fun v ↦ p v + apaMidpoint f (Δ v)) ≤ spread H hH p / 2 + δ := by
  set f := halfFaultBound (Fintype.card P)
  have hn : 0 < Fintype.card P := Fintype.card_pos_iff.mpr ⟨hH.choose⟩
  have h2f : 2 * f < Fintype.card P := two_mul_halfFaultBound_lt hn
  have hbot : ∀ v ∈ H, apaBotCount (Δ v) ≤ f := fun v hv ↦
    apaBotCount_le_of_honest hF fun w hw ↦ by
      obtain ⟨a, ha, _⟩ := hhon v hv w hw
      rw [ha]; rfl
  let R : P → P → Option ℝ := fun v x ↦ (Δ v x).map (· + p v)
  have hR_hon : ∀ v ∈ H, ∀ w ∈ H, ∃ a : ℝ, R v w = some a ∧ p w ≤ a ∧ a ≤ p w + δ := by
    intro v hv w hw
    obtain ⟨a, ha, hlo, hhi⟩ := hhon v hv w hw
    exact ⟨a + p v, by simp only [R, ha, Option.map_some], by linarith, by linarith⟩
  have hR_fault : ∀ v ∈ H, ∀ w ∈ H, ∀ x : P, ∀ a b : ℝ,
      R v x = some a → R w x = some b → |a - b| ≤ δ := by
    intro v hv w hw x a b ha hb
    cases h1 : Δ v x with
    | none => simp only [R, h1, Option.map_none] at ha; cases ha
    | some a₀ =>
      cases h2 : Δ w x with
      | none => simp only [R, h2, Option.map_none] at hb; cases hb
      | some b₀ =>
        simp only [R, h1, h2, Option.map_some, Option.some.injEq] at ha hb
        have hf := hfault v hv w hw x a₀ b₀ h1 h2
        have heq : a - b = a₀ - b₀ - (p w - p v) := by linarith
        rw [heq]; exact hf
  obtain ⟨hval, hsp⟩ := perturbed_apa_bounds (hH := hH) hF p δ δ R hR_hon hR_fault
  have hshift : ∀ v ∈ H, apaMidpoint f (R v) = p v + apaMidpoint f (Δ v) := by
    intro v hv
    have h := apaMidpoint_map_add h2f (hbot v hv) (p v)
    change apaMidpoint f (R v) = apaMidpoint f (Δ v) + p v at h
    linarith
  constructor
  · intro v hv
    obtain ⟨hlo, hhi⟩ := hval v hv
    rw [hshift v hv] at hlo hhi
    obtain ⟨u, hu, hu_eq⟩ := exists_eq_honestMax H hH p
    obtain ⟨z, hz, hz_eq⟩ := exists_eq_honestMin H hH p
    have h1 : p v - honestMin H hH p ≤ spread H hH p := by
      rw [← hz_eq]; exact sub_le_spread H hH p hv hz
    have h2 : honestMax H hH p - p v ≤ spread H hH p := by
      rw [← hu_eq]; exact sub_le_spread H hH p hu hv
    exact ⟨by linarith, by linarith⟩
  · have hsp' : spread H hH (fun v ↦ p v + apaMidpoint f (Δ v)) =
        spread H hH (fun v ↦ apaMidpoint f (R v)) := by
      apply le_antisymm
      · rw [spread_le_iff]; intro v hv w hw
        rw [← hshift v hv, ← hshift w hw]
        exact sub_le_spread H hH (fun u ↦ apaMidpoint f (R u)) hv hw
      · rw [spread_le_iff]; intro v hv w hw
        rw [hshift v hv, hshift w hw]
        exact sub_le_spread H hH (fun u ↦ p u + apaMidpoint f (Δ u)) hv hw
    rw [hsp']
    simpa only [max_self] using hsp

end ApaSim

/-! ### Algorithm `CPS` execution model (`fig:cps`, `main.tex:372-384`) -/

/-- A full continuous-time execution of Algorithm `CPS` (`fig:cps`, `main.tex:372-384`) with
parameters `(d, u, ϑ, S, T)` on honest set `H`, hardware clocks `clocks`, and PKI `sig`. -/
structure CPSExecution {P PK SK Sig : Type*} [Fintype P] [DecidableEq P]
    (d u ϑ S T : ℝ) (H : Finset P) (clocks : P → HardwareClock ϑ)
    (sig : SignatureScheme P ℕ PK SK Sig) where
  /-- Real time `p_v^r` at which node `v` generates its `r`-th pulse (`r : ℕ`). -/
  pulseTime : P → ℕ → ℝ
  /-- The simultaneous `TCB^r` execution for each round `r` and dealer `w`. -/
  tcb : (r : ℕ) → (w : P) →
    TCBExecution d u ϑ S H clocks sig w r (fun v ↦ pulseTime v r)
  /-- Initial clock synchrony: `H_v(0) ∈ [0, S]` for all `v ∈ H` (`fig:cps`, `main.tex:372`). -/
  init_sync : ∀ v ∈ H, 0 ≤ clocks v 0 ∧ clocks v 0 ≤ S
  /-- Initial pulse: wait until local time `S` (`main.tex:373`). -/
  pulse_zero : ∀ v ∈ H, 0 ≤ pulseTime v 0 ∧ clocks v (pulseTime v 0) = S
  /-- Subsequent pulses: wait until local time `H_v(p_v^r) + Δ_v^r + T` (`main.tex:382`). -/
  pulse_succ : ∀ r : ℕ, ∀ v ∈ H,
    0 ≤ pulseTime v (r + 1) ∧
    clocks v (pulseTime v (r + 1)) =
      clocks v (pulseTime v r) +
        apaMidpoint (halfFaultBound (Fintype.card P)) (fun w ↦ (tcb r w).deltaEst v) + T

namespace CPSExecution

variable {P PK SK Sig : Type*} [Fintype P] [DecidableEq P]
  {d u ϑ S T : ℝ} {H : Finset P} {clocks : P → HardwareClock ϑ}
  {sig : SignatureScheme P ℕ PK SK Sig}

/-- The correction `Δ_v^r` computed by node `v` in round `r` of Algorithm `CPS` (`main.tex:381`). -/
noncomputable def delta (ex : CPSExecution d u ϑ S T H clocks sig) (r : ℕ) (v : P) : ℝ :=
  apaMidpoint (halfFaultBound (Fintype.card P)) (fun w ↦ (ex.tcb r w).deltaEst v)

/-- Base-case skew bound: `‖p^0‖ ≤ S` from `H_v(0) ∈ [0, S]` and `H_v(p_v^0) = S`. -/
theorem spread_pulse_zero (ex : CPSExecution d u ϑ S T H clocks sig) {hH : H.Nonempty} :
    spread H hH (fun v ↦ ex.pulseTime v 0) ≤ S := by
  rw [spread_le_iff]
  intro v hv w hw
  have hv0 := ex.pulse_zero v hv
  have hw0 := ex.pulse_zero w hw
  have hinit_v := ex.init_sync v hv
  have hrate_v := (clocks v).rate_lower' (le_refl 0) hv0.1
  rw [hv0.2] at hrate_v
  linarith [hw0.1, hinit_v.1]

/-- **Corollary `cor:pulses` (`main.tex:447-448`, `624-629`)**: if `‖p^r‖ ≤ S` and
`T ≥ (ϑ² + ϑ + 1) * S + (ϑ + 1) * d - 2 * u`, then for every honest node `v ∈ H`, every `TCB^r`
instance terminates no later than local time `H_v(p_v^r) + Δ_v^r + T`, so the wait step in
Algorithm `CPS` is causally feasible. -/
theorem cor_pulses (ex : CPSExecution d u ϑ S T H clocks sig) {hH : H.Nonempty}
    (hF : (Finset.univ \ H).card ≤ halfFaultBound (Fintype.card P))
    (hϑ : 1 < ϑ) (hu : 0 ≤ u) (h2u : 2 * u ≤ d) (hS : 0 ≤ S)
    (hT : (ϑ ^ 2 + ϑ + 1) * S + (ϑ + 1) * d - 2 * u ≤ T)
    (r : ℕ) (hspread : spread H hH (fun v ↦ ex.pulseTime v r) ≤ S)
    {v : P} (hv : v ∈ H) (w : P) :
    (ex.tcb r w).termLocalTime v ≤ clocks v (ex.pulseTime v r) + ex.delta r v + T := by
  have hd : 0 ≤ d := by linarith
  have hapa := lemma_apa_sim (hH := hH) hF (fun u ↦ ex.pulseTime u r) (sharpDelta ϑ d u S)
    (fun u x ↦ (ex.tcb r x).deltaEst u)
    (fun u hu' x hx' ↦ (ex.tcb r x).lemma_deltabh_sharp (hH := hH) hϑ hu h2u hS hspread hx' hu')
    (fun u hu' x hx' y a b ha hb ↦
      ((ex.tcb r y).lemma_deltabf_sharp hϑ hu h2u hu' hx' ha hb).trans
        (faultyDelta_le_sharpDelta hϑ hd hu hS))
  have hΔ_lo : -S ≤ ex.delta r v := by
    have := (hapa.1 v hv).1
    unfold delta; linarith
  have hterm := (ex.tcb r w).termLocalTime_le h2u hv
  linarith

/-- **Lemma `lemma:induction` (`main.tex:450-458`, `631-658`)**: given any uniform error bound
`δ` dominating `honestDelta` and `faultyDelta` (such as `sharpDelta`), if `1 < ϑ < 2`,
`0 ≤ u`, `2 * u ≤ d`, `0 ≤ S`, `T ≥ (ϑ² + ϑ + 1) * S + (ϑ + 1) * d - 2 * u`,
`S ≥ (2 * (2 * ϑ - 1) * δ + 2 * (ϑ - 1) * T) / (2 - ϑ)`, and `‖p^r‖ ≤ S`, then:
1. `(T - S) / ϑ ≤ min_{w ∈ H} p_w^{r+1} - min_{w ∈ H} p_w^r ≤ T + S + δ`, and
2. `‖p^{r+1}‖ ≤ S`. -/
theorem lemma_induction (ex : CPSExecution d u ϑ S T H clocks sig) {hH : H.Nonempty}
    (hF : (Finset.univ \ H).card ≤ halfFaultBound (Fintype.card P))
    (hϑ : 1 < ϑ) (hϑ2 : ϑ < 2) (hu : 0 ≤ u) (h2u : 2 * u ≤ d) (hS : 0 ≤ S)
    {δ : ℝ} (hδ_hon : honestDelta ϑ d u S ≤ δ) (hδ_flt : faultyDelta ϑ d u S ≤ δ)
    (hT : (ϑ ^ 2 + ϑ + 1) * S + (ϑ + 1) * d - 2 * u ≤ T)
    (hS_req : (2 * (2 * ϑ - 1) * δ + 2 * (ϑ - 1) * T) / (2 - ϑ) ≤ S)
    (r : ℕ) (hspread : spread H hH (fun v ↦ ex.pulseTime v r) ≤ S) :
    ((T - S) / ϑ ≤
        honestMin H hH (fun w ↦ ex.pulseTime w (r + 1)) -
          honestMin H hH (fun w ↦ ex.pulseTime w r) ∧
      honestMin H hH (fun w ↦ ex.pulseTime w (r + 1)) -
          honestMin H hH (fun w ↦ ex.pulseTime w r) ≤ T + S + δ) ∧
    spread H hH (fun w ↦ ex.pulseTime w (r + 1)) ≤ S := by
  have hϑ0 : 0 < ϑ := by linarith
  have hapa := lemma_apa_sim (hH := hH) hF (fun v ↦ ex.pulseTime v r) δ
    (fun v x ↦ (ex.tcb r x).deltaEst v)
    (fun v hv x hx ↦ by
      obtain ⟨a, ha, hlo, hhi⟩ := (ex.tcb r x).lemma_deltabh (hH := hH) hϑ hu h2u hS hspread hx hv
      exact ⟨a, ha, hlo, by linarith⟩)
    (fun v hv x hx y a b ha hb ↦
      ((ex.tcb r y).lemma_deltabf_sharp hϑ hu h2u hv hx ha hb).trans hδ_flt)
  have hΔ_bounds : ∀ v ∈ H, -S ≤ ex.delta r v ∧ ex.delta r v ≤ S + δ := fun v hv ↦ by
    obtain ⟨hlo, hhi⟩ := hapa.1 v hv
    unfold delta; exact ⟨by linarith, by linarith⟩
  have hp_le : ∀ v ∈ H, ex.pulseTime v r ≤ ex.pulseTime v (r + 1) := by
    intro v hv
    have h0r := (ex.tcb r v).pulse_nonneg v hv
    have h0s := (ex.pulse_succ r v hv).1
    have hHeq := (ex.pulse_succ r v hv).2
    have hΔlo := (hΔ_bounds v hv).1
    have hTS : 0 ≤ T - S := by nlinarith
    exact (clocks v).le_of_apply_le h0r h0s (by unfold delta at hΔlo; linarith)
  have hstep_bounds : ∀ v ∈ H,
      (T + ex.delta r v) / ϑ ≤ ex.pulseTime v (r + 1) - ex.pulseTime v r ∧
      ex.pulseTime v (r + 1) - ex.pulseTime v r ≤ T + ex.delta r v := by
    intro v hv
    have h0r := (ex.tcb r v).pulse_nonneg v hv
    have hle := hp_le v hv
    have hlo := (clocks v).rate_lower' h0r hle
    have hhi := (clocks v).rate_upper' h0r hle
    have hHeq := (ex.pulse_succ r v hv).2
    unfold delta
    constructor
    · rw [div_le_iff₀ hϑ0]; linarith
    · linarith
  have hmin_bounds :
      (T - S) / ϑ ≤
        honestMin H hH (fun w ↦ ex.pulseTime w (r + 1)) -
          honestMin H hH (fun w ↦ ex.pulseTime w r) ∧
      honestMin H hH (fun w ↦ ex.pulseTime w (r + 1)) -
          honestMin H hH (fun w ↦ ex.pulseTime w r) ≤ T + S + δ := by
    constructor
    · obtain ⟨v, hv, hv_eq⟩ := exists_eq_honestMin H hH (fun w ↦ ex.pulseTime w (r + 1))
      have h1 := honestMin_le H hH (fun w ↦ ex.pulseTime w r) hv
      have h2 := (hstep_bounds v hv).1
      have h3 := (hΔ_bounds v hv).1
      have h4 : (T - S) / ϑ ≤ (T + ex.delta r v) / ϑ :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt hϑ0)
      linarith
    · obtain ⟨v, hv, hv_eq⟩ := exists_eq_honestMin H hH (fun w ↦ ex.pulseTime w r)
      have h1 := honestMin_le H hH (fun w ↦ ex.pulseTime w (r + 1)) hv
      have h2 := (hstep_bounds v hv).2
      have h3 := (hΔ_bounds v hv).2
      linarith
  have hskew : spread H hH (fun w ↦ ex.pulseTime w (r + 1)) ≤ S := by
    rw [spread_le_iff]
    intro w hw v hv
    have hw_hi := (hstep_bounds w hw).2
    have hv_lo := (hstep_bounds v hv).1
    have hv_Δ := (hΔ_bounds v hv).2
    have hsum_diff : (ex.pulseTime w r + ex.delta r w) - (ex.pulseTime v r + ex.delta r v) ≤
        S / 2 + δ := by
      have h1 := sub_le_spread H hH (fun x ↦ ex.pulseTime x r + ex.delta r x) hw hv
      have h2 : spread H hH (fun x ↦ ex.pulseTime x r + ex.delta r x) ≤ S / 2 + δ := by
        have := hapa.2
        unfold delta; linarith
      linarith
    have hS_lin : 2 * (2 * ϑ - 1) * δ + 2 * (ϑ - 1) * T ≤ (2 - ϑ) * S := by
      have := (div_le_iff₀ (by linarith : 0 < 2 - ϑ)).mp hS_req
      linarith
    have hmul : 2 * ϑ * (ex.pulseTime w (r + 1) - ex.pulseTime v (r + 1)) ≤ 2 * ϑ * S := by
      have h1 : T + ex.delta r v ≤ ϑ * (ex.pulseTime v (r + 1) - ex.pulseTime v r) := by
        have := (div_le_iff₀ hϑ0).mp hv_lo
        linarith
      nlinarith
    exact le_of_mul_le_mul_left hmul (by linarith)
  exact ⟨hmin_bounds, hskew⟩

/-! ### Real-time cancellation induction for Algorithm `CPS` (valid up to `5/2 - ϑ - ϑ² > 0`) -/

/-- **Real-time cancellation step for Algorithm `CPS`**: exploiting that hardware clocks are
strictly increasing (so sorting `Δ^r_{v, w}` agrees identically with sorting real reception times
`t_{v, w}`), the local-clock drift incurred during `TCB^r` cancels identically against the wait
until `H_v(p_v^{r+1})`, yielding tight skew and period bounds whenever
`(5/2 - ϑ - 1/ϑ) * S ≥ (1 - 1/ϑ) * T + (1 + 1/ϑ) * u` and
`T ≥ (ϑ² + ϑ + 1) * S + (ϑ + 1) * d - 2 * u`. -/
theorem cps_realtime_step (ex : CPSExecution d u ϑ S T H clocks sig) {hH : H.Nonempty}
    (hF : (Finset.univ \ H).card ≤ halfFaultBound (Fintype.card P))
    (hϑ : 1 < ϑ) (hϑ2 : ϑ ≤ 2) (hu : 0 ≤ u) (h2u : 2 * u ≤ d) (hS : 0 ≤ S)
    (hT : (ϑ ^ 2 + ϑ + 1) * S + (ϑ + 1) * d - 2 * u ≤ T)
    (hS_rt : (1 - 1 / ϑ) * T + (1 + 1 / ϑ) * u ≤ (5 / 2 - ϑ - 1 / ϑ) * S)
    (r : ℕ) (hspread : spread H hH (fun v ↦ ex.pulseTime v r) ≤ S) :
    spread H hH (fun v ↦ ex.pulseTime v (r + 1)) ≤ S ∧
    (T + (ϑ - 1) * (d - u) - S) / ϑ ≤
      honestMin H hH (fun v ↦ ex.pulseTime v (r + 1)) -
        honestMax H hH (fun v ↦ ex.pulseTime v r) ∧
    honestMax H hH (fun v ↦ ex.pulseTime v (r + 1)) -
        honestMin H hH (fun v ↦ ex.pulseTime v r) ≤ T + ϑ * S + u := by
  set f := halfFaultBound (Fintype.card P)
  have hϑ0 : 0 < ϑ := by linarith
  have hn : 0 < Fintype.card P := Fintype.card_pos_iff.mpr ⟨hH.choose⟩
  have h2f : 2 * f < Fintype.card P := two_mul_halfFaultBound_lt hn
  let tRecv : P → P → Option ℝ := fun v w ↦ (ex.tcb r w).outputRecvTime v
  have ht_nonneg : ∀ v ∈ H, ∀ w : P, ∀ t : ℝ, tRecv v w = some t → 0 ≤ t :=
    fun v hv w _ ht ↦ ((ex.tcb r w).outputRecvTime_bounds hu h2u hv ht).1
  have ht_hon : ∀ v ∈ H, ∀ w ∈ H, ∃ t : ℝ, tRecv v w = some t ∧
      ex.pulseTime w r + S + d - u ≤ t ∧ t ≤ ex.pulseTime w r + ϑ * S + d :=
    fun v hv w hw ↦ (ex.tcb r w).honest_recvTime_mem_Icc (hH := hH) hϑ hu h2u hS hspread hw hv
  have ht_bot : ∀ v ∈ H, apaBotCount (tRecv v) ≤ f := fun v hv ↦
    apaBotCount_le_of_honest hF fun w hw ↦ by
      obtain ⟨t, ht, _⟩ := ht_hon v hv w hw
      rw [ht]; rfl
  let R : P → P → Option ℝ := fun v w ↦ (tRecv v w).map (· + -(S + d - u))
  have hR_hon : ∀ v ∈ H, ∀ w ∈ H, ∃ a : ℝ, R v w = some a ∧
      ex.pulseTime w r ≤ a ∧ a ≤ ex.pulseTime w r + (u + (ϑ - 1) * S) := by
    intro v hv w hw
    obtain ⟨t, ht, hlo, hhi⟩ := ht_hon v hv w hw
    exact ⟨t + -(S + d - u), by simp only [R, ht, Option.map_some], by linarith, by linarith⟩
  have hR_fault : ∀ v ∈ H, ∀ w ∈ H, ∀ x : P, ∀ a b : ℝ,
      R v x = some a → R w x = some b → |a - b| ≤ (1 - 1 / ϑ) * d + 2 * u / ϑ := by
    intro v hv w hw x a b ha hb
    cases h1 : tRecv v x with
    | none => simp only [R, h1, Option.map_none] at ha; cases ha
    | some t1 =>
      cases h2 : tRecv w x with
      | none => simp only [R, h2, Option.map_none] at hb; cases hb
      | some t2 =>
        simp only [R, h1, h2, Option.map_some, Option.some.injEq] at ha hb
        have hrt := (ex.tcb r x).lemma_rtbound hϑ hu h2u hv hw h1 h2
        have hdiff : a - b = t1 - t2 := by linarith
        rw [hdiff]; exact hrt
  obtain ⟨hR_val, hR_sp⟩ := perturbed_apa_bounds (hH := hH) hF (fun v ↦ ex.pulseTime v r)
    (u + (ϑ - 1) * S) ((1 - 1 / ϑ) * d + 2 * u / ϑ) R hR_hon hR_fault
  have hM_eq : ∀ v ∈ H, apaMidpoint f (R v) = apaMidpoint f (tRecv v) - (S + d - u) := by
    intro v hv
    have h := apaMidpoint_map_add h2f (ht_bot v hv) (-(S + d - u))
    change apaMidpoint f (R v) = apaMidpoint f (tRecv v) + -(S + d - u) at h
    linarith
  have hWait_bounds : ∀ v ∈ H,
      apaMidpoint f (tRecv v) + (T - d + u - S) / ϑ ≤ ex.pulseTime v (r + 1) ∧
      ex.pulseTime v (r + 1) ≤ apaMidpoint f (tRecv v) + (T - d + u - S) := by
    intro v hv
    let g : ℝ → ℝ := fun t ↦ clocks v t - clocks v (ex.pulseTime v r) - d + u - S
    have hg_mono : MonotoneOn g (Set.Ici 0) := by
      intro x hx y hy hxy
      have := (clocks v).monotoneOn_Ici hx hy hxy
      simp only [g]; linarith
    obtain ⟨w₁, w₂, t₁, t₂, hw₁, hw₂, hmid_t, hmid_g⟩ :=
      exists_apaMidpoint_map_monoOn h2f (ht_bot v hv) (ht_nonneg v hv) hg_mono
    have hdelta_eq : (fun w ↦ (ex.tcb r w).deltaEst v) = fun w ↦ (tRecv v w).map g := by
      funext w
      exact (ex.tcb r w).deltaEst_eq_map_outputRecvTime v
    have hΔ_val : ex.delta r v = (g t₁ + g t₂) / 2 := by
      unfold delta; rw [hdelta_eq]; exact hmid_g
    have hps := ex.pulse_succ r v hv
    have hH_next : clocks v (ex.pulseTime v (r + 1)) =
        (clocks v t₁ + clocks v t₂) / 2 + (T - d + u - S) := by
      unfold delta at hΔ_val
      simp only [g] at hΔ_val
      linarith [hps.2]
    have htb₁ := (ex.tcb r w₁).outputRecvTime_bounds hu h2u hv hw₁
    have htb₂ := (ex.tcb r w₂).outputRecvTime_bounds hu h2u hv hw₂
    have hcor₁ := ex.cor_pulses (hH := hH) hF hϑ hu h2u hS hT r hspread hv w₁
    have hcor₂ := ex.cor_pulses (hH := hH) hF hϑ hu h2u hS hT r hspread hv w₂
    have ht₁_le : t₁ ≤ ex.pulseTime v (r + 1) :=
      (clocks v).le_of_apply_le htb₁.1 hps.1 (by unfold delta at hcor₁; linarith [htb₁.2, hps.2])
    have ht₂_le : t₂ ≤ ex.pulseTime v (r + 1) :=
      (clocks v).le_of_apply_le htb₂.1 hps.1 (by unfold delta at hcor₂; linarith [htb₂.2, hps.2])
    have hlo_r1 := (clocks v).rate_lower' htb₁.1 ht₁_le
    have hlo_r2 := (clocks v).rate_lower' htb₂.1 ht₂_le
    have hhi_r1 := (clocks v).rate_upper' htb₁.1 ht₁_le
    have hhi_r2 := (clocks v).rate_upper' htb₂.1 ht₂_le
    rw [hmid_t]
    constructor
    · have hdiv : (T - d + u - S) / ϑ ≤ ex.pulseTime v (r + 1) - (t₁ + t₂) / 2 := by
        rw [div_le_iff₀ hϑ0]
        linarith
      linarith
    · linarith
  have hmax_le : max (u + (ϑ - 1) * S) ((1 - 1 / ϑ) * d + 2 * u / ϑ) ≤
      (2 / ϑ) * u + (1 - 1 / ϑ) * d + (ϑ - 1) * S := by
    apply max_le
    · have hu_le : u ≤ (2 / ϑ) * u := by
        have : 1 ≤ 2 / ϑ := by rw [le_div_iff₀ hϑ0]; linarith
        nlinarith
      have hd_nonneg : 0 ≤ (1 - 1 / ϑ) * d := by
        have : 1 / ϑ ≤ 1 := by rw [div_le_iff₀ hϑ0]; linarith
        nlinarith
      linarith
    · have : 0 ≤ (ϑ - 1) * S := by nlinarith
      have : 2 * u / ϑ = (2 / ϑ) * u := by ring
      linarith
  have hsp_eq : honestMax H hH (fun x ↦ ex.pulseTime x r) -
      honestMin H hH (fun x ↦ ex.pulseTime x r) ≤ S := by
    rwa [← spread_eq]
  refine ⟨?_, ?_, ?_⟩
  · rw [spread_le_iff]
    intro w hw v hv
    have hw_hi := (hWait_bounds w hw).2
    have hv_lo := (hWait_bounds v hv).1
    have hM_diff : apaMidpoint f (tRecv w) - apaMidpoint f (tRecv v) ≤
        S / 2 + ((2 / ϑ) * u + (1 - 1 / ϑ) * d + (ϑ - 1) * S) := by
      have h1 := (sub_le_spread H hH (fun x ↦ apaMidpoint f (R x)) hw hv).trans hR_sp
      rw [hM_eq w hw, hM_eq v hv] at h1
      linarith
    have hT_drift : (T - d + u - S) - (T - d + u - S) / ϑ =
        (1 - 1 / ϑ) * (T - d + u - S) := by field_simp
    have hcalc : S / 2 + ((2 / ϑ) * u + (1 - 1 / ϑ) * d + (ϑ - 1) * S) +
        (1 - 1 / ϑ) * (T - d + u - S) ≤ S := by
      have hrew : S - (S / 2 + ((2 / ϑ) * u + (1 - 1 / ϑ) * d + (ϑ - 1) * S) +
          (1 - 1 / ϑ) * (T - d + u - S)) =
          (5 / 2 - ϑ - 1 / ϑ) * S - ((1 - 1 / ϑ) * T + (1 + 1 / ϑ) * u) := by
        field_simp; ring
      linarith
    linarith
  · obtain ⟨v, hv, hv_eq⟩ := exists_eq_honestMin H hH (fun x ↦ ex.pulseTime x (r + 1))
    have hv_lo := (hWait_bounds v hv).1
    have hRv := (hR_val v hv).1
    rw [hM_eq v hv] at hRv
    have hrew : S + d - u + (T - d + u - S) / ϑ - S =
        (T + (ϑ - 1) * (d - u) - S) / ϑ := by field_simp; ring
    linarith
  · obtain ⟨v, hv, hv_eq⟩ := exists_eq_honestMax H hH (fun x ↦ ex.pulseTime x (r + 1))
    have hv_hi := (hWait_bounds v hv).2
    have hRv := (hR_val v hv).2
    rw [hM_eq v hv] at hRv
    linarith

/-! ### Repaired `thm:sync` (via `lemma:induction` AND via real-time cancellation) -/

/-- Repaired `thm:sync` via `lemma:induction` and `sharpDelta`: whenever `1 < ϑ < 2` and `(T, S)`
satisfy the simultaneous `cor:pulses` and `lemma:induction` bounds with `sharpDelta`, Algorithm
`CPS` yields a `(⌈n/2⌉ - 1)`-secure pulse synchronization protocol with skew `S`,
`Pmin = (T - (ϑ + 1) * S) / ϑ`, and `Pmax = T + 3 * S`. -/
theorem thm_sync_via_induction (ex : CPSExecution d u ϑ S T H clocks sig) {hH : H.Nonempty}
    (hF : (Finset.univ \ H).card ≤ halfFaultBound (Fintype.card P))
    (hϑ : 1 < ϑ) (hϑ2 : ϑ < 2) (hd : 0 < d) (hu : 0 ≤ u) (h2u : 2 * u ≤ d) (hS : 0 ≤ S)
    (hT : (ϑ ^ 2 + ϑ + 1) * S + (ϑ + 1) * d - 2 * u ≤ T)
    (hS_req : (2 * (2 * ϑ - 1) * sharpDelta ϑ d u S + 2 * (ϑ - 1) * T) / (2 - ϑ) ≤ S)
    (hPmin_pos : 0 < (T - (ϑ + 1) * S) / ϑ) :
    IsPulseSyncSchedule H hH S ((T - (ϑ + 1) * S) / ϑ) (T + 3 * S) ex.pulseTime := by
  have hϑ0 : 0 < ϑ := by linarith
  have hδ_le_S : sharpDelta ϑ d u S ≤ S := by
    have h1 : 2 * (2 * ϑ - 1) * sharpDelta ϑ d u S + 2 * (ϑ - 1) * T ≤ (2 - ϑ) * S := by
      have := (div_le_iff₀ (by linarith : 0 < 2 - ϑ)).mp hS_req
      linarith
    have hT0 : 0 ≤ T := by nlinarith
    have hδ0 : 0 ≤ sharpDelta ϑ d u S := sharpDelta_nonneg hϑ (le_of_lt hd) hu hS
    nlinarith
  have hskew_all : ∀ r : ℕ, spread H hH (fun v ↦ ex.pulseTime v r) ≤ S := by
    intro r
    induction r with
    | zero => exact ex.spread_pulse_zero
    | succ r ih =>
      exact (ex.lemma_induction (hH := hH) hF hϑ hϑ2 hu h2u hS
        (honestDelta_le_sharpDelta hϑ (le_of_lt hd) hu hS)
        (faultyDelta_le_sharpDelta hϑ (le_of_lt hd) hu hS) hT hS_req r ih).2
  constructor
  · intro v hv r
    cases r with
    | zero => exact (ex.pulse_zero v hv).1
    | succ r => exact (ex.pulse_succ r v hv).1
  · exact hskew_all
  · exact hPmin_pos
  · intro r
    have hind := (ex.lemma_induction (hH := hH) hF hϑ hϑ2 hu h2u hS
      (honestDelta_le_sharpDelta hϑ (le_of_lt hd) hu hS)
      (faultyDelta_le_sharpDelta hϑ (le_of_lt hd) hu hS) hT hS_req r (hskew_all r)).1.1
    have hsp_eq : honestMax H hH (fun v ↦ ex.pulseTime v r) -
        honestMin H hH (fun v ↦ ex.pulseTime v r) ≤ S := by
      rw [← spread_eq]; exact hskew_all r
    have hrew : (T - S) / ϑ - S = (T - (ϑ + 1) * S) / ϑ := by field_simp; ring
    linarith
  · intro r
    have hind := (ex.lemma_induction (hH := hH) hF hϑ hϑ2 hu h2u hS
      (honestDelta_le_sharpDelta hϑ (le_of_lt hd) hu hS)
      (faultyDelta_le_sharpDelta hϑ (le_of_lt hd) hu hS) hT hS_req r (hskew_all r)).1.2
    have hsp1_eq : honestMax H hH (fun v ↦ ex.pulseTime v (r + 1)) -
        honestMin H hH (fun v ↦ ex.pulseTime v (r + 1)) ≤ S := by
      rw [← spread_eq]; exact hskew_all (r + 1)
    linarith

/-- **Theorem `thm:sync` (real-time cancellation form, `main.tex:461-470`)**:
for any `1 < ϑ` with `5/2 - ϑ - ϑ² > 0` (covering all `1 < ϑ ≤ 1.11`, up to
`(√11 - 1) / 2 ≈ 1.1583`), `0 < d`, `0 ≤ u`, `2 * u ≤ d`, `0 ≤ S`, and `(T, S)` meeting the
feasibility and real-time skew bounds, Algorithm `CPS` is a `(⌈n/2⌉ - 1)`-secure pulse
synchronization protocol with skew `S`, minimum period `Pmin = (T + (ϑ - 1) * (d - u) - S) / ϑ`,
and maximum period `Pmax = T + ϑ * S + u`. -/
theorem thm_sync (ex : CPSExecution d u ϑ S T H clocks sig) {hH : H.Nonempty}
    (hF : (Finset.univ \ H).card ≤ halfFaultBound (Fintype.card P))
    (hϑ : 1 < ϑ) (hpoly : 0 < 5 / 2 - ϑ - ϑ ^ 2)
    (hd : 0 < d) (hu : 0 ≤ u) (h2u : 2 * u ≤ d) (hS : 0 ≤ S)
    (hT : (ϑ ^ 2 + ϑ + 1) * S + (ϑ + 1) * d - 2 * u ≤ T)
    (hS_rt : (1 - 1 / ϑ) * T + (1 + 1 / ϑ) * u ≤ (5 / 2 - ϑ - 1 / ϑ) * S) :
    IsPulseSyncSchedule H hH S
      ((T + (ϑ - 1) * (d - u) - S) / ϑ) (T + ϑ * S + u) ex.pulseTime := by
  have hϑ2 : ϑ ≤ 2 := by nlinarith
  have hϑ0 : 0 < ϑ := by linarith
  have hskew_all : ∀ r : ℕ, spread H hH (fun v ↦ ex.pulseTime v r) ≤ S := by
    intro r
    induction r with
    | zero => exact ex.spread_pulse_zero
    | succ r ih =>
      exact (ex.cps_realtime_step (hH := hH) hF hϑ hϑ2 hu h2u hS hT hS_rt r ih).1
  have hPmin_pos : 0 < (T + (ϑ - 1) * (d - u) - S) / ϑ := by
    apply div_pos _ hϑ0
    nlinarith
  refine ⟨?_, hskew_all, hPmin_pos, ?_, ?_⟩
  · intro v hv r
    cases r with
    | zero => exact (ex.pulse_zero v hv).1
    | succ r => exact (ex.pulse_succ r v hv).1
  · intro r
    exact (ex.cps_realtime_step (hH := hH) hF hϑ hϑ2 hu h2u hS hT hS_rt r (hskew_all r)).2.1
  · intro r
    exact (ex.cps_realtime_step (hH := hH) hF hϑ hϑ2 hu h2u hS hT hS_rt r (hskew_all r)).2.2

end CPSExecution

/-! ### Explicit optimal parameter choices and Corollary `cor:sync` (`main.tex:197-198`) -/

/-- Optimal closed-form skew parameter `S` for Algorithm `CPS` valid whenever `5/2 - ϑ - ϑ² > 0`. -/
noncomputable def cpsOptSkew (ϑ d u : ℝ) : ℝ :=
  ((ϑ - 1 / ϑ) * d + (3 / ϑ - 1) * u) / (5 / 2 - ϑ - ϑ ^ 2)

/-- Optimal closed-form nominal period parameter `T` for Algorithm `CPS`. -/
noncomputable def cpsOptPeriod (ϑ d u : ℝ) : ℝ :=
  (ϑ ^ 2 + ϑ + 1) * cpsOptSkew ϑ d u + (ϑ + 1) * d - 2 * u

/-- Algebraic identity satisfied by `cpsOptSkew` and `cpsOptPeriod`. -/
private theorem cpsOpt_balance {ϑ d u : ℝ} (hϑ : 0 < ϑ) (hpoly : 0 < 5 / 2 - ϑ - ϑ ^ 2) :
    (1 - 1 / ϑ) * cpsOptPeriod ϑ d u + (1 + 1 / ϑ) * u =
      (5 / 2 - ϑ - 1 / ϑ) * cpsOptSkew ϑ d u := by
  have hDne : 5 / 2 - ϑ - ϑ ^ 2 ≠ 0 := ne_of_gt hpoly
  have hϑne : ϑ ≠ 0 := ne_of_gt hϑ
  unfold cpsOptPeriod cpsOptSkew
  have hS_mul : (5 / 2 - ϑ - ϑ ^ 2) *
      (((ϑ - 1 / ϑ) * d + (3 / ϑ - 1) * u) / (5 / 2 - ϑ - ϑ ^ 2)) =
      (ϑ - 1 / ϑ) * d + (3 / ϑ - 1) * u := mul_div_cancel₀ _ hDne
  apply mul_left_cancel₀ hDne
  set S := ((ϑ - 1 / ϑ) * d + (3 / ϑ - 1) * u) / (5 / 2 - ϑ - ϑ ^ 2)
  have hgoal : (5 / 2 - ϑ - ϑ ^ 2) *
      ((1 - 1 / ϑ) * ((ϑ ^ 2 + ϑ + 1) * S + (ϑ + 1) * d - 2 * u) + (1 + 1 / ϑ) * u) -
      (5 / 2 - ϑ - ϑ ^ 2) * ((5 / 2 - ϑ - 1 / ϑ) * S) =
      -((5 / 2 - ϑ - ϑ ^ 2) * ((5 / 2 - ϑ - ϑ ^ 2) * S - ((ϑ - 1 / ϑ) * d + (3 / ϑ - 1) * u))) := by
    field_simp; ring
  have hzero : (5 / 2 - ϑ - ϑ ^ 2) * S - ((ϑ - 1 / ϑ) * d + (3 / ϑ - 1) * u) = 0 := by
    linarith [hS_mul]
  rw [hzero, mul_zero, neg_zero] at hgoal
  exact sub_eq_zero.mp hgoal

/-- Exact period-gap identity for `cpsOptSkew` and `cpsOptPeriod`. -/
private theorem cpsOpt_period_gap {ϑ d u : ℝ} (hϑ : 0 < ϑ) (hpoly : 0 < 5 / 2 - ϑ - ϑ ^ 2) :
    let S := cpsOptSkew ϑ d u
    let T := cpsOptPeriod ϑ d u
    (T + ϑ * S + u) - (T + (ϑ - 1) * (d - u) - S) / ϑ =
      (5 / 2) * S - (1 - 1 / ϑ) * d + (1 - 2 / ϑ) * u := by
  intro S T
  have hbal := cpsOpt_balance (d := d) (u := u) hϑ hpoly
  have h1 : (T + ϑ * S + u) - (T + (ϑ - 1) * (d - u) - S) / ϑ =
      (1 - 1 / ϑ) * T + (ϑ + 1 / ϑ) * S + u - (1 - 1 / ϑ) * (d - u) := by
    have hϑne : ϑ ≠ 0 := ne_of_gt hϑ
    field_simp; ring
  have h2 : (1 - 1 / ϑ) * T = (5 / 2 - ϑ - 1 / ϑ) * S - (1 + 1 / ϑ) * u := by
    linarith [hbal]
  rw [h1, h2]
  ring

/-- **Corollary `cor:sync` (`main.tex:197-198`, `474-475`)**: for any `1 < ϑ ≤ 1.11`, `0 < d`,
`0 ≤ u`, `2 * u ≤ d`, the explicit choices `S = cpsOptSkew ϑ d u` and `T = cpsOptPeriod ϑ d u`
satisfy universal two-sided `Θ` bounds:
- `d ≤ T ≤ 32 * d` (`T ∈ Θ(d)`),
- `2 * (u + (ϑ - 1) * d) ≤ S ≤ 14 * (u + (ϑ - 1) * d)` (`S ∈ Θ(u + (ϑ - 1) * d)`),
- `d ≤ Pmin ≤ 32 * d` (`Pmin ∈ Θ(d)`),
- `Pmin + 2 * S ≤ Pmax ≤ Pmin + 3 * S` (`Pmax ∈ Pmin + Θ(S)`),
and make Algorithm `CPS` a `(⌈n/2⌉ - 1)`-secure pulse synchronization protocol with skew `S`,
minimum period `Pmin`, and maximum period `Pmax`. -/
theorem cor_sync {P PK SK Sig : Type*} [Fintype P] [DecidableEq P]
    {d u ϑ : ℝ} (hϑ1 : 1 < ϑ) (hϑ11 : ϑ ≤ 111 / 100)
    (hd : 0 < d) (hu : 0 ≤ u) (h2u : 2 * u ≤ d) :
    let S := cpsOptSkew ϑ d u
    let T := cpsOptPeriod ϑ d u
    let Pmin := (T + (ϑ - 1) * (d - u) - S) / ϑ
    let Pmax := T + ϑ * S + u
    (d ≤ T ∧ T ≤ 32 * d) ∧
    (2 * (u + (ϑ - 1) * d) ≤ S ∧ S ≤ 14 * (u + (ϑ - 1) * d)) ∧
    (d ≤ Pmin ∧ Pmin ≤ 32 * d) ∧
    (Pmin + 2 * S ≤ Pmax ∧ Pmax ≤ Pmin + 3 * S) ∧
    ∀ (H : Finset P) (hH : H.Nonempty)
      (_hF : (Finset.univ \ H).card ≤ halfFaultBound (Fintype.card P))
      (clocks : P → HardwareClock ϑ) (sig : SignatureScheme P ℕ PK SK Sig)
      (ex : CPSExecution d u ϑ S T H clocks sig),
      IsPulseSyncSchedule H hH S Pmin Pmax ex.pulseTime := by
  intro S T Pmin Pmax
  have hϑ0 : 0 < ϑ := by linarith
  have hpoly_lo : (1579 / 10000 : ℝ) ≤ 5 / 2 - ϑ - ϑ ^ 2 := by nlinarith
  have hpoly_hi : 5 / 2 - ϑ - ϑ ^ 2 ≤ 1 / 2 := by nlinarith
  have hpoly : 0 < 5 / 2 - ϑ - ϑ ^ 2 := by linarith
  have hS_eq : (1 - 1 / ϑ) * T + (1 + 1 / ϑ) * u = (5 / 2 - ϑ - 1 / ϑ) * S :=
    cpsOpt_balance hϑ0 hpoly
  have hnum_lo : (1 : ℝ) * (u + (ϑ - 1) * d) ≤ (ϑ - 1 / ϑ) * d + (3 / ϑ - 1) * u := by
    have h1 : ϑ - 1 ≤ ϑ - 1 / ϑ := by
      have : 1 / ϑ ≤ 1 := by rw [div_le_iff₀ hϑ0]; linarith
      linarith
    have h2 : 1 ≤ 3 / ϑ - 1 := by
      have : 2 ≤ 3 / ϑ := by rw [le_div_iff₀ hϑ0]; linarith
      linarith
    nlinarith
  have hnum_hi : (ϑ - 1 / ϑ) * d + (3 / ϑ - 1) * u ≤ (211 / 100 : ℝ) * (u + (ϑ - 1) * d) := by
    have h1 : ϑ - 1 / ϑ ≤ (211 / 100) * (ϑ - 1) := by
      have hmul : ϑ * (ϑ - 1 / ϑ) ≤ ϑ * ((211 / 100) * (ϑ - 1)) := by
        have hrew : ϑ * (ϑ - 1 / ϑ) = ϑ ^ 2 - 1 := by field_simp
        rw [hrew]; nlinarith
      exact le_of_mul_le_mul_left hmul hϑ0
    have h2 : 3 / ϑ - 1 ≤ 211 / 100 := by
      have : 3 / ϑ ≤ 3 := by rw [div_le_iff₀ hϑ0]; linarith
      linarith
    nlinarith
  have hS_lo : 2 * (u + (ϑ - 1) * d) ≤ S := by
    dsimp only [S, cpsOptSkew]
    rw [le_div_iff₀ hpoly]
    nlinarith
  have hS_hi : S ≤ 14 * (u + (ϑ - 1) * d) := by
    dsimp only [S, cpsOptSkew]
    rw [div_le_iff₀ hpoly]
    nlinarith
  have hS0 : 0 ≤ S := by nlinarith
  have hS_d : S ≤ (854 / 100 : ℝ) * d := by nlinarith
  have hT_lo : d ≤ T := by
    dsimp only [T, cpsOptPeriod]; nlinarith
  have hT_hi : T ≤ 32 * d := by
    dsimp only [T, cpsOptPeriod]; nlinarith
  have hPmin_lo : d ≤ Pmin := by
    dsimp only [Pmin, T, cpsOptPeriod]
    rw [le_div_iff₀ hϑ0]; nlinarith
  have hPmin_hi : Pmin ≤ 32 * d := by
    dsimp only [Pmin]
    rw [div_le_iff₀ hϑ0]; nlinarith
  have hPgap_clean : Pmax - Pmin = (5 / 2) * S - (1 - 1 / ϑ) * d + (1 - 2 / ϑ) * u :=
    cpsOpt_period_gap hϑ0 hpoly
  have hPmax_lo : Pmin + 2 * S ≤ Pmax := by
    have h1 : (1 - 1 / ϑ) * d ≤ (ϑ - 1) * d := by
      have : 1 - 1 / ϑ ≤ ϑ - 1 := by
        have hmul : ϑ * (1 - 1 / ϑ) ≤ ϑ * (ϑ - 1) := by
          have hrew : ϑ * (1 - 1 / ϑ) = ϑ - 1 := by field_simp
          rw [hrew]; nlinarith
        exact le_of_mul_le_mul_left hmul hϑ0
      nlinarith
    have h2 : (2 / ϑ - 1) * u ≤ u := by
      have : 2 / ϑ - 1 ≤ 1 := by
        have : 2 / ϑ ≤ 2 := by rw [div_le_iff₀ hϑ0]; linarith
        linarith
      nlinarith
    have h3 : (1 - 2 / ϑ) * u = -((2 / ϑ - 1) * u) := by ring
    linarith [hPgap_clean, hS_lo, h1, h2, h3]
  have hPmax_hi : Pmax ≤ Pmin + 3 * S := by
    have h1 : 0 ≤ (1 - 1 / ϑ) * d := by
      have : 1 / ϑ ≤ 1 := by rw [div_le_iff₀ hϑ0]; linarith
      nlinarith
    have h2 : (1 - 2 / ϑ) * u ≤ 0 := by
      have : 1 ≤ 2 / ϑ := by rw [le_div_iff₀ hϑ0]; linarith
      nlinarith
    linarith [hPgap_clean, hS0, h1, h2]
  refine ⟨⟨hT_lo, hT_hi⟩, ⟨hS_lo, hS_hi⟩, ⟨hPmin_lo, hPmin_hi⟩, ⟨hPmax_lo, hPmax_hi⟩, ?_⟩
  intro H hH hF clocks sig ex
  exact ex.thm_sync (hH := hH) hF hϑ1 hpoly hd hu h2u hS0 (le_refl T) (le_of_eq hS_eq)

/-! ### Compiling counterexample for literal `thm:sync` closed form (`main.tex:461-470`) -/

/-- **Counterexample 5 (literal `thm:sync` closed forms at `ϑ = 1.11`, `main.tex:463`, `467`)**:
at `ϑ = 111/100`, `d = 1`, `u = 0`, the polynomial `4 - ϑ + ϑ² - 3 * ϑ³ = 0.019207 > 0`
satisfies the hypothesis of `thm:sync`, yet the literal closed-form values `T` (`main.tex:463`)
and `S` (`main.tex:467`) fail the feasibility inequality
`T ≥ (ϑ² + ϑ + 1) * S + (ϑ + 1) * d - 2 * u` and cause a silent-faulty 3-node execution on
pulse `0` to demand waiting for a local time strictly in the past
(`Δ_1^0 + T < ϑ * (d + (ϑ + 1) * S)`). -/
theorem counterexample_thm_sync_literal :
    let ϑ : ℝ := 111 / 100
    let d : ℝ := 1
    let u : ℝ := 0
    let P : ℝ := 4 - ϑ + ϑ ^ 2 - 3 * ϑ ^ 3
    let T : ℝ := ((ϑ ^ 2 + ϑ + 1) * 2 * (2 * ϑ - 1) * (2 * u + (ϑ ^ 2 - 1) * d)) / P +
      (ϑ + 1) * d - 2 * u
    let S : ℝ := (2 * (2 * ϑ - 1) * (u + (ϑ - 1) * d) + 2 * (ϑ - 1) * T) / (4 - 2 * ϑ - ϑ ^ 2)
    let Δ₁ : ℝ := (-S + (ϑ - 1) * S) / 2
    0 < P ∧
      T < (ϑ ^ 2 + ϑ + 1) * S + (ϑ + 1) * d - 2 * u ∧
      Δ₁ + T < ϑ * (d + (ϑ + 1) * S) := by
  dsimp only
  norm_num

end Papers.arxiv_2203_02553

end
