module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jungtaek Oh, "Run and Frequency quotas for
   q-binary trials", arXiv:2206.13053, https://arxiv.org/abs/2206.13053v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_13053.StochasticModel

/-!
# Longest-Run and Sooner/Later Waiting-Time Random Variables

Longest-run random variables ($L_n^{(1)}, L_n^{(0)}$), first hitting time infrastructure, and all
eight sooner/later waiting-time random variables with their directional decompositions for
Jungtaek Oh, *"Run and Frequency quotas for $q$-binary trials"* (`arXiv:2206.13053v1`).

## Main declarations

* `longestRun`, `longestSuccessRun`, `longestFailureRun`, `longestRun_eq_listLongestRun`,
  `hittingTime`, `directionalWaitingTime`
* Section 3 run-quota waiting times ($W_S, W_L$):
  `soonerRunWaitingTime`, `soonerRunSuccWaitingTime`, `soonerRunFailWaitingTime`,
  `laterRunWaitingTime`, `laterRunSuccWaitingTime`, `laterRunFailWaitingTime`
* Section 4.1 mixed waiting times ($\widehat{W}_S, \widehat{W}_L$):
  `soonerFreqSuccRunFailWaitingTime`, `soonerFreqSuccRunFailSuccWaitingTime`,
  `soonerFreqSuccRunFailFailWaitingTime`, `laterFreqSuccRunFailWaitingTime`,
  `laterFreqSuccRunFailSuccWaitingTime`, `laterFreqSuccRunFailFailWaitingTime`
* Section 4.2 mixed waiting times ($\widetilde{W}_S, \widetilde{W}_L$):
  `soonerRunSuccFreqFailWaitingTime`, `soonerRunSuccFreqFailSuccWaitingTime`,
  `soonerRunSuccFreqFailFailWaitingTime`, `laterRunSuccFreqFailWaitingTime`,
  `laterRunSuccFreqFailSuccWaitingTime`, `laterRunSuccFreqFailFailWaitingTime`
* Section 5 frequency-quota waiting times ($\overline{W}_S, \overline{W}_L$):
  `soonerFreqWaitingTime`, `soonerFreqSuccWaitingTime`, `soonerFreqFailWaitingTime`,
  `laterFreqWaitingTime`, `laterFreqSuccWaitingTime`, `laterFreqFailWaitingTime`,
  `soonerFreqWaitingTime_lt_add`

## Source correspondence

* `q-sooner_and_laterf_combine_2022-12-03.tex`
  (`arXiv:2206.13053v1`):
  - Section 1 benchmark (`0011110110`): `longestRun_ten_trial_example`.
  - Sections 3–5 waiting times ($W_S, W_L, \widehat{W}_S, \widehat{W}_L, \widetilde{W}_S,
    \widetilde{W}_L, \overline{W}_S, \overline{W}_L$):
    `soonerRunWaitingTime` through `laterFreqFailWaitingTime`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2206_13053

open Finset MeasureTheory ProbabilityTheory

/-! ### Longest run random variables and hitting-time infrastructure -/

section LongestRunAndHittingTime

/-- Longest contiguous run of symbol `b : Bool` within the first `n` trials `prefixWords n ω`. -/
def longestRun (b : Bool) (n : ℕ) (ω : ℕ → Bool) : ℕ :=
  ((Finset.Iic n).filter fun m ↦ List.replicate m b <:+: prefixWords n ω).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (Nat.zero_le n), List.nil_infix⟩⟩

lemma longestRun_def (b : Bool) (n : ℕ) (ω : ℕ → Bool) :
    longestRun b n ω =
      ((Finset.Iic n).filter fun m ↦ List.replicate m b <:+: prefixWords n ω).max'
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (Nat.zero_le n), List.nil_infix⟩⟩ := rfl

/-- Longest run of successes (`true`) in the first `n` trials ($L_n^{(1)}$). -/
def longestSuccessRun (n : ℕ) (ω : ℕ → Bool) : ℕ :=
  longestRun true n ω

lemma longestSuccessRun_def (n : ℕ) (ω : ℕ → Bool) :
    longestSuccessRun n ω = longestRun true n ω := rfl

/-- Longest run of failures (`false`) in the first `n` trials ($L_n^{(0)}$). -/
def longestFailureRun (n : ℕ) (ω : ℕ → Bool) : ℕ :=
  longestRun false n ω

lemma longestFailureRun_def (n : ℕ) (ω : ℕ → Bool) :
    longestFailureRun n ω = longestRun false n ω := rfl

/-- Fundamental characterization of `longestRun`: `k ≤ longestRun b n ω` if and only if `k`
consecutive `b`'s appear as a contiguous subword of `prefixWords n ω`. -/
theorem le_longestRun_iff {b : Bool} {n k : ℕ} {ω : ℕ → Bool} :
    k ≤ longestRun b n ω ↔ List.replicate k b <:+: prefixWords n ω := by
  constructor
  · intro hk
    have hmax_mem := Finset.max'_mem
      ((Finset.Iic n).filter fun m ↦ List.replicate m b <:+: prefixWords n ω)
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (Nat.zero_le n), List.nil_infix⟩⟩
    have hinf : List.replicate (longestRun b n ω) b <:+: prefixWords n ω :=
      (Finset.mem_filter.mp hmax_mem).2
    have hpre : List.replicate k b <+: List.replicate (longestRun b n ω) b := by
      rw [← Nat.add_sub_of_le hk, List.replicate_add]
      exact ⟨List.replicate (longestRun b n ω - k) b, rfl⟩
    exact hpre.isInfix.trans hinf
  · intro hinf
    have hk_le : k ≤ n := by
      have hlen := hinf.length_le
      simpa using hlen
    exact Finset.le_max' _ k (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hk_le, hinf⟩)

/-- `longestRun b n ω` agrees identically with `listLongestRun b` applied to `prefixWords n ω`. -/
theorem longestRun_eq_listLongestRun (b : Bool) (n : ℕ) (ω : ℕ → Bool) :
    longestRun b n ω = listLongestRun b (prefixWords n ω) :=
  le_antisymm
    (le_listLongestRun_iff.mpr (le_longestRun_iff.mp le_rfl))
    (le_longestRun_iff.mpr (le_listLongestRun_iff.mp le_rfl))

@[simp, grind =]
theorem longestRun_zero (b : Bool) (ω : ℕ → Bool) : longestRun b 0 ω = 0 := by
  apply Nat.eq_zero_of_le_zero
  have hmem := Finset.max'_mem
    ((Finset.Iic 0).filter fun m ↦ List.replicate m b <:+: prefixWords 0 ω)
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (Nat.zero_le 0), List.nil_infix⟩⟩
  exact Finset.mem_Iic.mp (Finset.mem_filter.mp hmem).1

@[simp, grind =]
theorem longestSuccessRun_zero (ω : ℕ → Bool) : longestSuccessRun 0 ω = 0 :=
  longestRun_zero true ω

@[simp, grind =]
theorem longestFailureRun_zero (ω : ℕ → Bool) : longestFailureRun 0 ω = 0 :=
  longestRun_zero false ω

theorem longestRun_le (b : Bool) (n : ℕ) (ω : ℕ → Bool) : longestRun b n ω ≤ n := by
  have hmem := Finset.max'_mem
    ((Finset.Iic n).filter fun m ↦ List.replicate m b <:+: prefixWords n ω)
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (Nat.zero_le n), List.nil_infix⟩⟩
  exact Finset.mem_Iic.mp (Finset.mem_filter.mp hmem).1

theorem monotone_longestRun (b : Bool) (ω : ℕ → Bool) : Monotone fun n ↦ longestRun b n ω := by
  refine monotone_nat_of_le_succ fun n ↦ le_longestRun_iff.mpr ?_
  rw [prefixWords_succ]
  rcases le_longestRun_iff.mp (le_refl (longestRun b n ω)) with ⟨s, t, hst⟩
  exact ⟨s, t ++ [ω n], by rw [← List.append_assoc, hst]⟩

theorem monotone_longestSuccessRun (ω : ℕ → Bool) : Monotone fun n ↦ longestSuccessRun n ω :=
  monotone_longestRun true ω

theorem monotone_longestFailureRun (ω : ℕ → Bool) : Monotone fun n ↦ longestFailureRun n ω :=
  monotone_longestRun false ω

private lemma replicate_infix_snoc_of_ne {m : ℕ} {b c : Bool} {w : List Bool} (hbc : c ≠ b)
    (h : List.replicate m b <:+: w ++ [c]) : List.replicate m b <:+: w := by
  rcases h with ⟨s, t, hst⟩
  cases t using List.reverseRecOn with
  | nil =>
    rw [List.append_nil] at hst
    cases m with
    | zero => exact List.nil_infix
    | succ m =>
      rw [List.replicate_succ', ← List.append_assoc] at hst
      have hlen : (s ++ List.replicate m b).length = w.length := by
        have h := congr_arg List.length hst
        simp only [List.length_append, List.length_singleton] at h ⊢
        exact Nat.add_right_cancel h
      obtain ⟨_, hcb⟩ := List.append_inj hst hlen
      simp only [List.cons.injEq, and_true] at hcb
      exact absurd hcb.symm hbc
  | append_singleton t' d _ =>
    have hst' : (s ++ List.replicate m b ++ t') ++ [d] = w ++ [c] := by
      simpa [List.append_assoc] using hst
    have hlen : (s ++ List.replicate m b ++ t').length = w.length := by
      have h := congr_arg List.length hst'
      simp only [List.length_append, List.length_singleton] at h ⊢
      exact Nat.add_right_cancel h
    obtain ⟨hw, _⟩ := List.append_inj hst' hlen
    exact ⟨s, t', hw⟩

/-- If trial `n` is not equal to `b`, the longest `b`-run does not increase at step `n + 1`. -/
theorem longestRun_succ_of_ne {b : Bool} {n : ℕ} {ω : ℕ → Bool} (h : ω n ≠ b) :
    longestRun b (n + 1) ω = longestRun b n ω := by
  apply le_antisymm
  · rw [le_longestRun_iff]
    have hinf := le_longestRun_iff.mp (le_refl (longestRun b (n + 1) ω))
    rw [prefixWords_succ] at hinf
    exact replicate_infix_snoc_of_ne h hinf
  · exact monotone_longestRun b ω (Nat.le_succ n)

theorem longestRun_le_count (b : Bool) (n : ℕ) (ω : ℕ → Bool) :
    longestRun b n ω ≤ (prefixWords n ω).count b := by
  rcases le_longestRun_iff.mp (le_refl (longestRun b n ω)) with ⟨s, t, hst⟩
  have hc : (prefixWords n ω).count b =
      (s ++ List.replicate (longestRun b n ω) b ++ t).count b := by rw [hst]
  rw [hc, List.count_append, List.count_append, List.count_replicate_self]
  omega

@[fun_prop]
theorem measurable_longestRun (b : Bool) (n : ℕ) : Measurable (longestRun b n) := by
  have heq : longestRun b n =
      (fun w : List Bool ↦
        ((Finset.Iic n).filter fun m ↦ List.replicate m b <:+: w).max'
          ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (Nat.zero_le n), List.nil_infix⟩⟩) ∘
        prefixWords n := rfl
  rw [heq]
  exact Measurable.of_discrete.comp (measurable_prefixWords n)

@[fun_prop]
theorem measurable_longestSuccessRun (n : ℕ) : Measurable (longestSuccessRun n) :=
  measurable_longestRun true n

@[fun_prop]
theorem measurable_longestFailureRun (n : ℕ) : Measurable (longestFailureRun n) :=
  measurable_longestRun false n

/-- Section 1 benchmark example (`0011110110` of length `10`): the longest failure run has length
$L_{10}^{(0)} = 2$ and the longest success run has length $L_{10}^{(1)} = 4$. -/
theorem longestRun_ten_trial_example :
    let w : List Bool := [false, false, true, true, true, true, false, true, true, false]
    let ω : ℕ → Bool := fun k ↦ w.getD k false
    longestFailureRun 10 ω = 2 ∧ longestSuccessRun 10 ω = 4 := by
  dsimp only
  have hpref : prefixWords 10
      (fun k ↦ [false, false, true, true, true, true, false, true, true, false].getD k false) =
      [false, false, true, true, true, true, false, true, true, false] := by decide
  rw [longestFailureRun_def, longestSuccessRun_def, longestRun_def, longestRun_def, hpref]
  decide

/-- First hitting time (valued in `ℕ∞`) of a step-indexed trajectory predicate `P n ω`. -/
noncomputable def hittingTime (P : ℕ → (ℕ → Bool) → Prop) (ω : ℕ → Bool) : ℕ∞ :=
  ⨅ n ∈ {n : ℕ | P n ω}, (n : ℕ∞)

lemma hittingTime_def (P : ℕ → (ℕ → Bool) → Prop) (ω : ℕ → Bool) :
    hittingTime P ω = ⨅ n ∈ {n : ℕ | P n ω}, (n : ℕ∞) := rfl

/-- Exact characterization of `{ω | hittingTime P ω = (n : ℕ∞)}`: `P` holds at step `n` and fails
at all strictly earlier steps `m < n`. -/
theorem hittingTime_eq_natCast_iff {P : ℕ → (ℕ → Bool) → Prop} {ω : ℕ → Bool} {n : ℕ} :
    hittingTime P ω = (n : ℕ∞) ↔ P n ω ∧ ∀ m < n, ¬ P m ω := by
  have heq : hittingTime P ω = ⨅ m : {m : ℕ // P m ω}, (m.1 : ℕ∞) := by
    rw [hittingTime_def, iInf_subtype]
    rfl
  rw [heq, ENat.iInf_eq_natCast_iff]
  constructor
  · rintro ⟨⟨⟨k, hk⟩, hkn⟩, hle⟩
    have hkn' : k = n := Nat.cast_injective hkn
    subst hkn'
    refine ⟨hk, fun m hm hpm ↦ ?_⟩
    have hnm : (k : ℕ∞) ≤ (m : ℕ∞) := hle ⟨m, hpm⟩
    exact Nat.not_le.mpr hm (Nat.cast_le.mp hnm)
  · rintro ⟨hpn, hlt⟩
    refine ⟨⟨⟨n, hpn⟩, rfl⟩, fun ⟨m, hpm⟩ ↦ ?_⟩
    exact Nat.cast_le.mpr (not_lt.mp fun hmn ↦ hlt m hmn hpm)

/-- Monotone-predicate simplification of `hittingTime_eq_natCast_iff`: if `P` is monotone in `n`,
then for `1 ≤ n`, `hittingTime P ω = n` iff `P n ω ∧ ¬ P (n - 1) ω`. -/
theorem hittingTime_eq_natCast_iff_of_monotone {P : ℕ → (ℕ → Bool) → Prop} {ω : ℕ → Bool}
    (hmono : ∀ ⦃a b : ℕ⦄, a ≤ b → P a ω → P b ω) {n : ℕ} (hn : 1 ≤ n) :
    hittingTime P ω = (n : ℕ∞) ↔ P n ω ∧ ¬ P (n - 1) ω := by
  rw [hittingTime_eq_natCast_iff]
  refine ⟨fun ⟨hpn, hlt⟩ ↦ ⟨hpn, hlt (n - 1) (by omega)⟩,
    fun ⟨hpn, hnot⟩ ↦ ⟨hpn, fun m hm hpm ↦ ?_⟩⟩
  exact hnot (hmono (by omega) hpm)

@[simp]
theorem hittingTime_ne_zero_of_not_zero {P : ℕ → (ℕ → Bool) → Prop} {ω : ℕ → Bool}
    (h0 : ¬ P 0 ω) : hittingTime P ω ≠ 0 := by
  intro h
  have h' : hittingTime P ω = ((0 : ℕ) : ℕ∞) := h
  exact h0 (hittingTime_eq_natCast_iff.mp h').1

private lemma measurableSet_preimage_enat {f : (ℕ → Bool) → ℕ∞}
    (hnat : ∀ n : ℕ, MeasurableSet {ω | f ω = (n : ℕ∞)}) :
    Measurable f := by
  classical
  refine measurable_to_countable' fun x ↦ ?_
  cases x with
  | top =>
    have hcompl : f ⁻¹' {(⊤ : ℕ∞)} = (⋃ n : ℕ, {ω | f ω = (n : ℕ∞)})ᶜ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion,
        not_exists]
      cases h : f ω with
      | top => simp [h]
      | coe k => simp [h]
    rw [hcompl]
    exact (MeasurableSet.iUnion hnat).compl
  | coe n =>
    exact hnat n

@[fun_prop]
theorem measurable_hittingTime {P : ℕ → (ℕ → Bool) → Prop}
    (hP : ∀ n, MeasurableSet {ω | P n ω}) :
    Measurable (hittingTime P) := by
  refine measurableSet_preimage_enat fun n ↦ ?_
  have heq : {ω | hittingTime P ω = (n : ℕ∞)} =
      {ω | P n ω} ∩ ⋂ m ∈ Finset.range n, {ω | P m ω}ᶜ := by
    ext ω
    simp [hittingTime_eq_natCast_iff]
  rw [heq]
  exact (hP n).inter (MeasurableSet.biInter (Finset.range n).countable_toSet fun m _ ↦ (hP m).compl)

end LongestRunAndHittingTime

/-! ### Abstract quota-pair waiting-time engine and the 8 sooner/later waiting times -/

section QuotaWaitingTimes

/-- A monotone one-step-activated quota predicate for symbol `b`: false at `0`, monotone in `n`,
incapable of activating on a step `ω n ≠ b`, and requiring at least `k` occurrences of `b`. -/
private def IsMonotoneQuotaEvent (b : Bool) (k : ℕ) (Q : ℕ → (ℕ → Bool) → Prop) : Prop :=
  (∀ ω, ¬ Q 0 ω) ∧
  (∀ ω ⦃m n : ℕ⦄, m ≤ n → Q m ω → Q n ω) ∧
  (∀ ω n, ω n ≠ b → Q (n + 1) ω → Q n ω) ∧
  (∀ ω n, Q n ω → k ≤ (prefixWords n ω).count b)

private lemma measurableSet_le_const {f : (ℕ → Bool) → ℕ} (hf : Measurable f) (k : ℕ) :
    MeasurableSet {ω | k ≤ f ω} := by
  change MeasurableSet (f ⁻¹' Set.Ici k)
  exact hf (DiscreteMeasurableSpace.forall_measurableSet _)

private lemma quotaRun {b : Bool} {k : ℕ} (hk : 1 ≤ k) :
    IsMonotoneQuotaEvent b k (fun n ω ↦ k ≤ longestRun b n ω) := by
  dsimp only [IsMonotoneQuotaEvent]
  exact ⟨fun _ ↦ by simp; omega,
    fun ω _ _ hmn h ↦ h.trans (monotone_longestRun b ω hmn),
    fun _ _ hne h ↦ by rwa [longestRun_succ_of_ne hne] at h,
    fun ω n h ↦ h.trans (longestRun_le_count b n ω)⟩

private lemma quotaCnt {b : Bool} {k : ℕ} (hk : 1 ≤ k) :
    IsMonotoneQuotaEvent b k (fun n ω ↦ k ≤ (prefixWords n ω).count b) := by
  dsimp only [IsMonotoneQuotaEvent]
  exact ⟨fun _ ↦ by simp; omega,
    fun ω m n hmn h ↦ by
      rw [← Nat.add_sub_of_le hmn, prefixWords_add, List.count_append]; omega,
    fun ω n hne h ↦ by
      rw [prefixWords_succ, List.count_append, List.count_singleton] at h
      have hbeq : (ω n == b) = false := beq_false_of_ne hne
      rw [hbeq] at h
      simpa using h,
    fun _ _ h ↦ h⟩

/-- Restricts a `ℕ∞`-valued waiting time `W` to the directional event where `Cond n ω` holds at
the hitting step `W ω = n`, returning `⊤` otherwise. -/
noncomputable def directionalWaitingTime
    (W : (ℕ → Bool) → ℕ∞) (Cond : ℕ → (ℕ → Bool) → Prop) (ω : ℕ → Bool) : ℕ∞ :=
  by classical exact ENat.recTopCoe ⊤ (fun n ↦ if Cond n ω then (n : ℕ∞) else ⊤) (W ω)

/-- Finite-value characterization of `directionalWaitingTime`: it equals `(n : ℕ∞)` if and only if
`W ω = (n : ℕ∞)` and `Cond n ω` holds. -/
theorem directionalWaitingTime_eq_natCast_iff
    {W : (ℕ → Bool) → ℕ∞} {Cond : ℕ → (ℕ → Bool) → Prop} {ω : ℕ → Bool} {n : ℕ} :
    directionalWaitingTime W Cond ω = (n : ℕ∞) ↔ W ω = (n : ℕ∞) ∧ Cond n ω := by
  classical
  unfold directionalWaitingTime
  cases hW : W ω with
  | top => simp
  | coe m =>
    simp only [ENat.recTopCoe_natCast]
    by_cases hc : Cond m ω
    · simp only [hc, ↓reduceIte, Nat.cast_inj]
      exact ⟨fun h ↦ ⟨h ▸ rfl, h ▸ hc⟩, fun ⟨h, _⟩ ↦ h⟩
    · simp only [hc, ↓reduceIte, ENat.top_ne_natCast, false_iff, not_and]
      rintro ⟨⟩
      exact hc

private lemma measurable_directionalWaitingTime
    {W : (ℕ → Bool) → ℕ∞} (hW : Measurable W)
    {Cond : ℕ → (ℕ → Bool) → Prop} (hCond : ∀ n, MeasurableSet {ω | Cond n ω}) :
    Measurable (directionalWaitingTime W Cond) := by
  refine measurableSet_preimage_enat fun n ↦ ?_
  have heq : {ω | directionalWaitingTime W Cond ω = (n : ℕ∞)} =
      (W ⁻¹' {(n : ℕ∞)}) ∩ {ω | Cond n ω} := by
    ext ω
    exact directionalWaitingTime_eq_natCast_iff
  rw [heq]
  exact (hW (.singleton _)).inter (hCond n)

private lemma sooner_directional_props {k₁ k₂ : ℕ}
    {Q₁ Q₂ : ℕ → (ℕ → Bool) → Prop}
    (hQ₁ : IsMonotoneQuotaEvent true k₁ Q₁) (hQ₂ : IsMonotoneQuotaEvent false k₂ Q₂) :
    let WS := hittingTime (fun n ω ↦ Q₁ n ω ∨ Q₂ n ω)
    let WS1 := directionalWaitingTime WS Q₁
    let WS0 := directionalWaitingTime WS Q₂
    (∀ n : ℕ, Disjoint {ω | WS1 ω = (n : ℕ∞)} {ω | WS0 ω = (n : ℕ∞)}) ∧
    (∀ n : ℕ, {ω | WS ω = (n : ℕ∞)} = {ω | WS1 ω = (n : ℕ∞)} ∪ {ω | WS0 ω = (n : ℕ∞)}) ∧
    (∀ (n : ℕ) ω, WS ω = (n : ℕ∞) → min k₁ k₂ ≤ n) ∧
    (∀ (n : ℕ) ω, 1 ≤ n →
      (WS1 ω = (n : ℕ∞) ↔
        ¬ Q₁ (n - 1) ω ∧ ¬ Q₂ (n - 1) ω ∧ Q₁ n ω ∧ ¬ Q₂ n ω ∧ ω (n - 1) = true)) ∧
    (∀ (n : ℕ) ω, 1 ≤ n →
      (WS0 ω = (n : ℕ∞) ↔
        ¬ Q₁ (n - 1) ω ∧ ¬ Q₂ (n - 1) ω ∧ ¬ Q₁ n ω ∧ Q₂ n ω ∧ ω (n - 1) = false)) := by
  intro WS WS1 WS0
  obtain ⟨hQ₁_zero, hQ₁_mono, hQ₁_step, hQ₁_cnt⟩ := hQ₁
  obtain ⟨hQ₂_zero, hQ₂_mono, hQ₂_step, hQ₂_cnt⟩ := hQ₂
  have hmono_or : ∀ ω ⦃a b : ℕ⦄, a ≤ b → (Q₁ a ω ∨ Q₂ a ω) → (Q₁ b ω ∨ Q₂ b ω) :=
    fun ω a b hab h ↦ h.elim (fun h1 ↦ Or.inl (hQ₁_mono ω hab h1))
      (fun h2 ↦ Or.inr (hQ₂_mono ω hab h2))
  have h0_or : ∀ ω, ¬ (Q₁ 0 ω ∨ Q₂ 0 ω) := fun ω h ↦ h.elim (hQ₁_zero ω) (hQ₂_zero ω)
  have hn_pos : ∀ {n : ℕ} {ω : ℕ → Bool}, WS ω = (n : ℕ∞) → 1 ≤ n := by
    intro n ω hW
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact absurd hW (hittingTime_ne_zero_of_not_zero (h0_or ω))
    · exact hpos
  have hWS1_char : ∀ (n : ℕ) ω, 1 ≤ n →
      (WS1 ω = (n : ℕ∞) ↔
        ¬ Q₁ (n - 1) ω ∧ ¬ Q₂ (n - 1) ω ∧ Q₁ n ω ∧ ¬ Q₂ n ω ∧ ω (n - 1) = true) := by
    intro n ω hn
    rw [directionalWaitingTime_eq_natCast_iff,
      hittingTime_eq_natCast_iff_of_monotone (hmono_or ω) hn]
    have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    constructor
    · rintro ⟨⟨_, hnot⟩, hQ1n⟩
      have hn1 : ¬ Q₁ (n - 1) ω := fun h ↦ hnot (Or.inl h)
      have hn2 : ¬ Q₂ (n - 1) ω := fun h ↦ hnot (Or.inr h)
      have htrue : ω (n - 1) = true := by
        by_contra hne
        exact hn1 (hQ₁_step ω (n - 1) hne (hn_eq ▸ hQ1n))
      have hnotQ2n : ¬ Q₂ n ω := by
        intro hQ2n
        have hne_false : ω (n - 1) ≠ false := by rw [htrue]; decide
        exact hn2 (hQ₂_step ω (n - 1) hne_false (hn_eq ▸ hQ2n))
      exact ⟨hn1, hn2, hQ1n, hnotQ2n, htrue⟩
    · rintro ⟨hn1, hn2, hQ1n, _, _⟩
      exact ⟨⟨Or.inl hQ1n, fun h ↦ h.elim hn1 hn2⟩, hQ1n⟩
  have hWS0_char : ∀ (n : ℕ) ω, 1 ≤ n →
      (WS0 ω = (n : ℕ∞) ↔
        ¬ Q₁ (n - 1) ω ∧ ¬ Q₂ (n - 1) ω ∧ ¬ Q₁ n ω ∧ Q₂ n ω ∧ ω (n - 1) = false) := by
    intro n ω hn
    rw [directionalWaitingTime_eq_natCast_iff,
      hittingTime_eq_natCast_iff_of_monotone (hmono_or ω) hn]
    have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    constructor
    · rintro ⟨⟨_, hnot⟩, hQ2n⟩
      have hn1 : ¬ Q₁ (n - 1) ω := fun h ↦ hnot (Or.inl h)
      have hn2 : ¬ Q₂ (n - 1) ω := fun h ↦ hnot (Or.inr h)
      have hfalse : ω (n - 1) = false := by
        by_contra hne
        exact hn2 (hQ₂_step ω (n - 1) hne (hn_eq ▸ hQ2n))
      have hnotQ1n : ¬ Q₁ n ω := by
        intro hQ1n
        have hne_true : ω (n - 1) ≠ true := by rw [hfalse]; decide
        exact hn1 (hQ₁_step ω (n - 1) hne_true (hn_eq ▸ hQ1n))
      exact ⟨hn1, hn2, hnotQ1n, hQ2n, hfalse⟩
    · rintro ⟨hn1, hn2, _, hQ2n, _⟩
      exact ⟨⟨Or.inr hQ2n, fun h ↦ h.elim hn1 hn2⟩, hQ2n⟩
  refine ⟨?_, ?_, ?_, hWS1_char, hWS0_char⟩
  · intro n
    refine Set.disjoint_left.mpr fun ω h1 h0 ↦ ?_
    have h1' : WS ω = (n : ℕ∞) ∧ Q₁ n ω := directionalWaitingTime_eq_natCast_iff.mp h1
    have hn := hn_pos h1'.1
    have ht := ((hWS1_char n ω hn).mp h1).2.2.2.2
    have hf := ((hWS0_char n ω hn).mp h0).2.2.2.2
    rw [ht] at hf
    cases hf
  · intro n
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    rw [directionalWaitingTime_eq_natCast_iff, directionalWaitingTime_eq_natCast_iff]
    constructor
    · intro hW
      have hW' : hittingTime (fun m ω' ↦ Q₁ m ω' ∨ Q₂ m ω') ω = (n : ℕ∞) := hW
      have hor := (hittingTime_eq_natCast_iff.mp hW').1
      exact hor.elim (fun h1 ↦ Or.inl ⟨hW, h1⟩) (fun h2 ↦ Or.inr ⟨hW, h2⟩)
    · rintro (⟨hW, _⟩ | ⟨hW, _⟩) <;> exact hW
  · intro n ω hW
    have hW' : hittingTime (fun m ω' ↦ Q₁ m ω' ∨ Q₂ m ω') ω = (n : ℕ∞) := hW
    have hor := (hittingTime_eq_natCast_iff.mp hW').1
    have hsum := successCount_add_failureCount n ω
    rw [successCount_def, failureCount_def] at hsum
    rcases hor with h1 | h2
    · have hk1 := hQ₁_cnt ω n h1
      omega
    · have hk2 := hQ₂_cnt ω n h2
      omega

private lemma later_directional_props {k₁ k₂ : ℕ}
    {Q₁ Q₂ : ℕ → (ℕ → Bool) → Prop}
    (hQ₁ : IsMonotoneQuotaEvent true k₁ Q₁) (hQ₂ : IsMonotoneQuotaEvent false k₂ Q₂) :
    let WL := hittingTime (fun n ω ↦ Q₁ n ω ∧ Q₂ n ω)
    let WL1 := directionalWaitingTime WL (fun n ω ↦ 1 ≤ n ∧ ¬ Q₁ (n - 1) ω ∧ Q₂ (n - 1) ω)
    let WL0 := directionalWaitingTime WL (fun n ω ↦ 1 ≤ n ∧ Q₁ (n - 1) ω ∧ ¬ Q₂ (n - 1) ω)
    (∀ n : ℕ, Disjoint {ω | WL1 ω = (n : ℕ∞)} {ω | WL0 ω = (n : ℕ∞)}) ∧
    (∀ n : ℕ, {ω | WL ω = (n : ℕ∞)} = {ω | WL1 ω = (n : ℕ∞)} ∪ {ω | WL0 ω = (n : ℕ∞)}) ∧
    (∀ (n : ℕ) ω, WL ω = (n : ℕ∞) → k₁ + k₂ ≤ n) ∧
    (∀ (n : ℕ) ω, 1 ≤ n →
      (WL1 ω = (n : ℕ∞) ↔
        ¬ Q₁ (n - 1) ω ∧ Q₂ (n - 1) ω ∧ Q₁ n ω ∧ Q₂ n ω ∧ ω (n - 1) = true)) ∧
    (∀ (n : ℕ) ω, 1 ≤ n →
      (WL0 ω = (n : ℕ∞) ↔
        Q₁ (n - 1) ω ∧ ¬ Q₂ (n - 1) ω ∧ Q₁ n ω ∧ Q₂ n ω ∧ ω (n - 1) = false)) := by
  intro WL WL1 WL0
  obtain ⟨hQ₁_zero, hQ₁_mono, hQ₁_step, hQ₁_cnt⟩ := hQ₁
  obtain ⟨_, hQ₂_mono, hQ₂_step, hQ₂_cnt⟩ := hQ₂
  have hmono_and : ∀ ω ⦃a b : ℕ⦄, a ≤ b → (Q₁ a ω ∧ Q₂ a ω) → (Q₁ b ω ∧ Q₂ b ω) :=
    fun ω a b hab ⟨h1, h2⟩ ↦ ⟨hQ₁_mono ω hab h1, hQ₂_mono ω hab h2⟩
  have h0_and : ∀ ω, ¬ (Q₁ 0 ω ∧ Q₂ 0 ω) := fun ω ⟨h1, _⟩ ↦ hQ₁_zero ω h1
  have hn_pos : ∀ {n : ℕ} {ω : ℕ → Bool}, WL ω = (n : ℕ∞) → 1 ≤ n := by
    intro n ω hW
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact absurd hW (hittingTime_ne_zero_of_not_zero (h0_and ω))
    · exact hpos
  have hWL1_char : ∀ (n : ℕ) ω, 1 ≤ n →
      (WL1 ω = (n : ℕ∞) ↔ ¬ Q₁ (n - 1) ω ∧ Q₂ (n - 1) ω ∧ Q₁ n ω ∧ Q₂ n ω ∧ ω (n - 1) = true) := by
    intro n ω hn
    rw [directionalWaitingTime_eq_natCast_iff,
      hittingTime_eq_natCast_iff_of_monotone (hmono_and ω) hn]
    have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    constructor
    · rintro ⟨⟨⟨hQ1n, hQ2n⟩, _⟩, ⟨_, hn1, hQ2prev⟩⟩
      have htrue : ω (n - 1) = true := by
        by_contra hne
        exact hn1 (hQ₁_step ω (n - 1) hne (hn_eq ▸ hQ1n))
      exact ⟨hn1, hQ2prev, hQ1n, hQ2n, htrue⟩
    · rintro ⟨hn1, hQ2prev, hQ1n, hQ2n, _⟩
      exact ⟨⟨⟨hQ1n, hQ2n⟩, fun ⟨h1, _⟩ ↦ hn1 h1⟩, ⟨hn, hn1, hQ2prev⟩⟩
  have hWL0_char : ∀ (n : ℕ) ω, 1 ≤ n →
      (WL0 ω = (n : ℕ∞) ↔ Q₁ (n - 1) ω ∧ ¬ Q₂ (n - 1) ω ∧ Q₁ n ω ∧ Q₂ n ω ∧ ω (n - 1) = false) := by
    intro n ω hn
    rw [directionalWaitingTime_eq_natCast_iff,
      hittingTime_eq_natCast_iff_of_monotone (hmono_and ω) hn]
    have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    constructor
    · rintro ⟨⟨⟨hQ1n, hQ2n⟩, _⟩, ⟨_, hQ1prev, hn2⟩⟩
      have hfalse : ω (n - 1) = false := by
        by_contra hne
        exact hn2 (hQ₂_step ω (n - 1) hne (hn_eq ▸ hQ2n))
      exact ⟨hQ1prev, hn2, hQ1n, hQ2n, hfalse⟩
    · rintro ⟨hQ1prev, hn2, hQ1n, hQ2n, _⟩
      exact ⟨⟨⟨hQ1n, hQ2n⟩, fun ⟨_, h2⟩ ↦ hn2 h2⟩, ⟨hn, hQ1prev, hn2⟩⟩
  refine ⟨?_, ?_, ?_, hWL1_char, hWL0_char⟩
  · intro n
    refine Set.disjoint_left.mpr fun ω h1 h0 ↦ ?_
    have h1' := directionalWaitingTime_eq_natCast_iff.mp h1
    have hn := hn_pos h1'.1
    exact ((hWL1_char n ω hn).mp h1).1 ((hWL0_char n ω hn).mp h0).1
  · intro n
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    rw [directionalWaitingTime_eq_natCast_iff, directionalWaitingTime_eq_natCast_iff]
    constructor
    · intro hW
      have hW' : hittingTime (fun m ω' ↦ Q₁ m ω' ∧ Q₂ m ω') ω = (n : ℕ∞) := hW
      have hn := hn_pos hW'
      have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
      obtain ⟨⟨hQ1n, hQ2n⟩, hnot⟩ :=
        (hittingTime_eq_natCast_iff_of_monotone (hmono_and ω) hn).mp hW'
      cases hb : ω (n - 1)
      · right
        have hQ1prev : Q₁ (n - 1) ω :=
          hQ₁_step ω (n - 1) (by rw [hb]; decide) (hn_eq ▸ hQ1n)
        have hn2 : ¬ Q₂ (n - 1) ω := fun h2 ↦ hnot ⟨hQ1prev, h2⟩
        exact ⟨hW, hn, hQ1prev, hn2⟩
      · left
        have hQ2prev : Q₂ (n - 1) ω :=
          hQ₂_step ω (n - 1) (by rw [hb]; decide) (hn_eq ▸ hQ2n)
        have hn1 : ¬ Q₁ (n - 1) ω := fun h1 ↦ hnot ⟨h1, hQ2prev⟩
        exact ⟨hW, hn, hn1, hQ2prev⟩
    · rintro (⟨hW, _⟩ | ⟨hW, _⟩) <;> exact hW
  · intro n ω hW
    have hW' : hittingTime (fun m ω' ↦ Q₁ m ω' ∧ Q₂ m ω') ω = (n : ℕ∞) := hW
    obtain ⟨h1, h2⟩ := (hittingTime_eq_natCast_iff.mp hW').1
    have hk1 := hQ₁_cnt ω n h1
    have hk2 := hQ₂_cnt ω n h2
    have hsum := successCount_add_failureCount n ω
    rw [successCount_def, failureCount_def] at hsum
    omega


private lemma real_union_of_disjoint_waiting {μ : Measure (ℕ → Bool)} [IsFiniteMeasure μ]
    {W W1 W0 : (ℕ → Bool) → ℕ∞} (hW0 : Measurable W0) {n : ℕ}
    (hdisj : Disjoint {ω | W1 ω = (n : ℕ∞)} {ω | W0 ω = (n : ℕ∞)})
    (hunion : {ω | W ω = (n : ℕ∞)} = {ω | W1 ω = (n : ℕ∞)} ∪ {ω | W0 ω = (n : ℕ∞)}) :
    μ.real {ω | W ω = (n : ℕ∞)} =
      μ.real {ω | W1 ω = (n : ℕ∞)} + μ.real {ω | W0 ω = (n : ℕ∞)} := by
  rw [hunion]
  exact measureReal_union hdisj (hW0 (.singleton _))

private lemma measurable_sooner_pair {Q₁ Q₂ : ℕ → (ℕ → Bool) → Prop}
    (hQ₁ : ∀ n, MeasurableSet {ω | Q₁ n ω}) (hQ₂ : ∀ n, MeasurableSet {ω | Q₂ n ω}) :
    Measurable (hittingTime fun n ω ↦ Q₁ n ω ∨ Q₂ n ω) :=
  measurable_hittingTime fun n ↦ (hQ₁ n).union (hQ₂ n)

private lemma measurable_later_pair {Q₁ Q₂ : ℕ → (ℕ → Bool) → Prop}
    (hQ₁ : ∀ n, MeasurableSet {ω | Q₁ n ω}) (hQ₂ : ∀ n, MeasurableSet {ω | Q₂ n ω}) :
    Measurable (hittingTime fun n ω ↦ Q₁ n ω ∧ Q₂ n ω) :=
  measurable_hittingTime fun n ↦ (hQ₁ n).inter (hQ₂ n)

private lemma measurable_later_dir {Q₁ Q₂ : ℕ → (ℕ → Bool) → Prop}
    (hQ₁ : ∀ n, MeasurableSet {ω | Q₁ n ω}) (hQ₂ : ∀ n, MeasurableSet {ω | Q₂ n ω}) :
    Measurable (directionalWaitingTime (hittingTime fun n ω ↦ Q₁ n ω ∧ Q₂ n ω)
      (fun n ω ↦ 1 ≤ n ∧ ¬ Q₁ (n - 1) ω ∧ Q₂ (n - 1) ω)) ∧
    Measurable (directionalWaitingTime (hittingTime fun n ω ↦ Q₁ n ω ∧ Q₂ n ω)
      (fun n ω ↦ 1 ≤ n ∧ Q₁ (n - 1) ω ∧ ¬ Q₂ (n - 1) ω)) := by
  have hW := measurable_later_pair hQ₁ hQ₂
  refine ⟨measurable_directionalWaitingTime hW fun n ↦ ?_,
    measurable_directionalWaitingTime hW fun n ↦ ?_⟩
  · exact (MeasurableSet.const (1 ≤ n)).inter ((hQ₁ (n - 1)).compl.inter (hQ₂ (n - 1)))
  · exact (MeasurableSet.const (1 ≤ n)).inter ((hQ₁ (n - 1)).inter (hQ₂ (n - 1)).compl)

/-! #### 1. Section 3: Run quotas on both successes and failures (`soonerRun*`, `laterRun*`) -/

/-- Section 3 sooner run-quota waiting time $W_S$: first trial at which either
a run of `k₁` consecutive successes or a run of `k₂` consecutive failures has occurred. -/
noncomputable def soonerRunWaitingTime (k₁ k₂ : ℕ) : (ℕ → Bool) → ℕ∞ :=
  hittingTime fun n ω ↦ k₁ ≤ longestSuccessRun n ω ∨ k₂ ≤ longestFailureRun n ω

/-- Directional success-first component $W_S^{(1)}$ of `soonerRunWaitingTime`. -/
noncomputable def soonerRunSuccWaitingTime (k₁ k₂ : ℕ) : (ℕ → Bool) → ℕ∞ :=
  directionalWaitingTime (soonerRunWaitingTime k₁ k₂) (fun n ω ↦ k₁ ≤ longestSuccessRun n ω)

/-- Directional failure-first component $W_S^{(0)}$ of `soonerRunWaitingTime`. -/
noncomputable def soonerRunFailWaitingTime (k₁ k₂ : ℕ) : (ℕ → Bool) → ℕ∞ :=
  directionalWaitingTime (soonerRunWaitingTime k₁ k₂) (fun n ω ↦ k₂ ≤ longestFailureRun n ω)

/-- Section 3 later run-quota waiting time $W_L$: first trial at which both a
run of `k₁` consecutive successes and a run of `k₂` consecutive failures have occurred. -/
noncomputable def laterRunWaitingTime (k₁ k₂ : ℕ) : (ℕ → Bool) → ℕ∞ :=
  hittingTime fun n ω ↦ k₁ ≤ longestSuccessRun n ω ∧ k₂ ≤ longestFailureRun n ω

/-- Directional success-second component $W_L^{(1)}$ of `laterRunWaitingTime`. -/
noncomputable def laterRunSuccWaitingTime (k₁ k₂ : ℕ) : (ℕ → Bool) → ℕ∞ :=
  directionalWaitingTime (laterRunWaitingTime k₁ k₂)
    (fun n ω ↦ 1 ≤ n ∧ ¬ (k₁ ≤ longestSuccessRun (n - 1) ω) ∧ k₂ ≤ longestFailureRun (n - 1) ω)

/-- Directional failure-second component $W_L^{(0)}$ of `laterRunWaitingTime`. -/
noncomputable def laterRunFailWaitingTime (k₁ k₂ : ℕ) : (ℕ → Bool) → ℕ∞ :=
  directionalWaitingTime (laterRunWaitingTime k₁ k₂)
    (fun n ω ↦ 1 ≤ n ∧ k₁ ≤ longestSuccessRun (n - 1) ω ∧ ¬ (k₂ ≤ longestFailureRun (n - 1) ω))

@[fun_prop]
theorem measurable_soonerRunWaitingTime (k₁ k₂ : ℕ) : Measurable (soonerRunWaitingTime k₁ k₂) :=
  measurable_sooner_pair (fun n ↦ measurableSet_le_const (measurable_longestSuccessRun n) k₁)
    (fun n ↦ measurableSet_le_const (measurable_longestFailureRun n) k₂)

@[fun_prop]
theorem measurable_soonerRunSuccWaitingTime (k₁ k₂ : ℕ) :
    Measurable (soonerRunSuccWaitingTime k₁ k₂) :=
  measurable_directionalWaitingTime (measurable_soonerRunWaitingTime k₁ k₂) fun n ↦
    measurableSet_le_const (measurable_longestSuccessRun n) k₁

@[fun_prop]
theorem measurable_soonerRunFailWaitingTime (k₁ k₂ : ℕ) :
    Measurable (soonerRunFailWaitingTime k₁ k₂) :=
  measurable_directionalWaitingTime (measurable_soonerRunWaitingTime k₁ k₂) fun n ↦
    measurableSet_le_const (measurable_longestFailureRun n) k₂

@[fun_prop]
theorem measurable_laterRunWaitingTime (k₁ k₂ : ℕ) : Measurable (laterRunWaitingTime k₁ k₂) :=
  measurable_later_pair (fun n ↦ measurableSet_le_const (measurable_longestSuccessRun n) k₁)
    (fun n ↦ measurableSet_le_const (measurable_longestFailureRun n) k₂)

@[fun_prop]
theorem measurable_laterRunSuccWaitingTime (k₁ k₂ : ℕ) :
    Measurable (laterRunSuccWaitingTime k₁ k₂) :=
  (measurable_later_dir (fun n ↦ measurableSet_le_const (measurable_longestSuccessRun n) k₁)
    (fun n ↦ measurableSet_le_const (measurable_longestFailureRun n) k₂)).1

@[fun_prop]
theorem measurable_laterRunFailWaitingTime (k₁ k₂ : ℕ) :
    Measurable (laterRunFailWaitingTime k₁ k₂) :=
  (measurable_later_dir (fun n ↦ measurableSet_le_const (measurable_longestSuccessRun n) k₁)
    (fun n ↦ measurableSet_le_const (measurable_longestFailureRun n) k₂)).2

theorem disjoint_soonerRunWaitingTime {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (n : ℕ) :
    Disjoint {ω | soonerRunSuccWaitingTime k₁ k₂ ω = (n : ℕ∞)}
      {ω | soonerRunFailWaitingTime k₁ k₂ ω = (n : ℕ∞)} :=
  (sooner_directional_props (quotaRun hk₁) (quotaRun hk₂)).1 n

theorem setOf_soonerRunWaitingTime_eq_union {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (n : ℕ) :
    {ω | soonerRunWaitingTime k₁ k₂ ω = (n : ℕ∞)} =
      {ω | soonerRunSuccWaitingTime k₁ k₂ ω = (n : ℕ∞)} ∪
        {ω | soonerRunFailWaitingTime k₁ k₂ ω = (n : ℕ∞)} :=
  (sooner_directional_props (quotaRun hk₁) (quotaRun hk₂)).2.1 n

theorem qBinaryMeasure_real_soonerRunWaitingTime_eq_add {q θ : ℝ} {k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (n : ℕ) :
    (qBinaryMeasure q θ).real {ω | soonerRunWaitingTime k₁ k₂ ω = (n : ℕ∞)} =
      (qBinaryMeasure q θ).real {ω | soonerRunSuccWaitingTime k₁ k₂ ω = (n : ℕ∞)} +
        (qBinaryMeasure q θ).real {ω | soonerRunFailWaitingTime k₁ k₂ ω = (n : ℕ∞)} :=
  real_union_of_disjoint_waiting (measurable_soonerRunFailWaitingTime k₁ k₂)
    (disjoint_soonerRunWaitingTime hk₁ hk₂ n) (setOf_soonerRunWaitingTime_eq_union hk₁ hk₂ n)

theorem min_le_of_soonerRunWaitingTime_eq {k₁ k₂ n : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    {ω : ℕ → Bool} (h : soonerRunWaitingTime k₁ k₂ ω = (n : ℕ∞)) : min k₁ k₂ ≤ n :=
  (sooner_directional_props (quotaRun hk₁) (quotaRun hk₂)).2.2.1 n ω h

theorem soonerRunSuccWaitingTime_eq_natCast_iff {k₁ k₂ n : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : 1 ≤ n) (ω : ℕ → Bool) :
    soonerRunSuccWaitingTime k₁ k₂ ω = (n : ℕ∞) ↔
      longestSuccessRun (n - 1) ω < k₁ ∧ longestFailureRun (n - 1) ω < k₂ ∧
        k₁ ≤ longestSuccessRun n ω ∧ longestFailureRun n ω < k₂ ∧ ω (n - 1) = true := by
  simpa only [soonerRunSuccWaitingTime, soonerRunWaitingTime, longestSuccessRun_def,
    longestFailureRun_def, not_le] using
    (sooner_directional_props (quotaRun hk₁) (quotaRun hk₂)).2.2.2.1 n ω hn

theorem soonerRunFailWaitingTime_eq_natCast_iff {k₁ k₂ n : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : 1 ≤ n) (ω : ℕ → Bool) :
    soonerRunFailWaitingTime k₁ k₂ ω = (n : ℕ∞) ↔
      longestSuccessRun (n - 1) ω < k₁ ∧ longestFailureRun (n - 1) ω < k₂ ∧
        longestSuccessRun n ω < k₁ ∧ k₂ ≤ longestFailureRun n ω ∧ ω (n - 1) = false := by
  simpa only [soonerRunFailWaitingTime, soonerRunWaitingTime, longestSuccessRun_def,
    longestFailureRun_def, not_le] using
    (sooner_directional_props (quotaRun hk₁) (quotaRun hk₂)).2.2.2.2 n ω hn

theorem disjoint_laterRunWaitingTime {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (n : ℕ) :
    Disjoint {ω | laterRunSuccWaitingTime k₁ k₂ ω = (n : ℕ∞)}
      {ω | laterRunFailWaitingTime k₁ k₂ ω = (n : ℕ∞)} :=
  (later_directional_props (quotaRun hk₁) (quotaRun hk₂)).1 n

theorem setOf_laterRunWaitingTime_eq_union {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (n : ℕ) :
    {ω | laterRunWaitingTime k₁ k₂ ω = (n : ℕ∞)} =
      {ω | laterRunSuccWaitingTime k₁ k₂ ω = (n : ℕ∞)} ∪
        {ω | laterRunFailWaitingTime k₁ k₂ ω = (n : ℕ∞)} :=
  (later_directional_props (quotaRun hk₁) (quotaRun hk₂)).2.1 n

theorem qBinaryMeasure_real_laterRunWaitingTime_eq_add {q θ : ℝ} {k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (n : ℕ) :
    (qBinaryMeasure q θ).real {ω | laterRunWaitingTime k₁ k₂ ω = (n : ℕ∞)} =
      (qBinaryMeasure q θ).real {ω | laterRunSuccWaitingTime k₁ k₂ ω = (n : ℕ∞)} +
        (qBinaryMeasure q θ).real {ω | laterRunFailWaitingTime k₁ k₂ ω = (n : ℕ∞)} :=
  real_union_of_disjoint_waiting (measurable_laterRunFailWaitingTime k₁ k₂)
    (disjoint_laterRunWaitingTime hk₁ hk₂ n) (setOf_laterRunWaitingTime_eq_union hk₁ hk₂ n)

theorem add_le_of_laterRunWaitingTime_eq {k₁ k₂ n : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    {ω : ℕ → Bool} (h : laterRunWaitingTime k₁ k₂ ω = (n : ℕ∞)) : k₁ + k₂ ≤ n :=
  (later_directional_props (quotaRun hk₁) (quotaRun hk₂)).2.2.1 n ω h

theorem laterRunSuccWaitingTime_eq_natCast_iff {k₁ k₂ n : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : 1 ≤ n) (ω : ℕ → Bool) :
    laterRunSuccWaitingTime k₁ k₂ ω = (n : ℕ∞) ↔
      longestSuccessRun (n - 1) ω < k₁ ∧ k₂ ≤ longestFailureRun (n - 1) ω ∧
        k₁ ≤ longestSuccessRun n ω ∧ k₂ ≤ longestFailureRun n ω ∧ ω (n - 1) = true := by
  simpa only [laterRunSuccWaitingTime, laterRunWaitingTime, longestSuccessRun_def,
    longestFailureRun_def, not_le] using
    (later_directional_props (quotaRun hk₁) (quotaRun hk₂)).2.2.2.1 n ω hn

theorem laterRunFailWaitingTime_eq_natCast_iff {k₁ k₂ n : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : 1 ≤ n) (ω : ℕ → Bool) :
    laterRunFailWaitingTime k₁ k₂ ω = (n : ℕ∞) ↔
      k₁ ≤ longestSuccessRun (n - 1) ω ∧ longestFailureRun (n - 1) ω < k₂ ∧
        k₁ ≤ longestSuccessRun n ω ∧ k₂ ≤ longestFailureRun n ω ∧ ω (n - 1) = false := by
  simpa only [laterRunFailWaitingTime, laterRunWaitingTime, longestSuccessRun_def,
    longestFailureRun_def, not_le] using
    (later_directional_props (quotaRun hk₁) (quotaRun hk₂)).2.2.2.2 n ω hn

/-! #### 2. Section 4.1: Frequency quota on successes and run quota on failures -/

/-- Section 4.1 sooner waiting time $\widehat{W}_S$: first trial at which either
`k₁` total successes or `k₂` consecutive failures have occurred. -/
noncomputable def soonerFreqSuccRunFailWaitingTime (k₁ k₂ : ℕ) : (ℕ → Bool) → ℕ∞ :=
  hittingTime fun n ω ↦ k₁ ≤ successCount n ω ∨ k₂ ≤ longestFailureRun n ω

/-- Directional success-first component $\widehat{W}_S^{(1)}$ of
`soonerFreqSuccRunFailWaitingTime`. -/
noncomputable def soonerFreqSuccRunFailSuccWaitingTime (k₁ k₂ : ℕ) : (ℕ → Bool) → ℕ∞ :=
  directionalWaitingTime (soonerFreqSuccRunFailWaitingTime k₁ k₂) (fun n ω ↦ k₁ ≤ successCount n ω)

/-- Directional failure-first component $\widehat{W}_S^{(0)}$ of
`soonerFreqSuccRunFailWaitingTime`. -/
noncomputable def soonerFreqSuccRunFailFailWaitingTime (k₁ k₂ : ℕ) : (ℕ → Bool) → ℕ∞ :=
  directionalWaitingTime (soonerFreqSuccRunFailWaitingTime k₁ k₂)
    (fun n ω ↦ k₂ ≤ longestFailureRun n ω)

/-- Section 4.1 later waiting time $\widehat{W}_L$: first trial at which both
`k₁` total successes and `k₂` consecutive failures have occurred. -/
noncomputable def laterFreqSuccRunFailWaitingTime (k₁ k₂ : ℕ) : (ℕ → Bool) → ℕ∞ :=
  hittingTime fun n ω ↦ k₁ ≤ successCount n ω ∧ k₂ ≤ longestFailureRun n ω

/-- Directional success-second component $\widehat{W}_L^{(1)}$ of
`laterFreqSuccRunFailWaitingTime`. -/
noncomputable def laterFreqSuccRunFailSuccWaitingTime (k₁ k₂ : ℕ) : (ℕ → Bool) → ℕ∞ :=
  directionalWaitingTime (laterFreqSuccRunFailWaitingTime k₁ k₂)
    (fun n ω ↦ 1 ≤ n ∧ ¬ (k₁ ≤ successCount (n - 1) ω) ∧ k₂ ≤ longestFailureRun (n - 1) ω)

/-- Directional failure-second component $\widehat{W}_L^{(0)}$ of
`laterFreqSuccRunFailWaitingTime`. -/
noncomputable def laterFreqSuccRunFailFailWaitingTime (k₁ k₂ : ℕ) : (ℕ → Bool) → ℕ∞ :=
  directionalWaitingTime (laterFreqSuccRunFailWaitingTime k₁ k₂)
    (fun n ω ↦ 1 ≤ n ∧ k₁ ≤ successCount (n - 1) ω ∧ ¬ (k₂ ≤ longestFailureRun (n - 1) ω))

@[fun_prop]
theorem measurable_soonerFreqSuccRunFailWaitingTime (k₁ k₂ : ℕ) :
    Measurable (soonerFreqSuccRunFailWaitingTime k₁ k₂) :=
  measurable_sooner_pair (fun n ↦ measurableSet_le_const (measurable_successCount n) k₁)
    (fun n ↦ measurableSet_le_const (measurable_longestFailureRun n) k₂)

@[fun_prop]
theorem measurable_soonerFreqSuccRunFailSuccWaitingTime (k₁ k₂ : ℕ) :
    Measurable (soonerFreqSuccRunFailSuccWaitingTime k₁ k₂) :=
  measurable_directionalWaitingTime (measurable_soonerFreqSuccRunFailWaitingTime k₁ k₂) fun n ↦
    measurableSet_le_const (measurable_successCount n) k₁

@[fun_prop]
theorem measurable_soonerFreqSuccRunFailFailWaitingTime (k₁ k₂ : ℕ) :
    Measurable (soonerFreqSuccRunFailFailWaitingTime k₁ k₂) :=
  measurable_directionalWaitingTime (measurable_soonerFreqSuccRunFailWaitingTime k₁ k₂) fun n ↦
    measurableSet_le_const (measurable_longestFailureRun n) k₂

@[fun_prop]
theorem measurable_laterFreqSuccRunFailWaitingTime (k₁ k₂ : ℕ) :
    Measurable (laterFreqSuccRunFailWaitingTime k₁ k₂) :=
  measurable_later_pair (fun n ↦ measurableSet_le_const (measurable_successCount n) k₁)
    (fun n ↦ measurableSet_le_const (measurable_longestFailureRun n) k₂)

@[fun_prop]
theorem measurable_laterFreqSuccRunFailSuccWaitingTime (k₁ k₂ : ℕ) :
    Measurable (laterFreqSuccRunFailSuccWaitingTime k₁ k₂) :=
  (measurable_later_dir (fun n ↦ measurableSet_le_const (measurable_successCount n) k₁)
    (fun n ↦ measurableSet_le_const (measurable_longestFailureRun n) k₂)).1

@[fun_prop]
theorem measurable_laterFreqSuccRunFailFailWaitingTime (k₁ k₂ : ℕ) :
    Measurable (laterFreqSuccRunFailFailWaitingTime k₁ k₂) :=
  (measurable_later_dir (fun n ↦ measurableSet_le_const (measurable_successCount n) k₁)
    (fun n ↦ measurableSet_le_const (measurable_longestFailureRun n) k₂)).2

theorem disjoint_soonerFreqSuccRunFailWaitingTime {k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (n : ℕ) :
    Disjoint {ω | soonerFreqSuccRunFailSuccWaitingTime k₁ k₂ ω = (n : ℕ∞)}
      {ω | soonerFreqSuccRunFailFailWaitingTime k₁ k₂ ω = (n : ℕ∞)} :=
  (sooner_directional_props (quotaCnt hk₁) (quotaRun hk₂)).1 n

theorem setOf_soonerFreqSuccRunFailWaitingTime_eq_union {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (n : ℕ) :
    {ω | soonerFreqSuccRunFailWaitingTime k₁ k₂ ω = (n : ℕ∞)} =
      {ω | soonerFreqSuccRunFailSuccWaitingTime k₁ k₂ ω = (n : ℕ∞)} ∪
        {ω | soonerFreqSuccRunFailFailWaitingTime k₁ k₂ ω = (n : ℕ∞)} :=
  (sooner_directional_props (quotaCnt hk₁) (quotaRun hk₂)).2.1 n

theorem qBinaryMeasure_real_soonerFreqSuccRunFailWaitingTime_eq_add {q θ : ℝ} {k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (n : ℕ) :
    (qBinaryMeasure q θ).real {ω | soonerFreqSuccRunFailWaitingTime k₁ k₂ ω = (n : ℕ∞)} =
      (qBinaryMeasure q θ).real {ω | soonerFreqSuccRunFailSuccWaitingTime k₁ k₂ ω = (n : ℕ∞)} +
        (qBinaryMeasure q θ).real {ω | soonerFreqSuccRunFailFailWaitingTime k₁ k₂ ω = (n : ℕ∞)} :=
  real_union_of_disjoint_waiting (measurable_soonerFreqSuccRunFailFailWaitingTime k₁ k₂)
    (disjoint_soonerFreqSuccRunFailWaitingTime hk₁ hk₂ n)
    (setOf_soonerFreqSuccRunFailWaitingTime_eq_union hk₁ hk₂ n)

theorem min_le_of_soonerFreqSuccRunFailWaitingTime_eq {k₁ k₂ n : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    {ω : ℕ → Bool} (h : soonerFreqSuccRunFailWaitingTime k₁ k₂ ω = (n : ℕ∞)) : min k₁ k₂ ≤ n :=
  (sooner_directional_props (quotaCnt hk₁) (quotaRun hk₂)).2.2.1 n ω h

theorem soonerFreqSuccRunFailSuccWaitingTime_eq_natCast_iff {k₁ k₂ n : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : 1 ≤ n) (ω : ℕ → Bool) :
    soonerFreqSuccRunFailSuccWaitingTime k₁ k₂ ω = (n : ℕ∞) ↔
      successCount (n - 1) ω < k₁ ∧ longestFailureRun (n - 1) ω < k₂ ∧
        k₁ ≤ successCount n ω ∧ longestFailureRun n ω < k₂ ∧ ω (n - 1) = true := by
  simpa only [soonerFreqSuccRunFailSuccWaitingTime, soonerFreqSuccRunFailWaitingTime,
    successCount_def, longestFailureRun_def, not_le] using
    (sooner_directional_props (quotaCnt hk₁) (quotaRun hk₂)).2.2.2.1 n ω hn

theorem soonerFreqSuccRunFailFailWaitingTime_eq_natCast_iff {k₁ k₂ n : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : 1 ≤ n) (ω : ℕ → Bool) :
    soonerFreqSuccRunFailFailWaitingTime k₁ k₂ ω = (n : ℕ∞) ↔
      successCount (n - 1) ω < k₁ ∧ longestFailureRun (n - 1) ω < k₂ ∧
        successCount n ω < k₁ ∧ k₂ ≤ longestFailureRun n ω ∧ ω (n - 1) = false := by
  simpa only [soonerFreqSuccRunFailFailWaitingTime, soonerFreqSuccRunFailWaitingTime,
    successCount_def, longestFailureRun_def, not_le] using
    (sooner_directional_props (quotaCnt hk₁) (quotaRun hk₂)).2.2.2.2 n ω hn

theorem disjoint_laterFreqSuccRunFailWaitingTime {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (n : ℕ) :
    Disjoint {ω | laterFreqSuccRunFailSuccWaitingTime k₁ k₂ ω = (n : ℕ∞)}
      {ω | laterFreqSuccRunFailFailWaitingTime k₁ k₂ ω = (n : ℕ∞)} :=
  (later_directional_props (quotaCnt hk₁) (quotaRun hk₂)).1 n

theorem setOf_laterFreqSuccRunFailWaitingTime_eq_union {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (n : ℕ) :
    {ω | laterFreqSuccRunFailWaitingTime k₁ k₂ ω = (n : ℕ∞)} =
      {ω | laterFreqSuccRunFailSuccWaitingTime k₁ k₂ ω = (n : ℕ∞)} ∪
        {ω | laterFreqSuccRunFailFailWaitingTime k₁ k₂ ω = (n : ℕ∞)} :=
  (later_directional_props (quotaCnt hk₁) (quotaRun hk₂)).2.1 n

theorem qBinaryMeasure_real_laterFreqSuccRunFailWaitingTime_eq_add {q θ : ℝ} {k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (n : ℕ) :
    (qBinaryMeasure q θ).real {ω | laterFreqSuccRunFailWaitingTime k₁ k₂ ω = (n : ℕ∞)} =
      (qBinaryMeasure q θ).real {ω | laterFreqSuccRunFailSuccWaitingTime k₁ k₂ ω = (n : ℕ∞)} +
        (qBinaryMeasure q θ).real {ω | laterFreqSuccRunFailFailWaitingTime k₁ k₂ ω = (n : ℕ∞)} :=
  real_union_of_disjoint_waiting (measurable_laterFreqSuccRunFailFailWaitingTime k₁ k₂)
    (disjoint_laterFreqSuccRunFailWaitingTime hk₁ hk₂ n)
    (setOf_laterFreqSuccRunFailWaitingTime_eq_union hk₁ hk₂ n)

theorem add_le_of_laterFreqSuccRunFailWaitingTime_eq {k₁ k₂ n : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    {ω : ℕ → Bool} (h : laterFreqSuccRunFailWaitingTime k₁ k₂ ω = (n : ℕ∞)) : k₁ + k₂ ≤ n :=
  (later_directional_props (quotaCnt hk₁) (quotaRun hk₂)).2.2.1 n ω h

theorem laterFreqSuccRunFailSuccWaitingTime_eq_natCast_iff {k₁ k₂ n : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : 1 ≤ n) (ω : ℕ → Bool) :
    laterFreqSuccRunFailSuccWaitingTime k₁ k₂ ω = (n : ℕ∞) ↔
      successCount (n - 1) ω < k₁ ∧ k₂ ≤ longestFailureRun (n - 1) ω ∧
        k₁ ≤ successCount n ω ∧ k₂ ≤ longestFailureRun n ω ∧ ω (n - 1) = true := by
  simpa only [laterFreqSuccRunFailSuccWaitingTime, laterFreqSuccRunFailWaitingTime,
    successCount_def, longestFailureRun_def, not_le] using
    (later_directional_props (quotaCnt hk₁) (quotaRun hk₂)).2.2.2.1 n ω hn

theorem laterFreqSuccRunFailFailWaitingTime_eq_natCast_iff {k₁ k₂ n : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : 1 ≤ n) (ω : ℕ → Bool) :
    laterFreqSuccRunFailFailWaitingTime k₁ k₂ ω = (n : ℕ∞) ↔
      k₁ ≤ successCount (n - 1) ω ∧ longestFailureRun (n - 1) ω < k₂ ∧
        k₁ ≤ successCount n ω ∧ k₂ ≤ longestFailureRun n ω ∧ ω (n - 1) = false := by
  simpa only [laterFreqSuccRunFailFailWaitingTime, laterFreqSuccRunFailWaitingTime,
    successCount_def, longestFailureRun_def, not_le] using
    (later_directional_props (quotaCnt hk₁) (quotaRun hk₂)).2.2.2.2 n ω hn

/-! #### 3. Section 4.2: Run quota on successes and frequency quota on failures -/

/-- Section 4.2 sooner waiting time $\widetilde{W}_S$: first trial at which
either `k₁` consecutive successes or `k₂` total failures have occurred. -/
noncomputable def soonerRunSuccFreqFailWaitingTime (k₁ k₂ : ℕ) : (ℕ → Bool) → ℕ∞ :=
  hittingTime fun n ω ↦ k₁ ≤ longestSuccessRun n ω ∨ k₂ ≤ failureCount n ω

/-- Directional success-first component $\widetilde{W}_S^{(1)}$ of
`soonerRunSuccFreqFailWaitingTime`. -/
noncomputable def soonerRunSuccFreqFailSuccWaitingTime (k₁ k₂ : ℕ) : (ℕ → Bool) → ℕ∞ :=
  directionalWaitingTime (soonerRunSuccFreqFailWaitingTime k₁ k₂)
    (fun n ω ↦ k₁ ≤ longestSuccessRun n ω)

/-- Directional failure-first component $\widetilde{W}_S^{(0)}$ of
`soonerRunSuccFreqFailWaitingTime`. -/
noncomputable def soonerRunSuccFreqFailFailWaitingTime (k₁ k₂ : ℕ) : (ℕ → Bool) → ℕ∞ :=
  directionalWaitingTime (soonerRunSuccFreqFailWaitingTime k₁ k₂) (fun n ω ↦ k₂ ≤ failureCount n ω)

/-- Section 4.2 later waiting time $\widetilde{W}_L$: first trial at which
both `k₁` consecutive successes and `k₂` total failures have occurred. -/
noncomputable def laterRunSuccFreqFailWaitingTime (k₁ k₂ : ℕ) : (ℕ → Bool) → ℕ∞ :=
  hittingTime fun n ω ↦ k₁ ≤ longestSuccessRun n ω ∧ k₂ ≤ failureCount n ω

/-- Directional success-second component $\widetilde{W}_L^{(1)}$ of
`laterRunSuccFreqFailWaitingTime`. -/
noncomputable def laterRunSuccFreqFailSuccWaitingTime (k₁ k₂ : ℕ) : (ℕ → Bool) → ℕ∞ :=
  directionalWaitingTime (laterRunSuccFreqFailWaitingTime k₁ k₂)
    (fun n ω ↦ 1 ≤ n ∧ ¬ (k₁ ≤ longestSuccessRun (n - 1) ω) ∧ k₂ ≤ failureCount (n - 1) ω)

/-- Directional failure-second component $\widetilde{W}_L^{(0)}$ of
`laterRunSuccFreqFailWaitingTime`. -/
noncomputable def laterRunSuccFreqFailFailWaitingTime (k₁ k₂ : ℕ) : (ℕ → Bool) → ℕ∞ :=
  directionalWaitingTime (laterRunSuccFreqFailWaitingTime k₁ k₂)
    (fun n ω ↦ 1 ≤ n ∧ k₁ ≤ longestSuccessRun (n - 1) ω ∧ ¬ (k₂ ≤ failureCount (n - 1) ω))

@[fun_prop]
theorem measurable_soonerRunSuccFreqFailWaitingTime (k₁ k₂ : ℕ) :
    Measurable (soonerRunSuccFreqFailWaitingTime k₁ k₂) :=
  measurable_sooner_pair (fun n ↦ measurableSet_le_const (measurable_longestSuccessRun n) k₁)
    (fun n ↦ measurableSet_le_const (measurable_failureCount n) k₂)

@[fun_prop]
theorem measurable_soonerRunSuccFreqFailSuccWaitingTime (k₁ k₂ : ℕ) :
    Measurable (soonerRunSuccFreqFailSuccWaitingTime k₁ k₂) :=
  measurable_directionalWaitingTime (measurable_soonerRunSuccFreqFailWaitingTime k₁ k₂) fun n ↦
    measurableSet_le_const (measurable_longestSuccessRun n) k₁

@[fun_prop]
theorem measurable_soonerRunSuccFreqFailFailWaitingTime (k₁ k₂ : ℕ) :
    Measurable (soonerRunSuccFreqFailFailWaitingTime k₁ k₂) :=
  measurable_directionalWaitingTime (measurable_soonerRunSuccFreqFailWaitingTime k₁ k₂) fun n ↦
    measurableSet_le_const (measurable_failureCount n) k₂

@[fun_prop]
theorem measurable_laterRunSuccFreqFailWaitingTime (k₁ k₂ : ℕ) :
    Measurable (laterRunSuccFreqFailWaitingTime k₁ k₂) :=
  measurable_later_pair (fun n ↦ measurableSet_le_const (measurable_longestSuccessRun n) k₁)
    (fun n ↦ measurableSet_le_const (measurable_failureCount n) k₂)

@[fun_prop]
theorem measurable_laterRunSuccFreqFailSuccWaitingTime (k₁ k₂ : ℕ) :
    Measurable (laterRunSuccFreqFailSuccWaitingTime k₁ k₂) :=
  (measurable_later_dir (fun n ↦ measurableSet_le_const (measurable_longestSuccessRun n) k₁)
    (fun n ↦ measurableSet_le_const (measurable_failureCount n) k₂)).1

@[fun_prop]
theorem measurable_laterRunSuccFreqFailFailWaitingTime (k₁ k₂ : ℕ) :
    Measurable (laterRunSuccFreqFailFailWaitingTime k₁ k₂) :=
  (measurable_later_dir (fun n ↦ measurableSet_le_const (measurable_longestSuccessRun n) k₁)
    (fun n ↦ measurableSet_le_const (measurable_failureCount n) k₂)).2

theorem disjoint_soonerRunSuccFreqFailWaitingTime {k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (n : ℕ) :
    Disjoint {ω | soonerRunSuccFreqFailSuccWaitingTime k₁ k₂ ω = (n : ℕ∞)}
      {ω | soonerRunSuccFreqFailFailWaitingTime k₁ k₂ ω = (n : ℕ∞)} :=
  (sooner_directional_props (quotaRun hk₁) (quotaCnt hk₂)).1 n

theorem setOf_soonerRunSuccFreqFailWaitingTime_eq_union {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (n : ℕ) :
    {ω | soonerRunSuccFreqFailWaitingTime k₁ k₂ ω = (n : ℕ∞)} =
      {ω | soonerRunSuccFreqFailSuccWaitingTime k₁ k₂ ω = (n : ℕ∞)} ∪
        {ω | soonerRunSuccFreqFailFailWaitingTime k₁ k₂ ω = (n : ℕ∞)} :=
  (sooner_directional_props (quotaRun hk₁) (quotaCnt hk₂)).2.1 n

theorem qBinaryMeasure_real_soonerRunSuccFreqFailWaitingTime_eq_add {q θ : ℝ} {k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (n : ℕ) :
    (qBinaryMeasure q θ).real {ω | soonerRunSuccFreqFailWaitingTime k₁ k₂ ω = (n : ℕ∞)} =
      (qBinaryMeasure q θ).real {ω | soonerRunSuccFreqFailSuccWaitingTime k₁ k₂ ω = (n : ℕ∞)} +
        (qBinaryMeasure q θ).real {ω | soonerRunSuccFreqFailFailWaitingTime k₁ k₂ ω = (n : ℕ∞)} :=
  real_union_of_disjoint_waiting (measurable_soonerRunSuccFreqFailFailWaitingTime k₁ k₂)
    (disjoint_soonerRunSuccFreqFailWaitingTime hk₁ hk₂ n)
    (setOf_soonerRunSuccFreqFailWaitingTime_eq_union hk₁ hk₂ n)

theorem min_le_of_soonerRunSuccFreqFailWaitingTime_eq {k₁ k₂ n : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    {ω : ℕ → Bool} (h : soonerRunSuccFreqFailWaitingTime k₁ k₂ ω = (n : ℕ∞)) : min k₁ k₂ ≤ n :=
  (sooner_directional_props (quotaRun hk₁) (quotaCnt hk₂)).2.2.1 n ω h

theorem soonerRunSuccFreqFailSuccWaitingTime_eq_natCast_iff {k₁ k₂ n : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : 1 ≤ n) (ω : ℕ → Bool) :
    soonerRunSuccFreqFailSuccWaitingTime k₁ k₂ ω = (n : ℕ∞) ↔
      longestSuccessRun (n - 1) ω < k₁ ∧ failureCount (n - 1) ω < k₂ ∧
        k₁ ≤ longestSuccessRun n ω ∧ failureCount n ω < k₂ ∧ ω (n - 1) = true := by
  simpa only [soonerRunSuccFreqFailSuccWaitingTime, soonerRunSuccFreqFailWaitingTime,
    longestSuccessRun_def, failureCount_def, not_le] using
    (sooner_directional_props (quotaRun hk₁) (quotaCnt hk₂)).2.2.2.1 n ω hn

theorem soonerRunSuccFreqFailFailWaitingTime_eq_natCast_iff {k₁ k₂ n : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : 1 ≤ n) (ω : ℕ → Bool) :
    soonerRunSuccFreqFailFailWaitingTime k₁ k₂ ω = (n : ℕ∞) ↔
      longestSuccessRun (n - 1) ω < k₁ ∧ failureCount (n - 1) ω < k₂ ∧
        longestSuccessRun n ω < k₁ ∧ k₂ ≤ failureCount n ω ∧ ω (n - 1) = false := by
  simpa only [soonerRunSuccFreqFailFailWaitingTime, soonerRunSuccFreqFailWaitingTime,
    longestSuccessRun_def, failureCount_def, not_le] using
    (sooner_directional_props (quotaRun hk₁) (quotaCnt hk₂)).2.2.2.2 n ω hn

theorem disjoint_laterRunSuccFreqFailWaitingTime {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (n : ℕ) :
    Disjoint {ω | laterRunSuccFreqFailSuccWaitingTime k₁ k₂ ω = (n : ℕ∞)}
      {ω | laterRunSuccFreqFailFailWaitingTime k₁ k₂ ω = (n : ℕ∞)} :=
  (later_directional_props (quotaRun hk₁) (quotaCnt hk₂)).1 n

theorem setOf_laterRunSuccFreqFailWaitingTime_eq_union {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (n : ℕ) :
    {ω | laterRunSuccFreqFailWaitingTime k₁ k₂ ω = (n : ℕ∞)} =
      {ω | laterRunSuccFreqFailSuccWaitingTime k₁ k₂ ω = (n : ℕ∞)} ∪
        {ω | laterRunSuccFreqFailFailWaitingTime k₁ k₂ ω = (n : ℕ∞)} :=
  (later_directional_props (quotaRun hk₁) (quotaCnt hk₂)).2.1 n

theorem qBinaryMeasure_real_laterRunSuccFreqFailWaitingTime_eq_add {q θ : ℝ} {k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (n : ℕ) :
    (qBinaryMeasure q θ).real {ω | laterRunSuccFreqFailWaitingTime k₁ k₂ ω = (n : ℕ∞)} =
      (qBinaryMeasure q θ).real {ω | laterRunSuccFreqFailSuccWaitingTime k₁ k₂ ω = (n : ℕ∞)} +
        (qBinaryMeasure q θ).real {ω | laterRunSuccFreqFailFailWaitingTime k₁ k₂ ω = (n : ℕ∞)} :=
  real_union_of_disjoint_waiting (measurable_laterRunSuccFreqFailFailWaitingTime k₁ k₂)
    (disjoint_laterRunSuccFreqFailWaitingTime hk₁ hk₂ n)
    (setOf_laterRunSuccFreqFailWaitingTime_eq_union hk₁ hk₂ n)

theorem add_le_of_laterRunSuccFreqFailWaitingTime_eq {k₁ k₂ n : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    {ω : ℕ → Bool} (h : laterRunSuccFreqFailWaitingTime k₁ k₂ ω = (n : ℕ∞)) : k₁ + k₂ ≤ n :=
  (later_directional_props (quotaRun hk₁) (quotaCnt hk₂)).2.2.1 n ω h

theorem laterRunSuccFreqFailSuccWaitingTime_eq_natCast_iff {k₁ k₂ n : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : 1 ≤ n) (ω : ℕ → Bool) :
    laterRunSuccFreqFailSuccWaitingTime k₁ k₂ ω = (n : ℕ∞) ↔
      longestSuccessRun (n - 1) ω < k₁ ∧ k₂ ≤ failureCount (n - 1) ω ∧
        k₁ ≤ longestSuccessRun n ω ∧ k₂ ≤ failureCount n ω ∧ ω (n - 1) = true := by
  simpa only [laterRunSuccFreqFailSuccWaitingTime, laterRunSuccFreqFailWaitingTime,
    longestSuccessRun_def, failureCount_def, not_le] using
    (later_directional_props (quotaRun hk₁) (quotaCnt hk₂)).2.2.2.1 n ω hn

theorem laterRunSuccFreqFailFailWaitingTime_eq_natCast_iff {k₁ k₂ n : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : 1 ≤ n) (ω : ℕ → Bool) :
    laterRunSuccFreqFailFailWaitingTime k₁ k₂ ω = (n : ℕ∞) ↔
      k₁ ≤ longestSuccessRun (n - 1) ω ∧ failureCount (n - 1) ω < k₂ ∧
        k₁ ≤ longestSuccessRun n ω ∧ k₂ ≤ failureCount n ω ∧ ω (n - 1) = false := by
  simpa only [laterRunSuccFreqFailFailWaitingTime, laterRunSuccFreqFailWaitingTime,
    longestSuccessRun_def, failureCount_def, not_le] using
    (later_directional_props (quotaRun hk₁) (quotaCnt hk₂)).2.2.2.2 n ω hn

/-! #### 4. Section 5: Frequency quotas on both successes and failures -/

/-- Section 5.1 sooner frequency-quota waiting time $\overline{W}_S$: first
trial at which either `k₁` total successes or `k₂` total failures have occurred. -/
noncomputable def soonerFreqWaitingTime (k₁ k₂ : ℕ) : (ℕ → Bool) → ℕ∞ :=
  hittingTime fun n ω ↦ k₁ ≤ successCount n ω ∨ k₂ ≤ failureCount n ω

/-- Directional success-first component $\overline{W}_S^{(1)}$ of `soonerFreqWaitingTime`. -/
noncomputable def soonerFreqSuccWaitingTime (k₁ k₂ : ℕ) : (ℕ → Bool) → ℕ∞ :=
  directionalWaitingTime (soonerFreqWaitingTime k₁ k₂) (fun n ω ↦ k₁ ≤ successCount n ω)

/-- Directional failure-first component $\overline{W}_S^{(0)}$ of `soonerFreqWaitingTime`. -/
noncomputable def soonerFreqFailWaitingTime (k₁ k₂ : ℕ) : (ℕ → Bool) → ℕ∞ :=
  directionalWaitingTime (soonerFreqWaitingTime k₁ k₂) (fun n ω ↦ k₂ ≤ failureCount n ω)

/-- Section 5.2 later frequency-quota waiting time $\overline{W}_L$: first
trial at which both `k₁` total successes and `k₂` total failures have occurred. -/
noncomputable def laterFreqWaitingTime (k₁ k₂ : ℕ) : (ℕ → Bool) → ℕ∞ :=
  hittingTime fun n ω ↦ k₁ ≤ successCount n ω ∧ k₂ ≤ failureCount n ω

/-- Directional success-second component $\overline{W}_L^{(1)}$ of `laterFreqWaitingTime`. -/
noncomputable def laterFreqSuccWaitingTime (k₁ k₂ : ℕ) : (ℕ → Bool) → ℕ∞ :=
  directionalWaitingTime (laterFreqWaitingTime k₁ k₂)
    (fun n ω ↦ 1 ≤ n ∧ ¬ (k₁ ≤ successCount (n - 1) ω) ∧ k₂ ≤ failureCount (n - 1) ω)

/-- Directional failure-second component $\overline{W}_L^{(0)}$ of `laterFreqWaitingTime`. -/
noncomputable def laterFreqFailWaitingTime (k₁ k₂ : ℕ) : (ℕ → Bool) → ℕ∞ :=
  directionalWaitingTime (laterFreqWaitingTime k₁ k₂)
    (fun n ω ↦ 1 ≤ n ∧ k₁ ≤ successCount (n - 1) ω ∧ ¬ (k₂ ≤ failureCount (n - 1) ω))

@[fun_prop]
theorem measurable_soonerFreqWaitingTime (k₁ k₂ : ℕ) : Measurable (soonerFreqWaitingTime k₁ k₂) :=
  measurable_sooner_pair (fun n ↦ measurableSet_le_const (measurable_successCount n) k₁)
    (fun n ↦ measurableSet_le_const (measurable_failureCount n) k₂)

@[fun_prop]
theorem measurable_soonerFreqSuccWaitingTime (k₁ k₂ : ℕ) :
    Measurable (soonerFreqSuccWaitingTime k₁ k₂) :=
  measurable_directionalWaitingTime (measurable_soonerFreqWaitingTime k₁ k₂) fun n ↦
    measurableSet_le_const (measurable_successCount n) k₁

@[fun_prop]
theorem measurable_soonerFreqFailWaitingTime (k₁ k₂ : ℕ) :
    Measurable (soonerFreqFailWaitingTime k₁ k₂) :=
  measurable_directionalWaitingTime (measurable_soonerFreqWaitingTime k₁ k₂) fun n ↦
    measurableSet_le_const (measurable_failureCount n) k₂

@[fun_prop]
theorem measurable_laterFreqWaitingTime (k₁ k₂ : ℕ) : Measurable (laterFreqWaitingTime k₁ k₂) :=
  measurable_later_pair (fun n ↦ measurableSet_le_const (measurable_successCount n) k₁)
    (fun n ↦ measurableSet_le_const (measurable_failureCount n) k₂)

@[fun_prop]
theorem measurable_laterFreqSuccWaitingTime (k₁ k₂ : ℕ) :
    Measurable (laterFreqSuccWaitingTime k₁ k₂) :=
  (measurable_later_dir (fun n ↦ measurableSet_le_const (measurable_successCount n) k₁)
    (fun n ↦ measurableSet_le_const (measurable_failureCount n) k₂)).1

@[fun_prop]
theorem measurable_laterFreqFailWaitingTime (k₁ k₂ : ℕ) :
    Measurable (laterFreqFailWaitingTime k₁ k₂) :=
  (measurable_later_dir (fun n ↦ measurableSet_le_const (measurable_successCount n) k₁)
    (fun n ↦ measurableSet_le_const (measurable_failureCount n) k₂)).2

theorem disjoint_soonerFreqWaitingTime {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (n : ℕ) :
    Disjoint {ω | soonerFreqSuccWaitingTime k₁ k₂ ω = (n : ℕ∞)}
      {ω | soonerFreqFailWaitingTime k₁ k₂ ω = (n : ℕ∞)} :=
  (sooner_directional_props (quotaCnt hk₁) (quotaCnt hk₂)).1 n

theorem setOf_soonerFreqWaitingTime_eq_union {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (n : ℕ) :
    {ω | soonerFreqWaitingTime k₁ k₂ ω = (n : ℕ∞)} =
      {ω | soonerFreqSuccWaitingTime k₁ k₂ ω = (n : ℕ∞)} ∪
        {ω | soonerFreqFailWaitingTime k₁ k₂ ω = (n : ℕ∞)} :=
  (sooner_directional_props (quotaCnt hk₁) (quotaCnt hk₂)).2.1 n

theorem qBinaryMeasure_real_soonerFreqWaitingTime_eq_add {q θ : ℝ} {k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (n : ℕ) :
    (qBinaryMeasure q θ).real {ω | soonerFreqWaitingTime k₁ k₂ ω = (n : ℕ∞)} =
      (qBinaryMeasure q θ).real {ω | soonerFreqSuccWaitingTime k₁ k₂ ω = (n : ℕ∞)} +
        (qBinaryMeasure q θ).real {ω | soonerFreqFailWaitingTime k₁ k₂ ω = (n : ℕ∞)} :=
  real_union_of_disjoint_waiting (measurable_soonerFreqFailWaitingTime k₁ k₂)
    (disjoint_soonerFreqWaitingTime hk₁ hk₂ n) (setOf_soonerFreqWaitingTime_eq_union hk₁ hk₂ n)

theorem min_le_of_soonerFreqWaitingTime_eq {k₁ k₂ n : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    {ω : ℕ → Bool} (h : soonerFreqWaitingTime k₁ k₂ ω = (n : ℕ∞)) : min k₁ k₂ ≤ n :=
  (sooner_directional_props (quotaCnt hk₁) (quotaCnt hk₂)).2.2.1 n ω h

theorem soonerFreqSuccWaitingTime_eq_natCast_iff {k₁ k₂ n : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : 1 ≤ n) (ω : ℕ → Bool) :
    soonerFreqSuccWaitingTime k₁ k₂ ω = (n : ℕ∞) ↔
      successCount (n - 1) ω < k₁ ∧ failureCount (n - 1) ω < k₂ ∧
        k₁ ≤ successCount n ω ∧ failureCount n ω < k₂ ∧ ω (n - 1) = true := by
  simpa only [soonerFreqSuccWaitingTime, soonerFreqWaitingTime, successCount_def,
    failureCount_def, not_le] using
    (sooner_directional_props (quotaCnt hk₁) (quotaCnt hk₂)).2.2.2.1 n ω hn

theorem soonerFreqFailWaitingTime_eq_natCast_iff {k₁ k₂ n : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : 1 ≤ n) (ω : ℕ → Bool) :
    soonerFreqFailWaitingTime k₁ k₂ ω = (n : ℕ∞) ↔
      successCount (n - 1) ω < k₁ ∧ failureCount (n - 1) ω < k₂ ∧
        successCount n ω < k₁ ∧ k₂ ≤ failureCount n ω ∧ ω (n - 1) = false := by
  simpa only [soonerFreqFailWaitingTime, soonerFreqWaitingTime, successCount_def,
    failureCount_def, not_le] using
    (sooner_directional_props (quotaCnt hk₁) (quotaCnt hk₂)).2.2.2.2 n ω hn

theorem disjoint_laterFreqWaitingTime {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (n : ℕ) :
    Disjoint {ω | laterFreqSuccWaitingTime k₁ k₂ ω = (n : ℕ∞)}
      {ω | laterFreqFailWaitingTime k₁ k₂ ω = (n : ℕ∞)} :=
  (later_directional_props (quotaCnt hk₁) (quotaCnt hk₂)).1 n

theorem setOf_laterFreqWaitingTime_eq_union {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (n : ℕ) :
    {ω | laterFreqWaitingTime k₁ k₂ ω = (n : ℕ∞)} =
      {ω | laterFreqSuccWaitingTime k₁ k₂ ω = (n : ℕ∞)} ∪
        {ω | laterFreqFailWaitingTime k₁ k₂ ω = (n : ℕ∞)} :=
  (later_directional_props (quotaCnt hk₁) (quotaCnt hk₂)).2.1 n

theorem qBinaryMeasure_real_laterFreqWaitingTime_eq_add {q θ : ℝ} {k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (n : ℕ) :
    (qBinaryMeasure q θ).real {ω | laterFreqWaitingTime k₁ k₂ ω = (n : ℕ∞)} =
      (qBinaryMeasure q θ).real {ω | laterFreqSuccWaitingTime k₁ k₂ ω = (n : ℕ∞)} +
        (qBinaryMeasure q θ).real {ω | laterFreqFailWaitingTime k₁ k₂ ω = (n : ℕ∞)} :=
  real_union_of_disjoint_waiting (measurable_laterFreqFailWaitingTime k₁ k₂)
    (disjoint_laterFreqWaitingTime hk₁ hk₂ n) (setOf_laterFreqWaitingTime_eq_union hk₁ hk₂ n)

theorem add_le_of_laterFreqWaitingTime_eq {k₁ k₂ n : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    {ω : ℕ → Bool} (h : laterFreqWaitingTime k₁ k₂ ω = (n : ℕ∞)) : k₁ + k₂ ≤ n :=
  (later_directional_props (quotaCnt hk₁) (quotaCnt hk₂)).2.2.1 n ω h

theorem laterFreqSuccWaitingTime_eq_natCast_iff {k₁ k₂ n : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : 1 ≤ n) (ω : ℕ → Bool) :
    laterFreqSuccWaitingTime k₁ k₂ ω = (n : ℕ∞) ↔
      successCount (n - 1) ω < k₁ ∧ k₂ ≤ failureCount (n - 1) ω ∧
        k₁ ≤ successCount n ω ∧ k₂ ≤ failureCount n ω ∧ ω (n - 1) = true := by
  simpa only [laterFreqSuccWaitingTime, laterFreqWaitingTime, successCount_def,
    failureCount_def, not_le] using
    (later_directional_props (quotaCnt hk₁) (quotaCnt hk₂)).2.2.2.1 n ω hn

theorem laterFreqFailWaitingTime_eq_natCast_iff {k₁ k₂ n : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : 1 ≤ n) (ω : ℕ → Bool) :
    laterFreqFailWaitingTime k₁ k₂ ω = (n : ℕ∞) ↔
      k₁ ≤ successCount (n - 1) ω ∧ failureCount (n - 1) ω < k₂ ∧
        k₁ ≤ successCount n ω ∧ k₂ ≤ failureCount n ω ∧ ω (n - 1) = false := by
  simpa only [laterFreqFailWaitingTime, laterFreqWaitingTime, successCount_def,
    failureCount_def, not_le] using
    (later_directional_props (quotaCnt hk₁) (quotaCnt hk₂)).2.2.2.2 n ω hn

theorem soonerFreqWaitingTime_lt_add {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (ω : ℕ → Bool) : soonerFreqWaitingTime k₁ k₂ ω ≤ ((k₁ + k₂ - 1 : ℕ) : ℕ∞) := by
  rw [soonerFreqWaitingTime, hittingTime_def]
  refine biInf_le _ ?_
  simp only [Set.mem_ofPred_eq]
  have hsum := successCount_add_failureCount (k₁ + k₂ - 1) ω
  omega

end QuotaWaitingTimes

end Papers.arxiv_2206_13053
