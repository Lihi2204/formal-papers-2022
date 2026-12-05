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

public import Papers.arxiv_2202_09933.MeasureDefs
public import PaperLib.InformationTheory.KullbackLeibler.JointConvexity

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Stopped Message Entropy, Fano's Inequality, and Burnashev's Lemma 7 (`arXiv:2202.09933v1`)

Sound finite-`PMF` conditional entropy, stopped output padding, Fano's inequality, and
information-theoretic entropy lemmas for `arXiv:2202.09933v1`:

- Finite `PMF` conditional-entropy representation, padded stopped outputs `stoppedOutputPad`,
  terminal vs. stopped entropy `expected_condMsgEntropy_N_le_expected_stopped`, and Fano's
  inequality `vlc_fano_inequality` (`eq:Fanos`, `main_arxiv.tex:350-352`).
- Entropy lower bound `proposition_pmfShannonEntropy_ge_log_two` (`proof_lem_logdrift.tex:21-26`),
  grouping identity `grouping_entropy_identity` (`eq:Htld eq 1`, `proof_lem_logdrift.tex:16`), and
  Burnashev's Lemma 7 `burnashev_lemma7` (`proof_lem_logdrift.tex:38-43`).

## Formalization notes

See `Papers/arxiv_2202_09933/README.md` (`## Formalization Notes` and `## Refuted Key Results`)
for the refuted claims of `arXiv:2202.09933v1`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Filter MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2202_09933

/-! ### Finite `PMF` conditional-entropy bridge, stopped outputs, and Fano's inequality -/

section StoppedEntropyAndFano

/-- If `P ω ≠ 0`, then the pushforward `(P.map f) (f ω)` is also nonzero. -/
lemma map_apply_ne_zero_of_ne_zero {Ω α : Type*} (P : PMF Ω) (f : Ω → α) {ω : Ω}
    (hPω : P ω ≠ 0) : P.map f (f ω) ≠ 0 := fun h0 ↦ hPω <| by
  have hle : P ω ≤ P.map f (f ω) := by
    rw [PMF.map_apply]
    exact le_trans (by simp) (le_tsum _ ω)
  exact le_antisymm (hle.trans_eq h0) zero_le

/-- Marginal probability of `V` expressed as a finite sum over `U`. -/
lemma pmf_map_snd_eq_sum {Ω α β : Type*} [Finite Ω] [Fintype α]
    (P : PMF Ω) (U : Ω → α) (V : Ω → β) (v : β) :
    P.map V v = ∑ a : α, P.map (fun ω ↦ (U ω, V ω)) (a, v) := by
  classical
  let _ : Fintype Ω := Fintype.ofFinite Ω
  simp only [PMF.map_apply, tsum_fintype]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hV : V ω = v
  · subst hV
    rw [Finset.sum_eq_single (U ω)
      (fun _ _ ha ↦ by split_ifs with h <;> [exact absurd (congrArg Prod.fst h) ha; rfl])
      (fun h ↦ absurd (Finset.mem_univ (U ω)) h)]
    split_ifs with h1 h2 <;> simp_all
  · split_ifs with h1
    · exact absurd h1.symm hV
    · exact (Finset.sum_eq_zero fun a _ ↦ by
        split_ifs with h2
        · exact absurd (congrArg Prod.snd h2).symm hV
        · rfl).symm

/-- Pointwise evaluation of `condPMF P U V v a` when `P.map V v ≠ 0`. -/
lemma condPMF_apply_of_ne_zero {Ω α β : Type*} [Fintype α] [Nonempty α]
    (P : PMF Ω) (U : Ω → α) (V : Ω → β) {v : β} (hv : P.map V v ≠ 0) (a : α) :
    condPMF P U V v a = P.map (fun ω ↦ (U ω, V ω)) (a, v) * (P.map V v)⁻¹ := by
  classical
  rw [condPMF_of_ne_zero P U V hv, PMF.map_apply, PMF.map_apply, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun ω ↦ ?_
  rw [PMF.fiberCond_apply]
  by_cases hU : a = U ω <;> by_cases hV : v = V ω
  · simp [hU, hV]
  · simp [hU, hV, Ne.symm hV]
  · simp [hU]
  · simp [hU]

private lemma condPMF_eq_of_fiber_iff {Ω α β γ : Type*} [Finite Ω] [Fintype α] [Nonempty α]
    (P : PMF Ω) (U : Ω → α) (V₁ : Ω → β) (V₂ : Ω → γ) {ω : Ω} (hPω : P ω ≠ 0)
    (hiff : ∀ ω' : Ω, V₁ ω' = V₁ ω ↔ V₂ ω' = V₂ ω) :
    condPMF P U V₁ (V₁ ω) = condPMF P U V₂ (V₂ ω) := by
  classical
  let _ : Fintype Ω := Fintype.ofFinite Ω
  have h1 := map_apply_ne_zero_of_ne_zero P V₁ hPω
  have h2 := map_apply_ne_zero_of_ne_zero P V₂ hPω
  have hmap : P.map V₁ (V₁ ω) = P.map V₂ (V₂ ω) := by
    simp only [PMF.map_apply, tsum_fintype]
    refine Finset.sum_congr rfl fun ω' _ ↦ ?_
    by_cases h : V₁ ω' = V₁ ω
    · have h2' : V₂ ω' = V₂ ω := (hiff ω').1 h
      simp [h.symm, h2'.symm]
    · have h2' : V₂ ω' ≠ V₂ ω := fun h' ↦ h ((hiff ω').2 h')
      simp [Ne.symm h, Ne.symm h2']
  ext a
  rw [condPMF_apply_of_ne_zero P U V₁ h1 a, condPMF_apply_of_ne_zero P U V₂ h2 a, hmap]
  congr 1
  simp only [PMF.map_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun ω' _ ↦ ?_
  by_cases hU : a = U ω' <;> by_cases hV : V₁ ω = V₁ ω'
  · simp [hU, hV, ((hiff ω').1 hV.symm).symm]
  · have hV2 : V₂ ω ≠ V₂ ω' := fun h ↦ hV ((hiff ω').2 h.symm).symm
    simp [hU, hV, hV2]
  · simp [hU]
  · simp [hU]

/-- Pointwise conditional entropy sum formula for finite `PMF`s. -/
lemma condEntropyRVReal_toMeasure_eq_sum_condPMF {Ω α β : Type*}
    [Finite Ω] [Fintype α] [Fintype β] [Nonempty α]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (P : PMF Ω) (U : Ω → α) (V : Ω → β) :
    condEntropyRVReal U V P.toMeasure =
      ∑ v : β, if P.map V v ≠ 0 then
        (P.map V v).toReal * pmfShannonEntropyReal (condPMF P U V v)
      else 0 := by
  classical
  let _ : Fintype Ω := Fintype.ofFinite Ω
  let ρ : Measure (α × β) := P.toMeasure.map fun ω ↦ (U ω, V ω)
  have hsnd : ρ.snd = (P.map V).toMeasure := by
    rw [Measure.snd, Measure.map_map measurable_snd Measurable.of_discrete,
      show Prod.snd ∘ (fun ω ↦ (U ω, V ω)) = V from rfl,
      PMF.toMeasure_map V P Measurable.of_discrete]
  have hρ_eq : ρ = (P.map fun ω ↦ (U ω, V ω)).toMeasure :=
    PMF.toMeasure_map (fun ω ↦ (U ω, V ω)) P Measurable.of_discrete
  have hsing_snd : ∀ v : β, ρ.snd.real {v} = (P.map V v).toReal := fun v ↦ by
    rw [hsnd, Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton v)]
  have hsing_joint : ∀ (a : α) (v : β),
      ρ.real {(a, v)} = ∑ ω : Ω, if U ω = a ∧ V ω = v then (P ω).toReal else 0 := fun a v ↦ by
    rw [hρ_eq, Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton (a, v)),
      PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum fun ω _ ↦ by split_ifs <;> simp [P.apply_ne_top]]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hUa : U ω = a <;> by_cases hVv : V ω = v <;>
      simp [hUa, hVv, show a = U ω ↔ U ω = a from eq_comm,
        show v = V ω ↔ V ω = v from eq_comm]
  rw [condEntropyRVReal_def, condEntropyReal_def]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hv : P.map V v = 0
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd hv h]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have hzero : ρ.real {(a, v)} = 0 := by
      rw [hsing_joint]
      refine Finset.sum_eq_zero fun ω _ ↦ ?_
      split_ifs with hcond
      · have hle : P ω ≤ P.map V v := by
          rw [PMF.map_apply, tsum_fintype]
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ ω))
          simp [hcond.2]
        simp [le_antisymm (hle.trans_eq hv) zero_le]
      · rfl
    change ρ.real {(a, v)} * Real.log (ρ.snd.real {v} / ρ.real {(a, v)}) = 0
    rw [hzero, zero_mul]
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hv h, pmfShannonEntropyReal_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hv_pos : 0 < (P.map V v).toReal := ENNReal.toReal_pos hv ((P.map V).apply_ne_top v)
    have hcond_apply : (condPMF P U V v a).toReal = ρ.real {(a, v)} / (P.map V v).toReal := by
      rw [toReal_condPMF_apply P U V hv a, hsing_joint a v]
    have hj : ρ.real {(a, v)} = (P.map V v).toReal * (condPMF P U V v a).toReal := by
      rw [hcond_apply, mul_div_cancel₀ _ hv_pos.ne']
    rw [hsing_snd v, hj, Real.negMulLog_def]
    by_cases hca : (condPMF P U V v a).toReal = 0
    · simp [hca]
    · rw [div_mul_cancel_left₀ hv_pos.ne', Real.log_inv]; ring

/-- Expectation over `ω : Ω` of `pmfShannonEntropyReal (condPMF P U V (V ω))` equals
`condEntropyRVReal U V P.toMeasure`. -/
lemma sum_toReal_mul_pmfShannonEntropyReal_condPMF {Ω α β : Type*}
    [Fintype Ω] [Fintype α] [Fintype β] [Nonempty α]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (P : PMF Ω) (U : Ω → α) (V : Ω → β) :
    (∑ ω : Ω, (P ω).toReal * pmfShannonEntropyReal (condPMF P U V (V ω))) =
      condEntropyRVReal U V P.toMeasure := by
  classical
  rw [condEntropyRVReal_toMeasure_eq_sum_condPMF,
    ← Finset.sum_fiberwise_of_maps_to (g := V) (fun ω _ ↦ Finset.mem_univ (V ω))]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hfactor : (∑ ω ∈ Finset.univ.filter (fun ω ↦ V ω = v),
        (P ω).toReal * pmfShannonEntropyReal (condPMF P U V (V ω))) =
      (∑ ω ∈ Finset.univ.filter (fun ω ↦ V ω = v), (P ω).toReal) *
        pmfShannonEntropyReal (condPMF P U V v) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun ω hω ↦ by rw [(Finset.mem_filter.mp hω).2]
  have hsum_v :
      (∑ ω ∈ Finset.univ.filter (fun ω ↦ V ω = v), (P ω).toReal) = (P.map V v).toReal := by
    rw [PMF.map_apply, tsum_fintype, Finset.sum_filter,
      ENNReal.toReal_sum fun ω _ ↦ by split_ifs <;> simp [P.apply_ne_top]]
    exact Finset.sum_congr rfl fun ω _ ↦ by
      by_cases hV : V ω = v <;> simp [hV, show v = V ω ↔ V ω = v from eq_comm]
  rw [hfactor, hsum_v]
  by_cases hv : P.map V v = 0
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd hv h, hv, ENNReal.toReal_zero, zero_mul]
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hv h]

/-- Padded stopped-output representation $Y^T$ as a fixed-length vector in `Fin N → Option Y`,
keeping `some (y i)` for `i < vlc.stopTime y` and `none` thereafter. -/
def stoppedOutputPad {X Y : Type*} {M N : ℕ} (vlc : VLC X Y M N) (y : Fin N → Y) :
    Fin N → Option Y :=
  fun i ↦ if i.1 < vlc.stopTime y then some (y i) else none

/-- Definitional unfolding of `stoppedOutputPad`. -/
lemma stoppedOutputPad_def {X Y : Type*} {M N : ℕ} (vlc : VLC X Y M N) (y : Fin N → Y) :
    stoppedOutputPad vlc y = fun i ↦ if i.1 < vlc.stopTime y then some (y i) else none := by rfl

/-- Pointwise evaluation of `stoppedOutputPad`. -/
@[simp, grind =]
lemma stoppedOutputPad_apply {X Y : Type*} {M N : ℕ} (vlc : VLC X Y M N) (y : Fin N → Y)
    (i : Fin N) :
    stoppedOutputPad vlc y i = if i.1 < vlc.stopTime y then some (y i) else none := by rfl

/-- Equality of `stoppedOutputPad vlc y` and `stoppedOutputPad vlc y'` is equivalent to matching
stopping times and matching output prefixes up to `vlc.stopTime y`. -/
lemma stoppedOutputPad_eq_iff {X Y : Type*} {M N : ℕ} (vlc : VLC X Y M N) (y y' : Fin N → Y) :
    stoppedOutputPad vlc y = stoppedOutputPad vlc y' ↔
      vlc.stopTime y = vlc.stopTime y' ∧
        ∀ i : Fin (vlc.stopTime y),
          y ⟨i.1, Nat.lt_of_lt_of_le i.2 (vlc.stopTime_le y)⟩ =
            y' ⟨i.1, Nat.lt_of_lt_of_le i.2 (vlc.stopTime_le y)⟩ := by
  constructor
  · intro heq
    have hstop : vlc.stopTime y = vlc.stopTime y' := by
      let t := min (vlc.stopTime y) (vlc.stopTime y')
      have ht_le : t ≤ N := (min_le_left _ _).trans (vlc.stopTime_le y)
      have hcausal := vlc.stopTime_causal t ht_le y y' fun i ↦ by
        have hcomp := congrFun heq ⟨i.1, Nat.lt_of_lt_of_le i.2 ht_le⟩
        simpa [stoppedOutputPad_apply, lt_of_lt_of_le i.2 (min_le_left _ _),
          lt_of_lt_of_le i.2 (min_le_right _ _)] using hcomp
      rcases le_total (vlc.stopTime y) (vlc.stopTime y') with hle | hle
      · exact (min_eq_left hle).symm.trans (hcausal.mp (min_eq_left hle).symm).symm
      · exact (hcausal.mpr (min_eq_right hle).symm).trans (min_eq_right hle).symm.symm
    refine ⟨hstop, fun i ↦ ?_⟩
    have hcomp := congrFun heq ⟨i.1, Nat.lt_of_lt_of_le i.2 (vlc.stopTime_le y)⟩
    simpa [stoppedOutputPad_apply, i.2, lt_of_lt_of_eq i.2 hstop] using hcomp
  · rintro ⟨hstop, hpref⟩
    funext i
    rw [stoppedOutputPad_apply, stoppedOutputPad_apply, ← hstop]
    split_ifs with hi
    · exact congrArg some (hpref ⟨i.1, hi⟩)
    · rfl

/-- Equality of `stoppedOutputPad` with a fixed `y₀` is equivalent to prefix agreement up to
`vlc.stopTime y₀`. -/
lemma stoppedOutputPad_eq_iff_prefix {X Y : Type*} {M N : ℕ} (vlc : VLC X Y M N)
    (y y₀ : Fin N → Y) :
    stoppedOutputPad vlc y = stoppedOutputPad vlc y₀ ↔
      takePrefix (vlc.stopTime y₀) (vlc.stopTime_le y₀) y =
        takePrefix (vlc.stopTime y₀) (vlc.stopTime_le y₀) y₀ := by
  constructor
  · intro h
    obtain ⟨hstop, hpref⟩ := (stoppedOutputPad_eq_iff vlc y y₀).1 h
    funext i
    simp only [takePrefix_apply]
    exact hpref ⟨i.1, lt_of_lt_of_eq i.2 hstop.symm⟩
  · intro h
    have hpref : ∀ i : Fin (vlc.stopTime y₀),
        y ⟨i.1, Nat.lt_of_lt_of_le i.2 (vlc.stopTime_le y₀)⟩ =
          y₀ ⟨i.1, Nat.lt_of_lt_of_le i.2 (vlc.stopTime_le y₀)⟩ := fun i ↦ by
      simpa [takePrefix_apply] using congrFun h i
    have hstop : vlc.stopTime y = vlc.stopTime y₀ :=
      (vlc.stopTime_causal (vlc.stopTime y₀) (vlc.stopTime_le y₀) y y₀ hpref).mpr rfl
    exact (stoppedOutputPad_eq_iff vlc y y₀).2 ⟨hstop, fun i ↦ hpref ⟨i.1, hstop ▸ i.2⟩⟩

private lemma vlc_decode_congr {X Y : Type*} {M N : ℕ} (vlc : VLC X Y M N)
    {y₁ y₂ : Fin N → Y} (hstop : vlc.stopTime y₁ = vlc.stopTime y₂)
    (hpref : ∀ i : Fin (vlc.stopTime y₁),
      y₁ ⟨i.1, Nat.lt_of_lt_of_le i.2 (vlc.stopTime_le y₁)⟩ =
        y₂ ⟨i.1, Nat.lt_of_lt_of_le i.2 (vlc.stopTime_le y₁)⟩) :
    vlc.decode y₁ = vlc.decode y₂ := by
  rw [VLC.decode_def, VLC.decode_def]
  have haux : ∀ (t₁ t₂ : Fin N) (ht : t₁ = t₂)
      (f₁ : Fin (t₁.1 + 1) → Y) (f₂ : Fin (t₂.1 + 1) → Y),
      (∀ i : Fin (t₁.1 + 1), f₁ i = f₂ ⟨i.1, ht ▸ i.2⟩) →
      vlc.decoder t₁ f₁ = vlc.decoder t₂ f₂ := fun t₁ t₂ ht f₁ f₂ hf ↦ by
    subst ht; congr 1; exact funext hf
  refine haux _ _ (Fin.ext (by simp [hstop])) _ _ fun i ↦ ?_
  have hi_lt : i.1 < vlc.stopTime y₁ - 1 + 1 := i.2
  have hpos : 1 ≤ vlc.stopTime y₁ := vlc.stopTime_pos y₁
  exact hpref ⟨i.1, by omega⟩

/-- Expected fixed-time `condMsgEntropy` equals `condEntropyRVReal` of `W` given `Y^{min t N}`. -/
theorem expected_condMsgEntropy_eq_condEntropyRVReal {X Y S : Type*}
    [Fintype X] [Fintype Y] [Fintype S] {M N : ℕ} [NeZero M]
    (Q : S → DiscreteChannel X Y) (stateKernel : StateKernel X S)
    (vlc : VLC X Y M N) (t : ℕ) :
    (∑ ω : Fin M × (Fin N → X × S × Y),
      (vlcJointPMF Q stateKernel vlc ω).toReal *
        condMsgEntropy Q stateKernel vlc t ω) =
      let _ : MeasurableSpace (Fin M) := ⊤
      let _ : MeasurableSingletonClass (Fin M) := ⟨fun _ ↦ trivial⟩
      let _ : MeasurableSpace (Fin (min t N) → Y) := ⊤
      let _ : MeasurableSingletonClass (Fin (min t N) → Y) := ⟨fun _ ↦ trivial⟩
      let _ : MeasurableSpace (Fin M × (Fin N → X × S × Y)) := ⊤
      let _ : MeasurableSingletonClass (Fin M × (Fin N → X × S × Y)) := ⟨fun _ ↦ trivial⟩
      condEntropyRVReal Prod.fst
        (fun ω : Fin M × (Fin N → X × S × Y) ↦
          takePrefix (min t N) (min_le_right t N) (fun i ↦ (ω.2 i).2.2))
        (vlcJointPMF Q stateKernel vlc).toMeasure := by
  let _ : MeasurableSpace (Fin M) := ⊤
  let _ : MeasurableSingletonClass (Fin M) := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace (Fin (min t N) → Y) := ⊤
  let _ : MeasurableSingletonClass (Fin (min t N) → Y) := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace (Fin M × (Fin N → X × S × Y)) := ⊤
  let _ : MeasurableSingletonClass (Fin M × (Fin N → X × S × Y)) := ⟨fun _ ↦ trivial⟩
  simp_rw [condMsgEntropy_def]
  exact sum_toReal_mul_pmfShannonEntropyReal_condPMF
    (vlcJointPMF Q stateKernel vlc) Prod.fst
    (fun ω ↦ takePrefix (min t N) (min_le_right t N) (fun i ↦ (ω.2 i).2.2))

/-- Expected stopped conditional message entropy $\mathbb{E}[H_T]$ equals
`condEntropyRVReal` of `W` given `stoppedOutputPad vlc Y`. -/
theorem expected_stopped_condMsgEntropy_eq_condEntropyRVReal {X Y S : Type*}
    [Fintype X] [Fintype Y] [Fintype S] {M N : ℕ} [NeZero M]
    (Q : S → DiscreteChannel X Y) (stateKernel : StateKernel X S)
    (vlc : VLC X Y M N) :
    (∑ ω : Fin M × (Fin N → X × S × Y),
      (vlcJointPMF Q stateKernel vlc ω).toReal *
        condMsgEntropy Q stateKernel vlc (vlc.stopTime (fun i ↦ (ω.2 i).2.2)) ω) =
      let _ : MeasurableSpace (Fin M) := ⊤
      let _ : MeasurableSingletonClass (Fin M) := ⟨fun _ ↦ trivial⟩
      let _ : MeasurableSpace (Fin N → Option Y) := ⊤
      let _ : MeasurableSingletonClass (Fin N → Option Y) := ⟨fun _ ↦ trivial⟩
      let _ : MeasurableSpace (Fin M × (Fin N → X × S × Y)) := ⊤
      let _ : MeasurableSingletonClass (Fin M × (Fin N → X × S × Y)) := ⟨fun _ ↦ trivial⟩
      condEntropyRVReal Prod.fst
        (fun ω : Fin M × (Fin N → X × S × Y) ↦
          stoppedOutputPad vlc (fun i ↦ (ω.2 i).2.2))
        (vlcJointPMF Q stateKernel vlc).toMeasure := by
  let _ : MeasurableSpace (Fin M) := ⊤
  let _ : MeasurableSingletonClass (Fin M) := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace (Fin N → Option Y) := ⊤
  let _ : MeasurableSingletonClass (Fin N → Option Y) := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace (Fin M × (Fin N → X × S × Y)) := ⊤
  let _ : MeasurableSingletonClass (Fin M × (Fin N → X × S × Y)) := ⟨fun _ ↦ trivial⟩
  let P := vlcJointPMF Q stateKernel vlc
  let V : Fin M × (Fin N → X × S × Y) → Fin N → Option Y :=
    fun ω ↦ stoppedOutputPad vlc (fun i ↦ (ω.2 i).2.2)
  rw [← sum_toReal_mul_pmfShannonEntropyReal_condPMF P Prod.fst V]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hPω : P ω = 0
  · simp [P, hPω]
  · rw [condMsgEntropy_def]
    dsimp only
    congr 2
    let t := vlc.stopTime (fun i ↦ (ω.2 i).2.2)
    have ht_le : t ≤ N := vlc.stopTime_le _
    refine condPMF_eq_of_fiber_iff P Prod.fst _ V hPω fun ω' ↦ ?_
    have hmin : min t N = t := min_eq_left ht_le
    have hpre :
        (takePrefix (min t N) (min_le_right t N) (fun i ↦ (ω'.2 i).2.2) =
          takePrefix (min t N) (min_le_right t N) (fun i ↦ (ω.2 i).2.2)) ↔
        takePrefix t ht_le (fun i ↦ (ω'.2 i).2.2) =
          takePrefix t ht_le (fun i ↦ (ω.2 i).2.2) := by
      constructor <;> intro h <;> funext i
      · simpa only [takePrefix_apply] using congrFun h ⟨i.1, hmin.symm ▸ i.2⟩
      · simpa only [takePrefix_apply] using congrFun h ⟨i.1, lt_of_lt_of_eq i.2 hmin⟩
    exact hpre.trans (stoppedOutputPad_eq_iff_prefix vlc _ _).symm

/-- **Terminal vs stopped conditional entropy** (`eq:Fanos`, `main_arxiv.tex:351`,
`proof_lem_S.tex:69`): $\mathbb{E}[H_N] \le \mathbb{E}[H_T]$. -/
theorem expected_condMsgEntropy_N_le_expected_stopped {X Y S : Type*}
    [Fintype X] [Fintype Y] [Fintype S] {M N : ℕ} [NeZero M]
    (Q : S → DiscreteChannel X Y) (stateKernel : StateKernel X S) (vlc : VLC X Y M N) :
    (∑ ω : Fin M × (Fin N → X × S × Y),
      (vlcJointPMF Q stateKernel vlc ω).toReal *
        condMsgEntropy Q stateKernel vlc N ω) ≤
    ∑ ω : Fin M × (Fin N → X × S × Y),
      (vlcJointPMF Q stateKernel vlc ω).toReal *
        condMsgEntropy Q stateKernel vlc (vlc.stopTime (fun i ↦ (ω.2 i).2.2)) ω := by
  let _ : MeasurableSpace (Fin M) := ⊤
  let _ : MeasurableSingletonClass (Fin M) := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace (Fin (min N N) → Y) := ⊤
  let _ : MeasurableSingletonClass (Fin (min N N) → Y) := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace (Fin N → Option Y) := ⊤
  let _ : MeasurableSingletonClass (Fin N → Option Y) := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace (Fin M × (Fin N → X × S × Y)) := ⊤
  let _ : MeasurableSingletonClass (Fin M × (Fin N → X × S × Y)) := ⟨fun _ ↦ trivial⟩
  rw [expected_condMsgEntropy_eq_condEntropyRVReal,
    expected_stopped_condMsgEntropy_eq_condEntropyRVReal]
  let V_N : Fin M × (Fin N → X × S × Y) → (Fin (min N N) → Y) :=
    fun ω ↦ takePrefix (min N N) (min_le_right N N) (fun i ↦ (ω.2 i).2.2)
  let hpad : (Fin (min N N) → Y) → (Fin N → Option Y) :=
    fun y ↦ stoppedOutputPad vlc fun i ↦ y ⟨i.1, (min_self N).symm ▸ i.2⟩
  have hcomp :
      (fun ω : Fin M × (Fin N → X × S × Y) ↦
        stoppedOutputPad vlc (fun i ↦ (ω.2 i).2.2)) = hpad ∘ V_N := by
    funext ω; dsimp only [Function.comp_apply, hpad]; congr 1; funext i
    simp [V_N, takePrefix_apply]
  rw [hcomp]
  exact condEntropyRVReal_le_comp_right
    AEMeasurable.of_discrete AEMeasurable.of_discrete Measurable.of_discrete

/-- **Fano's inequality for variable-length codes** (`eq:Fanos`, `main_arxiv.tex:350-352`):
$\mathbb{E}[H_T] \le h_b(P_e) + P_e \log M$. -/
theorem vlc_fano_inequality {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S]
    {M N : ℕ} [NeZero M] (Q : S → DiscreteChannel X Y) (stateKernel : StateKernel X S)
    (vlc : VLC X Y M N) :
    (∑ ω : Fin M × (Fin N → X × S × Y),
      (vlcJointPMF Q stateKernel vlc ω).toReal *
        condMsgEntropy Q stateKernel vlc (vlc.stopTime (fun i ↦ (ω.2 i).2.2)) ω) ≤
      Real.binEntropy (vlc.errorProb Q stateKernel) +
        vlc.errorProb Q stateKernel * Real.log (M : ℝ) := by
  classical
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (NeZero.pos M)) with hM1 | hM2
  · have hM_real : (M : ℝ) = 1 := by exact_mod_cast hM1.symm
    have hM0 : ∀ ω, condMsgEntropy Q stateKernel vlc
        (vlc.stopTime (fun i ↦ (ω.2 i).2.2)) ω = 0 := fun ω ↦
      le_antisymm ((condMsgEntropy_le_log Q stateKernel vlc _ ω).trans_eq
        (by rw [hM_real, Real.log_one])) (condMsgEntropy_nonneg _ _ _ _ _)
    rw [Finset.sum_eq_zero fun ω _ ↦ by simp [hM0 ω], hM_real, Real.log_one, mul_zero, add_zero]
    exact Real.binEntropy_nonneg (vlc.errorProb_nonneg Q stateKernel)
      (vlc.errorProb_le_one Q stateKernel)
  · have hcard : 2 ≤ Fintype.card (Fin M) := by
      rw [Fintype.card_fin]; exact Nat.succ_le_of_lt hM2
    let _ : MeasurableSpace (Fin M) := ⊤
    let _ : MeasurableSingletonClass (Fin M) := ⟨fun _ ↦ trivial⟩
    let _ : MeasurableSpace (Fin N → Option Y) := ⊤
    let _ : MeasurableSingletonClass (Fin N → Option Y) := ⟨fun _ ↦ trivial⟩
    let _ : MeasurableSpace (Fin M × (Fin N → X × S × Y)) := ⊤
    let _ : MeasurableSingletonClass (Fin M × (Fin N → X × S × Y)) := ⟨fun _ ↦ trivial⟩
    let P := vlcJointPMF Q stateKernel vlc
    let V : Fin M × (Fin N → X × S × Y) → Fin N → Option Y :=
      fun ω ↦ stoppedOutputPad vlc (fun i ↦ (ω.2 i).2.2)
    let gHat : (Fin N → Option Y) → Fin M := fun pad ↦
      if h : ∃ y : Fin N → Y, stoppedOutputPad vlc y = pad
      then vlc.decode h.choose else ⟨0, NeZero.pos M⟩
    have hgHat : ∀ y : Fin N → Y, gHat (stoppedOutputPad vlc y) = vlc.decode y := fun y ↦ by
      have hex : ∃ y' : Fin N → Y, stoppedOutputPad vlc y' = stoppedOutputPad vlc y := ⟨y, rfl⟩
      dsimp only [gHat]; split_ifs
      obtain ⟨hstop, hpref⟩ := (stoppedOutputPad_eq_iff vlc hex.choose y).1 hex.choose_spec
      exact vlc_decode_congr vlc hstop hpref
    have herr : P.toMeasure.real {ω | gHat (V ω) ≠ ω.1} = vlc.errorProb Q stateKernel := by
      have hset : {ω : Fin M × (Fin N → X × S × Y) | gHat (V ω) ≠ ω.1} =
          {ω | vlc.decode (fun i ↦ (ω.2 i).2.2) ≠ ω.1} := by
        ext ω; simp only [Set.mem_ofPred_eq, V, hgHat]
      rw [hset, VLC.errorProb_def, Measure.real,
        PMF.toMeasure_apply_fintype P {ω | vlc.decode (fun i ↦ (ω.2 i).2.2) ≠ ω.1},
        ENNReal.toReal_sum fun ω _ ↦ by
          by_cases h : vlc.decode (fun i ↦ (ω.2 i).2.2) ≠ ω.1 <;>
            simp [Set.indicator, h, P.apply_ne_top]]
      exact Finset.sum_congr rfl fun ω _ ↦ by
        by_cases h : vlc.decode (fun i ↦ (ω.2 i).2.2) ≠ ω.1 <;>
          simp [Set.mem_ofPred_eq, h, P]
    have hfano := condEntropyRVReal_le_binEntropy_add_mul_log hcard
      (U := Prod.fst) (V := V) (P := P.toMeasure)
      AEMeasurable.of_discrete AEMeasurable.of_discrete (Measurable.of_discrete (f := gHat))
    rw [← expected_stopped_condMsgEntropy_eq_condEntropyRVReal Q stateKernel vlc,
      herr, Fintype.card_fin] at hfano
    have hM_real : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hM2
    have hmul : vlc.errorProb Q stateKernel * Real.log ((M : ℝ) - 1) ≤
        vlc.errorProb Q stateKernel * Real.log (M : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith))
        (vlc.errorProb_nonneg Q stateKernel)
    linarith

end StoppedEntropyAndFano

/-! ### Entropy lower bound, grouping identity, and Burnashev's Lemma 7 -/

section EntropyAndBurnashev

/-- **Proposition** (`proof_lem_logdrift.tex:21-23`): if every atom of a finite distribution
`p : PMF W` has probability at most `1 / 2`, then `Real.log 2 ≤ pmfShannonEntropyReal p`. -/
theorem proposition_pmfShannonEntropy_ge_log_two {W : Type*} [Fintype W] (p : PMF W)
    (hp : ∀ w : W, (p w).toReal ≤ 1 / 2) :
    Real.log 2 ≤ pmfShannonEntropyReal p := by
  rw [pmfShannonEntropyReal_def]
  have hterm : ∀ w : W, (p w).toReal * Real.log 2 ≤ Real.negMulLog (p w).toReal := fun w ↦ by
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ (p w).toReal) with hw0 | hwpos
    · simp [← hw0]
    · have hlog : Real.log (p w).toReal ≤ -Real.log 2 := by
        simpa [Real.log_inv] using Real.log_le_log hwpos (hp w)
      rw [Real.negMulLog_def]
      nlinarith
  have hsum := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) ↦ hterm w
  rwa [← Finset.sum_mul, p.sum_toReal_eq_one, one_mul] at hsum

/-- **Grouping entropy identity** (`eq:Htld eq 1`, `proof_lem_logdrift.tex:16`): grouping around
any single outcome `w₀ : W` expresses `pmfShannonEntropyReal p` in terms of `Real.binEntropy` and
the conditional entropy on `w ≠ w₀`. -/
theorem grouping_entropy_identity {W : Type*} [Fintype W] [DecidableEq W]
    (p : PMF W) (w₀ : W) :
    pmfShannonEntropyReal p =
      Real.binEntropy (p w₀).toReal +
        if h : p.map (fun w ↦ decide (w = w₀)) false ≠ 0 then
          (1 - (p w₀).toReal) *
            pmfShannonEntropyReal (p.fiberCond (fun w ↦ decide (w = w₀)) false h)
        else 0 := by
  set f : W → Bool := fun w ↦ decide (w = w₀)
  have hmap_true : p.map f true = p w₀ := by
    rw [PMF.map_apply, tsum_eq_single w₀]
    · simp [f]
    · intro w hw
      simp [f, hw]
  have hmap_false_toReal : (p.map f false).toReal = 1 - (p w₀).toReal := by
    have hsum := (p.map f).sum_toReal_eq_one
    rw [Fintype.sum_bool, hmap_true] at hsum
    linarith
  have hmap_ent : pmfShannonEntropyReal (p.map f) = Real.binEntropy (p w₀).toReal := by
    rw [pmfShannonEntropyReal_def, Fintype.sum_bool, hmap_true, hmap_false_toReal,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  have hfiber_true : ∀ hy : p.map f true ≠ 0,
      pmfShannonEntropyReal (p.fiberCond f true hy) = 0 := fun hy ↦ by
    have hpure : p.fiberCond f true hy = PMF.pure w₀ := by
      ext w
      rw [PMF.fiberCond_apply, hmap_true]
      by_cases hw : w = w₀
      · subst hw
        have hne : p w ≠ 0 := by simpa [hmap_true] using hy
        simp [f, ENNReal.mul_inv_cancel hne (p.apply_ne_top w)]
      · simp [f, hw]
    rw [hpure, pmfShannonEntropyReal_pure]
  rw [pmfShannonEntropyReal_grouping p f, hmap_ent, Fintype.sum_bool]
  congr 1
  have htrue_zero :
      (if hy : p.map f true ≠ 0 then
        (p.map f true).toReal * pmfShannonEntropyReal (p.fiberCond f true hy)
      else 0) = 0 := by
    split_ifs with hy
    · rw [hfiber_true hy, mul_zero]
    · rfl
  rw [htrue_zero, zero_add]
  split_ifs with hf
  · rw [hmap_false_toReal]
  · rfl

/-- Binary entropy of any atom probability `(p w₀).toReal` bounds `pmfShannonEntropyReal p`
from below. -/
theorem binEntropy_le_pmfShannonEntropyReal {W : Type*} [Fintype W]
    (p : PMF W) (w₀ : W) :
    Real.binEntropy (p w₀).toReal ≤ pmfShannonEntropyReal p := by
  classical
  rw [grouping_entropy_identity p w₀]
  refine le_add_of_nonneg_right ?_
  split_ifs
  · exact mul_nonneg
      (sub_nonneg.mpr ((ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one p w₀)).trans_eq
        ENNReal.toReal_one))
      (pmfShannonEntropyReal_nonneg _)
  · exact le_rfl

/-- If `pmfShannonEntropyReal p < Real.log 2`, some atom has probability strictly exceeding
`1 / 2`. -/
theorem exists_half_lt_of_pmfShannonEntropyReal_lt_log_two {W : Type*} [Fintype W] (p : PMF W)
    (hp : pmfShannonEntropyReal p < Real.log 2) :
    ∃ w : W, 1 / 2 < (p w).toReal := by
  by_contra h
  push Not at h
  exact absurd (proposition_pmfShannonEntropy_ge_log_two p h) (not_le_of_gt hp)

/-- **Burnashev's Lemma 7** (`proof_lem_logdrift.tex:38-43`): log-sum supremum inequality for
nonnegative weights `p l`, nonnegative numerators `μ i`, and positive denominators `β i l`. -/
theorem burnashev_lemma7 {ι κ : Type*} {sI : Finset ι} (hsI : sI.Nonempty) {sL : Finset κ}
    {p : κ → ℝ} {μ : ι → ℝ} {β : ι → κ → ℝ}
    (hp : ∀ l ∈ sL, 0 ≤ p l) (hμ : ∀ i ∈ sI, 0 ≤ μ i)
    (hβ : ∀ i ∈ sI, ∀ l ∈ sL, 0 < β i l) :
    ∑ l ∈ sL, p l * Real.log ((∑ i ∈ sI, μ i) / (∑ i ∈ sI, β i l)) ≤
      sI.sup' hsI fun i ↦ ∑ l ∈ sL, p l * Real.log (μ i / β i l) := by
  set M : ℝ := ∑ i ∈ sI, μ i
  have hM_nn : 0 ≤ M := Finset.sum_nonneg hμ
  rcases hM_nn.eq_or_lt with hM0 | hMpos
  · have hμ0 : ∀ i ∈ sI, μ i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hμ).1 hM0.symm
    have hLHS : ∑ l ∈ sL, p l * Real.log (M / ∑ i ∈ sI, β i l) = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by simp [← hM0]
    have hRHS : (sI.sup' hsI fun i ↦ ∑ l ∈ sL, p l * Real.log (μ i / β i l)) = 0 := by
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le hsI _ fun i hi ↦ ?_
        simp [hμ0 i hi]
      · obtain ⟨i₀, hi₀⟩ := hsI
        have h0 : ∑ l ∈ sL, p l * Real.log (μ i₀ / β i₀ l) = 0 := by simp [hμ0 i₀ hi₀]
        exact h0 ▸ Finset.le_sup' (fun i ↦ ∑ l ∈ sL, p l * Real.log (μ i / β i l)) hi₀
    rw [hLHS, hRHS]
  · have hstep : ∀ l ∈ sL,
        p l * Real.log (M / ∑ i ∈ sI, β i l) ≤
          ∑ i ∈ sI, (μ i / M) * (p l * Real.log (μ i / β i l)) := fun l hl ↦ by
      have hls := sum_mul_log_div_le hsI hμ (fun i hi ↦ hβ i hi l hl)
      have hdiv := mul_le_mul_of_nonneg_left hls (div_nonneg (hp l hl) hMpos.le)
      have hL : (p l / M) * (M * Real.log (M / ∑ i ∈ sI, β i l)) =
          p l * Real.log (M / ∑ i ∈ sI, β i l) := by
        have hMne := hMpos.ne'
        field_simp
      have hR : (p l / M) * ∑ i ∈ sI, μ i * Real.log (μ i / β i l) =
          ∑ i ∈ sI, (μ i / M) * (p l * Real.log (μ i / β i l)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rwa [hL, hR] at hdiv
    calc
      ∑ l ∈ sL, p l * Real.log (M / ∑ i ∈ sI, β i l)
          ≤ ∑ l ∈ sL, ∑ i ∈ sI, (μ i / M) * (p l * Real.log (μ i / β i l)) :=
        Finset.sum_le_sum hstep
      _ = ∑ i ∈ sI, (μ i / M) * ∑ l ∈ sL, p l * Real.log (μ i / β i l) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.mul_sum]
      _ ≤ ∑ i ∈ sI, (μ i / M) *
            sI.sup' hsI (fun i' ↦ ∑ l ∈ sL, p l * Real.log (μ i' / β i' l)) := by
        refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_
          (div_nonneg (hμ i hi) hMpos.le)
        exact Finset.le_sup' (fun i' ↦ ∑ l ∈ sL, p l * Real.log (μ i' / β i' l)) hi
      _ = sI.sup' hsI fun i ↦ ∑ l ∈ sL, p l * Real.log (μ i / β i l) := by
        rw [← Finset.sum_mul, ← Finset.sum_div, div_self hMpos.ne', one_mul]

end EntropyAndBurnashev

end Papers.arxiv_2202_09933

end
