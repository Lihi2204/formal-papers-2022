module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Rigter, Danial Dervovic, Parisa
   Hassanzadeh, Jason Long, Parisa Zehtabi, Daniele Magazzeni, "Optimal Admission Control for
   Multiclass Queues with Time-Varying Arrival Rates via State Abstraction", arXiv:2203.08019
   (v1), https://arxiv.org/abs/2203.08019. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_08019.Model
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.StrongLaw
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Probability.StrongLaw

/-!
# Order-Statistic State Aggregation and Monte Carlo Approximation (`arXiv:2203.08019v1`)

This module formalizes the order-statistic summary feature vector `v_{\mathbf{n}}^{os}` and its
Monte Carlo estimator for multiclass server allocations (`tex/methods_aggregation.tex:68-74`,
`tex/supplementary.tex:317-337`).

## Main declarations

* `Papers.arxiv_2203_08019.slotClass`, `Papers.arxiv_2203_08019.slotMeasure`,
  `Papers.arxiv_2203_08019.serverTimeMeasure`: deterministic slot assignment matching the busy
  counts `n.counts k` and idle count `Nserv - totalBusy n`, and the resulting product law on
  server completion times `Fin Nserv → ℝ`.
* `Papers.arxiv_2203_08019.freeThresholdTime`: completion time `t_{N_f ≥ q}` until at least
  `q` servers are free, defined via `TauCeti.orderStatistic`.
* `Papers.arxiv_2203_08019.orderStatFeatureVec`: expected threshold vector
  `v_{\mathbf{n}}^{os}(q) = 𝔼[t_{N_f ≥ q} ∣ n]` with zero-threshold, idle-slot vanishing,
  positivity above idle capacity, and monotonicity properties.
* `Papers.arxiv_2203_08019.mcOrderStatEstimate`,
  `Papers.arxiv_2203_08019.tendsto_mcOrderStatEstimate_infinitePi_ae`,
  `Papers.arxiv_2203_08019.tendsto_mcOrderStatEstimate_ae`: Monte Carlo estimator and almost
  sure strong-law convergence (`TauCeti.Probability.strong_law_ae_infinitePi` and
  `ProbabilityTheory.strong_law_ae`).

## Source correspondence

* `tex/methods_aggregation.tex:68-74` and `tex/supplementary.tex:317-337`: order-statistic state
  abstraction feature vector `v_{\mathbf{n}}^{os}` and Monte Carlo sample-mean approximation.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory TauCeti
open scoped BigOperators Topology

namespace Papers.arxiv_2203_08019

/-! ### Server completion-time product measure -/

section ServerTimeMeasure

private theorem slotCardEq {κ : Type*} [Fintype κ] {Nserv : ℕ}
    (n : ServerAllocation κ Nserv) :
    (∑ i : Fin (Fintype.card κ), n.counts ((Fintype.equivFin κ).symm i)) +
      (Nserv - ServerAllocation.totalBusy n) = Nserv := by
  have hsum :
      ∑ i : Fin (Fintype.card κ), n.counts ((Fintype.equivFin κ).symm i) =
        ServerAllocation.totalBusy n := by
    rw [ServerAllocation.totalBusy_def]
    exact (Fintype.equivFin κ).symm.sum_comp n.counts
  rw [hsum]
  exact Nat.add_sub_of_le n.totalBusy_le

private def slotEquiv {κ : Type*} [Fintype κ] {Nserv : ℕ}
    (n : ServerAllocation κ Nserv) :
    ((i : Fin (Fintype.card κ)) ×
        Fin (n.counts ((Fintype.equivFin κ).symm i))) ⊕
      Fin (Nserv - ServerAllocation.totalBusy n) ≃ Fin Nserv :=
  (finSigmaFinEquiv.sumCongr (Equiv.refl _)).trans
    (finSumFinEquiv.trans (finCongr (slotCardEq n)))

variable {κ : Type*} [Fintype κ] {Nserv : ℕ}

/-- Deterministic assignment of each server slot `s : Fin Nserv` to either a busy task class
`some k` (allocating `n.counts k` slots to class `k`) or idle `none` (allocating
`Nserv - totalBusy n` slots). -/
def slotClass (n : ServerAllocation κ Nserv) (s : Fin Nserv) : Option κ :=
  match (slotEquiv n).symm s with
  | Sum.inl p => some ((Fintype.equivFin κ).symm p.1)
  | Sum.inr _ => none

/-- Exact multiplicity of busy server slots assigned to class `k` under `slotClass n`. -/
theorem card_slotClass_some [DecidableEq κ] (n : ServerAllocation κ Nserv) (k : κ) :
    #{s : Fin Nserv | slotClass n s = some k} = n.counts k := by
  have hcard : n.counts k = #(Finset.univ : Finset (Fin (n.counts k))) := by simp
  rw [hcard]
  symm
  refine Finset.card_bij
    (fun (j : Fin (n.counts k)) _ ↦
      slotEquiv n (Sum.inl ⟨Fintype.equivFin κ k,
        j.cast (congrArg n.counts ((Fintype.equivFin κ).symm_apply_apply k).symm)⟩))
    (fun j _ ↦ ?_)
    (fun j₁ _ j₂ _ heq ↦ ?_)
    (fun s hs ↦ ?_)
  · rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, slotClass, Equiv.symm_apply_apply]
  · have hsum := (slotEquiv n).injective heq
    simp only [Sum.inl.injEq, Sigma.mk.injEq, true_and] at hsum
    have hcast := eq_of_heq hsum
    exact Fin.ext (by simpa using congrArg Fin.val hcast)
  · rw [Finset.mem_filter] at hs
    simp only [Finset.mem_univ, true_and, slotClass] at hs
    cases h : (slotEquiv n).symm s with
    | inr r => simp [h] at hs
    | inl p =>
      rcases p with ⟨p1, p2⟩
      rw [h] at hs
      have hp1 : p1 = Fintype.equivFin κ k :=
        (Equiv.symm_apply_eq (Fintype.equivFin κ)).mp (Option.some.inj hs)
      subst hp1
      have hbound : p2.1 < n.counts k := by
        simpa only [(Fintype.equivFin κ).symm_apply_apply k] using p2.2
      refine ⟨⟨p2.1, hbound⟩, Finset.mem_univ _, ?_⟩
      have hsig :
          (⟨Fintype.equivFin κ k,
            (⟨p2.1, hbound⟩ : Fin (n.counts k)).cast
              (congrArg n.counts ((Fintype.equivFin κ).symm_apply_apply k).symm)⟩ :
            (i : Fin (Fintype.card κ)) ×
              Fin (n.counts ((Fintype.equivFin κ).symm i))) = ⟨Fintype.equivFin κ k, p2⟩ :=
        congrArg (Sigma.mk (Fintype.equivFin κ k)) (Fin.ext rfl)
      rw [hsig, ← h, Equiv.apply_symm_apply]

/-- Exact number of idle server slots (`(slotClass n s).isNone`) under `slotClass n`. -/
theorem card_slotClass_isNone (n : ServerAllocation κ Nserv) :
    #{s : Fin Nserv | (slotClass n s).isNone} = Nserv - ServerAllocation.totalBusy n := by
  have hcard : Nserv - ServerAllocation.totalBusy n =
      #(Finset.univ : Finset (Fin (Nserv - ServerAllocation.totalBusy n))) := by simp
  rw [hcard]
  symm
  refine Finset.card_bij
    (fun (j : Fin (Nserv - ServerAllocation.totalBusy n)) _ ↦ slotEquiv n (Sum.inr j))
    (fun j _ ↦ ?_)
    (fun j₁ _ j₂ _ heq ↦ ?_)
    (fun s hs ↦ ?_)
  · rw [Finset.mem_filter]
    simp [slotClass]
  · exact Sum.inr.inj ((slotEquiv n).injective heq)
  · rw [Finset.mem_filter] at hs
    simp only [Finset.mem_univ, true_and, slotClass] at hs
    cases h : (slotEquiv n).symm s with
    | inl p => simp [h] at hs
    | inr r => exact ⟨r, Finset.mem_univ _, by rw [← h, Equiv.apply_symm_apply]⟩

/-- Exact number of idle server slots (`slotClass n s = none`) under `slotClass n`. -/
theorem card_slotClass_none (n : ServerAllocation κ Nserv) :
    #{s : Fin Nserv | slotClass n s = none} = Nserv - ServerAllocation.totalBusy n := by
  have hfilter :
      (Finset.univ.filter fun s : Fin Nserv ↦ slotClass n s = none) =
        Finset.univ.filter fun s : Fin Nserv ↦ (slotClass n s).isNone := by
    ext s
    simp [Option.isNone_iff_eq_none]
  rw [hfilter, card_slotClass_isNone]

/-- Under the zero allocation, every server slot is idle. -/
@[simp, grind =]
theorem slotClass_zero (s : Fin Nserv) :
    slotClass (0 : ServerAllocation κ Nserv) s = none := by
  classical
  have hcard : #{s : Fin Nserv | slotClass (0 : ServerAllocation κ Nserv) s = none} = Nserv := by
    rw [card_slotClass_none, ServerAllocation.totalBusy_zero, Nat.sub_zero]
  have huniv :
      (Finset.univ.filter fun s : Fin Nserv ↦
        slotClass (0 : ServerAllocation κ Nserv) s = none) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa using hcard)
  have hs : s ∈ Finset.univ.filter fun t : Fin Nserv ↦
      slotClass (0 : ServerAllocation κ Nserv) t = none := by
    rw [huniv]
    exact Finset.mem_univ s
  exact (Finset.mem_filter.mp hs).2

/-- Completion-time probability law of an individual server slot `s`: `Measure.dirac 0` if
idle, and `expMeasure (mu k)` if processing a task of class `k`. -/
def slotMeasure (mu : κ → ℝ) (n : ServerAllocation κ Nserv) (s : Fin Nserv) : Measure ℝ :=
  match slotClass n s with
  | none => Measure.dirac 0
  | some k => expMeasure (mu k)

theorem slotMeasure_def (mu : κ → ℝ) (n : ServerAllocation κ Nserv) :
    slotMeasure mu n = fun s ↦
      match slotClass n s with
      | none => Measure.dirac 0
      | some k => expMeasure (mu k) := by
  rfl

@[simp, grind =]
theorem slotMeasure_apply (mu : κ → ℝ) (n : ServerAllocation κ Nserv) (s : Fin Nserv) :
    slotMeasure mu n s =
      match slotClass n s with
      | none => Measure.dirac 0
      | some k => expMeasure (mu k) := by
  rfl

theorem slotMeasure_eq_dirac_of_none (mu : κ → ℝ) {n : ServerAllocation κ Nserv} {s : Fin Nserv}
    (hs : slotClass n s = none) :
    slotMeasure mu n s = Measure.dirac 0 := by
  simp [hs]

theorem slotMeasure_eq_exp_of_some (mu : κ → ℝ) {n : ServerAllocation κ Nserv} {s : Fin Nserv}
    {k : κ} (hs : slotClass n s = some k) :
    slotMeasure mu n s = expMeasure (mu k) := by
  simp [hs]

/-- Each slot completion-time law is a probability measure whenever all service rates are
positive. -/
theorem isProbabilityMeasure_slotMeasure {mu : κ → ℝ} (hmu : ∀ k, 0 < mu k)
    (n : ServerAllocation κ Nserv) (s : Fin Nserv) :
    IsProbabilityMeasure (slotMeasure mu n s) := by
  rw [slotMeasure_apply]
  cases h : slotClass n s with
  | none => infer_instance
  | some k => exact isProbabilityMeasure_expMeasure (hmu k)

/-- Every slot completion time is integrable against its slot measure when all service rates are
positive. -/
theorem integrable_id_slotMeasure {mu : κ → ℝ} (hmu : ∀ k, 0 < mu k)
    (n : ServerAllocation κ Nserv) (s : Fin Nserv) :
    Integrable id (slotMeasure mu n s) := by
  rw [slotMeasure_apply]
  cases h : slotClass n s with
  | none => exact integrable_dirac (by simp)
  | some k =>
    change Integrable (fun x : ℝ ↦ x) (expMeasure (mu k))
    simpa only [pow_one] using TauCeti.Probability.integrable_pow_expMeasure (hmu k) 1

/-- Independent product completion-time measure on `Fin Nserv → ℝ` for server allocation `n`,
assigning `expMeasure (mu k)` to the `n.counts k` busy slots of class `k` and `Measure.dirac 0`
to the `Nserv - totalBusy n` idle slots (`tex/supplementary.tex:325`). -/
def serverTimeMeasure (mu : κ → ℝ) (n : ServerAllocation κ Nserv) : Measure (Fin Nserv → ℝ) :=
  Measure.pi fun s : Fin Nserv ↦
    match slotClass n s with
    | none => Measure.dirac 0
    | some k => expMeasure (mu k)

theorem serverTimeMeasure_def (mu : κ → ℝ) (n : ServerAllocation κ Nserv) :
    serverTimeMeasure mu n = Measure.pi fun s : Fin Nserv ↦
      match slotClass n s with
      | none => Measure.dirac 0
      | some k => expMeasure (mu k) := by
  rfl

theorem serverTimeMeasure_eq_pi_slotMeasure (mu : κ → ℝ) (n : ServerAllocation κ Nserv) :
    serverTimeMeasure mu n = Measure.pi (slotMeasure mu n) := by
  rfl

/-- `serverTimeMeasure mu n` is a probability measure whenever all service rates are positive. -/
theorem instIsProbabilityMeasure_serverTimeMeasure {mu : κ → ℝ} (hmu : ∀ k, 0 < mu k)
    (n : ServerAllocation κ Nserv) :
    IsProbabilityMeasure (serverTimeMeasure mu n) := by
  have _ : ∀ s : Fin Nserv, IsProbabilityMeasure (slotMeasure mu n s) :=
    isProbabilityMeasure_slotMeasure hmu n
  rw [serverTimeMeasure_eq_pi_slotMeasure]
  infer_instance

/-- Almost surely under `serverTimeMeasure mu n`, idle slots have completion time `0` and busy
slots have strictly positive completion time. -/
theorem ae_slotTime_spec {mu : κ → ℝ} (hmu : ∀ k, 0 < mu k)
    (n : ServerAllocation κ Nserv) :
    ∀ᵐ (x : Fin Nserv → ℝ) ∂(serverTimeMeasure mu n), ∀ s : Fin Nserv,
      match slotClass n s with
      | none => x s = (0 : ℝ)
      | some _ => (0 : ℝ) < x s := by
  have _ : ∀ s : Fin Nserv, IsProbabilityMeasure (slotMeasure mu n s) :=
    isProbabilityMeasure_slotMeasure hmu n
  rw [ae_all_iff]
  intro s
  have hmp : MeasurePreserving (fun x : Fin Nserv → ℝ ↦ x s)
      (serverTimeMeasure mu n) (slotMeasure mu n s) := by
    rw [serverTimeMeasure_eq_pi_slotMeasure]
    exact measurePreserving_eval (slotMeasure mu n) s
  cases h : slotClass n s with
  | none =>
    have hae : ∀ᵐ y ∂(slotMeasure mu n s), y = (0 : ℝ) := by
      rw [slotMeasure_eq_dirac_of_none mu h, ae_dirac_iff]
      simpa only [Set.ofPred_eq_eq_singleton] using measurableSet_singleton (0 : ℝ)
    have hpull : ∀ᵐ (x : Fin Nserv → ℝ) ∂(serverTimeMeasure mu n), x s = (0 : ℝ) :=
      hmp.quasiMeasurePreserving.ae hae
    filter_upwards [hpull] with x hx
    simpa [h] using hx
  | some k =>
    have hae : ∀ᵐ y ∂(slotMeasure mu n s), (0 : ℝ) < y := by
      rw [slotMeasure_eq_exp_of_some mu h]
      exact TauCeti.Probability.ae_pos_expMeasure (mu k)
    have hpull : ∀ᵐ (x : Fin Nserv → ℝ) ∂(serverTimeMeasure mu n), (0 : ℝ) < x s :=
      hmp.quasiMeasurePreserving.ae hae
    filter_upwards [hpull] with x hx
    simpa [h] using hx

/-- Almost surely under `serverTimeMeasure mu n`, all server completion times are nonnegative. -/
theorem ae_slotTime_nonneg {mu : κ → ℝ} (hmu : ∀ k, 0 < mu k)
    (n : ServerAllocation κ Nserv) :
    ∀ᵐ x ∂(serverTimeMeasure mu n), ∀ s : Fin Nserv, 0 ≤ x s := by
  filter_upwards [ae_slotTime_spec hmu n] with x hx s
  have hs := hx s
  cases h : slotClass n s with
  | none => simp only [h] at hs; exact hs.ge
  | some k => simp only [h] at hs; exact hs.le

end ServerTimeMeasure

/-! ### Order-statistic threshold times and feature vector -/

section FeatureVector

variable {κ : Type*} [Fintype κ] {Nserv : ℕ}

/-- Completion-time threshold $t_{N_f \ge q}$ until at least `q` servers are free for a sampled
completion-time vector `x : Fin Nserv → ℝ`, given by `0` at `q = 0` and the `(q - 1)`-th order
statistic of `x` for `1 ≤ q ≤ Nserv` (`tex/methods_aggregation.tex:70`). -/
def freeThresholdTime (q : Fin (Nserv + 1)) (x : Fin Nserv → ℝ) : ℝ :=
  if hq : q.1 = 0 then 0 else TauCeti.orderStatistic ⟨q.1 - 1, by omega⟩ x

theorem freeThresholdTime_def (q : Fin (Nserv + 1)) :
    freeThresholdTime q = fun x : Fin Nserv → ℝ ↦
      if hq : q.1 = 0 then 0 else TauCeti.orderStatistic ⟨q.1 - 1, by omega⟩ x := by
  rfl

@[simp, grind =]
theorem freeThresholdTime_zero (x : Fin Nserv → ℝ) :
    freeThresholdTime (0 : Fin (Nserv + 1)) x = 0 := by
  simp [freeThresholdTime]

@[simp, grind =]
theorem freeThresholdTime_succ (q : Fin Nserv) (x : Fin Nserv → ℝ) :
    freeThresholdTime q.succ x = TauCeti.orderStatistic q x := by
  simp [freeThresholdTime]

theorem freeThresholdTime_of_pos {q : Fin (Nserv + 1)} (hq : 0 < q.1) (x : Fin Nserv → ℝ) :
    freeThresholdTime q x = TauCeti.orderStatistic ⟨q.1 - 1, by omega⟩ x := by
  simp [freeThresholdTime, hq.ne']

/-- Operational characterization for nonnegative completion times `0 ≤ x`: `freeThresholdTime q x`
is at most `t ≥ 0` iff at least `q` servers complete by time `t`. -/
theorem freeThresholdTime_le_iff {q : Fin (Nserv + 1)} {x : Fin Nserv → ℝ}
    (_hx : ∀ s, 0 ≤ x s) {t : ℝ} (ht : 0 ≤ t) :
    freeThresholdTime q x ≤ t ↔ q.1 ≤ #{s : Fin Nserv | x s ≤ t} := by
  by_cases hq : q.1 = 0
  · simp [freeThresholdTime, hq, ht]
  · rw [freeThresholdTime_of_pos (Nat.pos_of_ne_zero hq), TauCeti.orderStatistic_le_iff]
    dsimp only
    omega

/-- For nonnegative completion-time vectors `0 ≤ x`, every threshold time is nonnegative. -/
theorem freeThresholdTime_nonneg (q : Fin (Nserv + 1)) {x : Fin Nserv → ℝ}
    (hx : ∀ s, 0 ≤ x s) :
    0 ≤ freeThresholdTime q x := by
  by_cases hq : q.1 = 0
  · simp [freeThresholdTime, hq]
  · rw [freeThresholdTime_of_pos (Nat.pos_of_ne_zero hq), TauCeti.orderStatistic_def]
    exact hx _

/-- For nonnegative completion-time vectors `0 ≤ x`, `freeThresholdTime` is monotone in `q`. -/
theorem freeThresholdTime_mono {x : Fin Nserv → ℝ} (hx : ∀ s, 0 ≤ x s) :
    Monotone (fun q : Fin (Nserv + 1) ↦ freeThresholdTime q x) := by
  intro q₁ q₂ hq
  dsimp only
  by_cases h1 : q₁.1 = 0
  · rw [freeThresholdTime_def]
    simp only [h1, ↓reduceDIte]
    exact freeThresholdTime_nonneg q₂ hx
  · have h2 : q₂.1 ≠ 0 := by
      have hle : q₁.1 ≤ q₂.1 := hq
      omega
    rw [freeThresholdTime_of_pos (Nat.pos_of_ne_zero h1),
      freeThresholdTime_of_pos (Nat.pos_of_ne_zero h2),
      TauCeti.orderStatistic_def, TauCeti.orderStatistic_def]
    refine Tuple.monotone_sort x (Fin.mk_le_mk.mpr ?_)
    have hle : q₁.1 ≤ q₂.1 := hq
    omega

/-- `freeThresholdTime q` is measurable on `Fin Nserv → ℝ`. -/
@[fun_prop]
theorem measurable_freeThresholdTime (q : Fin (Nserv + 1)) :
    Measurable (freeThresholdTime q) := by
  by_cases hq : q.1 = 0
  · have hfun : freeThresholdTime q = fun _ ↦ 0 := by
      funext x
      simp [freeThresholdTime, hq]
    rw [hfun]
    exact measurable_const
  · have hfun : freeThresholdTime q = TauCeti.orderStatistic ⟨q.1 - 1, by omega⟩ := by
      funext x
      exact freeThresholdTime_of_pos (Nat.pos_of_ne_zero hq) x
    rw [hfun]
    exact TauCeti.measurable_orderStatistic ⟨q.1 - 1, by omega⟩

/-- `freeThresholdTime q` is integrable against `serverTimeMeasure mu n` whenever all service
rates are positive. -/
theorem integrable_freeThresholdTime {mu : κ → ℝ} (hmu : ∀ k, 0 < mu k)
    (n : ServerAllocation κ Nserv) (q : Fin (Nserv + 1)) :
    Integrable (freeThresholdTime q) (serverTimeMeasure mu n) := by
  by_cases hq : q.1 = 0
  · have hfun : freeThresholdTime q = fun _ ↦ 0 := by
      funext x
      simp [freeThresholdTime, hq]
    rw [hfun]
    exact integrable_zero _ _ _
  · have _ : ∀ s : Fin Nserv, IsProbabilityMeasure (slotMeasure mu n s) :=
      isProbabilityMeasure_slotMeasure hmu n
    have hbound :
        Integrable (fun x : Fin Nserv → ℝ ↦ ∑ s : Fin Nserv, ‖x s‖)
          (serverTimeMeasure mu n) := by
      refine MeasureTheory.integrable_finsetSum Finset.univ fun s _ ↦ ?_
      rw [serverTimeMeasure_eq_pi_slotMeasure]
      exact MeasureTheory.integrable_comp_eval (integrable_id_slotMeasure hmu n s).norm
    refine hbound.mono' (measurable_freeThresholdTime q).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun x ↦ ?_
    rw [freeThresholdTime_of_pos (Nat.pos_of_ne_zero hq), TauCeti.orderStatistic_def]
    exact Finset.single_le_sum (fun s _ ↦ norm_nonneg (x s))
      (Finset.mem_univ (Tuple.sort x ⟨q.1 - 1, by omega⟩))

/-- Order-statistic feature vector $v_{\mathbf{n}}^{os}(q) = \mathbb{E}[t_{N_f \ge q} \mid
\mathbf{n}]$ (`tex/methods_aggregation.tex:70`, `tex/supplementary.tex:319`). -/
def orderStatFeatureVec (mu : κ → ℝ) (n : ServerAllocation κ Nserv)
    (q : Fin (Nserv + 1)) : ℝ :=
  ∫ x, freeThresholdTime q x ∂(serverTimeMeasure mu n)

theorem orderStatFeatureVec_def (mu : κ → ℝ) (n : ServerAllocation κ Nserv) :
    orderStatFeatureVec mu n = fun q ↦
      ∫ x, freeThresholdTime q x ∂(serverTimeMeasure mu n) := by
  rfl

theorem orderStatFeatureVec_apply (mu : κ → ℝ) (n : ServerAllocation κ Nserv)
    (q : Fin (Nserv + 1)) :
    orderStatFeatureVec mu n q = ∫ x, freeThresholdTime q x ∂(serverTimeMeasure mu n) := by
  rfl

/-- The `q = 0` coordinate of `orderStatFeatureVec` is always `0`. -/
@[simp, grind =]
theorem orderStatFeatureVec_zero (mu : κ → ℝ) (n : ServerAllocation κ Nserv) :
    orderStatFeatureVec mu n 0 = 0 := by
  simp [orderStatFeatureVec_apply]

/-- Every coordinate of `orderStatFeatureVec` is nonnegative when all service rates are
positive. -/
theorem orderStatFeatureVec_nonneg {mu : κ → ℝ} (hmu : ∀ k, 0 < mu k)
    (n : ServerAllocation κ Nserv) (q : Fin (Nserv + 1)) :
    0 ≤ orderStatFeatureVec mu n q := by
  rw [orderStatFeatureVec_apply]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_slotTime_nonneg hmu n] with x hx
  exact freeThresholdTime_nonneg q hx

/-- When `q` does not exceed the number of initially idle servers `Nserv - totalBusy n`, the
expected completion threshold `orderStatFeatureVec mu n q` is `0`. -/
theorem orderStatFeatureVec_of_le_idle {mu : κ → ℝ} (hmu : ∀ k, 0 < mu k)
    (n : ServerAllocation κ Nserv) {q : Fin (Nserv + 1)}
    (hq : q.1 ≤ Nserv - ServerAllocation.totalBusy n) :
    orderStatFeatureVec mu n q = 0 := by
  classical
  by_cases h0 : q.1 = 0
  · have hq0 : q = 0 := Fin.ext h0
    rw [hq0, orderStatFeatureVec_zero]
  · have hae : freeThresholdTime q =ᵐ[serverTimeMeasure mu n] fun _ ↦ (0 : ℝ) := by
      filter_upwards [ae_slotTime_spec hmu n] with x hx
      have hxnn : ∀ s, 0 ≤ x s := fun s ↦ by
        have hs := hx s
        cases h : slotClass n s with
        | none => simp only [h] at hs; exact hs.ge
        | some k => simp only [h] at hs; exact hs.le
      have hge0 : 0 ≤ freeThresholdTime q x := freeThresholdTime_nonneg q hxnn
      have hsub :
          (Finset.univ.filter fun s : Fin Nserv ↦ (slotClass n s).isNone) ⊆
            Finset.univ.filter fun s : Fin Nserv ↦ x s ≤ 0 := by
        intro s hs
        rw [Finset.mem_filter] at hs ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have hisnone : slotClass n s = none := Option.isNone_iff_eq_none.mp hs.2
        have hxs := hx s
        rw [hisnone] at hxs
        exact hxs.le
      have hcard_le :
          Nserv - ServerAllocation.totalBusy n ≤ #{s : Fin Nserv | x s ≤ 0} := by
        rw [← card_slotClass_isNone n]
        exact Finset.card_le_card hsub
      have hle0 : freeThresholdTime q x ≤ 0 := by
        rw [freeThresholdTime_le_iff hxnn le_rfl]
        exact hq.trans hcard_le
      exact le_antisymm hle0 hge0
    rw [orderStatFeatureVec_apply, integral_congr_ae hae, integral_zero]

/-- When `q` strictly exceeds the number of initially idle servers `Nserv - totalBusy n`, the
expected completion threshold `orderStatFeatureVec mu n q` is strictly positive. -/
theorem orderStatFeatureVec_pos_of_idle_lt {mu : κ → ℝ} (hmu : ∀ k, 0 < mu k)
    (n : ServerAllocation κ Nserv) {q : Fin (Nserv + 1)}
    (hq : Nserv - ServerAllocation.totalBusy n < q.1) :
    0 < orderStatFeatureVec mu n q := by
  classical
  have _ : IsProbabilityMeasure (serverTimeMeasure mu n) :=
    instIsProbabilityMeasure_serverTimeMeasure hmu n
  have hae_pos : ∀ᵐ (x : Fin Nserv → ℝ) ∂(serverTimeMeasure mu n), 0 < freeThresholdTime q x := by
    filter_upwards [ae_slotTime_spec hmu n] with x hx
    have hsub :
        (Finset.univ.filter fun s : Fin Nserv ↦ x s ≤ 0) ⊆
          Finset.univ.filter fun s : Fin Nserv ↦ (slotClass n s).isNone := by
      intro s hs
      rw [Finset.mem_filter] at hs ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hxs := hx s
      cases h : slotClass n s with
      | none => simp
      | some k =>
        rw [h] at hxs
        exact absurd hs.2 (not_le.mpr hxs)
    have hcard : #{s : Fin Nserv | x s ≤ 0} ≤ Nserv - ServerAllocation.totalBusy n := by
      rw [← card_slotClass_isNone n]
      exact Finset.card_le_card hsub
    have hnot : ¬ (#{s : Fin Nserv | x s ≤ 0} ≥ q.1) := by omega
    have hxnn : ∀ s, 0 ≤ x s := fun s ↦ by
      have hs := hx s
      cases h : slotClass n s with
      | none => simp only [h] at hs; exact hs.ge
      | some k => simp only [h] at hs; exact hs.le
    by_contra! hle
    exact hnot ((freeThresholdTime_le_iff hxnn le_rfl).mp hle)
  rw [orderStatFeatureVec_apply,
    integral_pos_iff_support_of_nonneg_ae
      (hae_pos.mono fun x hx ↦ hx.le)
      (integrable_freeThresholdTime hmu n q)]
  by_contra! hle
  have h0 : serverTimeMeasure mu n (Function.support (freeThresholdTime q)) = 0 :=
    le_zero_iff.mp hle
  have hae_zero : ∀ᵐ (x : Fin Nserv → ℝ) ∂(serverTimeMeasure mu n), freeThresholdTime q x = 0 := by
    rw [ae_iff]
    convert h0 using 2
    ext x
    simp [Function.mem_support]
  have hbot : ∀ᵐ (x : Fin Nserv → ℝ) ∂(serverTimeMeasure mu n), False := by
    filter_upwards [hae_pos, hae_zero] with x hx hzero
    exact hx.ne' hzero
  exact absurd (ae_iff.mp hbot) (by simp)

/-- The order-statistic feature vector `orderStatFeatureVec mu n` is monotone in `q`. -/
theorem orderStatFeatureVec_monotone {mu : κ → ℝ} (hmu : ∀ k, 0 < mu k)
    (n : ServerAllocation κ Nserv) :
    Monotone (orderStatFeatureVec mu n) := by
  intro q₁ q₂ hq
  rw [orderStatFeatureVec_apply, orderStatFeatureVec_apply]
  refine integral_mono_ae (integrable_freeThresholdTime hmu n q₁)
    (integrable_freeThresholdTime hmu n q₂) ?_
  filter_upwards [ae_slotTime_nonneg hmu n] with x hx
  exact freeThresholdTime_mono hx hq

end FeatureVector

/-! ### Monte Carlo estimator and strong-law convergence -/

section MonteCarlo

variable {κ : Type*} [Fintype κ] {Nserv : ℕ}

/-- Monte Carlo sample-mean estimator of the `q`-th coordinate of `v_{\mathbf{n}}^{os}` from
`M` i.i.d. completion-time vectors `samples : ℕ → Fin Nserv → ℝ`
(`tex/supplementary.tex:323-335`). -/
def mcOrderStatEstimate (q : Fin (Nserv + 1)) (samples : ℕ → Fin Nserv → ℝ) (M : ℕ) : ℝ :=
  (∑ m ∈ Finset.range M, freeThresholdTime q (samples m)) / M

theorem mcOrderStatEstimate_def (q : Fin (Nserv + 1)) (samples : ℕ → Fin Nserv → ℝ)
    (M : ℕ) :
    mcOrderStatEstimate q samples M =
      (∑ m ∈ Finset.range M, freeThresholdTime q (samples m)) / M := by
  rfl

@[simp, grind =]
theorem mcOrderStatEstimate_zero (samples : ℕ → Fin Nserv → ℝ) (M : ℕ) :
    mcOrderStatEstimate (0 : Fin (Nserv + 1)) samples M = 0 := by
  simp [mcOrderStatEstimate]

theorem mcOrderStatEstimate_nonneg {q : Fin (Nserv + 1)} {samples : ℕ → Fin Nserv → ℝ}
    (hs : ∀ m s, 0 ≤ samples m s) (M : ℕ) :
    0 ≤ mcOrderStatEstimate q samples M := by
  rw [mcOrderStatEstimate_def]
  refine div_nonneg (Finset.sum_nonneg fun m _ ↦ ?_) (Nat.cast_nonneg M)
  exact freeThresholdTime_nonneg q (hs m)

theorem mcOrderStatEstimate_monotone {samples : ℕ → Fin Nserv → ℝ}
    (hs : ∀ m s, 0 ≤ samples m s) (M : ℕ) :
    Monotone (fun q : Fin (Nserv + 1) ↦ mcOrderStatEstimate q samples M) := by
  intro q₁ q₂ hq
  dsimp only
  rw [mcOrderStatEstimate_def, mcOrderStatEstimate_def]
  refine div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun m _ ↦ freeThresholdTime_mono (hs m) hq)
    (Nat.cast_nonneg M)

/-- Strong-law convergence on the canonical countable i.i.d. product space
`Measure.infinitePi (fun _ : ℕ ↦ serverTimeMeasure mu n)`: for every coordinate `q`,
`mcOrderStatEstimate q samples M` converges almost surely as `M → ∞` to
`orderStatFeatureVec mu n q`. -/
theorem tendsto_mcOrderStatEstimate_infinitePi_ae {mu : κ → ℝ} (hmu : ∀ k, 0 < mu k)
    (n : ServerAllocation κ Nserv) (q : Fin (Nserv + 1)) :
    ∀ᵐ samples ∂(Measure.infinitePi fun _ : ℕ ↦ serverTimeMeasure mu n),
      Tendsto (fun M : ℕ ↦ mcOrderStatEstimate q samples M) atTop
        (𝓝 (orderStatFeatureVec mu n q)) := by
  have _ : IsProbabilityMeasure (serverTimeMeasure mu n) :=
    instIsProbabilityMeasure_serverTimeMeasure hmu n
  have hsl := TauCeti.Probability.strong_law_ae_infinitePi
    (serverTimeMeasure mu n) (integrable_freeThresholdTime hmu n q)
  filter_upwards [hsl] with samples hsamp
  simpa only [mcOrderStatEstimate_def, orderStatFeatureVec_apply, smul_eq_mul, inv_mul_eq_div]
    using hsamp

/-- Simultaneous coordinatewise strong-law convergence on the canonical countable product space
for the full feature vector `v_{\mathbf{n}}^{os}`. -/
theorem tendsto_mcOrderStatEstimate_vec_infinitePi_ae {mu : κ → ℝ} (hmu : ∀ k, 0 < mu k)
    (n : ServerAllocation κ Nserv) :
    ∀ᵐ samples ∂(Measure.infinitePi fun _ : ℕ ↦ serverTimeMeasure mu n),
      Tendsto (fun M : ℕ ↦ fun q : Fin (Nserv + 1) ↦ mcOrderStatEstimate q samples M) atTop
        (𝓝 (orderStatFeatureVec mu n)) := by
  have hall :
      ∀ᵐ samples ∂(Measure.infinitePi fun _ : ℕ ↦ serverTimeMeasure mu n),
        ∀ q : Fin (Nserv + 1),
          Tendsto (fun M : ℕ ↦ mcOrderStatEstimate q samples M) atTop
            (𝓝 (orderStatFeatureVec mu n q)) :=
    ae_all_iff.mpr fun q ↦ tendsto_mcOrderStatEstimate_infinitePi_ae hmu n q
  filter_upwards [hall] with samples hq
  exact tendsto_pi_nhds.mpr hq

/-- Strong-law convergence for any pairwise independent sequence `samples : ℕ → Ω → Fin Nserv → ℝ`
with common law `serverTimeMeasure mu n`: `mcOrderStatEstimate q (fun m ↦ samples m ω) M`
converges almost surely as `M → ∞` to `orderStatFeatureVec mu n q`. -/
theorem tendsto_mcOrderStatEstimate_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {mu : κ → ℝ} (hmu : ∀ k, 0 < mu k) (n : ServerAllocation κ Nserv) (q : Fin (Nserv + 1))
    {samples : ℕ → Ω → Fin Nserv → ℝ}
    (hindep : Pairwise (Function.onFun (· ⟂ᵢ[P] ·) samples))
    (hlaw : ∀ m, HasLaw (samples m) (serverTimeMeasure mu n) P) :
    ∀ᵐ ω ∂P,
      Tendsto (fun M : ℕ ↦ mcOrderStatEstimate q (fun m ↦ samples m ω) M) atTop
        (𝓝 (orderStatFeatureVec mu n q)) := by
  have hmeas : Measurable (freeThresholdTime q) := measurable_freeThresholdTime q
  have hint : Integrable (fun ω ↦ freeThresholdTime q (samples 0 ω)) P :=
    (hlaw 0).integrable_comp (integrable_freeThresholdTime hmu n q)
  have hindep' :
      Pairwise (Function.onFun (· ⟂ᵢ[P] ·) fun m ω ↦ freeThresholdTime q (samples m ω)) :=
    fun i j hij ↦ (hindep hij).comp hmeas hmeas
  have hident :
      ∀ m, IdentDistrib (fun ω ↦ freeThresholdTime q (samples m ω))
        (fun ω ↦ freeThresholdTime q (samples 0 ω)) P P := by
    intro m
    have hid : IdentDistrib (samples m) (samples 0) P P :=
      ⟨(hlaw m).aemeasurable, (hlaw 0).aemeasurable,
        (hlaw m).map_eq.trans (hlaw 0).map_eq.symm⟩
    exact hid.comp hmeas
  have hexp :
      P[fun ω ↦ freeThresholdTime q (samples 0 ω)] = orderStatFeatureVec mu n q := by
    rw [orderStatFeatureVec_apply]
    exact (hlaw 0).integral_comp hmeas.aestronglyMeasurable
  have hsl := ProbabilityTheory.strong_law_ae
    (fun m ω ↦ freeThresholdTime q (samples m ω)) hint hindep' hident
  rw [hexp] at hsl
  filter_upwards [hsl] with ω hω
  simpa only [mcOrderStatEstimate_def, smul_eq_mul, inv_mul_eq_div] using hω

/-- Simultaneous coordinatewise strong-law convergence for any pairwise independent sequence
`samples : ℕ → Ω → Fin Nserv → ℝ` with common law `serverTimeMeasure mu n`. -/
theorem tendsto_mcOrderStatEstimate_vec_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {mu : κ → ℝ} (hmu : ∀ k, 0 < mu k) (n : ServerAllocation κ Nserv)
    {samples : ℕ → Ω → Fin Nserv → ℝ}
    (hindep : Pairwise (Function.onFun (· ⟂ᵢ[P] ·) samples))
    (hlaw : ∀ m, HasLaw (samples m) (serverTimeMeasure mu n) P) :
    ∀ᵐ ω ∂P,
      Tendsto (fun M : ℕ ↦ fun q : Fin (Nserv + 1) ↦
          mcOrderStatEstimate q (fun m ↦ samples m ω) M) atTop
        (𝓝 (orderStatFeatureVec mu n)) := by
  have hall :
      ∀ᵐ ω ∂P, ∀ q : Fin (Nserv + 1),
        Tendsto (fun M : ℕ ↦ mcOrderStatEstimate q (fun m ↦ samples m ω) M) atTop
          (𝓝 (orderStatFeatureVec mu n q)) :=
    ae_all_iff.mpr fun q ↦ tendsto_mcOrderStatEstimate_ae hmu n q hindep hlaw
  filter_upwards [hall] with ω hq
  exact tendsto_pi_nhds.mpr hq

end MonteCarlo

end Papers.arxiv_2203_08019

end
