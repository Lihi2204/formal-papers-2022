module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Owen Shen, "Online Regenerative Learning", arXiv:2209.08657 (v2), https://arxiv.org/abs/2209.08657.
Original paper copyright (c) 2022 Owen Shen, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Moments.Variance
import Papers.arxiv_2209_08657.Hoeffding
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# Discrete-Time Regenerative Processes, Concentration, and Post-Cycle Independence

Discrete-time non-delayed regenerative processes with bounded cycle lengths `τ_k ∈ {1, ..., T}`,
exact cycle splitting, Hoeffding concentration bounds (thresholded and unconditional sub-Gaussian),
maximal `L¹` bounds, strong Markov post-cycle independence, i.i.d. embedding, first-coordinate
independence propagation, and a nontrivial `T = 2` existence witness for Owen Shen,
*Online Regenerative Learning* (`arXiv:2209.08657v2`).

## Main declarations

- `Papers.«arxiv-2209.08657».DiscreteRegenerativeProcess`: discrete-time regenerative process with
  i.i.d. cycle pairs `(τ_k, cycleVal_k)` and `1 ≤ τ_k ≤ T`.
- `Papers.«arxiv-2209.08657».DiscreteRegenerativeProcess.arrivalTime`, `renewalCount`, `value`,
  `cycleSum`, `cycleMean`, `sum_range_eq_sum_cycleSum_add`.
- `Papers.«arxiv-2209.08657».DiscreteRegenerativeProcess.regen_hoeffding_discrete_ge`,
  `regen_hoeffding_discrete_le`, `regen_hoeffding_discrete`,
  `regen_hoeffding_discrete_uncond_ge`, `regen_hoeffding_discrete_uncond_le`,
  `regen_hoeffding_discrete_uncond`, `regen_partialSum_max_l1_le`.
- `Papers.«arxiv-2209.08657».DiscreteRegenerativeProcess.lt_arrivalTime_renewalCount_succ_le`,
  `postCycle_indep`, `ofIID`, `ofIID_value`, `ofIID_cycleMean`, `fst_cycle_indep`,
  `fst_value_iIndepFun_fin`, `fst_iid_and_indep_cycleLen`.
- `Papers.«arxiv-2209.08657».exists_nontrivial_discreteRegenerativeProcess`: non-vacuity witness
  with `T = 2` and random cycle lengths `τ_k ∈ {1, 2}`.

## Source correspondence

- `main.tex` (`arXiv:2209.08657v2`):
  Discrete-time regenerative machinery underlying Sections 2–4 (Theorems 1.1–1.4, 2.4, 3.3, 3.7).

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open TauCeti.Probability (indep_blockSigma_of_disjoint blockSigma_def iIndepFun_eval_infinitePi)
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2209_08657

private lemma abs_tail_union_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : Ω → ℝ} {t b : ℝ}
    (h1 : μ.real {ω | t ≤ S ω} ≤ b) (h2 : μ.real {ω | S ω ≤ -t} ≤ b) :
    μ.real {ω | t ≤ |S ω|} ≤ 2 * b := by
  have hsub : {ω | t ≤ |S ω|} ⊆ {ω | t ≤ S ω} ∪ {ω | S ω ≤ -t} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    exact (le_abs.mp hω).imp id fun _ ↦ by linarith
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans (by linarith)

/-- A discrete-time non-delayed regenerative process on `(Ω, μ)` taking values in `α` with cycle
lengths in `[1, T]` and i.i.d. cycle pairs `(τ_k, cycleVal_k)`. -/
@[ext]
structure DiscreteRegenerativeProcess (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω)
    (α : Type*) [MeasurableSpace α] (T : ℕ) where
  /-- Cycle lengths `τ_k ∈ {1, ..., T}`. -/
  cycleLen : ℕ → Ω → ℕ
  /-- Within-cycle trajectory values `cycleVal k ω s` (for `0 ≤ s`). -/
  cycleVal : ℕ → Ω → ℕ → α
  /-- Each cycle has positive length `τ_k ≥ 1`. -/
  cycleLen_pos : ∀ k ω, 1 ≤ cycleLen k ω
  /-- Each cycle has bounded length `τ_k ≤ T`. -/
  cycleLen_le : ∀ k ω, cycleLen k ω ≤ T
  /-- Measurability of each cycle length `τ_k`. -/
  measurable_cycleLen : ∀ k, Measurable (cycleLen k)
  /-- Measurability of each within-cycle path `ω ↦ cycleVal k ω`. -/
  measurable_cycleVal : ∀ k, Measurable (cycleVal k)
  /-- Cycle pairs `(τ_k, cycleVal k)` are mutually independent. -/
  iIndepFun_cycle : iIndepFun (fun k ω ↦ (cycleLen k ω, cycleVal k ω)) μ
  /-- Cycle pairs `(τ_k, cycleVal k)` are identically distributed. -/
  identDistrib_cycle : ∀ k,
    IdentDistrib (fun ω ↦ (cycleLen k ω, cycleVal k ω)) (fun ω ↦ (cycleLen 0 ω, cycleVal 0 ω)) μ μ

namespace DiscreteRegenerativeProcess

variable {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [MeasurableSpace α] {T : ℕ}
  (P : DiscreteRegenerativeProcess Ω μ α T)

/-- Cycle start time `T_k = ∑ j < k, τ_j`. -/
def arrivalTime (k : ℕ) (ω : Ω) : ℕ := ∑ j ∈ Finset.range k, P.cycleLen j ω

lemma arrivalTime_def (k : ℕ) (ω : Ω) :
    P.arrivalTime k ω = ∑ j ∈ Finset.range k, P.cycleLen j ω := by rfl

@[simp] lemma arrivalTime_zero (ω : Ω) : P.arrivalTime 0 ω = 0 := by simp [arrivalTime_def]

@[simp] lemma arrivalTime_succ (k : ℕ) (ω : Ω) :
    P.arrivalTime (k + 1) ω = P.arrivalTime k ω + P.cycleLen k ω := by
  simp [arrivalTime_def, Finset.sum_range_succ]

private lemma strictMono_arrivalTime (ω : Ω) : StrictMono (fun k ↦ P.arrivalTime k ω) :=
  strictMono_nat_of_lt_succ fun k ↦ by
    rw [arrivalTime_succ]; exact Nat.lt_add_of_pos_right (P.cycleLen_pos k ω)

private lemma id_le_arrivalTime (k : ℕ) (ω : Ω) : k ≤ P.arrivalTime k ω := by
  induction k with
  | zero => simp
  | succ m ih => rw [arrivalTime_succ]; exact Nat.succ_le_of_lt (lt_of_le_of_lt ih
      (Nat.lt_add_of_pos_right (P.cycleLen_pos m ω)))

/-- Number of completed cycles strictly before or at time `t`, i.e. the unique `k` with
`arrivalTime k ω ≤ t < arrivalTime (k + 1) ω`. -/
def renewalCount (t : ℕ) (ω : Ω) : ℕ :=
  ∑ k ∈ Finset.range t, if P.arrivalTime (k + 1) ω ≤ t then 1 else 0

lemma renewalCount_def (t : ℕ) (ω : Ω) :
    P.renewalCount t ω =
      ∑ k ∈ Finset.range t, if P.arrivalTime (k + 1) ω ≤ t then 1 else 0 := by rfl

lemma renewalCount_le (t : ℕ) (ω : Ω) : P.renewalCount t ω ≤ t := by
  rw [renewalCount_def]
  calc ∑ k ∈ Finset.range t, (if P.arrivalTime (k + 1) ω ≤ t then 1 else 0)
      ≤ ∑ _k ∈ Finset.range t, 1 := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> omega
    _ = t := by simp

private lemma renewalCount_filter_eq (t : ℕ) (ω : Ω) :
    (Finset.range t).filter (fun k ↦ P.arrivalTime (k + 1) ω ≤ t) =
      Finset.range (P.renewalCount t ω) := by
  set S := (Finset.range t).filter (fun k ↦ P.arrivalTime (k + 1) ω ≤ t)
  have hcard : S.card = P.renewalCount t ω := by rw [Finset.card_filter, renewalCount_def]
  have hdown : ∀ k ∈ S, ∀ j < k, j ∈ S := fun k hk j hj ↦ by
    rw [Finset.mem_filter, Finset.mem_range] at hk ⊢
    exact ⟨hj.trans hk.1, ((P.strictMono_arrivalTime ω).monotone (Nat.succ_le_succ hj.le)).trans
      hk.2⟩
  ext m; rw [Finset.mem_range, ← hcard]
  refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
  · by_contra hge
    have hc := Finset.card_le_card (fun j hj ↦ by
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) with hlt | rfl
      · exact hdown m hm j hlt
      · exact hm : Finset.range (m + 1) ⊆ S)
    rw [Finset.card_range] at hc; omega
  · by_contra hnot
    have hc := Finset.card_le_card (fun k hk ↦ Finset.mem_range.mpr <| by
      by_contra hmk
      exact hnot (if h : k = m then h ▸ hk else hdown k hk m (lt_of_le_of_ne (not_lt.mp hmk)
        (Ne.symm h))) : S ⊆ Finset.range m)
    rw [Finset.card_range] at hc; omega

lemma arrivalTime_renewalCount_succ_bounds (t : ℕ) (ω : Ω) :
    P.arrivalTime (P.renewalCount t ω) ω ≤ t ∧ t < P.arrivalTime (P.renewalCount t ω + 1) ω := by
  have hS := P.renewalCount_filter_eq t ω
  have hle : P.arrivalTime (P.renewalCount t ω) ω ≤ t := by
    rcases Nat.eq_zero_or_pos (P.renewalCount t ω) with h0 | hpos; · simp [h0]
    have hmem : P.renewalCount t ω - 1 ∈ Finset.range (P.renewalCount t ω) :=
      Finset.mem_range.mpr (Nat.sub_lt hpos zero_lt_one)
    rw [← hS, Finset.mem_filter] at hmem
    simpa [Nat.sub_add_cancel hpos] using hmem.2
  refine ⟨hle, ?_⟩
  by_cases hlt : P.renewalCount t ω < t
  · have hn :
        P.renewalCount t ω ∉ (Finset.range t).filter (fun k ↦ P.arrivalTime (k + 1) ω ≤ t) := by
      rw [hS, Finset.mem_range]; exact lt_irrefl _
    rw [Finset.mem_filter, Finset.mem_range, not_and] at hn; exact Nat.lt_of_not_ge (hn hlt)
  · have heq : P.renewalCount t ω = t := le_antisymm (P.renewalCount_le t ω) (not_lt.mp hlt)
    rw [heq]; exact lt_of_le_of_lt (P.id_le_arrivalTime t ω)
      (P.strictMono_arrivalTime ω (Nat.lt_succ_self t))

lemma renewalCount_eq_iff {t k : ℕ} {ω : Ω} :
    P.renewalCount t ω = k ↔ P.arrivalTime k ω ≤ t ∧ t < P.arrivalTime (k + 1) ω := by
  refine ⟨fun h ↦ h ▸ P.arrivalTime_renewalCount_succ_bounds t ω, fun ⟨h1, h2⟩ ↦ ?_⟩
  have hbd := P.arrivalTime_renewalCount_succ_bounds t ω
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact absurd ((P.strictMono_arrivalTime ω).monotone (Nat.succ_le_of_lt hlt))
      (not_le.mpr (lt_of_le_of_lt h1 hbd.2))
  · exact absurd ((P.strictMono_arrivalTime ω).monotone (Nat.succ_le_of_lt hgt))
      (not_le.mpr (lt_of_le_of_lt hbd.1 h2))

lemma sub_arrivalTime_renewalCount_lt (t : ℕ) (ω : Ω) :
    t - P.arrivalTime (P.renewalCount t ω) ω < T := by
  have hbd := P.arrivalTime_renewalCount_succ_bounds t ω; rw [arrivalTime_succ] at hbd
  exact lt_of_lt_of_le (Nat.sub_lt_left_of_lt_add hbd.1 hbd.2) (P.cycleLen_le _ ω)

/-- Process value at discrete time `t`, evaluated in the current cycle's coordinate. -/
def value (t : ℕ) (ω : Ω) : α :=
  P.cycleVal (P.renewalCount t ω) ω (t - P.arrivalTime (P.renewalCount t ω) ω)

lemma value_def (t : ℕ) (ω : Ω) :
    P.value t ω = P.cycleVal (P.renewalCount t ω) ω
      (t - P.arrivalTime (P.renewalCount t ω) ω) := by rfl

/-- Cycle sum `∑ s < τ_k, g (cycleVal k ω s)` for `g : α → ℝ`. -/
def cycleSum (g : α → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  ∑ s ∈ Finset.range (P.cycleLen k ω), g (P.cycleVal k ω s)

lemma cycleSum_def (g : α → ℝ) (k : ℕ) (ω : Ω) :
    P.cycleSum g k ω = ∑ s ∈ Finset.range (P.cycleLen k ω), g (P.cycleVal k ω s) := by rfl

/-- Cycle mean `E[cycleSum g 0] / E[τ_0]` for `g : α → ℝ`. -/
def cycleMean (g : α → ℝ) : ℝ := (∫ ω, P.cycleSum g 0 ω ∂μ) / (∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ)

lemma cycleMean_def (g : α → ℝ) :
    P.cycleMean g = (∫ ω, P.cycleSum g 0 ω ∂μ) / (∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ) := by rfl

private lemma measurable_nat_index {Ω β : Type*} (mΩ : MeasurableSpace Ω) [MeasurableSpace β]
    {F : ℕ → Ω → β} (hF : ∀ k, Measurable[mΩ] (F k)) {κ : Ω → ℕ} (hκ : Measurable[mΩ] κ) :
    Measurable[mΩ] (fun ω ↦ F (κ ω) ω) := fun s hs ↦ by
  rw [show (fun ω ↦ F (κ ω) ω) ⁻¹' s = ⋃ k : ℕ, (κ ⁻¹' {k}) ∩ (F k ⁻¹' s) from by ext ω; simp]
  exact MeasurableSet.iUnion fun k ↦ (hκ (measurableSet_singleton k)).inter (hF k hs)

private lemma measurable_nat_index_lt {Ω β : Type*} (mΩ : MeasurableSpace Ω) [MeasurableSpace β]
    {r : ℕ} {F : ℕ → Ω → β} {κ : Ω → ℕ} (hF : ∀ k < r, Measurable[mΩ] (F k))
    (hκ_lt : ∀ ω, κ ω < r) (hκ : Measurable[mΩ] κ) : Measurable[mΩ] (fun ω ↦ F (κ ω) ω) :=
  fun s hs ↦ by
    rw [show (fun ω ↦ F (κ ω) ω) ⁻¹' s = ⋃ k : Fin r, (κ ⁻¹' {k.1}) ∩ (F k.1 ⁻¹' s) from by
      ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
      exact ⟨fun h ↦ ⟨⟨κ ω, hκ_lt ω⟩, rfl, h⟩, fun ⟨k, hk, h⟩ ↦ hk ▸ h⟩]
    exact MeasurableSet.iUnion fun k ↦ (hκ (measurableSet_singleton k.1)).inter (hF k.1 k.2 hs)

@[fun_prop] lemma measurable_arrivalTime (k : ℕ) : Measurable (P.arrivalTime k) :=
  Finset.measurable_sum _ fun j _ ↦ P.measurable_cycleLen j

@[fun_prop] lemma measurable_renewalCount (t : ℕ) : Measurable (P.renewalCount t) :=
  Finset.measurable_sum _ fun k _ ↦ Measurable.ite (measurableSet_le
    (P.measurable_arrivalTime (k + 1)) measurable_const) measurable_const measurable_const

@[fun_prop] lemma measurable_value (t : ℕ) : Measurable (P.value t) :=
  measurable_nat_index _ (fun k ↦ measurable_nat_index _
    (fun d ↦ (measurable_pi_apply d).comp (P.measurable_cycleVal k))
    (measurable_const.sub (P.measurable_arrivalTime k))) (P.measurable_renewalCount t)

@[fun_prop] lemma measurable_cycleSum {g : α → ℝ} (hg : Measurable g) (k : ℕ) :
    Measurable (P.cycleSum g k) :=
  measurable_nat_index _ (fun _ ↦ Finset.measurable_sum _ fun s _ ↦
    hg.comp ((measurable_pi_apply s).comp (P.measurable_cycleVal k))) (P.measurable_cycleLen k)

private lemma value_add_arrivalTime {k s : ℕ} {ω : Ω} (hs : s < P.cycleLen k ω) :
    P.value (P.arrivalTime k ω + s) ω = P.cycleVal k ω s := by
  have hk : P.renewalCount (P.arrivalTime k ω + s) ω = k :=
    P.renewalCount_eq_iff.mpr ⟨Nat.le_add_right _ _, by rw [arrivalTime_succ]; omega⟩
  simp [value_def, hk]

private lemma sum_Ico_arrivalTime {g : α → ℝ} (k : ℕ) (ω : Ω) :
    ∑ t ∈ Finset.Ico (P.arrivalTime k ω) (P.arrivalTime (k + 1) ω), g (P.value t ω) =
      P.cycleSum g k ω := by
  rw [arrivalTime_succ, Finset.sum_Ico_eq_sum_range, add_tsub_cancel_left]
  exact Finset.sum_congr rfl fun s hs ↦ by rw [P.value_add_arrivalTime (Finset.mem_range.mp hs)]

/-- Exact cycle-splitting identity for discrete-time partial sums. -/
theorem sum_range_eq_sum_cycleSum_add (g : α → ℝ) (n : ℕ) (ω : Ω) :
    ∑ t ∈ Finset.range n, g (P.value t ω) =
      (∑ k ∈ Finset.range (P.renewalCount n ω), P.cycleSum g k ω) +
        ∑ t ∈ Finset.Ico (P.arrivalTime (P.renewalCount n ω) ω) n, g (P.value t ω) := by
  have hcyc (m : ℕ) : ∑ t ∈ Finset.range (P.arrivalTime m ω), g (P.value t ω) =
      ∑ k ∈ Finset.range m, P.cycleSum g k ω := by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [← Finset.sum_range_add_sum_Ico _ ((P.strictMono_arrivalTime ω).monotone (Nat.le_succ k)),
        ih, P.sum_Ico_arrivalTime, Finset.sum_range_succ]
  rw [← Finset.sum_range_add_sum_Ico _ (P.arrivalTime_renewalCount_succ_bounds n ω).1, hcyc]

private lemma cycleLen_integral_pos [IsProbabilityMeasure μ] :
    0 < ∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ := by
  have hτ_int : Integrable (fun ω ↦ (P.cycleLen 0 ω : ℝ)) μ := Integrable.of_mem_Icc 0 T
    (measurable_from_top.comp (P.measurable_cycleLen 0)).aemeasurable
    (Eventually.of_forall fun ω ↦ ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (P.cycleLen_le 0 ω)⟩)
  have hge : 1 ≤ ∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ := by
    simpa using integral_mono (integrable_const (1 : ℝ)) hτ_int
      fun ω ↦ (by exact_mod_cast P.cycleLen_pos 0 ω : (1 : ℝ) ≤ (P.cycleLen 0 ω : ℝ))
  linarith

private lemma cycle_Icc_props [IsProbabilityMeasure μ] {g : α → ℝ} (hg : Measurable g) {a b : ℝ}
    (hg_mem : ∀ᵐ ω ∂μ, ∀ s < P.cycleLen 0 ω, g (P.cycleVal 0 ω s) ∈ Set.Icc a b) :
    (∀ k, ∀ᵐ ω ∂μ, ∀ s < P.cycleLen k ω, g (P.cycleVal k ω s) ∈ Set.Icc a b) ∧
      (∀ k, ∀ᵐ ω ∂μ, P.cycleSum g k ω ∈
        Set.Icc (a * (P.cycleLen k ω : ℝ)) (b * (P.cycleLen k ω : ℝ))) ∧
      Integrable (P.cycleSum g 0) μ ∧ P.cycleMean g ∈ Set.Icc a b := by
  have hall : ∀ k, ∀ᵐ ω ∂μ, ∀ s < P.cycleLen k ω, g (P.cycleVal k ω s) ∈ Set.Icc a b := fun k ↦ by
    have hset : MeasurableSet {p : ℕ × (ℕ → α) | ∀ s < p.1, g (p.2 s) ∈ Set.Icc a b} := by
      rw [show {p : ℕ × (ℕ → α) | ∀ s < p.1, g (p.2 s) ∈ Set.Icc a b} =
          ⋂ s : ℕ, ({p : ℕ × (ℕ → α) | p.1 ≤ s} ∪
            {p : ℕ × (ℕ → α) | g (p.2 s) ∈ Set.Icc a b}) from by
        ext p; simp [imp_iff_not_or, not_lt]]
      exact MeasurableSet.iInter fun s ↦ (measurableSet_le measurable_fst measurable_const).union
        (measurableSet_Icc.preimage (hg.comp ((measurable_pi_apply s).comp measurable_snd)))
    exact ((P.identDistrib_cycle k).symm.ae_snd hset hg_mem).mono fun ω hω ↦ hω
  have hsum_mem (k : ℕ) : ∀ᵐ ω ∂μ, P.cycleSum g k ω ∈
      Set.Icc (a * (P.cycleLen k ω : ℝ)) (b * (P.cycleLen k ω : ℝ)) :=
    (hall k).mono fun ω hω ↦ by
      rw [cycleSum_def]
      exact ⟨(by simp [mul_comm] : ∑ _s ∈ Finset.range (P.cycleLen k ω), a =
          a * (P.cycleLen k ω : ℝ)) ▸ Finset.sum_le_sum fun s hs ↦
          (hω s (Finset.mem_range.mp hs)).1,
        (by simp [mul_comm] : ∑ _s ∈ Finset.range (P.cycleLen k ω), b =
          b * (P.cycleLen k ω : ℝ)) ▸ Finset.sum_le_sum fun s hs ↦
          (hω s (Finset.mem_range.mp hs)).2⟩
  have hS0_int : Integrable (P.cycleSum g 0) μ := Integrable.of_mem_Icc (-max |a| |b| * T)
    (max |a| |b| * T) (P.measurable_cycleSum hg 0).aemeasurable <| (hsum_mem 0).mono fun ω hω ↦ by
      have haM : -max |a| |b| ≤ a := by linarith [neg_abs_le a, le_max_left |a| |b|]
      have hbM : b ≤ max |a| |b| := (le_abs_self b).trans (le_max_right |a| |b|)
      have hM : 0 ≤ max |a| |b| := le_max_of_le_left (abs_nonneg a)
      have hτT : (P.cycleLen 0 ω : ℝ) ≤ T := Nat.cast_le.mpr (P.cycleLen_le 0 ω)
      have hτ0 : (0 : ℝ) ≤ P.cycleLen 0 ω := Nat.cast_nonneg _
      have h1 : -max |a| |b| * T ≤ a * (P.cycleLen 0 ω : ℝ) := by
        calc -max |a| |b| * T = -(max |a| |b| * T) := by ring
          _ ≤ -(max |a| |b| * (P.cycleLen 0 ω : ℝ)) :=
            neg_le_neg (mul_le_mul_of_nonneg_left hτT hM)
          _ = -max |a| |b| * (P.cycleLen 0 ω : ℝ) := by ring
          _ ≤ a * (P.cycleLen 0 ω : ℝ) := mul_le_mul_of_nonneg_right haM hτ0
      have h2 : b * (P.cycleLen 0 ω : ℝ) ≤ max |a| |b| * T :=
        (mul_le_mul_of_nonneg_right hbM hτ0).trans (mul_le_mul_of_nonneg_left hτT hM)
      exact ⟨h1.trans hω.1, hω.2.trans h2⟩
  have hτ_int : Integrable (fun ω ↦ (P.cycleLen 0 ω : ℝ)) μ := Integrable.of_mem_Icc 0 T
    (measurable_from_top.comp (P.measurable_cycleLen 0)).aemeasurable
    (Eventually.of_forall fun ω ↦ ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (P.cycleLen_le 0 ω)⟩)
  have ha_le : a * ∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ ≤ ∫ ω, P.cycleSum g 0 ω ∂μ := by
    simpa [integral_const_mul] using integral_mono_ae (hτ_int.const_mul a) hS0_int
      ((hsum_mem 0).mono fun _ h ↦ h.1)
  have hb_le : ∫ ω, P.cycleSum g 0 ω ∂μ ≤ b * ∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ := by
    simpa [integral_const_mul] using integral_mono_ae hS0_int (hτ_int.const_mul b)
      ((hsum_mem 0).mono fun _ h ↦ h.2)
  refine ⟨hall, hsum_mem, hS0_int, ?_⟩; rw [cycleMean_def]
  exact ⟨(le_div_iff₀ P.cycleLen_integral_pos).mpr ha_le,
    (div_le_iff₀ P.cycleLen_integral_pos).mpr hb_le⟩

private lemma centeredCycle_props [IsProbabilityMeasure μ] {g : α → ℝ} (hg : Measurable g)
    {a b : ℝ} (hg_mem : ∀ᵐ ω ∂μ, ∀ s < P.cycleLen 0 ω, g (P.cycleVal 0 ω s) ∈ Set.Icc a b) :
    let Y : ℕ → Ω → ℝ := fun k ω ↦ P.cycleSum g k ω - P.cycleMean g * (P.cycleLen k ω : ℝ)
    (∀ k, Measurable (Y k)) ∧ iIndepFun Y μ ∧ (∀ k, ∫ ω, Y k ω ∂μ = 0) ∧
      (∀ k, ∀ᵐ ω ∂μ, Y k ω ∈ Set.Icc ((a - P.cycleMean g) * T) ((b - P.cycleMean g) * T)) := by
  obtain ⟨_, hsum_mem, hS0_int, hα_mem⟩ := P.cycle_Icc_props hg hg_mem
  have hm_sum : Measurable (fun p : ℕ × (ℕ → α) ↦ ∑ s ∈ Finset.range p.1, g (p.2 s)) :=
    measurable_from_prod_countable_right fun n ↦
      Finset.measurable_sum (Finset.range n) fun s _ ↦ hg.comp (measurable_pi_apply s)
  have hm_sub : Measurable (fun p : ℕ × (ℕ → α) ↦
      (∑ s ∈ Finset.range p.1, g (p.2 s)) - P.cycleMean g * (p.1 : ℝ)) :=
    hm_sum.sub ((measurable_from_top.comp measurable_fst).const_mul (P.cycleMean g))
  have hτ_int : Integrable (fun ω ↦ (P.cycleLen 0 ω : ℝ)) μ := Integrable.of_mem_Icc 0 T
    (measurable_from_top.comp (P.measurable_cycleLen 0)).aemeasurable
    (Eventually.of_forall fun ω ↦ ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (P.cycleLen_le 0 ω)⟩)
  refine ⟨fun k ↦ (P.measurable_cycleSum hg k).sub
    ((measurable_from_top.comp (P.measurable_cycleLen k)).const_mul (P.cycleMean g)),
    (P.iIndepFun_cycle.comp (fun _ p ↦ (∑ s ∈ Finset.range p.1, g (p.2 s)) -
      P.cycleMean g * (p.1 : ℝ)) fun _ ↦ hm_sub).congr fun k ↦
        Eventually.of_forall fun ω ↦ by simp only [Function.comp_apply, P.cycleSum_def],
    fun k ↦ ?_, fun k ↦ ?_⟩
  · have heq : (fun ω ↦ P.cycleSum g k ω - P.cycleMean g * (P.cycleLen k ω : ℝ)) =
        (fun p : ℕ × (ℕ → α) ↦ (∑ s ∈ Finset.range p.1, g (p.2 s)) -
          P.cycleMean g * (p.1 : ℝ)) ∘ fun ω ↦ (P.cycleLen k ω, P.cycleVal k ω) :=
      funext fun ω ↦ by simp only [Function.comp_apply, P.cycleSum_def]
    rw [heq, ((P.identDistrib_cycle k).comp hm_sub).integral_eq]
    have h0 : (fun ω ↦ ((fun p : ℕ × (ℕ → α) ↦ (∑ s ∈ Finset.range p.1, g (p.2 s)) -
        P.cycleMean g * (p.1 : ℝ)) ∘ fun ω ↦ (P.cycleLen 0 ω, P.cycleVal 0 ω)) ω) =
        fun ω ↦ P.cycleSum g 0 ω - P.cycleMean g * (P.cycleLen 0 ω : ℝ) :=
      funext fun ω ↦ by simp only [Function.comp_apply, P.cycleSum_def]
    rw [h0, integral_sub hS0_int (hτ_int.const_mul (P.cycleMean g)), integral_const_mul,
      cycleMean_def, div_mul_cancel₀ _ P.cycleLen_integral_pos.ne', sub_self]
  · exact (hsum_mem k).mono fun ω hω ↦
      ⟨by nlinarith [hω.1, hα_mem.1, Nat.cast_le (α := ℝ).mpr (P.cycleLen_le k ω)],
       by nlinarith [hω.2, hα_mem.2, Nat.cast_le (α := ℝ).mpr (P.cycleLen_le k ω)]⟩

private lemma discrete_rem_abs_le {g : α → ℝ} {a b : ℝ} {s : ℕ} {ω : Ω}
    (hgood : ∀ k < s + 1, ∀ j < P.cycleLen k ω, g (P.cycleVal k ω j) ∈ Set.Icc a b)
    (hα_mem : P.cycleMean g ∈ Set.Icc a b) (hs_ge : P.renewalCount s ω ≤ s) :
    ∀ t ∈ Finset.Ico (P.arrivalTime (P.renewalCount s ω) ω) s,
      g (P.value t ω) - P.cycleMean g ∈ Set.Icc (a - b) (b - a) := fun t ht ↦ by
  rw [Finset.mem_Ico] at ht
  have hkt : P.renewalCount t ω = P.renewalCount s ω :=
    P.renewalCount_eq_iff.mpr ⟨ht.1, lt_of_lt_of_le ht.2
      (P.arrivalTime_renewalCount_succ_bounds s ω).2.le⟩
  have hbd := P.arrivalTime_renewalCount_succ_bounds s ω; rw [arrivalTime_succ] at hbd
  have hmem := hgood (P.renewalCount s ω) (Nat.lt_succ_of_le hs_ge)
    (t - P.arrivalTime (P.renewalCount s ω) ω) (by omega)
  rw [value_def, hkt]; exact ⟨by linarith [hmem.1, hα_mem.2], by linarith [hmem.2, hα_mem.1]⟩

private lemma discrete_neg_tail_set_eq {g : α → ℝ} (n : ℕ) (ε : ℝ) :
    {ω | (1 / (n : ℝ)) * ∑ t ∈ Finset.range n, (g (P.value t ω) - P.cycleMean g) ≤ -ε} =
      {ω | ε ≤ (1 / (n : ℝ)) * ∑ t ∈ Finset.range n, ((-g) (P.value t ω) - P.cycleMean (-g))} := by
  have hmean_neg : P.cycleMean (-g) = -P.cycleMean g := by
    simp only [cycleMean_def, cycleSum_def, Pi.neg_apply, Finset.sum_neg_distrib, integral_neg,
      neg_div]
  ext ω; simp only [Set.mem_ofPred_eq, Pi.neg_apply, hmean_neg, sub_neg_eq_add]
  rw [show ∑ t ∈ Finset.range n, (-g (P.value t ω) + P.cycleMean g) =
      -∑ t ∈ Finset.range n, (g (P.value t ω) - P.cycleMean g) by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, mul_neg]
  exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩

/-- **Discrete-time regenerative Hoeffding inequality (upper tail)** when `n * ε > (b - a) * T`. -/
theorem regen_hoeffding_discrete_ge [IsProbabilityMeasure μ] {g : α → ℝ} (hg : Measurable g)
    {a b : ℝ} (hg_mem : ∀ᵐ ω ∂μ, ∀ s < P.cycleLen 0 ω, g (P.cycleVal 0 ω s) ∈ Set.Icc a b)
    {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (h_thresh : (b - a) * (T : ℝ) < (n : ℝ) * ε) :
    μ.real {ω | ε ≤ (1 / (n : ℝ)) * ∑ t ∈ Finset.range n, (g (P.value t ω) - P.cycleMean g)} ≤
      Real.exp (-2 * ((n : ℝ) * ε - (b - a) * (T : ℝ)) ^ 2 /
        ((n : ℝ) * (b - a) ^ 2 * (T : ℝ) ^ 2)) := by
  obtain ⟨hall, _, _, hα_mem⟩ := P.cycle_Icc_props hg hg_mem
  obtain ⟨hY_meas, hY_indep, hY_mean, hY_mem⟩ := P.centeredCycle_props hg hg_mem
  let Y : ℕ → Ω → ℝ := fun k ω ↦ P.cycleSum g k ω - P.cycleMean g * (P.cycleLen k ω : ℝ)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let N₀ : Set Ω := {ω | ¬ ∀ k < n + 1, ∀ s < P.cycleLen k ω, g (P.cycleVal k ω s) ∈ Set.Icc a b}
  have hN₀ : μ N₀ = 0 := ae_iff.mp ((ae_ball_iff (Finset.countable_toSet (Finset.range (n + 1)))
    ).mpr (fun k _ ↦ hall k) |>.mono fun _ hω k hk ↦ hω k (Finset.mem_range.mpr hk))
  have hsub : {ω | ε ≤ (1 / (n : ℝ)) * ∑ t ∈ Finset.range n, (g (P.value t ω) - P.cycleMean g)} ⊆
      N₀ ∪ {ω | (n : ℝ) * ε - (b - a) * (T : ℝ) ≤
        (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
          (fun m ↦ ∑ k ∈ Finset.range m, Y k ω)} := by
    intro ω hω
    by_cases hgood : ∀ k < n + 1, ∀ s < P.cycleLen k ω, g (P.cycleVal k ω s) ∈ Set.Icc a b; swap
    · exact Or.inl hgood
    refine Or.inr ?_
    simp only [Set.mem_ofPred_eq, one_div, inv_mul_eq_div, le_div_iff₀' hn_pos] at hω ⊢
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      P.sum_range_eq_sum_cycleSum_add g n ω] at hω
    have hK_le := P.renewalCount_le n ω
    have harr_le := (P.arrivalTime_renewalCount_succ_bounds n ω).1
    have hba0 : 0 ≤ b - a := by
      have h := hgood 0 (by omega) 0 (P.cycleLen_pos 0 ω); linarith [h.1, h.2]
    have htail_le : ∑ t ∈ Finset.Ico (P.arrivalTime (P.renewalCount n ω) ω) n,
        (g (P.value t ω) - P.cycleMean g) ≤ (b - a) * (T : ℝ) := by
      refine (Finset.sum_le_sum fun t ht ↦
        (P.discrete_rem_abs_le hgood hα_mem hK_le t ht).2).trans ?_
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (P.sub_arrivalTime_renewalCount_lt n ω).le) hba0).trans_eq (mul_comm _ _)
    have hcyc_len : ∑ k ∈ Finset.range (P.renewalCount n ω), (P.cycleLen k ω : ℝ) =
        (P.arrivalTime (P.renewalCount n ω) ω : ℝ) := by rw [arrivalTime_def]; push_cast; rfl
    have hn_eq : (n : ℝ) = (P.arrivalTime (P.renewalCount n ω) ω : ℝ) +
        ((n - P.arrivalTime (P.renewalCount n ω) ω : ℕ) : ℝ) := by
      norm_cast; exact (Nat.add_sub_cancel' harr_le).symm
    have hS_ge : (n : ℝ) * ε - (b - a) * (T : ℝ) ≤
        ∑ k ∈ Finset.range (P.renewalCount n ω), Y k ω := by
      simp only [Y, Finset.sum_sub_distrib, ← Finset.mul_sum, hcyc_len]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at htail_le
      have hmul : (n : ℝ) * P.cycleMean g =
          (P.arrivalTime (P.renewalCount n ω) ω : ℝ) * P.cycleMean g +
            ((n - P.arrivalTime (P.renewalCount n ω) ω : ℕ) : ℝ) * P.cycleMean g := by
        rw [hn_eq, add_mul]
      rw [hmul] at hω; linarith
    exact hS_ge.trans (Finset.le_sup' (fun m ↦ ∑ k ∈ Finset.range m, Y k ω)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hK_le)))
  have hmax := iid_maximal_exp_tail_le hY_meas hY_indep hY_mean hY_mem hn
    (c := (n : ℝ) * ε - (b - a) * (T : ℝ)) (sub_pos.mpr h_thresh)
  have hN₀r : μ.real N₀ = 0 := by simp [Measure.real, hN₀]
  rw [show (b - P.cycleMean g) * (T : ℝ) - (a - P.cycleMean g) * (T : ℝ) = (b - a) * (T : ℝ) by
    ring] at hmax
  calc μ.real {ω | ε ≤ (1 / (n : ℝ)) * ∑ t ∈ Finset.range n, (g (P.value t ω) - P.cycleMean g)}
      ≤ μ.real (N₀ ∪ {ω | (n : ℝ) * ε - (b - a) * (T : ℝ) ≤
          (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
            (fun m ↦ ∑ k ∈ Finset.range m, Y k ω)}) :=
        measureReal_mono hsub
    _ ≤ μ.real N₀ + μ.real {ω | (n : ℝ) * ε - (b - a) * (T : ℝ) ≤
          (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
            (fun m ↦ ∑ k ∈ Finset.range m, Y k ω)} :=
        measureReal_union_le _ _
    _ = μ.real {ω | (n : ℝ) * ε - (b - a) * (T : ℝ) ≤
          (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
            (fun m ↦ ∑ k ∈ Finset.range m, Y k ω)} := by rw [hN₀r, zero_add]
    _ ≤ Real.exp (-2 * ((n : ℝ) * ε - (b - a) * (T : ℝ)) ^ 2 /
          ((n : ℝ) * (b - a) ^ 2 * (T : ℝ) ^ 2)) := by
        refine hmax.trans_eq ?_; congr 1; ring

/-- **Discrete-time regenerative Hoeffding inequality (lower tail)** when `n * ε > (b - a) * T`. -/
theorem regen_hoeffding_discrete_le [IsProbabilityMeasure μ] {g : α → ℝ} (hg : Measurable g)
    {a b : ℝ} (hg_mem : ∀ᵐ ω ∂μ, ∀ s < P.cycleLen 0 ω, g (P.cycleVal 0 ω s) ∈ Set.Icc a b)
    {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (h_thresh : (b - a) * (T : ℝ) < (n : ℝ) * ε) :
    μ.real {ω | (1 / (n : ℝ)) * ∑ t ∈ Finset.range n, (g (P.value t ω) - P.cycleMean g) ≤ -ε} ≤
      Real.exp (-2 * ((n : ℝ) * ε - (b - a) * (T : ℝ)) ^ 2 /
        ((n : ℝ) * (b - a) ^ 2 * (T : ℝ) ^ 2)) := by
  have h := P.regen_hoeffding_discrete_ge hg.neg (a := -b) (b := -a)
    (hg_mem.mono fun ω hω s hs ↦ ⟨neg_le_neg (hω s hs).2, neg_le_neg (hω s hs).1⟩) hn
    (by simpa [sub_neg_eq_add, add_comm, sub_eq_add_neg] using h_thresh)
  rw [P.discrete_neg_tail_set_eq n ε]
  simpa only [show -a - -b = b - a by ring] using h

/-- **Discrete-time regenerative Hoeffding inequality (two-sided)** when `n * ε > (b - a) * T`. -/
theorem regen_hoeffding_discrete [IsProbabilityMeasure μ] {g : α → ℝ} (hg : Measurable g)
    {a b : ℝ} (hg_mem : ∀ᵐ ω ∂μ, ∀ s < P.cycleLen 0 ω, g (P.cycleVal 0 ω s) ∈ Set.Icc a b)
    {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (h_thresh : (b - a) * (T : ℝ) < (n : ℝ) * ε) :
    μ.real {ω | ε ≤ |(1 / (n : ℝ)) * ∑ t ∈ Finset.range n, (g (P.value t ω) - P.cycleMean g)|} ≤
      2 * Real.exp (-2 * ((n : ℝ) * ε - (b - a) * (T : ℝ)) ^ 2 /
        ((n : ℝ) * (b - a) ^ 2 * (T : ℝ) ^ 2)) :=
  abs_tail_union_le (P.regen_hoeffding_discrete_ge hg hg_mem hn h_thresh)
    (P.regen_hoeffding_discrete_le hg hg_mem hn h_thresh)

/-- **Unconditional sub-Gaussian discrete-time regenerative Hoeffding bound (upper tail)**. -/
theorem regen_hoeffding_discrete_uncond_ge [IsProbabilityMeasure μ] {g : α → ℝ} (hg : Measurable g)
    {a b : ℝ} (hg_mem : ∀ᵐ ω ∂μ, ∀ s < P.cycleLen 0 ω, g (P.cycleVal 0 ω s) ∈ Set.Icc a b)
    {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) (hab : a < b) :
    μ.real {ω | ε ≤ (1 / (n : ℝ)) * ∑ t ∈ Finset.range n, (g (P.value t ω) - P.cycleMean g)} ≤
      Real.exp 2 * Real.exp (-(n : ℝ) * ε ^ 2 / ((b - a) ^ 2 * (T : ℝ) ^ 2)) := by
  obtain ⟨ω₀, _⟩ := (ae_of_all μ fun _ ↦ trivial : ∀ᵐ _ ∂μ, True).exists
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr ((P.cycleLen_pos 0 ω₀).trans (P.cycleLen_le 0 _))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  by_cases hth : (b - a) * (T : ℝ) < (n : ℝ) * ε
  · refine (P.regen_hoeffding_discrete_ge hg hg_mem hn hth).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp, ← sub_nonneg]
    have hdiff : (2 + -(n : ℝ) * ε ^ 2 / ((b - a) ^ 2 * (T : ℝ) ^ 2)) -
        (-2 * ((n : ℝ) * ε - (b - a) * (T : ℝ)) ^ 2 / ((n : ℝ) * (b - a) ^ 2 * (T : ℝ) ^ 2)) =
        (2 * ((n : ℝ) - 1) + ((n : ℝ) * ε / ((b - a) * (T : ℝ)) - 2) ^ 2) / (n : ℝ) := by
      field_simp [hn_pos.ne', (sub_pos.mpr hab).ne', hT_pos.ne']; ring
    rw [hdiff]; have h1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; positivity
  · have hle : (n : ℝ) * ε ≤ (b - a) * (T : ℝ) := not_lt.mp hth
    have hbound : 1 ≤ Real.exp (2 - (n : ℝ) * ε ^ 2 / ((b - a) ^ 2 * (T : ℝ) ^ 2)) := by
      rw [Real.one_le_exp_iff]
      have hsq : (n : ℝ) * ε ^ 2 / ((b - a) ^ 2 * (T : ℝ) ^ 2) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have h1 : (n : ℝ) ^ 2 * ε ^ 2 ≤ ((b - a) * (T : ℝ)) ^ 2 :=
          mul_pow (n : ℝ) ε 2 ▸ pow_le_pow_left₀ (by positivity) hle 2
        have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
        nlinarith [sq_nonneg ε]
      linarith
    rw [Real.exp_sub] at hbound
    refine measureReal_le_one.trans (hbound.trans_eq ?_)
    rw [div_eq_mul_inv, ← Real.exp_neg]; congr 2; ring

/-- **Unconditional sub-Gaussian discrete-time regenerative Hoeffding bound (lower tail)**. -/
theorem regen_hoeffding_discrete_uncond_le [IsProbabilityMeasure μ] {g : α → ℝ} (hg : Measurable g)
    {a b : ℝ} (hg_mem : ∀ᵐ ω ∂μ, ∀ s < P.cycleLen 0 ω, g (P.cycleVal 0 ω s) ∈ Set.Icc a b)
    {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) (hab : a < b) :
    μ.real {ω | (1 / (n : ℝ)) * ∑ t ∈ Finset.range n, (g (P.value t ω) - P.cycleMean g) ≤ -ε} ≤
      Real.exp 2 * Real.exp (-(n : ℝ) * ε ^ 2 / ((b - a) ^ 2 * (T : ℝ) ^ 2)) := by
  have h := P.regen_hoeffding_discrete_uncond_ge hg.neg (a := -b) (b := -a)
    (hg_mem.mono fun ω hω s hs ↦ ⟨neg_le_neg (hω s hs).2, neg_le_neg (hω s hs).1⟩)
    hn hε (by linarith)
  rw [P.discrete_neg_tail_set_eq n ε]
  simpa only [show -a - -b = b - a by ring] using h

/-- **Unconditional sub-Gaussian discrete-time regenerative Hoeffding bound (two-sided)**. -/
theorem regen_hoeffding_discrete_uncond [IsProbabilityMeasure μ] {g : α → ℝ} (hg : Measurable g)
    {a b : ℝ} (hg_mem : ∀ᵐ ω ∂μ, ∀ s < P.cycleLen 0 ω, g (P.cycleVal 0 ω s) ∈ Set.Icc a b)
    {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) (hab : a < b) :
    μ.real {ω | ε ≤ |(1 / (n : ℝ)) * ∑ t ∈ Finset.range n, (g (P.value t ω) - P.cycleMean g)|} ≤
      2 * Real.exp 2 * Real.exp (-(n : ℝ) * ε ^ 2 / ((b - a) ^ 2 * (T : ℝ) ^ 2)) := by
  simpa [mul_assoc] using abs_tail_union_le
    (P.regen_hoeffding_discrete_uncond_ge hg hg_mem hn hε hab)
    (P.regen_hoeffding_discrete_uncond_le hg hg_mem hn hε hab)

/-- **Discrete-time regenerative maximal `L¹` inequality**: for `|g(x)| ≤ M` (`M ≥ 0`) and
`n ≥ 1`, `E[max_{s ≤ n} |∑_{t < s} (g(X_t) - α_g)|] ≤ 4 M T √n + 2 M T`. -/
theorem regen_partialSum_max_l1_le [IsProbabilityMeasure μ] {g : α → ℝ} (hg : Measurable g)
    {M : ℝ} (hM : 0 ≤ M)
    (hg_bdd : ∀ᵐ ω ∂μ, ∀ s < P.cycleLen 0 ω, |g (P.cycleVal 0 ω s)| ≤ M)
    {n : ℕ} (_hn : 1 ≤ n) :
    ∫ ω, (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      (fun s ↦ |∑ t ∈ Finset.range s, (g (P.value t ω) - P.cycleMean g)|) ∂μ ≤
      4 * M * (T : ℝ) * Real.sqrt n + 2 * M * (T : ℝ) := by
  have hg_mem : ∀ᵐ ω ∂μ, ∀ s < P.cycleLen 0 ω, g (P.cycleVal 0 ω s) ∈ Set.Icc (-M) M :=
    hg_bdd.mono fun ω hω s hs ↦ abs_le.mp (hω s hs)
  obtain ⟨hall, _, _, hα_mem⟩ := P.cycle_Icc_props hg hg_mem
  obtain ⟨hY_meas, hY_indep, hY_mean, hY_mem⟩ := P.centeredCycle_props hg hg_mem
  let Y : ℕ → Ω → ℝ := fun k ω ↦ P.cycleSum g k ω - P.cycleMean g * (P.cycleLen k ω : ℝ)
  have hY_bdd (k : ℕ) : ∀ᵐ ω ∂μ, |Y k ω| ≤ 2 * M * (T : ℝ) := (hY_mem k).mono fun _ h ↦
    abs_le.mpr ⟨by nlinarith [h.1, hα_mem.2, Nat.cast_nonneg (α := ℝ) T],
      by nlinarith [h.2, hα_mem.1, Nat.cast_nonneg (α := ℝ) T]⟩
  have hY_lp (k : ℕ) : MemLp (Y k) 2 μ := MemLp.of_bound (hY_meas k).aestronglyMeasurable
    (2 * M * (T : ℝ)) ((hY_bdd k).mono fun _ hω ↦ by simpa [Real.norm_eq_abs] using hω)
  let M_Y : Ω → ℝ := fun ω ↦ partialSups (fun m ω ↦ |∑ k ∈ Finset.range m, Y k ω|) n ω
  have hM_Y_eq (ω : Ω) : M_Y ω =
      (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun m ↦ |∑ k ∈ Finset.range m, Y k ω|) := by
    simp [M_Y, partialSups_eq_sup'_range]
  have hM_Y_meas : Measurable M_Y := by
    rw [show M_Y = (Finset.range (n + 1)).sup' (Finset.nonempty_range_add_one (n := n))
        (fun m ω ↦ |∑ k ∈ Finset.range m, Y k ω|) from
      funext fun ω ↦ by rw [Finset.sup'_apply, hM_Y_eq ω]]
    exact Finset.measurable_sup' _ fun m _ ↦
      continuous_abs.measurable.comp (Finset.measurable_sum _ fun k _ ↦ hY_meas k)
  have hM_Y_nn (ω : Ω) : 0 ≤ M_Y ω := by
    rw [hM_Y_eq ω]
    exact le_trans (abs_nonneg _) (Finset.le_sup' (fun m ↦ |∑ k ∈ Finset.range m, Y k ω|)
      (Finset.mem_range.mpr (Nat.zero_lt_succ n)))
  have hM_Y_lp : MemLp M_Y 2 μ := MemLp.of_bound hM_Y_meas.aestronglyMeasurable
    ((n : ℝ) * (2 * M * (T : ℝ))) (((ae_ball_iff (Finset.countable_toSet (Finset.range n))).mpr
      fun k _ ↦ hY_bdd k).mono fun ω hω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hM_Y_nn ω), hM_Y_eq ω]
        refine Finset.sup'_le _ _ fun m hm ↦ (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ k ∈ Finset.range m, |Y k ω| ≤ ∑ _k ∈ Finset.range m, (2 * M * (T : ℝ)) :=
              Finset.sum_le_sum fun k hk ↦ hω k (Finset.mem_range.mpr (lt_of_lt_of_le
                (Finset.mem_range.mp hk) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))))
          _ ≤ (n : ℝ) * (2 * M * (T : ℝ)) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right
                (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))) (by positivity))
  have hsum_sq : 4 * ∑ k ∈ Finset.range n, ∫ ω, Y k ω ^ 2 ∂μ ≤
      (4 * M * (T : ℝ) * Real.sqrt n) ^ 2 := by
    have hY2 (k : ℕ) : ∫ ω, Y k ω ^ 2 ∂μ ≤ (2 * M * (T : ℝ)) ^ 2 := by
      simpa using integral_mono_ae (hY_lp k).integrable_sq (integrable_const _)
        ((hY_bdd k).mono fun _ hω ↦ by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hω 2)
    calc 4 * ∑ k ∈ Finset.range n, ∫ ω, Y k ω ^ 2 ∂μ
        ≤ 4 * ∑ _k ∈ Finset.range n, (2 * M * (T : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hY2 k) (by positivity)
      _ = (4 * M * (T : ℝ) * Real.sqrt n) ^ 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_pow, mul_pow, mul_pow,
          Real.sq_sqrt (Nat.cast_nonneg n)]; ring
  have hEM_le : ∫ ω, M_Y ω ∂μ ≤ 4 * M * (T : ℝ) * Real.sqrt n := by
    have hvar_nn : 0 ≤ Var[M_Y; μ] := variance_nonneg M_Y μ
    rw [variance_eq_sub hM_Y_lp] at hvar_nn
    have hvar_nn' : (∫ ω, M_Y ω ∂μ) ^ 2 ≤ ∫ ω, M_Y ω ^ 2 ∂μ := by
      simpa [Pi.pow_apply] using hvar_nn
    have hsq_le : ∫ ω, M_Y ω ^ 2 ∂μ ≤ (4 * M * (T : ℝ) * Real.sqrt n) ^ 2 :=
      (iid_partialSum_max_sq_le hY_meas hY_indep hY_lp hY_mean n).trans hsum_sq
    exact (sq_le_sq₀ (integral_nonneg hM_Y_nn) (by positivity)).mp (hvar_nn'.trans hsq_le)
  let M_X : Ω → ℝ := fun ω ↦ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
    (fun s ↦ |∑ t ∈ Finset.range s, (g (P.value t ω) - P.cycleMean g)|)
  have hM_X_meas : Measurable M_X := by
    rw [show M_X = (Finset.range (n + 1)).sup' (Finset.nonempty_range_add_one (n := n))
        (fun s ω ↦ |∑ t ∈ Finset.range s, (g (P.value t ω) - P.cycleMean g)|) from
      funext fun ω ↦ by rw [Finset.sup'_apply]]
    exact Finset.measurable_sup' _ fun s _ ↦
      continuous_abs.measurable.comp (Finset.measurable_sum _ fun t _ ↦
        (hg.comp (P.measurable_value t)).sub_const _)
  have hM_X_ae_le : ∀ᵐ ω ∂μ, M_X ω ≤ M_Y ω + 2 * M * (T : ℝ) := by
    filter_upwards [(ae_ball_iff (Finset.countable_toSet (Finset.range (n + 1)))).mpr
      fun k _ ↦ hall k] with ω hgood
    refine Finset.sup'_le _ _ fun s hs ↦ ?_
    have hsn : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hgood_s : ∀ k < s + 1, ∀ j < P.cycleLen k ω, g (P.cycleVal k ω j) ∈ Set.Icc (-M) M :=
      fun k hk ↦ hgood k (Finset.mem_range.mpr (lt_of_lt_of_le hk (Nat.succ_le_succ hsn)))
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      P.sum_range_eq_sum_cycleSum_add g s ω]
    have hKs := P.renewalCount_le s ω; have harr_s := (P.arrivalTime_renewalCount_succ_bounds s ω).1
    have hrem_abs : |∑ t ∈ Finset.Ico (P.arrivalTime (P.renewalCount s ω) ω) s,
        (g (P.value t ω) - P.cycleMean g)| ≤ 2 * M * (T : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ ↦ 2 * M) fun t ht ↦ abs_le.mpr ?_).trans ?_
      · have hm := P.discrete_rem_abs_le hgood_s hα_mem hKs t ht
        exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
      · rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (P.sub_arrivalTime_renewalCount_lt s ω).le) (by positivity)).trans_eq
          (mul_comm _ _)
    have hcyc_len : ∑ k ∈ Finset.range (P.renewalCount s ω), (P.cycleLen k ω : ℝ) =
        (P.arrivalTime (P.renewalCount s ω) ω : ℝ) := by rw [arrivalTime_def]; push_cast; rfl
    have hs_eq : (s : ℝ) = (P.arrivalTime (P.renewalCount s ω) ω : ℝ) +
        ((s - P.arrivalTime (P.renewalCount s ω) ω : ℕ) : ℝ) := by
      norm_cast; exact (Nat.add_sub_cancel' harr_s).symm
    have hsplit_eq : (∑ k ∈ Finset.range (P.renewalCount s ω), P.cycleSum g k ω +
        ∑ t ∈ Finset.Ico (P.arrivalTime (P.renewalCount s ω) ω) s, g (P.value t ω)) -
        (s : ℝ) * P.cycleMean g =
        (∑ k ∈ Finset.range (P.renewalCount s ω), Y k ω) +
        ∑ t ∈ Finset.Ico (P.arrivalTime (P.renewalCount s ω) ω) s,
          (g (P.value t ω) - P.cycleMean g) := by
      simp only [Y, Finset.sum_sub_distrib, ← Finset.mul_sum, hcyc_len]
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, hs_eq]; ring
    rw [hsplit_eq]
    have hMY_le : |∑ k ∈ Finset.range (P.renewalCount s ω), Y k ω| ≤ M_Y ω := by
      rw [hM_Y_eq ω]
      exact Finset.le_sup' (fun m ↦ |∑ k ∈ Finset.range m, Y k ω|)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (hKs.trans hsn)))
    exact (abs_add_le _ _).trans (add_le_add hMY_le hrem_abs)
  have hM_X_int : Integrable M_X μ :=
    ((hM_Y_lp.integrable one_le_two).add (integrable_const _)).mono' hM_X_meas.aestronglyMeasurable
      (hM_X_ae_le.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (le_trans (abs_nonneg _) (Finset.le_sup'
          (fun s ↦ |∑ t ∈ Finset.range s, (g (P.value t ω) - P.cycleMean g)|)
          (Finset.mem_range.mpr (Nat.zero_lt_succ n))))]; exact hω)
  calc ∫ ω, M_X ω ∂μ ≤ ∫ ω, (M_Y ω + 2 * M * (T : ℝ)) ∂μ :=
        integral_mono_ae hM_X_int ((hM_Y_lp.integrable one_le_two).add (integrable_const _))
          hM_X_ae_le
    _ = ∫ ω, M_Y ω ∂μ + 2 * M * (T : ℝ) := by
        rw [integral_add (hM_Y_lp.integrable one_le_two) (integrable_const _), integral_const,
          probReal_univ, one_smul]
    _ ≤ 4 * M * (T : ℝ) * Real.sqrt n + 2 * M * (T : ℝ) := add_le_add hEM_le le_rfl

/-- Bound on the first regeneration epoch strictly after deterministic time `t₀`. -/
lemma lt_arrivalTime_renewalCount_succ_le (t₀ : ℕ) (ω : Ω) :
    t₀ < P.arrivalTime (P.renewalCount t₀ ω + 1) ω ∧
      P.arrivalTime (P.renewalCount t₀ ω + 1) ω ≤ t₀ + T := by
  have hbd := P.arrivalTime_renewalCount_succ_bounds t₀ ω
  refine ⟨hbd.2, ?_⟩; rw [arrivalTime_succ]; exact Nat.add_le_add hbd.1 (P.cycleLen_le _ ω)

private def cntPre (r t : ℕ) (ω : Ω) : ℕ :=
  ∑ k ∈ Finset.range (min t (r - 1)), if P.arrivalTime (k + 1) ω ≤ t then 1 else 0

private def valPre (r t : ℕ) (ω : Ω) : α :=
  P.cycleVal (P.cntPre r t ω) ω (t - P.arrivalTime (P.cntPre r t ω) ω)

private lemma cntPre_eq {t₀ r t : ℕ} {ω : Ω} (hK : P.renewalCount t₀ ω + 1 = r) (ht : t ≤ t₀) :
    P.cntPre r t ω = P.renewalCount t ω := by
  have hbd_t := P.arrivalTime_renewalCount_succ_bounds t ω
  have hbd_0 := P.arrivalTime_renewalCount_succ_bounds t₀ ω
  have hle_c : P.renewalCount t ω ≤ P.renewalCount t₀ ω := by
    by_contra hlt
    exact absurd ((P.strictMono_arrivalTime ω).monotone (Nat.succ_le_of_lt (not_le.mp hlt)))
      (not_le.mpr (lt_of_le_of_lt (hbd_t.1.trans ht) hbd_0.2))
  rw [cntPre, P.renewalCount_def]
  refine Finset.sum_subset (Finset.range_mono (min_le_left t (r - 1))) fun k hk hnot ↦ ?_
  rw [Finset.mem_range] at hk hnot
  have hle_arr : t < P.arrivalTime (k + 1) ω := by
    have hk_ge : r - 1 ≤ k := by omega
    have hlt_0 : t₀ < P.arrivalTime r ω := hK ▸ hbd_0.2
    exact lt_of_le_of_lt ht (lt_of_lt_of_le hlt_0
      ((P.strictMono_arrivalTime ω).monotone (by omega)))
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hle_arr)]

private lemma measurable_arrivalTime_blockSigma {r k : ℕ} (hk : k ≤ r) :
    Measurable[TauCeti.Probability.blockSigma
      (fun j ω ↦ (P.cycleLen j ω, P.cycleVal j ω)) (Set.Iio r)] (P.arrivalTime k) := by
  let C : ℕ → Ω → ℕ × (ℕ → α) := fun j ω ↦ (P.cycleLen j ω, P.cycleVal j ω)
  have hPhi : Measurable[TauCeti.Probability.blockSigma C (Set.Iio r)]
      (fun ω (j : Fin r) ↦ P.cycleLen j.1 ω) :=
    (@measurable_pi_iff Ω (Fin r) (fun _ ↦ ℕ) (TauCeti.Probability.blockSigma C (Set.Iio r)) _).mpr
      fun j ↦ measurable_fst.comp
        (TauCeti.Probability.measurable_blockSigma_of_mem (Z := C) (S := Set.Iio r) (i := j.1) j.2)
  have heq : P.arrivalTime k = (fun x : Fin r → ℕ ↦ ∑ j : Fin r, if j.1 < k then x j else 0) ∘
      fun ω (j : Fin r) ↦ P.cycleLen j.1 ω := funext fun ω ↦ by
    simp only [Function.comp_apply, arrivalTime_def]
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun (j : ℕ) hj ↦
        (⟨j, lt_of_lt_of_le (Finset.mem_range.mp hj) hk⟩ : Fin r))
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩)
      (fun _ _ _ _ h ↦ congrArg Fin.val h)
      (fun (j : Fin r) hj ↦ ⟨j.1, Finset.mem_range.mpr (Finset.mem_filter.mp hj).2, rfl⟩)
      (fun _ _ ↦ rfl)
  exact heq ▸ (@measurable_of_countable (Fin r → ℕ) ℕ _ _ _ _ _).comp hPhi

private lemma measurable_cntPre_blockSigma (r t : ℕ) :
    Measurable[TauCeti.Probability.blockSigma
      (fun j ω ↦ (P.cycleLen j ω, P.cycleVal j ω)) (Set.Iio r)] (P.cntPre r t) := by
  let C : ℕ → Ω → ℕ × (ℕ → α) := fun j ω ↦ (P.cycleLen j ω, P.cycleVal j ω)
  have heq : P.cntPre r t = (fun (x : Fin (min t (r - 1)) → ℕ) ↦
      ∑ k : Fin (min t (r - 1)), if x k ≤ t then 1 else 0) ∘
      fun ω (k : Fin (min t (r - 1))) ↦ P.arrivalTime (k.1 + 1) ω := funext fun ω ↦ by
    simp only [Function.comp_apply]
    dsimp only [cntPre]
    rw [← Fin.sum_univ_eq_sum_range]
  rw [heq]
  exact (@measurable_of_countable (Fin (min t (r - 1)) → ℕ) ℕ _ _ _ _ _).comp
    ((@measurable_pi_iff Ω (Fin (min t (r - 1))) (fun _ ↦ ℕ)
      (TauCeti.Probability.blockSigma C (Set.Iio r)) _).mpr fun k ↦
      P.measurable_arrivalTime_blockSigma (by omega))

private lemma measurable_valPre_blockSigma {r : ℕ} (hr : 1 ≤ r) (t : ℕ) :
    Measurable[TauCeti.Probability.blockSigma
      (fun j ω ↦ (P.cycleLen j ω, P.cycleVal j ω)) (Set.Iio r)] (P.valPre r t) := by
  let C : ℕ → Ω → ℕ × (ℕ → α) := fun j ω ↦ (P.cycleLen j ω, P.cycleVal j ω)
  have hval_m {j : ℕ} (hj : j < r) (d : ℕ) :
      Measurable[TauCeti.Probability.blockSigma C (Set.Iio r)] (fun ω ↦ P.cycleVal j ω d) :=
    ((measurable_pi_apply d).comp measurable_snd).comp
      (TauCeti.Probability.measurable_blockSigma_of_mem (Z := C) (S := Set.Iio r) (i := j)
        (Set.mem_Iio.mpr hj))
  have hcnt_lt (ω : Ω) : P.cntPre r t ω < r := by
    have h1 : P.cntPre r t ω ≤ min t (r - 1) := by
      dsimp only [cntPre]
      refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℕ)) fun _ _ ↦ by
        split_ifs <;> omega).trans ?_
      simp
    omega
  exact measurable_nat_index_lt (TauCeti.Probability.blockSigma C (Set.Iio r))
    (F := fun k ω ↦ P.cycleVal k ω (t - P.arrivalTime k ω))
    (fun k hk ↦ measurable_nat_index (TauCeti.Probability.blockSigma C (Set.Iio r))
      (F := fun d ω ↦ P.cycleVal k ω d) (hval_m hk)
      ((@measurable_of_countable ℕ ℕ _ _ _ _ (fun m : ℕ ↦ t - m)).comp
        (P.measurable_arrivalTime_blockSigma hk.le)))
    hcnt_lt (P.measurable_cntPre_blockSigma r t)

private lemma measurableSet_renewalCount_succ_blockSigma (t₀ r : ℕ) :
    MeasurableSet[TauCeti.Probability.blockSigma
      (fun j ω ↦ (P.cycleLen j ω, P.cycleVal j ω)) (Set.Iio r)]
      {ω | P.renewalCount t₀ ω + 1 = r} := by
  let C : ℕ → Ω → ℕ × (ℕ → α) := fun j ω ↦ (P.cycleLen j ω, P.cycleVal j ω)
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · have h0 : {ω : Ω | P.renewalCount t₀ ω + 1 = 0} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω (h : P.renewalCount t₀ ω + 1 = 0) ↦ by omega
    rw [h0]; exact @MeasurableSet.empty Ω (TauCeti.Probability.blockSigma C (Set.Iio 0))
  · have heq : {ω : Ω | P.renewalCount t₀ ω + 1 = r} =
        (fun ω ↦ (P.arrivalTime (r - 1) ω, P.arrivalTime r ω)) ⁻¹'
          {p : ℕ × ℕ | p.1 ≤ t₀ ∧ t₀ < p.2} := by
      ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      rw [show P.renewalCount t₀ ω + 1 = r ↔ P.renewalCount t₀ ω = r - 1 by omega,
        P.renewalCount_eq_iff, Nat.sub_add_cancel hr_pos]
    rw [heq]; exact ((P.measurable_arrivalTime_blockSigma (Nat.sub_le r 1)).prodMk
      (P.measurable_arrivalTime_blockSigma le_rfl)) MeasurableSet.of_discrete

private lemma postCycle_joint_law [IsProbabilityMeasure μ] (t₀ : ℕ) :
    let K : Ω → ℕ := fun ω ↦ P.renewalCount t₀ ω + 1
    let C : ℕ → Ω → ℕ × (ℕ → α) := fun k ω ↦ (P.cycleLen k ω, P.cycleVal k ω)
    let U : Ω → (Fin t₀ → α) × ℕ :=
      fun ω ↦ (fun i : Fin t₀ ↦ P.value i.1 ω, P.arrivalTime (K ω) ω)
    let V : Ω → ℕ → ℕ × (ℕ → α) := fun ω k ↦ C (K ω + k) ω
    μ.map (fun ω ↦ (U ω, V ω)) =
      (μ.map U).prod (Measure.infinitePi fun _ : ℕ ↦ μ.map (C 0)) := by
  intro K C U V
  have hC_meas (k : ℕ) : Measurable (C k) :=
    (P.measurable_cycleLen k).prodMk (P.measurable_cycleVal k)
  have hK_meas : Measurable K := (P.measurable_renewalCount t₀).add_const 1
  have hU_meas : Measurable U :=
    ((measurable_pi_iff (X := fun _ : Fin t₀ ↦ α)).mpr fun i ↦ P.measurable_value i.1).prodMk
      (measurable_nat_index _ (F := P.arrivalTime) P.measurable_arrivalTime hK_meas)
  have hV_meas : Measurable V :=
    (measurable_pi_iff (X := fun _ : ℕ ↦ ℕ × (ℕ → α))).mpr fun k ↦
      measurable_nat_index _ (F := C) hC_meas (hK_meas.add_const k)
  let U_r (r : ℕ) (ω : Ω) : (Fin t₀ → α) × ℕ :=
    (fun i : Fin t₀ ↦ P.valPre r i.1 ω, P.arrivalTime r ω)
  have hU_r_eq {r : ℕ} {ω : Ω} (hK : K ω = r) : U_r r ω = U ω :=
    Prod.ext (funext fun i ↦ by simp only [U, U_r, valPre, value_def, P.cntPre_eq hK i.2.le])
      (by simp only [U, U_r, hK])
  have hU_r_block {r : ℕ} (hr : 1 ≤ r) :
      Measurable[TauCeti.Probability.blockSigma C (Set.Iio r)] (U_r r) :=
    (@measurable_pi_iff Ω (Fin t₀) (fun _ ↦ α) (TauCeti.Probability.blockSigma C (Set.Iio r))
      _ |>.mpr fun i ↦ P.measurable_valPre_blockSigma hr i.1).prodMk
      (P.measurable_arrivalTime_blockSigma le_rfl)
  let πLaw : Measure (ℕ → ℕ × (ℕ → α)) := Measure.infinitePi fun _ : ℕ ↦ μ.map (C 0)
  have : IsProbabilityMeasure (μ.map (fun ω ↦ (U ω, V ω))) :=
    ⟨by rw [Measure.map_apply (hU_meas.prodMk hV_meas) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  refine Measure.ext_prod fun {A B} hA hB ↦ ?_
  rw [Measure.map_apply (hU_meas.prodMk hV_meas) (hA.prod hB), Measure.prod_prod,
    Measure.map_apply hU_meas hA]
  have hpart_pre : (fun ω ↦ (U ω, V ω)) ⁻¹' (A ×ˢ B) =
      ⋃ r ∈ Finset.Ico 1 (t₀ + 2), {ω | K ω = r} ∩ (U_r r ⁻¹' A) ∩
        ((fun ω k ↦ C (r + k) ω) ⁻¹' B) := by
    ext ω; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_iUnion, Finset.mem_Ico,
      Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro ⟨hU, hV⟩
      refine ⟨K ω, ⟨by dsimp [K]; omega, by have := P.renewalCount_le t₀ ω; dsimp [K]; omega⟩,
        ⟨rfl, by rw [hU_r_eq rfl]; exact hU⟩, hV⟩
    · rintro ⟨r, _, ⟨hKr, hUr⟩, hVr⟩
      refine ⟨?_, ?_⟩
      · rw [← hU_r_eq hKr]; exact hUr
      · change (fun k ↦ C (K ω + k) ω) ∈ B; rw [hKr]; exact hVr
  have hpart_A : U ⁻¹' A = ⋃ r ∈ Finset.Ico 1 (t₀ + 2), {ω | K ω = r} ∩ (U_r r ⁻¹' A) := by
    ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_Ico, Set.mem_inter_iff,
      Set.mem_ofPred_eq]
    constructor
    · intro hU
      refine ⟨K ω, ⟨by dsimp [K]; omega, by have := P.renewalCount_le t₀ ω; dsimp [K]; omega⟩,
        rfl, by rw [hU_r_eq rfl]; exact hU⟩
    · rintro ⟨r, _, hKr, hUr⟩; rw [← hU_r_eq hKr]; exact hUr
  have hdisj1 : (Finset.Ico 1 (t₀ + 2) : Set ℕ).PairwiseDisjoint
      (fun r ↦ {ω | K ω = r} ∩ (U_r r ⁻¹' A) ∩ ((fun ω k ↦ C (r + k) ω) ⁻¹' B)) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ ⟨⟨h1, _⟩, _⟩ ⟨⟨h2, _⟩, _⟩ ↦
      hne (Eq.trans h1.symm h2)
  have hdisj2 : (Finset.Ico 1 (t₀ + 2) : Set ℕ).PairwiseDisjoint
      (fun r ↦ {ω | K ω = r} ∩ (U_r r ⁻¹' A)) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ ⟨h1, _⟩ ⟨h2, _⟩ ↦ hne (Eq.trans h1.symm h2)
  have htail_law (r : ℕ) : μ ((fun ω k ↦ C (r + k) ω) ⁻¹' B) = πLaw B := by
    have hshift_ind : iIndepFun (fun k ω ↦ C (r + k) ω) μ :=
      P.iIndepFun_cycle.precomp (add_right_injective r)
    have hmap : μ.map (fun ω k ↦ C (r + k) ω) = πLaw := by
      rw [hshift_ind.map_fun_eq_infinitePi_map fun k ↦ hC_meas (r + k),
        show (fun k ↦ μ.map (fun ω ↦ C (r + k) ω)) = (fun _ : ℕ ↦ μ.map (C 0)) from
          funext fun k ↦ (P.identDistrib_cycle (r + k)).map_eq]
    rw [← Measure.map_apply (measurable_pi_iff.mpr fun k ↦ hC_meas (r + k)) hB, hmap]
  have hm2 (r : ℕ) (hr : r ∈ Finset.Ico 1 (t₀ + 2)) :
      MeasurableSet ({ω | K ω = r} ∩ (U_r r ⁻¹' A)) :=
    (TauCeti.Probability.blockSigma_le _ (fun k _ ↦ hC_meas k) _
        (P.measurableSet_renewalCount_succ_blockSigma t₀ r)).inter
      (TauCeti.Probability.blockSigma_le _ (fun k _ ↦ hC_meas k) _
        ((hU_r_block (Finset.mem_Ico.mp hr).1) hA))
  rw [hpart_pre, hpart_A, measure_biUnion_finset hdisj1 (fun r hr ↦
    (hm2 r hr).inter ((measurable_pi_iff.mpr fun k ↦ hC_meas (r + k)) hB)),
    measure_biUnion_finset hdisj2 hm2, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hind_r := indep_blockSigma_of_disjoint P.iIndepFun_cycle hC_meas
    (Set.Iio_disjoint_Ici (a := r) le_rfl)
  have hB_m : MeasurableSet[TauCeti.Probability.blockSigma C (Set.Ici r)]
      ((fun ω k ↦ C (r + k) ω) ⁻¹' B) :=
    (@measurable_pi_iff Ω ℕ (fun _ ↦ ℕ × (ℕ → α))
      (TauCeti.Probability.blockSigma C (Set.Ici r)) _ |>.mpr fun k ↦
      TauCeti.Probability.measurable_blockSigma_of_mem (Z := C) (S := Set.Ici r) (i := r + k)
        (Set.mem_Ici.mpr (Nat.le_add_right r k))) hB
  rw [(hind_r.indepSet_of_measurableSet
    ((P.measurableSet_renewalCount_succ_blockSigma t₀ r).inter
      ((hU_r_block (Finset.mem_Ico.mp hr).1) hA)) hB_m).measure_inter_eq_mul, htail_law r]

/-- **Post-cycle independence theorem**: for a deterministic time `t₀`, let `K(ω) = N(t₀) + 1` be
the index of the first regeneration strictly after `t₀`. Then the shifted cycle sequence
`k ↦ (τ_{K + k}, cycleVal_{K + k})` is i.i.d. with the same cycle law and is independent of
`(value 0, ..., value (t₀ - 1))` and `arrivalTime K`. -/
theorem postCycle_indep [IsProbabilityMeasure μ] (t₀ : ℕ) :
    let K : Ω → ℕ := fun ω ↦ P.renewalCount t₀ ω + 1
    let C : ℕ → Ω → ℕ × (ℕ → α) := fun k ω ↦ (P.cycleLen k ω, P.cycleVal k ω)
    IndepFun
      (fun ω ↦ (fun i : Fin t₀ ↦ P.value i.1 ω, P.arrivalTime (K ω) ω))
      (fun ω (k : ℕ) ↦ C (K ω + k) ω) μ ∧
      iIndepFun (fun k ω ↦ C (K ω + k) ω) μ ∧
      (∀ k, IdentDistrib (fun ω ↦ C (K ω + k) ω) (C 0) μ μ) := by
  intro K C
  have hC_meas (k : ℕ) : Measurable (C k) :=
    (P.measurable_cycleLen k).prodMk (P.measurable_cycleVal k)
  let U : Ω → (Fin t₀ → α) × ℕ :=
    fun ω ↦ (fun i : Fin t₀ ↦ P.value i.1 ω, P.arrivalTime (K ω) ω)
  let V : Ω → ℕ → ℕ × (ℕ → α) := fun ω k ↦ C (K ω + k) ω
  have hK_meas : Measurable K := (P.measurable_renewalCount t₀).add_const 1
  have hU_meas : Measurable U :=
    ((measurable_pi_iff (X := fun _ : Fin t₀ ↦ α)).mpr fun i ↦ P.measurable_value i.1).prodMk
      (measurable_nat_index _ (F := P.arrivalTime) P.measurable_arrivalTime hK_meas)
  have hV_meas : Measurable V :=
    (measurable_pi_iff (X := fun _ : ℕ ↦ ℕ × (ℕ → α))).mpr fun k ↦
      measurable_nat_index _ (F := C) hC_meas (hK_meas.add_const k)
  let πLaw : Measure (ℕ → ℕ × (ℕ → α)) := Measure.infinitePi fun _ : ℕ ↦ μ.map (C 0)
  have hjoint : μ.map (fun ω ↦ (U ω, V ω)) = (μ.map U).prod πLaw := P.postCycle_joint_law t₀
  have hV_law : μ.map V = πLaw := by
    have h1 := congr_arg (Measure.map Prod.snd) hjoint
    rw [Measure.map_map measurable_snd (hU_meas.prodMk hV_meas), Measure.map_snd_prod,
      Measure.map_apply hU_meas MeasurableSet.univ, Set.preimage_univ, measure_univ,
      one_smul] at h1
    exact h1
  have hVk_meas (k : ℕ) : Measurable (fun ω ↦ C (K ω + k) ω) :=
    measurable_nat_index _ hC_meas (hK_meas.add_const k)
  have hVk_law (k : ℕ) : μ.map (fun ω ↦ C (K ω + k) ω) = μ.map (C 0) := by
    rw [show (fun ω ↦ C (K ω + k) ω) = (fun z : ℕ → ℕ × (ℕ → α) ↦ z k) ∘ V from rfl,
      ← Measure.map_map (measurable_pi_apply k) hV_meas, hV_law, Measure.infinitePi_map_eval]
  refine ⟨?_, ?_, fun k ↦ ⟨(hVk_meas k).aemeasurable, (hC_meas 0).aemeasurable, hVk_law k⟩⟩
  · rw [indepFun_iff_map_prod_eq_prod_map_map hU_meas.aemeasurable hV_meas.aemeasurable, hV_law]
    exact hjoint
  · rw [iIndepFun_iff_map_fun_eq_infinitePi_map hVk_meas]
    rw [show (fun ω k ↦ C (K ω + k) ω) = V from rfl, hV_law]
    simp_rw [hVk_law]; rfl

/-- Construct a discrete-time regenerative process with `T = 1` from an i.i.d. sequence `X`. -/
def ofIID (μ : Measure Ω) (X : ℕ → Ω → α) (hX_meas : ∀ k, Measurable (X k))
    (hX_indep : iIndepFun X μ) (hX_ident : ∀ k, IdentDistrib (X k) (X 0) μ μ) :
    DiscreteRegenerativeProcess Ω μ α 1 where
  cycleLen _ _ := 1
  cycleVal k ω _ := X k ω
  cycleLen_pos _ _ := le_rfl
  cycleLen_le _ _ := le_rfl
  measurable_cycleLen _ := measurable_const
  measurable_cycleVal k := measurable_pi_iff.mpr fun _ ↦ hX_meas k
  iIndepFun_cycle := hX_indep.comp (fun _ x ↦ ((1 : ℕ), fun _ ↦ x))
    fun _ ↦ measurable_const.prodMk (measurable_pi_iff.mpr fun _ ↦ measurable_id)
  identDistrib_cycle k := (hX_ident k).comp
    (measurable_const.prodMk (measurable_pi_iff.mpr fun _ ↦ measurable_id))

@[simp] lemma ofIID_cycleLen (μ : Measure Ω) (X : ℕ → Ω → α) (hX_meas : ∀ k, Measurable (X k))
    (hX_indep : iIndepFun X μ) (hX_ident : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    (k : ℕ) (ω : Ω) : (ofIID μ X hX_meas hX_indep hX_ident).cycleLen k ω = 1 := by rfl

@[simp] lemma ofIID_cycleVal (μ : Measure Ω) (X : ℕ → Ω → α) (hX_meas : ∀ k, Measurable (X k))
    (hX_indep : iIndepFun X μ) (hX_ident : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    (k : ℕ) (ω : Ω) (s : ℕ) : (ofIID μ X hX_meas hX_indep hX_ident).cycleVal k ω s = X k ω := by
  rfl

@[simp] lemma ofIID_value (μ : Measure Ω) (X : ℕ → Ω → α) (hX_meas : ∀ k, Measurable (X k))
    (hX_indep : iIndepFun X μ) (hX_ident : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    (t : ℕ) (ω : Ω) : (ofIID μ X hX_meas hX_indep hX_ident).value t ω = X t ω := by
  have harr (k : ℕ) : (ofIID μ X hX_meas hX_indep hX_ident).arrivalTime k ω = k := by
    simp [arrivalTime_def, ofIID_cycleLen]
  have hrc : (ofIID μ X hX_meas hX_indep hX_ident).renewalCount t ω = t :=
    (ofIID μ X hX_meas hX_indep hX_ident).renewalCount_eq_iff.mpr ⟨by simp [harr], by simp [harr]⟩
  rw [value_def, hrc, ofIID_cycleVal]

/-- The cycle mean of `ofIID` equals the single-step expectation `∫ ω, g (X 0 ω) ∂μ`. -/
@[simp] lemma ofIID_cycleMean [IsProbabilityMeasure μ] (X : ℕ → Ω → α)
    (hX_meas : ∀ k, Measurable (X k)) (hX_indep : iIndepFun X μ)
    (hX_ident : ∀ k, IdentDistrib (X k) (X 0) μ μ) (g : α → ℝ) :
    (ofIID μ X hX_meas hX_indep hX_ident).cycleMean g = ∫ ω, g (X 0 ω) ∂μ := by
  rw [cycleMean_def]
  simp only [cycleSum_def, ofIID_cycleLen, ofIID_cycleVal, Finset.range_one, Finset.sum_singleton,
    Nat.cast_one, integral_const, probReal_univ, one_smul, div_one]

section FirstCoordinateIID

variable {β : Type*} [MeasurableSpace β]

private lemma fst_cycle_indep_seq [IsProbabilityMeasure μ]
    (Q : DiscreteRegenerativeProcess Ω μ (β × α) T)
    (hfst_indep_len : IndepFun (Q.cycleLen 0) (fun ω s ↦ (Q.cycleVal 0 ω s).1) μ) (k : ℕ) :
    IndepFun (Q.cycleLen k) (fun ω s ↦ (Q.cycleVal k ω s).1) μ := by
  have hπ : Measurable (fun p : ℕ × (ℕ → β × α) ↦ (p.1, fun s ↦ (p.2 s).1)) :=
    measurable_fst.prodMk (measurable_pi_iff.mpr fun s ↦
      measurable_fst.comp ((measurable_pi_apply s).comp measurable_snd))
  have hid := (Q.identDistrib_cycle k).comp hπ
  have hτm (j : ℕ) : Measurable (Q.cycleLen j) := Q.measurable_cycleLen j
  have hZm (j : ℕ) : Measurable (fun ω s ↦ (Q.cycleVal j ω s).1) :=
    measurable_pi_iff.mpr fun s ↦ measurable_fst.comp ((measurable_pi_apply s).comp
      (Q.measurable_cycleVal j))
  rw [indepFun_iff_map_prod_eq_prod_map_map (hτm k).aemeasurable (hZm k).aemeasurable]
  have h0 := (indepFun_iff_map_prod_eq_prod_map_map (hτm 0).aemeasurable (hZm 0).aemeasurable).mp
    hfst_indep_len
  have hmap_len : μ.map (Q.cycleLen k) = μ.map (Q.cycleLen 0) :=
    ((Q.identDistrib_cycle k).comp measurable_fst).map_eq
  have hmap_seq : μ.map (fun ω s ↦ (Q.cycleVal k ω s).1) =
      μ.map (fun ω s ↦ (Q.cycleVal 0 ω s).1) :=
    (hid.comp measurable_snd).map_eq
  rw [hmap_len, hmap_seq, ← h0]; exact hid.map_eq

/-- Within-cycle first-coordinate independence from cycle length and identical distribution across
all cycles `k` and offsets `s`. -/
theorem fst_cycle_indep [IsProbabilityMeasure μ]
    (Q : DiscreteRegenerativeProcess Ω μ (β × α) T)
    (hfst_ident : ∀ s, IdentDistrib (fun ω ↦ (Q.cycleVal 0 ω s).1)
      (fun ω ↦ (Q.cycleVal 0 ω 0).1) μ μ)
    (hfst_indep_len : IndepFun (Q.cycleLen 0) (fun ω s ↦ (Q.cycleVal 0 ω s).1) μ) :
    (∀ k s, IndepFun (Q.cycleLen k) (fun ω ↦ (Q.cycleVal k ω s).1) μ) ∧
      (∀ k s, IdentDistrib (fun ω ↦ (Q.cycleVal k ω s).1)
        (fun ω ↦ (Q.cycleVal 0 ω 0).1) μ μ) := by
  refine ⟨fun k s ↦ (Q.fst_cycle_indep_seq hfst_indep_len k).comp measurable_id
    (measurable_pi_apply s), fun k s ↦ ?_⟩
  have hm : Measurable (fun p : ℕ × (ℕ → β × α) ↦ (p.2 s).1) :=
    measurable_fst.comp ((measurable_pi_apply s).comp measurable_snd)
  exact ((Q.identDistrib_cycle k).comp hm).trans (hfst_ident s)

private lemma fst_cycle_inter_eq_mul [IsProbabilityMeasure μ]
    (Q : DiscreteRegenerativeProcess Ω μ (β × α) T)
    (hfst_iIndep : iIndepFun (fun s ω ↦ (Q.cycleVal 0 ω s).1) μ)
    (hfst_ident : ∀ s, IdentDistrib (fun ω ↦ (Q.cycleVal 0 ω s).1)
      (fun ω ↦ (Q.cycleVal 0 ω 0).1) μ μ)
    (hfst_indep_len : IndepFun (Q.cycleLen 0) (fun ω s ↦ (Q.cycleVal 0 ω s).1) μ)
    (k ℓ : ℕ) (S : Finset ℕ) (B : ℕ → Set β) (hB : ∀ s ∈ S, MeasurableSet (B s)) :
    μ ((Q.cycleLen k ⁻¹' {ℓ}) ∩ ⋂ s ∈ S, (fun ω ↦ (Q.cycleVal k ω s).1) ⁻¹' B s) =
      μ (Q.cycleLen k ⁻¹' {ℓ}) * ∏ s ∈ S, μ ((fun ω ↦ (Q.cycleVal 0 ω 0).1) ⁻¹' B s) := by
  let D : Set (ℕ → β) := ⋂ s ∈ S, (fun x : ℕ → β ↦ x s) ⁻¹' B s
  have hD : MeasurableSet D := MeasurableSet.biInter S.countable_toSet fun s hs ↦
    measurable_pi_apply s (hB s hs)
  have hpre : (⋂ s ∈ S, (fun ω ↦ (Q.cycleVal k ω s).1) ⁻¹' B s) =
      (fun ω s ↦ (Q.cycleVal k ω s).1) ⁻¹' D := by
    ext ω; simp [D]
  have hZm (j : ℕ) : Measurable (fun ω s ↦ (Q.cycleVal j ω s).1) :=
    measurable_pi_iff.mpr fun s ↦ measurable_fst.comp ((measurable_pi_apply s).comp
      (Q.measurable_cycleVal j))
  have hind := (Q.fst_cycle_indep_seq hfst_indep_len k).measure_inter_preimage_eq_mul {ℓ} D
    (measurableSet_singleton ℓ) hD
  rw [hpre, hind]; congr 1
  have hseq_id : IdentDistrib (fun ω s ↦ (Q.cycleVal k ω s).1)
      (fun ω s ↦ (Q.cycleVal 0 ω s).1) μ μ :=
    (Q.identDistrib_cycle k).comp (measurable_pi_iff.mpr fun s ↦
      measurable_fst.comp ((measurable_pi_apply s).comp measurable_snd))
  rw [← Measure.map_apply (hZm k) hD, hseq_id.map_eq, Measure.map_apply (hZm 0) hD]
  have hpre0 : (fun ω s ↦ (Q.cycleVal 0 ω s).1) ⁻¹' D =
      ⋂ s ∈ S, (fun ω ↦ (Q.cycleVal 0 ω s).1) ⁻¹' B s := by ext ω; simp [D]
  rw [hpre0, hfst_iIndep.measure_inter_preimage_eq_mul S hB]
  exact Finset.prod_congr rfl fun s hs ↦ (hfst_ident s).measure_mem_eq (hB s hs)

private lemma fst_value_measure_iInter_fin [IsProbabilityMeasure μ]
    (Q : DiscreteRegenerativeProcess Ω μ (β × α) T)
    (hfst_iIndep : iIndepFun (fun s ω ↦ (Q.cycleVal 0 ω s).1) μ)
    (hfst_ident : ∀ s, IdentDistrib (fun ω ↦ (Q.cycleVal 0 ω s).1)
      (fun ω ↦ (Q.cycleVal 0 ω 0).1) μ μ)
    (hfst_indep_len : IndepFun (Q.cycleLen 0) (fun ω s ↦ (Q.cycleVal 0 ω s).1) μ)
    (n : ℕ) (A : Fin n → Set β) (hA : ∀ j, MeasurableSet (A j)) :
    μ (⋂ j : Fin n, (fun ω ↦ (Q.value j.1 ω).1) ⁻¹' A j) =
      ∏ j : Fin n, μ ((fun ω ↦ (Q.cycleVal 0 ω 0).1) ⁻¹' A j) := by
  classical
  let L : Finset (Fin n → Fin (T + 1)) := Finset.univ.filter fun ℓ ↦ ∀ k : Fin n, 1 ≤ (ℓ k).1
  let E : (Fin n → Fin (T + 1)) → Set Ω := fun ℓ ↦
    ⋂ k : Fin n, Q.cycleLen k.1 ⁻¹' {(ℓ k).1}
  have hE_meas (ℓ : Fin n → Fin (T + 1)) : MeasurableSet (E ℓ) :=
    MeasurableSet.iInter fun k ↦ Q.measurable_cycleLen k.1 (measurableSet_singleton _)
  let W : Set Ω := ⋂ j : Fin n, (fun ω ↦ (Q.value j.1 ω).1) ⁻¹' A j
  have hW_meas : MeasurableSet W := MeasurableSet.iInter fun j ↦
    (measurable_fst.comp (Q.measurable_value j.1)) (hA j)
  have hcover : (⋃ ℓ ∈ L, E ℓ) = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun ω ↦ Set.mem_iUnion₂.mpr ?_
    refine ⟨fun k ↦ ⟨Q.cycleLen k.1 ω, Nat.lt_succ_of_le (Q.cycleLen_le k.1 ω)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k ↦ Q.cycleLen_pos k.1 ω⟩,
      Set.mem_iInter.mpr fun k ↦ rfl⟩
  have hdisj : (L : Set (Fin n → Fin (T + 1))).PairwiseDisjoint E := by
    intro ℓ₁ _ ℓ₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    apply hne; funext k; apply Fin.ext
    have h1k := Set.mem_iInter.mp h1 k
    have h2k := Set.mem_iInter.mp h2 k
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at h1k h2k
    exact h1k.symm.trans h2k
  have hatom (ℓ : Fin n → Fin (T + 1)) (_hℓ : ℓ ∈ L) :
      μ (E ℓ ∩ W) = μ (E ℓ) * ∏ j : Fin n, μ ((fun ω ↦ (Q.cycleVal 0 ω 0).1) ⁻¹' A j) := by
    by_cases hne : (E ℓ).Nonempty; swap
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.empty_inter, measure_empty, zero_mul]
    obtain ⟨ω₀, hω₀⟩ := hne
    have hlen_eq (ω : Ω) (hω : ω ∈ E ℓ) (k : Fin n) : Q.cycleLen k.1 ω = (ℓ k).1 :=
      Set.mem_iInter.mp hω k
    have harr_eq (ω : Ω) (hω : ω ∈ E ℓ) {m : ℕ} (hm : m ≤ n) :
        Q.arrivalTime m ω = Q.arrivalTime m ω₀ := by
      simp only [arrivalTime_def]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' : i < n := lt_of_lt_of_le (Finset.mem_range.mp hi) hm
      rw [hlen_eq ω hω ⟨i, hi'⟩, hlen_eq ω₀ hω₀ ⟨i, hi'⟩]
    have hrc_eq (ω : Ω) (hω : ω ∈ E ℓ) (j : Fin n) :
        Q.renewalCount j.1 ω = Q.renewalCount j.1 ω₀ := by
      simp only [renewalCount_def]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' : i + 1 ≤ n := Nat.succ_le_of_lt ((Finset.mem_range.mp hi).trans j.2)
      rw [harr_eq ω hω hi']
    let k_ℓ : Fin n → Fin n := fun j ↦
      ⟨Q.renewalCount j.1 ω₀, lt_of_le_of_lt (Q.renewalCount_le j.1 ω₀) j.2⟩
    let s_ℓ : Fin n → ℕ := fun j ↦ j.1 - Q.arrivalTime (k_ℓ j).1 ω₀
    have hinj : Function.Injective (fun j : Fin n ↦ (k_ℓ j, s_ℓ j)) := by
      intro j₁ j₂ h
      have hk : (k_ℓ j₁).1 = (k_ℓ j₂).1 := congrArg (fun p ↦ p.1.1) h
      have hs : s_ℓ j₁ = s_ℓ j₂ := congrArg Prod.snd h
      have h1 := (Q.arrivalTime_renewalCount_succ_bounds j₁.1 ω₀).1
      have h2 := (Q.arrivalTime_renewalCount_succ_bounds j₂.1 ω₀).1
      apply Fin.ext; dsimp [k_ℓ, s_ℓ] at hk hs
      rw [hk] at h1 hs
      omega
    let J : Fin n → Finset (Fin n) := fun k ↦ Finset.univ.filter fun j ↦ k_ℓ j = k
    let S : Fin n → Finset ℕ := fun k ↦ (J k).image s_ℓ
    let B : Fin n → ℕ → Set β := fun k s ↦ ⋂ j ∈ (J k).filter (fun j ↦ s_ℓ j = s), A j
    have hB_meas (k : Fin n) (s : ℕ) : MeasurableSet (B k s) :=
      MeasurableSet.biInter (((J k).filter (fun j ↦ s_ℓ j = s)).countable_toSet) fun j _ ↦ hA j
    have hB_eval (k : Fin n) {j : Fin n} (hj : j ∈ J k) : B k (s_ℓ j) = A j := by
      have hfilt : (J k).filter (fun j' ↦ s_ℓ j' = s_ℓ j) = {j} := by
        ext j'; simp only [Finset.mem_filter, Finset.mem_singleton, J, Finset.mem_univ, true_and]
        refine ⟨fun ⟨hk', hs'⟩ ↦ hinj (Prod.ext (hk'.trans (Finset.mem_filter.mp hj).2.symm) hs'),
          ?_⟩
        rintro rfl; exact ⟨(Finset.mem_filter.mp hj).2, rfl⟩
      rw [show B k (s_ℓ j) = ⋂ j' ∈ (J k).filter (fun j' ↦ s_ℓ j' = s_ℓ j), A j' from rfl,
        hfilt]
      ext x; simp [Finset.mem_singleton]
    have hset_eq : E ℓ ∩ W =
        ⋂ k : Fin n, ((Q.cycleLen k.1 ⁻¹' {(ℓ k).1}) ∩
          ⋂ s ∈ S k, (fun ω ↦ (Q.cycleVal k.1 ω s).1) ⁻¹' B k s) := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff,
        E, W]
      constructor
      · rintro ⟨hE, hW⟩ k
        refine ⟨hE k, fun s hs ↦ ?_⟩
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hs
        rw [hB_eval k hj]
        have hkj : Q.renewalCount j.1 ω = k.1 :=
          (hrc_eq ω (Set.mem_iInter.mpr hE) j).trans (congrArg Fin.val (Finset.mem_filter.mp hj).2)
        have harj : Q.arrivalTime (Q.renewalCount j.1 ω) ω = Q.arrivalTime (k_ℓ j).1 ω₀ := by
          rw [hrc_eq ω (Set.mem_iInter.mpr hE) j]
          exact harr_eq ω (Set.mem_iInter.mpr hE) (k_ℓ j).2.le
        have hval := hW j
        rw [value_def, harj, hkj] at hval
        exact hval
      · intro h
        have hE : ω ∈ E ℓ := Set.mem_iInter.mpr fun k ↦ (h k).1
        refine ⟨fun k ↦ (h k).1, fun j ↦ ?_⟩
        have hj : j ∈ J (k_ℓ j) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        have hmem := (h (k_ℓ j)).2 (s_ℓ j) (Finset.mem_image_of_mem s_ℓ hj)
        rw [hB_eval (k_ℓ j) hj] at hmem
        have harj : Q.arrivalTime (Q.renewalCount j.1 ω) ω = Q.arrivalTime (k_ℓ j).1 ω₀ := by
          rw [hrc_eq ω hE j]; exact harr_eq ω hE (k_ℓ j).2.le
        rw [value_def, harj, hrc_eq ω hE j]; exact hmem
    let D : Fin n → Set (ℕ × (ℕ → β × α)) := fun k ↦
      (Prod.fst ⁻¹' {(ℓ k).1}) ∩
        ⋂ s ∈ S k, (fun p : ℕ × (ℕ → β × α) ↦ (p.2 s).1) ⁻¹' B k s
    have hD_meas (k : Fin n) : MeasurableSet (D k) :=
      (measurable_fst (measurableSet_singleton _)).inter
        (MeasurableSet.biInter (S k).countable_toSet fun s _ ↦
          (measurable_fst.comp ((measurable_pi_apply s).comp measurable_snd)) (hB_meas k s))
    have hpre_D : (⋂ k : Fin n, ((Q.cycleLen k.1 ⁻¹' {(ℓ k).1}) ∩
        ⋂ s ∈ S k, (fun ω ↦ (Q.cycleVal k.1 ω s).1) ⁻¹' B k s)) =
        ⋂ k ∈ (Finset.univ : Finset (Fin n)),
          (fun ω ↦ (Q.cycleLen k.1 ω, Q.cycleVal k.1 ω)) ⁻¹' D k := by
      ext ω; simp [D]
    have hind_fin : iIndepFun (fun (k : Fin n) ω ↦ (Q.cycleLen k.1 ω, Q.cycleVal k.1 ω)) μ :=
      Q.iIndepFun_cycle.precomp Fin.val_injective
    have hE_prod : μ (E ℓ) = ∏ k : Fin n, μ (Q.cycleLen k.1 ⁻¹' {(ℓ k).1}) := by
      have hlen_ind : iIndepFun (fun (k : Fin n) ω ↦ Q.cycleLen k.1 ω) μ :=
        hind_fin.comp (fun _ p ↦ p.1) fun _ ↦ measurable_fst
      have hEq : E ℓ = ⋂ k ∈ (Finset.univ : Finset (Fin n)), Q.cycleLen k.1 ⁻¹' {(ℓ k).1} := by
        ext ω; simp [E]
      rw [hEq, hlen_ind.measure_inter_preimage_eq_mul Finset.univ
        (fun k _ ↦ measurableSet_singleton _)]
    rw [hset_eq, hpre_D, hind_fin.measure_inter_preimage_eq_mul Finset.univ fun k _ ↦ hD_meas k]
    have hfac (k : Fin n) :
        μ ((fun ω ↦ (Q.cycleLen k.1 ω, Q.cycleVal k.1 ω)) ⁻¹' D k) =
          μ (Q.cycleLen k.1 ⁻¹' {(ℓ k).1}) *
            ∏ j ∈ J k, μ ((fun ω ↦ (Q.cycleVal 0 ω 0).1) ⁻¹' A j) := by
      have heq_k : (fun ω ↦ (Q.cycleLen k.1 ω, Q.cycleVal k.1 ω)) ⁻¹' D k =
          (Q.cycleLen k.1 ⁻¹' {(ℓ k).1}) ∩
            ⋂ s ∈ S k, (fun ω ↦ (Q.cycleVal k.1 ω s).1) ⁻¹' B k s := by
        ext ω; simp [D]
      rw [heq_k, Q.fst_cycle_inter_eq_mul hfst_iIndep hfst_ident hfst_indep_len k.1 (ℓ k).1
        (S k) (B k) fun s _ ↦ hB_meas k s]
      congr 1
      rw [Finset.prod_image (fun j₁ hj₁ j₂ hj₂ hs ↦ hinj (Prod.ext
        ((Finset.mem_filter.mp hj₁).2.trans (Finset.mem_filter.mp hj₂).2.symm) hs))]
      exact Finset.prod_congr rfl fun j hj ↦ by rw [hB_eval k hj]
    simp_rw [hfac, Finset.prod_mul_distrib, ← hE_prod]
    congr 1
    exact Finset.prod_fiberwise_of_maps_to (fun j _ ↦ Finset.mem_univ (k_ℓ j)) _
  have hW_split : W = ⋃ ℓ ∈ L, (E ℓ ∩ W) := by
    rw [← Set.iUnion₂_inter, hcover, Set.univ_inter]
  have hdisj_W : (L : Set (Fin n → Fin (T + 1))).PairwiseDisjoint (fun ℓ ↦ E ℓ ∩ W) :=
    fun ℓ₁ h1 ℓ₂ h2 hne ↦ (hdisj h1 h2 hne).mono Set.inter_subset_left Set.inter_subset_left
  calc μ W = μ (⋃ ℓ ∈ L, (E ℓ ∩ W)) := congrArg μ hW_split
    _ = ∑ ℓ ∈ L, μ (E ℓ ∩ W) :=
        measure_biUnion_finset hdisj_W fun ℓ _ ↦ (hE_meas ℓ).inter hW_meas
    _ = ∑ ℓ ∈ L, μ (E ℓ) * ∏ j : Fin n, μ ((fun ω ↦ (Q.cycleVal 0 ω 0).1) ⁻¹' A j) :=
        Finset.sum_congr rfl hatom
    _ = (∑ ℓ ∈ L, μ (E ℓ)) * ∏ j : Fin n, μ ((fun ω ↦ (Q.cycleVal 0 ω 0).1) ⁻¹' A j) :=
        (Finset.sum_mul _ _ _).symm
    _ = μ (⋃ ℓ ∈ L, E ℓ) * ∏ j : Fin n, μ ((fun ω ↦ (Q.cycleVal 0 ω 0).1) ⁻¹' A j) := by
        rw [measure_biUnion_finset hdisj fun ℓ _ ↦ hE_meas ℓ]
    _ = ∏ j : Fin n, μ ((fun ω ↦ (Q.cycleVal 0 ω 0).1) ⁻¹' A j) := by
        rw [hcover, measure_univ, one_mul]

/-- If the first coordinate is i.i.d. within cycle `0` and independent of `τ_0`, then the
unpacked first-coordinate process `t ↦ (Q.value t ·).1` is finite-horizon i.i.d. with law
`(Q.cycleVal 0 · 0).1`. -/
theorem fst_value_iIndepFun_fin [IsProbabilityMeasure μ]
    (Q : DiscreteRegenerativeProcess Ω μ (β × α) T)
    (hfst_iIndep : iIndepFun (fun s ω ↦ (Q.cycleVal 0 ω s).1) μ)
    (hfst_ident : ∀ s, IdentDistrib (fun ω ↦ (Q.cycleVal 0 ω s).1)
      (fun ω ↦ (Q.cycleVal 0 ω 0).1) μ μ)
    (hfst_indep_len : IndepFun (Q.cycleLen 0) (fun ω s ↦ (Q.cycleVal 0 ω s).1) μ) :
    (∀ n : ℕ, iIndepFun (fun j : Fin n ↦ fun ω ↦ (Q.value j.1 ω).1) μ) ∧
      (∀ t : ℕ, IdentDistrib (fun ω ↦ (Q.value t ω).1)
        (fun ω ↦ (Q.cycleVal 0 ω 0).1) μ μ) := by
  classical
  have hident (t : ℕ) :
      IdentDistrib (fun ω ↦ (Q.value t ω).1) (fun ω ↦ (Q.cycleVal 0 ω 0).1) μ μ := by
    have hm1 : Measurable (fun ω ↦ (Q.value t ω).1) := measurable_fst.comp (Q.measurable_value t)
    have hm0 : Measurable (fun ω ↦ (Q.cycleVal 0 ω 0).1) :=
      measurable_fst.comp ((measurable_pi_apply 0).comp (Q.measurable_cycleVal 0))
    refine ⟨hm1.aemeasurable, hm0.aemeasurable, Measure.ext fun B hB ↦ ?_⟩
    rw [Measure.map_apply hm1 hB, Measure.map_apply hm0 hB]
    let A : Fin (t + 1) → Set β := fun j ↦ if j.1 = t then B else Set.univ
    have hA : ∀ j, MeasurableSet (A j) := fun j ↦ by
      dsimp [A]; split_ifs
      · exact hB
      · exact MeasurableSet.univ
    have hmain := Q.fst_value_measure_iInter_fin hfst_iIndep hfst_ident hfst_indep_len (t + 1) A hA
    have hLHS : (⋂ j : Fin (t + 1), (fun ω ↦ (Q.value j.1 ω).1) ⁻¹' A j) =
        (fun ω ↦ (Q.value t ω).1) ⁻¹' B := by
      ext ω; simp only [Set.mem_iInter, Set.mem_preimage, A]
      refine ⟨fun h ↦ by simpa using h ⟨t, Nat.lt_succ_self t⟩, fun h j ↦ ?_⟩
      split_ifs with hj
      · rwa [hj]
      · exact Set.mem_univ _
    have hRHS : (∏ j : Fin (t + 1), μ ((fun ω ↦ (Q.cycleVal 0 ω 0).1) ⁻¹' A j)) =
        μ ((fun ω ↦ (Q.cycleVal 0 ω 0).1) ⁻¹' B) := by
      rw [Finset.prod_eq_single ⟨t, Nat.lt_succ_self t⟩]
      · simp [A]
      · intro j _ hne
        have hj : j.1 ≠ t := fun h ↦ hne (Fin.ext h)
        simp [A, hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [← hLHS, hmain, hRHS]
  refine ⟨fun n ↦ ?_, hident⟩
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S B hB
  let A : Fin n → Set β := fun j ↦ if j ∈ S then B j else Set.univ
  have hA : ∀ j, MeasurableSet (A j) := fun j ↦ by
    dsimp [A]; split_ifs with hj
    · exact hB j hj
    · exact MeasurableSet.univ
  have hmain := Q.fst_value_measure_iInter_fin hfst_iIndep hfst_ident hfst_indep_len n A hA
  have hLHS : (⋂ j ∈ S, (fun ω ↦ (Q.value j.1 ω).1) ⁻¹' B j) =
      ⋂ j : Fin n, (fun ω ↦ (Q.value j.1 ω).1) ⁻¹' A j := by
    ext ω; simp only [Set.mem_iInter, Set.mem_preimage, A]
    refine ⟨fun h j ↦ ?_, fun h j hj ↦ by simpa [hj] using h j⟩
    split_ifs with hj
    · exact h j hj
    · exact Set.mem_univ _
  have hRHS : (∏ j : Fin n, μ ((fun ω ↦ (Q.cycleVal 0 ω 0).1) ⁻¹' A j)) =
      ∏ j ∈ S, μ ((fun ω ↦ (Q.value j.1 ω).1) ⁻¹' B j) := by
    rw [← Finset.prod_subset (Finset.subset_univ S) (fun j _ hj ↦ by simp [A, hj])]
    exact Finset.prod_congr rfl fun j hj ↦ by
      simp only [A, hj, ↓reduceIte]
      exact ((hident j.1).measure_mem_eq (hB j hj)).symm
  rw [hLHS, hmain, hRHS]

/-- Full `ℕ`-indexed i.i.d. property of the unpacked first-coordinate process together with
cycle-level independence from cycle lengths. -/
theorem fst_iid_and_indep_cycleLen [IsProbabilityMeasure μ]
    (Q : DiscreteRegenerativeProcess Ω μ (β × α) T)
    (hfst_iIndep : iIndepFun (fun s ω ↦ (Q.cycleVal 0 ω s).1) μ)
    (hfst_ident : ∀ s, IdentDistrib (fun ω ↦ (Q.cycleVal 0 ω s).1)
      (fun ω ↦ (Q.cycleVal 0 ω 0).1) μ μ)
    (hfst_indep_len : IndepFun (Q.cycleLen 0) (fun ω s ↦ (Q.cycleVal 0 ω s).1) μ) :
    iIndepFun (fun t : ℕ ↦ fun ω ↦ (Q.value t ω).1) μ ∧
      (∀ t : ℕ, IdentDistrib (fun ω ↦ (Q.value t ω).1)
        (fun ω ↦ (Q.cycleVal 0 ω 0).1) μ μ) ∧
      (∀ k s, IndepFun (Q.cycleLen k) (fun ω ↦ (Q.cycleVal k ω s).1) μ) := by
  obtain ⟨hfin, hident⟩ := Q.fst_value_iIndepFun_fin hfst_iIndep hfst_ident hfst_indep_len
  obtain ⟨hcyc, _⟩ := Q.fst_cycle_indep hfst_ident hfst_indep_len
  refine ⟨?_, hident, hcyc⟩
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S B hB
  let n : ℕ := S.sup id + 1
  have hlt : ∀ t ∈ S, t < n := fun t ht ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) ht)
  let S' : Finset (Fin n) := S.attach.image fun x ↦ ⟨x.1, hlt x.1 x.2⟩
  have hfin_eq := (hfin n).measure_inter_preimage_eq_mul S' (sets := fun j ↦ B j.1)
    fun j hj ↦ by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hj
      exact hB x.1 x.2
  have hLHS : (⋂ t ∈ S, (fun ω ↦ (Q.value t ω).1) ⁻¹' B t) =
      ⋂ j ∈ S', (fun ω ↦ (Q.value j.1 ω).1) ⁻¹' B j.1 := by
    ext ω; simp only [Set.mem_iInter, Set.mem_preimage, S', Finset.mem_image, Finset.mem_attach,
      true_and, Subtype.exists]
    exact ⟨fun h j ⟨t, ht, hjt⟩ ↦ hjt ▸ h t ht, fun h t ht ↦ h ⟨t, hlt t ht⟩ ⟨t, ht, rfl⟩⟩
  have hRHS : (∏ j ∈ S', μ ((fun ω ↦ (Q.value j.1 ω).1) ⁻¹' B j.1)) =
      ∏ t ∈ S, μ ((fun ω ↦ (Q.value t ω).1) ⁻¹' B t) := by
    rw [Finset.prod_image (fun x _ y _ h ↦ Subtype.ext (congrArg Fin.val h))]
    exact Finset.prod_attach S fun t ↦ μ ((fun ω ↦ (Q.value t ω).1) ⁻¹' B t)
  rw [hLHS, hfin_eq, hRHS]

end FirstCoordinateIID

end DiscreteRegenerativeProcess

/-- Non-vacuity witness: existence of a nontrivial 2-step `DiscreteRegenerativeProcess` with
`T = 2` and random cycle lengths `τ_k ∈ {1, 2}` occurring with equal probability `1 / 2`. -/
theorem exists_nontrivial_discreteRegenerativeProcess :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (P : DiscreteRegenerativeProcess Ω μ ℝ 2),
      μ.real {ω | P.cycleLen 0 ω = 1} = 1 / 2 ∧
      μ.real {ω | P.cycleLen 0 ω = 2} = 1 / 2 ∧
      (∀ k ω, P.cycleLen k ω = 1 ∨ P.cycleLen k ω = 2) := by
  let Q : Measure Bool :=
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
  let μ : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ ↦ Q
  let φ : Bool → ℕ × (ℕ → ℝ) := fun b ↦
    (if b then 2 else 1, fun s ↦ if b then (if s = 0 then 1 else -1) else 0)
  have hφ_meas : Measurable φ :=
    (measurable_of_countable _).prodMk (measurable_pi_iff.mpr fun _ ↦ measurable_of_countable _)
  let P : DiscreteRegenerativeProcess (ℕ → Bool) μ ℝ 2 :=
    { cycleLen := fun k ω ↦ (φ (ω k)).1
      cycleVal := fun k ω ↦ (φ (ω k)).2
      cycleLen_pos := fun k ω ↦ by dsimp [φ]; split_ifs <;> decide
      cycleLen_le := fun k ω ↦ by dsimp [φ]; split_ifs <;> decide
      measurable_cycleLen := fun k ↦ measurable_fst.comp (hφ_meas.comp (measurable_pi_apply k))
      measurable_cycleVal := fun k ↦ measurable_snd.comp (hφ_meas.comp (measurable_pi_apply k))
      iIndepFun_cycle := ((iIndepFun_eval_infinitePi (fun _ : ℕ ↦ Q)).comp
        (fun _ b ↦ φ b) fun _ ↦ hφ_meas)
      identDistrib_cycle := fun k ↦ (Q.identDistrib_eval_infinitePi k 0).comp hφ_meas }
  have heval0 : μ.map (fun ω : ℕ → Bool ↦ ω 0) = Q :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) 0).map_eq
  refine ⟨ℕ → Bool, inferInstance, μ, inferInstance, P, ?_, ?_, fun k ω ↦ by
    dsimp [P, φ]; split_ifs <;> simp⟩
  · have heq : {ω : ℕ → Bool | P.cycleLen 0 ω = 1} = (fun ω ↦ ω 0) ⁻¹' {false} := by
      ext ω; simp [P, φ]
    rw [heq, Measure.real, ← Measure.map_apply (measurable_pi_apply 0)
      (measurableSet_singleton false), heval0]
    exact (ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_mem
      (p := ⟨1 / 2, by norm_num, by norm_num⟩) (measurableSet_singleton false)
      (by decide : (true : Bool) ∉ ({false} : Set Bool)) rfl).trans (by norm_num)
  · have heq : {ω : ℕ → Bool | P.cycleLen 0 ω = 2} = (fun ω ↦ ω 0) ⁻¹' {true} := by
      ext ω; simp [P, φ]
    rw [heq, Measure.real, ← Measure.map_apply (measurable_pi_apply 0)
      (measurableSet_singleton true), heval0]
    exact (ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem
      (p := ⟨1 / 2, by norm_num, by norm_num⟩) (measurableSet_singleton true) rfl
      (by decide : (false : Bool) ∉ ({true} : Set Bool))).trans (by norm_num)

end Papers.arxiv_2209_08657

end
end
