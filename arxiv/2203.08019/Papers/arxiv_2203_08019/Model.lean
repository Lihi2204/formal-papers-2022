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

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import PaperLib.Probability.Queueing.MehlerKernel

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Problem Formulation and Discrete-Time STA-HMDP Model (`arXiv:2203.08019v1`)

This module formalizes the continuous-time problem specification,
single-acceptance discretization assumption, and Stochastic Task
Admission Hybrid Factored MDP (STA-HMDP) model for multiclass admission control with time-varying
Poisson arrivals, exponential service times, and continuous task prices.

## Main declarations

* `Papers.arxiv_2203_08019.AdmissionAction`: binary admission action space (`accept`, `reject`).
* `Papers.arxiv_2203_08019.ServerAllocation`: busy-server allocation vector $\mathbf{n} \in
  \mathbf{N}$ with $\sum_k n_k \le N_{serv}$, partial order, and acceptance update
  `acceptAllocation`.
* `Papers.arxiv_2203_08019.finProb`: remaining-horizon completion probability
  $\Pr(\mathtt{fin}(k) \mid t) = 1 - e^{-(t_H - t)\mu_k}$ bridged to `cdf (expMeasure (mu k))`.
* `Papers.arxiv_2203_08019.staReward`, `Papers.arxiv_2203_08019.arrivalOptionPMF`,
  `Papers.arxiv_2203_08019.serverFinProb`, `Papers.arxiv_2203_08019.departurePMF`,
  `Papers.arxiv_2203_08019.sum_departurePMF_antitone_le`,
  `priceMeasure`: immediate acceptance reward, inhomogeneous arrival probabilities, binomial
  server departure
  kernel, stochastic monotonicity, and
  `Option κ`-extended price measures (see `Papers.arxiv_2203_08019.Bellman` for the hybrid
  Bellman recursion and `syntheticSmall_valid` non-vacuity witness).

## Source correspondence

*  (`tex/problem_description.tex:2-6`): multiclass server count,
  service rates, and continuous price measures.
*  (`tex/methods_formulation.tex:4-7, 23, 37`), ,
  , ,
  (`tex/methods_formulation.tex:38-99`): STA-HMDP actions, rewards, and transitions.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2203_08019

/-! ### Actions, server allocations, and discrete/continuous state coordinates -/

/-- Action space $A = \{\mathtt{acc}, \mathtt{rej}\}$ for the task admission control problem. -/
inductive AdmissionAction : Type
  | reject
  | accept
  deriving DecidableEq, Repr

namespace AdmissionAction

/-- Finite-type instance on `AdmissionAction`. -/
instance instFintype : Fintype AdmissionAction where
  elems := {.reject, .accept}
  complete a := by cases a <;> simp

/-- Nonempty instance on `AdmissionAction`. -/
instance instNonempty : Nonempty AdmissionAction := ⟨.reject⟩

/-- Exhaustive finset of all admission actions. -/
@[simp, grind =]
theorem univ_eq : (Finset.univ : Finset AdmissionAction) = {.reject, .accept} := rfl

end AdmissionAction

/-- Busy-server allocation vector $\mathbf{n} = (n_k)_{k \in K} \in \mathbf{N}$ satisfying the
capacity constraint $\sum_{k \in K} n_k \le N_{serv}$. -/
@[ext]
structure ServerAllocation (κ : Type*) [Fintype κ] (Nserv : ℕ) where
  /-- Number of servers currently processing tasks of class `k`. -/
  counts : κ → ℕ
  /-- Total occupied servers never exceed `Nserv`. -/
  sum_le : ∑ k : κ, counts k ≤ Nserv

namespace ServerAllocation

variable {κ : Type*} [Fintype κ] {Nserv : ℕ}

/-- Decidable equality on `ServerAllocation`, inherited from `counts`. -/
instance instDecidableEq : DecidableEq (ServerAllocation κ Nserv) :=
  fun n₁ n₂ ↦
    if h : ∀ k, n₁.counts k = n₂.counts k then
      isTrue (ServerAllocation.ext (funext h))
    else isFalse fun heq ↦ h (fun k ↦ congrArg (fun x ↦ x.counts k) heq)

/-- Zero busy-server allocation (`n k = 0` for all classes `k`). -/
instance instZero : Zero (ServerAllocation κ Nserv) where
  zero := ⟨0, by simp⟩

@[simp, grind =]
theorem zero_counts (k : κ) : (0 : ServerAllocation κ Nserv).counts k = 0 := by rfl

/-- Nonemptiness of `ServerAllocation κ Nserv` (inhabited by `0`). -/
instance instNonempty : Nonempty (ServerAllocation κ Nserv) := ⟨0⟩

/-- Coordinatewise partial order on busy-server allocations (`n₁ ≤ n₂ ↔ ∀ k, n₁ k ≤ n₂ k`). -/
instance instPartialOrder : PartialOrder (ServerAllocation κ Nserv) where
  le n₁ n₂ := ∀ k, n₁.counts k ≤ n₂.counts k
  le_refl _ _ := le_rfl
  le_trans _ _ _ h12 h23 k := le_trans (h12 k) (h23 k)
  le_antisymm _ _ h12 h21 := ServerAllocation.ext (funext fun k ↦ le_antisymm (h12 k) (h21 k))

theorem le_def {n₁ n₂ : ServerAllocation κ Nserv} :
    n₁ ≤ n₂ ↔ ∀ k, n₁.counts k ≤ n₂.counts k := by rfl

/-- Total number of busy servers $\sum_{k \in K} n_k$ in allocation `n`. -/
def totalBusy (n : ServerAllocation κ Nserv) : ℕ := ∑ k : κ, n.counts k

theorem totalBusy_def (n : ServerAllocation κ Nserv) :
    totalBusy n = ∑ k : κ, n.counts k := by rfl

theorem totalBusy_le (n : ServerAllocation κ Nserv) : totalBusy n ≤ Nserv := n.sum_le

theorem totalBusy_mono {n₁ n₂ : ServerAllocation κ Nserv} (h : n₁ ≤ n₂) :
    totalBusy n₁ ≤ totalBusy n₂ :=
  Finset.sum_le_sum fun k _ ↦ h k

@[simp, grind =]
theorem totalBusy_zero : totalBusy (0 : ServerAllocation κ Nserv) = 0 := by
  simp [totalBusy_def]

/-- Finiteness of `ServerAllocation κ Nserv`, realized as an embedding into `κ → Fin (Nserv + 1)`.
-/
instance instFintype [DecidableEq κ] : Fintype (ServerAllocation κ Nserv) := by
  let f : ServerAllocation κ Nserv → (κ → Fin (Nserv + 1)) := fun n k ↦
    ⟨n.counts k, Nat.lt_succ_of_le ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ k)).trans n.sum_le)⟩
  have hf : Function.Injective f := by
    intro n₁ n₂ heq
    ext k
    exact congrArg Fin.val (congrFun heq k)
  let s : Finset (κ → Fin (Nserv + 1)) :=
    Finset.univ.filter fun g ↦ ∑ k : κ, (g k).1 ≤ Nserv
  refine Fintype.ofEquiv s
    { toFun := fun ⟨g, hg⟩ ↦ ⟨fun k ↦ (g k).1, (Finset.mem_filter.mp hg).2⟩
      invFun := fun n ↦
        ⟨f n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [f] using n.sum_le⟩⟩
      left_inv := fun ⟨g, hg⟩ ↦ by ext k; rfl
      right_inv := fun n ↦ by ext k; rfl }

/-- Updated busy-server allocation $\mathbf{n}^{\mathtt{acc}}_{(\mathbf{n}, k)}$ after accepting
a task of class `k`, leaving `n` unchanged if all servers are busy. -/
def acceptAllocation [DecidableEq κ] (n : ServerAllocation κ Nserv) (k : κ) :
    ServerAllocation κ Nserv :=
  if h : totalBusy n < Nserv then
    ⟨fun j ↦ if j = k then n.counts j + 1 else n.counts j, by
      have hsum : ∑ j : κ, (if j = k then n.counts j + 1 else n.counts j) =
          (∑ j : κ, n.counts j) + 1 := by
        rw [Finset.sum_ite, Finset.filter_eq' _ k]
        simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_singleton]
        have hsplit := (Finset.add_sum_erase Finset.univ n.counts (Finset.mem_univ k)).symm
        have herase : Finset.univ.filter (fun j : κ ↦ j ≠ k) = Finset.univ.erase k := by
          ext j; simp [ne_comm]
        rw [herase]
        omega
      rw [hsum]
      exact h⟩
  else n

/-- Evaluation of `acceptAllocation` when at least one server is free (`totalBusy n < Nserv`). -/
@[simp, grind =]
theorem acceptAllocation_counts_of_lt [DecidableEq κ] {n : ServerAllocation κ Nserv}
    (hn : totalBusy n < Nserv) (k j : κ) :
    (acceptAllocation n k).counts j = if j = k then n.counts j + 1 else n.counts j := by
  simp [acceptAllocation, hn]

/-- When `totalBusy n = Nserv`, `acceptAllocation` is the identity. -/
theorem acceptAllocation_of_not_lt [DecidableEq κ] {n : ServerAllocation κ Nserv}
    (hn : ¬ totalBusy n < Nserv) (k : κ) :
    acceptAllocation n k = n := by
  simp [acceptAllocation, hn]

/-- Accepting a task when a server is free increases occupancy coordinatewise
(`n ≤ acceptAllocation n k`). -/
theorem le_acceptAllocation [DecidableEq κ] (n : ServerAllocation κ Nserv) (k : κ) :
    n ≤ acceptAllocation n k := by
  by_cases hn : totalBusy n < Nserv
  · intro j
    rw [acceptAllocation_counts_of_lt hn]
    split_ifs <;> omega
  · rw [acceptAllocation_of_not_lt hn]

/-- `acceptAllocation` is monotone on non-full allocations (`totalBusy n₂ < Nserv`). -/
theorem acceptAllocation_mono [DecidableEq κ] {n₁ n₂ : ServerAllocation κ Nserv}
    (h12 : n₁ ≤ n₂) (hn₂ : totalBusy n₂ < Nserv) (k : κ) :
    acceptAllocation n₁ k ≤ acceptAllocation n₂ k := by
  have hn₁ : totalBusy n₁ < Nserv := (totalBusy_mono h12).trans_lt hn₂
  intro j
  rw [acceptAllocation_counts_of_lt hn₁, acceptAllocation_counts_of_lt hn₂]
  split_ifs <;> have hj := h12 j <;> omega

/-- When `totalBusy n < Nserv`, `acceptAllocation n k` increases `totalBusy` by `1`. -/
theorem totalBusy_acceptAllocation_of_lt [DecidableEq κ] {n : ServerAllocation κ Nserv}
    (hn : totalBusy n < Nserv) (k : κ) :
    totalBusy (acceptAllocation n k) = totalBusy n + 1 := by
  simp only [totalBusy_def, acceptAllocation_counts_of_lt hn]
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ if j = k then n.counts j + 1 else n.counts j)
      (Finset.mem_univ k),
    ← Finset.add_sum_erase Finset.univ n.counts (Finset.mem_univ k)]
  simp only [↓reduceIte]
  have hrest : ∑ j ∈ Finset.univ.erase k, (if j = k then n.counts j + 1 else n.counts j) =
      ∑ j ∈ Finset.univ.erase k, n.counts j :=
    Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
  rw [hrest]
  omega

end ServerAllocation

/-- Admissible action finset at `(n, kPlus)`: `accept` is allowed iff `kPlus.isSome` and at least
one server is free (`totalBusy n < Nserv`); `reject` is always allowed
(`tex/methods_formulation.tex:37`). -/
def staFeasibleActions {κ : Type*} [Fintype κ] {Nserv : ℕ}
    (n : ServerAllocation κ Nserv) (kPlus : Option κ) : Finset AdmissionAction :=
  if kPlus.isSome ∧ ServerAllocation.totalBusy n < Nserv then {.reject, .accept} else {.reject}

theorem staFeasibleActions_nonempty {κ : Type*} [Fintype κ] {Nserv : ℕ}
    (n : ServerAllocation κ Nserv) (kPlus : Option κ) :
    (staFeasibleActions n kPlus).Nonempty := by
  unfold staFeasibleActions
  split_ifs <;> simp

@[simp]
theorem reject_mem_staFeasibleActions {κ : Type*} [Fintype κ] {Nserv : ℕ}
    (n : ServerAllocation κ Nserv) (kPlus : Option κ) :
    AdmissionAction.reject ∈ staFeasibleActions n kPlus := by
  unfold staFeasibleActions
  split_ifs <;> simp

@[simp, grind =]
theorem accept_mem_staFeasibleActions_iff {κ : Type*} [Fintype κ] {Nserv : ℕ}
    (n : ServerAllocation κ Nserv) (kPlus : Option κ) :
    AdmissionAction.accept ∈ staFeasibleActions n kPlus ↔
      kPlus.isSome ∧ ServerAllocation.totalBusy n < Nserv := by
  unfold staFeasibleActions
  split_ifs with h <;> simp [h]

/-! ### Completion probability, reward function, and transition probabilities -/

section TransitionsAndRewards

variable {κ : Type*}

/-- Probability $\Pr(\mathtt{fin}(k) \mid t) = 1 - e^{-(t_H - t)\mu_k}$ that a class-`k` task
accepted at time `t` finishes before the horizon `tH`. -/
def finProb (mu : κ → ℝ) (tH : ℝ) (k : κ) (t : ℝ) : ℝ :=
  1 - Real.exp (-(tH - t) * mu k)

theorem finProb_def (mu : κ → ℝ) (tH : ℝ) (k : κ) (t : ℝ) :
    finProb mu tH k t = 1 - Real.exp (-(tH - t) * mu k) := by rfl

@[simp, grind =]
theorem finProb_terminal (mu : κ → ℝ) (tH : ℝ) (k : κ) : finProb mu tH k tH = 0 := by
  simp [finProb_def]

theorem finProb_nonneg {mu : κ → ℝ} (hmu : ∀ j, 0 ≤ mu j) {tH t : ℝ} (ht : t ≤ tH) (k : κ) :
    0 ≤ finProb mu tH k t := by
  rw [finProb_def, sub_nonneg, Real.exp_le_one_iff]
  have h1 : 0 ≤ tH - t := sub_nonneg.mpr ht
  have h2 := hmu k
  nlinarith

theorem finProb_pos {mu : κ → ℝ} (hmu : ∀ j, 0 < mu j) {tH t : ℝ} (ht : t < tH) (k : κ) :
    0 < finProb mu tH k t := by
  rw [finProb_def, sub_pos, Real.exp_lt_one_iff]
  have h1 : 0 < tH - t := sub_pos.mpr ht
  have h2 := hmu k
  nlinarith

theorem finProb_le_one (mu : κ → ℝ) (tH : ℝ) (k : κ) (t : ℝ) : finProb mu tH k t ≤ 1 := by
  rw [finProb_def]
  linarith [Real.exp_pos (-(tH - t) * mu k)]

theorem finProb_lt_one (mu : κ → ℝ) (tH : ℝ) (k : κ) (t : ℝ) : finProb mu tH k t < 1 := by
  rw [finProb_def]
  linarith [Real.exp_pos (-(tH - t) * mu k)]

/-- Bridge identifying `finProb mu tH k t` (for `t ≤ tH`, `0 < mu k`) with the exponential CDF
`cdf (expMeasure (mu k)) (tH - t)` of a task's processing time before the horizon. -/
theorem finProb_eq_cdf_expMeasure {mu : κ → ℝ} (hmu : ∀ j, 0 < mu j) {tH t : ℝ}
    (ht : t ≤ tH) (k : κ) :
    finProb mu tH k t = cdf (expMeasure (mu k)) (tH - t) := by
  rw [finProb_def, cdf_expMeasure_eq (hmu k)]
  split_ifs with hs
  · ring_nf
  · exact absurd (sub_nonneg.mpr ht) hs

/-- Expected reward $R(\mathbf{x}, a, t)$ in the STA-HMDP: `0` for
`reject`, `p * finProb mu tH k t` when `accept` is executed with `kPlus = some k` and a free
server. -/
def staReward [Fintype κ] {Nserv : ℕ} (mu : κ → ℝ) (tH : ℝ) (n : ServerAllocation κ Nserv)
    (kPlus : Option κ) (p : ℝ) (a : AdmissionAction) (t : ℝ) : ℝ :=
  match a with
  | .reject => 0
  | .accept =>
    match kPlus with
    | none => 0
    | some k => if ServerAllocation.totalBusy n < Nserv then p * finProb mu tH k t else 0

@[simp, grind =]
theorem staReward_reject [Fintype κ] {Nserv : ℕ} (mu : κ → ℝ) (tH : ℝ)
    (n : ServerAllocation κ Nserv) (kPlus : Option κ) (p t : ℝ) :
    staReward mu tH n kPlus p .reject t = 0 := by rfl

@[simp, grind =]
theorem staReward_accept_none [Fintype κ] {Nserv : ℕ} (mu : κ → ℝ) (tH : ℝ)
    (n : ServerAllocation κ Nserv) (p t : ℝ) :
    staReward mu tH n none p .accept t = 0 := by rfl

@[simp, grind =]
theorem staReward_accept_some [Fintype κ] {Nserv : ℕ} (mu : κ → ℝ) (tH : ℝ)
    {n : ServerAllocation κ Nserv} (hn : ServerAllocation.totalBusy n < Nserv) (k : κ)
    (p t : ℝ) :
    staReward mu tH n (some k) p .accept t = p * finProb mu tH k t := by
  simp [staReward, hn]

theorem staReward_def [Fintype κ] {Nserv : ℕ} (mu : κ → ℝ) (tH : ℝ)
    (n : ServerAllocation κ Nserv) (kPlus : Option κ) (p : ℝ) (a : AdmissionAction)
    (t : ℝ) :
    staReward mu tH n kPlus p a t =
      match a with
      | .reject => 0
      | .accept =>
        match kPlus with
        | none => 0
        | some k =>
          if ServerAllocation.totalBusy n < Nserv then p * finProb mu tH k t else 0 := by
  rfl

@[simp, grind =]
theorem staReward_accept_some_of_not_lt [Fintype κ] {Nserv : ℕ} (mu : κ → ℝ) (tH : ℝ)
    {n : ServerAllocation κ Nserv} (hn : ¬ ServerAllocation.totalBusy n < Nserv) (k : κ)
    (p t : ℝ) :
    staReward mu tH n (some k) p .accept t = 0 := by
  simp [staReward, hn]

/-- Discretized decision epoch time $t_i = i \cdot (t_H / H)$ for `i : ℕ`. -/
def epochTime (tH : ℝ) (H i : ℕ) : ℝ := (i : ℝ) * (tH / (H : ℝ))

theorem epochTime_def (tH : ℝ) (H i : ℕ) :
    epochTime tH H i = (i : ℝ) * (tH / (H : ℝ)) := by rfl

theorem epochTime_zero (tH : ℝ) (H : ℕ) : epochTime tH H 0 = 0 := by
  simp [epochTime]

theorem epochTime_horizon {tH : ℝ} {H : ℕ} (hH : 0 < H) : epochTime tH H H = tH := by
  rw [epochTime, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hH.ne')]

theorem epochTime_le_horizon {tH : ℝ} (htH : 0 ≤ tH) {H : ℕ} (hH : 0 < H) {i : ℕ}
    (hi : i ≤ H) : epochTime tH H i ≤ tH := by
  rw [epochTime, mul_div_assoc', div_le_iff₀ (Nat.cast_pos.mpr hH), mul_comm tH (H : ℝ)]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) htH

theorem epochTime_lt_horizon {tH : ℝ} (htH : 0 < tH) {H : ℕ} {i : ℕ} (hi : i < H) :
    epochTime tH H i < tH := by
  have hH : 0 < H := Nat.zero_lt_of_lt hi
  rw [epochTime, mul_div_assoc', div_lt_iff₀ (Nat.cast_pos.mpr hH), mul_comm tH (H : ℝ)]
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hi) htH

theorem epochTime_nonneg {tH : ℝ} (htH : 0 ≤ tH) (H i : ℕ) : 0 ≤ epochTime tH H i := by
  rw [epochTime]
  positivity

/-- Probability $\Pr(k^+ = \bot \mid t_i) = \exp(-\Delta t \sum_k \Lambda_k(t_i))$ of zero
arrivals in an interval of length `Δt` (`tex/methods_formulation.tex:60`). -/
def noArrivalProb [Fintype κ] (lam : κ → ℝ → ℝ) (Δt t : ℝ) : ℝ :=
  Real.exp (-Δt * ∑ k : κ, lam k t)

theorem noArrivalProb_def [Fintype κ] (lam : κ → ℝ → ℝ) (Δt t : ℝ) :
    noArrivalProb lam Δt t = Real.exp (-Δt * ∑ k : κ, lam k t) := by rfl

/-- Probability $\Pr(k^+ = k' \mid t_i)$ that a single selected arriving task at epoch `t` has
class `k'` (`tex/methods_formulation.tex:65-66`), returning `0` cleanly if total arrival rate is
`0`. -/
def arrivalClassProb [Fintype κ] (lam : κ → ℝ → ℝ) (Δt t : ℝ) (k' : κ) : ℝ :=
  if (∑ k : κ, lam k t) = 0 then 0
  else (lam k' t / ∑ k : κ, lam k t) * (1 - noArrivalProb lam Δt t)

theorem arrivalClassProb_def [Fintype κ] (lam : κ → ℝ → ℝ) (Δt t : ℝ) (k' : κ) :
    arrivalClassProb lam Δt t k' =
      if (∑ k : κ, lam k t) = 0 then 0
      else (lam k' t / ∑ k : κ, lam k t) * (1 - noArrivalProb lam Δt t) := by rfl

theorem noArrivalProb_nonneg [Fintype κ] (lam : κ → ℝ → ℝ) (Δt t : ℝ) :
    0 ≤ noArrivalProb lam Δt t := (Real.exp_pos _).le

theorem noArrivalProb_le_one [Fintype κ] (lam : κ → ℝ → ℝ)
    (hlam : ∀ k s, 0 ≤ lam k s) {Δt : ℝ} (hΔt : 0 ≤ Δt) (t : ℝ) :
    noArrivalProb lam Δt t ≤ 1 := by
  rw [noArrivalProb, Real.exp_le_one_iff]
  have hsum : 0 ≤ ∑ k : κ, lam k t := Finset.sum_nonneg fun k _ ↦ hlam k t
  nlinarith

theorem arrivalClassProb_nonneg [Fintype κ] (lam : κ → ℝ → ℝ)
    (hlam : ∀ k s, 0 ≤ lam k s) {Δt : ℝ} (hΔt : 0 ≤ Δt) (t : ℝ) (k' : κ) :
    0 ≤ arrivalClassProb lam Δt t k' := by
  unfold arrivalClassProb
  split_ifs
  · exact le_rfl
  · refine mul_nonneg (div_nonneg (hlam k' t) (Finset.sum_nonneg fun k _ ↦ hlam k t)) ?_
    exact sub_nonneg.mpr (noArrivalProb_le_one lam hlam hΔt t)

theorem noArrivalProb_add_sum_arrivalClassProb [Fintype κ] (lam : κ → ℝ → ℝ)
    (Δt t : ℝ) :
    noArrivalProb lam Δt t + ∑ k' : κ, arrivalClassProb lam Δt t k' = 1 := by
  unfold arrivalClassProb
  by_cases h0 : (∑ k : κ, lam k t) = 0
  · simp [noArrivalProb, h0]
  · simp only [h0, ↓reduceIte, ← Finset.sum_mul, ← Finset.sum_div, div_self h0, one_mul]
    ring

/-- Distribution on `Option κ` over arriving task class (`none` = no arrival, `some k'` = class
`k'`) for an epoch of duration `Δt` at time `t`. -/
def arrivalOptionPMF [Fintype κ] (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) (t : ℝ) : PMF (Option κ) :=
  PMF.ofFintype
    (fun o ↦ match o with
      | none => ENNReal.ofReal (noArrivalProb lam Δt t)
      | some k' => ENNReal.ofReal (arrivalClassProb lam Δt t k'))
    (by
      rw [Fintype.sum_option]
      have hnone : 0 ≤ noArrivalProb lam Δt t := noArrivalProb_nonneg lam Δt t
      have hsome : ∀ k', 0 ≤ arrivalClassProb lam Δt t k' := fun k' ↦
        arrivalClassProb_nonneg lam hlam hΔt t k'
      rw [← ENNReal.ofReal_sum_of_nonneg (fun k' _ ↦ hsome k'),
        ← ENNReal.ofReal_add hnone (Finset.sum_nonneg fun k' _ ↦ hsome k'),
        noArrivalProb_add_sum_arrivalClassProb, ENNReal.ofReal_one])

@[simp, grind =]
theorem arrivalOptionPMF_none_toReal [Fintype κ] (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) (t : ℝ) :
    (arrivalOptionPMF lam hlam hΔt t none).toReal = noArrivalProb lam Δt t := by
  simp [arrivalOptionPMF, noArrivalProb_nonneg]

@[simp, grind =]
theorem arrivalOptionPMF_some_toReal [Fintype κ] (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) (t : ℝ) (k' : κ) :
    (arrivalOptionPMF lam hlam hΔt t (some k')).toReal = arrivalClassProb lam Δt t k' := by
  simp [arrivalOptionPMF, arrivalClassProb_nonneg lam hlam hΔt t k']

/-- Single-class binomial departure transition probability:
$\binom{n_k}{n_k - n'_k}(1 - e^{-\mu_k \Delta t})^{n_k - n'_k} e^{-\mu_k n'_k \Delta t}$ when
$n'_k \le n_k$, and `0` otherwise. -/
def serverFinProb (mu : κ → ℝ) (Δt : ℝ) (k : κ) (nk nk' : ℕ) : ℝ :=
  if nk' ≤ nk then
    (nk.choose (nk - nk') : ℝ) *
      (1 - Real.exp (-mu k * Δt)) ^ (nk - nk') *
      Real.exp (-mu k * (nk' : ℝ) * Δt)
  else 0

theorem serverFinProb_def (mu : κ → ℝ) (Δt : ℝ) (k : κ) (nk nk' : ℕ) :
    serverFinProb mu Δt k nk nk' =
      if nk' ≤ nk then
        (nk.choose (nk - nk') : ℝ) *
          (1 - Real.exp (-mu k * Δt)) ^ (nk - nk') *
          Real.exp (-mu k * (nk' : ℝ) * Δt)
      else 0 := by rfl

/-- Exact identification of `serverFinProb` with `mmInfBinomialPMF` from
`PaperLib.Probability.Queueing.MehlerKernel` at survival probability `exp (-mu k * Δt)`. -/
theorem serverFinProb_eq_mmInfBinomialPMF (mu : κ → ℝ) (Δt : ℝ) (k : κ) (nk nk' : ℕ) :
    serverFinProb mu Δt k nk nk' =
      mmInfBinomialPMF nk (Real.exp (-mu k * Δt)) nk' := by
  rw [serverFinProb_def, mmInfBinomialPMF_def]
  split_ifs with h
  · rw [Nat.choose_symm h, ← Real.exp_nat_mul]
    have hexp : (nk' : ℝ) * (-mu k * Δt) = -mu k * (nk' : ℝ) * Δt := by ring
    rw [hexp]
    ring
  · rfl

/-- Bridge identifying `serverFinProb` with Mathlib's `ProbabilityTheory.binomial` measure. -/
theorem serverFinProb_eq_binomial_real {mu : κ → ℝ} (hmu : ∀ j, 0 ≤ mu j) {Δt : ℝ}
    (hΔt : 0 ≤ Δt) (k : κ) (nk nk' : ℕ) :
    serverFinProb mu Δt k nk nk' =
      (binomial nk ⟨Real.exp (-mu k * Δt),
        (Real.exp_pos _).le,
        Real.exp_le_one_iff.mpr (by have := hmu k; nlinarith)⟩).real {nk'} := by
  rw [serverFinProb_eq_mmInfBinomialPMF, ← mmInfBinomialPMF_coe_unitInterval]

theorem serverFinProb_nonneg {mu : κ → ℝ} (hmu : ∀ j, 0 ≤ mu j) {Δt : ℝ} (hΔt : 0 ≤ Δt)
    (k : κ) (nk nk' : ℕ) :
    0 ≤ serverFinProb mu Δt k nk nk' := by
  rw [serverFinProb_eq_mmInfBinomialPMF]
  refine mmInfBinomialPMF_nonneg (Real.exp_pos _).le ?_ nk'
  rw [Real.exp_le_one_iff]
  have := hmu k
  nlinarith

theorem sum_serverFinProb (mu : κ → ℝ) (Δt : ℝ) (k : κ) (nk : ℕ) :
    ∑ nk' ∈ Finset.range (nk + 1), serverFinProb mu Δt k nk nk' = 1 := by
  simp_rw [serverFinProb_eq_mmInfBinomialPMF]
  exact sum_range_succ_mmInfBinomialPMF nk _

private lemma prod_serverFinProb_eq_zero_of_not_le [Fintype κ] (mu : κ → ℝ) (Δt : ℝ)
    {Nserv : ℕ} {n n' : ServerAllocation κ Nserv} (h : ¬ n' ≤ n) :
    ∏ k : κ, serverFinProb mu Δt k (n.counts k) (n'.counts k) = 0 := by
  rw [ServerAllocation.le_def] at h
  push Not at h
  obtain ⟨k, hk⟩ := h
  refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
  rw [serverFinProb_def]
  split_ifs with hle
  · omega
  · rfl

private lemma sum_prod_serverFinProb_eq_one [Fintype κ] [DecidableEq κ] (mu : κ → ℝ) (Δt : ℝ)
    {Nserv : ℕ} (n : ServerAllocation κ Nserv) :
    ∑ n' : ServerAllocation κ Nserv,
      ∏ k : κ, serverFinProb mu Δt k (n.counts k) (n'.counts k) = 1 := by
  classical
  let S : Finset (κ → ℕ) := Fintype.piFinset fun k ↦ Finset.range (n.counts k + 1)
  let T : Finset (ServerAllocation κ Nserv) := Finset.univ.filter fun n' ↦ n' ≤ n
  have hsub : ∑ n' : ServerAllocation κ Nserv,
      ∏ k : κ, serverFinProb mu Δt k (n.counts k) (n'.counts k) =
      ∑ n' ∈ T, ∏ k : κ, serverFinProb mu Δt k (n.counts k) (n'.counts k) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ T) fun n' _ hnT ↦ ?_
    exact prod_serverFinProb_eq_zero_of_not_le mu Δt (by simpa [T] using hnT)
  have heq : ∑ n' ∈ T, ∏ k : κ, serverFinProb mu Δt k (n.counts k) (n'.counts k) =
      ∑ f ∈ S, ∏ k : κ, serverFinProb mu Δt k (n.counts k) (f k) := by
    refine Finset.sum_bij
      (fun n' _ ↦ fun k ↦ n'.counts k)
      (fun n' hn' ↦ Fintype.mem_piFinset.mpr fun k ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le ((Finset.mem_filter.mp hn').2 k)))
      (fun _ _ _ _ h ↦ ServerAllocation.ext h)
      (fun f hf ↦ ?_)
      (fun _ _ ↦ rfl)
    have hle : ∀ k, f k ≤ n.counts k := fun k ↦
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hf k))
    refine ⟨⟨f, (Finset.sum_le_sum fun k _ ↦ hle k).trans n.sum_le⟩, ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
  have hS : ∑ f ∈ S, ∏ k : κ, serverFinProb mu Δt k (n.counts k) (f k) = 1 := by
    rw [← Finset.prod_univ_sum (fun k ↦ Finset.range (n.counts k + 1))
      (fun k x ↦ serverFinProb mu Δt k (n.counts k) x)]
    exact Finset.prod_eq_one fun k _ ↦ sum_serverFinProb mu Δt k (n.counts k)
  rw [hsub, heq, hS]

/-- Joint binomial departure kernel on `ServerAllocation κ Nserv`. -/
def departurePMF [Fintype κ] [DecidableEq κ] (mu : κ → ℝ) (hmu : ∀ j, 0 ≤ mu j)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) {Nserv : ℕ} (n : ServerAllocation κ Nserv) :
    PMF (ServerAllocation κ Nserv) :=
  PMF.ofFintype
    (fun n' ↦ ENNReal.ofReal (∏ k : κ, serverFinProb mu Δt k (n.counts k) (n'.counts k)))
    (by
      have hnn : ∀ n' : ServerAllocation κ Nserv,
          0 ≤ ∏ k : κ, serverFinProb mu Δt k (n.counts k) (n'.counts k) := fun n' ↦
        Finset.prod_nonneg fun k _ ↦ serverFinProb_nonneg hmu hΔt k (n.counts k) (n'.counts k)
      rw [← ENNReal.ofReal_sum_of_nonneg (fun n' _ ↦ hnn n'),
        sum_prod_serverFinProb_eq_one mu Δt n, ENNReal.ofReal_one])

@[simp, grind =]
theorem departurePMF_toReal [Fintype κ] [DecidableEq κ] (mu : κ → ℝ) (hmu : ∀ j, 0 ≤ mu j)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) {Nserv : ℕ} (n n' : ServerAllocation κ Nserv) :
    (departurePMF mu hmu hΔt n n').toReal =
      ∏ k : κ, serverFinProb mu Δt k (n.counts k) (n'.counts k) := by
  have hnn : 0 ≤ ∏ k : κ, serverFinProb mu Δt k (n.counts k) (n'.counts k) :=
    Finset.prod_nonneg fun k _ ↦ serverFinProb_nonneg hmu hΔt k (n.counts k) (n'.counts k)
  simp [departurePMF, hnn]

theorem departurePMF_of_not_le [Fintype κ] [DecidableEq κ] (mu : κ → ℝ) (hmu : ∀ j, 0 ≤ mu j)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) {Nserv : ℕ} {n n' : ServerAllocation κ Nserv} (h : ¬ n' ≤ n) :
    (departurePMF mu hmu hΔt n n').toReal = 0 := by
  rw [departurePMF_toReal, prod_serverFinProb_eq_zero_of_not_le mu Δt h]

private lemma serverFinProb_add (mu : κ → ℝ) (Δt : ℝ) (k : κ) (a b r : ℕ) :
    serverFinProb mu Δt k (a + b) r =
      ∑ u ∈ Finset.range (r + 1), serverFinProb mu Δt k a u * serverFinProb mu Δt k b (r - u) := by
  simp_rw [serverFinProb_eq_mmInfBinomialPMF]
  exact mmInfBinomialPMF_add a b r _

private lemma sum_departurePMF_mul_eq_piFinset [Fintype κ] [DecidableEq κ] (mu : κ → ℝ)
    (hmu : ∀ j, 0 ≤ mu j) {Δt : ℝ} (hΔt : 0 ≤ Δt) {Nserv : ℕ}
    (n : ServerAllocation κ Nserv) (g : ServerAllocation κ Nserv → ℝ) :
    ∑ n' : ServerAllocation κ Nserv, (departurePMF mu hmu hΔt n n').toReal * g n' =
      ∑ u ∈ Fintype.piFinset (fun k ↦ Finset.range (n.counts k + 1)),
        (∏ k : κ, serverFinProb mu Δt k (n.counts k) (u k)) *
          (if hu : ∑ k, u k ≤ Nserv then g ⟨u, hu⟩ else 0) := by
  classical
  let T : Finset (ServerAllocation κ Nserv) := Finset.univ.filter fun n' ↦ n' ≤ n
  have hsub : ∑ n' : ServerAllocation κ Nserv, (departurePMF mu hmu hΔt n n').toReal * g n' =
      ∑ n' ∈ T, (departurePMF mu hmu hΔt n n').toReal * g n' := by
    symm
    refine Finset.sum_subset (Finset.subset_univ T) fun n' _ hnT ↦ ?_
    rw [departurePMF_of_not_le mu hmu hΔt (by simpa [T] using hnT), zero_mul]
  rw [hsub]
  refine Finset.sum_bij (fun n' _ ↦ n'.counts)
    (fun n' hn' ↦ Fintype.mem_piFinset.mpr fun k ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((Finset.mem_filter.mp hn').2 k)))
    (fun _ _ _ _ h ↦ ServerAllocation.ext h)
    (fun u hu ↦ ?_)
    (fun n' _ ↦ by
      rw [departurePMF_toReal]
      simp only [n'.sum_le, ↓reduceDIte])
  have hle : ∀ k, u k ≤ n.counts k := fun k ↦
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hu k))
  exact ⟨⟨u, (Finset.sum_le_sum fun k _ ↦ hle k).trans n.sum_le⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩, rfl⟩

/-- Stochastic monotonicity of server departures via Vandermonde binomial coupling: starting with
fewer busy servers `n₁ ≤ n₂` yields an expectation dominated by `n₁` for any antitone function
`g : ServerAllocation κ Nserv → ℝ`. -/
theorem sum_departurePMF_antitone_le [Fintype κ] [DecidableEq κ] (mu : κ → ℝ)
    (hmu : ∀ j, 0 ≤ mu j) {Δt : ℝ} (hΔt : 0 ≤ Δt) {Nserv : ℕ}
    {n₁ n₂ : ServerAllocation κ Nserv} (h12 : n₁ ≤ n₂)
    {g : ServerAllocation κ Nserv → ℝ} (hg : Antitone g) :
    ∑ n' : ServerAllocation κ Nserv, (departurePMF mu hmu hΔt n₂ n').toReal * g n' ≤
      ∑ n' : ServerAllocation κ Nserv, (departurePMF mu hmu hΔt n₁ n').toReal * g n' := by
  classical
  let d : κ → ℕ := fun k ↦ n₂.counts k - n₁.counts k
  have hd_add : ∀ k, n₁.counts k + d k = n₂.counts k := fun k ↦ Nat.add_sub_cancel' (h12 k)
  let S₁ : Finset (κ → ℕ) := Fintype.piFinset fun k ↦ Finset.range (n₁.counts k + 1)
  let S_d : Finset (κ → ℕ) := Fintype.piFinset fun k ↦ Finset.range (d k + 1)
  let S₂ : Finset (κ → ℕ) := Fintype.piFinset fun k ↦ Finset.range (n₂.counts k + 1)
  let P₁ : (κ → ℕ) → ℝ := fun u ↦ ∏ k : κ, serverFinProb mu Δt k (n₁.counts k) (u k)
  let P_d : (κ → ℕ) → ℝ := fun v ↦ ∏ k : κ, serverFinProb mu Δt k (d k) (v k)
  let P₂ : (κ → ℕ) → ℝ := fun r ↦ ∏ k : κ, serverFinProb mu Δt k (n₂.counts k) (r k)
  let G : (κ → ℕ) → ℝ := fun f ↦ if hf : ∑ k, f k ≤ Nserv then g ⟨f, hf⟩ else 0
  have hP₁_nn : ∀ u, 0 ≤ P₁ u := fun u ↦
    Finset.prod_nonneg fun k _ ↦ serverFinProb_nonneg hmu hΔt k (n₁.counts k) (u k)
  have hP_d_nn : ∀ v, 0 ≤ P_d v := fun v ↦
    Finset.prod_nonneg fun k _ ↦ serverFinProb_nonneg hmu hΔt k (d k) (v k)
  have hsum_d : ∑ v ∈ S_d, P_d v = 1 := by
    rw [← Finset.prod_univ_sum (fun k ↦ Finset.range (d k + 1))
      (fun k x ↦ serverFinProb mu Δt k (d k) x)]
    exact Finset.prod_eq_one fun k _ ↦ sum_serverFinProb mu Δt k (d k)
  have hcoup_rhs : ∑ u ∈ S₁, P₁ u * G u =
      ∑ u ∈ S₁, ∑ v ∈ S_d, P₁ u * P_d v * G u := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hfact : ∑ v ∈ S_d, P₁ u * P_d v * G u = (P₁ u * G u) * ∑ v ∈ S_d, P_d v := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ by ring
    rw [hfact, hsum_d, mul_one]
  have hcoup_lhs : ∑ r ∈ S₂, P₂ r * G r =
      ∑ u ∈ S₁, ∑ v ∈ S_d, P₁ u * P_d v * G (u + v) := by
    rw [← Finset.sum_product']
    have hmaps : ∀ uv ∈ S₁ ×ˢ S_d, uv.1 + uv.2 ∈ S₂ := by
      intro uv huv
      obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
      refine Fintype.mem_piFinset.mpr fun k ↦ Finset.mem_range.mpr ?_
      have h1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hu k))
      have h2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hv k))
      rw [Pi.add_apply, ← hd_add k]
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps
      (fun uv ↦ P₁ uv.1 * P_d uv.2 * G (uv.1 + uv.2))]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    let U_r : Finset (κ → ℕ) := Fintype.piFinset fun k ↦ Finset.range (r k + 1)
    let F_r : Finset ((κ → ℕ) × (κ → ℕ)) := (S₁ ×ˢ S_d).filter (fun uv ↦ uv.1 + uv.2 = r)
    have hsum_F : ∑ uv ∈ F_r, P₁ uv.1 * P_d uv.2 * G (uv.1 + uv.2) =
        (∑ uv ∈ F_r, P₁ uv.1 * P_d uv.2) * G r := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun uv huv ↦ ?_
      rw [(Finset.mem_filter.mp huv).2]
    rw [hsum_F]
    congr 1
    have hsub_Ur : ∑ uv ∈ F_r, P₁ uv.1 * P_d uv.2 =
        ∑ u ∈ U_r, P₁ u * P_d (r - u) := by
      let incl : ((κ → ℕ) × (κ → ℕ)) → (κ → ℕ) := fun uv ↦ uv.1
      have hinj : Set.InjOn incl F_r := by
        intro uv₁ huv₁ uv₂ huv₂ heq
        dsimp only [incl] at heq
        have hr1 := (Finset.mem_filter.mp huv₁).2
        have hr2 := (Finset.mem_filter.mp huv₂).2
        ext k
        · exact congrFun heq k
        · have h1 := congrFun hr1 k
          have h2 := congrFun hr2 k
          have h3 := congrFun heq k
          simp only [Pi.add_apply] at h1 h2
          omega
      have himg : F_r.image incl ⊆ U_r := by
        intro u hu
        rw [Finset.mem_image] at hu
        obtain ⟨uv, huv, rfl⟩ := hu
        have hsum_r := (Finset.mem_filter.mp huv).2
        refine Fintype.mem_piFinset.mpr fun k ↦ Finset.mem_range.mpr ?_
        have hk := congrFun hsum_r k
        simp only [Pi.add_apply] at hk
        dsimp only [incl]
        omega
      have hrewrite : ∑ uv ∈ F_r, P₁ uv.1 * P_d uv.2 =
          ∑ uv ∈ F_r, P₁ (incl uv) * P_d (r - incl uv) := by
        refine Finset.sum_congr rfl fun uv huv ↦ ?_
        have hsum_r := (Finset.mem_filter.mp huv).2
        have h2 : uv.2 = r - uv.1 := by
          ext k
          have hk := congrFun hsum_r k
          simp only [Pi.add_apply, Pi.sub_apply] at hk ⊢
          omega
        rw [h2]
      rw [hrewrite, ← Finset.sum_image (f := fun u ↦ P₁ u * P_d (r - u)) hinj]
      refine Finset.sum_subset himg fun u huU huImg ↦ ?_
      have hbad : ∃ k, n₁.counts k < u k ∨ d k < r k - u k := by
        by_contra hok
        push Not at hok
        refine huImg (Finset.mem_image.mpr ⟨(u, r - u), ?_, rfl⟩)
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
        · exact Fintype.mem_piFinset.mpr fun k ↦
            Finset.mem_range.mpr (Nat.lt_succ_of_le (hok k).1)
        · exact Fintype.mem_piFinset.mpr fun k ↦
            Finset.mem_range.mpr (Nat.lt_succ_of_le (hok k).2)
        · ext k
          have hu_le : u k ≤ r k :=
            Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp huU k))
          simp only [Pi.add_apply, Pi.sub_apply]
          omega
      obtain ⟨k, hk1 | hk2⟩ := hbad
      · have h0 : P₁ u = 0 := Finset.prod_eq_zero (Finset.mem_univ k) (by
          rw [serverFinProb_def]
          split_ifs with hle
          · omega
          · rfl)
        rw [h0, zero_mul]
      · have h0 : P_d (r - u) = 0 := Finset.prod_eq_zero (Finset.mem_univ k) (by
          rw [serverFinProb_def, Pi.sub_apply]
          split_ifs with hle
          · omega
          · rfl)
        rw [h0, mul_zero]
    rw [hsub_Ur]
    have hprod : ∑ u ∈ U_r, P₁ u * P_d (r - u) =
        ∑ u ∈ U_r, ∏ k : κ, serverFinProb mu Δt k (n₁.counts k) (u k) *
          serverFinProb mu Δt k (d k) (r k - u k) := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp only [P₁, P_d, ← Finset.prod_mul_distrib, Pi.sub_apply]
    rw [hprod]
    rw [← Finset.prod_univ_sum (fun k ↦ Finset.range (r k + 1))
      (fun k x ↦ serverFinProb mu Δt k (n₁.counts k) x *
        serverFinProb mu Δt k (d k) (r k - x))]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [← serverFinProb_add mu Δt k (n₁.counts k) (d k) (r k), hd_add k]
  rw [sum_departurePMF_mul_eq_piFinset mu hmu hΔt n₂ g,
    sum_departurePMF_mul_eq_piFinset mu hmu hΔt n₁ g]
  change ∑ r ∈ S₂, P₂ r * G r ≤ ∑ u ∈ S₁, P₁ u * G u
  rw [hcoup_lhs, hcoup_rhs]
  refine Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun v hv ↦ ?_
  have hu_le : ∑ k, u k ≤ Nserv := by
    have h1 := fun k ↦ Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hu k))
    exact (Finset.sum_le_sum fun k _ ↦ h1 k).trans n₁.sum_le
  have huv_le : ∑ k, (u + v) k ≤ Nserv := by
    have h1 := fun k ↦ Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hu k))
    have h2 := fun k ↦ Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hv k))
    have h3 : ∑ k, (u + v) k ≤ ∑ k, n₂.counts k := Finset.sum_le_sum fun k _ ↦ by
      rw [Pi.add_apply, ← hd_add k]
      exact Nat.add_le_add (h1 k) (h2 k)
    exact h3.trans n₂.sum_le
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hP₁_nn u) (hP_d_nn v))
  simp only [G, hu_le, huv_le, ↓reduceDIte]
  exact hg fun k ↦ Nat.le_add_right (u k) (v k)

end TransitionsAndRewards

/-! ### Price measures -/

section PriceMeasures

/-- Price law extended to `Option κ`, assigning `Measure.dirac 0` to `none` (`k^+ = \bot`,
 / `tex/methods_formulation.tex:23`). -/
def priceMeasure {κ : Type*} (priceLaw : κ → Measure ℝ) : Option κ → Measure ℝ
  | none => Measure.dirac 0
  | some k => priceLaw k

@[simp, grind =]
theorem priceMeasure_none {κ : Type*} (priceLaw : κ → Measure ℝ) :
    priceMeasure priceLaw none = Measure.dirac 0 := by rfl

@[simp, grind =]
theorem priceMeasure_some {κ : Type*} (priceLaw : κ → Measure ℝ) (k : κ) :
    priceMeasure priceLaw (some k) = priceLaw k := by rfl

/-- Probability-measure instance on `priceMeasure priceLaw o`. -/
instance instIsProbabilityMeasure_priceMeasure {κ : Type*} (priceLaw : κ → Measure ℝ)
    [∀ k, IsProbabilityMeasure (priceLaw k)] (o : Option κ) :
    IsProbabilityMeasure (priceMeasure priceLaw o) := by
  cases o
  · rw [priceMeasure_none]; infer_instance
  · rw [priceMeasure_some]; infer_instance

theorem integrable_id_priceMeasure {κ : Type*} (priceLaw : κ → Measure ℝ)
    (hint : ∀ k, Integrable id (priceLaw k)) (o : Option κ) :
    Integrable id (priceMeasure priceLaw o) := by
  cases o with
  | none =>
    rw [priceMeasure_none]
    exact integrable_dirac (by simp)
  | some k => exact hint k

theorem priceMeasure_Iio_zero {κ : Type*} (priceLaw : κ → Measure ℝ)
    (hnonneg : ∀ k, priceLaw k (Set.Iio 0) = 0) (o : Option κ) :
    priceMeasure priceLaw o (Set.Iio 0) = 0 := by
  cases o with
  | none =>
    rw [priceMeasure_none, Measure.dirac_apply' _ measurableSet_Iio]
    simp [Set.indicator]
  | some k => exact hnonneg k

end PriceMeasures

end Papers.arxiv_2203_08019

end
