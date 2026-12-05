module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruzayn Quaddoura, Gassan Samara,
   "Scheduling UET-UCT DAGs of Depth Two on Two Processors", arXiv:2203.15726,
   https://arxiv.org/abs/2203.15726, DOI: https://doi.org/10.1109/ACIT53391.2021.9677100.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Scheduling.Precedence
public import CslibFrontier.Foundations.Combinatorics.Digraph.Layered
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push
import Mathlib.Tactic.Tauto

/-!
# Core Definitions for Two-Processor UET-UCT Scheduling of Depth-One and Depth-Two DAGs

This module defines the basic objects from Sections 1–2 of Quaddoura and Samara,
*"Scheduling UET-UCT DAGs of Depth Two on Two Processors"* (`arXiv:2203.15726`):

## Main definitions

* `Papers.arxiv_2203_15726.Processor`: the two identical processors `P₁` and `P₂`.
* `Papers.arxiv_2203_15726.Schedule`: a UET-UCT schedule `σ : V → ℕ⁺ × {P₁, P₂}` assigning each
  task a positive integer execution time and a processor.
* `Papers.arxiv_2203_15726.IsFeasible`: feasibility under injectivity and unit communication
  delays (`t_u + 1 ≤ t_v` on the same processor, `t_u + 2 ≤ t_v` on distinct processors).
* `Papers.arxiv_2203_15726.Schedule.makespan`, `Papers.arxiv_2203_15726.IsOptimal`,
  `Papers.arxiv_2203_15726.optMakespan`: makespan and optimal UET-UCT schedules.
* `Papers.arxiv_2203_15726.BipartiteDAG`: depth-one bipartite DAGs `G = (B ∪ W, E)` with
  canonical `Digraph`, `Cslib.LayeredDigraph`, neighborhood, and degree APIs.
* `Papers.arxiv_2203_15726.DepthTwoDAG`: depth-two DAGs `G = (A ∪ B ∪ C, E)` with canonical
  `Digraph`, `Cslib.LayeredDigraph`, induced bipartite layers, level-ordered schedules, and
  natural schedules (Definition 1).

## Main results

* `Papers.arxiv_2203_15726.IsFeasible.toPrecedenceFeasible`: forgets communication delays to
  connect UET-UCT schedules to `Cslib.Algorithms.Lean.Scheduling.Precedence.IsFeasible`.
* `Papers.arxiv_2203_15726.IsFeasible.ceil_half_le_makespan`: work lower bound
  `⌈|V|/2⌉ ≤ C_max(σ)` via
  `Cslib.Algorithms.Lean.Scheduling.Precedence.IsFeasible.sum_le_mul_makespan`.
* `Papers.arxiv_2203_15726.IsFeasible.reverse` and
  `Papers.arxiv_2203_15726.optMakespan_reverse`: time-reversal symmetry between a digraph and
  its converse.

## References

* Ruzayn Quaddoura and Gassan Samara, *Scheduling UET-UCT DAGs of Depth Two on Two Processors*,
  `arXiv:2203.15726` (2022), DOI `10.1109/ACIT53391.2021.9677100`.
-/

public section

namespace Papers.arxiv_2203_15726

open Finset

/-- The two identical processors `P₁` and `P₂`. -/
inductive Processor : Type
  | p1
  | p2
  deriving DecidableEq, Repr

namespace Processor

/-- Swap `p1` and `p2`. -/
@[expose] def other : Processor → Processor
  | p1 => p2
  | p2 => p1

@[simp] theorem other_p1 : other p1 = p2 := rfl
@[simp] theorem other_p2 : other p2 = p1 := rfl

@[simp] theorem other_other (p : Processor) : p.other.other = p := by
  cases p <;> rfl

theorem other_ne (p : Processor) : p.other ≠ p := by
  cases p <;> decide

theorem ne_other (p : Processor) : p ≠ p.other :=
  (other_ne p).symm

theorem eq_or_eq_other (p q : Processor) : q = p ∨ q = p.other := by
  cases p <;> cases q <;> simp

theorem eq_other_of_ne {p q : Processor} (h : p ≠ q) : q = p.other := by
  cases p <;> cases q <;> simp_all

/-- Equivalence between `Processor` and `Fin 2`. -/
@[expose] def equivFin2 : Processor ≃ Fin 2 where
  toFun
    | p1 => 0
    | p2 => 1
  invFun
    | ⟨0, _⟩ => p1
    | ⟨1, _⟩ => p2
  left_inv p := by cases p <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype Processor := Fintype.ofEquiv (Fin 2) equivFin2.symm

@[simp] theorem card_processor : Fintype.card Processor = 2 := by
  rw [Fintype.card_congr equivFin2, Fintype.card_fin]

end Processor

/-- A two-processor UET-UCT schedule `σ : V → ℕ⁺ × {P₁, P₂}` assigning each task a positive
integer execution time `time v ≥ 1` and a processor `proc v`. -/
@[ext]
structure Schedule (V : Type*) where
  /-- The execution time slot `t_v ∈ ℕ⁺` of task `v`. -/
  time : V → ℕ
  /-- The processor `P_i ∈ {P₁, P₂}` executing task `v`. -/
  proc : V → Processor
  /-- Every execution time is a positive integer (`t_v ≥ 1`). -/
  time_pos : ∀ v : V, 1 ≤ time v

/-- A UET-UCT schedule `σ` on a digraph `G` is feasible if (a) no two distinct tasks occupy the
same `(time, processor)` slot, and (b) every arc `(u, v)` satisfies `t_u + 1 ≤ t_v` on the same
processor and `t_u + 2 ≤ t_v` on distinct processors. -/
structure IsFeasible {V : Type*} (G : Digraph V) (σ : Schedule V) : Prop where
  /-- Distinct tasks cannot share the same time slot and processor. -/
  injective : Function.Injective (fun v => (σ.time v, σ.proc v))
  /-- Same-processor arcs require unit execution delay (`+1`), and cross-processor arcs require
  an additional unit communication delay (`+2`). -/
  prec_delay : ∀ ⦃u v : V⦄, G.Adj u v →
    (σ.proc u = σ.proc v → σ.time u + 1 ≤ σ.time v) ∧
    (σ.proc u ≠ σ.proc v → σ.time u + 2 ≤ σ.time v)

theorem IsFeasible.same_proc_le {V : Type*} {G : Digraph V} {σ : Schedule V}
    (hσ : IsFeasible G σ) {u v : V} (h : G.Adj u v) : σ.time u + 1 ≤ σ.time v := by
  by_cases hp : σ.proc u = σ.proc v
  · exact (hσ.prec_delay h).1 hp
  · have := (hσ.prec_delay h).2 hp
    omega

theorem IsFeasible.diff_proc_le {V : Type*} {G : Digraph V} {σ : Schedule V}
    (hσ : IsFeasible G σ) {u v : V} (h : G.Adj u v) (hp : σ.proc u ≠ σ.proc v) :
    σ.time u + 2 ≤ σ.time v :=
  (hσ.prec_delay h).2 hp

theorem IsFeasible.not_adj_of_same_time {V : Type*} {G : Digraph V} {σ : Schedule V}
    (hσ : IsFeasible G σ) {u v : V} (ht : σ.time u = σ.time v) : ¬ G.Adj u v := by
  intro hadj
  have := hσ.same_proc_le hadj
  omega

theorem IsFeasible.not_adj_of_succ_diff_proc {V : Type*} {G : Digraph V} {σ : Schedule V}
    (hσ : IsFeasible G σ) {u v : V} (ht : σ.time v = σ.time u + 1) (hp : σ.proc u ≠ σ.proc v) :
    ¬ G.Adj u v := by
  intro hadj
  have := hσ.diff_proc_le hadj hp
  omega

/-- Processor `p` is idle at time `t` under schedule `σ`. -/
def Schedule.IsProcIdleAt {V : Type*} (σ : Schedule V) (t : ℕ) (p : Processor) : Prop :=
  ∀ v : V, σ.time v ≠ t ∨ σ.proc v ≠ p

/-- Time `t` is idle in `σ` if at least one of the two processors is idle at time `t`. -/
def Schedule.IsIdleAt {V : Type*} (σ : Schedule V) (t : ℕ) : Prop :=
  ∃ p : Processor, σ.IsProcIdleAt t p

/-- The makespan `C_max(σ) = max { t_v : v ∈ V }` (and `0` when `V` is empty). -/
def Schedule.makespan {V : Type*} [Fintype V] (σ : Schedule V) : ℕ :=
  Finset.univ.sup σ.time

theorem Schedule.le_makespan {V : Type*} [Fintype V] (σ : Schedule V) (v : V) :
    σ.time v ≤ σ.makespan :=
  Finset.le_sup (f := σ.time) (Finset.mem_univ v)

theorem Schedule.makespan_le_iff {V : Type*} [Fintype V] {σ : Schedule V} {T : ℕ} :
    σ.makespan ≤ T ↔ ∀ v : V, σ.time v ≤ T := by
  simp [Schedule.makespan, Finset.sup_le_iff]

theorem Schedule.exists_eq_makespan {V : Type*} [Fintype V] [Nonempty V] (σ : Schedule V) :
    ∃ v : V, σ.time v = σ.makespan := by
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty σ.time
  exact ⟨v, hv.symm⟩

theorem Schedule.makespan_pos {V : Type*} [Fintype V] [Nonempty V] (σ : Schedule V) :
    1 ≤ σ.makespan := by
  obtain ⟨v⟩ := ‹Nonempty V›
  exact le_trans (σ.time_pos v) (σ.le_makespan v)

/-- The set of tasks scheduled at time `t`. -/
def Schedule.atTime {V : Type*} [Fintype V] (σ : Schedule V) (t : ℕ) : Finset V :=
  Finset.univ.filter fun v => σ.time v = t

theorem Schedule.mem_atTime {V : Type*} [Fintype V] {σ : Schedule V} {t : ℕ} {v : V} :
    v ∈ σ.atTime t ↔ σ.time v = t := by
  simp [Schedule.atTime]

theorem Schedule.sum_card_atTime {V : Type*} [Fintype V] {σ : Schedule V} {T : ℕ}
    (hT : σ.makespan ≤ T) :
    ∑ k ∈ Finset.Icc 1 T, #(σ.atTime k) = Fintype.card V := by
  have hmaps : ∀ v ∈ (Finset.univ : Finset V), σ.time v ∈ Finset.Icc 1 T := fun v _ =>
    Finset.mem_Icc.mpr ⟨σ.time_pos v, le_trans (σ.le_makespan v) hT⟩
  simpa [Schedule.atTime] using
    (Finset.card_eq_sum_card_fiberwise (f := σ.time) hmaps).symm

theorem IsFeasible.card_atTime_le_two {V : Type*} [Fintype V] {G : Digraph V} {σ : Schedule V}
    (hσ : IsFeasible G σ) (t : ℕ) : #(σ.atTime t) ≤ 2 := by
  have hinj : Set.InjOn σ.proc (σ.atTime t : Set V) := by
    intro u hu v hv hp
    rw [Finset.mem_coe, Schedule.mem_atTime] at hu hv
    exact hσ.injective (Prod.ext (hu.trans hv.symm) hp)
  have hle := Finset.card_le_card_of_injOn σ.proc (fun _ _ => Finset.mem_univ _) hinj
  simpa [Processor.card_processor] using hle

/-- Every feasible two-processor UET-UCT schedule induces a feasible unit-execution-time
precedence schedule in `Cslib.Algorithms.Lean.Scheduling.Precedence` with start times
`s(v) = t_v - 1` and identical makespan. -/
theorem IsFeasible.toPrecedenceFeasible {V : Type*} [Fintype V] {G : Digraph V} {σ : Schedule V}
    (hσ : IsFeasible G σ) :
    Cslib.Algorithms.Lean.Scheduling.Precedence.IsFeasible 2 G.Adj (fun _ => 1)
      (fun v => σ.time v - 1) where
  prec_le u v huv := by
    have h1 := hσ.same_proc_le huv
    have hu := σ.time_pos u
    have hv := σ.time_pos v
    omega
  card_running_le t := by
    have hEq : Cslib.Algorithms.Lean.Scheduling.Precedence.running (fun _ => 1)
        (fun v => σ.time v - 1) t = σ.atTime (t + 1) := by
      ext v
      rw [Cslib.Algorithms.Lean.Scheduling.Precedence.mem_running, Schedule.mem_atTime]
      have hv := σ.time_pos v
      omega
    rw [hEq]
    exact hσ.card_atTime_le_two (t + 1)

/-- The UET-UCT makespan coincides with `Cslib.Algorithms.Lean.Scheduling.Precedence.makespan`
under the zero-based start time `s(v) = t_v - 1`. -/
theorem Schedule.makespan_eq_precedence_makespan {V : Type*} [Fintype V] (σ : Schedule V) :
    σ.makespan =
      Cslib.Algorithms.Lean.Scheduling.Precedence.makespan (fun _ => 1)
        (fun v => σ.time v - 1) := by
  apply le_antisymm
  · rw [Schedule.makespan_le_iff]
    intro v
    have hv := σ.time_pos v
    have hle := Cslib.Algorithms.Lean.Scheduling.Precedence.le_makespan (fun _ : V => 1)
      (fun u => σ.time u - 1) v
    omega
  · rw [Cslib.Algorithms.Lean.Scheduling.Precedence.makespan_le_iff]
    intro v
    have hv := σ.time_pos v
    have hle := σ.le_makespan v
    omega

/-- Work lower bound: `|V| ≤ 2 * C_max(σ)` for every feasible two-processor UET-UCT schedule,
proved via `Cslib.Algorithms.Lean.Scheduling.Precedence.IsFeasible.sum_le_mul_makespan`. -/
theorem IsFeasible.card_le_two_mul_makespan {V : Type*} [Fintype V] {G : Digraph V}
    {σ : Schedule V} (hσ : IsFeasible G σ) :
    Fintype.card V ≤ 2 * σ.makespan := by
  have hsum := hσ.toPrecedenceFeasible.sum_le_mul_makespan
  rw [← σ.makespan_eq_precedence_makespan] at hsum
  simpa using hsum

/-- Ceiling-half lower bound: `⌈|V|/2⌉ ≤ C_max(σ)` for every feasible schedule `σ`. -/
theorem IsFeasible.ceil_half_le_makespan {V : Type*} [Fintype V] {G : Digraph V}
    {σ : Schedule V} (hσ : IsFeasible G σ) :
    (Fintype.card V + 1) / 2 ≤ σ.makespan := by
  have h := hσ.card_le_two_mul_makespan
  omega

/-- If `σ` is feasible with makespan `T` and `2 * T = |V|`, then every time `t ∈ {1, ..., T}`
has exactly two tasks, one on each processor. -/
theorem IsFeasible.card_atTime_eq_two_of_tight {V : Type*} [Fintype V] {G : Digraph V}
    {σ : Schedule V} (hσ : IsFeasible G σ) {T : ℕ} (hT : σ.makespan ≤ T)
    (htight : Fintype.card V = 2 * T) {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ T) :
    #(σ.atTime t) = 2 := by
  have hpart : ∑ k ∈ Finset.Icc 1 T, #(σ.atTime k) = Fintype.card V := by
    have hmaps : ∀ v ∈ (Finset.univ : Finset V), σ.time v ∈ Finset.Icc 1 T := fun v _ =>
      Finset.mem_Icc.mpr ⟨σ.time_pos v, le_trans (σ.le_makespan v) hT⟩
    simpa [Schedule.atTime] using
      (Finset.card_eq_sum_card_fiberwise (f := σ.time) hmaps).symm
  have hle : ∀ k ∈ Finset.Icc 1 T, #(σ.atTime k) ≤ 2 := fun k _ => hσ.card_atTime_le_two k
  have hsum_eq : ∑ k ∈ Finset.Icc 1 T, #(σ.atTime k) = ∑ _k ∈ Finset.Icc 1 T, 2 := by
    rw [hpart, htight]
    simp [Nat.card_Icc, mul_comm]
  have hall := (Finset.sum_eq_sum_iff_of_le hle).mp hsum_eq
  exact hall t (Finset.mem_Icc.mpr ⟨ht1, ht2⟩)

/-- In a tight schedule (`|V| = 2 * T`, `C_max(σ) ≤ T`), every `(t, p)` with `1 ≤ t ≤ T` is
occupied by a unique task. -/
theorem IsFeasible.exists_at_slot_of_tight {V : Type*} [Fintype V] {G : Digraph V}
    {σ : Schedule V} (hσ : IsFeasible G σ) {T : ℕ} (hT : σ.makespan ≤ T)
    (htight : Fintype.card V = 2 * T) {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ T) (p : Processor) :
    ∃ v : V, σ.time v = t ∧ σ.proc v = p := by
  have hcard : #(σ.atTime t) = 2 := hσ.card_atTime_eq_two_of_tight hT htight ht1 ht2
  have hinj : Set.InjOn σ.proc (σ.atTime t : Set V) := by
    intro u hu v hv hp
    rw [Finset.mem_coe, Schedule.mem_atTime] at hu hv
    exact hσ.injective (Prod.ext (hu.trans hv.symm) hp)
  have himg_card : #((σ.atTime t).image σ.proc) = 2 := by
    rw [Finset.card_image_of_injOn hinj, hcard]
  have himg_univ : (σ.atTime t).image σ.proc = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [himg_card, Processor.card_processor]
  have hp : p ∈ (σ.atTime t).image σ.proc := by
    rw [himg_univ]
    exact Finset.mem_univ p
  obtain ⟨v, hv, hvp⟩ := Finset.mem_image.mp hp
  exact ⟨v, Schedule.mem_atTime.mp hv, hvp⟩

/-- A feasible schedule `σ` is optimal if its makespan is minimum among all feasible schedules. -/
def IsOptimal {V : Type*} [Fintype V] (G : Digraph V) (σ : Schedule V) : Prop :=
  IsFeasible G σ ∧ ∀ τ : Schedule V, IsFeasible G τ → σ.makespan ≤ τ.makespan

theorem isOptimal_iff {V : Type*} [Fintype V] {G : Digraph V} {σ : Schedule V} :
    IsOptimal G σ ↔ IsFeasible G σ ∧ ∀ τ : Schedule V, IsFeasible G τ → σ.makespan ≤ τ.makespan :=
  Iff.rfl

theorem IsOptimal.isFeasible {V : Type*} [Fintype V] {G : Digraph V} {σ : Schedule V}
    (h : IsOptimal G σ) : IsFeasible G σ := h.1

theorem IsOptimal.makespan_le {V : Type*} [Fintype V] {G : Digraph V} {σ : Schedule V}
    (h : IsOptimal G σ) {τ : Schedule V} (hτ : IsFeasible G τ) : σ.makespan ≤ τ.makespan :=
  h.2 τ hτ

/-- The optimal makespan of a finite digraph `G`, defined as `sInf { σ.makespan | IsFeasible G σ }`
(taking value `0` when no feasible schedule exists). -/
noncomputable def optMakespan {V : Type*} [Fintype V] (G : Digraph V) : ℕ :=
  sInf { T : ℕ | ∃ σ : Schedule V, IsFeasible G σ ∧ σ.makespan = T }

theorem optMakespan_le_makespan {V : Type*} [Fintype V] {G : Digraph V} {σ : Schedule V}
    (hσ : IsFeasible G σ) : optMakespan G ≤ σ.makespan :=
  Nat.sInf_le ⟨σ, hσ, rfl⟩

theorem le_optMakespan_of_forall {V : Type*} [Fintype V] {G : Digraph V} {k : ℕ}
    (hfeas : ∃ σ : Schedule V, IsFeasible G σ)
    (h : ∀ σ : Schedule V, IsFeasible G σ → k ≤ σ.makespan) :
    k ≤ optMakespan G := by
  obtain ⟨σ₀, hσ₀⟩ := hfeas
  have hne : { T : ℕ | ∃ σ : Schedule V, IsFeasible G σ ∧ σ.makespan = T }.Nonempty :=
    ⟨σ₀.makespan, σ₀, hσ₀, rfl⟩
  exact le_csInf hne fun T ⟨σ, hσ, hEq⟩ => hEq ▸ h σ hσ

theorem exists_isOptimal_of_exists_isFeasible {V : Type*} [Fintype V] {G : Digraph V}
    (hfeas : ∃ σ : Schedule V, IsFeasible G σ) :
    ∃ σ : Schedule V, IsOptimal G σ ∧ σ.makespan = optMakespan G := by
  obtain ⟨σ₀, hσ₀⟩ := hfeas
  have hne : { T : ℕ | ∃ σ : Schedule V, IsFeasible G σ ∧ σ.makespan = T }.Nonempty :=
    ⟨σ₀.makespan, σ₀, hσ₀, rfl⟩
  obtain ⟨σ, hσ, hEq⟩ := Nat.sInf_mem hne
  exact ⟨σ, ⟨hσ, fun τ hτ => hEq.symm ▸ optMakespan_le_makespan hτ⟩, hEq⟩

theorem IsOptimal.makespan_eq_optMakespan {V : Type*} [Fintype V] {G : Digraph V}
    {σ : Schedule V} (hopt : IsOptimal G σ) : σ.makespan = optMakespan G :=
  le_antisymm
    (le_optMakespan_of_forall ⟨σ, hopt.1⟩ hopt.2)
    (optMakespan_le_makespan hopt.1)

theorem isOptimal_of_makespan_eq_ceil_half {V : Type*} [Fintype V] {G : Digraph V}
    {σ : Schedule V} (hσ : IsFeasible G σ) (hEq : σ.makespan = (Fintype.card V + 1) / 2) :
    IsOptimal G σ :=
  ⟨hσ, fun _ hτ => hEq ▸ hτ.ceil_half_le_makespan⟩

/-! ### Time reversal symmetry -/

/-- The converse digraph `G^{\mathrm{rev}}` obtained by reversing every directed arc. -/
def reverseDigraph {V : Type*} (G : Digraph V) : Digraph V where
  Adj u v := G.Adj v u

@[simp] theorem reverseDigraph_adj {V : Type*} (G : Digraph V) (u v : V) :
    (reverseDigraph G).Adj u v ↔ G.Adj v u :=
  Iff.rfl

@[simp] theorem reverseDigraph_reverseDigraph {V : Type*} (G : Digraph V) :
    reverseDigraph (reverseDigraph G) = G := by
  cases G; rfl

/-- Reverse a schedule `σ` with respect to horizon `T`: map time `t` to `T + 1 - t` (clamped to
`≥ 1` when `t > T`). -/
def Schedule.reverse {V : Type*} (T : ℕ) (σ : Schedule V) : Schedule V where
  time v := max 1 (T + 1 - σ.time v)
  proc v := σ.proc v
  time_pos _ := le_max_left 1 _

theorem Schedule.reverse_time_of_le {V : Type*} {T : ℕ} {σ : Schedule V} {v : V}
    (hv : σ.time v ≤ T) : (σ.reverse T).time v = T + 1 - σ.time v := by
  simp only [Schedule.reverse]
  omega

theorem Schedule.reverse_makespan_le {V : Type*} [Fintype V] {T : ℕ} {σ : Schedule V}
    (hT : σ.makespan ≤ T) : (σ.reverse T).makespan ≤ T := by
  rw [Schedule.makespan_le_iff]
  intro v
  have hv := le_trans (σ.le_makespan v) hT
  have hpos := σ.time_pos v
  rw [Schedule.reverse_time_of_le hv]
  omega

/-- Reversing a feasible schedule of `G` with makespan `≤ T` yields a feasible schedule of
`reverseDigraph G` with makespan `≤ T`. -/
theorem IsFeasible.reverse {V : Type*} [Fintype V] {G : Digraph V} {σ : Schedule V}
    (hσ : IsFeasible G σ) {T : ℕ} (hT : σ.makespan ≤ T) :
    IsFeasible (reverseDigraph G) (σ.reverse T) where
  injective u v huv := by
    have hu := le_trans (σ.le_makespan u) hT
    have hv := le_trans (σ.le_makespan v) hT
    have htime : (σ.reverse T).time u = (σ.reverse T).time v := congrArg Prod.fst huv
    have hproc : σ.proc u = σ.proc v := congrArg Prod.snd huv
    rw [Schedule.reverse_time_of_le hu, Schedule.reverse_time_of_le hv] at htime
    have htu : σ.time u = σ.time v := by omega
    exact hσ.injective (Prod.ext htu hproc)
  prec_delay u v huv := by
    have hu := le_trans (σ.le_makespan u) hT
    have hv := le_trans (σ.le_makespan v) hT
    have hrev : G.Adj v u := huv
    rw [Schedule.reverse_time_of_le hu, Schedule.reverse_time_of_le hv]
    constructor
    · intro hp
      have h1 := (hσ.prec_delay hrev).1 hp.symm
      omega
    · intro hp
      have h2 := (hσ.prec_delay hrev).2 (Ne.symm hp)
      omega

/-- Optimal makespan is invariant under reversing all arcs of `G` (`paper.md:66`). -/
theorem optMakespan_reverse {V : Type*} [Fintype V] (G : Digraph V)
    (hfeas : ∃ σ : Schedule V, IsFeasible G σ) :
    optMakespan (reverseDigraph G) = optMakespan G := by
  have hfeas_rev : ∃ τ : Schedule V, IsFeasible (reverseDigraph G) τ := by
    obtain ⟨σ, hσ⟩ := hfeas
    exact ⟨σ.reverse σ.makespan, hσ.reverse le_rfl⟩
  apply le_antisymm
  · obtain ⟨σ, hopt, hEq⟩ := exists_isOptimal_of_exists_isFeasible hfeas
    calc optMakespan (reverseDigraph G)
        ≤ (σ.reverse σ.makespan).makespan := optMakespan_le_makespan (hopt.1.reverse le_rfl)
      _ ≤ σ.makespan := Schedule.reverse_makespan_le le_rfl
      _ = optMakespan G := hEq
  · obtain ⟨τ, hopt, hEq⟩ := exists_isOptimal_of_exists_isFeasible hfeas_rev
    have hrev : IsFeasible G (τ.reverse τ.makespan) := by
      simpa [reverseDigraph_reverseDigraph] using hopt.1.reverse le_rfl
    calc optMakespan G
        ≤ (τ.reverse τ.makespan).makespan := optMakespan_le_makespan hrev
      _ ≤ τ.makespan := Schedule.reverse_makespan_le le_rfl
      _ = optMakespan (reverseDigraph G) := hEq

/-! ### Bipartite DAGs of depth one -/

/-- A bipartite DAG of depth one `G = (B ∪ W, E)` with source layer `B`, sink layer `W`, and
directed arcs `edge b w` from `B` to `W`. -/
@[ext]
structure BipartiteDAG (B W : Type*) where
  /-- Directed adjacency from source `b ∈ B` to sink `w ∈ W`. -/
  edge : B → W → Prop

namespace BipartiteDAG

/-- The underlying `Digraph (B ⊕ W)` of a depth-one bipartite DAG. -/
def toDigraph {B W : Type*} (G : BipartiteDAG B W) : Digraph (B ⊕ W) where
  Adj
    | Sum.inl b, Sum.inr w => G.edge b w
    | _, _ => False

@[simp] theorem toDigraph_adj_inl_inr {B W : Type*} (G : BipartiteDAG B W) (b : B) (w : W) :
    G.toDigraph.Adj (Sum.inl b) (Sum.inr w) ↔ G.edge b w :=
  Iff.rfl

@[simp] theorem toDigraph_adj_inl_inl {B W : Type*} (G : BipartiteDAG B W) (b₁ b₂ : B) :
    ¬ G.toDigraph.Adj (Sum.inl b₁) (Sum.inl b₂) :=
  id

@[simp] theorem toDigraph_adj_inr_inl {B W : Type*} (G : BipartiteDAG B W) (w : W) (b : B) :
    ¬ G.toDigraph.Adj (Sum.inr w) (Sum.inl b) :=
  id

@[simp] theorem toDigraph_adj_inr_inr {B W : Type*} (G : BipartiteDAG B W) (w₁ w₂ : W) :
    ¬ G.toDigraph.Adj (Sum.inr w₁) (Sum.inr w₂) :=
  id

/-- Canonical `Cslib.LayeredDigraph` view of a depth-one bipartite DAG (`layer 0` on `B`,
`layer 1` on `W`). -/
def toLayeredDigraph {B W : Type*} (G : BipartiteDAG B W) : Cslib.LayeredDigraph (B ⊕ W) where
  Adj := G.toDigraph.Adj
  layer
    | Sum.inl _ => 0
    | Sum.inr _ => 1
  layer_adj {u v} huv := by
    cases u <;> cases v <;> simp [toDigraph] at huv ⊢

/-- A bipartite DAG is complete if every source `b ∈ B` has an arc to every sink `w ∈ W`. -/
def IsComplete {B W : Type*} (G : BipartiteDAG B W) : Prop :=
  ∀ b : B, ∀ w : W, G.edge b w

theorem isComplete_iff {B W : Type*} {G : BipartiteDAG B W} :
    G.IsComplete ↔ ∀ b : B, ∀ w : W, G.edge b w :=
  Iff.rfl

theorem IsComplete.edge {B W : Type*} {G : BipartiteDAG B W} (h : G.IsComplete) (b : B) (w : W) :
    G.edge b w := h b w

theorem not_isComplete_iff {B W : Type*} {G : BipartiteDAG B W} :
    ¬ G.IsComplete ↔ ∃ (b : B) (w : W), ¬ G.edge b w := by
  simp only [IsComplete]
  push Not
  rfl

/-- Every sink `w ∈ W` has at least one predecessor in `B`. -/
def HasSinkPreds {B W : Type*} (G : BipartiteDAG B W) : Prop :=
  ∀ w : W, ∃ b : B, G.edge b w

theorem hasSinkPreds_iff {B W : Type*} {G : BipartiteDAG B W} :
    G.HasSinkPreds ↔ ∀ w : W, ∃ b : B, G.edge b w :=
  Iff.rfl

/-- No isolated vertices: every `b ∈ B` has an outgoing arc and every `w ∈ W` has an incoming
arc. -/
def HasAllPositiveDegrees {B W : Type*} (G : BipartiteDAG B W) : Prop :=
  (∀ b : B, ∃ w : W, G.edge b w) ∧ (∀ w : W, ∃ b : B, G.edge b w)

theorem hasAllPositiveDegrees_iff {B W : Type*} {G : BipartiteDAG B W} :
    G.HasAllPositiveDegrees ↔ (∀ b : B, ∃ w : W, G.edge b w) ∧ (∀ w : W, ∃ b : B, G.edge b w) :=
  Iff.rfl

/-- The positive neighborhood `N⁺(b) = {w ∈ W : (b, w) ∈ E}`. -/
def posNeighbors {B W : Type*} [Fintype W] (G : BipartiteDAG B W) [DecidableRel G.edge]
    (b : B) : Finset W :=
  Finset.univ.filter fun w => G.edge b w

/-- The positive degree `d⁺(b) = |N⁺(b)|`. -/
def posDeg {B W : Type*} [Fintype W] (G : BipartiteDAG B W) [DecidableRel G.edge] (b : B) : ℕ :=
  #(G.posNeighbors b)

/-- The negative neighborhood `N⁻(w) = {b ∈ B : (b, w) ∈ E}`. -/
def negNeighbors {B W : Type*} [Fintype B] (G : BipartiteDAG B W) [DecidableRel G.edge]
    (w : W) : Finset B :=
  Finset.univ.filter fun b => G.edge b w

/-- The negative degree `d⁻(w) = |N⁻(w)|`. -/
def negDeg {B W : Type*} [Fintype B] (G : BipartiteDAG B W) [DecidableRel G.edge] (w : W) : ℕ :=
  #(G.negNeighbors w)

/-- The set of non-neighbors of `b ∈ B` inside `W`: `N̄_W(b) = {w ∈ W : (b, w) ∉ E}`. -/
def nonNeighborsW {B W : Type*} [Fintype W] (G : BipartiteDAG B W) [DecidableRel G.edge]
    (b : B) : Finset W :=
  Finset.univ.filter fun w => ¬ G.edge b w

/-- The set of non-neighbors of `w ∈ W` inside `B`: `N̄_B(w) = {b ∈ B : (b, w) ∉ E}`. -/
def nonNeighborsB {B W : Type*} [Fintype B] (G : BipartiteDAG B W) [DecidableRel G.edge]
    (w : W) : Finset B :=
  Finset.univ.filter fun b => ¬ G.edge b w

section DegreeAPI

@[simp] theorem mem_posNeighbors {B W : Type*} [Fintype W] (G : BipartiteDAG B W)
    [DecidableRel G.edge] {b : B} {w : W} : w ∈ G.posNeighbors b ↔ G.edge b w := by
  simp [posNeighbors]

@[simp] theorem mem_negNeighbors {B W : Type*} [Fintype B] (G : BipartiteDAG B W)
    [DecidableRel G.edge] {w : W} {b : B} : b ∈ G.negNeighbors w ↔ G.edge b w := by
  simp [negNeighbors]

@[simp] theorem mem_nonNeighborsW {B W : Type*} [Fintype W] (G : BipartiteDAG B W)
    [DecidableRel G.edge] {b : B} {w : W} : w ∈ G.nonNeighborsW b ↔ ¬ G.edge b w := by
  simp [nonNeighborsW]

@[simp] theorem mem_nonNeighborsB {B W : Type*} [Fintype B] (G : BipartiteDAG B W)
    [DecidableRel G.edge] {w : W} {b : B} : b ∈ G.nonNeighborsB w ↔ ¬ G.edge b w := by
  simp [nonNeighborsB]

theorem posDeg_eq_card {B W : Type*} [Fintype W] (G : BipartiteDAG B W)
    [DecidableRel G.edge] (b : B) : G.posDeg b = #(G.posNeighbors b) := by
  rfl

theorem negDeg_eq_card {B W : Type*} [Fintype B] (G : BipartiteDAG B W)
    [DecidableRel G.edge] (w : W) : G.negDeg w = #(G.negNeighbors w) := by
  rfl

theorem posDeg_add_card_nonNeighborsW {B W : Type*} [Fintype W] (G : BipartiteDAG B W)
    [DecidableRel G.edge] (b : B) :
    G.posDeg b + #(G.nonNeighborsW b) = Fintype.card W := by
  simpa [posDeg, posNeighbors, nonNeighborsW] using
    Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset W))
      (p := fun w => G.edge b w)

theorem negDeg_add_card_nonNeighborsB {B W : Type*} [Fintype B] (G : BipartiteDAG B W)
    [DecidableRel G.edge] (w : W) :
    G.negDeg w + #(G.nonNeighborsB w) = Fintype.card B := by
  simpa [negDeg, negNeighbors, nonNeighborsB] using
    Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset B))
      (p := fun b => G.edge b w)

theorem posDeg_le_card {B W : Type*} [Fintype W] (G : BipartiteDAG B W)
    [DecidableRel G.edge] (b : B) : G.posDeg b ≤ Fintype.card W := by
  have := G.posDeg_add_card_nonNeighborsW b
  omega

theorem negDeg_le_card {B W : Type*} [Fintype B] (G : BipartiteDAG B W)
    [DecidableRel G.edge] (w : W) : G.negDeg w ≤ Fintype.card B := by
  have := G.negDeg_add_card_nonNeighborsB w
  omega

theorem posDeg_lt_card_iff {B W : Type*} [Fintype W] (G : BipartiteDAG B W)
    [DecidableRel G.edge] {b : B} :
    G.posDeg b < Fintype.card W ↔ ∃ w : W, ¬ G.edge b w := by
  have h := G.posDeg_add_card_nonNeighborsW b
  constructor
  · intro hlt
    have hpos : 0 < #(G.nonNeighborsW b) := by omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    exact ⟨w, (G.mem_nonNeighborsW).mp hw⟩
  · rintro ⟨w, hw⟩
    have hpos : 0 < #(G.nonNeighborsW b) := Finset.card_pos.mpr ⟨w, (G.mem_nonNeighborsW).mpr hw⟩
    omega

theorem negDeg_lt_card_iff {B W : Type*} [Fintype B] (G : BipartiteDAG B W)
    [DecidableRel G.edge] {w : W} :
    G.negDeg w < Fintype.card B ↔ ∃ b : B, ¬ G.edge b w := by
  have h := G.negDeg_add_card_nonNeighborsB w
  constructor
  · intro hlt
    have hpos : 0 < #(G.nonNeighborsB w) := by omega
    obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos
    exact ⟨b, (G.mem_nonNeighborsB).mp hb⟩
  · rintro ⟨b, hb⟩
    have hpos : 0 < #(G.nonNeighborsB w) := Finset.card_pos.mpr ⟨b, (G.mem_nonNeighborsB).mpr hb⟩
    omega

theorem isComplete_iff_forall_posDeg_eq {B W : Type*} [Fintype W] (G : BipartiteDAG B W)
    [DecidableRel G.edge] :
    G.IsComplete ↔ ∀ b : B, G.posDeg b = Fintype.card W := by
  constructor
  · intro h b
    have hle := G.posDeg_le_card b
    have hnot : ¬ G.posDeg b < Fintype.card W := by
      rw [G.posDeg_lt_card_iff]
      push Not
      exact h b
    omega
  · intro h b w
    by_contra hne
    have hlt := G.posDeg_lt_card_iff.mpr ⟨w, hne⟩
    have heq := h b
    omega

theorem isComplete_iff_forall_negDeg_eq {B W : Type*} [Fintype B] (G : BipartiteDAG B W)
    [DecidableRel G.edge] :
    G.IsComplete ↔ ∀ w : W, G.negDeg w = Fintype.card B := by
  constructor
  · intro h w
    have hle := G.negDeg_le_card w
    have hnot : ¬ G.negDeg w < Fintype.card B := by
      rw [G.negDeg_lt_card_iff]
      push Not
      exact fun b => h b w
    omega
  · intro h b w
    by_contra hne
    have hlt := G.negDeg_lt_card_iff.mpr ⟨b, hne⟩
    have heq := h w
    omega

theorem negNeighbors_eq_iff_nonNeighborsB_eq {B W : Type*} [Fintype B] (G : BipartiteDAG B W)
    [DecidableRel G.edge] {w₁ w₂ : W} :
    G.negNeighbors w₁ = G.negNeighbors w₂ ↔ G.nonNeighborsB w₁ = G.nonNeighborsB w₂ := by
  constructor <;> intro h <;> ext b
  · have := Finset.ext_iff.mp h b
    simp only [mem_negNeighbors, mem_nonNeighborsB] at this ⊢
    tauto
  · have := Finset.ext_iff.mp h b
    simp only [mem_negNeighbors, mem_nonNeighborsB] at this ⊢
    tauto

end DegreeAPI

/-- A schedule of `B ⊕ W` is level-ordered if every source `b ∈ B` is scheduled no later than
every sink `w ∈ W`. -/
def IsLevelOrdered {B W : Type*} (σ : Schedule (B ⊕ W)) : Prop :=
  ∀ (b : B) (w : W), σ.time (Sum.inl b) ≤ σ.time (Sum.inr w)

theorem isLevelOrdered_iff {B W : Type*} {σ : Schedule (B ⊕ W)} :
    IsLevelOrdered σ ↔ ∀ (b : B) (w : W), σ.time (Sum.inl b) ≤ σ.time (Sum.inr w) :=
  Iff.rfl

/-- A reverse schedule of `B ⊕ W` is reverse-level-ordered if every sink `w ∈ W` is scheduled no
later than every source `b ∈ B`. -/
def IsRevLevelOrdered {B W : Type*} (σ : Schedule (B ⊕ W)) : Prop :=
  ∀ (w : W) (b : B), σ.time (Sum.inr w) ≤ σ.time (Sum.inl b)

theorem isRevLevelOrdered_iff {B W : Type*} {σ : Schedule (B ⊕ W)} :
    IsRevLevelOrdered σ ↔ ∀ (w : W) (b : B), σ.time (Sum.inr w) ≤ σ.time (Sum.inl b) :=
  Iff.rfl

end BipartiteDAG

/-! ### DAGs of depth two -/

/-- A DAG of depth two `G = (A ∪ B ∪ C, E)` (`paper.md:27, 53, 61`): vertices are partitioned into
three pairwise disjoint stable sets `A` (sources), `B` (intermediate vertices), and `C` (sinks),
with arcs only from `A` to `B` and from `B` to `C`, such that every `b ∈ B` has a predecessor in
`A` and every `c ∈ C` has a predecessor in `B`. -/
@[ext]
structure DepthTwoDAG (A B C : Type*) where
  /-- Directed arcs from sources `A` to intermediate vertices `B`. -/
  edgeAB : A → B → Prop
  /-- Directed arcs from intermediate vertices `B` to sinks `C`. -/
  edgeBC : B → C → Prop
  /-- Every intermediate vertex `b ∈ B` has a predecessor in `A`. -/
  b_has_pred : ∀ b : B, ∃ a : A, edgeAB a b
  /-- Every sink `c ∈ C` has a predecessor in `B`. -/
  c_has_pred : ∀ c : C, ∃ b : B, edgeBC b c

namespace DepthTwoDAG

/-- The underlying `Digraph (A ⊕ B ⊕ C)` of a depth-two DAG. -/
def toDigraph {A B C : Type*} (G : DepthTwoDAG A B C) : Digraph (A ⊕ B ⊕ C) where
  Adj
    | Sum.inl a, Sum.inr (Sum.inl b) => G.edgeAB a b
    | Sum.inr (Sum.inl b), Sum.inr (Sum.inr c) => G.edgeBC b c
    | _, _ => False

@[simp] theorem toDigraph_adj_AB {A B C : Type*} (G : DepthTwoDAG A B C) (a : A) (b : B) :
    G.toDigraph.Adj (Sum.inl a) (Sum.inr (Sum.inl b)) ↔ G.edgeAB a b :=
  Iff.rfl

@[simp] theorem toDigraph_adj_BC {A B C : Type*} (G : DepthTwoDAG A B C) (b : B) (c : C) :
    G.toDigraph.Adj (Sum.inr (Sum.inl b)) (Sum.inr (Sum.inr c)) ↔ G.edgeBC b c :=
  Iff.rfl

@[simp] theorem toDigraph_adj_AA {A B C : Type*} (G : DepthTwoDAG A B C) (a₁ a₂ : A) :
    ¬ G.toDigraph.Adj (Sum.inl a₁) (Sum.inl a₂) := id

@[simp] theorem toDigraph_adj_AC {A B C : Type*} (G : DepthTwoDAG A B C) (a : A) (c : C) :
    ¬ G.toDigraph.Adj (Sum.inl a) (Sum.inr (Sum.inr c)) := id

@[simp] theorem toDigraph_adj_BA {A B C : Type*} (G : DepthTwoDAG A B C) (b : B) (a : A) :
    ¬ G.toDigraph.Adj (Sum.inr (Sum.inl b)) (Sum.inl a) := id

@[simp] theorem toDigraph_adj_BB {A B C : Type*} (G : DepthTwoDAG A B C) (b₁ b₂ : B) :
    ¬ G.toDigraph.Adj (Sum.inr (Sum.inl b₁)) (Sum.inr (Sum.inl b₂)) := id

@[simp] theorem toDigraph_adj_CA {A B C : Type*} (G : DepthTwoDAG A B C) (c : C) (a : A) :
    ¬ G.toDigraph.Adj (Sum.inr (Sum.inr c)) (Sum.inl a) := id

@[simp] theorem toDigraph_adj_CB {A B C : Type*} (G : DepthTwoDAG A B C) (c : C) (b : B) :
    ¬ G.toDigraph.Adj (Sum.inr (Sum.inr c)) (Sum.inr (Sum.inl b)) := id

@[simp] theorem toDigraph_adj_CC {A B C : Type*} (G : DepthTwoDAG A B C) (c₁ c₂ : C) :
    ¬ G.toDigraph.Adj (Sum.inr (Sum.inr c₁)) (Sum.inr (Sum.inr c₂)) := id

/-- Canonical `Cslib.LayeredDigraph` view of a depth-two DAG (`layer 0` on `A`, `layer 1` on `B`,
`layer 2` on `C`). -/
def toLayeredDigraph {A B C : Type*} (G : DepthTwoDAG A B C) :
    Cslib.LayeredDigraph (A ⊕ B ⊕ C) where
  Adj := G.toDigraph.Adj
  layer
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl _) => 1
    | Sum.inr (Sum.inr _) => 2
  layer_adj {u v} huv := by
    rcases u with a | (b | c) <;> rcases v with a' | (b' | c') <;> simp [toDigraph] at huv ⊢

/-- The induced depth-one bipartite subgraph `G[A ∪ B]`. -/
def topBipartite {A B C : Type*} (G : DepthTwoDAG A B C) : BipartiteDAG A B where
  edge := G.edgeAB

/-- The induced depth-one bipartite subgraph `G[B ∪ C]`. -/
def botBipartite {A B C : Type*} (G : DepthTwoDAG A B C) : BipartiteDAG B C where
  edge := G.edgeBC

/-- Strict non-degeneracy: every source `a ∈ A` has a successor in `B`, and every intermediate
vertex `b ∈ B` also has a successor in `C` (in addition to `b_has_pred` and `c_has_pred`). -/
def HasAllPositiveDegrees {A B C : Type*} (G : DepthTwoDAG A B C) : Prop :=
  (∀ a : A, ∃ b : B, G.edgeAB a b) ∧ (∀ b : B, ∃ c : C, G.edgeBC b c)

theorem hasAllPositiveDegrees_iff {A B C : Type*} {G : DepthTwoDAG A B C} :
    G.HasAllPositiveDegrees ↔
      (∀ a : A, ∃ b : B, G.edgeAB a b) ∧ (∀ b : B, ∃ c : C, G.edgeBC b c) :=
  Iff.rfl

/-- Weak connectivity of `G.toDigraph`: any two vertices are joined by an undirected path in the
symmetrized adjacency relation. -/
def IsWeaklyConnected {A B C : Type*} (G : DepthTwoDAG A B C) : Prop :=
  ∀ u v : A ⊕ B ⊕ C,
    Relation.ReflTransGen (fun x y => G.toDigraph.Adj x y ∨ G.toDigraph.Adj y x) u v

theorem isWeaklyConnected_iff {A B C : Type*} {G : DepthTwoDAG A B C} :
    G.IsWeaklyConnected ↔
      ∀ u v : A ⊕ B ⊕ C,
        Relation.ReflTransGen (fun x y => G.toDigraph.Adj x y ∨ G.toDigraph.Adj y x) u v :=
  Iff.rfl

/-- A schedule of a depth-two DAG is level-ordered if every source `a ∈ A` executes no later than
every intermediate vertex `b ∈ B`, and every `b ∈ B` executes no later than every sink `c ∈ C`. -/
def IsLevelOrdered {A B C : Type*} (σ : Schedule (A ⊕ B ⊕ C)) : Prop :=
  (∀ (a : A) (b : B), σ.time (Sum.inl a) ≤ σ.time (Sum.inr (Sum.inl b))) ∧
  (∀ (b : B) (c : C), σ.time (Sum.inr (Sum.inl b)) ≤ σ.time (Sum.inr (Sum.inr c)))

theorem isLevelOrdered_iff {A B C : Type*} {σ : Schedule (A ⊕ B ⊕ C)} :
    IsLevelOrdered σ ↔
      (∀ (a : A) (b : B), σ.time (Sum.inl a) ≤ σ.time (Sum.inr (Sum.inl b))) ∧
      (∀ (b : B) (c : C), σ.time (Sum.inr (Sum.inl b)) ≤ σ.time (Sum.inr (Sum.inr c))) :=
  Iff.rfl

/-- A natural schedule of a depth-two DAG (Definition 1, `paper.md:46`): an optimal feasible
schedule executing `A`, then `B`, then `C` in level order. -/
def IsNaturalSchedule {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (G : DepthTwoDAG A B C) (σ : Schedule (A ⊕ B ⊕ C)) : Prop :=
  IsOptimal G.toDigraph σ ∧ IsLevelOrdered σ

theorem isNaturalSchedule_iff {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    {G : DepthTwoDAG A B C} {σ : Schedule (A ⊕ B ⊕ C)} :
    G.IsNaturalSchedule σ ↔ IsOptimal G.toDigraph σ ∧ IsLevelOrdered σ :=
  Iff.rfl

end DepthTwoDAG

end Papers.arxiv_2203_15726
