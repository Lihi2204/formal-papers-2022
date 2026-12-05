module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: MohammadTaghi Hajiaghayi, MohammadReza
   Khani, Debmalya Panigrahi, Max Springer, "Online Algorithms for the Santa Claus Problem",
   arXiv:2210.07333, https://arxiv.org/abs/2210.07333. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.PMF
public import CslibFrontier.Probability.Product
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Order.CompleteLattice.Basic
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for the Online Santa Claus Problem

This module defines the offline and online Santa Claus problem from Hajiaghayi, Khani, Panigrahi,
and Springer, *"Online Algorithms for the Santa Claus Problem"* (`arXiv:2210.07333`, §1,
`main.tex:140-191`), including:

- Problem instances (`SantaClausInstance`) with item valuations in `[0, 1]`.
- Fractional allocations (`IsFracAlloc`), simplex allocations (`IsSimplexAlloc`), integral
  allocations (`Fin m → Option (Fin n)`), agent utilities (`agentValue`), max-min objective
  (`minAgentValue`), and fractional/integral offline optima (`optFrac`, `optInt`).
- Causal deterministic online fractional algorithms (`OnlineFracAlg`), randomized online
  fractional algorithms (`OnlineRandFracAlg`), and behavioral randomized online integral
  algorithms (`OnlineRandIntAlg`), together with their adversarial and random-order expected
  objectives and concavity dominance by expected fractional allocations.

## Main definitions

- `Papers.arxiv_2210_07333.SantaClausInstance`
- `Papers.arxiv_2210_07333.IsFracAlloc`, `Papers.arxiv_2210_07333.IsSimplexAlloc`
- `Papers.arxiv_2210_07333.agentValue`, `Papers.arxiv_2210_07333.minAgentValue`
- `Papers.arxiv_2210_07333.optFrac`, `Papers.arxiv_2210_07333.optInt`
- `Papers.arxiv_2210_07333.OnlineFracAlg`, `Papers.arxiv_2210_07333.OnlineRandFracAlg`,
  `Papers.arxiv_2210_07333.OnlineRandIntAlg`

## Main results

- `Papers.arxiv_2210_07333.exists_optFrac_attained`,
  `Papers.arxiv_2210_07333.exists_optInt_attained`
- `Papers.arxiv_2210_07333.OnlineRandFracAlg.expectedVal_le_expectedAlloc`
- `Papers.arxiv_2210_07333.OnlineRandIntAlg.expectedVal_le_expectedAlloc`
- `Papers.arxiv_2210_07333.OnlineRandIntAlg.runPMF_eq_pi`
-/

public section

namespace Papers.arxiv_2210_07333

open Finset

/-! ### Instances and Allocations -/

/-- An instance of the Santa Claus problem with `m` items and `n` agents, where agent `i` assigns
valuation `val t i ∈ [0, 1]` to item `t` (`main.tex:176-191`). -/
@[ext]
structure SantaClausInstance (m n : ℕ) where
  /-- Valuation of item `t` for agent `i`. -/
  val : Fin m → Fin n → ℝ
  /-- All item valuations lie in `[0, 1]`. -/
  val_mem : ∀ t i, val t i ∈ Set.Icc (0 : ℝ) 1

namespace SantaClausInstance

variable {m n : ℕ}

/-- Every item valuation in a Santa Claus instance is nonnegative. -/
theorem val_nonneg (inst : SantaClausInstance m n) (t : Fin m) (i : Fin n) :
    0 ≤ inst.val t i :=
  (inst.val_mem t i).1

/-- Every item valuation in a Santa Claus instance is at most `1`. -/
theorem val_le_one (inst : SantaClausInstance m n) (t : Fin m) (i : Fin n) :
    inst.val t i ≤ 1 :=
  (inst.val_mem t i).2

/-- Reorder the arriving items of a Santa Claus instance by a permutation `π`
(random-order input model, `main.tex:180-182`). -/
def permute (inst : SantaClausInstance m n) (π : Equiv.Perm (Fin m)) :
    SantaClausInstance m n where
  val t i := inst.val (π t) i
  val_mem t i := inst.val_mem (π t) i

@[simp]
theorem permute_val (inst : SantaClausInstance m n) (π : Equiv.Perm (Fin m))
    (t : Fin m) (i : Fin n) :
    (inst.permute π).val t i = inst.val (π t) i := by
  rfl

@[simp]
theorem permute_one (inst : SantaClausInstance m n) :
    inst.permute 1 = inst := by
  ext t i
  rfl

@[simp]
theorem permute_mul (inst : SantaClausInstance m n) (π σ : Equiv.Perm (Fin m)) :
    (inst.permute π).permute σ = inst.permute (π * σ) := by
  ext t i
  rfl

end SantaClausInstance

/-- A valid fractional allocation assigns nonnegative fractions to each agent summing to at most
`1` for every item (`main.tex:141-143`, `186`). -/
def IsFracAlloc (m n : ℕ) (x : Fin m → Fin n → ℝ) : Prop :=
  ∀ t, (∀ i, 0 ≤ x t i) ∧ ∑ i, x t i ≤ 1

/-- A simplex fractional allocation allocates every item completely across the `n` agents
(`x t ∈ Δⁿ`, `main.tex:307`). -/
def IsSimplexAlloc (m n : ℕ) (x : Fin m → Fin n → ℝ) : Prop :=
  ∀ t, (∀ i, 0 ≤ x t i) ∧ ∑ i, x t i = 1

theorem IsFracAlloc.nonneg {m n : ℕ} {x : Fin m → Fin n → ℝ}
    (hx : IsFracAlloc m n x) (t : Fin m) (i : Fin n) : 0 ≤ x t i :=
  (hx t).1 i

theorem IsFracAlloc.sum_le_one {m n : ℕ} {x : Fin m → Fin n → ℝ}
    (hx : IsFracAlloc m n x) (t : Fin m) : ∑ i, x t i ≤ 1 :=
  (hx t).2

theorem IsFracAlloc.le_one {m n : ℕ} {x : Fin m → Fin n → ℝ}
    (hx : IsFracAlloc m n x) (t : Fin m) (i : Fin n) : x t i ≤ 1 := by
  calc x t i ≤ ∑ j, x t j :=
        Finset.single_le_sum (fun j _ ↦ hx.nonneg t j) (Finset.mem_univ i)
    _ ≤ 1 := hx.sum_le_one t

theorem IsFracAlloc.mem_Icc {m n : ℕ} {x : Fin m → Fin n → ℝ}
    (hx : IsFracAlloc m n x) (t : Fin m) (i : Fin n) : x t i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨hx.nonneg t i, hx.le_one t i⟩

theorem IsSimplexAlloc.toIsFracAlloc {m n : ℕ} {x : Fin m → Fin n → ℝ}
    (hx : IsSimplexAlloc m n x) : IsFracAlloc m n x :=
  fun t ↦ ⟨(hx t).1, (hx t).2.le⟩

theorem isFracAlloc_zero (m n : ℕ) : IsFracAlloc m n (fun _ _ ↦ 0) :=
  fun _ ↦ ⟨fun _ ↦ le_rfl, by simp⟩

theorem IsFracAlloc.comp_perm {m n : ℕ} {x : Fin m → Fin n → ℝ}
    (hx : IsFracAlloc m n x) (π : Equiv.Perm (Fin m)) :
    IsFracAlloc m n (fun t ↦ x (π t)) :=
  fun t ↦ hx (π t)

/-- Convert an integral allocation `a : Fin m → Option (Fin n)` (assigning item `t` to `some i`
or leaving it unallocated as `none`) into its `{0, 1}`-valued fractional indicator. -/
def intAllocToFrac {m n : ℕ} (a : Fin m → Option (Fin n)) (t : Fin m) (i : Fin n) : ℝ :=
  if a t = some i then 1 else 0

theorem intAllocToFrac_eq_ite {m n : ℕ} (a : Fin m → Option (Fin n)) (t : Fin m) (i : Fin n) :
    intAllocToFrac a t i = if a t = some i then 1 else 0 := by
  rfl

/-- Every integral allocation yields a valid fractional allocation. -/
theorem isFracAlloc_intAllocToFrac {m n : ℕ} (a : Fin m → Option (Fin n)) :
    IsFracAlloc m n (intAllocToFrac a) := by
  intro t
  refine ⟨fun i ↦ ?_, ?_⟩
  · unfold intAllocToFrac
    split_ifs <;> norm_num
  · cases h : a t with
    | none =>
      simp [intAllocToFrac, h]
    | some j =>
      simp [intAllocToFrac, h]

/-! ### Objective Value and Offline Optima -/

/-- Total valuation received by agent `i` under fractional allocation `x` (`main.tex:141, 190`). -/
def agentValue {m n : ℕ} (inst : SantaClausInstance m n) (x : Fin m → Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ t : Fin m, inst.val t i * x t i

theorem agentValue_eq_sum {m n : ℕ} (inst : SantaClausInstance m n) (x : Fin m → Fin n → ℝ)
    (i : Fin n) :
    agentValue inst x i = ∑ t : Fin m, inst.val t i * x t i := by
  rfl

theorem agentValue_nonneg {m n : ℕ} (inst : SantaClausInstance m n) {x : Fin m → Fin n → ℝ}
    (hx : IsFracAlloc m n x) (i : Fin n) : 0 ≤ agentValue inst x i :=
  Finset.sum_nonneg fun t _ ↦ mul_nonneg (inst.val_nonneg t i) (hx.nonneg t i)

theorem agentValue_le_card {m n : ℕ} (inst : SantaClausInstance m n) {x : Fin m → Fin n → ℝ}
    (hx : IsFracAlloc m n x) (i : Fin n) : agentValue inst x i ≤ m := by
  calc agentValue inst x i
      ≤ ∑ _t : Fin m, (1 : ℝ) := Finset.sum_le_sum fun t _ ↦ by
        have h1 : inst.val t i * x t i ≤ 1 * 1 :=
          mul_le_mul (inst.val_le_one t i) (hx.le_one t i) (hx.nonneg t i) zero_le_one
        simpa using h1
    _ = m := by simp

theorem agentValue_permute {m n : ℕ} (inst : SantaClausInstance m n) (x : Fin m → Fin n → ℝ)
    (π : Equiv.Perm (Fin m)) (i : Fin n) :
    agentValue (inst.permute π) (fun t ↦ x (π t)) i = agentValue inst x i := by
  unfold agentValue
  simpa using Equiv.sum_comp π (fun t ↦ inst.val t i * x t i)

theorem agentValue_intAllocToFrac {m n : ℕ} (inst : SantaClausInstance m n)
    (a : Fin m → Option (Fin n)) (i : Fin n) :
    agentValue inst (intAllocToFrac a) i =
      ∑ t : Fin m, if a t = some i then inst.val t i else 0 := by
  unfold agentValue intAllocToFrac
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  split_ifs <;> simp

/-- Max-min Santa Claus objective: minimum total valuation across all `n` agents
(`main.tex:141, 190`). -/
def minAgentValue {m n : ℕ} [NeZero n] (inst : SantaClausInstance m n)
    (x : Fin m → Fin n → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (agentValue inst x)

theorem minAgentValue_eq_inf' {m n : ℕ} [NeZero n] (inst : SantaClausInstance m n)
    (x : Fin m → Fin n → ℝ) :
    minAgentValue inst x = Finset.univ.inf' Finset.univ_nonempty (agentValue inst x) := by
  rfl

theorem minAgentValue_le {m n : ℕ} [NeZero n] (inst : SantaClausInstance m n)
    (x : Fin m → Fin n → ℝ) (i : Fin n) :
    minAgentValue inst x ≤ agentValue inst x i :=
  Finset.inf'_le (agentValue inst x) (Finset.mem_univ i)

theorem le_minAgentValue {m n : ℕ} [NeZero n] (inst : SantaClausInstance m n)
    (x : Fin m → Fin n → ℝ) {r : ℝ} (h : ∀ i, r ≤ agentValue inst x i) :
    r ≤ minAgentValue inst x :=
  (Finset.le_inf'_iff Finset.univ_nonempty (agentValue inst x)).mpr fun i _ ↦ h i

theorem minAgentValue_nonneg {m n : ℕ} [NeZero n] (inst : SantaClausInstance m n)
    {x : Fin m → Fin n → ℝ} (hx : IsFracAlloc m n x) :
    0 ≤ minAgentValue inst x :=
  le_minAgentValue inst x fun i ↦ agentValue_nonneg inst hx i

theorem minAgentValue_le_card {m n : ℕ} [NeZero n] (inst : SantaClausInstance m n)
    {x : Fin m → Fin n → ℝ} (hx : IsFracAlloc m n x) :
    minAgentValue inst x ≤ m :=
  (minAgentValue_le inst x 0).trans (agentValue_le_card inst hx 0)

theorem minAgentValue_permute {m n : ℕ} [NeZero n] (inst : SantaClausInstance m n)
    (x : Fin m → Fin n → ℝ) (π : Equiv.Perm (Fin m)) :
    minAgentValue (inst.permute π) (fun t ↦ x (π t)) = minAgentValue inst x := by
  unfold minAgentValue
  congr 1
  ext i
  exact agentValue_permute inst x π i

/-- Offline optimal fractional Santa Claus value (`main.tex:188`). -/
noncomputable def optFrac {m n : ℕ} [NeZero n] (inst : SantaClausInstance m n) : ℝ :=
  sSup { r : ℝ | ∃ x, IsFracAlloc m n x ∧ r = minAgentValue inst x }

/-- Offline optimal integral Santa Claus value (`main.tex:141-143`). -/
noncomputable def optInt {m n : ℕ} [NeZero n] (inst : SantaClausInstance m n) : ℝ :=
  sSup { r : ℝ | ∃ a : Fin m → Option (Fin n), r = minAgentValue inst (intAllocToFrac a) }

private theorem bddAbove_fracVals {m n : ℕ} [NeZero n] (inst : SantaClausInstance m n) :
    BddAbove { r : ℝ | ∃ x, IsFracAlloc m n x ∧ r = minAgentValue inst x } :=
  ⟨m, fun _ ⟨_, hx, hr⟩ ↦ hr ▸ minAgentValue_le_card inst hx⟩

private theorem nonempty_fracVals {m n : ℕ} [NeZero n] (inst : SantaClausInstance m n) :
    { r : ℝ | ∃ x, IsFracAlloc m n x ∧ r = minAgentValue inst x }.Nonempty :=
  ⟨minAgentValue inst (fun _ _ ↦ 0), fun _ _ ↦ 0, isFracAlloc_zero m n, rfl⟩

/-- Any valid fractional allocation achieves objective at most `optFrac`. -/
theorem le_optFrac {m n : ℕ} [NeZero n] (inst : SantaClausInstance m n)
    {x : Fin m → Fin n → ℝ} (hx : IsFracAlloc m n x) :
    minAgentValue inst x ≤ optFrac inst :=
  le_csSup (bddAbove_fracVals inst) ⟨x, hx, rfl⟩

/-- Upper bound on `optFrac` from a uniform upper bound over all valid fractional allocations. -/
theorem optFrac_le {m n : ℕ} [NeZero n] (inst : SantaClausInstance m n) {r : ℝ}
    (h : ∀ x, IsFracAlloc m n x → minAgentValue inst x ≤ r) :
    optFrac inst ≤ r :=
  csSup_le (nonempty_fracVals inst) fun _ ⟨x, hx, hs⟩ ↦ hs ▸ h x hx

/-- The fractional optimum is always nonnegative. -/
theorem optFrac_nonneg {m n : ℕ} [NeZero n] (inst : SantaClausInstance m n) :
    0 ≤ optFrac inst :=
  (minAgentValue_nonneg inst (isFracAlloc_zero m n)).trans
    (le_optFrac inst (isFracAlloc_zero m n))

/-- Reordering the items does not change `optFrac`. -/
theorem optFrac_permute {m n : ℕ} [NeZero n] (inst : SantaClausInstance m n)
    (π : Equiv.Perm (Fin m)) :
    optFrac (inst.permute π) = optFrac inst := by
  apply le_antisymm
  · refine optFrac_le (inst.permute π) fun x hx ↦ ?_
    have h1 : minAgentValue (inst.permute π) x =
        minAgentValue inst (fun t ↦ x (π.symm t)) := by
      have := minAgentValue_permute inst (fun t ↦ x (π.symm t)) π
      simpa using this
    rw [h1]
    exact le_optFrac inst (hx.comp_perm π.symm)
  · refine optFrac_le inst fun x hx ↦ ?_
    rw [← minAgentValue_permute inst x π]
    exact le_optFrac (inst.permute π) (hx.comp_perm π)

private theorem isCompact_isFracAlloc (m n : ℕ) :
    IsCompact { x : Fin m → Fin n → ℝ | IsFracAlloc m n x } := by
  have hsub : { x : Fin m → Fin n → ℝ | IsFracAlloc m n x } ⊆
      Set.pi Set.univ fun _ : Fin m ↦ Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1 := by
    intro x hx t _ i _
    exact hx.mem_Icc t i
  have hcomp : IsCompact
      (Set.pi Set.univ fun _ : Fin m ↦ Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hclosed : IsClosed { x : Fin m → Fin n → ℝ | IsFracAlloc m n x } := by
    have heq : { x : Fin m → Fin n → ℝ | IsFracAlloc m n x } =
        (⋂ t : Fin m, ⋂ i : Fin n, { x | 0 ≤ x t i }) ∩
        (⋂ t : Fin m, { x | ∑ i : Fin n, x t i ≤ 1 }) := by
      ext x
      simp [IsFracAlloc, forall_and]
    rw [heq]
    refine IsClosed.inter ?_ ?_
    · exact isClosed_iInter fun t ↦ isClosed_iInter fun i ↦
        isClosed_le continuous_const ((continuous_apply i).comp (continuous_apply t))
    · exact isClosed_iInter fun t ↦
        isClosed_le (by fun_prop) continuous_const
  exact hcomp.of_isClosed_subset hclosed hsub

private theorem continuous_minAgentValue {m n : ℕ} [NeZero n] (inst : SantaClausInstance m n) :
    Continuous (fun x : Fin m → Fin n → ℝ ↦ minAgentValue inst x) := by
  have haux : ∀ (s : Finset (Fin n)) (hs : s.Nonempty),
      Continuous (fun x : Fin m → Fin n → ℝ ↦ s.inf' hs (agentValue inst x)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro hs; exact (Finset.not_nonempty_empty hs).elim
    | @insert a s ha ih =>
      intro _
      have hcontA : Continuous (fun x : Fin m → Fin n → ℝ ↦ agentValue inst x a) := by
        unfold agentValue
        fun_prop
      by_cases hs : s.Nonempty
      · have heq : (fun x ↦ (insert a s).inf' (Finset.insert_nonempty a s) (agentValue inst x)) =
            (fun x ↦ min (agentValue inst x a) (s.inf' hs (agentValue inst x))) := by
          ext x
          exact Finset.inf'_insert hs (agentValue inst x)
        rw [heq]
        exact hcontA.min (ih hs)
      · obtain rfl : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
        simpa [Finset.inf'_singleton] using hcontA
  exact haux Finset.univ Finset.univ_nonempty

/-- Every Santa Claus instance has a fractional allocation attaining `optFrac`. -/
theorem exists_optFrac_attained {m n : ℕ} [NeZero n] (inst : SantaClausInstance m n) :
    ∃ x, IsFracAlloc m n x ∧ minAgentValue inst x = optFrac inst := by
  have hne : { x : Fin m → Fin n → ℝ | IsFracAlloc m n x }.Nonempty :=
    ⟨fun _ _ ↦ 0, isFracAlloc_zero m n⟩
  obtain ⟨x, hx, hmax⟩ := (isCompact_isFracAlloc m n).exists_isMaxOn hne
    (continuous_minAgentValue inst).continuousOn
  refine ⟨x, hx, le_antisymm (le_optFrac inst hx) ?_⟩
  exact optFrac_le inst fun y hy ↦ hmax hy

private theorem bddAbove_intVals {m n : ℕ} [NeZero n] (inst : SantaClausInstance m n) :
    BddAbove { r : ℝ | ∃ a : Fin m → Option (Fin n), r = minAgentValue inst (intAllocToFrac a) } :=
  ⟨m, fun _ ⟨a, hr⟩ ↦ hr ▸ minAgentValue_le_card inst (isFracAlloc_intAllocToFrac a)⟩

private theorem nonempty_intVals {m n : ℕ} [NeZero n] (inst : SantaClausInstance m n) :
    { r : ℝ | ∃ a : Fin m → Option (Fin n), r = minAgentValue inst (intAllocToFrac a) }.Nonempty :=
  ⟨minAgentValue inst (intAllocToFrac (fun _ ↦ none)), fun _ ↦ none, rfl⟩

/-- Any integral allocation achieves objective at most `optInt`. -/
theorem le_optInt {m n : ℕ} [NeZero n] (inst : SantaClausInstance m n)
    (a : Fin m → Option (Fin n)) :
    minAgentValue inst (intAllocToFrac a) ≤ optInt inst :=
  le_csSup (bddAbove_intVals inst) ⟨a, rfl⟩

/-- Upper bound on `optInt` from a uniform upper bound over all integral allocations. -/
theorem optInt_le {m n : ℕ} [NeZero n] (inst : SantaClausInstance m n) {r : ℝ}
    (h : ∀ a : Fin m → Option (Fin n), minAgentValue inst (intAllocToFrac a) ≤ r) :
    optInt inst ≤ r :=
  csSup_le (nonempty_intVals inst) fun _ ⟨a, hs⟩ ↦ hs ▸ h a

/-- The integral optimum is always nonnegative. -/
theorem optInt_nonneg {m n : ℕ} [NeZero n] (inst : SantaClausInstance m n) :
    0 ≤ optInt inst :=
  (minAgentValue_nonneg inst (isFracAlloc_intAllocToFrac (fun _ ↦ none))).trans
    (le_optInt inst (fun _ ↦ none))

/-- The integral optimum is at most the fractional optimum. -/
theorem optInt_le_optFrac {m n : ℕ} [NeZero n] (inst : SantaClausInstance m n) :
    optInt inst ≤ optFrac inst :=
  optInt_le inst fun a ↦ le_optFrac inst (isFracAlloc_intAllocToFrac a)

/-- Every Santa Claus instance has an integral allocation attaining `optInt`. -/
theorem exists_optInt_attained {m n : ℕ} [NeZero n] (inst : SantaClausInstance m n) :
    ∃ a : Fin m → Option (Fin n), minAgentValue inst (intAllocToFrac a) = optInt inst := by
  obtain ⟨a, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m → Option (Fin n)))
    (fun a ↦ minAgentValue inst (intAllocToFrac a)) Finset.univ_nonempty
  exact ⟨a, le_antisymm (le_optInt inst a) (optInt_le inst fun b ↦ hmax b (Finset.mem_univ b))⟩

/-- Reordering the items does not change `optInt`. -/
theorem optInt_permute {m n : ℕ} [NeZero n] (inst : SantaClausInstance m n)
    (π : Equiv.Perm (Fin m)) :
    optInt (inst.permute π) = optInt inst := by
  apply le_antisymm
  · refine optInt_le (inst.permute π) fun a ↦ ?_
    have hcomp : intAllocToFrac a = fun t ↦ intAllocToFrac (fun s ↦ a (π.symm s)) (π t) := by
      funext t i
      simp [intAllocToFrac]
    rw [hcomp, minAgentValue_permute]
    exact le_optInt inst (fun s ↦ a (π.symm s))
  · refine optInt_le inst fun a ↦ ?_
    have hcomp : intAllocToFrac (fun t ↦ a (π t)) = fun t ↦ intAllocToFrac a (π t) := by
      funext t i
      rfl
    rw [← minAgentValue_permute inst (intAllocToFrac a) π, ← hcomp]
    exact le_optInt (inst.permute π) (fun t ↦ a (π t))

/-! ### Causal Online Algorithms -/

/-- The prefix `(v 0, …, v t)` observed by an online algorithm at arrival step `t`. -/
def streamPrefix {m n : ℕ} (v : Fin m → Fin n → ℝ) (t : Fin m) :
    Fin (t.val + 1) → Fin n → ℝ :=
  fun s ↦ v ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.succ_le_of_lt t.isLt)⟩

theorem streamPrefix_apply {m n : ℕ} (v : Fin m → Fin n → ℝ) (t : Fin m) (s : Fin (t.val + 1)) :
    streamPrefix v t s = v ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.succ_le_of_lt t.isLt)⟩ := by
  rfl

theorem streamPrefix_eq_of_eq {m n : ℕ} {v v' : Fin m → Fin n → ℝ} {t : Fin m}
    (h : ∀ s : Fin m, s.val ≤ t.val → v s = v' s) :
    streamPrefix v t = streamPrefix v' t := by
  funext s
  exact h ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.succ_le_of_lt t.isLt)⟩
    (Nat.le_of_lt_succ s.isLt)

/-- A deterministic causal online fractional algorithm for `m` items and `n` agents: at arrival
step `t`, the allocation depends strictly on the observed valuation prefix `v₀, …, vₜ`. -/
@[ext]
structure OnlineFracAlg (m n : ℕ) where
  /-- Allocation vector for item `t` given the prefix `v₀, …, vₜ`. -/
  alloc : (t : Fin m) → (Fin (t.val + 1) → Fin n → ℝ) → (Fin n → ℝ)
  /-- Every allocated fraction is nonnegative. -/
  alloc_nonneg : ∀ t hist i, 0 ≤ alloc t hist i
  /-- At most one unit of each item is allocated. -/
  sum_alloc_le_one : ∀ t hist, ∑ i, alloc t hist i ≤ 1

namespace OnlineFracAlg

variable {m n : ℕ}

/-- Run a deterministic online fractional algorithm on an arrival stream `v`. -/
def run (alg : OnlineFracAlg m n) (v : Fin m → Fin n → ℝ) : Fin m → Fin n → ℝ :=
  fun t ↦ alg.alloc t (streamPrefix v t)

theorem run_eq (alg : OnlineFracAlg m n) (v : Fin m → Fin n → ℝ) (t : Fin m) :
    alg.run v t = alg.alloc t (streamPrefix v t) := by
  rfl

theorem isFracAlloc_run (alg : OnlineFracAlg m n) (v : Fin m → Fin n → ℝ) :
    IsFracAlloc m n (alg.run v) :=
  fun t ↦ ⟨alg.alloc_nonneg t _, alg.sum_alloc_le_one t _⟩

theorem run_eq_of_prefix_eq (alg : OnlineFracAlg m n) {v v' : Fin m → Fin n → ℝ} {t : Fin m}
    (h : ∀ s : Fin m, s.val ≤ t.val → v s = v' s) :
    alg.run v t = alg.run v' t := by
  unfold run
  rw [streamPrefix_eq_of_eq h]

/-- Objective value achieved by `alg` on a fixed adversarial input sequence `inst`. -/
def valOn [NeZero n] (alg : OnlineFracAlg m n) (inst : SantaClausInstance m n) : ℝ :=
  minAgentValue inst (alg.run inst.val)

theorem valOn_eq [NeZero n] (alg : OnlineFracAlg m n) (inst : SantaClausInstance m n) :
    alg.valOn inst = minAgentValue inst (alg.run inst.val) := by
  rfl

theorem valOn_nonneg [NeZero n] (alg : OnlineFracAlg m n) (inst : SantaClausInstance m n) :
    0 ≤ alg.valOn inst :=
  minAgentValue_nonneg inst (alg.isFracAlloc_run inst.val)

/-- Expected objective value achieved by `alg` under uniform random arrival order
(`main.tex:180-182`). -/
noncomputable def expectedValRandomOrder [NeZero n] (alg : OnlineFracAlg m n)
    (inst : SantaClausInstance m n) : ℝ :=
  (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ *
    ∑ π : Equiv.Perm (Fin m), alg.valOn (inst.permute π)

theorem expectedValRandomOrder_eq [NeZero n] (alg : OnlineFracAlg m n)
    (inst : SantaClausInstance m n) :
    alg.expectedValRandomOrder inst =
      (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ *
        ∑ π : Equiv.Perm (Fin m), alg.valOn (inst.permute π) := by
  rfl

theorem expectedValRandomOrder_nonneg [NeZero n] (alg : OnlineFracAlg m n)
    (inst : SantaClausInstance m n) :
    0 ≤ alg.expectedValRandomOrder inst := by
  unfold expectedValRandomOrder
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun π _ ↦ alg.valOn_nonneg (inst.permute π))

end OnlineFracAlg

/-- A randomized causal online fractional algorithm over a finite sample space `Ω` of internal
random coins. -/
@[ext]
structure OnlineRandFracAlg (Ω : Type*) [Fintype Ω] (m n : ℕ) where
  /-- Probability distribution over internal random coins. -/
  seedDist : PMF Ω
  /-- Causal online fractional algorithm selected for each coin outcome. -/
  strategy : Ω → OnlineFracAlg m n

namespace OnlineRandFracAlg

variable {Ω : Type*} [Fintype Ω] {m n : ℕ}

/-- The deterministic causal online algorithm obtained by taking the expectation of `alg` over
its internal randomness. -/
noncomputable def expectedAlloc (alg : OnlineRandFracAlg Ω m n) : OnlineFracAlg m n where
  alloc t hist i := ∑ ω : Ω, (alg.seedDist ω).toReal * (alg.strategy ω).alloc t hist i
  alloc_nonneg t hist i :=
    Finset.sum_nonneg fun ω _ ↦ mul_nonneg ENNReal.toReal_nonneg
      ((alg.strategy ω).alloc_nonneg t hist i)
  sum_alloc_le_one t hist := by
    calc ∑ i : Fin n, ∑ ω : Ω, (alg.seedDist ω).toReal * (alg.strategy ω).alloc t hist i
        = ∑ ω : Ω, (alg.seedDist ω).toReal * ∑ i : Fin n, (alg.strategy ω).alloc t hist i := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ω _ ↦ ?_
          rw [Finset.mul_sum]
      _ ≤ ∑ ω : Ω, (alg.seedDist ω).toReal * 1 :=
          Finset.sum_le_sum fun ω _ ↦
            mul_le_mul_of_nonneg_left ((alg.strategy ω).sum_alloc_le_one t hist)
              ENNReal.toReal_nonneg
      _ = 1 := by
          simp [Cslib.Probability.PMF.sum_toReal]

/-- Expected Santa Claus objective of a randomized fractional algorithm on an adversarial
instance `inst`. -/
noncomputable def expectedVal [NeZero n] (alg : OnlineRandFracAlg Ω m n)
    (inst : SantaClausInstance m n) : ℝ :=
  ∑ ω : Ω, (alg.seedDist ω).toReal * (alg.strategy ω).valOn inst

/-- Expected Santa Claus objective of a randomized fractional algorithm under uniform random
arrival order. -/
noncomputable def expectedValRandomOrder [NeZero n] (alg : OnlineRandFracAlg Ω m n)
    (inst : SantaClausInstance m n) : ℝ :=
  (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ *
    ∑ π : Equiv.Perm (Fin m), alg.expectedVal (inst.permute π)

/-- By concavity of `min`, the expected value of a randomized online fractional algorithm is
bounded above by the value of its deterministic expected fractional allocation. -/
theorem expectedVal_le_expectedAlloc [NeZero n] (alg : OnlineRandFracAlg Ω m n)
    (inst : SantaClausInstance m n) :
    alg.expectedVal inst ≤ alg.expectedAlloc.valOn inst := by
  unfold expectedVal OnlineFracAlg.valOn
  refine le_minAgentValue inst _ fun i ↦ ?_
  calc ∑ ω : Ω, (alg.seedDist ω).toReal * (alg.strategy ω).valOn inst
      ≤ ∑ ω : Ω, (alg.seedDist ω).toReal * agentValue inst ((alg.strategy ω).run inst.val) i :=
        Finset.sum_le_sum fun ω _ ↦
          mul_le_mul_of_nonneg_left (minAgentValue_le inst _ i) ENNReal.toReal_nonneg
    _ = agentValue inst (alg.expectedAlloc.run inst.val) i := by
        simp only [agentValue, OnlineFracAlg.run, expectedAlloc, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        ring

/-- Concavity dominance in the random-order arrival model. -/
theorem expectedValRandomOrder_le_expectedAlloc [NeZero n] (alg : OnlineRandFracAlg Ω m n)
    (inst : SantaClausInstance m n) :
    alg.expectedValRandomOrder inst ≤ alg.expectedAlloc.expectedValRandomOrder inst := by
  unfold expectedValRandomOrder OnlineFracAlg.expectedValRandomOrder
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  exact Finset.sum_le_sum fun π _ ↦ alg.expectedVal_le_expectedAlloc (inst.permute π)

end OnlineRandFracAlg

/-- A behavioral randomized causal online integral algorithm: at each arrival step `t`, given the
valuation prefix `v₀, …, vₜ` and previous integral assignments `a₀, …, a_{t-1}`, it samples an
assignment in `Option (Fin n)`. -/
@[ext]
structure OnlineRandIntAlg (m n : ℕ) where
  /-- Conditional distribution for assigning item `t` given past valuations and decisions. -/
  step : (t : Fin m) → (Fin (t.val + 1) → Fin n → ℝ) →
    (Fin t.val → Option (Fin n)) → PMF (Option (Fin n))

namespace OnlineRandIntAlg

variable {m n : ℕ}

/-- Prefix execution distribution of an online integral algorithm over the first `k` arrivals. -/
noncomputable def runPrefixPMF (alg : OnlineRandIntAlg m n) :
    (k : ℕ) → k ≤ m → (Fin m → Fin n → ℝ) → PMF (Fin k → Option (Fin n))
  | 0, _, _ => PMF.pure Fin.elim0
  | k + 1, hk, v =>
    (alg.runPrefixPMF k (Nat.le_of_succ_le hk) v).bind fun past ↦
      (alg.step ⟨k, hk⟩ (streamPrefix v ⟨k, hk⟩) past).map
        (Fin.snoc (α := fun _ ↦ Option (Fin n)) past)

/-- Full execution distribution of an online integral algorithm on arrival stream `v`. -/
noncomputable def runPMF (alg : OnlineRandIntAlg m n) (v : Fin m → Fin n → ℝ) :
    PMF (Fin m → Option (Fin n)) :=
  alg.runPrefixPMF m le_rfl v

private theorem runPrefixPMF_eq_of_prefix_eq (alg : OnlineRandIntAlg m n) :
    ∀ (k : ℕ) (hk : k ≤ m) {v v' : Fin m → Fin n → ℝ},
      (∀ s : Fin m, s.val < k → v s = v' s) →
      alg.runPrefixPMF k hk v = alg.runPrefixPMF k hk v'
  | 0, _, _, _, _ => rfl
  | k + 1, hk, v, v', h => by
    unfold runPrefixPMF
    have hprev : alg.runPrefixPMF k (Nat.le_of_succ_le hk) v =
        alg.runPrefixPMF k (Nat.le_of_succ_le hk) v' :=
      runPrefixPMF_eq_of_prefix_eq alg k (Nat.le_of_succ_le hk) fun s hs ↦
        h s (Nat.lt_succ_of_lt hs)
    have hpref : streamPrefix v ⟨k, hk⟩ = streamPrefix v' ⟨k, hk⟩ :=
      streamPrefix_eq_of_eq fun s hs ↦ h s (Nat.lt_succ_of_le hs)
    rw [hprev, hpref]

private theorem runPrefixPMF_map_castLE (alg : OnlineRandIntAlg m n) :
    ∀ (k : ℕ) (hk : k ≤ m) (j : ℕ) (hj : j ≤ k) (v : Fin m → Fin n → ℝ),
      (alg.runPrefixPMF k hk v).map (fun a (s : Fin j) ↦ a (Fin.castLE hj s)) =
        alg.runPrefixPMF j (hj.trans hk) v
  | 0, hk, j, hj, v => by
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
    simp [runPrefixPMF]
  | k + 1, hk, j, hj, v => by
    by_cases hjeq : j = k + 1
    · subst hjeq
      have hid : (fun (a : Fin (k + 1) → Option (Fin n)) (s : Fin (k + 1)) ↦
          a (Fin.castLE hj s)) = id := rfl
      rw [hid, PMF.map_id]
    · have hjle : j ≤ k := Nat.le_of_lt_succ (lt_of_le_of_ne hj hjeq)
      have hstep : (alg.runPrefixPMF (k + 1) hk v).map
            (fun a (s : Fin k) ↦ a (Fin.castLE (Nat.le_succ k) s)) =
          alg.runPrefixPMF k (Nat.le_of_succ_le hk) v := by
        conv_lhs => unfold runPrefixPMF
        rw [PMF.map_bind]
        have hinner : ∀ past : Fin k → Option (Fin n),
            ((alg.step ⟨k, hk⟩ (streamPrefix v ⟨k, hk⟩) past).map
              (Fin.snoc (α := fun _ ↦ Option (Fin n)) past)).map
              (fun a (s : Fin k) ↦ a (Fin.castLE (Nat.le_succ k) s)) = PMF.pure past := by
          intro past
          rw [PMF.map_comp]
          have hconst : ((fun a (s : Fin k) ↦ a (Fin.castLE (Nat.le_succ k) s)) ∘
              Fin.snoc (α := fun _ ↦ Option (Fin n)) past) = fun _ ↦ past := by
            funext opt s
            change Fin.snoc (α := fun _ ↦ Option (Fin n)) past opt s.castSucc = past s
            simp [Fin.snoc_castSucc]
          rw [hconst]
          exact PMF.map_const _ _
        simp_rw [hinner]
        exact PMF.bind_pure _
      calc (alg.runPrefixPMF (k + 1) hk v).map (fun a (s : Fin j) ↦ a (Fin.castLE hj s))
          = ((alg.runPrefixPMF (k + 1) hk v).map
              (fun a (s : Fin k) ↦ a (Fin.castLE (Nat.le_succ k) s))).map
              (fun a (s : Fin j) ↦ a (Fin.castLE hjle s)) := by
            rw [PMF.map_comp]
            rfl
        _ = (alg.runPrefixPMF k (Nat.le_of_succ_le hk) v).map
              (fun a (s : Fin j) ↦ a (Fin.castLE hjle s)) := by rw [hstep]
        _ = alg.runPrefixPMF j (hj.trans hk) v :=
            runPrefixPMF_map_castLE alg k (Nat.le_of_succ_le hk) j hjle v

/-- Marginal distribution of the assignment at step `t`, computed solely from the prefix
`v₀, …, vₜ`. -/
noncomputable def marginalAtPrefix (alg : OnlineRandIntAlg m n) (t : Fin m)
    (hist : Fin (t.val + 1) → Fin n → ℝ) : PMF (Option (Fin n)) :=
  let ext : Fin m → Fin n → ℝ := fun s ↦
    if hs : s.val < t.val + 1 then hist ⟨s.val, hs⟩ else 0
  (alg.runPrefixPMF (t.val + 1) (Nat.succ_le_of_lt t.isLt) ext).map
    (fun a ↦ a ⟨t.val, Nat.lt_succ_self t.val⟩)

theorem runPMF_map_eval_eq_marginalAtPrefix (alg : OnlineRandIntAlg m n)
    (v : Fin m → Fin n → ℝ) (t : Fin m) :
    (alg.runPMF v).map (fun a ↦ a t) = alg.marginalAtPrefix t (streamPrefix v t) := by
  unfold runPMF marginalAtPrefix
  have hcast := runPrefixPMF_map_castLE alg m le_rfl (t.val + 1) (Nat.succ_le_of_lt t.isLt) v
  have hmap : (alg.runPrefixPMF m le_rfl v).map (fun a ↦ a t) =
      ((alg.runPrefixPMF m le_rfl v).map
        (fun a (s : Fin (t.val + 1)) ↦ a (Fin.castLE (Nat.succ_le_of_lt t.isLt) s))).map
        (fun a ↦ a ⟨t.val, Nat.lt_succ_self t.val⟩) := by
    rw [PMF.map_comp]
    rfl
  rw [hmap, hcast]
  congr 1
  refine runPrefixPMF_eq_of_prefix_eq alg (t.val + 1) (Nat.succ_le_of_lt t.isLt) fun s hs ↦ ?_
  simp [hs, streamPrefix]

/-- Expected fractional allocation induced by a behavioral randomized online integral algorithm. -/
noncomputable def expectedAlloc (alg : OnlineRandIntAlg m n) : OnlineFracAlg m n where
  alloc t hist i := ((alg.marginalAtPrefix t hist) (some i)).toReal
  alloc_nonneg _ _ _ := ENNReal.toReal_nonneg
  sum_alloc_le_one t hist := by
    set p := alg.marginalAtPrefix t hist
    have hsum : ∑ i : Fin n, (p (some i)).toReal ≤ ∑ o : Option (Fin n), (p o).toReal := by
      rw [Fintype.sum_option]
      linarith [ENNReal.toReal_nonneg (a := p none)]
    simpa [Cslib.Probability.PMF.sum_toReal] using hsum

/-- Expected Santa Claus objective of a randomized online integral algorithm on an adversarial
instance `inst`. -/
noncomputable def expectedVal [NeZero n] (alg : OnlineRandIntAlg m n)
    (inst : SantaClausInstance m n) : ℝ :=
  ∑ a : Fin m → Option (Fin n),
    (alg.runPMF inst.val a).toReal * minAgentValue inst (intAllocToFrac a)

theorem expectedVal_eq [NeZero n] (alg : OnlineRandIntAlg m n) (inst : SantaClausInstance m n) :
    alg.expectedVal inst =
      ∑ a : Fin m → Option (Fin n),
        (alg.runPMF inst.val a).toReal * minAgentValue inst (intAllocToFrac a) := by
  rfl

theorem expectedVal_nonneg [NeZero n] (alg : OnlineRandIntAlg m n)
    (inst : SantaClausInstance m n) :
    0 ≤ alg.expectedVal inst :=
  Finset.sum_nonneg fun a _ ↦
    mul_nonneg ENNReal.toReal_nonneg (minAgentValue_nonneg inst (isFracAlloc_intAllocToFrac a))

/-- Expected Santa Claus objective of a randomized online integral algorithm under uniform random
arrival order. -/
noncomputable def expectedValRandomOrder [NeZero n] (alg : OnlineRandIntAlg m n)
    (inst : SantaClausInstance m n) : ℝ :=
  (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ *
    ∑ π : Equiv.Perm (Fin m), alg.expectedVal (inst.permute π)

theorem expectedValRandomOrder_eq [NeZero n] (alg : OnlineRandIntAlg m n)
    (inst : SantaClausInstance m n) :
    alg.expectedValRandomOrder inst =
      (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ *
        ∑ π : Equiv.Perm (Fin m), alg.expectedVal (inst.permute π) := by
  rfl

theorem expectedValRandomOrder_nonneg [NeZero n] (alg : OnlineRandIntAlg m n)
    (inst : SantaClausInstance m n) :
    0 ≤ alg.expectedValRandomOrder inst := by
  unfold expectedValRandomOrder
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun π _ ↦ alg.expectedVal_nonneg (inst.permute π))

/-- By concavity of `min`, any behavioral randomized online integral algorithm is dominated by its
causal deterministic expected fractional allocation. -/
theorem expectedVal_le_expectedAlloc [NeZero n] (alg : OnlineRandIntAlg m n)
    (inst : SantaClausInstance m n) :
    alg.expectedVal inst ≤ alg.expectedAlloc.valOn inst := by
  unfold expectedVal OnlineFracAlg.valOn
  refine le_minAgentValue inst _ fun i ↦ ?_
  calc ∑ a : Fin m → Option (Fin n),
        (alg.runPMF inst.val a).toReal * minAgentValue inst (intAllocToFrac a)
      ≤ ∑ a : Fin m → Option (Fin n),
        (alg.runPMF inst.val a).toReal * agentValue inst (intAllocToFrac a) i :=
        Finset.sum_le_sum fun a _ ↦
          mul_le_mul_of_nonneg_left (minAgentValue_le inst _ i) ENNReal.toReal_nonneg
    _ = ∑ t : Fin m, ∑ a : Fin m → Option (Fin n),
        (alg.runPMF inst.val a).toReal * (inst.val t i * intAllocToFrac a t i) := by
        simp_rw [agentValue, Finset.mul_sum]
        rw [Finset.sum_comm]
    _ = ∑ t : Fin m, inst.val t i *
        ∑ o : Option (Fin n), (((alg.runPMF inst.val).map (fun a ↦ a t)) o).toReal *
          (if o = some i then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hmap := Cslib.Probability.PMF.sum_map_mul (alg.runPMF inst.val)
          (fun a ↦ a t) (fun o ↦ if o = some i then (1 : ℝ) else 0)
        rw [hmap, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        unfold intAllocToFrac
        ring
    _ = agentValue inst (alg.expectedAlloc.run inst.val) i := by
        unfold agentValue OnlineFracAlg.run expectedAlloc
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [alg.runPMF_map_eval_eq_marginalAtPrefix inst.val t]
        simp

/-- Concavity dominance for randomized online integral algorithms in the random-order model. -/
theorem expectedValRandomOrder_le_expectedAlloc [NeZero n] (alg : OnlineRandIntAlg m n)
    (inst : SantaClausInstance m n) :
    alg.expectedValRandomOrder inst ≤ alg.expectedAlloc.expectedValRandomOrder inst := by
  unfold expectedValRandomOrder OnlineFracAlg.expectedValRandomOrder
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  exact Finset.sum_le_sum fun π _ ↦ alg.expectedVal_le_expectedAlloc (inst.permute π)

/-- If an online integral algorithm's step distribution does not depend on past integral choices,
then its full execution distribution is the independent product PMF `Cslib.Probability.PMF.pi`. -/
theorem runPMF_eq_pi (alg : OnlineRandIntAlg m n)
    (p : (t : Fin m) → (Fin (t.val + 1) → Fin n → ℝ) → PMF (Option (Fin n)))
    (hstep : ∀ t hist past, alg.step t hist past = p t hist)
    (v : Fin m → Fin n → ℝ) :
    alg.runPMF v = Cslib.Probability.PMF.pi (fun t ↦ p t (streamPrefix v t)) := by
  have hprefix : ∀ (k : ℕ) (hk : k ≤ m),
      alg.runPrefixPMF k hk v =
        Cslib.Probability.PMF.pi
          (fun t : Fin k ↦ p ⟨t.val, Nat.lt_of_lt_of_le t.isLt hk⟩
            (streamPrefix v ⟨t.val, Nat.lt_of_lt_of_le t.isLt hk⟩)) := by
    intro k
    induction k with
    | zero =>
      intro _
      ext a
      have ha : a = Fin.elim0 := funext fun i ↦ i.elim0
      subst ha
      simp [runPrefixPMF, Cslib.Probability.PMF.pi_apply]
    | succ k ih =>
      intro hk
      unfold runPrefixPMF
      rw [ih (Nat.le_of_succ_le hk)]
      ext a
      simp only [hstep, PMF.bind_apply, PMF.map_apply]
      set q : Fin k → PMF (Option (Fin n)) := fun t ↦
        p ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_of_succ_le hk)⟩
          (streamPrefix v ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_of_succ_le hk)⟩)
      set r : PMF (Option (Fin n)) := p ⟨k, hk⟩ (streamPrefix v ⟨k, hk⟩)
      set init : Fin k → Option (Fin n) := fun i ↦ a i.castSucc
      classical
      have hterm : ∀ past : Fin k → Option (Fin n),
          (∑' x : Option (Fin n),
              if a = Fin.snoc (α := fun _ ↦ Option (Fin n)) past x then r x else 0) =
            if past = init then r (a (Fin.last k)) else 0 := by
        intro past
        by_cases hp : past = init
        · subst hp
          simp only [ite_true]
          refine (tsum_eq_single (a (Fin.last k)) ?_).trans ?_
          · intro x hx
            have hne : a ≠ Fin.snoc (α := fun _ ↦ Option (Fin n)) init x := by
              intro heq
              apply hx
              have := congr_fun heq (Fin.last k)
              simpa [Fin.snoc_last] using this.symm
            simp only [hne, ite_false]
          · have heq : a = Fin.snoc (α := fun _ ↦ Option (Fin n)) init (a (Fin.last k)) := by
              funext i
              refine Fin.lastCases ?_ ?_ i
              · simp [Fin.snoc_last]
              · intro j
                simp [init, Fin.snoc_castSucc]
            split_ifs
            rfl
        · have hzero : ∀ x : Option (Fin n),
              (if a = Fin.snoc (α := fun _ ↦ Option (Fin n)) past x then r x else 0) = 0 := by
            intro x
            have hne : a ≠ Fin.snoc (α := fun _ ↦ Option (Fin n)) past x := by
              intro heq
              apply hp
              funext j
              have := congr_fun heq j.castSucc
              simpa [init, Fin.snoc_castSucc] using this.symm
            simp only [hne, ite_false]
          simp [hp, hzero]
      have htsum : (∑' a_1 : Fin k → Option (Fin n),
          Cslib.Probability.PMF.pi q a_1 *
            ∑' a_2 : Option (Fin n),
              @ite ENNReal (a = Fin.snoc (α := fun _ ↦ Option (Fin n)) a_1 a_2)
                (Classical.propDecidable _) (r a_2) 0) =
          ∑' past : Fin k → Option (Fin n),
            Cslib.Probability.PMF.pi q past * if past = init then r (a (Fin.last k)) else 0 := by
        refine tsum_congr fun past ↦ congrArg _ ?_
        exact (tsum_congr fun x ↦ by congr 1).trans (hterm past)
      rw [htsum, tsum_eq_single init (fun past hp ↦ by simp [hp])]
      rw [Cslib.Probability.PMF.pi_apply, Cslib.Probability.PMF.pi_apply, Fin.prod_univ_castSucc]
      simp [q, r, init]
  exact hprefix m le_rfl

end OnlineRandIntAlg

end Papers.arxiv_2210_07333
