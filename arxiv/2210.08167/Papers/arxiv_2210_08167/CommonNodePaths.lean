module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Allen, "Combinations without
   specified separations", arXiv:2210.08167, https://arxiv.org/abs/2210.08167, DOI:
   https://doi.org/10.22049/CCO.2024.29370.1959. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_08167.MetatileWalks

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma

/-!
# Common-Node Digraph Traces, Cycles, and Finiteness (`arXiv:2210.08167`)

Formalizes digraph walk traces, reachability from the `0`-node, simple walks, cycle walks, inner
cycles, common nodes, common circuits, outer cycles, finiteness (`Fintype` and `Finset`), and
walk length positivity.

## Main declarations

- **Walk traces and reachability**: `walkTrace`, `length_walkTrace`, `head?_walkTrace`,
  `getLast?_walkTrace`, `getElem_walkTrace`, `walkTrace_append`, `ReachableFromZero`,
  `length_le_of_reachableFromZero`.
- **Cycle and path predicates**: `IsSimpleWalk`, `IsCycleWalk`, `IsInnerCycle`, `IsCommonNode`,
  `IsCommonCircuit`, `IsOuterCycle`.
- **Finiteness and length positivity**: `length_le_pow_of_isCycleWalk`, `instFintypeIsInnerCycle`,
  `instFintypeIsCommonCircuit`, `instFintypeIsOuterCycle`, `innerCycleFinset`,
  `commonCircuitFinset`, `outerCycleFinset`, `one_le_walkLength_of_isInnerCycle`,
  `one_le_walkLength_of_isOuterCycle`, `one_le_walkLength_of_isCommonCircuit`.

## Source correspondence

Source file: `Comb_01.tex` (`arXiv:2210.08167`):
- Section 4, lines 463–498 (cycles, inner cycles, common nodes, common circuits, outer cycles):
  `IsSimpleWalk`, `IsCycleWalk`, `IsInnerCycle`, `IsCommonNode`, `IsCommonCircuit`,
  `IsOuterCycle`.
-/

public section

namespace Papers.arxiv_2210_08167

open Finset

/-! ### Walk Traces, Reachability, and Cycle / Path Predicates -/

section WalkTraces

/-- Sequence of digraph nodes visited along `steps` starting from `s`, including endpoints. -/
def walkTrace (C : Comb) (s : MetatileState) : List TileStep → List MetatileState
  | [] => [s]
  | a :: rest => s :: walkTrace C (nextState C s a) rest

/-- Definitional unfolding of `walkTrace`. -/
theorem walkTrace_def (C : Comb) (s : MetatileState) (steps : List TileStep) :
    walkTrace C s steps = match steps with
      | [] => [s]
      | a :: rest => s :: walkTrace C (nextState C s a) rest := by
  cases steps <;> rfl

@[simp] theorem walkTrace_nil (C : Comb) (s : MetatileState) : walkTrace C s [] = [s] := by rfl

@[simp] theorem walkTrace_cons (C : Comb) (s : MetatileState) (a : TileStep)
    (rest : List TileStep) :
    walkTrace C s (a :: rest) = s :: walkTrace C (nextState C s a) rest := by rfl

theorem walkTrace_ne_nil (C : Comb) (s : MetatileState) (steps : List TileStep) :
    walkTrace C s steps ≠ [] := by cases steps <;> simp

@[simp] theorem length_walkTrace (C : Comb) (s : MetatileState) (steps : List TileStep) :
    (walkTrace C s steps).length = steps.length + 1 := by
  induction steps generalizing s with | nil => simp | cons _ _ ih => simp [ih]

@[simp] theorem head?_walkTrace (C : Comb) (s : MetatileState) (steps : List TileStep) :
    (walkTrace C s steps).head? = some s := by cases steps <;> simp

@[simp] theorem getLast?_walkTrace (C : Comb) (s : MetatileState) (steps : List TileStep) :
    (walkTrace C s steps).getLast? = some (walkState C s steps) := by
  induction steps generalizing s with
  | nil => simp
  | cons a rest ih =>
    rw [walkTrace_cons, walkState_cons]
    have hne := walkTrace_ne_nil C (nextState C s a) rest
    cases htr : walkTrace C (nextState C s a) rest with
    | nil => exact (hne htr).elim
    | cons x xs =>
      have ih' := ih (nextState C s a); rw [htr] at ih'
      simpa [List.getLast?_cons_cons] using ih'

theorem getElem_walkTrace (C : Comb) (s : MetatileState) (steps : List TileStep)
    {i : ℕ} (hi : i < (walkTrace C s steps).length) :
    (walkTrace C s steps)[i]'hi = walkState C s (steps.take i) := by
  induction steps generalizing s i with
  | nil =>
    have hi0 : i = 0 := by rw [length_walkTrace, List.length_nil] at hi; omega
    subst hi0; simp
  | cons a rest ih =>
    cases i with
    | zero => simp
    | succ k =>
      have hk : k < (walkTrace C (nextState C s a) rest).length := by simpa using hi
      simpa [walkTrace_cons, List.take_succ_cons, walkState_cons] using
        ih (nextState C s a) hk

theorem mem_walkTrace_iff {C : Comb} {s t : MetatileState} {steps : List TileStep} :
    t ∈ walkTrace C s steps ↔ ∃ i ≤ steps.length, walkState C s (steps.take i) = t := by
  rw [List.mem_iff_getElem]
  refine ⟨fun ⟨i, hi, heq⟩ ↦ ?_, fun ⟨i, hi, heq⟩ ↦ ?_⟩
  · have hi' : i ≤ steps.length := by rw [length_walkTrace] at hi; omega
    exact ⟨i, hi', by simpa [getElem_walkTrace] using heq⟩
  · exact ⟨i, by rw [length_walkTrace]; omega, by simpa [getElem_walkTrace] using heq⟩

theorem mem_dropLast_walkTrace_iff {C : Comb} {s t : MetatileState} {steps : List TileStep} :
    t ∈ (walkTrace C s steps).dropLast ↔
      ∃ i < steps.length, walkState C s (steps.take i) = t := by
  rw [List.mem_iff_getElem]
  refine ⟨fun ⟨i, hi, heq⟩ ↦ ?_, fun ⟨i, hi, heq⟩ ↦ ?_⟩
  · have hi' : i < steps.length := by rw [List.length_dropLast, length_walkTrace] at hi; omega
    exact ⟨i, hi', by rw [← heq, List.getElem_dropLast hi, getElem_walkTrace]⟩
  · refine ⟨i, by rw [List.length_dropLast, length_walkTrace]; omega, ?_⟩
    rw [List.getElem_dropLast (by rw [List.length_dropLast, length_walkTrace]; omega),
      getElem_walkTrace]
    exact heq

theorem walkTrace_append (C : Comb) (s : MetatileState) (u v : List TileStep) :
    walkTrace C s (u ++ v) = (walkTrace C s u).dropLast ++ walkTrace C (walkState C s u) v := by
  induction u generalizing s with
  | nil => simp
  | cons a rest ih =>
    rw [List.cons_append, walkTrace_cons, walkTrace_cons,
      List.dropLast_cons_of_ne_nil (walkTrace_ne_nil C (nextState C s a) rest),
      List.cons_append, walkState_cons, ih]

theorem walkTrace_take (C : Comb) (s : MetatileState) (steps : List TileStep) (k : ℕ) :
    walkTrace C s (steps.take k) = (walkTrace C s steps).take (k + 1) := by
  induction steps generalizing s k with
  | nil => simp
  | cons _ _ ih => cases k with | zero => simp | succ _ => simp [List.take_succ_cons, ih]

theorem length_le_of_mem_walkTrace {C : Comb} {s : MetatileState}
    (hs : s.length ≤ C.length - 1) (steps : List TileStep) {t : MetatileState}
    (ht : t ∈ walkTrace C s steps) : t.length ≤ C.length - 1 := by
  induction steps generalizing s with
  | nil => rw [walkTrace_nil, List.mem_singleton] at ht; exact ht ▸ hs
  | cons a rest ih =>
    rw [walkTrace_cons, List.mem_cons] at ht
    rcases ht with rfl | ht'
    · exact hs
    · exact ih (length_nextState_le C s hs a) ht'

/-- A digraph state `u` is reachable from `MetatileState.zero` if some walk reaches `u`. -/
def ReachableFromZero (C : Comb) (u : MetatileState) : Prop :=
  ∃ steps : List TileStep, walkState C .zero steps = u

/-- Definitional unfolding of `ReachableFromZero`. -/
theorem reachableFromZero_def (C : Comb) (u : MetatileState) :
    ReachableFromZero C u = ∃ steps : List TileStep, walkState C .zero steps = u := by rfl

@[simp, grind =]
theorem reachableFromZero_iff {C : Comb} {u : MetatileState} :
    ReachableFromZero C u ↔ ∃ steps : List TileStep, walkState C .zero steps = u := by rfl

theorem reachableFromZero_zero (C : Comb) : ReachableFromZero C .zero := ⟨[], walkState_nil C .zero⟩

theorem ReachableFromZero.nextState {C : Comb} {u : MetatileState} (h : ReachableFromZero C u)
    (a : TileStep) : ReachableFromZero C (nextState C u a) := by
  rcases h with ⟨steps, rfl⟩
  exact ⟨steps ++ [a], by rw [walkState_append, walkState_cons, walkState_nil]⟩

theorem ReachableFromZero.walkState {C : Comb} {u : MetatileState} (h : ReachableFromZero C u)
    (steps : List TileStep) : ReachableFromZero C (walkState C u steps) := by
  rcases h with ⟨p, rfl⟩; exact ⟨p ++ steps, walkState_append C .zero p steps⟩

theorem ReachableFromZero.of_mem_walkTrace {C : Comb} {u t : MetatileState}
    {steps : List TileStep} (hu : ReachableFromZero C u) (ht : t ∈ walkTrace C u steps) :
    ReachableFromZero C t := by
  rcases mem_walkTrace_iff.mp ht with ⟨i, _, rfl⟩; exact hu.walkState (steps.take i)

theorem length_le_of_reachableFromZero {C : Comb} {u : MetatileState}
    (h : ReachableFromZero C u) : u.length ≤ C.length - 1 := by
  rcases h with ⟨steps, rfl⟩
  exact length_le_of_mem_walkTrace (MetatileState.length_zero.symm ▸ Nat.zero_le _) steps
    (mem_walkTrace_iff.mpr ⟨steps.length, le_rfl, by rw [List.take_length]⟩)

theorem reachableFromZero_imp_of_closed {C : Comb} (R : MetatileState → Prop) (h0 : R .zero)
    (hstep : ∀ s a, R s → R (nextState C s a)) {u : MetatileState} (hu : ReachableFromZero C u) :
    R u := by
  rcases hu with ⟨steps, rfl⟩
  suffices ∀ s, R s → R (walkState C s steps) from this .zero h0
  induction steps with
  | nil => intro s hs; rwa [walkState_nil]
  | cons a rest ih => intro s hs; rw [walkState_cons]; exact ih _ (hstep s a hs)

/-- A walk is simple if no digraph node is visited more than once along its trace. -/
def IsSimpleWalk (C : Comb) (s : MetatileState) (steps : List TileStep) : Prop :=
  (walkTrace C s steps).Nodup

theorem isSimpleWalk_def (C : Comb) (s : MetatileState) (steps : List TileStep) :
    IsSimpleWalk C s steps = (walkTrace C s steps).Nodup := by rfl

@[simp, grind =]
theorem isSimpleWalk_iff {C : Comb} {s : MetatileState} {steps : List TileStep} :
    IsSimpleWalk C s steps ↔ (walkTrace C s steps).Nodup := by rfl

instance instDecidableIsSimpleWalk (C : Comb) (s : MetatileState) (steps : List TileStep) :
    Decidable (IsSimpleWalk C s steps) := decidable_of_iff' _ isSimpleWalk_iff

theorem isSimpleWalk_nil (C : Comb) (s : MetatileState) : IsSimpleWalk C s [] := by
  simp [isSimpleWalk_iff]

/-- A walk is a cycle walk at `s` if it is nonempty, returns to `s`, and visits no node twice
before the final step back to `s`. -/
def IsCycleWalk (C : Comb) (s : MetatileState) (steps : List TileStep) : Prop :=
  steps ≠ [] ∧ walkState C s steps = s ∧ (walkTrace C s steps).dropLast.Nodup

theorem isCycleWalk_def (C : Comb) (s : MetatileState) (steps : List TileStep) :
    IsCycleWalk C s steps =
      (steps ≠ [] ∧ walkState C s steps = s ∧ (walkTrace C s steps).dropLast.Nodup) := by rfl

@[simp, grind =]
theorem isCycleWalk_iff {C : Comb} {s : MetatileState} {steps : List TileStep} :
    IsCycleWalk C s steps ↔
      steps ≠ [] ∧ walkState C s steps = s ∧ (walkTrace C s steps).dropLast.Nodup := by rfl

instance instDecidableIsCycleWalk (C : Comb) (s : MetatileState) (steps : List TileStep) :
    Decidable (IsCycleWalk C s steps) := decidable_of_iff' _ isCycleWalk_iff

theorem IsCycleWalk.ne_nil {C : Comb} {s : MetatileState} {steps : List TileStep}
    (h : IsCycleWalk C s steps) : steps ≠ [] := h.1

theorem IsCycleWalk.walkState_eq {C : Comb} {s : MetatileState} {steps : List TileStep}
    (h : IsCycleWalk C s steps) : walkState C s steps = s := h.2.1

theorem IsCycleWalk.dropLast_nodup {C : Comb} {s : MetatileState} {steps : List TileStep}
    (h : IsCycleWalk C s steps) : (walkTrace C s steps).dropLast.Nodup := h.2.2

/-- An inner cycle based at `v` is a cycle walk on a state `v` reachable from `.zero` whose trace
avoids `MetatileState.zero`. -/
def IsInnerCycle (C : Comb) (v : MetatileState) (steps : List TileStep) : Prop :=
  ReachableFromZero C v ∧ IsCycleWalk C v steps ∧ MetatileState.zero ∉ walkTrace C v steps

theorem isInnerCycle_def (C : Comb) (v : MetatileState) (steps : List TileStep) :
    IsInnerCycle C v steps =
      (ReachableFromZero C v ∧ IsCycleWalk C v steps ∧ MetatileState.zero ∉ walkTrace C v steps) :=
  by rfl

@[simp, grind =]
theorem isInnerCycle_iff {C : Comb} {v : MetatileState} {steps : List TileStep} :
    IsInnerCycle C v steps ↔
      ReachableFromZero C v ∧ IsCycleWalk C v steps ∧ MetatileState.zero ∉ walkTrace C v steps :=
  by rfl

theorem IsInnerCycle.reachableFromZero {C : Comb} {v : MetatileState} {steps : List TileStep}
    (h : IsInnerCycle C v steps) : ReachableFromZero C v := h.1

theorem IsInnerCycle.isCycleWalk {C : Comb} {v : MetatileState} {steps : List TileStep}
    (h : IsInnerCycle C v steps) : IsCycleWalk C v steps := h.2.1

theorem IsInnerCycle.zero_notMem {C : Comb} {v : MetatileState} {steps : List TileStep}
    (h : IsInnerCycle C v steps) : MetatileState.zero ∉ walkTrace C v steps := h.2.2

theorem IsInnerCycle.ne_zero {C : Comb} {v : MetatileState} {steps : List TileStep}
    (h : IsInnerCycle C v steps) : v ≠ .zero := by
  intro hv; apply h.zero_notMem; rw [hv]; cases steps <;> simp

/-- A node `v` is a common node if `v ≠ .zero`, `v` is reachable from `.zero`, and every inner
cycle on a state reachable from `.zero` visits `v`. -/
def IsCommonNode (C : Comb) (v : MetatileState) : Prop :=
  v ≠ .zero ∧ ReachableFromZero C v ∧
    ∀ u : MetatileState, ReachableFromZero C u →
      ∀ steps : List TileStep, IsCycleWalk C u steps →
        MetatileState.zero ∉ walkTrace C u steps → v ∈ walkTrace C u steps

theorem isCommonNode_def (C : Comb) (v : MetatileState) :
    IsCommonNode C v =
      (v ≠ .zero ∧ ReachableFromZero C v ∧
        ∀ u : MetatileState, ReachableFromZero C u →
          ∀ steps : List TileStep, IsCycleWalk C u steps →
            MetatileState.zero ∉ walkTrace C u steps → v ∈ walkTrace C u steps) := by rfl

@[simp, grind =]
theorem isCommonNode_iff {C : Comb} {v : MetatileState} :
    IsCommonNode C v ↔
      v ≠ .zero ∧ ReachableFromZero C v ∧
        ∀ u : MetatileState, ReachableFromZero C u →
          ∀ steps : List TileStep, IsCycleWalk C u steps →
            MetatileState.zero ∉ walkTrace C u steps → v ∈ walkTrace C u steps := by rfl

theorem isCommonNode_iff_isInnerCycle {C : Comb} {v : MetatileState} :
    IsCommonNode C v ↔
      v ≠ .zero ∧ ReachableFromZero C v ∧
        ∀ u : MetatileState, ∀ steps : List TileStep,
          IsInnerCycle C u steps → v ∈ walkTrace C u steps := by
  simp only [isCommonNode_iff, isInnerCycle_iff]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun u steps ⟨hu, hc, hz⟩ ↦ h3 u hu steps hc hz⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun u hu steps hc hz ↦ h3 u steps ⟨hu, hc, hz⟩⟩⟩

theorem IsCommonNode.ne_zero {C : Comb} {v : MetatileState} (h : IsCommonNode C v) : v ≠ .zero :=
  h.1

theorem IsCommonNode.reachableFromZero {C : Comb} {v : MetatileState} (h : IsCommonNode C v) :
    ReachableFromZero C v := h.2.1

/-- A common circuit at `v` is a pair `(p₁, p₂)` of nonempty simple walks: `p₁` from `.zero` to
`v` and `p₂` from `v` back to `.zero`. -/
def IsCommonCircuit (C : Comb) (v : MetatileState) (p : List TileStep × List TileStep) : Prop :=
  p.1 ≠ [] ∧ walkState C .zero p.1 = v ∧ IsSimpleWalk C .zero p.1 ∧
    p.2 ≠ [] ∧ walkState C v p.2 = .zero ∧ IsSimpleWalk C v p.2

theorem isCommonCircuit_def (C : Comb) (v : MetatileState) (p : List TileStep × List TileStep) :
    IsCommonCircuit C v p =
      (p.1 ≠ [] ∧ walkState C .zero p.1 = v ∧ IsSimpleWalk C .zero p.1 ∧
        p.2 ≠ [] ∧ walkState C v p.2 = .zero ∧ IsSimpleWalk C v p.2) := by rfl

@[simp, grind =]
theorem isCommonCircuit_iff {C : Comb} {v : MetatileState}
    {p : List TileStep × List TileStep} :
    IsCommonCircuit C v p ↔
      p.1 ≠ [] ∧ walkState C .zero p.1 = v ∧ IsSimpleWalk C .zero p.1 ∧
        p.2 ≠ [] ∧ walkState C v p.2 = .zero ∧ IsSimpleWalk C v p.2 := by rfl

instance instDecidableIsCommonCircuit (C : Comb) (v : MetatileState)
    (p : List TileStep × List TileStep) : Decidable (IsCommonCircuit C v p) :=
  decidable_of_iff' _ isCommonCircuit_iff

theorem IsCommonCircuit.reachableFromZero {C : Comb} {v : MetatileState}
    {p : List TileStep × List TileStep} (hp : IsCommonCircuit C v p) : ReachableFromZero C v :=
  ⟨p.1, hp.2.1⟩

theorem IsCommonCircuit.ne_zero {C : Comb} {v : MetatileState}
    {p : List TileStep × List TileStep} (hp : IsCommonCircuit C v p) : v ≠ .zero := by
  intro hv
  have h0 : (walkTrace C .zero p.1)[0]'(by rw [length_walkTrace]; omega) = .zero := by
    rw [getElem_walkTrace]; simp
  have hlen : (walkTrace C .zero p.1)[p.1.length]'(by rw [length_walkTrace]; omega) = .zero := by
    rw [getElem_walkTrace, List.take_length, hp.2.1, hv]
  have heq : 0 = p.1.length := (List.Nodup.getElem_inj_iff hp.2.2.1).mp (h0.trans hlen.symm)
  exact (List.length_pos_of_ne_nil hp.1).ne heq

/-- An outer cycle relative to `v` is a cycle walk at `.zero` avoiding `v`. -/
def IsOuterCycle (C : Comb) (v : MetatileState) (steps : List TileStep) : Prop :=
  IsCycleWalk C .zero steps ∧ v ∉ walkTrace C .zero steps

theorem isOuterCycle_def (C : Comb) (v : MetatileState) (steps : List TileStep) :
    IsOuterCycle C v steps = (IsCycleWalk C .zero steps ∧ v ∉ walkTrace C .zero steps) := by rfl

@[simp, grind =]
theorem isOuterCycle_iff {C : Comb} {v : MetatileState} {steps : List TileStep} :
    IsOuterCycle C v steps ↔ IsCycleWalk C .zero steps ∧ v ∉ walkTrace C .zero steps := by rfl

instance instDecidableIsOuterCycle (C : Comb) (v : MetatileState) (steps : List TileStep) :
    Decidable (IsOuterCycle C v steps) := decidable_of_iff' _ isOuterCycle_iff

theorem IsOuterCycle.isFirstReturnWalk {C : Comb} {v : MetatileState} {steps : List TileStep}
    (h : IsOuterCycle C v steps) : IsFirstReturnWalk C .zero steps := by
  rcases h.1 with ⟨hne, hend, hnd⟩
  rw [isFirstReturnWalk_iff_walkState]
  refine ⟨hne, hend, fun k hk1 hk2 hk0 ↦ ?_⟩
  have h0 : (walkTrace C .zero steps).dropLast[0]'(by
      simp only [List.length_dropLast, length_walkTrace, Nat.add_sub_cancel]
      exact List.length_pos_of_ne_nil hne) = .zero := by
    rw [List.getElem_dropLast, getElem_walkTrace]; simp
  have hk : (walkTrace C .zero steps).dropLast[k]'(by
      simp only [List.length_dropLast, length_walkTrace, Nat.add_sub_cancel]; exact hk2) =
      .zero := by
    rw [List.getElem_dropLast, getElem_walkTrace]; simpa using hk0
  have heq : 0 = k := (List.Nodup.getElem_inj_iff hnd).mp (h0.trans hk.symm)
  omega

end WalkTraces

/-! ### Finiteness, Decidability of Reachability, and Walk Length Positivity -/

section FinitenessAndLengths

private abbrev BoundBits (n : ℕ) : Type := Option (Σ k : Fin (n + 1), Fin k → Bool)

private lemma card_boundBits (n : ℕ) : Fintype.card (BoundBits n) = 2 ^ (n + 1) := by
  simp only [BoundBits, Fintype.card_option, Fintype.card_sigma, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ 2 ^ k)]
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ]; omega

private def encodeState (n : ℕ) : {s : MetatileState // s.length ≤ n} → BoundBits n
  | ⟨.zero, _⟩ => none
  | ⟨.nonempty bs _ _, hle⟩ =>
    some ⟨⟨bs.length, Nat.lt_succ_of_le (by simpa using hle)⟩, fun i ↦ bs[i.1]⟩

private def decodeStateBits {n : ℕ} : BoundBits n → Option (List Bool)
  | none => none
  | some ⟨_, g⟩ => some (List.ofFn g)

private lemma encodeState_injective (n : ℕ) : Function.Injective (encodeState n) := by
  rintro ⟨s₁, h₁⟩ ⟨s₂, h₂⟩ heq
  have hdec := congrArg (decodeStateBits (n := n)) heq
  cases s₁ with
  | zero =>
    cases s₂ with
    | zero => rfl
    | nonempty _ _ _ => simp [encodeState, decodeStateBits] at hdec
  | nonempty bs₁ _ _ =>
    cases s₂ with
    | zero => simp [encodeState, decodeStateBits] at hdec
    | nonempty bs₂ _ _ =>
      simp only [encodeState, decodeStateBits, Option.some.injEq] at hdec
      rw [List.ofFn_getElem, List.ofFn_getElem] at hdec
      subst hdec; rfl

/-- Any duplicate-free list of digraph states of length at most `C.length - 1` has at most
`2 ^ C.length` elements. -/
theorem length_le_pow_of_nodup_length_le {C : Comb} {l : List MetatileState} (hnd : l.Nodup)
    (hlen : ∀ s ∈ l, s.length ≤ C.length - 1) : l.length ≤ 2 ^ C.length := by
  let enc : List (BoundBits (C.length - 1)) :=
    l.pmap (fun s hs ↦ encodeState (C.length - 1) ⟨s, hs⟩) hlen
  have henc_len : enc.length = l.length := List.length_pmap
  have henc_nd : enc.Nodup := List.Nodup.pmap
    (fun _ _ _ _ hab ↦ congrArg Subtype.val (encodeState_injective (C.length - 1) hab)) hnd
  have hcard : enc.length ≤ Fintype.card (BoundBits (C.length - 1)) := by
    simpa [List.toFinset_card_of_nodup henc_nd] using Finset.card_le_univ enc.toFinset
  have hpow : Fintype.card (BoundBits (C.length - 1)) = 2 ^ C.length := by
    rw [card_boundBits, Nat.sub_add_cancel C.length_pos]
  omega

theorem length_lt_pow_of_isSimpleWalk {C : Comb} {s : MetatileState} {steps : List TileStep}
    (hs : s.length ≤ C.length - 1) (h : IsSimpleWalk C s steps) :
    steps.length < 2 ^ C.length := by
  have hle := length_le_pow_of_nodup_length_le (C := C) h
    (fun t ht ↦ length_le_of_mem_walkTrace hs steps ht)
  rw [length_walkTrace] at hle; omega

theorem length_le_pow_of_isCycleWalk {C : Comb} {s : MetatileState} {steps : List TileStep}
    (hs : s.length ≤ C.length - 1) (h : IsCycleWalk C s steps) :
    steps.length ≤ 2 ^ C.length := by
  have hle := length_le_pow_of_nodup_length_le (C := C) h.dropLast_nodup
    (fun t ht ↦ length_le_of_mem_walkTrace hs steps (List.dropLast_subset _ ht))
  simpa using hle

theorem length_le_pow_of_isInnerCycle {C : Comb} {v : MetatileState} {steps : List TileStep}
    (h : IsInnerCycle C v steps) : steps.length ≤ 2 ^ C.length :=
  length_le_pow_of_isCycleWalk (length_le_of_reachableFromZero h.reachableFromZero) h.isCycleWalk

theorem length_le_pow_of_isOuterCycle {C : Comb} {v : MetatileState} {steps : List TileStep}
    (h : IsOuterCycle C v steps) : steps.length ≤ 2 ^ C.length :=
  length_le_pow_of_isCycleWalk (MetatileState.length_zero.symm ▸ Nat.zero_le _) h.1

theorem length_le_pow_of_isCommonCircuit {C : Comb} {v : MetatileState}
    {p : List TileStep × List TileStep} (h : IsCommonCircuit C v p) :
    p.1.length ≤ 2 ^ C.length ∧ p.2.length ≤ 2 ^ C.length :=
  ⟨(length_lt_pow_of_isSimpleWalk (C := C) (MetatileState.length_zero.symm ▸ Nat.zero_le _)
      h.2.2.1).le,
    (length_lt_pow_of_isSimpleWalk (C := C)
      (length_le_of_reachableFromZero h.reachableFromZero) h.2.2.2.2.2).le⟩

theorem exists_lt_getElem_eq_of_not_nodup {α : Type*} {l : List α} (h : ¬ l.Nodup) :
    ∃ (i j : ℕ) (hi : i < l.length) (hj : j < l.length), i < j ∧ l[i]'hi = l[j]'hj := by
  by_contra hnone; push Not at hnone
  apply h; rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
  exact fun i j hi hj hij ↦ hnone i j hi hj hij

private lemma exists_simple_walk_of_walkState (C : Comb) (s t : MetatileState)
    (steps : List TileStep) (h : walkState C s steps = t) :
    ∃ p : List TileStep, IsSimpleWalk C s p ∧ walkState C s p = t := by
  induction hn : steps.length using Nat.strong_induction_on generalizing steps with
  | ind n ih =>
    by_cases hnd : (walkTrace C s steps).Nodup
    · exact ⟨steps, hnd, h⟩
    · rcases exists_lt_getElem_eq_of_not_nodup hnd with ⟨i, j, hi, hj, hij, heq⟩
      rw [length_walkTrace] at hi hj; rw [getElem_walkTrace, getElem_walkTrace] at heq
      let steps' := steps.take i ++ steps.drop j
      have hlen' : steps'.length < n := by
        simp only [steps', List.length_append, List.length_take, List.length_drop]; omega
      have hst' : walkState C s steps' = t := by
        rw [← h, show steps' = steps.take i ++ steps.drop j from rfl, walkState_append, heq,
          ← walkState_append, List.take_append_drop]
      exact ih steps'.length hlen' steps' hst' rfl

theorem reachableFromZero_iff_exists_simple {C : Comb} {u : MetatileState} :
    ReachableFromZero C u ↔
      ∃ steps : List TileStep, IsSimpleWalk C .zero steps ∧ walkState C .zero steps = u :=
  ⟨fun ⟨steps, h⟩ ↦ exists_simple_walk_of_walkState C .zero u steps h,
    fun ⟨steps, _, h⟩ ↦ ⟨steps, h⟩⟩

instance instFintypeTileStep : Fintype TileStep :=
  Fintype.ofEquiv Bool ⟨fun b ↦ if b then .square else .comb,
    fun | .square => true | .comb => false,
    fun b ↦ by cases b <;> rfl, fun a ↦ by cases a <;> rfl⟩

theorem reachableFromZero_iff_bounded {C : Comb} {u : MetatileState} :
    ReachableFromZero C u ↔
      ∃ x : Σ k : Fin (2 ^ C.length), Fin k → TileStep,
        walkState C .zero (List.ofFn x.2) = u := by
  refine ⟨fun h ↦ ?_, fun ⟨x, hx⟩ ↦ ⟨List.ofFn x.2, hx⟩⟩
  rcases reachableFromZero_iff_exists_simple.mp h with ⟨steps, hsimp, heq⟩
  have hlt := length_lt_pow_of_isSimpleWalk (C := C)
    (MetatileState.length_zero.symm ▸ Nat.zero_le _) hsimp
  exact ⟨⟨⟨steps.length, hlt⟩, fun i ↦ steps[i.1]⟩, by simpa [List.ofFn_getElem] using heq⟩

instance instDecidableReachableFromZero (C : Comb) (u : MetatileState) :
    Decidable (ReachableFromZero C u) := decidable_of_iff' _ reachableFromZero_iff_bounded

instance instDecidableIsInnerCycle (C : Comb) (v : MetatileState) (steps : List TileStep) :
    Decidable (IsInnerCycle C v steps) := decidable_of_iff' _ isInnerCycle_iff

private lemma list_tileStep_bounded_inj {N : ℕ} {P : List TileStep → Prop}
    (hle : ∀ {l}, P l → l.length ≤ N) :
    Function.Injective
      (fun x : {l : List TileStep // P l} ↦
        (⟨⟨x.1.length, Nat.lt_succ_of_le (hle x.2)⟩, fun i ↦ x.1[i.1]⟩ :
          Σ k : Fin (N + 1), Fin k → TileStep)) := by
  intro a b heq
  apply Subtype.ext
  have hdec := congrArg (fun y : Σ k : Fin (N + 1), Fin k → TileStep ↦ List.ofFn y.2) heq
  simpa [List.ofFn_getElem] using hdec

theorem finite_reachableFromZero (C : Comb) :
    Finite {u : MetatileState // ReachableFromZero C u} :=
  Finite.of_injective
    (fun x ↦ encodeState (C.length - 1) ⟨x.1, length_le_of_reachableFromZero x.2⟩)
    (fun a b heq ↦ Subtype.ext <| by
      have h := encodeState_injective (C.length - 1) heq
      exact congrArg (@Subtype.val MetatileState (fun s ↦ s.length ≤ C.length - 1)) h)

noncomputable instance instFintypeReachableFromZero (C : Comb) :
    Fintype {u : MetatileState // ReachableFromZero C u} :=
  @Fintype.ofFinite _ (finite_reachableFromZero C)

theorem finite_isInnerCycle (C : Comb) (v : MetatileState) :
    Finite {c : List TileStep // IsInnerCycle C v c} :=
  Finite.of_injective _ (list_tileStep_bounded_inj (N := 2 ^ C.length)
    (fun h ↦ length_le_pow_of_isInnerCycle h))

noncomputable instance instFintypeIsInnerCycle (C : Comb) (v : MetatileState) :
    Fintype {c : List TileStep // IsInnerCycle C v c} :=
  @Fintype.ofFinite _ (finite_isInnerCycle C v)

theorem finite_isOuterCycle (C : Comb) (v : MetatileState) :
    Finite {w : List TileStep // IsOuterCycle C v w} :=
  Finite.of_injective _ (list_tileStep_bounded_inj (N := 2 ^ C.length)
    (fun h ↦ length_le_pow_of_isOuterCycle h))

noncomputable instance instFintypeIsOuterCycle (C : Comb) (v : MetatileState) :
    Fintype {w : List TileStep // IsOuterCycle C v w} :=
  @Fintype.ofFinite _ (finite_isOuterCycle C v)

theorem finite_isCommonCircuit (C : Comb) (v : MetatileState) :
    Finite {p : List TileStep × List TileStep // IsCommonCircuit C v p} :=
  Finite.of_injective
    (fun p : {p : List TileStep × List TileStep // IsCommonCircuit C v p} ↦
      ((⟨⟨p.1.1.length, Nat.lt_succ_of_le (length_le_pow_of_isCommonCircuit p.2).1⟩,
          fun i ↦ p.1.1[i.1]⟩ : Σ k : Fin (2 ^ C.length + 1), Fin k → TileStep),
       (⟨⟨p.1.2.length, Nat.lt_succ_of_le (length_le_pow_of_isCommonCircuit p.2).2⟩,
          fun i ↦ p.1.2[i.1]⟩ : Σ k : Fin (2 ^ C.length + 1), Fin k → TileStep)))
    (fun a b heq ↦ Subtype.ext <| Prod.ext
      (by
        have h1 := congrArg (fun z ↦ List.ofFn z.1.2) heq
        simpa [List.ofFn_getElem] using h1)
      (by
        have h2 := congrArg (fun z ↦ List.ofFn z.2.2) heq
        simpa [List.ofFn_getElem] using h2))

noncomputable instance instFintypeIsCommonCircuit (C : Comb) (v : MetatileState) :
    Fintype {p : List TileStep × List TileStep // IsCommonCircuit C v p} :=
  @Fintype.ofFinite _ (finite_isCommonCircuit C v)

/-- Finite set of all inner cycles based at `v`. -/
noncomputable def innerCycleFinset (C : Comb) (v : MetatileState) : Finset (List TileStep) :=
  (Finset.univ : Finset {c : List TileStep // IsInnerCycle C v c}).map
    ⟨Subtype.val, Subtype.val_injective⟩

@[simp] theorem mem_innerCycleFinset {C : Comb} {v : MetatileState} {c : List TileStep} :
    c ∈ innerCycleFinset C v ↔ IsInnerCycle C v c := by simp [innerCycleFinset]

/-- Finite set of all common circuits at `v`. -/
noncomputable def commonCircuitFinset (C : Comb) (v : MetatileState) :
    Finset (List TileStep × List TileStep) :=
  (Finset.univ : Finset {p : List TileStep × List TileStep // IsCommonCircuit C v p}).map
    ⟨Subtype.val, Subtype.val_injective⟩

@[simp] theorem mem_commonCircuitFinset {C : Comb} {v : MetatileState}
    {p : List TileStep × List TileStep} :
    p ∈ commonCircuitFinset C v ↔ IsCommonCircuit C v p := by simp [commonCircuitFinset]

/-- Finite set of all outer cycles avoiding `v`. -/
noncomputable def outerCycleFinset (C : Comb) (v : MetatileState) : Finset (List TileStep) :=
  (Finset.univ : Finset {w : List TileStep // IsOuterCycle C v w}).map
    ⟨Subtype.val, Subtype.val_injective⟩

@[simp] theorem mem_outerCycleFinset {C : Comb} {v : MetatileState} {w : List TileStep} :
    w ∈ outerCycleFinset C v ↔ IsOuterCycle C v w := by simp [outerCycleFinset]

private lemma one_le_stepLength_comb {C : Comb} {s : MetatileState}
    (hs : s.length ≤ C.length - 1) : 1 ≤ stepLength C s .comb := by
  cases s with
  | zero => rw [stepLength_zero_comb]; exact C.length_pos
  | nonempty bs hh hl =>
    rw [stepLength_nonempty_comb]; simp only [MetatileState.length_nonempty] at hs
    have hpos := C.length_pos; omega

private lemma all_square_of_walkLengthFrom_eq_zero (C : Comb) (steps : List TileStep)
    (s : MetatileState) (hs : s.length ≤ C.length - 1) (h0 : walkLengthFrom C s steps = 0) :
    ∀ a ∈ steps, a = .square := by
  induction steps generalizing s with
  | nil => intro _ ha; simp at ha
  | cons b rest ih =>
    intro a ha; rw [walkLengthFrom_cons] at h0
    have hb : b = .square := by
      cases b with | square => rfl | comb => have := one_le_stepLength_comb hs; omega
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact hb
    · exact ih (nextState C s b) (length_nextState_le C s hs b) (by omega) a ha'

private lemma length_walkState_le_of_all_square (C : Comb) (s : MetatileState)
    (steps : List TileStep) (hsq : ∀ a ∈ steps, a = .square) :
    (walkState C s steps).length ≤ s.length := by
  induction steps generalizing s with
  | nil => simp
  | cons a rest ih =>
    have ha : a = .square := hsq a (List.mem_cons_self ..)
    subst ha; rw [walkState_cons, nextState_square]
    have hle : s.stepSquare.length ≤ s.length := by
      cases s with
      | zero => simp
      | nonempty _ _ _ => exact (MetatileState.length_stepSquare_lt (by simp)).le
    exact (ih s.stepSquare fun b hb ↦ hsq b (List.mem_cons_of_mem _ hb)).trans hle

theorem one_le_walkLengthFrom_of_isCycleWalk {C : Comb} {s : MetatileState}
    {steps : List TileStep} (hs_len : s.length ≤ C.length - 1) (hs0 : s ≠ .zero)
    (h : IsCycleWalk C s steps) : 1 ≤ walkLengthFrom C s steps := by
  by_contra hlt
  have hsq := all_square_of_walkLengthFrom_eq_zero C steps s hs_len (by omega)
  rcases List.exists_cons_of_ne_nil h.ne_nil with ⟨a, rest, rfl⟩
  have ha : a = .square := hsq a (List.mem_cons_self ..); subst ha
  have hlt1 : (nextState C s .square).length < s.length := by
    rw [nextState_square]; exact MetatileState.length_stepSquare_lt hs0
  have hle2 : (walkState C (nextState C s .square) rest).length ≤
      (nextState C s .square).length :=
    length_walkState_le_of_all_square C _ rest fun b hb ↦ hsq b (List.mem_cons_of_mem _ hb)
  have heq := congrArg MetatileState.length h.walkState_eq
  rw [walkState_cons] at heq; omega

theorem one_le_walkLength_of_isInnerCycle {C : Comb} {v : MetatileState} {c : List TileStep}
    (hc : IsInnerCycle C v c) : 1 ≤ walkLengthFrom C v c :=
  one_le_walkLengthFrom_of_isCycleWalk (length_le_of_reachableFromZero hc.reachableFromZero)
    hc.ne_zero hc.isCycleWalk

theorem one_le_walkLength_of_isOuterCycle {C : Comb} {v : MetatileState} {w : List TileStep}
    (hw : IsOuterCycle C v w) : 1 ≤ walkLength C w :=
  one_le_walkLength_of_isFirstReturnWalk hw.isFirstReturnWalk

theorem one_le_walkLength_of_isCommonCircuit {C : Comb} {v : MetatileState}
    {p : List TileStep × List TileStep} (hp : IsCommonCircuit C v p) :
    1 ≤ walkLength C (p.1 ++ p.2) := by
  rw [walkLength_def, walkLengthFrom_append]
  rcases List.exists_cons_of_ne_nil hp.1 with ⟨a, _, hpa⟩
  rw [hpa, walkLengthFrom_cons]
  cases a with
  | square => rw [stepLength_zero_square]; omega
  | comb => rw [stepLength_zero_comb]; have := C.length_pos; omega

@[simp] theorem walkCombs_append (u v : List TileStep) :
    walkCombs (u ++ v) = walkCombs u + walkCombs v := by
  simp [walkCombs_def, List.count_append]

theorem walkState_flatten_of_isInnerCycle {C : Comb} {v : MetatileState}
    (cs : List {c : List TileStep // IsInnerCycle C v c}) :
    walkState C v (cs.map Subtype.val).flatten = v := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.flatten_cons, walkState_append, c.2.isCycleWalk.walkState_eq, ih]

theorem walkLengthFrom_flatten_of_isInnerCycle {C : Comb} {v : MetatileState}
    (cs : List {c : List TileStep // IsInnerCycle C v c}) :
    walkLengthFrom C v (cs.map Subtype.val).flatten =
      (cs.map (fun c ↦ walkLengthFrom C v c.1)).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.flatten_cons, List.sum_cons, walkLengthFrom_append,
      c.2.isCycleWalk.walkState_eq, ih]

theorem walkCombs_flatten_of_isInnerCycle {C : Comb} {v : MetatileState}
    (cs : List {c : List TileStep // IsInnerCycle C v c}) :
    walkCombs (cs.map Subtype.val).flatten = (cs.map (fun c ↦ walkCombs c.1)).sum := by
  induction cs with
  | nil => simp [walkCombs_def]
  | cons c cs ih =>
    simp only [List.map_cons, List.flatten_cons, List.sum_cons, walkCombs_append, ih]

theorem walkLength_commonCircuit_flatten {C : Comb} {v : MetatileState}
    (p : {p : List TileStep × List TileStep // IsCommonCircuit C v p})
    (cs : List {c : List TileStep // IsInnerCycle C v c}) :
    walkLength C (p.1.1 ++ (cs.map Subtype.val).flatten ++ p.1.2) =
      walkLength C (p.1.1 ++ p.1.2) + (cs.map (fun c ↦ walkLengthFrom C v c.1)).sum := by
  simp only [walkLength_def, walkLengthFrom_append, walkState_append, p.2.2.1,
    walkState_flatten_of_isInnerCycle, walkLengthFrom_flatten_of_isInnerCycle]
  omega

theorem walkCombs_commonCircuit_flatten {C : Comb} {v : MetatileState}
    (p : {p : List TileStep × List TileStep // IsCommonCircuit C v p})
    (cs : List {c : List TileStep // IsInnerCycle C v c}) :
    walkCombs (p.1.1 ++ (cs.map Subtype.val).flatten ++ p.1.2) =
      walkCombs (p.1.1 ++ p.1.2) + (cs.map (fun c ↦ walkCombs c.1)).sum := by
  simp only [walkCombs_append, walkCombs_flatten_of_isInnerCycle]; omega

end FinitenessAndLengths

end Papers.arxiv_2210_08167
