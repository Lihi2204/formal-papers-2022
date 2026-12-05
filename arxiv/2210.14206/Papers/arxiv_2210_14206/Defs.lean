module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jennifer Elder, Pamela E. Harris, Zoe
   Markman, Izah Tahir, Amanda Verga, "On Flattened Parking Functions", arXiv:2210.14206,
   https://arxiv.org/abs/2210.14206. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Derangements.Excedance
public import PaperLib.Combinatorics.ParkingFunction.Basic
public import Mathlib.Order.Partition.Finpartition

/-!
# Foundational Definitions for Runs, Flattened Words, Parking Functions, and Permutations

This module defines the run-structure predicates, flattenedness, contiguous subword predicates,
flattened parking functions, and flattened permutations for Elder, Harris, Markman, Tahir, and
Verga, *On Flattened Parking Functions* (`arXiv:2210.14206`).

## Main declarations

* **Word run structure, run indices, and flattenedness**:
  * `IsRunStart`, `runStartFinset`, `runCount`, `runIndex`, `IsFlattened`, and their `_def`,
    `_iff`, `Decidable`, boundary, order-embedding invariance, and within-run monotonicity APIs.
* **Contiguous subwords**:
  * `ContainsSubword3`, `BeginsWith3`, `EndsWith`, and their `_def`, `_iff`, `Decidable`, and
    prefix-containment lemmas.
* **Flattened parking functions and flattened permutations**:
  * `flatParkingFunctions`, `flatParkingFunctionsOfRuns`: $\mathrm{flat}(\mathrm{PF}_n)$ and
    $\mathrm{flat}_k(\mathrm{PF}_n)$ on `Fin n → Fin n`.
  * `flattenedPerms`, `flattenedPermsOfRuns`, `flattenedPermCount`: $\mathcal{F}_{n, k}$ and
    $f_{n, k}$.
* **Concrete witnesses**:
  * `isFlattened_witness_mono`, `runCount_witness_mono`, `isFlattened_witness_two_runs`,
    `runCount_witness_two_runs`, `not_isFlattened_witness_decreasing`,
    `runCount_witness_decreasing`.

## Source correspondence

* `main.tex`:
  * Section 1 & Section 2 (lines 123–254): maximal weakly increasing runs, flattened permutations
    ($\mathcal{F}_{n, k}$, $f_{n, k}$), flattened parking functions
    ($\mathrm{flat}(\mathrm{PF}_n)$, $\mathrm{flat}_k(\mathrm{PF}_n)$), and concrete examples
    (`1423`, `4321`).
  * Section 4.1 (`\label{prop:disjointunion}`, lines 583–605): contiguous three-letter subword and
    endpoint predicates.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2210_14206

open Combinatorics

/-! ### Tiny kernel-reducible word run, flattenedness, and subword predicates -/

section ExposeCore

@[expose] public section

section ExposeRuns

variable {n : ℕ} {α : Type*} [LinearOrder α]

/-- Position `i : Fin n` begins a maximal weakly increasing run in `w : Fin n → α` if `i` is the
initial index `0` or `w i` is strictly smaller than the preceding entry `w (i - 1)`. -/
def IsRunStart (w : Fin n → α) (i : Fin n) : Prop :=
  i.1 = 0 ∨ ∃ h : 0 < i.1, w i < w ⟨i.1 - 1, (Nat.sub_lt h Nat.one_pos).trans i.isLt⟩

/-- Decidability instance for `IsRunStart`. -/
instance instDecidablePredIsRunStart (w : Fin n → α) : DecidablePred (IsRunStart w) :=
  fun i ↦ inferInstanceAs (Decidable
    (i.1 = 0 ∨ ∃ h : 0 < i.1, w i < w ⟨i.1 - 1, (Nat.sub_lt h Nat.one_pos).trans i.isLt⟩))

/-- The finset of indices at which maximal weakly increasing runs of `w : Fin n → α` begin. -/
def runStartFinset (w : Fin n → α) : Finset (Fin n) := Finset.univ.filter (IsRunStart w)

/-- The number of maximal weakly increasing runs $\mathrm{run}(w)$ of a word `w : Fin n → α`. -/
def runCount (w : Fin n → α) : ℕ := (runStartFinset w).card

/-- The 1-based run index of position `i : Fin n` in `w : Fin n → α`, counting run starts at or
before `i`. -/
def runIndex (w : Fin n → α) (i : Fin n) : ℕ :=
  ((runStartFinset w).filter (· ≤ i)).card

/-- A word `w : Fin n → α` is *flattened* if the leading values of its maximal weakly increasing
runs appear in weakly increasing order from left to right. -/
def IsFlattened (w : Fin n → α) : Prop :=
  ∀ ⦃i j : Fin n⦄, IsRunStart w i → IsRunStart w j → i ≤ j → w i ≤ w j

/-- Decidability instance for `IsFlattened`. -/
instance instDecidablePredIsFlattened : DecidablePred (@IsFlattened n α _) :=
  fun w ↦ decidable_of_iff
    (∀ i : Fin n, ∀ j : Fin n, IsRunStart w i → IsRunStart w j → i ≤ j → w i ≤ w j)
    Iff.rfl

end ExposeRuns

section ExposeSubwords

variable {m : ℕ} {α : Type*}

/-- A word `w : Fin m → α` contains the contiguous three-letter subword `a b c` if there is a
position `i : Fin m` with `i + 2 < m` such that `w i = a`, `w (i + 1) = b`, and
`w (i + 2) = c`. -/
def ContainsSubword3 (w : Fin m → α) (a b c : α) : Prop :=
  ∃ (i : Fin m) (h : i.1 + 2 < m),
    w i = a ∧ w ⟨i.1 + 1, Nat.lt_of_succ_lt h⟩ = b ∧ w ⟨i.1 + 2, h⟩ = c

/-- Decidability instance for `ContainsSubword3`. -/
instance instDecidableContainsSubword3 [DecidableEq α] (w : Fin m → α) (a b c : α) :
    Decidable (ContainsSubword3 w a b c) :=
  inferInstanceAs (Decidable
    (∃ (i : Fin m) (h : i.1 + 2 < m),
      w i = a ∧ w ⟨i.1 + 1, Nat.lt_of_succ_lt h⟩ = b ∧ w ⟨i.1 + 2, h⟩ = c))

/-- A word `w : Fin m → α` begins with the three-letter prefix `a b c` if `3 ≤ m` and its entries
at indices `0, 1, 2` are `a, b, c`. -/
def BeginsWith3 (w : Fin m → α) (a b c : α) : Prop :=
  ∃ h : 3 ≤ m,
    w ⟨0, Nat.lt_of_lt_of_le (by decide) h⟩ = a ∧
      w ⟨1, Nat.lt_of_lt_of_le (by decide) h⟩ = b ∧ w ⟨2, h⟩ = c

/-- Decidability instance for `BeginsWith3`. -/
instance instDecidableBeginsWith3 [DecidableEq α] (w : Fin m → α) (a b c : α) :
    Decidable (BeginsWith3 w a b c) :=
  inferInstanceAs (Decidable
    (∃ h : 3 ≤ m,
      w ⟨0, Nat.lt_of_lt_of_le (by decide) h⟩ = a ∧
        w ⟨1, Nat.lt_of_lt_of_le (by decide) h⟩ = b ∧ w ⟨2, h⟩ = c))

/-- A word `w : Fin m → α` ends with `a` if `0 < m` and its final entry `w (m - 1)` equals `a`. -/
def EndsWith (w : Fin m → α) (a : α) : Prop :=
  ∃ h : 0 < m, w ⟨m - 1, Nat.sub_lt h Nat.one_pos⟩ = a

/-- Decidability instance for `EndsWith`. -/
instance instDecidableEndsWith [DecidableEq α] (w : Fin m → α) (a : α) :
    Decidable (EndsWith w a) :=
  inferInstanceAs (Decidable (∃ h : 0 < m, w ⟨m - 1, Nat.sub_lt h Nat.one_pos⟩ = a))

end ExposeSubwords

end

end ExposeCore

public section

/-! ### Word run structure, run index, and flattenedness APIs -/

section Runs

variable {n : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]

theorem isRunStart_def (w : Fin n → α) (i : Fin n) :
    IsRunStart w i =
      (i.1 = 0 ∨ ∃ h : 0 < i.1, w i < w ⟨i.1 - 1, (Nat.sub_lt h Nat.one_pos).trans i.isLt⟩) :=
  rfl

@[grind =]
theorem isRunStart_iff {w : Fin n → α} {i : Fin n} :
    IsRunStart w i ↔
      i.1 = 0 ∨ ∃ h : 0 < i.1, w i < w ⟨i.1 - 1, (Nat.sub_lt h Nat.one_pos).trans i.isLt⟩ :=
  Iff.rfl

@[simp] theorem isRunStart_zero (w : Fin (n + 1) → α) : IsRunStart w 0 := Or.inl rfl

theorem isRunStart_mk_zero (w : Fin n → α) (hn : 0 < n) : IsRunStart w ⟨0, hn⟩ := Or.inl rfl

@[simp, grind =]
theorem isRunStart_succ_iff (w : Fin (n + 1) → α) (j : Fin n) :
    IsRunStart w j.succ ↔ w j.succ < w j.castSucc := by
  rw [isRunStart_iff]
  simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, false_or]
  exact ⟨fun ⟨_, hlt⟩ ↦ hlt, fun hlt ↦ ⟨Nat.succ_pos j.1, hlt⟩⟩

/-- Postcomposing a word with a function strictly monotone on its range preserves run starts. -/
theorem isRunStart_comp_strictMonoOn {f : α → β} {w : Fin n → α}
    (hf : StrictMonoOn f (Set.range w)) (i : Fin n) :
    IsRunStart (f ∘ w) i ↔ IsRunStart w i := by
  simp only [isRunStart_iff, Function.comp_apply]
  refine or_congr_right ⟨fun ⟨h, hlt⟩ ↦ ⟨h, ?_⟩, fun ⟨h, hlt⟩ ↦ ⟨h, ?_⟩⟩
  · exact (hf.lt_iff_lt (Set.mem_range_self _) (Set.mem_range_self _)).mp hlt
  · exact hf (Set.mem_range_self _) (Set.mem_range_self _) hlt

@[simp, grind =]
theorem isRunStart_comp_strictMono {f : α → β} (hf : StrictMono f) (w : Fin n → α) (i : Fin n) :
    IsRunStart (f ∘ w) i ↔ IsRunStart w i :=
  isRunStart_comp_strictMonoOn (hf.strictMonoOn _) i

@[simp, grind =]
theorem isRunStart_comp_orderIso (e : α ≃o β) (w : Fin n → α) (i : Fin n) :
    IsRunStart (e ∘ w) i ↔ IsRunStart w i :=
  isRunStart_comp_strictMono e.strictMono w i

theorem runStartFinset_def (w : Fin n → α) :
    runStartFinset w = Finset.univ.filter (IsRunStart w) := rfl

@[simp, grind =]
theorem mem_runStartFinset {w : Fin n → α} {i : Fin n} :
    i ∈ runStartFinset w ↔ IsRunStart w i := by simp [runStartFinset_def]

@[simp, grind =]
theorem runStartFinset_zero (w : Fin 0 → α) : runStartFinset w = ∅ :=
  Finset.eq_empty_of_isEmpty _

@[simp, grind =]
theorem runStartFinset_one (w : Fin 1 → α) : runStartFinset w = {0} := by
  ext i; rw [Subsingleton.elim i 0]; simp

/-- On `Fin (n + 1)`, `runStartFinset w` consists of `0` together with the shifted strict-descent
positions `{j : Fin n | w j.succ < w j.castSucc}`. -/
theorem runStartFinset_succ_eq_insert (w : Fin (n + 1) → α) :
    runStartFinset w =
      insert 0 ((Finset.univ.filter fun j : Fin n ↦ w j.succ < w j.castSucc).map
        (Fin.succEmb n)) := by
  ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp

theorem runStartFinset_comp_strictMonoOn {f : α → β} {w : Fin n → α}
    (hf : StrictMonoOn f (Set.range w)) :
    runStartFinset (f ∘ w) = runStartFinset w := by
  ext i; simp [isRunStart_comp_strictMonoOn hf]

@[simp, grind =]
theorem runStartFinset_comp_strictMono {f : α → β} (hf : StrictMono f) (w : Fin n → α) :
    runStartFinset (f ∘ w) = runStartFinset w :=
  runStartFinset_comp_strictMonoOn (hf.strictMonoOn _)

@[simp, grind =]
theorem runStartFinset_comp_orderIso (e : α ≃o β) (w : Fin n → α) :
    runStartFinset (e ∘ w) = runStartFinset w :=
  runStartFinset_comp_strictMono e.strictMono w

theorem runCount_def (w : Fin n → α) : runCount w = (runStartFinset w).card := rfl

@[simp, grind =] theorem runCount_zero (w : Fin 0 → α) : runCount w = 0 := by simp [runCount_def]

@[simp, grind =] theorem runCount_one (w : Fin 1 → α) : runCount w = 1 := by simp [runCount_def]

/-- On `Fin (n + 1)`, the run count of `w` equals one plus the number of strict descents
`w j.succ < w j.castSucc`. -/
theorem runCount_succ_eq_add_one (w : Fin (n + 1) → α) :
    runCount w = (Finset.univ.filter fun j : Fin n ↦ w j.succ < w j.castSucc).card + 1 := by
  rw [runCount_def, runStartFinset_succ_eq_insert, Finset.card_insert_of_notMem (by simp),
    Finset.card_map]

/-- Every nonempty word `w : Fin n → α` (`0 < n`) has at least one run. -/
theorem runCount_pos_of_pos (hn : 0 < n) (w : Fin n → α) : 0 < runCount w :=
  Finset.card_pos.mpr ⟨⟨0, hn⟩, mem_runStartFinset.mpr (isRunStart_mk_zero w hn)⟩

/-- A word of length `n` has at most `n` runs. -/
theorem runCount_le (w : Fin n → α) : runCount w ≤ n :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

/-- A nonempty word `w : Fin n → α` (`0 < n`) has exactly one run if and only if `w` is weakly
increasing (`Monotone w`). -/
theorem runCount_eq_one_iff_monotone (hn : 0 < n) (w : Fin n → α) :
    runCount w = 1 ↔ Monotone w := by
  rcases n with _ | m
  · omega
  · rw [runCount_succ_eq_add_one, Nat.add_eq_right, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff, Fin.monotone_iff_le_succ]
    simp

/-- For any `0 < n` and permutation `σ : Equiv.Perm (Fin n)`, the run count of `σ` equals one
plus its descent count `σ.descentCount`. -/
theorem runCount_perm_eq_descentCount_add_one {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) :
    runCount (σ : Fin n → Fin n) = σ.descentCount + 1 := by
  rcases n with _ | m
  · omega
  · rw [runCount_succ_eq_add_one, Equiv.Perm.descentCount_succ_eq_card_filter]

theorem runCount_comp_strictMonoOn {f : α → β} {w : Fin n → α}
    (hf : StrictMonoOn f (Set.range w)) : runCount (f ∘ w) = runCount w := by
  rw [runCount_def, runCount_def, runStartFinset_comp_strictMonoOn hf]

@[simp, grind =]
theorem runCount_comp_strictMono {f : α → β} (hf : StrictMono f) (w : Fin n → α) :
    runCount (f ∘ w) = runCount w :=
  runCount_comp_strictMonoOn (hf.strictMonoOn _)

@[simp, grind =]
theorem runCount_comp_orderIso (e : α ≃o β) (w : Fin n → α) : runCount (e ∘ w) = runCount w :=
  runCount_comp_strictMono e.strictMono w

theorem runIndex_def (w : Fin n → α) (i : Fin n) :
    runIndex w i = ((runStartFinset w).filter (· ≤ i)).card := rfl

/-- Every position `i : Fin n` has `1 ≤ runIndex w i`. -/
theorem one_le_runIndex (w : Fin n → α) (i : Fin n) : 1 ≤ runIndex w i := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have h0 : (⟨0, hn⟩ : Fin n) ∈ (runStartFinset w).filter (· ≤ i) :=
    Finset.mem_filter.mpr
      ⟨mem_runStartFinset.mpr (isRunStart_mk_zero w hn), Fin.le_def.mpr (Nat.zero_le i.1)⟩
  exact Finset.card_pos.mpr ⟨_, h0⟩

/-- Every position `i : Fin n` has `runIndex w i ≤ runCount w`. -/
theorem runIndex_le_runCount (w : Fin n → α) (i : Fin n) : runIndex w i ≤ runCount w := by
  rw [runIndex_def, runCount_def]; exact Finset.card_filter_le _ _

@[simp, grind =]
theorem runIndex_zero (w : Fin (n + 1) → α) : runIndex w 0 = 1 := by
  have heq : (runStartFinset w).filter (· ≤ (0 : Fin (n + 1))) = {0} := by
    ext j
    simp only [Finset.mem_filter, mem_runStartFinset, Finset.mem_singleton, Fin.le_zero_iff]
    exact ⟨fun ⟨_, hj⟩ ↦ hj, by rintro rfl; exact ⟨isRunStart_zero w, rfl⟩⟩
  rw [runIndex_def, heq, Finset.card_singleton]

/-- `runIndex w` is weakly increasing along `Fin n`. -/
theorem runIndex_monotone (w : Fin n → α) : Monotone (runIndex w) := fun i j hij ↦ by
  rw [runIndex_def, runIndex_def]
  exact Finset.card_le_card fun k hk ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1, (Finset.mem_filter.mp hk).2.trans hij⟩

@[simp, grind =]
theorem runIndex_last (w : Fin (n + 1) → α) : runIndex w (Fin.last n) = runCount w := by
  have heq : (runStartFinset w).filter (· ≤ Fin.last n) = runStartFinset w := by
    ext j; simp [Fin.le_last]
  rw [runIndex_def, runCount_def, heq]

/-- Two positions `i ≤ j` lie in the same run if and only if no index in `(i, j]` is a run
start. -/
theorem runIndex_eq_iff_of_le {w : Fin n → α} {i j : Fin n} (hij : i ≤ j) :
    runIndex w i = runIndex w j ↔ ∀ t : Fin n, i < t → t ≤ j → ¬ IsRunStart w t := by
  let S₁ := (runStartFinset w).filter (· ≤ i)
  let S₂ := (runStartFinset w).filter (· ≤ j)
  have hsub : S₁ ⊆ S₂ := fun t ht ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1, (Finset.mem_filter.mp ht).2.trans hij⟩
  constructor
  · intro heq t hit htj hrs
    have hS : S₁ = S₂ := Finset.eq_of_subset_of_card_le hsub (by simp only [S₁, S₂, ← runIndex_def,
      heq, le_rfl])
    have htS₂ : t ∈ S₂ := Finset.mem_filter.mpr ⟨mem_runStartFinset.mpr hrs, htj⟩
    rw [← hS] at htS₂
    exact not_lt_of_ge (Finset.mem_filter.mp htS₂).2 hit
  · intro hno
    have hS : S₁ = S₂ := by
      refine Finset.Subset.antisymm hsub fun t ht ↦ ?_
      have ht' := Finset.mem_filter.mp ht
      refine Finset.mem_filter.mpr ⟨ht'.1, ?_⟩
      by_contra hnot
      exact hno t (lt_of_not_ge hnot) ht'.2 (mem_runStartFinset.mp ht'.1)
    change S₁.card = S₂.card
    rw [hS]

/-- Stepping from `j.castSucc` to `j.succ` increments `runIndex` by `1` at a run start and keeps
it constant otherwise. -/
theorem runIndex_succ (w : Fin (n + 1) → α) (j : Fin n) :
    runIndex w j.succ =
      if IsRunStart w j.succ then runIndex w j.castSucc + 1 else runIndex w j.castSucc := by
  split_ifs with hrs
  · have hfilter : (runStartFinset w).filter (· ≤ j.succ) =
        insert j.succ ((runStartFinset w).filter (· ≤ j.castSucc)) := by
      ext t
      simp only [Finset.mem_filter, mem_runStartFinset, Finset.mem_insert]
      constructor
      · rintro ⟨ht, hle⟩
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨ht, Fin.le_castSucc_iff.mpr hlt⟩
      · rintro (rfl | ⟨ht, hle⟩)
        · exact ⟨hrs, le_rfl⟩
        · exact ⟨ht, hle.trans (Fin.castSucc_le_succ j)⟩
    have hnot : j.succ ∉ (runStartFinset w).filter (· ≤ j.castSucc) := by
      simp [not_le_of_gt (Fin.castSucc_lt_succ)]
    rw [runIndex_def, runIndex_def, hfilter, Finset.card_insert_of_notMem hnot]
  · exact ((runIndex_eq_iff_of_le (Fin.castSucc_le_succ j)).mpr fun t hlt hle ↦ by
      have ht : t = j.succ :=
        le_antisymm hle (Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hlt)))
      exact ht ▸ hrs).symm

/-- Within a single run, `w` is weakly increasing: if `i ≤ j` and `runIndex w i = runIndex w j`,
then `w i ≤ w j`. -/
theorem le_of_runIndex_eq {w : Fin n → α} {i j : Fin n} (hij : i ≤ j)
    (heq : runIndex w i = runIndex w j) : w i ≤ w j := by
  have hno := (runIndex_eq_iff_of_le hij).mp heq
  obtain ⟨a, ha⟩ := i
  obtain ⟨b, hb⟩ := j
  change a ≤ b at hij
  clear heq
  revert hb hno
  refine Nat.le_induction (n := b) ?_ ?_ hij
  · intro _ _; exact le_rfl
  · intro b hab ih hb hno
    have hb_lt : b < n := Nat.lt_of_succ_lt hb
    have hno' : ∀ t : Fin n, ⟨a, ha⟩ < t → t ≤ ⟨b, hb_lt⟩ → ¬ IsRunStart w t :=
      fun t ht1 ht2 ↦ hno t ht1 (ht2.trans (Fin.mk_le_mk.mpr (Nat.le_succ b)))
    have hstep : w ⟨b, hb_lt⟩ ≤ w ⟨b + 1, hb⟩ := by
      have hnr := hno ⟨b + 1, hb⟩ (Fin.mk_lt_mk.mpr (Nat.lt_succ_of_le hab)) le_rfl
      rw [isRunStart_iff, not_or, not_exists] at hnr
      exact not_lt.mp (hnr.2 (Nat.succ_pos b))
    exact (ih hb_lt hno').trans hstep

theorem runIndex_comp_strictMonoOn {f : α → β} {w : Fin n → α}
    (hf : StrictMonoOn f (Set.range w)) (i : Fin n) : runIndex (f ∘ w) i = runIndex w i := by
  rw [runIndex_def, runIndex_def, runStartFinset_comp_strictMonoOn hf]

@[simp, grind =]
theorem runIndex_comp_strictMono {f : α → β} (hf : StrictMono f) (w : Fin n → α) (i : Fin n) :
    runIndex (f ∘ w) i = runIndex w i :=
  runIndex_comp_strictMonoOn (hf.strictMonoOn _) i

@[simp, grind =]
theorem runIndex_comp_orderIso (e : α ≃o β) (w : Fin n → α) (i : Fin n) :
    runIndex (e ∘ w) i = runIndex w i :=
  runIndex_comp_strictMono e.strictMono w i

theorem isFlattened_def (w : Fin n → α) :
    IsFlattened w = ∀ ⦃i j : Fin n⦄, IsRunStart w i → IsRunStart w j → i ≤ j → w i ≤ w j := rfl

theorem isFlattened_iff {w : Fin n → α} :
    IsFlattened w ↔ ∀ ⦃i j : Fin n⦄, IsRunStart w i → IsRunStart w j → i ≤ j → w i ≤ w j :=
  Iff.rfl

@[simp] theorem isFlattened_zero (w : Fin 0 → α) : IsFlattened w := fun i ↦ Fin.elim0 i

@[simp] theorem isFlattened_one (w : Fin 1 → α) : IsFlattened w :=
  fun i j _ _ _ ↦ by rw [Subsingleton.elim i j]

/-- Every weakly increasing word (`Monotone w`) is flattened. -/
theorem isFlattened_of_monotone {w : Fin n → α} (hw : Monotone w) : IsFlattened w :=
  fun _ _ _ _ hij ↦ hw hij

/-- If `runCount w = 1`, then `IsFlattened w` is equivalent to `Monotone w`. -/
theorem isFlattened_iff_monotone_of_runCount_eq_one {w : Fin n → α} (h : runCount w = 1) :
    IsFlattened w ↔ Monotone w := by
  have hn : 0 < n := by rcases Nat.eq_zero_or_pos n with rfl | hpos <;> simp_all
  have hmono : Monotone w := (runCount_eq_one_iff_monotone hn w).mp h
  exact ⟨fun _ ↦ hmono, isFlattened_of_monotone⟩

/-- A nonempty word `w : Fin n → α` (`0 < n`) is flattened with a single run if and only if it is
weakly increasing (`Monotone w`). -/
theorem isFlattened_and_runCount_eq_one_iff (hn : 0 < n) (w : Fin n → α) :
    IsFlattened w ∧ runCount w = 1 ↔ Monotone w :=
  ⟨fun ⟨_, hrun⟩ ↦ (runCount_eq_one_iff_monotone hn w).mp hrun,
    fun hmono ↦ ⟨isFlattened_of_monotone hmono, (runCount_eq_one_iff_monotone hn w).mpr hmono⟩⟩

/-- In any flattened word `w : Fin (n + 1) → α`, the initial entry `w 0` is a global minimum of
`w`. -/
theorem apply_zero_le_of_isFlattened {w : Fin (n + 1) → α} (hw : IsFlattened w)
    (i : Fin (n + 1)) : w 0 ≤ w i := by
  obtain ⟨k, hk⟩ := i
  refine Nat.strongRecOn k (fun k ih hk ↦ ?_) hk
  by_cases hrs : IsRunStart w ⟨k, hk⟩
  · exact hw (isRunStart_zero w) hrs (Fin.zero_le _)
  · rw [isRunStart_iff, not_or, not_exists] at hrs
    have hkpos : 0 < k := Nat.pos_of_ne_zero hrs.1
    have hlt : k - 1 < n + 1 := (Nat.sub_lt hkpos Nat.one_pos).trans hk
    exact (ih (k - 1) (Nat.sub_lt hkpos Nat.one_pos) hlt).trans (not_lt.mp (hrs.2 hkpos))

theorem isFlattened_comp_strictMonoOn {f : α → β} {w : Fin n → α}
    (hf : StrictMonoOn f (Set.range w)) : IsFlattened (f ∘ w) ↔ IsFlattened w := by
  simp only [isFlattened_iff, isRunStart_comp_strictMonoOn hf, Function.comp_apply]
  refine forall₄_congr fun i j _ _ ↦ imp_congr_right fun _ ↦ ?_
  exact hf.le_iff_le (Set.mem_range_self i) (Set.mem_range_self j)

@[simp, grind =]
theorem isFlattened_comp_strictMono {f : α → β} (hf : StrictMono f) (w : Fin n → α) :
    IsFlattened (f ∘ w) ↔ IsFlattened w :=
  isFlattened_comp_strictMonoOn (hf.strictMonoOn _)

@[simp, grind =]
theorem isFlattened_comp_orderIso (e : α ≃o β) (w : Fin n → α) :
    IsFlattened (e ∘ w) ↔ IsFlattened w :=
  isFlattened_comp_strictMono e.strictMono w

end Runs

/-! ### Contiguous subword and endpoint APIs -/

section Subwords

variable {m : ℕ} {α : Type*}

theorem containsSubword3_def (w : Fin m → α) (a b c : α) :
    ContainsSubword3 w a b c =
      ∃ (i : Fin m) (h : i.1 + 2 < m),
        w i = a ∧ w ⟨i.1 + 1, Nat.lt_of_succ_lt h⟩ = b ∧ w ⟨i.1 + 2, h⟩ = c := rfl

theorem containsSubword3_iff {w : Fin m → α} {a b c : α} :
    ContainsSubword3 w a b c ↔
      ∃ (i : Fin m) (h : i.1 + 2 < m),
        w i = a ∧ w ⟨i.1 + 1, Nat.lt_of_succ_lt h⟩ = b ∧ w ⟨i.1 + 2, h⟩ = c := Iff.rfl

theorem containsSubword3_iff_exists_nat {w : Fin m → α} {a b c : α} :
    ContainsSubword3 w a b c ↔
      ∃ (i : ℕ) (h : i + 2 < m),
        w ⟨i, Nat.lt_of_add_right_lt h⟩ = a ∧
          w ⟨i + 1, Nat.lt_of_succ_lt h⟩ = b ∧ w ⟨i + 2, h⟩ = c :=
  ⟨fun ⟨i, h, h₀, h₁, h₂⟩ ↦ ⟨i.1, h, h₀, h₁, h₂⟩,
    fun ⟨i, h, h₀, h₁, h₂⟩ ↦ ⟨⟨i, Nat.lt_of_add_right_lt h⟩, h, h₀, h₁, h₂⟩⟩

theorem beginsWith3_def (w : Fin m → α) (a b c : α) :
    BeginsWith3 w a b c =
      ∃ h : 3 ≤ m,
        w ⟨0, Nat.lt_of_lt_of_le (by decide) h⟩ = a ∧
          w ⟨1, Nat.lt_of_lt_of_le (by decide) h⟩ = b ∧ w ⟨2, h⟩ = c := rfl

theorem beginsWith3_iff {w : Fin m → α} {a b c : α} :
    BeginsWith3 w a b c ↔
      ∃ h : 3 ≤ m,
        w ⟨0, Nat.lt_of_lt_of_le (by decide) h⟩ = a ∧
          w ⟨1, Nat.lt_of_lt_of_le (by decide) h⟩ = b ∧ w ⟨2, h⟩ = c := Iff.rfl

/-- Any word beginning with `a b c` contains `a b c` as a contiguous three-letter subword. -/
theorem BeginsWith3.containsSubword3 {w : Fin m → α} {a b c : α}
    (h : BeginsWith3 w a b c) : ContainsSubword3 w a b c :=
  let ⟨hm, h₀, h₁, h₂⟩ := h; ⟨⟨0, Nat.lt_of_lt_of_le (by decide) hm⟩, hm, h₀, h₁, h₂⟩

theorem endsWith_def (w : Fin m → α) (a : α) :
    EndsWith w a = ∃ h : 0 < m, w ⟨m - 1, Nat.sub_lt h Nat.one_pos⟩ = a := rfl

theorem endsWith_iff {w : Fin m → α} {a : α} :
    EndsWith w a ↔ ∃ h : 0 < m, w ⟨m - 1, Nat.sub_lt h Nat.one_pos⟩ = a := Iff.rfl

@[simp] theorem not_endsWith_zero (w : Fin 0 → α) (a : α) : ¬ EndsWith w a := by simp [endsWith_iff]

@[simp, grind =]
theorem endsWith_succ_iff (w : Fin (m + 1) → α) (a : α) : EndsWith w a ↔ w (Fin.last m) = a :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨Nat.succ_pos m, h⟩⟩

end Subwords

/-! ### Flattened parking functions and flattened permutations -/

/-- The finset $\mathrm{flat}(\mathrm{PF}_n)$ of zero-indexed flattened parking functions of length
`n`. -/
def flatParkingFunctions (n : ℕ) : Finset (Fin n → Fin n) :=
  (parkingFunctions n).filter IsFlattened

theorem flatParkingFunctions_def (n : ℕ) :
    flatParkingFunctions n = (parkingFunctions n).filter IsFlattened := by rfl

@[simp, grind =]
theorem mem_flatParkingFunctions {n : ℕ} {x : Fin n → Fin n} :
    x ∈ flatParkingFunctions n ↔ IsParkingFunction x ∧ IsFlattened x := by
  simp only [flatParkingFunctions_def, Finset.mem_filter, mem_parkingFunctions]

theorem flatParkingFunctions_subset_parkingFunctions (n : ℕ) :
    flatParkingFunctions n ⊆ parkingFunctions n := Finset.filter_subset _ _

/-- The finset $\mathrm{flat}_k(\mathrm{PF}_n)$ of zero-indexed flattened parking functions of
length `n` with exactly `k` runs. -/
def flatParkingFunctionsOfRuns (n k : ℕ) : Finset (Fin n → Fin n) :=
  (flatParkingFunctions n).filter fun x ↦ runCount x = k

theorem flatParkingFunctionsOfRuns_def (n k : ℕ) :
    flatParkingFunctionsOfRuns n k = (flatParkingFunctions n).filter fun x ↦ runCount x = k := by
  rfl

@[simp, grind =]
theorem mem_flatParkingFunctionsOfRuns {n k : ℕ} {x : Fin n → Fin n} :
    x ∈ flatParkingFunctionsOfRuns n k ↔
      IsParkingFunction x ∧ IsFlattened x ∧ runCount x = k := by
  simp only [flatParkingFunctionsOfRuns_def, Finset.mem_filter, mem_flatParkingFunctions, and_assoc]

theorem flatParkingFunctionsOfRuns_subset (n k : ℕ) :
    flatParkingFunctionsOfRuns n k ⊆ flatParkingFunctions n := Finset.filter_subset _ _

/-- The finset of flattened permutations on `Fin n` (called *flattened partitions* in the
permutation-statistics literature). -/
def flattenedPerms (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ IsFlattened (σ : Fin n → Fin n)

theorem flattenedPerms_def (n : ℕ) :
    flattenedPerms n =
      Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ IsFlattened (σ : Fin n → Fin n) := by rfl

@[simp, grind =]
theorem mem_flattenedPerms {n : ℕ} {σ : Equiv.Perm (Fin n)} :
    σ ∈ flattenedPerms n ↔ IsFlattened (σ : Fin n → Fin n) := by simp [flattenedPerms_def]

/-- Every flattened permutation on `Fin (n + 1)` fixes `0`. -/
theorem apply_zero_eq_zero_of_mem_flattenedPerms {n : ℕ} {σ : Equiv.Perm (Fin (n + 1))}
    (hσ : σ ∈ flattenedPerms (n + 1)) : σ 0 = 0 :=
  le_antisymm (by simpa using apply_zero_le_of_isFlattened (mem_flattenedPerms.mp hσ) (σ⁻¹ 0))
    (Fin.zero_le _)

/-- The finset $\mathcal{F}_{n, k}$ of flattened permutations on `Fin n` with `k` runs. -/
def flattenedPermsOfRuns (n k : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  (flattenedPerms n).filter fun σ : Equiv.Perm (Fin n) ↦ runCount (σ : Fin n → Fin n) = k

theorem flattenedPermsOfRuns_def (n k : ℕ) :
    flattenedPermsOfRuns n k =
      (flattenedPerms n).filter fun σ : Equiv.Perm (Fin n) ↦ runCount (σ : Fin n → Fin n) = k := by
  rfl

@[simp, grind =]
theorem mem_flattenedPermsOfRuns {n k : ℕ} {σ : Equiv.Perm (Fin n)} :
    σ ∈ flattenedPermsOfRuns n k ↔
      IsFlattened (σ : Fin n → Fin n) ∧ runCount (σ : Fin n → Fin n) = k := by
  simp only [flattenedPermsOfRuns_def, Finset.mem_filter, mem_flattenedPerms]

/-- The number $f_{n, k}$ of flattened permutations on `Fin n` with `k` runs. -/
def flattenedPermCount (n k : ℕ) : ℕ := (flattenedPermsOfRuns n k).card

theorem flattenedPermCount_def (n k : ℕ) :
    flattenedPermCount n k = (flattenedPermsOfRuns n k).card := by rfl

@[simp, grind =] theorem flattenedPermCount_zero_zero : flattenedPermCount 0 0 = 1 := by
  rw [flattenedPermCount_def]
  have heq : flattenedPermsOfRuns 0 0 = {1} := by
    ext σ; rw [mem_flattenedPermsOfRuns, Finset.mem_singleton, Subsingleton.elim σ 1]; simp
  rw [heq, Finset.card_singleton]

@[simp, grind =]
theorem flattenedPermCount_zero_succ (k : ℕ) : flattenedPermCount 0 (k + 1) = 0 := by
  rw [flattenedPermCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro σ hσ; simp at hσ

@[simp, grind =]
theorem flattenedPermCount_succ_zero (n : ℕ) : flattenedPermCount (n + 1) 0 = 0 := by
  rw [flattenedPermCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro σ hσ
  have hpos := runCount_pos_of_pos (Nat.succ_pos n) (σ : Fin (n + 1) → Fin (n + 1))
  rw [(mem_flattenedPermsOfRuns.mp hσ).2] at hpos
  exact Nat.lt_irrefl 0 hpos

/-- For every `n`, the identity is the unique flattened permutation on `Fin (n + 1)` with `1` run,
so $f_{n + 1, 1} = 1$. -/
theorem flattenedPermCount_succ_one (n : ℕ) : flattenedPermCount (n + 1) 1 = 1 := by
  rw [flattenedPermCount_def]
  have hstep : ∀ τ : Equiv.Perm (Fin (n + 1)), StrictMono (τ : Fin (n + 1) → Fin (n + 1)) →
      ∀ i : Fin (n + 1), i ≤ τ i := by
    intro τ hτ ⟨k, hk⟩
    induction k with
    | zero => exact Fin.zero_le _
    | succ m ih =>
      have hm : m < n + 1 := Nat.lt_of_succ_lt hk
      have hlt : τ ⟨m, hm⟩ < τ ⟨m + 1, hk⟩ := hτ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
      exact Fin.le_def.mpr (Nat.succ_le_of_lt (lt_of_le_of_lt (Fin.le_def.mp (ih hm)) hlt))
  have heq : flattenedPermsOfRuns (n + 1) 1 = {1} := by
    ext σ
    rw [mem_flattenedPermsOfRuns, isFlattened_and_runCount_eq_one_iff (Nat.succ_pos n),
      Finset.mem_singleton]
    refine ⟨fun hmono ↦ ?_, fun h1 ↦ h1 ▸ monotone_id⟩
    have hstrict : StrictMono (σ : Fin (n + 1) → Fin (n + 1)) :=
      hmono.strictMono_of_injective σ.injective
    have hinv : StrictMono (σ.symm : Fin (n + 1) → Fin (n + 1)) := fun a b hab ↦ by
      by_contra! hge
      exact not_le_of_gt hab (by simpa using hstrict.monotone hge)
    ext i
    exact Fin.val_eq_of_eq
      (le_antisymm (by simpa using hstep σ⁻¹ hinv (σ i)) (hstep σ hstrict i))
  rw [heq, Finset.card_singleton]

@[simp, grind =] theorem flattenedPermCount_one_one : flattenedPermCount 1 1 = 1 :=
  flattenedPermCount_succ_one 0

@[simp, grind =] theorem flattenedPermCount_two_one : flattenedPermCount 2 1 = 1 :=
  flattenedPermCount_succ_one 1

/-- If `n < k`, then there are no flattened permutations on `Fin n` with `k` runs, so
`flattenedPermCount n k = 0`. -/
theorem flattenedPermCount_eq_zero_of_lt {n k : ℕ} (hk : n < k) : flattenedPermCount n k = 0 := by
  rw [flattenedPermCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro σ hσ
  have hle := runCount_le (σ : Fin n → Fin n)
  rw [(mem_flattenedPermsOfRuns.mp hσ).2] at hle
  omega

/-- Summing `flattenedPermCount n k` over `k ∈ Finset.range (n + 1)` gives
`(flattenedPerms n).card`. -/
theorem sum_flattenedPermCount_eq_card_flattenedPerms (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), flattenedPermCount n k = (flattenedPerms n).card := by
  simp only [flattenedPermCount_def, flattenedPermsOfRuns_def]
  exact (Finset.card_eq_sum_card_fiberwise
    (f := fun σ : Equiv.Perm (Fin n) ↦ runCount (σ : Fin n → Fin n))
    (s := flattenedPerms n) (t := Finset.range (n + 1))
    fun σ _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (runCount_le _))).symm

/-! ### Concrete witnesses -/

/-- Positive monotone witness: `![0, 1, 2]` on `Fin 3` is flattened. -/
theorem isFlattened_witness_mono : IsFlattened (![0, 1, 2] : Fin 3 → Fin 3) := by decide

/-- The monotone witness `![0, 1, 2]` has `1` run. -/
theorem runCount_witness_mono : runCount (![0, 1, 2] : Fin 3 → Fin 3) = 1 := by decide

/-- Non-monotone positive witness (`1423` in zero-indexed form): `![0, 3, 1, 2]` is flattened. -/
theorem isFlattened_witness_two_runs : IsFlattened (![0, 3, 1, 2] : Fin 4 → Fin 4) := by decide

/-- The witness `![0, 3, 1, 2]` has `2` runs (`0, 3` and `1, 2`). -/
theorem runCount_witness_two_runs : runCount (![0, 3, 1, 2] : Fin 4 → Fin 4) = 2 := by decide

/-- Negative witness (`4321` in zero-indexed form): `![3, 2, 1, 0]` is not flattened. -/
theorem not_isFlattened_witness_decreasing : ¬ IsFlattened (![3, 2, 1, 0] : Fin 4 → Fin 4) := by
  decide

/-- The strictly decreasing witness `![3, 2, 1, 0]` has `4` singleton runs. -/
theorem runCount_witness_decreasing : runCount (![3, 2, 1, 0] : Fin 4 → Fin 4) = 4 := by decide

end

end Papers.arxiv_2210_14206
