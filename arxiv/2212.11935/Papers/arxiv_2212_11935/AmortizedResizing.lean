module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alif Ahmed, Farzana Ahmed Siddique, Kevin
   Skadron, "GraphTango: A Hybrid Representation Format for Efficient Streaming Graph Updates
   and Analysis", arXiv:2212.11935, https://arxiv.org/abs/2212.11935. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.StateTransition.Amortized
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Amortized `O(1)` Capacity Doubling, Halving, and Rehashing

This module formalizes the amortized `O(1)` resizing claims from Sections 4.1 and 4.2 and Table 1
of Alif Ahmed, Farzana Ahmed Siddique, and Kevin Skadron, *GraphTango: A Hybrid Representation
Format for Efficient Streaming Graph Updates and Analysis* (`arXiv:2212.11935`, `main.tex:303-358`)
using the upstream `Cslib.DataStructure.StateTransitionSpec`, `StateTransitionImpl`, and
`Cslib.DataStructure.Amortized` framework.

## Main definitions

* `Papers.arxiv_2212_11935.ResizeOp` and `degreeSpec`: deterministic `StateTransitionSpec`
  modeling vertex degree evolution under fresh insertions, duplicate-key updates (which still
  trigger GraphTango's preemptive capacity doubling at `deg = cap`, `main.tex:346-350`), present
  deletions, and absent deletions.
* `Papers.arxiv_2212_11935.ResizeState`, `resizeStep`, `resizeExec`, `resizeImpl`: concrete
  dynamic-capacity state machine that doubles capacity at `deg = cap` and halves capacity when
  `deg ≤ cap / 4` (`main.tex:346-357`), charging `1 + rCost * deg` on a resize (covering both
  edge-array copying and Type3 hash-table rehashing of capacity `2 * newCap`) and `1` otherwise.
* `Papers.arxiv_2212_11935.resizePotential`: CLRS-style potential function tailored to preemptive
  doubling and quarter-load halving with initial capacity floor `initCap`.

## Main results

* `resizeImpl_amortized`: `Cslib.DataStructure.Amortized` certificate proving a uniform constant
  amortized charge `1 + 2 * rCost` per operation (e.g., `3` for Type2 copying with `rCost = 1`
  and `11` for Type3 copying plus `2 * newCap` rehashing with `rCost = 5`).
* `resizeImpl_client_totalCost_le`: for any valid adaptive client of `T` operations starting from
  an empty vertex (`Φ = 0`), the total resizing, copying, compaction, and rehashing work is at
  most `T * (1 + 2 * rCost)`.
* `resizeInv_load_factor_and_space`: every reachable state preserves `deg ≤ cap` (hence hash-table
  load factor `deg / (2 * cap) ≤ 1 / 2`, `main.tex:401`) and linear space
  `cap ≤ max initCap (4 * deg)`.
-/

public section

namespace Papers.arxiv_2212_11935

open Cslib.DataStructure

/-- Abstract degree-level update operations on a single vertex's neighborhood (`main.tex:344-358`).
-/
inductive ResizeOp where
  /-- Insert a new edge (`deg ↦ deg + 1`), preemptively doubling if `deg = cap`. -/
  | insertNew
  /-- Update an existing edge (`deg ↦ deg`), still triggering GraphTango's preemptive capacity
  doubling if `deg = cap` (`main.tex:346-350`). -/
  | insertDup
  /-- Delete an existing edge (`deg ↦ deg - 1`, admissible when `0 < deg`), halving capacity if
  the new degree drops to `≤ cap / 4` (`main.tex:357`). -/
  | deletePresent
  /-- Attempt to delete an absent edge (`deg ↦ deg`, no-op). -/
  | deleteAbsent
  deriving DecidableEq, Repr

/-- Result type of each `ResizeOp`. -/
abbrev ResizeOp.Result : ResizeOp → Type
  | _ => Unit

/-- Abstract transition function for vertex degree under `ResizeOp`. -/
def degreeStep (deg : ℕ) : (o : ResizeOp) → ℕ × o.Result
  | .insertNew => (deg + 1, ())
  | .insertDup => (deg, ())
  | .deletePresent => (deg - 1, ())
  | .deleteAbsent => (deg, ())

/-- Admissibility precondition: `deletePresent` requires a positive degree. -/
def degreeValid (deg : ℕ) : ResizeOp → Prop
  | .deletePresent => 0 < deg
  | _ => True

/-- Deterministic `Cslib.DataStructure.StateTransitionSpec` for single-vertex degree evolution. -/
abbrev degreeSpec : StateTransitionSpec :=
  StateTransitionSpec.ofFn degreeStep degreeValid

/-- Concrete dynamic-capacity state `(deg, cap)` of a vertex's edge array (and paired `2 * cap`
hash table for Type3 vertices). -/
@[ext]
structure ResizeState where
  /-- Current vertex degree (number of stored edges). -/
  deg : ℕ
  /-- Current allocated edge-array capacity. -/
  cap : ℕ
  deriving DecidableEq, Repr

/-- Concrete resizing transition returning `(nextState, workCost)` following Sections 4.1–4.2 and
Table 1 (`main.tex:303-358`):
* `insertNew`: if `deg = cap`, double capacity to `2 * cap` with cost `1 + rCost * deg`, then
  increment `deg`; otherwise increment `deg` with cost `1`.
* `insertDup`: preemptively double if `deg = cap` (`main.tex:346-350`), leaving `deg` unchanged.
* `deletePresent`: decrement `deg` to `d' = deg - 1`; if `initCap < cap` and `4 * d' ≤ cap`,
  halve capacity to `cap / 2` with cost `1 + rCost * d'`; otherwise cost `1`.
* `deleteAbsent`: no-op with cost `1`. -/
def resizeStep (initCap rCost : ℕ) (c : ResizeState) : ResizeOp → ResizeState × ℕ
  | .insertNew =>
    if c.deg = c.cap then
      (⟨c.deg + 1, 2 * c.cap⟩, 1 + rCost * c.deg)
    else
      (⟨c.deg + 1, c.cap⟩, 1)
  | .insertDup =>
    if c.deg = c.cap then
      (⟨c.deg, 2 * c.cap⟩, 1 + rCost * c.deg)
    else
      (c, 1)
  | .deletePresent =>
    let d' := c.deg - 1
    if initCap < c.cap ∧ 4 * d' ≤ c.cap then
      (⟨d', c.cap / 2⟩, 1 + rCost * d')
    else
      (⟨d', c.cap⟩, 1)
  | .deleteAbsent => (c, 1)

/-- Deterministic `Cslib.DataStructure.Execution` recording the exact resizing work cost in the
trace. -/
def resizeExec (initCap rCost : ℕ) : Execution degreeSpec ResizeState ℕ :=
  fun c o _ c' cost => resizeStep initCap rCost c o = (c', cost)

/-- Representation invariant linking concrete `ResizeState` to abstract degree `s : ℕ`:
1. `c.deg = s`,
2. `c.deg ≤ c.cap`,
3. `c.cap` is a power-of-two multiple of `initCap`, and
4. whenever `c.cap > initCap`, `c.cap < 4 * c.deg` (quarter-load hysteresis). -/
structure ResizeInv (initCap : ℕ) (s : ℕ) (c : ResizeState) : Prop where
  /-- Concrete degree matches abstract degree. -/
  deg_eq : c.deg = s
  /-- Degree never exceeds allocated capacity. -/
  deg_le_cap : c.deg ≤ c.cap
  /-- Capacity is `initCap * 2 ^ k` for some `k`. -/
  cap_pow_two : ∃ k : ℕ, c.cap = initCap * 2 ^ k
  /-- Above minimum capacity `initCap`, capacity stays strictly below `4 * deg`. -/
  hysteresis : c.cap = initCap ∨ c.cap < 4 * c.deg

/-- Initial empty concrete state `⟨0, initCap⟩`. -/
def resizeInit (initCap : ℕ) : ResizeState :=
  ⟨0, initCap⟩

/-- The initial empty state satisfies `ResizeInv` for any `initCap`. -/
theorem resizeInv_init (initCap : ℕ) : ResizeInv initCap 0 (resizeInit initCap) where
  deg_eq := rfl
  deg_le_cap := Nat.zero_le initCap
  cap_pow_two := ⟨0, by simp [resizeInit]⟩
  hysteresis := Or.inl rfl

/-- Any state satisfying `ResizeInv` has `initCap ≤ c.cap`. -/
theorem ResizeInv.initCap_le_cap {initCap s : ℕ} {c : ResizeState} (h : ResizeInv initCap s c) :
    initCap ≤ c.cap := by
  obtain ⟨k, hk⟩ := h.cap_pow_two
  rw [hk]
  exact Nat.le_mul_of_pos_right initCap (Nat.two_pow_pos k)

/-- **Load-factor and linear-space invariants (`main.tex:346-357, 401`)**:
every reachable state has hash-table load factor `deg / (2 * cap) ≤ 1 / 2` (`2 * deg ≤ 2 * cap`)
and allocated capacity at most `max initCap (4 * deg)`. -/
theorem resizeInv_load_factor_and_space {initCap s : ℕ} {c : ResizeState}
    (h : ResizeInv initCap s c) :
    2 * c.deg ≤ 2 * c.cap ∧ c.cap ≤ max initCap (4 * c.deg) := by
  refine ⟨by have := h.deg_le_cap; omega, ?_⟩
  rcases h.hysteresis with heq | hlt
  · rw [heq]; exact le_max_left _ _
  · exact le_trans (le_of_lt hlt) (le_max_right _ _)

/-- Potential function for amortized `O(1)` doubling, quarter-load halving, and rehashing
(`main.tex:348, 357`):
* when `cap ≤ 2 * deg`, `Φ = rCost * (2 * deg - cap)` (pre-paying the next doubling + rehash);
* when `2 * deg < cap` and `cap > initCap`, `Φ = rCost * (cap / 2 - deg)` (pre-paying the next
  halving + rehash);
* when `2 * deg < cap` and `cap = initCap`, `Φ = 0` (no further shrinking is possible). -/
def resizePotential (initCap rCost : ℕ) (_ : ℕ) (c : ResizeState) : ℕ :=
  if c.cap ≤ 2 * c.deg then
    rCost * (2 * c.deg - c.cap)
  else if c.cap = initCap then
    0
  else
    rCost * (c.cap / 2 - c.deg)

/-- The initial empty vertex state has zero potential whenever `1 ≤ initCap`. -/
@[simp]
theorem resizePotential_init {initCap rCost : ℕ} (hinit : 1 ≤ initCap) :
    resizePotential initCap rCost 0 (resizeInit initCap) = 0 := by
  dsimp only [resizePotential, resizeInit]
  simp only [Nat.mul_zero, Nat.le_zero]
  have hne : initCap ≠ 0 := by omega
  simp [hne]

private theorem resizeStep_preserves_inv {initCap rCost s : ℕ} (hinit : 1 ≤ initCap)
    {c : ResizeState} (hinv : ResizeInv initCap s c) (o : ResizeOp) (hv : degreeValid s o) :
    ResizeInv initCap (degreeStep s o).1 (resizeStep initCap rCost c o).1 := by
  have hcap_ge : initCap ≤ c.cap := hinv.initCap_le_cap
  have hdeg_eq := hinv.deg_eq
  have hdeg_le := hinv.deg_le_cap
  obtain ⟨k, hk⟩ := hinv.cap_pow_two
  cases o with
  | insertNew =>
    dsimp only [degreeStep, resizeStep]
    split_ifs with heq
    · refine ⟨?_, ?_, ⟨k + 1, ?_⟩, Or.inr ?_⟩
      · exact show c.deg + 1 = s + 1 by omega
      · exact show c.deg + 1 ≤ 2 * c.cap by omega
      · change 2 * c.cap = initCap * 2 ^ (k + 1)
        rw [hk, Nat.pow_succ]; ring
      · exact show 2 * c.cap < 4 * (c.deg + 1) by omega
    · refine ⟨show c.deg + 1 = s + 1 by omega, show c.deg + 1 ≤ c.cap by omega, ⟨k, hk⟩, ?_⟩
      rcases hinv.hysteresis with h0 | hlt
      · exact Or.inl h0
      · exact Or.inr (show c.cap < 4 * (c.deg + 1) by omega)
  | insertDup =>
    dsimp only [degreeStep, resizeStep]
    split_ifs with heq
    · refine ⟨hdeg_eq, show c.deg ≤ 2 * c.cap by omega, ⟨k + 1, ?_⟩,
        Or.inr (show 2 * c.cap < 4 * c.deg by omega)⟩
      change 2 * c.cap = initCap * 2 ^ (k + 1)
      rw [hk, Nat.pow_succ]; ring
    · exact hinv
  | deletePresent =>
    dsimp only [degreeValid] at hv
    dsimp only [degreeStep, resizeStep]
    split_ifs with hshrink
    · obtain ⟨hgt, h4le⟩ := hshrink
      have hcap_even : c.cap = 2 * (initCap * 2 ^ (k - 1)) := by
        cases k with
        | zero => simp at hk; omega
        | succ m =>
          simp only [Nat.add_sub_cancel]
          rw [hk, Nat.pow_succ]
          ring
      have hhalf : c.cap / 2 = initCap * 2 ^ (k - 1) := by
        rw [hcap_even, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      refine ⟨show c.deg - 1 = s - 1 by omega, show c.deg - 1 ≤ c.cap / 2 by omega,
        ⟨k - 1, hhalf⟩, ?_⟩
      cases k with
      | zero => simp at hk; omega
      | succ m =>
        cases m with
        | zero =>
          simp only [Nat.add_sub_cancel, Nat.pow_zero, Nat.mul_one] at hhalf
          exact Or.inl hhalf
        | succ j =>
          have h4mul : c.cap = 4 * (initCap * 2 ^ j) := by
            rw [hk, Nat.pow_succ, Nat.pow_succ]; ring
          have hhyst : c.cap < 4 * c.deg := by
            rcases hinv.hysteresis with h0 | hlt
            · omega
            · exact hlt
          exact Or.inr (show c.cap / 2 < 4 * (c.deg - 1) by omega)
    · refine ⟨show c.deg - 1 = s - 1 by omega, show c.deg - 1 ≤ c.cap by omega, ⟨k, hk⟩, ?_⟩
      by_cases h0 : c.cap = initCap
      · exact Or.inl h0
      · have hgt : initCap < c.cap := by omega
        have hnot4 : ¬ (4 * (c.deg - 1) ≤ c.cap) := fun h => hshrink ⟨hgt, h⟩
        exact Or.inr (show c.cap < 4 * (c.deg - 1) by omega)
  | deleteAbsent =>
    exact hinv

private theorem resizeStep_potential_bound {initCap rCost s : ℕ} (hinit : 1 ≤ initCap)
    {c : ResizeState} (hinv : ResizeInv initCap s c) (o : ResizeOp) (hv : degreeValid s o) :
    (resizeStep initCap rCost c o).2 +
        resizePotential initCap rCost (degreeStep s o).1 (resizeStep initCap rCost c o).1 ≤
      (1 + 2 * rCost) + resizePotential initCap rCost s c := by
  have hcap_ge : initCap ≤ c.cap := hinv.initCap_le_cap
  have hdeg_le := hinv.deg_le_cap
  obtain ⟨k, hk⟩ := hinv.cap_pow_two
  cases o with
  | insertNew =>
    dsimp only [degreeStep, resizeStep]
    by_cases heq : c.deg = c.cap
    · simp only [heq, ↓reduceIte]
      dsimp only [resizePotential]
      rw [heq]
      have h1 : 2 * c.cap ≤ 2 * (c.cap + 1) := by omega
      have h2 : c.cap ≤ 2 * c.cap := by omega
      simp only [h1, h2, ↓reduceIte]
      have hd1 : 2 * (c.cap + 1) - 2 * c.cap = 2 := by omega
      have hd2 : 2 * c.cap - c.cap = c.cap := by omega
      rw [hd1, hd2]
      linarith
    · simp only [heq, ↓reduceIte]
      dsimp only [resizePotential]
      by_cases h_after : c.cap ≤ 2 * (c.deg + 1)
      · simp only [h_after, ↓reduceIte]
        by_cases h_before : c.cap ≤ 2 * c.deg
        · simp only [h_before, ↓reduceIte]
          have : 2 * (c.deg + 1) - c.cap = (2 * c.deg - c.cap) + 2 := by omega
          rw [this]; linarith
        · simp only [h_before, ↓reduceIte]
          have : 2 * (c.deg + 1) - c.cap ≤ 2 := by omega
          have h1 : rCost * (2 * (c.deg + 1) - c.cap) ≤ 2 * rCost := by nlinarith
          omega
      · simp only [h_after, ↓reduceIte]
        have h_before : ¬ c.cap ≤ 2 * c.deg := by omega
        simp only [h_before, ↓reduceIte]
        by_cases h0 : c.cap = initCap
        · simp only [h0, ↓reduceIte]; omega
        · simp only [h0, ↓reduceIte]
          have : c.cap / 2 - (c.deg + 1) ≤ c.cap / 2 - c.deg := by omega
          nlinarith
  | insertDup =>
    dsimp only [degreeStep, resizeStep]
    by_cases heq : c.deg = c.cap
    · simp only [heq, ↓reduceIte]
      dsimp only [resizePotential]
      rw [heq]
      have h1 : 2 * c.cap ≤ 2 * c.cap := le_refl _
      have h2 : c.cap ≤ 2 * c.cap := by omega
      simp only [h1, h2, ↓reduceIte, Nat.sub_self, Nat.mul_zero, Nat.add_zero]
      have hd : 2 * c.cap - c.cap = c.cap := by omega
      rw [hd]; linarith
    · simp only [heq, ↓reduceIte]
      omega
  | deletePresent =>
    dsimp only [degreeValid] at hv
    have hdeg_pos : 0 < c.deg := hinv.deg_eq ▸ hv
    dsimp only [degreeStep, resizeStep]
    by_cases hshrink : initCap < c.cap ∧ 4 * (c.deg - 1) ≤ c.cap
    · obtain ⟨hgt, h4le⟩ := hshrink
      simp only [hgt, h4le, and_self, ↓reduceIte]
      have hcap_even : 2 ∣ c.cap := by
        cases k with
        | zero => simp at hk; omega
        | succ m =>
          refine ⟨initCap * 2 ^ m, ?_⟩
          rw [hk, Nat.pow_succ]; ring
      obtain ⟨half, hhalf_eq⟩ := hcap_even
      have hdiv2 : c.cap / 2 = half := by rw [hhalf_eq, Nat.mul_div_cancel_left _ (by decide)]
      have hne_init : c.cap ≠ initCap := by omega
      have hhyst : c.cap < 4 * c.deg := by
        rcases hinv.hysteresis with h0 | hlt
        · omega
        · exact hlt
      dsimp only [resizePotential]
      rw [hdiv2]
      have h2d'_le : 2 * (c.deg - 1) ≤ half := by omega
      have hhalf_ge : half ≤ 2 * (c.deg - 1) + 1 := by omega
      have hphi_after : (if half ≤ 2 * (c.deg - 1) then rCost * (2 * (c.deg - 1) - half)
          else if half = initCap then 0 else rCost * (half / 2 - (c.deg - 1))) = 0 := by
        by_cases hcase_after : half ≤ 2 * (c.deg - 1)
        · have heq_after : half = 2 * (c.deg - 1) := by omega
          simp [heq_after]
        · have hhalf_is_init : half = initCap := by
            cases k with
            | zero => simp at hk; omega
            | succ m =>
              cases m with
              | zero =>
                have : c.cap = initCap * 2 := by simpa using hk
                omega
              | succ j =>
                have h4 : 4 ∣ c.cap :=
                  ⟨initCap * 2 ^ j, by rw [hk, Nat.pow_succ, Nat.pow_succ]; ring⟩
                obtain ⟨q, hq⟩ := h4
                omega
          simp only [hcase_after, ↓reduceIte]
          simp only [hhalf_is_init, ↓reduceIte]
      rw [hphi_after, Nat.add_zero]
      by_cases hcase_before : c.cap ≤ 2 * c.deg
      · have hd1 : c.deg - 1 ≤ 1 := by omega
        simp only [hcase_before, ↓reduceIte]
        nlinarith
      · simp only [hcase_before, ↓reduceIte, hne_init]
        have hle_diff : c.deg - 1 ≤ (half - c.deg) + 1 := by omega
        nlinarith
    · simp only [hshrink, ↓reduceIte]
      dsimp only [resizePotential]
      by_cases h_after : c.cap ≤ 2 * (c.deg - 1)
      · have h_before : c.cap ≤ 2 * c.deg := by omega
        simp only [h_after, h_before, ↓reduceIte]
        have : 2 * (c.deg - 1) - c.cap ≤ 2 * c.deg - c.cap := by omega
        nlinarith
      · simp only [h_after, ↓reduceIte]
        by_cases h0 : c.cap = initCap
        · simp only [h0, ↓reduceIte]; omega
        · simp only [h0, ↓reduceIte]
          by_cases h_before : c.cap ≤ 2 * c.deg
          · simp only [h_before, ↓reduceIte]
            have : c.cap / 2 - (c.deg - 1) ≤ 1 := by omega
            nlinarith
          · simp only [h_before, ↓reduceIte]
            have : c.cap / 2 - (c.deg - 1) ≤ (c.cap / 2 - c.deg) + 1 := by omega
            nlinarith
  | deleteAbsent =>
    dsimp only [degreeStep, resizeStep]
    omega

/-- Semantic `Cslib.DataStructure.StateTransitionImpl` witnessing that GraphTango's dynamic
resizing state machine faithfully implements `degreeSpec` for every `initCap ≥ 1`. -/
def resizeImpl {initCap : ℕ} (hinit : 1 ≤ initCap) (rCost : ℕ) :
    StateTransitionImpl degreeSpec (resizeExec initCap rCost) :=
  StateTransitionImpl.ofFn (ResizeInv initCap)
    (fun o _ _ => ⟨(), (resizeStep initCap rCost _ o).1, (resizeStep initCap rCost _ o).2, rfl⟩)
    (fun {s c o a c' trace} hr hv he => by
      dsimp only [resizeExec] at he
      have h1 : (resizeStep initCap rCost c o).1 = c' := congrArg Prod.fst he
      refine ⟨rfl, ?_⟩
      rw [← h1]
      exact resizeStep_preserves_inv hinit hr o hv)

/-- **Amortized `O(1)` Resizing Certificate (`main.tex:348, 357`)**:
using `Cslib.DataStructure.Amortized`, GraphTango's capacity doubling (including preemptive
doubling before duplicate lookup), quarter-load capacity halving, compaction, and Type3 hash-table
rehashing incur a uniform constant amortized charge of `1 + 2 * rCost` per operation. -/
theorem resizeImpl_amortized {initCap : ℕ} (hinit : 1 ≤ initCap) (rCost : ℕ) :
    Amortized (resizeImpl hinit rCost) id (resizePotential initCap rCost)
      (fun _ _ => 1 + 2 * rCost) :=
  Amortized.ofFn fun {s c o a c' trace} hr hv he => by
    dsimp only [resizeExec] at he
    have hst : (resizeStep initCap rCost c o).1 = c' := congrArg Prod.fst he
    have hcost : (resizeStep initCap rCost c o).2 = trace := congrArg Prod.snd he
    dsimp only [id]
    rw [← hcost, ← hst]
    exact resizeStep_potential_bound hinit hr o hv

/-- **Adaptive Client Total Cost Bound (`main.tex:348, 357`)**:
for any valid adaptive client `p` executing `T = (degreeSpec.clientHistory 0 p).length` operations
starting from an empty vertex (`deg = 0`, `cap = initCap`), total resizing + copying + compaction +
rehashing work is at most `T * (1 + 2 * rCost)`. -/
theorem resizeImpl_client_totalCost_le {initCap : ℕ} (hinit : 1 ≤ initCap) (rCost : ℕ)
    {α : Type} (p : degreeSpec.Client α)
    (hv : degreeSpec.ValidHistory 0 (degreeSpec.clientHistory 0 p))
    {a : α} {c' : ResizeState} {traces : List ℕ}
    (he : Executes (resizeExec initCap rCost) p (resizeInit initCap) a c' traces) :
    total id traces ≤ (degreeSpec.clientHistory 0 p).length * (1 + 2 * rCost) := by
  have hbound :=
    (resizeImpl_amortized hinit rCost).client_const (resizeInv_init initCap) hv he
  rw [resizePotential_init hinit, Nat.add_zero] at hbound
  exact Nat.le_trans (Nat.le_add_right _ _) hbound

/-- Concrete paper specialization (`main.tex:318, 348, 357`):
* Type2 adjacency-list resizing (`initCap = 8`, `rCost = 1`) has amortized cost `≤ 3` per op;
* Type3 adjacency-list + hash-table rehashing (`initCap = 8`, `rCost = 5`, covering `deg` edge
  copies + `2 * newCap = 4 * deg` hash slots) has amortized cost `≤ 11` per op. -/
theorem paper_amortized_resizing_witness :
    Amortized (resizeImpl (by decide : 1 ≤ 8) 1) id (resizePotential 8 1) (fun _ _ => 3) ∧
    Amortized (resizeImpl (by decide : 1 ≤ 8) 5) id (resizePotential 8 5) (fun _ _ => 11) :=
  ⟨resizeImpl_amortized (by decide : 1 ≤ 8) 1, resizeImpl_amortized (by decide : 1 ≤ 8) 5⟩

end Papers.arxiv_2212_11935
