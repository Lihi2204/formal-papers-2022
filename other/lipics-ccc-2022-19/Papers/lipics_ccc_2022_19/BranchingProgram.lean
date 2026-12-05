/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Lecomte, Prasanna Ramakrishnan, and
   Li-Yang Tan, "The Composition Complexity of Majority", lipics-ccc-2022-19, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2022.19. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import PaperLib.Computability.Circuit.LayeredBranchingProgram
public import Papers.lipics_ccc_2022_19.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Bits
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded-Width Branching Programs and Composition Complexity

This module formalizes the reduction from bounded-width branching programs (possibly
non-oblivious) to `k`-local composition complexity from Section 1.2.1 of Lecomte, Ramakrishnan,
and Tan (CCC 2022), reusing the canonical `PaperLib.DecisionBranchingProgram` carrier.

## Main definitions

* `Papers.«lipics-ccc-2022-19».HasBoundedWidth`: width bound `P.width t ≤ W` across all layers.
* `Papers.«lipics-ccc-2022-19».runSegment`: segment simulation of `P` over `[a, a + len)`.
* `Papers.«lipics-ccc-2022-19».segmentQueryVars`: input coordinates queried in `[a, a + len)`.
* `Papers.«lipics-ccc-2022-19».majorityBranchingProgram`: explicit width-`(n + 1)` decision
  branching program computing `majority`.

## Main results

* `Papers.«lipics-ccc-2022-19».card_segmentQueryVars_le`: a length-`len` segment of a
  width-`W` branching program queries at most `len * W` distinct input variables.
* `Papers.«lipics-ccc-2022-19».runSegment_congr`: segment transitions depend only on the
  coordinates in `segmentQueryVars`.
* `Papers.«lipics-ccc-2022-19».hasComposition_of_decisionBranchingProgram` and
  `Papers.«lipics-ccc-2022-19».compositionComplexity_le_of_decisionBranchingProgram`:
  a width-`W` decision branching program of time `T` has `k`-composition complexity at most
  `⌈T / ⌊k / W⌋⌉ * W * ⌈log₂ W⌉` whenever `1 ≤ W ≤ k`.
* `Papers.«lipics-ccc-2022-19».majorityBranchingProgram_eval`: `majorityBranchingProgram`
  computes `majority`.
-/

public section

namespace Papers.lipics_ccc_2022_19

/-! ### Bounded-width branching programs and segment simulation -/

/-- A decision branching program `P` has bounded width `W` if every vertex layer has at most
`W` vertices (Section 1.2.1). -/
def HasBoundedWidth {n : ℕ} (P : PaperLib.DecisionBranchingProgram (Fin n) Bool)
    (W : ℕ) : Prop :=
  ∀ t : Fin (P.time + 1), P.width t ≤ W

/-- Characterization of `HasBoundedWidth`. -/
theorem hasBoundedWidth_iff {n : ℕ} (P : PaperLib.DecisionBranchingProgram (Fin n) Bool)
    (W : ℕ) :
    HasBoundedWidth P W ↔ ∀ t : Fin (P.time + 1), P.width t ≤ W :=
  Iff.rfl

/-- Monotonicity of `HasBoundedWidth`. -/
theorem HasBoundedWidth.mono {n : ℕ} {P : PaperLib.DecisionBranchingProgram (Fin n) Bool}
    {W W' : ℕ} (h : HasBoundedWidth P W) (hWW' : W ≤ W') : HasBoundedWidth P W' :=
  fun t => (h t).trans hWW'

/-- Simulate a decision branching program `P` on input `x` across the segment `[a, a + len)`
starting from vertex `v` at layer `a`, returning the vertex reached at layer `a + len`. -/
@[expose] def runSegment {n : ℕ} (P : PaperLib.DecisionBranchingProgram (Fin n) Bool)
    (x : Fin n → Bool) (a : ℕ) :
    (len : ℕ) → (h : a + len ≤ P.time) →
      Fin (P.width ⟨a, Nat.lt_succ_of_le ((Nat.le_add_right a len).trans h)⟩) →
      Fin (P.width ⟨a + len, Nat.lt_succ_of_le h⟩)
  | 0, _, v => v
  | len + 1, h, v =>
    let t : Fin P.time := ⟨a + len, by omega⟩
    let w := runSegment P x a len (by omega) v
    P.step t w (x (P.query t w))

@[simp]
theorem runSegment_zero {n : ℕ} (P : PaperLib.DecisionBranchingProgram (Fin n) Bool)
    (x : Fin n → Bool) (a : ℕ) (h : a + 0 ≤ P.time)
    (v : Fin (P.width ⟨a, Nat.lt_succ_of_le ((Nat.le_add_right a 0).trans h)⟩)) :
    runSegment P x a 0 h v = v :=
  rfl

@[simp]
theorem runSegment_succ {n : ℕ} (P : PaperLib.DecisionBranchingProgram (Fin n) Bool)
    (x : Fin n → Bool) (a len : ℕ) (h : a + (len + 1) ≤ P.time)
    (v : Fin (P.width ⟨a, Nat.lt_succ_of_le ((Nat.le_add_right a (len + 1)).trans h)⟩)) :
    runSegment P x a (len + 1) h v =
      P.step ⟨a + len, by omega⟩ (runSegment P x a len (by omega) v)
        (x (P.query ⟨a + len, by omega⟩ (runSegment P x a len (by omega) v))) :=
  rfl

/-- Starting `runSegment` from the computation-path state `P.stateAt x ⟨a, _⟩` reaches
`P.stateAt x ⟨a + len, _⟩`. -/
theorem runSegment_stateAt {n : ℕ} (P : PaperLib.DecisionBranchingProgram (Fin n) Bool)
    (x : Fin n → Bool) (a len : ℕ) (h : a + len ≤ P.time) :
    runSegment P x a len h
        (P.stateAt x ⟨a, Nat.lt_succ_of_le ((Nat.le_add_right a len).trans h)⟩) =
      P.stateAt x ⟨a + len, Nat.lt_succ_of_le h⟩ := by
  induction len with
  | zero => rfl
  | succ len ih =>
    rw [runSegment_succ, ih (by omega)]
    exact (P.stateAt_succ x ⟨a + len, by omega⟩).symm

/-- The finite set of all input coordinates queried by any vertex in layers `[a, a + len)` of
`P`. -/
def segmentQueryVars {n : ℕ} (P : PaperLib.DecisionBranchingProgram (Fin n) Bool)
    (a len : ℕ) (_h : a + len ≤ P.time) : Finset (Fin n) :=
  (Finset.univ.filter fun t : Fin P.time => a ≤ t.val ∧ t.val < a + len).biUnion fun t =>
    Finset.univ.image fun v : Fin (P.width t.castSucc) => P.query t v

theorem query_mem_segmentQueryVars {n : ℕ}
    (P : PaperLib.DecisionBranchingProgram (Fin n) Bool) {a len : ℕ}
    (h : a + len ≤ P.time) {t : Fin P.time} (ha : a ≤ t.val) (ht : t.val < a + len)
    (v : Fin (P.width t.castSucc)) :
    P.query t v ∈ segmentQueryVars P a len h := by
  refine Finset.mem_biUnion.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ha, ht⟩, ?_⟩
  exact Finset.mem_image_of_mem _ (Finset.mem_univ v)

theorem segmentQueryVars_mono_len {n : ℕ}
    (P : PaperLib.DecisionBranchingProgram (Fin n) Bool) {a len₁ len₂ : ℕ}
    (h₁ : a + len₁ ≤ P.time) (h₂ : a + len₂ ≤ P.time) (hle : len₁ ≤ len₂) :
    segmentQueryVars P a len₁ h₁ ⊆ segmentQueryVars P a len₂ h₂ := by
  intro i hi
  rcases Finset.mem_biUnion.mp hi with ⟨t, ht, hi'⟩
  rcases Finset.mem_filter.mp ht with ⟨_, ha, hlt⟩
  have hlt2 : t.val < a + len₂ := lt_of_lt_of_le hlt (Nat.add_le_add_left hle a)
  exact Finset.mem_biUnion.mpr
    ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ha, hlt2⟩, hi'⟩

/-- In a width-`W` branching program, a segment of length `len` queries at most `len * W`
distinct input coordinates across all vertices in the segment. -/
theorem card_segmentQueryVars_le {n W : ℕ}
    (P : PaperLib.DecisionBranchingProgram (Fin n) Bool) (hW : HasBoundedWidth P W)
    (a len : ℕ) (h : a + len ≤ P.time) :
    (segmentQueryVars P a len h).card ≤ len * W := by
  let S := Finset.univ.filter fun t : Fin P.time => a ≤ t.val ∧ t.val < a + len
  have hS_card : S.card ≤ len := by
    calc
      S.card ≤ (Finset.Ico a (a + len)).card := by
        rw [← Finset.card_image_of_injective S Fin.val_injective]
        refine Finset.card_le_card fun k hk => ?_
        rcases Finset.mem_image.mp hk with ⟨t, ht, rfl⟩
        rcases (Finset.mem_filter.mp ht).2 with ⟨h1, h2⟩
        exact Finset.mem_Ico.mpr ⟨h1, h2⟩
      _ = len := by simp
  calc
    (segmentQueryVars P a len h).card
      ≤ ∑ t ∈ S, (Finset.univ.image fun v : Fin (P.width t.castSucc) => P.query t v).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ S, W := by
        refine Finset.sum_le_sum fun t _ => ?_
        refine Finset.card_image_le.trans ?_
        simpa using hW t.castSucc
    _ = S.card * W := by simp
    _ ≤ len * W := Nat.mul_le_mul_right W hS_card

/-- If two inputs `x` and `y` agree on `segmentQueryVars P a len h`, then `runSegment` computes
the same state transition function on `x` and `y`. -/
theorem runSegment_congr {n : ℕ} (P : PaperLib.DecisionBranchingProgram (Fin n) Bool)
    (a len : ℕ) (h : a + len ≤ P.time) {x y : Fin n → Bool}
    (hxy : ∀ i ∈ segmentQueryVars P a len h, x i = y i) :
    runSegment P x a len h = runSegment P y a len h := by
  funext v
  induction len with
  | zero => rfl
  | succ len ih =>
    have hprev : a + len ≤ P.time := by omega
    have hxy_prev : ∀ i ∈ segmentQueryVars P a len hprev, x i = y i :=
      fun i hi => hxy i (segmentQueryVars_mono_len P hprev h (Nat.le_succ len) hi)
    have hv : runSegment P x a len hprev v = runSegment P y a len hprev v := ih hprev hxy_prev v
    have hq : P.query ⟨a + len, by omega⟩ (runSegment P y a len hprev v) ∈
        segmentQueryVars P a (len + 1) h :=
      query_mem_segmentQueryVars P h (Nat.le_add_right a len) (by dsimp; omega) _
    rw [runSegment_succ, runSegment_succ, hv, hxy _ hq]

/-- Any Boolean function determined by the values of `x` on `segmentQueryVars P a len h` is
`(len * W)`-local whenever `P` has width at most `W`. -/
theorem isKLocal_of_congr_segmentQueryVars {n W : ℕ}
    (P : PaperLib.DecisionBranchingProgram (Fin n) Bool) (hW : HasBoundedWidth P W)
    (a len : ℕ) (h : a + len ≤ P.time) {g : (Fin n → Bool) → Bool}
    (hcongr : ∀ x y : Fin n → Bool,
      (∀ i ∈ segmentQueryVars P a len h, x i = y i) → g x = g y) :
    IsKLocal (len * W) g := by
  rw [isKLocal_iff_card_essentialVars_le]
  refine (Finset.card_le_card ?_).trans (card_segmentQueryVars_le P hW a len h)
  intro i hi
  by_contra hni
  rw [mem_essentialVars_iff, dependsOn_iff] at hi
  obtain ⟨x, hx⟩ := hi
  apply hx
  refine hcongr (flipBit x i) x fun j hj => ?_
  have hne : j ≠ i := fun heq => hni (heq ▸ hj)
  exact flipBit_ne x hne

/-- Every single bit of the vertex reached by `runSegment` from a fixed starting vertex `v` is
`(len * W)`-local. -/
theorem isKLocal_testBit_runSegment {n W : ℕ}
    (P : PaperLib.DecisionBranchingProgram (Fin n) Bool) (hW : HasBoundedWidth P W)
    (a len : ℕ) (h : a + len ≤ P.time)
    (v : Fin (P.width ⟨a, Nat.lt_succ_of_le ((Nat.le_add_right a len).trans h)⟩)) (b : ℕ) :
    IsKLocal (len * W) (fun x => Nat.testBit (runSegment P x a len h v).val b) := by
  refine isKLocal_of_congr_segmentQueryVars P hW a len h fun x y hxy => ?_
  rw [runSegment_congr P a len h hxy]

/-! ### Bit-encoding and segment arithmetic helpers -/

private def segStart {n : ℕ} (P : PaperLib.DecisionBranchingProgram (Fin n) Bool)
    (ℓ s : ℕ) : ℕ :=
  min (s * ℓ) P.time

private def segLen {n : ℕ} (P : PaperLib.DecisionBranchingProgram (Fin n) Bool)
    (ℓ s : ℕ) : ℕ :=
  min ((s + 1) * ℓ) P.time - min (s * ℓ) P.time

private theorem segStart_zero {n : ℕ} (P : PaperLib.DecisionBranchingProgram (Fin n) Bool)
    (ℓ : ℕ) : segStart P ℓ 0 = 0 := by
  simp [segStart]

private theorem segStart_add_segLen_le {n : ℕ}
    (P : PaperLib.DecisionBranchingProgram (Fin n) Bool) (ℓ s : ℕ) :
    segStart P ℓ s + segLen P ℓ s ≤ P.time := by
  dsimp [segStart, segLen]
  have hle : s * ℓ ≤ (s + 1) * ℓ := Nat.mul_le_mul_right ℓ (Nat.le_succ s)
  omega

private theorem segStart_succ {n : ℕ} (P : PaperLib.DecisionBranchingProgram (Fin n) Bool)
    (ℓ s : ℕ) :
    segStart P ℓ (s + 1) = segStart P ℓ s + segLen P ℓ s := by
  dsimp [segStart, segLen]
  have hle : s * ℓ ≤ (s + 1) * ℓ := Nat.mul_le_mul_right ℓ (Nat.le_succ s)
  omega

private theorem segLen_le {n : ℕ} (P : PaperLib.DecisionBranchingProgram (Fin n) Bool)
    (ℓ s : ℕ) : segLen P ℓ s ≤ ℓ := by
  dsimp [segLen]
  have heq : (s + 1) * ℓ = s * ℓ + ℓ := by ring
  omega

private theorem le_mul_ceildiv (T ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    T ≤ ((T + ℓ - 1) / ℓ) * ℓ := by
  have hmod := Nat.div_add_mod (T + ℓ - 1) ℓ
  have hlt : (T + ℓ - 1) % ℓ < ℓ := Nat.mod_lt _ hℓ
  rw [mul_comm] at hmod
  omega

private theorem segStart_end {n : ℕ} (P : PaperLib.DecisionBranchingProgram (Fin n) Bool)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    segStart P ℓ ((P.time + ℓ - 1) / ℓ) = P.time := by
  dsimp [segStart]
  exact min_eq_right (le_mul_ceildiv P.time ℓ hℓ)

private def fromBits {B : ℕ} (bits : Fin B → Bool) : ℕ :=
  ∑ b : Fin B, if bits b then 2 ^ b.val else 0

private theorem fromBits_testBit {B m : ℕ} (hm : m < 2 ^ B) :
    fromBits (fun b : Fin B => Nat.testBit m b.val) = m := by
  induction B generalizing m with
  | zero =>
    simp only [pow_zero] at hm
    have hm0 : m = 0 := by omega
    subst hm0
    simp [fromBits]
  | succ B ih =>
    dsimp [fromBits]
    rw [Fin.sum_univ_succ]
    have hm_div : m / 2 < 2 ^ B := by
      rw [pow_succ'] at hm
      exact Nat.div_lt_of_lt_mul hm
    have hrest :
        (∑ i : Fin B, if Nat.testBit m i.succ.val then 2 ^ i.succ.val else 0) = 2 * (m / 2) := by
      have hterm : ∀ i : Fin B,
          (if Nat.testBit m i.succ.val then 2 ^ i.succ.val else 0) =
            2 * (if Nat.testBit (m / 2) i.val then 2 ^ i.val else 0) := by
        intro i
        rw [Fin.val_succ, Nat.testBit_succ]
        split_ifs <;> ring
      simp_rw [hterm, ← Finset.mul_sum]
      change 2 * fromBits (fun i : Fin B => Nat.testBit (m / 2) i.val) = 2 * (m / 2)
      rw [ih hm_div]
    have h0_ite :
        (if Nat.testBit m (0 : Fin (B + 1)).val = true then
          2 ^ (0 : Fin (B + 1)).val else 0) = m % 2 := by
      simp only [Fin.val_zero, pow_zero, Nat.testBit_zero]
      by_cases hmod : m % 2 = 1
      · simp [hmod]
      · simp [hmod]; omega
    rw [hrest, h0_ite]
    omega

/-! ### Reduction from bounded-width branching programs to composition complexity -/

private def innerBPBit {n : ℕ} (P : PaperLib.DecisionBranchingProgram (Fin n) Bool)
    (W ℓ S B : ℕ) (e : (Fin S × Fin W) × Fin B ≃ Fin (S * W * B))
    (j : Fin (S * W * B)) (x : Fin n → Bool) : Bool :=
  let ((s, u), b) := e.symm j
  let a := segStart P ℓ s.val
  let len := segLen P ℓ s.val
  let hle := segStart_add_segLen_le P ℓ s.val
  if hu : u.val < P.width ⟨a, Nat.lt_succ_of_le ((Nat.le_add_right a len).trans hle)⟩ then
    Nat.testBit (runSegment P x a len hle ⟨u.val, hu⟩).val b.val
  else
    false

private theorem isKLocal_innerBPBit {n W k : ℕ}
    (P : PaperLib.DecisionBranchingProgram (Fin n) Bool) (hW : HasBoundedWidth P W)
    (j : Fin (((P.time + k / W - 1) / (k / W)) * W * Nat.clog 2 W))
    (e : (Fin ((P.time + k / W - 1) / (k / W)) × Fin W) × Fin (Nat.clog 2 W) ≃
      Fin (((P.time + k / W - 1) / (k / W)) * W * Nat.clog 2 W)) :
    IsKLocal k (innerBPBit P W (k / W) ((P.time + k / W - 1) / (k / W)) (Nat.clog 2 W) e j) := by
  let ℓ := k / W
  let S := (P.time + ℓ - 1) / ℓ
  let B := Nat.clog 2 W
  rcases hsymm : e.symm j with ⟨⟨s, u⟩, b⟩
  let a := segStart P ℓ s.val
  let len := segLen P ℓ s.val
  let hle := segStart_add_segLen_le P ℓ s.val
  have hle_k : len * W ≤ k := by
    calc
      len * W ≤ ℓ * W := Nat.mul_le_mul_right W (segLen_le P ℓ s.val)
      _ ≤ k := Nat.div_mul_le_self k W
  have hloc : IsKLocal (len * W) (innerBPBit P W ℓ S B e j) := by
    refine isKLocal_of_congr_segmentQueryVars P hW a len hle fun x y hxy => ?_
    dsimp [innerBPBit]
    rw [hsymm]
    split_ifs with hu
    · rw [runSegment_congr P a len hle hxy]
    · rfl
  exact hloc.mono hle_k

private def outerBPState {n : ℕ} (P : PaperLib.DecisionBranchingProgram (Fin n) Bool)
    (W S B : ℕ) (e : (Fin S × Fin W) × Fin B ≃ Fin (S * W * B))
    (z : Fin (S * W * B) → Bool) :
    (s : ℕ) → s ≤ S → ℕ
  | 0, _ => P.start.val
  | s + 1, hs =>
    let u := outerBPState P W S B e z s (Nat.le_of_succ_le hs)
    if hu : u < W then
      fromBits (fun b : Fin B => z (e ((⟨s, hs⟩, ⟨u, hu⟩), b)))
    else
      0

private theorem outerBPState_innerBPBit {n W ℓ S B : ℕ}
    (P : PaperLib.DecisionBranchingProgram (Fin n) Bool) (hW : HasBoundedWidth P W)
    (e : (Fin S × Fin W) × Fin B ≃ Fin (S * W * B)) (hB : W ≤ 2 ^ B)
    (x : Fin n → Bool) (s : ℕ) (hs : s ≤ S) :
    outerBPState P W S B e (fun j => innerBPBit P W ℓ S B e j x) s hs =
      (P.stateAt x ⟨segStart P ℓ s,
        Nat.lt_succ_of_le (min_le_right (s * ℓ) P.time)⟩).val := by
  induction s with
  | zero =>
    dsimp [outerBPState]
    have h0 : (⟨segStart P ℓ 0, Nat.lt_succ_of_le (min_le_right (0 * ℓ) P.time)⟩ :
        Fin (P.time + 1)) = 0 := by
      ext
      exact segStart_zero P ℓ
    have hcast : ∀ {i j : Fin (P.time + 1)} (hij : i = j),
        (P.stateAt x i).val = (P.stateAt x j).val := by
      rintro i _ rfl; rfl
    rw [hcast h0, PaperLib.TerminalBranchingProgram.stateAt_zero]
  | succ s ih =>
    dsimp [outerBPState]
    rw [ih (Nat.le_of_succ_le hs)]
    let a := segStart P ℓ s
    let len := segLen P ℓ s
    let hle := segStart_add_segLen_le P ℓ s
    have hlt_width :
        (P.stateAt x ⟨a, Nat.lt_succ_of_le (min_le_right (s * ℓ) P.time)⟩).val <
          P.width ⟨a, Nat.lt_succ_of_le ((Nat.le_add_right a len).trans hle)⟩ :=
      (P.stateAt x _).isLt
    have hu : (P.stateAt x ⟨a, Nat.lt_succ_of_le (min_le_right (s * ℓ) P.time)⟩).val < W :=
      lt_of_lt_of_le hlt_width (hW _)
    split_ifs with hu'
    · have hbits :
          (fun b : Fin B => innerBPBit P W ℓ S B e (e ((⟨s, hs⟩, ⟨_, hu'⟩), b)) x) =
            fun b : Fin B =>
              Nat.testBit (P.stateAt x ⟨a + len, Nat.lt_succ_of_le hle⟩).val b.val := by
        funext b
        dsimp [innerBPBit]
        rw [Equiv.symm_apply_apply]
        split_ifs with hw
        · have hst : (⟨(P.stateAt x ⟨a, Nat.lt_succ_of_le (min_le_right (s * ℓ) P.time)⟩).val,
              hw⟩ : Fin (P.width ⟨a, _⟩)) =
              P.stateAt x ⟨a, Nat.lt_succ_of_le ((Nat.le_add_right a len).trans hle)⟩ := by
            ext; rfl
          rw [hst, runSegment_stateAt P x a len hle]
        · exact absurd hlt_width hw
      rw [hbits]
      have hlt_pow : (P.stateAt x ⟨a + len, Nat.lt_succ_of_le hle⟩).val < 2 ^ B :=
        lt_of_lt_of_le (lt_of_lt_of_le (P.stateAt x _).isLt (hW _)) hB
      rw [fromBits_testBit hlt_pow]
      have hidx : (⟨a + len, Nat.lt_succ_of_le hle⟩ : Fin (P.time + 1)) =
          ⟨segStart P ℓ (s + 1), Nat.lt_succ_of_le (min_le_right ((s + 1) * ℓ) P.time)⟩ := by
        ext
        exact (segStart_succ P ℓ s).symm
      have hcast : ∀ {i j : Fin (P.time + 1)} (hij : i = j),
          (P.stateAt x i).val = (P.stateAt x j).val := by
        rintro i _ rfl; rfl
      exact hcast hidx
    · exact absurd hu hu'

private def outerBPEval {n : ℕ} (P : PaperLib.DecisionBranchingProgram (Fin n) Bool)
    (W S B : ℕ) (e : (Fin S × Fin W) × Fin B ≃ Fin (S * W * B))
    (z : Fin (S * W * B) → Bool) : Bool :=
  let v := outerBPState P W S B e z S le_rfl
  if hv : v < P.width (Fin.last P.time) then
    P.output ⟨v, hv⟩
  else
    false

/-- Any decision branching program `P` of width at most `W` (with `1 ≤ W ≤ k`) can be written
as a `k`-local composition of `⌈P.time / ⌊k / W⌋⌉ * W * ⌈log₂ W⌉` inner functions
(Section 1.2.1). -/
theorem hasComposition_of_decisionBranchingProgram {n W k : ℕ}
    (P : PaperLib.DecisionBranchingProgram (Fin n) Bool)
    (hW : HasBoundedWidth P W) (hW1 : 1 ≤ W) (hWk : W ≤ k) :
    HasComposition k P.eval (((P.time + k / W - 1) / (k / W)) * W * Nat.clog 2 W) := by
  let ℓ := k / W
  let S := (P.time + ℓ - 1) / ℓ
  let B := Nat.clog 2 W
  have hℓ : 1 ≤ ℓ := Nat.div_pos hWk hW1
  have hB : W ≤ 2 ^ B := Nat.le_pow_clog (by norm_num) W
  let e : (Fin S × Fin W) × Fin B ≃ Fin (S * W * B) :=
    (Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin B))).trans finProdFinEquiv
  rw [hasComposition_iff]
  refine ⟨fun j x => innerBPBit P W ℓ S B e j x, outerBPEval P W S B e, ?_, fun j =>
    isKLocal_innerBPBit P hW j e⟩
  intro x
  dsimp [outerBPEval]
  rw [outerBPState_innerBPBit P hW e hB x S le_rfl]
  have hfin : (⟨segStart P ℓ S, Nat.lt_succ_of_le (min_le_right (S * ℓ) P.time)⟩ :
      Fin (P.time + 1)) = Fin.last P.time := by
    ext
    exact segStart_end P hℓ
  have hcast : ∀ {i j : Fin (P.time + 1)} (hij : i = j),
      (P.stateAt x i).val = (P.stateAt x j).val := by
    rintro i _ rfl; rfl
  simp_rw [hcast hfin]
  have hlt : (P.stateAt x (Fin.last P.time)).val < P.width (Fin.last P.time) :=
    (P.stateAt x (Fin.last P.time)).isLt
  split_ifs
  rfl

/-- Upper bound on the `k`-composition complexity of any bounded-width decision branching
program (Section 1.2.1): if `P` has width at most `W` with `1 ≤ W ≤ k`, then
`CC_k(P.eval) ≤ ⌈P.time / ⌊k / W⌋⌉ * W * ⌈log₂ W⌉`. -/
theorem compositionComplexity_le_of_decisionBranchingProgram {n W k : ℕ}
    (P : PaperLib.DecisionBranchingProgram (Fin n) Bool)
    (hW : HasBoundedWidth P W) (hW1 : 1 ≤ W) (hWk : W ≤ k) :
    compositionComplexity k P.eval ≤ ((P.time + k / W - 1) / (k / W)) * W * Nat.clog 2 W :=
  compositionComplexity_le (hasComposition_of_decisionBranchingProgram P hW hW1 hWk)

/-- Real-valued corollary of `compositionComplexity_le_of_decisionBranchingProgram`
(Section 1.2.1): `CC_k(P.eval) ≤ (P.time / ⌊k / W⌋ + 1) * W * ⌈log₂ W⌉`. -/
theorem compositionComplexity_le_of_decisionBranchingProgram_real {n W k : ℕ}
    (P : PaperLib.DecisionBranchingProgram (Fin n) Bool)
    (hW : HasBoundedWidth P W) (hW1 : 1 ≤ W) (hWk : W ≤ k) :
    (compositionComplexity k P.eval : ℝ) ≤
      ((P.time : ℝ) / ((k / W : ℕ) : ℝ) + 1) * (W : ℝ) * (Nat.clog 2 W : ℝ) := by
  have hnat := compositionComplexity_le_of_decisionBranchingProgram P hW hW1 hWk
  have hℓ_pos : (0 : ℕ) < k / W := Nat.div_pos hWk hW1
  have hℓ_real_pos : (0 : ℝ) < ((k / W : ℕ) : ℝ) := by exact_mod_cast hℓ_pos
  have hdiv_le : (((P.time + k / W - 1) / (k / W) : ℕ) : ℝ) ≤
      (P.time : ℝ) / ((k / W : ℕ) : ℝ) + 1 := by
    have hadd : (P.time : ℝ) / ((k / W : ℕ) : ℝ) + 1 =
        ((P.time : ℝ) + ((k / W : ℕ) : ℝ)) / ((k / W : ℕ) : ℝ) := by
      field_simp
    rw [hadd, le_div_iff₀ hℓ_real_pos]
    have hmul : ((P.time + k / W - 1) / (k / W)) * (k / W) ≤ P.time + k / W - 1 :=
      Nat.div_mul_le_self _ _
    have hle_nat : ((P.time + k / W - 1) / (k / W)) * (k / W) ≤ P.time + k / W := by
      omega
    exact_mod_cast hle_nat
  have hreal : (compositionComplexity k P.eval : ℝ) ≤
      (((P.time + k / W - 1) / (k / W) : ℕ) : ℝ) * (W : ℝ) * (Nat.clog 2 W : ℝ) := by
    exact_mod_cast hnat
  refine hreal.trans ?_
  gcongr

/-! ### Explicit branching program witness for majority -/

/-- Explicit oblivious decision branching program of time `n` and width at most `n + 1`
computing `majority` on `n` bits by counting the Hamming weight layer by layer. -/
@[expose] def majorityBranchingProgram (n : ℕ) :
    PaperLib.DecisionBranchingProgram (Fin n) Bool where
  time := n
  width t := t.val + 1
  start := ⟨0, Nat.zero_lt_succ 0⟩
  query t _ := t
  step t v d :=
    ⟨if d then v.val + 1 else v.val, by
      have hv := v.isLt
      simp only [Fin.val_castSucc] at hv
      rw [Fin.val_succ]
      split_ifs <;> omega⟩
  output v := decide (n ≤ 2 * v.val)

theorem majorityBranchingProgram_isOblivious (n : ℕ) :
    (majorityBranchingProgram n).IsOblivious := by
  rw [PaperLib.TerminalBranchingProgram.isOblivious_iff]
  intro _ _ _
  rfl

theorem majorityBranchingProgram_hasBoundedWidth (n : ℕ) :
    HasBoundedWidth (majorityBranchingProgram n) (n + 1) := by
  intro t
  dsimp [majorityBranchingProgram]
  omega

private theorem majorityBranchingProgram_stateAt_val (n : ℕ) (x : Fin n → Bool)
    (t : Fin ((majorityBranchingProgram n).time + 1)) :
    ((majorityBranchingProgram n).stateAt x t).val =
      (Finset.univ.filter fun i : Fin n => i.val < t.val ∧ x i = true).card := by
  induction t using Fin.induction with
  | zero =>
    rw [PaperLib.TerminalBranchingProgram.stateAt_zero]
    simp [majorityBranchingProgram]
  | succ t ih =>
    rw [PaperLib.TerminalBranchingProgram.stateAt_succ]
    let t' : Fin n := ⟨t.val, t.isLt⟩
    have hq : (majorityBranchingProgram n).query t
        ((majorityBranchingProgram n).stateAt x t.castSucc) = t' := rfl
    have hstep :
        ((majorityBranchingProgram n).step t
          ((majorityBranchingProgram n).stateAt x t.castSucc) (x t')).val =
          ((majorityBranchingProgram n).stateAt x t.castSucc).val +
            if x t' = true then 1 else 0 := by
      dsimp [majorityBranchingProgram]
      split_ifs <;> simp
    rw [hq, hstep, ih]
    have hsplit :
        (Finset.univ.filter fun i : Fin n => i.val < t.succ.val ∧ x i = true) =
          (Finset.univ.filter fun i : Fin n => i.val < t.castSucc.val ∧ x i = true) ∪
            (if x t' = true then {t'} else ∅) := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.val_succ, Fin.val_castSucc]
      split_ifs with hxt
      · simp only [Finset.mem_singleton]
        constructor
        · rintro ⟨hi, hxi⟩
          by_cases hit : i.val = t'.val
          · right; exact Fin.ext hit
          · left; exact ⟨Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) hit, hxi⟩
        · rintro (⟨hi, hxi⟩ | rfl)
          · exact ⟨Nat.lt_succ_of_lt hi, hxi⟩
          · exact ⟨Nat.lt_succ_self _, hxt⟩
      · simp only [Finset.notMem_empty, or_false]
        constructor
        · rintro ⟨hi, hxi⟩
          have hit : i.val ≠ t'.val := fun heq => hxt (Fin.ext heq ▸ hxi)
          exact ⟨Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) hit, hxi⟩
        · rintro ⟨hi, hxi⟩
          exact ⟨Nat.lt_succ_of_lt hi, hxi⟩
    have hdisj :
        Disjoint (Finset.univ.filter fun i : Fin n => i.val < t.castSucc.val ∧ x i = true)
          (if x t' = true then {t'} else ∅) := by
      refine Finset.disjoint_left.mpr fun i hi1 hi2 => ?_
      have hlt : i.val < t.castSucc.val := (Finset.mem_filter.mp hi1).2.1
      split_ifs at hi2
      · simp only [Finset.mem_singleton] at hi2
        subst hi2
        simp only [Fin.val_castSucc] at hlt
        exact Nat.lt_irrefl _ hlt
      · exact Finset.notMem_empty i hi2
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
    split_ifs <;> simp

/-- `majorityBranchingProgram n` evaluates to `majority x` on every input `x : Fin n → Bool`. -/
@[simp]
theorem majorityBranchingProgram_eval (n : ℕ) (x : Fin n → Bool) :
    (majorityBranchingProgram n).eval x = majority x := by
  change decide (n ≤ 2 * ((majorityBranchingProgram n).stateAt x
      (Fin.last (majorityBranchingProgram n).time)).val) = majority x
  rw [majorityBranchingProgram_stateAt_val]
  have hfilter :
      (Finset.univ.filter fun i : Fin n =>
          i.val < (Fin.last (majorityBranchingProgram n).time).val ∧ x i = true) =
        Finset.univ.filter fun i : Fin n => x i = true := by
    ext i
    simp [Fin.val_last, majorityBranchingProgram]
  rw [hfilter, ← hammingWeight_eq_card]
  exact Bool.eq_iff_iff.mpr (by simp [majority_eq_true_iff])

/-- `majorityBranchingProgram n` computes `majority`. -/
theorem majorityBranchingProgram_computes (n : ℕ) :
    (majorityBranchingProgram n).Computes majority := by
  rw [PaperLib.TerminalBranchingProgram.computes_iff]
  exact majorityBranchingProgram_eval n

end Papers.lipics_ccc_2022_19
