module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Bille, Inge Li Gørtz, Tord
   Stordalen, "The Complexity of the Co-Occurrence Problem", arXiv:2206.10383,
   https://arxiv.org/abs/2206.10383. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_10383.CellProbeHelpers
public import Mathlib.Data.Nat.Sqrt

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cell-Probe Round Elimination for Static Predecessor (`[PT2007]`)

This module formalizes the recursive top/bottom colored-predecessor instance family `RecDB` and
the zero-error cell-probe round-elimination step (`roundState_zero_contra`, `roundState_step`) for
the Pătrașcu–Thorup (`[PT2007]`) static predecessor lower bound.

## Main definitions
* `RecDB`: recursive top/bottom colored-predecessor instance family of depth `d` with universe
  size `2 ^ (4 * L_base * 3 ^ d)` and `2 ^ (L_base * 3 ^ d)` keys.
* `RoundState`: invariant for `k` simultaneous depth-`d` cell-probe subproblems on a dense family
  `F` of instances with query sets of density `≥ 1 / rhoDen`.

## Main results
* `roundState_zero_contra`: base-case contradiction at probe depth `0`.
* `roundState_step`: one round-elimination step from probe depth `d + 1` to `d`.
-/

public section

namespace Papers.arxiv_2206_10383

open Finset
open Cslib.CellProbe

/-! ### Section 1: Exact Bit-Splitting Equivalences and Recursive Instance Family `RecDB` -/

/-- Exponent `L_base * 3 ^ d` for the number of keys `2 ^ expL L_base d` at round-elimination
depth `d`. -/
@[expose] def expL (L_base d : ℕ) : ℕ := L_base * 3 ^ d

/-- Universe bit-length `4 * expL L_base d` at depth `d`. -/
@[expose] def bitLen (L_base d : ℕ) : ℕ := 4 * expL L_base d

/-- Half universe bit-length `2 * expL L_base d` at depth `d`. -/
@[expose] def halfBits (L_base d : ℕ) : ℕ := 2 * expL L_base d

/-- Subproblem fan-out `2 ^ (2 * expL L_base d)` when reducing from depth `d + 1` to depth `d`. -/
@[expose] def branchCount (L_base d : ℕ) : ℕ := 2 ^ (2 * expL L_base d)

theorem bitLen_eq_add_halfBits (L_base d : ℕ) :
    bitLen L_base d = halfBits L_base d + halfBits L_base d := by
  simp only [bitLen, halfBits]; omega

theorem halfBits_succ_eq (L_base d : ℕ) :
    halfBits L_base (d + 1) = 2 * expL L_base d + bitLen L_base d := by
  simp only [halfBits, bitLen, expL, pow_succ]
  ring

theorem expL_zero (L_base : ℕ) : expL L_base 0 = L_base := by
  simp [expL]

theorem bitLen_zero (L_base : ℕ) : bitLen L_base 0 = 4 * L_base := by
  simp [bitLen, expL]

theorem bitLen_eq_four_mul_pow (L_base d : ℕ) :
    bitLen L_base d = 4 * L_base * 3 ^ d := by
  simp only [bitLen, expL]
  ring

theorem branchCount_mul_two_pow_bitLen (L_base d : ℕ) :
    branchCount L_base d * 2 ^ bitLen L_base d = 2 ^ halfBits L_base (d + 1) := by
  simp only [branchCount, ← pow_add, halfBits_succ_eq]

theorem branchCount_mul_two_pow_expL (L_base d : ℕ) :
    branchCount L_base d * 2 ^ expL L_base d = 2 ^ expL L_base (d + 1) := by
  simp only [branchCount, ← pow_add, expL, pow_succ]
  congr 1; ring

theorem two_pow_mul_branchCount (L_base d k : ℕ) :
    2 ^ k * branchCount L_base d = 2 ^ (k + 2 * L_base * 3 ^ d) := by
  simp only [branchCount, expL, ← pow_add]
  congr 1; ring

/-- Canonical binary split equivalence `Fin (2 ^ (a + b)) ≃ Fin (2 ^ a) × Fin (2 ^ b)`. -/
def splitFin (a b : ℕ) : Fin (2 ^ (a + b)) ≃ Fin (2 ^ a) × Fin (2 ^ b) where
  toFun x :=
    (⟨x.val / 2 ^ b, Nat.div_lt_of_lt_mul (by
        have hx : x.val < 2 ^ a * 2 ^ b := by simpa only [pow_add] using x.isLt
        rw [mul_comm]; exact hx)⟩,
     ⟨x.val % 2 ^ b, Nat.mod_lt _ (by positivity)⟩)
  invFun p :=
    ⟨p.1.val * 2 ^ b + p.2.val, by
      have h1 : p.1.val + 1 ≤ 2 ^ a := p.1.isLt
      have h2 : p.2.val < 2 ^ b := p.2.isLt
      have h3 : (p.1.val + 1) * 2 ^ b ≤ 2 ^ a * 2 ^ b := Nat.mul_le_mul_right _ h1
      rw [pow_add]
      nlinarith⟩
  left_inv x := by
    apply Fin.ext
    dsimp only
    rw [mul_comm, Nat.div_add_mod]
  right_inv p := by
    have hpos : 0 < 2 ^ b := by positivity
    apply Prod.ext <;> apply Fin.ext <;> dsimp only
    · rw [mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt p.2.isLt, add_zero]
    · rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]

theorem splitFin_symm_val (a b : ℕ) (p : Fin (2 ^ a) × Fin (2 ^ b)) :
    ((splitFin a b).symm p).val = p.1.val * 2 ^ b + p.2.val := by rfl

/-- Split a depth-`(d + 1)` query into its high half `a` and low half `b`. -/
def splitQuery (L_base d : ℕ) :
    Fin (2 ^ bitLen L_base (d + 1)) ≃
      Fin (2 ^ halfBits L_base (d + 1)) × Fin (2 ^ halfBits L_base (d + 1)) :=
  (finCongr (by rw [bitLen_eq_add_halfBits])).trans
    (splitFin (halfBits L_base (d + 1)) (halfBits L_base (d + 1)))

/-- Split a half-query at depth `d + 1` into a branch index `j : Fin (branchCount L_base d)` and
a depth-`d` subproblem query `y : Fin (2 ^ bitLen L_base d)`. -/
def splitHalf (L_base d : ℕ) :
    Fin (2 ^ halfBits L_base (d + 1)) ≃
      Fin (branchCount L_base d) × Fin (2 ^ bitLen L_base d) :=
  (finCongr (by rw [halfBits_succ_eq])).trans
    (splitFin (2 * expL L_base d) (bitLen L_base d))

theorem splitQuery_symm_val (L_base d : ℕ)
    (p : Fin (2 ^ halfBits L_base (d + 1)) × Fin (2 ^ halfBits L_base (d + 1))) :
    ((splitQuery L_base d).symm p).val = p.1.val * 2 ^ halfBits L_base (d + 1) + p.2.val := by
  rfl

theorem splitHalf_symm_val (L_base d : ℕ)
    (p : Fin (branchCount L_base d) × Fin (2 ^ bitLen L_base d)) :
    ((splitHalf L_base d).symm p).val = p.1.val * 2 ^ bitLen L_base d + p.2.val := by
  rfl

/-- Recursive top/bottom colored-predecessor instance family of depth `d`:
* At `d = 0`, an arbitrary `2 ^ L_base`-bit coloring of keys `j * 2 ^ (3 * L_base)`.
* At `d + 1`, a mode bit `σ` (`false` = BOT, `true` = TOP), a target prefix `aStar` (used in BOT
  mode), and `branchCount L_base d` independent depth-`d` sub-instances. -/
@[expose] def RecDB (L_base : ℕ) : ℕ → Type
  | 0 => Fin (2 ^ L_base) → Bool
  | d + 1 =>
    (Bool × Fin (2 ^ halfBits L_base (d + 1))) ×
      (Fin (branchCount L_base d) → RecDB L_base d)

/-- Computable `Fintype` instance on `RecDB L_base d`. -/
@[instance_reducible] def fintypeRecDB (L_base : ℕ) : ∀ d, Fintype (RecDB L_base d)
  | 0 => inferInstanceAs (Fintype (Fin (2 ^ L_base) → Bool))
  | d + 1 =>
    let _ : Fintype (RecDB L_base d) := fintypeRecDB L_base d
    inferInstanceAs (Fintype ((Bool × Fin (2 ^ halfBits L_base (d + 1))) ×
      (Fin (branchCount L_base d) → RecDB L_base d)))

instance instFintypeRecDB (L_base d : ℕ) : Fintype (RecDB L_base d) :=
  fintypeRecDB L_base d

theorem card_recDB_zero (L_base : ℕ) :
    Fintype.card (RecDB L_base 0) = 2 ^ (2 ^ L_base) := by
  change Fintype.card (Fin (2 ^ L_base) → Bool) = 2 ^ (2 ^ L_base)
  simp

theorem card_recDB_succ (L_base d : ℕ) :
    Fintype.card (RecDB L_base (d + 1)) =
      (2 * 2 ^ halfBits L_base (d + 1)) *
        (Fintype.card (RecDB L_base d)) ^ branchCount L_base d := by
  change Fintype.card ((Bool × Fin (2 ^ halfBits L_base (d + 1))) ×
    (Fin (branchCount L_base d) → RecDB L_base d)) = _
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
    Fintype.card_fun, Fintype.card_fin]

theorem card_recDB_pos (L_base d : ℕ) : 0 < Fintype.card (RecDB L_base d) := by
  induction d with
  | zero => rw [card_recDB_zero]; positivity
  | succ d ih =>
    rw [card_recDB_succ]
    have h1 : 0 < 2 * 2 ^ halfBits L_base (d + 1) := by positivity
    have h2 : 0 < (Fintype.card (RecDB L_base d)) ^ branchCount L_base d := pow_pos ih _
    exact Nat.mul_pos h1 h2

/-- Query validity predicate for `RecDB`: in BOT mode (`σ = false`), the high half of `x` must
match `aStar` and the low half `(j, y)` must be valid for `sub j`; in TOP mode (`σ = true`), the
high half `(j, y)` must be valid for `sub j` and the low half `b` is arbitrary. -/
def RecDB.validQuery {L_base : ℕ} :
    ∀ {d : ℕ}, RecDB L_base d → Fin (2 ^ bitLen L_base d) → Prop
  | 0, _, _ => True
  | d + 1, ((σ, aStar), sub), x =>
    let p := splitQuery L_base d x
    if σ then
      let q := splitHalf L_base d p.1
      (sub q.1).validQuery q.2
    else
      p.1 = aStar ∧
      let q := splitHalf L_base d p.2
      (sub q.1).validQuery q.2

/-- Target predecessor color for a query `x` on `Y : RecDB L_base d`. -/
def RecDB.evalColor {L_base : ℕ} :
    ∀ {d : ℕ}, RecDB L_base d → Fin (2 ^ bitLen L_base d) → Bool
  | 0, c, x =>
    c ⟨x.val / 2 ^ (3 * L_base), by
      have h4 : 2 ^ bitLen L_base 0 = 2 ^ L_base * 2 ^ (3 * L_base) := by
        rw [← pow_add]; congr 1; simp [bitLen, expL]; omega
      have hx : x.val < 2 ^ L_base * 2 ^ (3 * L_base) := h4 ▸ x.isLt
      exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hx)⟩
  | d + 1, ((σ, _), sub), x =>
    let p := splitQuery L_base d x
    if σ then
      let q := splitHalf L_base d p.1
      (sub q.1).evalColor q.2
    else
      let q := splitHalf L_base d p.2
      (sub q.1).evalColor q.2

theorem RecDB.validQuery_succ_false {L_base d : ℕ}
    (aStar : Fin (2 ^ halfBits L_base (d + 1)))
    (sub : Fin (branchCount L_base d) → RecDB L_base d)
    (x : Fin (2 ^ bitLen L_base (d + 1))) :
    RecDB.validQuery (d := d + 1) ((false, aStar), sub) x ↔
      (splitQuery L_base d x).1 = aStar ∧
        let q := splitHalf L_base d (splitQuery L_base d x).2
        (sub q.1).validQuery q.2 := by
  simp [RecDB.validQuery]

theorem RecDB.validQuery_succ_true {L_base d : ℕ}
    (aStar : Fin (2 ^ halfBits L_base (d + 1)))
    (sub : Fin (branchCount L_base d) → RecDB L_base d)
    (x : Fin (2 ^ bitLen L_base (d + 1))) :
    RecDB.validQuery (d := d + 1) ((true, aStar), sub) x ↔
      let q := splitHalf L_base d (splitQuery L_base d x).1
      (sub q.1).validQuery q.2 := by
  simp [RecDB.validQuery]

theorem RecDB.evalColor_zero {L_base : ℕ} (c : RecDB L_base 0)
    (x : Fin (2 ^ bitLen L_base 0)) (j : Fin (2 ^ L_base))
    (hj : j.val = x.val / 2 ^ (3 * L_base)) :
    RecDB.evalColor (d := 0) c x = c j := by
  simp only [RecDB.evalColor]
  congr 1; exact Fin.ext hj.symm

theorem RecDB.evalColor_succ_false {L_base d : ℕ}
    (aStar : Fin (2 ^ halfBits L_base (d + 1)))
    (sub : Fin (branchCount L_base d) → RecDB L_base d)
    (x : Fin (2 ^ bitLen L_base (d + 1))) :
    RecDB.evalColor (d := d + 1) ((false, aStar), sub) x =
      let q := splitHalf L_base d (splitQuery L_base d x).2
      (sub q.1).evalColor q.2 := by
  simp [RecDB.evalColor]

theorem RecDB.evalColor_succ_true {L_base d : ℕ}
    (aStar : Fin (2 ^ halfBits L_base (d + 1)))
    (sub : Fin (branchCount L_base d) → RecDB L_base d)
    (x : Fin (2 ^ bitLen L_base (d + 1))) :
    RecDB.evalColor (d := d + 1) ((true, aStar), sub) x =
      let q := splitHalf L_base d (splitQuery L_base d x).1
      (sub q.1).evalColor q.2 := by
  simp [RecDB.evalColor]

/-! ### Section 2: Zero-Error Round-Elimination Invariant, Base Case, and Step -/

/-- State of the zero-error round-elimination induction at remaining probe depth `d`:
`k` simultaneous subproblems, each with a dense query set `U i` (`density ≥ 1 / rhoDen`),
depth-`≤ d` read-only cell-probe trees, and a dense family `F` of `k`-tuples of depth-`d`
instances (`2 ^ P * |F| ≥ |RecDB d| ^ k`) answered with zero error. -/
structure RoundState (L_base S w d k P rhoDen : ℕ) where
  /-- Dense set of active queries for each of the `k` subproblems. -/
  U : Fin k → Finset (Fin (2 ^ bitLen L_base d))
  /-- Density lower bound `|U i| ≥ 2 ^ bitLen / rhoDen`. -/
  hU_dense : ∀ i, 2 ^ bitLen L_base d ≤ (U i).card * rhoDen
  /-- Read-only cell-probe decision tree for each subproblem and query. -/
  trees : Fin k → Fin (2 ^ bitLen L_base d) → ReadOnlyTree S w Bool
  /-- Depth upper bound `≤ d` for every query tree. -/
  hdepth : ∀ i x, (trees i x).depth ≤ d
  /-- Dense surviving family of `k`-tuples of depth-`d` database instances. -/
  F : Finset (Fin k → RecDB L_base d)
  /-- Density lower bound `2 ^ P * |F| ≥ |RecDB d| ^ k`. -/
  hF_dense : (Fintype.card (RecDB L_base d)) ^ k ≤ 2 ^ P * F.card
  /-- Memory table mapping each `k`-tuple of instances to `S` cells of `w`-bit words. -/
  mem : (Fin k → RecDB L_base d) → Mem S w
  /-- Zero-error correctness on every `Y ∈ F`, `i`, and valid query `x ∈ U i`. -/
  hcorrect : ∀ Y ∈ F, ∀ i x, x ∈ U i → (Y i).validQuery x →
    (trees i x).eval (mem Y) = (Y i).evalColor x

/-- **Base case (`d = 0`)**: depth-`0` trees are constant, fixing at least `k * 2 ^ L_base / rhoDen`
independent color bits of `Y ∈ F`, which contradicts `P * rhoDen < k * 2 ^ L_base`. -/
theorem roundState_zero_contra {L_base S w k P rhoDen : ℕ}
    (st : RoundState L_base S w 0 k P rhoDen)
    (_hrho : 1 ≤ rhoDen) (hcontra : P * rhoDen < k * 2 ^ L_base) : False := by
  classical
  have h4 : bitLen L_base 0 = L_base + 3 * L_base := by simp [bitLen, expL]; omega
  have h4pow : 2 ^ bitLen L_base 0 = 2 ^ L_base * 2 ^ (3 * L_base) := by
    rw [h4, pow_add]
  let bucket : Fin (2 ^ bitLen L_base 0) → Fin (2 ^ L_base) := fun x =>
    ⟨x.val / 2 ^ (3 * L_base), by
      have hx : x.val < 2 ^ L_base * 2 ^ (3 * L_base) := h4pow ▸ x.isLt
      exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hx)⟩
  let Hit : Fin k → Finset (Fin (2 ^ L_base)) := fun i => (st.U i).image bucket
  have hHit_card : ∀ i : Fin k, 2 ^ L_base ≤ (Hit i).card * rhoDen := by
    intro i
    have hfib : ∀ b : Fin (2 ^ L_base),
        (Finset.univ.filter (fun x : Fin (2 ^ bitLen L_base 0) => bucket x = b)).card ≤
          2 ^ (3 * L_base) := by
      intro b
      let e := (finCongr (show 2 ^ bitLen L_base 0 = 2 ^ (L_base + 3 * L_base) by rw [h4])).trans
        (splitFin L_base (3 * L_base))
      let f : Fin (2 ^ bitLen L_base 0) → Fin (2 ^ (3 * L_base)) := fun x => (e x).2
      have hinj_on : Set.InjOn f
          (Finset.univ.filter (fun x : Fin (2 ^ bitLen L_base 0) => bucket x = b)) := by
        intro x hx y hy hxy
        have hbx : bucket x = b := (mem_filter.mp hx).2
        have hby : bucket y = b := (mem_filter.mp hy).2
        have he1 : (e x).1 = (e y).1 := by
          apply Fin.ext
          change x.val / 2 ^ (3 * L_base) = y.val / 2 ^ (3 * L_base)
          exact congrArg Fin.val (hbx.trans hby.symm)
        exact e.injective (Prod.ext he1 hxy)
      calc (Finset.univ.filter (fun x : Fin (2 ^ bitLen L_base 0) => bucket x = b)).card
          = ((Finset.univ.filter (fun x => bucket x = b)).image f).card :=
            (Finset.card_image_of_injOn hinj_on).symm
        _ ≤ Fintype.card (Fin (2 ^ (3 * L_base))) := Finset.card_le_univ _
        _ = 2 ^ (3 * L_base) := Fintype.card_fin _
    have hU_le : (st.U i).card ≤ (Hit i).card * 2 ^ (3 * L_base) := by
      have hsub : st.U i ⊆ (Hit i).biUnion (fun b =>
          Finset.univ.filter (fun x : Fin (2 ^ bitLen L_base 0) => bucket x = b)) := by
        intro x hx
        exact mem_biUnion.mpr
          ⟨bucket x, mem_image.mpr ⟨x, hx, rfl⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
      calc (st.U i).card
          ≤ ((Hit i).biUnion (fun b =>
              Finset.univ.filter (fun x => bucket x = b))).card := Finset.card_le_card hsub
        _ ≤ ∑ b ∈ Hit i,
              (Finset.univ.filter (fun x => bucket x = b)).card := Finset.card_biUnion_le
        _ ≤ ∑ _b ∈ Hit i, 2 ^ (3 * L_base) := Finset.sum_le_sum fun b _ => hfib b
        _ = (Hit i).card * 2 ^ (3 * L_base) := by simp
    have hd : 2 ^ L_base * 2 ^ (3 * L_base) ≤ (st.U i).card * rhoDen :=
      h4pow ▸ st.hU_dense i
    have hmul : 2 ^ L_base * 2 ^ (3 * L_base) ≤ ((Hit i).card * rhoDen) * 2 ^ (3 * L_base) := by
      calc 2 ^ L_base * 2 ^ (3 * L_base) ≤ (st.U i).card * rhoDen := hd
        _ ≤ ((Hit i).card * 2 ^ (3 * L_base)) * rhoDen := Nat.mul_le_mul_right _ hU_le
        _ = ((Hit i).card * rhoDen) * 2 ^ (3 * L_base) := by ring
    exact Nat.le_of_mul_le_mul_right hmul (by positivity)
  let fixedPairs : Finset (Fin k × Fin (2 ^ L_base)) :=
    Finset.univ.filter (fun p => p.2 ∈ Hit p.1)
  let freePairs : Finset (Fin k × Fin (2 ^ L_base)) := Finset.univ \ fixedPairs
  have hfixed_card : fixedPairs.card = ∑ i : Fin k, (Hit i).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.card_filter]
    congr 1; ext b; simp
  have hsum_pairs : fixedPairs.card + freePairs.card = k * 2 ^ L_base := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ fixedPairs)
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h1
    dsimp only [freePairs]
    omega
  have hfixed_val : ∀ p ∈ fixedPairs, ∃ v : Bool, ∀ Y ∈ st.F, Y p.1 p.2 = v := by
    intro p hp
    have hmem : p.2 ∈ Hit p.1 := (mem_filter.mp hp).2
    obtain ⟨x, hxU, hbx⟩ := mem_image.mp hmem
    obtain ⟨a, ha⟩ := ReadOnlyTree.exists_const_of_depth_zero (st.trees p.1 x)
      (Nat.eq_zero_of_le_zero (st.hdepth p.1 x))
    refine ⟨a, fun Y hYF => ?_⟩
    have hcor := st.hcorrect Y hYF p.1 x hxU trivial
    rw [ha (st.mem Y)] at hcor
    have heval : (Y p.1).evalColor x = Y p.1 (bucket x) := rfl
    rw [heval, hbx] at hcor
    exact hcor.symm
  let restrictFree : (Fin k → RecDB L_base 0) → ({ p // p ∈ freePairs } → Bool) :=
    fun Y p => Y p.1.1 p.1.2
  have hinj_F : Set.InjOn restrictFree st.F := by
    intro Y₁ hY₁ Y₂ hY₂ heq
    funext i b
    by_cases hfix : (i, b) ∈ fixedPairs
    · obtain ⟨v, hv⟩ := hfixed_val (i, b) hfix
      exact (hv Y₁ hY₁).trans (hv Y₂ hY₂).symm
    · have hfree : (i, b) ∈ freePairs := mem_sdiff.mpr ⟨mem_univ _, hfix⟩
      exact congrFun heq ⟨(i, b), hfree⟩
  have hF_le : st.F.card ≤ 2 ^ freePairs.card := by
    calc st.F.card = (st.F.image restrictFree).card := (Finset.card_image_of_injOn hinj_F).symm
      _ ≤ Fintype.card ({ p // p ∈ freePairs } → Bool) := Finset.card_le_univ _
      _ = 2 ^ freePairs.card := by simp
  have hF_pos : 0 < st.F.card := by
    have hpos : 0 < (Fintype.card (RecDB L_base 0)) ^ k :=
      pow_pos (card_recDB_pos L_base 0) k
    have hd := st.hF_dense
    by_contra h0
    have hFz : st.F.card = 0 := by omega
    rw [hFz, mul_zero] at hd
    omega
  have hcard_total : (Fintype.card (RecDB L_base 0)) ^ k = 2 ^ (k * 2 ^ L_base) := by
    rw [card_recDB_zero, ← pow_mul, mul_comm]
  have hpow_le : 2 ^ fixedPairs.card ≤ 2 ^ P := by
    have h1 : st.F.card * 2 ^ fixedPairs.card ≤ st.F.card * 2 ^ P := by
      calc st.F.card * 2 ^ fixedPairs.card
          ≤ 2 ^ freePairs.card * 2 ^ fixedPairs.card := Nat.mul_le_mul_right _ hF_le
        _ = 2 ^ (freePairs.card + fixedPairs.card) := (pow_add 2 _ _).symm
        _ = 2 ^ (k * 2 ^ L_base) := by rw [add_comm, hsum_pairs]
        _ = (Fintype.card (RecDB L_base 0)) ^ k := hcard_total.symm
        _ ≤ 2 ^ P * st.F.card := st.hF_dense
        _ = st.F.card * 2 ^ P := mul_comm _ _
    exact Nat.le_of_mul_le_mul_left h1 hF_pos
  have hfix_le_P : fixedPairs.card ≤ P := by
    by_contra hgt
    have h1 : 2 ^ P < 2 ^ fixedPairs.card :=
      Nat.pow_lt_pow_right (by omega : 1 < 2) (by omega)
    omega
  have hsum_hit : k * 2 ^ L_base ≤ fixedPairs.card * rhoDen := by
    rw [hfixed_card, Finset.sum_mul]
    calc k * 2 ^ L_base = ∑ _i : Fin k, 2 ^ L_base := by simp
      _ ≤ ∑ i : Fin k, (Hit i).card * rhoDen := Finset.sum_le_sum fun i _ => hHit_card i
  have h1 : fixedPairs.card * rhoDen ≤ P * rhoDen := Nat.mul_le_mul_right rhoDen hfix_le_P
  omega

/-- Parameter `M` bounding `Nat.log 2 (k * 2 ^ halfBits) + 1` in one round-elimination step. -/
def stepLogBound (L_base d k : ℕ) : ℕ :=
  2 * expL L_base (d + 1) + Nat.log 2 k + 2

theorem stepLogBound_eq (L_base d k : ℕ) :
    stepLogBound L_base d k = 2 * expL L_base (d + 1) + Nat.log 2 k + 2 := by rfl

/-- Degree threshold `D` balancing the greedy hitting set against Type-1 root-cell publication. -/
def stepDeg (L_base S d k : ℕ) : ℕ :=
  Nat.sqrt ((S / k + 1) * stepLogBound L_base d k) + 1

theorem stepDeg_eq (L_base S d k : ℕ) :
    stepDeg L_base S d k = Nat.sqrt ((S / k + 1) * stepLogBound L_base d k) + 1 := by rfl

/-- **One zero-error round-elimination step (`d + 1 → d`)**:
reduces probe depth by `1` while multiplying the number of simultaneous subproblems by
`≈ branchCount L_base d / (256 * rhoDen ^ 2)`, increasing `rhoDen` by `8×`, and increasing the
deficiency `P` by `1 + (2 * k * stepDeg + stepLogBound) * w`. -/
theorem roundState_step {L_base S w d k P rhoDen : ℕ}
    (hS : 0 < S) (hk : 1 ≤ k) (hrho : 1 ≤ rhoDen)
    (hPcond : P = 0 ∨ 32 * rhoDen * (P + 1) ≤ k)
    (st : RoundState L_base S w (d + 1) k P rhoDen) :
    ∃ k' : ℕ,
      1 ≤ k' ∧
      k' ≤ k * branchCount L_base d ∧
      k * branchCount L_base d ≤ 256 * rhoDen ^ 2 * k' ∧
      Nonempty (RoundState L_base S w d k'
        (P + 1 + (2 * k * stepDeg L_base S d k + stepLogBound L_base d k) * w)
        (8 * rhoDen)) := by
  classical
  let A := Fin (2 ^ halfBits L_base (d + 1))
  let B := Fin (2 ^ halfBits L_base (d + 1))
  let eQ := splitQuery L_base d
  let eH := splitHalf L_base d
  let M := stepLogBound L_base d k
  let D := stepDeg L_base S d k
  have hD_pos : 1 ≤ D := by dsimp only [D, stepDeg]; omega
  -- Step 1: Decompose each U i ⊆ A × B into dense high-half fibers Agood i.
  let Uab : Fin k → Finset (A × B) := fun i => (st.U i).image eQ
  let Ufiber : Fin k → A → Finset B := fun i a =>
    Finset.univ.filter (fun b : B => (a, b) ∈ Uab i)
  let Agood : Fin k → Finset A := fun i =>
    Finset.univ.filter (fun a : A => 2 ^ halfBits L_base (d + 1) ≤ (Ufiber i a).card * (2 * rhoDen))
  have hAgood_dense : ∀ i : Fin k,
      2 ^ halfBits L_base (d + 1) ≤ (Agood i).card * (2 * rhoDen) := by
    intro i
    have hcard_Uab : (Uab i).card = (st.U i).card :=
      Finset.card_image_of_injective _ eQ.injective
    have hdense_ab : Fintype.card A * Fintype.card B ≤ (Uab i).card * rhoDen := by
      dsimp only [A, B]
      rw [hcard_Uab, Fintype.card_fin, ← pow_add, ← bitLen_eq_add_halfBits]
      exact st.hU_dense i
    have h := exists_dense_fibers hrho (U := Uab i) hdense_ab
    simpa only [Agood, Ufiber, A, B, Fintype.card_fin] using h
  -- Step 2: Classify each coordinate i into Type 1 (low-degree) vs Type 2 (high-degree).
  let rootNbr : Fin k → A → Finset (Fin S) := fun i a =>
    (Ufiber i a).biUnion (fun b => (st.trees i (eQ.symm (a, b))).rootCellSet)
  let G : Fin k → Finset A := fun i => (Agood i).filter (fun a => (rootNbr i a).card ≤ D)
  let A' : Fin k → Finset A := fun i => (Agood i).filter (fun a => ¬ (rootNbr i a).card ≤ D)
  let isType1 : Fin k → Prop := fun i =>
    2 ^ halfBits L_base (d + 1) ≤ (G i).card * (4 * rhoDen)
  have htype2_dense : ∀ i : Fin k, ¬ isType1 i →
      2 ^ halfBits L_base (d + 1) ≤ (A' i).card * (4 * rhoDen) := by
    intro i hnot
    have hpart : (G i).card + (A' i).card = (Agood i).card :=
      card_filter_add_not (Agood i) (fun a => (rootNbr i a).card ≤ D)
    have hd := hAgood_dense i
    dsimp only [isType1] at hnot
    have h2 : (Agood i).card * (4 * rhoDen) = (G i).card * (4 * rhoDen) +
        (A' i).card * (4 * rhoDen) := by rw [← hpart, Nat.add_mul]
    have h3 : 2 * 2 ^ halfBits L_base (d + 1) ≤ (Agood i).card * (4 * rhoDen) := by
      have : (Agood i).card * (4 * rhoDen) = 2 * ((Agood i).card * (2 * rhoDen)) := by ring
      omega
    omega
  -- Step 3: Greedy hitting set Htop across all Type-2 high-degree pairs (i, a).
  let Vhyper : Finset (Fin k × A) :=
    Finset.univ.filter (fun p => ¬ isType1 p.1 ∧ p.2 ∈ A' p.1)
  have hVhyper_deg : ∀ p ∈ Vhyper, D ≤ (rootNbr p.1 p.2).card := by
    intro p hp
    have ha' := (mem_filter.mp hp).2.2
    have hgt := (mem_filter.mp ha').2
    omega
  obtain ⟨Htop, hHtop_card, hHtop_hit⟩ :=
    exists_hitting_set hS hD_pos Vhyper (fun p => rootNbr p.1 p.2) hVhyper_deg
  have hHtop_le : Htop.card ≤ k * D + M := by
    have hVcard : Vhyper.card ≤ k * 2 ^ halfBits L_base (d + 1) := by
      calc Vhyper.card ≤ Fintype.card (Fin k × A) := Finset.card_le_univ _
        _ = k * 2 ^ halfBits L_base (d + 1) := by simp [A]
    have hlog_le : Nat.log 2 Vhyper.card + 1 ≤ M := by
      by_cases hV0 : Vhyper.card = 0
      · rw [hV0]; simp [M, stepLogBound]
      · have hk_lt : k < 2 ^ (Nat.log 2 k + 1) :=
          Nat.lt_pow_succ_log_self (by omega : 1 < 2) k
        have hVlt : Vhyper.card < 2 ^ (2 * expL L_base (d + 1) + Nat.log 2 k + 1) := by
          calc Vhyper.card ≤ k * 2 ^ halfBits L_base (d + 1) := hVcard
            _ < 2 ^ (Nat.log 2 k + 1) * 2 ^ halfBits L_base (d + 1) :=
                Nat.mul_lt_mul_of_pos_right hk_lt (by positivity)
            _ = 2 ^ (2 * expL L_base (d + 1) + Nat.log 2 k + 1) := by
                rw [← pow_add]; congr 1; simp [halfBits]; omega
        have hlt := Nat.log_lt_of_lt_pow hV0 hVlt
        dsimp only [M, stepLogBound]
        omega
    have hDsq : (S / k + 1) * M < D * D := Nat.lt_succ_sqrt ((S / k + 1) * M)
    have hSk : S < k * (S / k + 1) := Nat.lt_mul_div_succ S hk
    have hMpos : 0 < M := by dsimp only [M, stepLogBound]; omega
    have hSM_lt : S * M < k * (D * D) := by
      calc S * M < (k * (S / k + 1)) * M := Nat.mul_lt_mul_of_pos_right hSk hMpos
        _ = k * ((S / k + 1) * M) := by ring
        _ < k * (D * D) := Nat.mul_lt_mul_of_pos_left hDsq hk
    have hdiv_le : (S / D) * M ≤ k * D := by
      have hmul : (S / D) * M * D < (k * D) * D := by
        calc (S / D) * M * D = ((S / D) * D) * M := by ring
          _ ≤ S * M := Nat.mul_le_mul_right M (Nat.div_mul_le_self S D)
          _ < k * (D * D) := hSM_lt
          _ = (k * D) * D := by ring
      exact le_of_lt (Nat.lt_of_mul_lt_mul_right hmul)
    calc Htop.card ≤ (S / D + 1) * (Nat.log 2 Vhyper.card + 1) := hHtop_card
      _ ≤ (S / D + 1) * M := Nat.mul_le_mul_left _ hlog_le
      _ = (S / D) * M + M := by ring
      _ ≤ k * D + M := Nat.add_le_add_right hdiv_le M
  -- Step 4: Fix (σ*, a*) across all k coordinates via Chernoff + pigeonhole (or trivial at P = 0).
  let TopType := Bool × A
  let SubType := Fin (branchCount L_base d) → RecDB L_base d
  let goodTop : Fin k → Finset TopType := fun i =>
    Finset.univ.filter (fun p : TopType =>
      if isType1 i then p.1 = false ∧ p.2 ∈ G i else p.1 = true)
  have hgoodTop_dense : ∀ i : Fin k,
      1 * Fintype.card TopType ≤ (8 * rhoDen) * (goodTop i).card := by
    intro i
    have hcard_top : Fintype.card TopType = 2 * 2 ^ halfBits L_base (d + 1) := by
      simp [TopType, A]
    rw [one_mul, hcard_top]
    by_cases ht1 : isType1 i
    · have hcard_g : (goodTop i).card = (G i).card := by
        have : goodTop i = (G i).image (fun a => (false, a)) := by
          ext ⟨b, a⟩
          simp only [goodTop, ht1, ↓reduceIte, mem_filter, mem_univ, true_and, mem_image]
          constructor
          · rintro ⟨rfl, ha⟩; exact ⟨a, ha, rfl⟩
          · rintro ⟨a', ha', heq⟩; cases heq; exact ⟨rfl, ha'⟩
        rw [this, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
      rw [hcard_g]
      have hd : 2 ^ halfBits L_base (d + 1) ≤ (G i).card * (4 * rhoDen) := ht1
      calc 2 * 2 ^ halfBits L_base (d + 1)
          ≤ 2 * ((G i).card * (4 * rhoDen)) := Nat.mul_le_mul_left 2 hd
        _ = (8 * rhoDen) * (G i).card := by ring
    · have hcard_g : (goodTop i).card = 2 ^ halfBits L_base (d + 1) := by
        have : goodTop i = (Finset.univ : Finset A).image (fun a => (true, a)) := by
          ext ⟨b, a⟩
          simp only [goodTop, ht1, ↓reduceIte, mem_filter, mem_univ, true_and, mem_image]
          constructor
          · intro hb; subst hb; exact ⟨a, rfl⟩
          · rintro ⟨a', heq⟩; cases heq; rfl
        rw [this, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
          Finset.card_univ, Fintype.card_fin]
      rw [hcard_g]
      have : 2 ≤ 8 * rhoDen := by omega
      exact Nat.mul_le_mul_right _ this
  let combine : (Fin k → TopType) → (Fin k → SubType) → (Fin k → RecDB L_base (d + 1)) :=
    fun π R i => (π i, R i)
  have hcombine_inj : Function.Injective (fun p : (Fin k → TopType) × (Fin k → SubType) =>
      combine p.1 p.2) := by
    rintro ⟨π₁, R₁⟩ ⟨π₂, R₂⟩ h
    apply Prod.ext <;> funext i
    · exact congrArg Prod.fst (congrFun h i)
    · exact congrArg Prod.snd (congrFun h i)
  have hcombine_surj : ∀ Y : Fin k → RecDB L_base (d + 1),
      ∃ π R, combine π R = Y :=
    fun Y => ⟨fun i => (Y i).1, fun i => (Y i).2, funext fun i => Prod.eta (Y i)⟩
  let fiberF : (Fin k → TopType) → Finset (Fin k → SubType) := fun π =>
    Finset.univ.filter (fun R => combine π R ∈ st.F)
  have hF_sum : st.F.card = ∑ π : Fin k → TopType, (fiberF π).card := by
    have h1 : st.F.card = (Finset.univ.filter (fun p : (Fin k → TopType) × (Fin k → SubType) =>
        combine p.1 p.2 ∈ st.F)).card := by
      symm
      refine Finset.card_bij (fun p _ => combine p.1 p.2)
        (fun p hp => (mem_filter.mp hp).2)
        (fun _ _ _ _ h => hcombine_inj h)
        (fun Y hY => by
          obtain ⟨π, R, rfl⟩ := hcombine_surj Y
          exact ⟨(π, R), mem_filter.mpr ⟨mem_univ _, hY⟩, rfl⟩)
    rw [h1, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [← Finset.card_filter]
  have hsub_card_eq : Fintype.card (Fin k → SubType) =
      (Fintype.card (RecDB L_base d)) ^ (k * branchCount L_base d) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, ← pow_mul, mul_comm]
  have htot_card_eq : (Fintype.card (RecDB L_base (d + 1))) ^ k =
      (Fintype.card TopType) ^ k *
        (Fintype.card (RecDB L_base d)) ^ (k * branchCount L_base d) := by
    rw [card_recDB_succ, mul_pow, ← pow_mul, mul_comm (branchCount L_base d) k]
    have hct : Fintype.card TopType = 2 * 2 ^ halfBits L_base (d + 1) := by simp [TopType, A]
    rw [hct]
  have hexists_pi : ∃ πStar : Fin k → TopType,
      k ≤ 32 * rhoDen * (Finset.univ.filter (fun i : Fin k => πStar i ∈ goodTop i)).card ∧
      (Fintype.card (RecDB L_base d)) ^ (k * branchCount L_base d) ≤
        2 ^ (P + 1) * (fiberF πStar).card := by
    rcases hPcond with rfl | hPge
    · have hFuniv : st.F = Finset.univ := by
        apply Finset.eq_univ_of_card
        have hle := Finset.card_le_univ st.F
        have hge := st.hF_dense
        rw [Fintype.card_fun, Fintype.card_fin] at hle ⊢
        simp only [pow_zero, one_mul] at hge
        exact le_antisymm hle hge
      have hne : ∀ i : Fin k, (goodTop i).Nonempty := by
        intro i
        have hd := hgoodTop_dense i
        have hpos : 0 < Fintype.card TopType := by simp [TopType, A]
        rw [Finset.nonempty_iff_ne_empty]
        intro h0; rw [h0, Finset.card_empty, mul_zero] at hd; omega
      let πStar : Fin k → TopType := fun i => Classical.choose (hne i)
      have hπgood : ∀ i, πStar i ∈ goodTop i := fun i => Classical.choose_spec (hne i)
      refine ⟨πStar, ?_, ?_⟩
      · have hall : Finset.univ.filter (fun i : Fin k => πStar i ∈ goodTop i) = Finset.univ := by
          ext i; simp [hπgood i]
        rw [hall, Finset.card_univ, Fintype.card_fin]
        exact Nat.le_mul_of_pos_left k (by omega)
      · have hfib_univ : fiberF πStar = Finset.univ := by
          ext R; simp [fiberF, hFuniv]
        rw [hfib_univ, Finset.card_univ, hsub_card_eq]
        exact Nat.le_mul_of_pos_left _ (by positivity)
    · let Bad : Finset (Fin k → TopType) := Finset.univ.filter (fun π =>
        4 * (8 * rhoDen) * (Finset.univ.filter (fun i : Fin k => π i ∈ goodTop i)).card ≤ 1 * k)
      have h48 : 4 * (8 * rhoDen) = 32 * rhoDen := by ring
      have hBad_card : 2 ^ (P + 1) * Bad.card ≤ (Fintype.card TopType) ^ k :=
        card_few_good_le (pNum := 1) (pDen := 8 * rhoDen) (P := P)
          (by omega) (by omega) goodTop hgoodTop_dense (by rw [h48, one_mul]; exact hPge)
      have hBad_sum_le : 2 * (∑ π ∈ Bad, (fiberF π).card) ≤ st.F.card := by
        have hsub_le : ∑ π ∈ Bad, (fiberF π).card ≤
            Bad.card * (Fintype.card (RecDB L_base d)) ^ (k * branchCount L_base d) := by
          calc ∑ π ∈ Bad, (fiberF π).card
              ≤ ∑ _π ∈ Bad, Fintype.card (Fin k → SubType) :=
                Finset.sum_le_sum fun π _ => Finset.card_le_univ (fiberF π)
            _ = Bad.card * Fintype.card (Fin k → SubType) := by simp
            _ = Bad.card * (Fintype.card (RecDB L_base d)) ^ (k * branchCount L_base d) := by
                rw [hsub_card_eq]
        have hmul : 2 ^ P * (2 * ∑ π ∈ Bad, (fiberF π).card) ≤ 2 ^ P * st.F.card := by
          calc 2 ^ P * (2 * ∑ π ∈ Bad, (fiberF π).card)
              = 2 ^ (P + 1) * ∑ π ∈ Bad, (fiberF π).card := by rw [pow_succ]; ring
            _ ≤ 2 ^ (P + 1) *
                  (Bad.card * (Fintype.card (RecDB L_base d)) ^ (k * branchCount L_base d)) :=
                Nat.mul_le_mul_left _ hsub_le
            _ = (2 ^ (P + 1) * Bad.card) *
                  (Fintype.card (RecDB L_base d)) ^ (k * branchCount L_base d) := by ring
            _ ≤ (Fintype.card TopType) ^ k *
                  (Fintype.card (RecDB L_base d)) ^ (k * branchCount L_base d) :=
                Nat.mul_le_mul_right _ hBad_card
            _ = (Fintype.card (RecDB L_base (d + 1))) ^ k := htot_card_eq.symm
            _ ≤ 2 ^ P * st.F.card := st.hF_dense
        exact Nat.le_of_mul_le_mul_left hmul (by positivity)
      let Good := Finset.univ \ Bad
      have hGood_sum : st.F.card ≤ 2 * (∑ π ∈ Good, (fiberF π).card) := by
        have hsplit : ∑ π ∈ Good, (fiberF π).card + ∑ π ∈ Bad, (fiberF π).card = st.F.card := by
          rw [hF_sum, Finset.sum_sdiff (Finset.subset_univ Bad)]
        omega
      have hGood_ne : Good.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h0
        rw [h0, Finset.sum_empty, mul_zero] at hGood_sum
        have hFpos : 0 < st.F.card := by
          have hpos : 0 < (Fintype.card (RecDB L_base (d + 1))) ^ k :=
            pow_pos (card_recDB_pos L_base (d + 1)) k
          have hd := st.hF_dense
          by_contra hc; have hFz : st.F.card = 0 := by omega
          rw [hFz, mul_zero] at hd; omega
        omega
      obtain ⟨πStar, hπStarG, hπStarMax⟩ :=
        Finset.exists_max_image Good (fun π => (fiberF π).card) hGood_ne
      refine ⟨πStar, ?_, ?_⟩
      · have hnotBad : πStar ∉ Bad := (mem_sdiff.mp hπStarG).2
        simp only [Bad, mem_filter, mem_univ, true_and, not_le, h48, one_mul] at hnotBad
        exact le_of_lt hnotBad
      · have hsum_le_max : ∑ π ∈ Good, (fiberF π).card ≤
            (Fintype.card TopType) ^ k * (fiberF πStar).card := by
          calc ∑ π ∈ Good, (fiberF π).card
              ≤ ∑ _π ∈ Good, (fiberF πStar).card := Finset.sum_le_sum hπStarMax
            _ = Good.card * (fiberF πStar).card := by simp
            _ ≤ Fintype.card (Fin k → TopType) * (fiberF πStar).card :=
                Nat.mul_le_mul_right _ (Finset.card_le_univ Good)
            _ = (Fintype.card TopType) ^ k * (fiberF πStar).card := by
                rw [Fintype.card_fun, Fintype.card_fin]
        have hmul : (Fintype.card TopType) ^ k *
              (Fintype.card (RecDB L_base d)) ^ (k * branchCount L_base d) ≤
            (Fintype.card TopType) ^ k * (2 ^ (P + 1) * (fiberF πStar).card) := by
          calc (Fintype.card TopType) ^ k *
                (Fintype.card (RecDB L_base d)) ^ (k * branchCount L_base d)
              = (Fintype.card (RecDB L_base (d + 1))) ^ k := htot_card_eq.symm
            _ ≤ 2 ^ P * st.F.card := st.hF_dense
            _ ≤ 2 ^ P * (2 * ∑ π ∈ Good, (fiberF π).card) := Nat.mul_le_mul_left _ hGood_sum
            _ = 2 ^ (P + 1) * ∑ π ∈ Good, (fiberF π).card := by rw [pow_succ]; ring
            _ ≤ 2 ^ (P + 1) * ((Fintype.card TopType) ^ k * (fiberF πStar).card) :=
                Nat.mul_le_mul_left _ hsum_le_max
            _ = (Fintype.card TopType) ^ k * (2 ^ (P + 1) * (fiberF πStar).card) := by ring
        have hTopPos : 0 < (Fintype.card TopType) ^ k := by
          have : 0 < Fintype.card TopType := by simp [TopType, A]
          exact pow_pos this k
        exact Nat.le_of_mul_le_mul_left hmul hTopPos
  obtain ⟨πStar, hIgood_card, hFmid_dense⟩ := hexists_pi
  let Igood : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => πStar i ∈ goodTop i)
  let Fmid : Finset (Fin k → SubType) := fiberF πStar
  -- Step 5: Publish H* = Htop ∪ ⋃_{i ∈ Igood, Type 1} rootNbr i (πStar i).2 and fix memory on H*.
  let Hstar : Finset (Fin S) :=
    Htop ∪ (Igood.filter isType1).biUnion (fun i => rootNbr i (πStar i).2)
  have hHstar_card : Hstar.card ≤ 2 * k * D + M := by
    have hbi_le : ((Igood.filter isType1).biUnion (fun i => rootNbr i (πStar i).2)).card ≤
        k * D := by
      calc ((Igood.filter isType1).biUnion (fun i => rootNbr i (πStar i).2)).card
          ≤ ∑ i ∈ Igood.filter isType1, (rootNbr i (πStar i).2).card := Finset.card_biUnion_le
        _ ≤ ∑ _i ∈ Igood.filter isType1, D := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hiG : i ∈ Igood := (mem_filter.mp hi).1
            have ht1 : isType1 i := (mem_filter.mp hi).2
            have hgood_i := (mem_filter.mp hiG).2
            simp only [goodTop, ht1, ↓reduceIte, mem_filter, mem_univ, true_and] at hgood_i
            exact (mem_filter.mp hgood_i.2).2
        _ = (Igood.filter isType1).card * D := by simp
        _ ≤ k * D := Nat.mul_le_mul_right D (le_trans (Finset.card_le_univ _) (by simp))
    calc Hstar.card ≤ Htop.card +
          ((Igood.filter isType1).biUnion (fun i => rootNbr i (πStar i).2)).card :=
          Finset.card_union_le _ _
      _ ≤ (k * D + M) + k * D := Nat.add_le_add hHtop_le hbi_le
      _ = 2 * k * D + M := by ring
  let gMem : (Fin k → SubType) → ({ c // c ∈ Hstar } → Fin (2 ^ w)) :=
    fun R c => st.mem (combine πStar R) c.1
  have hTpos : 0 < (Fintype.card (RecDB L_base d)) ^ (k * branchCount L_base d) :=
    pow_pos (card_recDB_pos L_base d) _
  obtain ⟨vSub, hvSub⟩ := exists_dense_slice Fmid gMem hFmid_dense hTpos
  let Fval : Finset (Fin k → SubType) := Fmid.filter (fun R => gMem R = vSub)
  let P' := P + 1 + (2 * k * D + M) * w
  have hFval_dense : (Fintype.card (RecDB L_base d)) ^ (k * branchCount L_base d) ≤
      2 ^ P' * Fval.card := by
    have hcard_vals : Fintype.card ({ c // c ∈ Hstar } → Fin (2 ^ w)) = 2 ^ (Hstar.card * w) := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, ← pow_mul, mul_comm]
    rw [hcard_vals] at hvSub
    have hpow_le : 2 ^ (P + 1) * 2 ^ (Hstar.card * w) ≤ 2 ^ P' := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by omega)
        (Nat.add_le_add_left (Nat.mul_le_mul_right w hHstar_card) (P + 1))
    exact le_trans hvSub (Nat.mul_le_mul_right _ hpow_le)
  let val : Fin S → Fin (2 ^ w) := fun c =>
    if hc : c ∈ Hstar then vSub ⟨c, hc⟩ else ⟨0, by positivity⟩
  have hval_agree : ∀ R ∈ Fval, ∀ c ∈ Hstar, st.mem (combine πStar R) c = val c := by
    intro R hR c hc
    have hgm : gMem R = vSub := (mem_filter.mp hR).2
    have := congrFun hgm ⟨c, hc⟩
    simpa only [gMem, val, hc, ↓reduceDIte] using this
  -- Step 6: Extract dense queryable pairs V_i ⊆ Fin (branchCount d) × Fin (2 ^ bitLen d).
  let Vset : Fin k → Finset (Fin (branchCount L_base d) × Fin (2 ^ bitLen L_base d)) := fun i =>
    if isType1 i then (Ufiber i (πStar i).2).image eH else (A' i).image eH
  have hVset_dense : ∀ i ∈ Igood,
      branchCount L_base d * 2 ^ bitLen L_base d ≤ (Vset i).card * (4 * rhoDen) := by
    intro i hi
    have hgood_i := (mem_filter.mp hi).2
    have hhalf : branchCount L_base d * 2 ^ bitLen L_base d = 2 ^ halfBits L_base (d + 1) := by
      simp only [branchCount, ← pow_add, halfBits_succ_eq]
    rw [hhalf]
    by_cases ht1 : isType1 i
    · simp only [Vset, ht1, ↓reduceIte, Finset.card_image_of_injective _ eH.injective]
      simp only [goodTop, ht1, ↓reduceIte, mem_filter, mem_univ, true_and] at hgood_i
      have hAg : (πStar i).2 ∈ Agood i := (mem_filter.mp hgood_i.2).1
      have hd := (mem_filter.mp hAg).2
      calc 2 ^ halfBits L_base (d + 1) ≤ (Ufiber i (πStar i).2).card * (2 * rhoDen) := hd
        _ ≤ (Ufiber i (πStar i).2).card * (4 * rhoDen) := Nat.mul_le_mul_left _ (by omega)
    · simp only [Vset, ht1, ↓reduceIte, Finset.card_image_of_injective _ eH.injective]
      exact htype2_dense i ht1
  -- Step 7: Pick surviving subproblem coordinates K' = {(i, j) | i ∈ Igood ∧ j ∈ Alive i}.
  let Vfiber : Fin k → Fin (branchCount L_base d) → Finset (Fin (2 ^ bitLen L_base d)) :=
    fun i j => Finset.univ.filter (fun y => (j, y) ∈ Vset i)
  let Alive : Fin k → Finset (Fin (branchCount L_base d)) := fun i =>
    Finset.univ.filter (fun j => 2 ^ bitLen L_base d ≤ (Vfiber i j).card * (8 * rhoDen))
  have hAlive_dense : ∀ i ∈ Igood,
      branchCount L_base d ≤ (Alive i).card * (8 * rhoDen) := by
    intro i hi
    have hdense : Fintype.card (Fin (branchCount L_base d)) *
        Fintype.card (Fin (2 ^ bitLen L_base d)) ≤ (Vset i).card * (4 * rhoDen) := by
      simpa only [Fintype.card_fin] using hVset_dense i hi
    have h := exists_dense_fibers (by omega : 1 ≤ 4 * rhoDen) (U := Vset i) hdense
    have h8 : 2 * (4 * rhoDen) = 8 * rhoDen := by ring
    simpa only [Alive, Vfiber, Fintype.card_fin, h8] using h
  let K' : Finset (Fin k × Fin (branchCount L_base d)) :=
    Finset.univ.filter (fun p => p.1 ∈ Igood ∧ p.2 ∈ Alive p.1)
  have hK'_card_eq : K'.card = ∑ i ∈ Igood, (Alive i).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    have h1 : ∑ i : Fin k, ∑ j : Fin (branchCount L_base d),
        (if i ∈ Igood ∧ j ∈ Alive i then 1 else 0) =
        ∑ i ∈ Igood, ∑ j : Fin (branchCount L_base d), if j ∈ Alive i then 1 else 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ Igood)]
      · refine Finset.sum_congr rfl fun i hi => ?_
        refine Finset.sum_congr rfl fun j _ => by simp [hi]
      · intro i _ hi; simp [hi]
    rw [h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.card_filter]
    congr 1; ext j; simp
  have hK'_le : K'.card ≤ k * branchCount L_base d := by
    calc K'.card ≤ Fintype.card (Fin k × Fin (branchCount L_base d)) := Finset.card_le_univ _
      _ = k * branchCount L_base d := by simp
  have hK'_dense : k * branchCount L_base d ≤ 256 * rhoDen ^ 2 * K'.card := by
    have h1 : Igood.card * branchCount L_base d ≤ K'.card * (8 * rhoDen) := by
      rw [hK'_card_eq, Finset.sum_mul]
      calc Igood.card * branchCount L_base d = ∑ _i ∈ Igood, branchCount L_base d := by simp
        _ ≤ ∑ i ∈ Igood, (Alive i).card * (8 * rhoDen) := Finset.sum_le_sum hAlive_dense
    calc k * branchCount L_base d
        ≤ (32 * rhoDen * Igood.card) * branchCount L_base d :=
          Nat.mul_le_mul_right _ hIgood_card
      _ = 32 * rhoDen * (Igood.card * branchCount L_base d) := by ring
      _ ≤ 32 * rhoDen * (K'.card * (8 * rhoDen)) := Nat.mul_le_mul_left _ h1
      _ = 256 * rhoDen ^ 2 * K'.card := by ring
  have hK'_pos : 1 ≤ K'.card := by
    have hbr : 0 < branchCount L_base d := by dsimp only [branchCount]; positivity
    have hpos : 0 < k * branchCount L_base d := Nat.mul_pos hk hbr
    by_contra h0
    have hKz : K'.card = 0 := by omega
    rw [hKz, mul_zero] at hK'_dense
    omega
  -- Step 8: Fix coordinates outside K' by pigeonhole to obtain a dense family F' on Fin K'.card.
  let Kout : Finset (Fin k × Fin (branchCount L_base d)) := Finset.univ \ K'
  have hKsum : K'.card + Kout.card = k * branchCount L_base d := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ K')
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h1
    dsimp only [Kout]
    omega
  let projOut : (Fin k → SubType) → ({ p // p ∈ Kout } → RecDB L_base d) :=
    fun R p => R p.1.1 p.1.2
  obtain ⟨Rout, hRout⟩ := exists_dense_slice Fval projOut hFval_dense hTpos
  let Fout : Finset (Fin k → SubType) := Fval.filter (fun R => projOut R = Rout)
  have hFout_dense : (Fintype.card (RecDB L_base d)) ^ K'.card ≤ 2 ^ P' * Fout.card := by
    have hcard_out : Fintype.card ({ p // p ∈ Kout } → RecDB L_base d) =
        (Fintype.card (RecDB L_base d)) ^ Kout.card := by
      rw [Fintype.card_fun, Fintype.card_coe]
    rw [hcard_out, ← hKsum, pow_add] at hRout
    have hmul : (Fintype.card (RecDB L_base d)) ^ K'.card *
          (Fintype.card (RecDB L_base d)) ^ Kout.card ≤
        (2 ^ P' * Fout.card) * (Fintype.card (RecDB L_base d)) ^ Kout.card := by
      calc (Fintype.card (RecDB L_base d)) ^ K'.card *
            (Fintype.card (RecDB L_base d)) ^ Kout.card
          ≤ 2 ^ P' * (Fintype.card (RecDB L_base d)) ^ Kout.card * Fout.card := hRout
        _ = (2 ^ P' * Fout.card) * (Fintype.card (RecDB L_base d)) ^ Kout.card := by ring
    exact Nat.le_of_mul_le_mul_right hmul (pow_pos (card_recDB_pos L_base d) Kout.card)
  let eK : Fin K'.card ≃ { p // p ∈ K' } := K'.equivFin.symm
  let restrictIn : (Fin k → SubType) → (Fin K'.card → RecDB L_base d) :=
    fun R idx => R (eK idx).1.1 (eK idx).1.2
  let embedIn : (Fin K'.card → RecDB L_base d) → (Fin k → SubType) :=
    fun Y' i j =>
      if h : (i, j) ∈ K' then Y' (eK.symm ⟨(i, j), h⟩)
      else Rout ⟨(i, j), mem_sdiff.mpr ⟨mem_univ _, h⟩⟩
  have hembed_restrict : ∀ R ∈ Fout, embedIn (restrictIn R) = R := by
    intro R hR
    have hpo : projOut R = Rout := (mem_filter.mp hR).2
    funext i j
    dsimp only [embedIn, restrictIn]
    split_ifs with h
    · simp only [Equiv.apply_symm_apply]
    · have := congrFun hpo ⟨(i, j), mem_sdiff.mpr ⟨mem_univ _, h⟩⟩
      exact this.symm
  have hinj_in : Set.InjOn restrictIn Fout := by
    intro R₁ hR₁ R₂ hR₂ heq
    rw [← hembed_restrict R₁ hR₁, ← hembed_restrict R₂ hR₂, heq]
  let F' : Finset (Fin K'.card → RecDB L_base d) := Fout.image restrictIn
  have hF'_card : F'.card = Fout.card := Finset.card_image_of_injOn hinj_in
  -- Step 9: Build collapsed depth-≤ d trees for every (idx, y).
  have hpick_top : ∀ i a, ¬ isType1 i → a ∈ A' i →
      ∃ b : B, b ∈ Ufiber i a ∧ (st.trees i (eQ.symm (a, b))).rootCellSet ⊆ Htop := by
    intro i a hnt1 ha'
    obtain ⟨c, hcH, hcnbr⟩ := hHtop_hit (i, a) (mem_filter.mpr ⟨mem_univ _, hnt1, ha'⟩)
    obtain ⟨b, hbU, hcb⟩ := mem_biUnion.mp hcnbr
    exact ⟨b, hbU, ReadOnlyTree.rootCellSet_subset_of_mem _ hcH hcb⟩
  let tree' : Fin K'.card → Fin (2 ^ bitLen L_base d) → ReadOnlyTree S w Bool := fun idx y =>
    let i := (eK idx).1.1
    let j := (eK idx).1.2
    if isType1 i then
      (st.trees i (eQ.symm ((πStar i).2, eH.symm (j, y)))).collapseRoot val
    else
      let a := eH.symm (j, y)
      if h : ¬ isType1 i ∧ a ∈ A' i then
        let b := Classical.choose (hpick_top i a h.1 h.2)
        (st.trees i (eQ.symm (a, b))).collapseRoot val
      else
        .leaf false
  refine ⟨K'.card, hK'_pos, hK'_le, hK'_dense, ⟨{
    U := fun idx => Vfiber (eK idx).1.1 (eK idx).1.2
    hU_dense := fun idx => by
      have hpK := (eK idx).2
      have hAl : (eK idx).1.2 ∈ Alive (eK idx).1.1 := (mem_filter.mp hpK).2.2
      exact (mem_filter.mp hAl).2
    trees := tree'
    hdepth := fun idx y => by
      dsimp only [tree']
      split_ifs
      · exact le_trans (ReadOnlyTree.collapseRoot_depth_le val _)
          (Nat.sub_le_of_le_add (st.hdepth _ _))
      · exact le_trans (ReadOnlyTree.collapseRoot_depth_le val _)
          (Nat.sub_le_of_le_add (st.hdepth _ _))
      · rw [ReadOnlyTree.depth_leaf]; exact Nat.zero_le d
    F := F'
    hF_dense := by rw [hF'_card]; exact hFout_dense
    mem := fun Y' => st.mem (combine πStar (embedIn Y'))
    hcorrect := fun Y' hY' idx y hyU hyVal => by
      obtain ⟨R, hR_out, rfl⟩ := mem_image.mp hY'
      rw [hembed_restrict R hR_out]
      have hR_val : R ∈ Fval := (mem_filter.mp hR_out).1
      have hR_mid : R ∈ Fmid := (mem_filter.mp hR_val).1
      have hcombF : combine πStar R ∈ st.F := (mem_filter.mp hR_mid).2
      have hpK := (eK idx).2
      have hiG : (eK idx).1.1 ∈ Igood := (mem_filter.mp hpK).2.1
      have hgood_i := (mem_filter.mp hiG).2
      have hjyV : ((eK idx).1.2, y) ∈ Vset (eK idx).1.1 := (mem_filter.mp hyU).2
      have hRij : (restrictIn R) idx = R (eK idx).1.1 (eK idx).1.2 := rfl
      rw [hRij] at hyVal ⊢
      dsimp only [tree']
      by_cases ht1 : isType1 (eK idx).1.1
      · simp only [ht1, ↓reduceIte]
        simp only [goodTop, ht1, ↓reduceIte, mem_filter, mem_univ, true_and] at hgood_i
        obtain ⟨hσ, haG⟩ := hgood_i
        simp only [Vset, ht1, ↓reduceIte] at hjyV
        obtain ⟨b, hbFib, hbeH⟩ := mem_image.mp hjyV
        have hb_eq : eH.symm ((eK idx).1.2, y) = b := by rw [← hbeH, Equiv.symm_apply_apply]
        rw [hb_eq]
        have hsubH : (st.trees (eK idx).1.1
            (eQ.symm ((πStar (eK idx).1.1).2, b))).rootCellSet ⊆ Hstar := by
          intro c hc
          refine Finset.mem_union_right Htop ?_
          exact mem_biUnion.mpr ⟨(eK idx).1.1, mem_filter.mpr ⟨hiG, ht1⟩,
            mem_biUnion.mpr ⟨b, hbFib, hc⟩⟩
        rw [ReadOnlyTree.collapseRoot_eval val _ Hstar _ (hval_agree R hR_val) hsubH]
        have hxU : eQ.symm ((πStar (eK idx).1.1).2, b) ∈ st.U (eK idx).1.1 := by
          have hab : ((πStar (eK idx).1.1).2, b) ∈ Uab (eK idx).1.1 := (mem_filter.mp hbFib).2
          obtain ⟨x, hx, hxe⟩ := mem_image.mp hab
          rwa [← hxe, Equiv.symm_apply_apply]
        have hcomb_i : combine πStar R (eK idx).1.1 =
            ((false, (πStar (eK idx).1.1).2), R (eK idx).1.1) := by
          dsimp only [combine]
          have : πStar (eK idx).1.1 = (false, (πStar (eK idx).1.1).2) := by
            rcases hpi : πStar (eK idx).1.1 with ⟨σ, a⟩
            simp only [hpi] at hσ; subst hσ; rfl
          rw [this]
        have hxVal : (combine πStar R (eK idx).1.1).validQuery
            (eQ.symm ((πStar (eK idx).1.1).2, b)) := by
          rw [hcomb_i]
          simp only [RecDB.validQuery, eQ, Equiv.apply_symm_apply, Bool.false_eq_true, ↓reduceIte,
            true_and]
          change (R (eK idx).1.1 (eH b).1).validQuery (eH b).2
          rw [hbeH]; exact hyVal
        have hcor := st.hcorrect (combine πStar R) hcombF (eK idx).1.1
          (eQ.symm ((πStar (eK idx).1.1).2, b)) hxU hxVal
        rw [hcor, hcomb_i]
        simp only [RecDB.evalColor, eQ, Equiv.apply_symm_apply, Bool.false_eq_true, ↓reduceIte]
        change (R (eK idx).1.1 (eH b).1).evalColor (eH b).2 =
          (R (eK idx).1.1 (eK idx).1.2).evalColor y
        rw [hbeH]
      · simp only [goodTop, ht1, ↓reduceIte, mem_filter, mem_univ, true_and] at hgood_i
        simp only [Vset, ht1, ↓reduceIte] at hjyV
        obtain ⟨a, ha', haeH⟩ := mem_image.mp hjyV
        have ha_eq : eH.symm ((eK idx).1.2, y) = a := by rw [← haeH, Equiv.symm_apply_apply]
        have hh : ¬ isType1 (eK idx).1.1 ∧ eH.symm ((eK idx).1.2, y) ∈ A' (eK idx).1.1 :=
          ⟨ht1, ha_eq.symm ▸ ha'⟩
        rw [ite_eq_right ht1, dite_eq_left hh]
        set b := Classical.choose (hpick_top (eK idx).1.1 (eH.symm ((eK idx).1.2, y)) hh.1 hh.2)
        have hbSpec :=
          Classical.choose_spec (hpick_top (eK idx).1.1 (eH.symm ((eK idx).1.2, y)) hh.1 hh.2)
        have hsubH : (st.trees (eK idx).1.1
            (eQ.symm (eH.symm ((eK idx).1.2, y), b))).rootCellSet ⊆ Hstar :=
          Finset.Subset.trans hbSpec.2 Finset.subset_union_left
        rw [ReadOnlyTree.collapseRoot_eval val _ Hstar _ (hval_agree R hR_val) hsubH]
        have hxU : eQ.symm (eH.symm ((eK idx).1.2, y), b) ∈ st.U (eK idx).1.1 := by
          have hab : (eH.symm ((eK idx).1.2, y), b) ∈ Uab (eK idx).1.1 :=
            (mem_filter.mp hbSpec.1).2
          obtain ⟨x, hx, hxe⟩ := mem_image.mp hab
          rwa [← hxe, Equiv.symm_apply_apply]
        have hcomb_i : combine πStar R (eK idx).1.1 =
            ((true, (πStar (eK idx).1.1).2), R (eK idx).1.1) := by
          dsimp only [combine]
          have : πStar (eK idx).1.1 = (true, (πStar (eK idx).1.1).2) := by
            rcases hpi : πStar (eK idx).1.1 with ⟨σ, a'⟩
            simp only [hpi] at hgood_i; subst hgood_i; rfl
          rw [this]
        have hxVal : (combine πStar R (eK idx).1.1).validQuery
            (eQ.symm (eH.symm ((eK idx).1.2, y), b)) := by
          rw [hcomb_i]
          simp only [RecDB.validQuery, eQ, Equiv.apply_symm_apply, ↓reduceIte]
          change (R (eK idx).1.1 (eH (eH.symm ((eK idx).1.2, y))).1).validQuery
            (eH (eH.symm ((eK idx).1.2, y))).2
          rw [Equiv.apply_symm_apply]; exact hyVal
        have hcor := st.hcorrect (combine πStar R) hcombF (eK idx).1.1
          (eQ.symm (eH.symm ((eK idx).1.2, y), b)) hxU hxVal
        rw [hcor, hcomb_i]
        simp only [RecDB.evalColor, eQ, Equiv.apply_symm_apply, ↓reduceIte]
        change (R (eK idx).1.1 (eH (eH.symm ((eK idx).1.2, y))).1).evalColor
          (eH (eH.symm ((eK idx).1.2, y))).2 = (R (eK idx).1.1 (eK idx).1.2).evalColor y
        rw [Equiv.apply_symm_apply]
  }⟩⟩

end Papers.arxiv_2206_10383
