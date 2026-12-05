module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusuke Kobayashi, "Optimal General Factor
   Problem and Jump System Intersection", arXiv:2209.00779, https://arxiv.org/abs/2209.00779.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.Query.FreeM
public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2209_00779.ReachableAndRatio

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithms 1 & 2 and Polynomial-Time Theorems (Theorems 1.4 and 5.1)

Formalizes the distance-`≤ 2` parity-interval box partition (`main.tex:566-575`), the geometric
objective-gap decay analysis (`main.tex:578-588`), executable `Cslib.FreeM` / `TimeM` versions of
Algorithm 1 (`alg:01`, `main.tex:383-391`) and Algorithm 2 (`alg:02`, `main.tex:1083-1093`), and
**Theorems 1.4 (`thm:main`) and 5.1 (`thm:mainweighted`)** of Yusuke Kobayashi,
*Optimal General Factor Problem and Jump System Intersection* (`arXiv:2209.00779`).

## Main definitions

- `distLeTwoBoxes`: explicit partition of `{x' ∈ B | dist_B(x, x') ≤ 2}` into at most
  `2|V|² + 2|V| + 1` direct products of maximal parity intervals (`main.tex:566-575`).
- `LinearBoxQuery`, `IsLinearBoxOracle`: `(C3)` parity-interval box oracle (`main.tex:266-269`).
- `ValuatedBoxQuery`, `IsValuatedBoxOracle`: `(C3')` valuated parity-interval box oracle
  (`main.tex:1071-1074`).
- `alg1Query`, `alg1Time`: executable **Algorithm 1 (`alg:01`, `main.tex:383-391`)**.
- `alg2Query`, `alg2Time`: executable **Algorithm 2 (`alg:02`, `main.tex:1083-1093`)**.
- `linearBitSize`, `valuatedBitSize`: input bit-size measures (`main.tex:259`, `1064`).

## Main results

- `distLeTwoBoxes_spec`: soundness, completeness, pairwise disjointness, and `≤ 2|V|² + 2|V| + 1`
  size bound of `distLeTwoBoxes`.
- `theorem_valuated_jump_system_intersection`: **Theorem 5.1 (`thm:mainweighted`,
  `main.tex:1061-1075`)**.
- `theorem_jump_system_intersection`: **Theorem 1.4 (`thm:main`, `main.tex:256-270`)**.
-/

public section

namespace Papers.arxiv_2209_00779

section DistLeTwoPartition

/-- Strictly ordered pairs `(a, b)` with `a` appearing before `b` in a list `L`. -/
def listOrderedPairs {α : Type*} : List α → List (α × α)
  | [] => []
  | a :: as => as.map (fun b ↦ (a, b)) ++ listOrderedPairs as

private theorem two_mul_length_listOrderedPairs {α : Type*} (L : List α) :
    2 * (listOrderedPairs L).length = L.length * (L.length - 1) := by
  induction L with
  | nil => simp [listOrderedPairs]
  | cons a as ih =>
    simp only [listOrderedPairs, List.length_append, List.length_map, List.length_cons,
      Nat.add_sub_cancel]
    have h1 : 2 * (as.length + (listOrderedPairs as).length) =
        2 * as.length + as.length * (as.length - 1) := by omega
    rw [h1]
    cases hlen : as.length with
    | zero => simp
    | succ k => simp only [Nat.add_sub_cancel]; ring

private theorem mem_listOrderedPairs_iff {α : Type*} [LinearOrder α] {L : List α}
    (hL : L.Pairwise (· < ·)) {u w : α} :
    (u, w) ∈ listOrderedPairs L ↔ u ∈ L ∧ w ∈ L ∧ u < w := by
  induction L with
  | nil => simp [listOrderedPairs]
  | cons a as ih =>
    rw [List.pairwise_cons] at hL
    simp only [listOrderedPairs, List.mem_append, List.mem_map, List.mem_cons]
    rw [ih hL.2]
    constructor
    · rintro (⟨b, hb, hpair⟩ | ⟨hu, hw, hlt⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        exact ⟨Or.inl rfl, Or.inr hb, hL.1 b hb⟩
      · exact ⟨Or.inr hu, Or.inr hw, hlt⟩
    · rintro ⟨rfl | hu, rfl | hw, hlt⟩
      · exact absurd hlt (lt_irrefl _)
      · exact Or.inl ⟨w, hw, rfl⟩
      · exact absurd (hL.1 u hu) (not_lt_of_gt hlt)
      · exact Or.inr ⟨hu, hw, hlt⟩

/-- All shift vectors `δ : V → ℤ` with `‖δ‖₁ ≤ 2`. -/
def shiftsLeTwo (V : Type*) [Fintype V] [DecidableEq V] [LinearOrder V] : List (V → ℤ) :=
  let verts : List V := Finset.univ.sort (· ≤ ·)
  let single : List (V → ℤ) :=
    verts.flatMap fun u ↦
      ([-2, -1, 1, 2] : List ℤ).map fun s ↦ fun v ↦ if v = u then s else 0
  let double : List (V → ℤ) :=
    (listOrderedPairs verts).flatMap fun p ↦
      ([(-1, -1), (-1, 1), (1, -1), (1, 1)] : List (ℤ × ℤ)).map fun s ↦
        fun v ↦ if v = p.1 then s.1 else if v = p.2 then s.2 else 0
  (fun _ ↦ 0) :: (single ++ double)

private theorem length_shiftsLeTwo (V : Type*) [Fintype V] [DecidableEq V] [LinearOrder V] :
    (shiftsLeTwo V).length ≤ 2 * (Fintype.card V) ^ 2 + 2 * Fintype.card V + 1 := by
  unfold shiftsLeTwo
  dsimp only
  set verts : List V := Finset.univ.sort (· ≤ ·)
  have hlen_v : verts.length = Fintype.card V := Finset.length_sort _
  have hsingle : (verts.flatMap fun u ↦
      ([-2, -1, 1, 2] : List ℤ).map fun s ↦ fun v ↦ if v = u then s else 0).length =
      4 * verts.length := by
    rw [List.length_flatMap]
    have hmap : (verts.map fun u ↦ (([-2, -1, 1, 2] : List ℤ).map
        fun s ↦ fun v ↦ if v = u then s else 0).length) = List.replicate verts.length 4 := by
      refine List.ext_getElem (by simp) fun i hi _ ↦ by simp
    rw [hmap, List.sum_replicate, smul_eq_mul, Nat.mul_comm]
  have hdouble : ((listOrderedPairs verts).flatMap fun p ↦
      ([(-1, -1), (-1, 1), (1, -1), (1, 1)] : List (ℤ × ℤ)).map fun s ↦
        fun v ↦ if v = p.1 then s.1 else if v = p.2 then s.2 else 0).length =
      4 * (listOrderedPairs verts).length := by
    rw [List.length_flatMap]
    have hmap : ((listOrderedPairs verts).map fun p ↦
        (([(-1, -1), (-1, 1), (1, -1), (1, 1)] : List (ℤ × ℤ)).map fun s ↦
          fun v ↦ if v = p.1 then s.1 else if v = p.2 then s.2 else 0).length) =
        List.replicate (listOrderedPairs verts).length 4 := by
      refine List.ext_getElem (by simp) fun i hi _ ↦ by simp
    rw [hmap, List.sum_replicate, smul_eq_mul, Nat.mul_comm]
  have hpairs := two_mul_length_listOrderedPairs verts
  simp only [List.length_cons, List.length_append, hsingle, hdouble]
  have hmul : 4 * (listOrderedPairs verts).length = 2 * (verts.length * (verts.length - 1)) := by
    omega
  rw [hmul, hlen_v]
  have hsq : Fintype.card V + Fintype.card V * (Fintype.card V - 1) =
      Fintype.card V * Fintype.card V := by
    cases Fintype.card V with
    | zero => simp
    | succ k => simp only [Nat.add_sub_cancel]; ring
  rw [sq]
  omega

private theorem pairwise_lt_sort (V : Type*) [Fintype V] [LinearOrder V] :
    ((Finset.univ : Finset V).sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle := Finset.pairwise_sort (Finset.univ : Finset V) (· ≤ ·)
  have hnd := Finset.sort_nodup (Finset.univ : Finset V) (· ≤ ·)
  rw [List.Nodup, List.pairwise_iff_getElem] at hnd
  rw [List.pairwise_iff_getElem] at hle ⊢
  intro i j hi hj hij
  exact lt_of_le_of_ne (hle i j hi hj hij) (hnd i j hi hj hij)

variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]

private theorem shiftsLeTwo_l1_le (δ : V → ℤ) (hδ : δ ∈ shiftsLeTwo V) :
    ∑ v : V, (δ v).natAbs ≤ 2 := by
  unfold shiftsLeTwo at hδ
  dsimp only at hδ
  set verts : List V := Finset.univ.sort (· ≤ ·)
  have hverts_lt : verts.Pairwise (· < ·) := pairwise_lt_sort V
  simp only [List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_map] at hδ
  rcases hδ with rfl | ⟨u, _, s, hs, rfl⟩ | ⟨⟨u, w⟩, huw, ⟨s₁, s₂⟩, hs, rfl⟩
  · simp
  · have hsum : ∑ v : V, (if v = u then s else 0).natAbs = s.natAbs := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
      have h0 : ∑ v ∈ Finset.univ.erase u, (if v = u then s else 0).natAbs = 0 :=
        Finset.sum_eq_zero fun v hv ↦ by simp [Finset.ne_of_mem_erase hv]
      simp [h0]
    rw [hsum]
    simp only [List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> decide
  · have huw_lt : u < w := ((mem_listOrderedPairs_iff hverts_lt).mp huw).2.2
    have hne : w ≠ u := ne_of_gt huw_lt
    have hw_er : w ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
    have hsum : ∑ v : V, (if v = u then s₁ else if v = w then s₂ else 0).natAbs =
        s₁.natAbs + s₂.natAbs := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
        ← Finset.add_sum_erase (Finset.univ.erase u) _ hw_er]
      have h0 : ∑ v ∈ (Finset.univ.erase u).erase w,
          (if v = u then s₁ else if v = w then s₂ else 0).natAbs = 0 :=
        Finset.sum_eq_zero fun v hv ↦ by
          have hv2 : v ≠ w := (Finset.mem_erase.mp hv).1
          have hv1 : v ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
          simp [hv1, hv2]
      simp [hne, h0]
    rw [hsum]
    simp only [List.not_mem_nil, or_false] at hs
    rcases hs with h | h | h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h <;> decide

private theorem mem_shiftsLeTwo_of_l1_le {δ : V → ℤ} (hδ : ∑ v : V, (δ v).natAbs ≤ 2) :
    δ ∈ shiftsLeTwo V := by
  unfold shiftsLeTwo
  dsimp only
  set verts : List V := Finset.univ.sort (· ≤ ·)
  have hmem_v : ∀ v : V, v ∈ verts := fun v ↦ (Finset.mem_sort _).mpr (Finset.mem_univ v)
  have hverts_lt : verts.Pairwise (· < ·) := pairwise_lt_sort V
  let S : Finset V := Finset.univ.filter fun v ↦ δ v ≠ 0
  have hS_mem : ∀ v, v ∈ S ↔ δ v ≠ 0 := fun v ↦ by simp [S]
  have hS_sum : ∑ v ∈ S, (δ v).natAbs = ∑ v : V, (δ v).natAbs := by
    refine Finset.sum_subset (Finset.subset_univ S) fun v _ hnv ↦ ?_
    rw [hS_mem, not_not] at hnv
    simp [hnv]
  have hS_card : S.card ≤ 2 := by
    have hle : S.card ≤ ∑ v ∈ S, (δ v).natAbs := by
      calc
        S.card = ∑ _v ∈ S, 1 := by simp
        _ ≤ ∑ v ∈ S, (δ v).natAbs := Finset.sum_le_sum fun v hv ↦ by
          have hne : δ v ≠ 0 := (hS_mem v).mp hv; omega
    omega
  simp only [List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_map]
  rcases Nat.le_succ_iff.mp hS_card with hle1 | hcard2
  · rcases Nat.le_succ_iff.mp hle1 with hcard0 | hcard1
    · left
      have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard0)
      ext v
      by_contra hne
      exact Finset.notMem_empty v (hS0 ▸ (hS_mem v).mpr hne)
    · right; left
      obtain ⟨u, hSu⟩ := Finset.card_eq_one.mp hcard1
      have hdu_ne : δ u ≠ 0 := (hS_mem u).mp (by rw [hSu]; simp)
      have hdu_le : (δ u).natAbs ≤ 2 := by
        rw [hSu, Finset.sum_singleton] at hS_sum; omega
      refine ⟨u, hmem_v u, δ u, ?_, ?_⟩
      · simp only [List.not_mem_nil, or_false]; omega
      · ext v
        by_cases hvu : v = u
        · subst v; simp
        · have hv0 : δ v = 0 := by
            by_contra hne
            have hvS : v ∈ S := (hS_mem v).mpr hne
            rw [hSu, Finset.mem_singleton] at hvS; exact hvu hvS
          simp [hvu, hv0]
  · right; right
    obtain ⟨u, w, huw_ne, hSuw⟩ := Finset.card_eq_two.mp hcard2
    obtain ⟨a, b, hab_lt, hSab⟩ : ∃ a b : V, a < b ∧ S = {a, b} := by
      rcases lt_or_gt_of_ne huw_ne with h | h
      · exact ⟨u, w, h, hSuw⟩
      · exact ⟨w, u, h, by rw [hSuw]; ext v; simp; tauto⟩
    have hda_ne : δ a ≠ 0 := (hS_mem a).mp (by rw [hSab]; simp)
    have hdb_ne : δ b ≠ 0 := (hS_mem b).mp (by rw [hSab]; simp)
    have hsum_ab : (δ a).natAbs + (δ b).natAbs ≤ 2 := by
      rw [hSab, Finset.sum_pair (ne_of_lt hab_lt)] at hS_sum; omega
    refine ⟨(a, b), (mem_listOrderedPairs_iff hverts_lt).mpr ⟨hmem_v a, hmem_v b, hab_lt⟩,
      (δ a, δ b), ?_, ?_⟩
    · simp only [List.not_mem_nil, or_false, Prod.mk.injEq]; omega
    · ext v
      by_cases hva : v = a
      · subst v; simp
      · by_cases hvb : v = b
        · subst v; simp [ne_of_gt hab_lt]
        · have hv0 : δ v = 0 := by
            by_contra hne
            have hvS : v ∈ S := (hS_mem v).mpr hne
            rw [hSab, Finset.mem_insert, Finset.mem_singleton] at hvS
            rcases hvS with h | h
            · exact hva h
            · exact hvb h
          simp [hva, hvb, hv0]

/-- Product of maximal parity intervals at shifted potentials `distPotential (B(v)) (x(v)) + δ(v)`,
or `none` if any shifted potential has no corresponding maximal parity interval. -/
def boxOfShift (B : JumpBox V) (x : V → ℤ) (δ : V → ℤ) : Option (V → ParityInterval) :=
  let verts : List V := Finset.univ.sort (· ≤ ·)
  if h : ∀ v ∈ verts,
      0 ≤ (distPotential (B.sets v) (x v) : ℤ) + δ v ∧
      (parityIntervalAt (B.sets v) (B.no_gap v)
        (((distPotential (B.sets v) (x v) : ℤ) + δ v).toNat)).isSome then
    some fun v ↦
      have hv : v ∈ verts := (Finset.mem_sort _).mpr (Finset.mem_univ v)
      (parityIntervalAt (B.sets v) (B.no_gap v)
        (((distPotential (B.sets v) (x v) : ℤ) + δ v).toNat)).get (h v hv).2
  else none

private theorem boxOfShift_eq_some_iff (B : JumpBox V) (x δ : V → ℤ) (P : V → ParityInterval) :
    boxOfShift B x δ = some P ↔
      ∀ v, 0 ≤ (distPotential (B.sets v) (x v) : ℤ) + δ v ∧
        parityIntervalAt (B.sets v) (B.no_gap v)
          (((distPotential (B.sets v) (x v) : ℤ) + δ v).toNat) = some (P v) := by
  unfold boxOfShift
  dsimp only
  have hmem_v : ∀ v : V, v ∈ Finset.univ.sort (· ≤ ·) :=
    fun v ↦ (Finset.mem_sort _).mpr (Finset.mem_univ v)
  split_ifs with h
  · simp only [Option.some.injEq]
    constructor
    · rintro rfl v
      exact ⟨(h v (hmem_v v)).1, (Option.some_get _).symm⟩
    · intro hP
      funext v
      have h1 := (hP v).2
      have h2 := Option.some_get (h v (hmem_v v)).2
      exact Option.some.inj (h2.trans h1)
  · simp only [false_iff]
    intro hP
    exact h fun v _ ↦ ⟨(hP v).1, by rw [(hP v).2]; rfl⟩

/-- Explicit list of at most `2|V|² + 2|V| + 1` direct products of maximal parity intervals
partitioning `{x' ∈ B | dist_B(x, x') ≤ 2}` (`main.tex:566-575`). -/
def distLeTwoBoxes (B : JumpBox V) (x : V → ℤ) : List (V → ParityInterval) :=
  (shiftsLeTwo V).filterMap (boxOfShift B x)

/-- Specification of `distLeTwoBoxes`: `O(|V|²)` length bound, soundness (every element lies in `B`
within `dist_B ≤ 2`), and completeness (every `x' ∈ B` with `dist_B(x, x') ≤ 2` is covered). -/
theorem distLeTwoBoxes_spec (B : JumpBox V) (x : V → ℤ) :
    (distLeTwoBoxes B x).length ≤ 2 * (Fintype.card V) ^ 2 + 2 * Fintype.card V + 1 ∧
    (∀ P ∈ distLeTwoBoxes B x, ∀ y ∈ ParityInterval.prodSet P, B.mem y ∧ B.dist x y ≤ 2) ∧
    (∀ y, B.mem y → B.dist x y ≤ 2 → ∃ P ∈ distLeTwoBoxes B x, y ∈ ParityInterval.prodSet P) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (List.length_filterMap_le _ _).trans (length_shiftsLeTwo V)
  · intro P hP y hy
    obtain ⟨δ, hδ_mem, hbox⟩ := List.mem_filterMap.mp hP
    have hP_eq := (boxOfShift_eq_some_iff B x δ P).mp hbox
    have hy_prop : ∀ v, y v ∈ B.sets v ∧
        distPotential (B.sets v) (y v) =
          ((distPotential (B.sets v) (x v) : ℤ) + δ v).toNat := fun v ↦
      (mem_parityIntervalAt_iff (B.no_gap v) (hP_eq v).2 (y v)).mp
        ((ParityInterval.mem_prodSet_iff P y).mp hy v)
    refine ⟨(B.mem_iff y).mpr fun v ↦ (hy_prop v).1, ?_⟩
    rw [B.dist_eq_sum]
    have hcoord : ∀ v, distCoord (B.sets v) (x v) (y v) = (δ v).natAbs := fun v ↦ by
      rw [distCoord_eq_natAbs_potential, (hy_prop v).2]
      have hnn := (hP_eq v).1
      have hcast : (((distPotential (B.sets v) (x v) : ℤ) + δ v).toNat : ℤ) =
          (distPotential (B.sets v) (x v) : ℤ) + δ v := Int.toNat_of_nonneg hnn
      rw [hcast]
      congr 1; omega
    calc
      ∑ v : V, distCoord (B.sets v) (x v) (y v) = ∑ v : V, (δ v).natAbs :=
        Finset.sum_congr rfl fun v _ ↦ hcoord v
      _ ≤ 2 := shiftsLeTwo_l1_le δ hδ_mem
  · intro y hy hdist
    let δ : V → ℤ := fun v ↦
      (distPotential (B.sets v) (y v) : ℤ) - (distPotential (B.sets v) (x v) : ℤ)
    have hδ_l1 : ∑ v : V, (δ v).natAbs ≤ 2 := by
      have hsum : ∑ v : V, (δ v).natAbs = B.dist x y := by
        rw [B.dist_eq_sum]
        exact Finset.sum_congr rfl fun v _ ↦ (distCoord_eq_natAbs_potential _ _ _).symm
      omega
    have hδ_mem : δ ∈ shiftsLeTwo V := mem_shiftsLeTwo_of_l1_le hδ_l1
    have hP_exists : ∀ v, ∃ I : ParityInterval,
        parityIntervalAt (B.sets v) (B.no_gap v) (distPotential (B.sets v) (y v)) = some I ∧
        I.mem (y v) := fun v ↦ parityIntervalAt_isSome_of_mem (B.no_gap v) (hy.coord v)
    choose P hP_at hP_mem using hP_exists
    have hbox : boxOfShift B x δ = some P := by
      rw [boxOfShift_eq_some_iff]
      intro v
      have hadd : (distPotential (B.sets v) (x v) : ℤ) + δ v =
          (distPotential (B.sets v) (y v) : ℤ) := by
        dsimp only [δ]; omega
      rw [hadd]
      exact ⟨Int.natCast_nonneg _, by simpa using hP_at v⟩
    exact ⟨P, List.mem_filterMap.mpr ⟨δ, hδ_mem, hbox⟩,
      (ParityInterval.mem_prodSet_iff P y).mpr hP_mem⟩

end DistLeTwoPartition

section GeometricDecayAndBitSize

/-- Pure-algebra geometric decay bound (`main.tex:583-588`): for `m ≥ 1`, `(1 - 1/m)^m ≤ 1/2`. -/
private theorem one_sub_inv_pow_le_half {m : ℕ} (hm : 1 ≤ m) :
    (1 - 1 / (m : ℝ)) ^ m ≤ 1 / 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have h1 : (0 : ℝ) ≤ 1 - 1 / (m : ℝ) := by
    have : 1 / (m : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hm) (le_of_lt hm_pos)
    linarith
  have hbern : (2 : ℝ) ≤ (1 + 1 / (m : ℝ)) ^ m := by
    have hge : (-2 : ℝ) ≤ 1 / (m : ℝ) := by
      have hnn : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
      linarith
    have hb := one_add_mul_le_pow (a := 1 / (m : ℝ)) hge m
    have hcancel : (m : ℝ) * (1 / (m : ℝ)) = 1 := by
      rw [mul_one_div_cancel (ne_of_gt hm_pos)]
    linarith
  have hprod_le : (1 - 1 / (m : ℝ)) * (1 + 1 / (m : ℝ)) ≤ 1 := by
    have hsq : (0 : ℝ) ≤ (1 / (m : ℝ)) ^ 2 := by positivity
    nlinarith
  have hprod_nn : (0 : ℝ) ≤ (1 - 1 / (m : ℝ)) * (1 + 1 / (m : ℝ)) := by positivity
  have hpow_le : ((1 - 1 / (m : ℝ)) * (1 + 1 / (m : ℝ))) ^ m ≤ 1 := by
    calc
      ((1 - 1 / (m : ℝ)) * (1 + 1 / (m : ℝ))) ^ m ≤ 1 ^ m :=
        pow_le_pow_left₀ hprod_nn hprod_le m
      _ = 1 := one_pow m
  have hmul : (1 - 1 / (m : ℝ)) ^ m * 2 ≤ 1 := by
    calc
      (1 - 1 / (m : ℝ)) ^ m * 2 ≤ (1 - 1 / (m : ℝ)) ^ m * (1 + 1 / (m : ℝ)) ^ m :=
        mul_le_mul_of_nonneg_left hbern (pow_nonneg h1 m)
      _ = ((1 - 1 / (m : ℝ)) * (1 + 1 / (m : ℝ))) ^ m := (mul_pow _ _ m).symm
      _ ≤ 1 := hpow_le
  linarith

/-- If a nonnegative integer sequence satisfies `Δ_{t+1} ≤ (1 - 1/m) Δ_t` at each step, then
`Δ_{m * (Nat.log 2 Δ₀ + 1)} = 0` (`main.tex:584-588`). -/
theorem geometric_decay_eq_zero {m : ℕ} (hm : 1 ≤ m) {Δ : ℕ → ℕ} {T : ℕ}
    (hstep : ∀ t < T, (Δ (t + 1) : ℝ) ≤ (1 - 1 / (m : ℝ)) * (Δ t : ℝ))
    (hT : m * (Nat.log 2 (Δ 0) + 1) ≤ T) :
    Δ (m * (Nat.log 2 (Δ 0) + 1)) = 0 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hfac_nn : (0 : ℝ) ≤ 1 - 1 / (m : ℝ) := by
    have : 1 / (m : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hm) (le_of_lt hm_pos)
    linarith
  have hpow : ∀ t ≤ T, (Δ t : ℝ) ≤ (1 - 1 / (m : ℝ)) ^ t * (Δ 0 : ℝ) := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      calc
        (Δ (t + 1) : ℝ) ≤ (1 - 1 / (m : ℝ)) * (Δ t : ℝ) := hstep t (by omega)
        _ ≤ (1 - 1 / (m : ℝ)) * ((1 - 1 / (m : ℝ)) ^ t * (Δ 0 : ℝ)) :=
          mul_le_mul_of_nonneg_left (ih (by omega)) hfac_nn
        _ = (1 - 1 / (m : ℝ)) ^ (t + 1) * (Δ 0 : ℝ) := by rw [pow_succ']; ring
  let k := Nat.log 2 (Δ 0) + 1
  have hle_half : (1 - 1 / (m : ℝ)) ^ (m * k) ≤ (1 / 2 : ℝ) ^ k := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg hfac_nn m) (one_sub_inv_pow_le_half hm) k
  have hΔ_lt_pow : (Δ 0 : ℝ) < (2 : ℝ) ^ k := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by omega : 1 < 2) (Δ 0)
  have hΔ_lt_one : (Δ (m * k) : ℝ) < 1 := by
    have h1 := hpow (m * k) hT
    have h2 : (1 - 1 / (m : ℝ)) ^ (m * k) * (Δ 0 : ℝ) ≤ (1 / 2 : ℝ) ^ k * (Δ 0 : ℝ) :=
      mul_le_mul_of_nonneg_right hle_half (Nat.cast_nonneg _)
    have h3 : (1 / 2 : ℝ) ^ k * (Δ 0 : ℝ) < (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k :=
      mul_lt_mul_of_pos_left hΔ_lt_pow (by positivity)
    have h4 : (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k = 1 := by
      rw [← mul_pow]; norm_num
    linarith
  have hlt_nat : Δ (m * k) < 1 := by exact_mod_cast hΔ_lt_one
  exact Nat.lt_one_iff.mp hlt_nat

/-- Elementary sum-vs-product inequality `∑_{i ∈ S} a_i ≤ ∏_{i ∈ S} (a_i + 1)`. -/
private theorem sum_le_prod_add_one {ι : Type*} (S : Finset ι) (a : ι → ℕ) :
    ∑ i ∈ S, a i ≤ ∏ i ∈ S, (a i + 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert u s hu ih =>
    rw [Finset.sum_insert hu, Finset.prod_insert hu]
    have hpos : 1 ≤ ∏ i ∈ s, (a i + 1) := Finset.one_le_prod fun _ _ ↦ by omega
    nlinarith

private theorem natAbs_sum_le {ι : Type*} (S : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ S, f i).natAbs ≤ ∑ i ∈ S, (f i).natAbs := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert u s hu ih =>
    rw [Finset.sum_insert hu, Finset.sum_insert hu]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- For every `n : ℕ`, `n + 1 ≤ 2 ^ (Nat.log 2 n + 1)`. -/
private theorem add_one_le_two_pow_log_succ (n : ℕ) : n + 1 ≤ 2 ^ (Nat.log 2 n + 1) :=
  Nat.lt_pow_succ_log_self (by omega : 1 < 2) n

/-- Input bit-size for **Jump System Intersection** (`thm:main`, `main.tex:259`):
`∑_{v ∈ V} ∑_{α ∈ B(v)} (⌊log₂(|α| + 1)⌋ + 1) + ∑_{v ∈ V} (⌊log₂(|c(v)| + 1)⌋ + 1)`. -/
def linearBitSize {V : Type*} [Fintype V] (B : JumpBox V) (c : V → ℤ) : ℕ :=
  (∑ v : V, ∑ α ∈ B.sets v, (Nat.log 2 (α.natAbs + 1) + 1)) +
  (∑ v : V, (Nat.log 2 ((c v).natAbs + 1) + 1))

/-- Input bit-size for **Valuated Jump System Intersection** (`thm:mainweighted`, `main.tex:1064`):
`∑_{v ∈ V} ∑_{α ∈ B(v)} (⌊log₂(|α| + 1)⌋ + 1) + (⌊log₂(M + 1)⌋ + 1)`, where
`M = max_{x ∈ J ∩ B} |f(x)|`. -/
def valuatedBitSize {V : Type*} [Fintype V] (B : JumpBox V) (M : ℕ) : ℕ :=
  (∑ v : V, ∑ α ∈ B.sets v, (Nat.log 2 (α.natAbs + 1) + 1)) + (Nat.log 2 (M + 1) + 1)

theorem card_le_size {V : Type*} [Fintype V] (B : JumpBox V) : Fintype.card V ≤ B.size := by
  rw [B.size_eq_sum]
  calc
    Fintype.card V = ∑ _v : V, 1 := by simp
    _ ≤ ∑ v : V, (B.sets v).card := Finset.sum_le_sum fun v _ ↦ Finset.card_pos.mpr (B.nonempty v)

theorem size_le_linearBitSize {V : Type*} [Fintype V] (B : JumpBox V) (c : V → ℤ) :
    B.size ≤ linearBitSize B c := by
  rw [B.size_eq_sum, linearBitSize]
  have h : ∑ v : V, (B.sets v).card ≤
      ∑ v : V, ∑ α ∈ B.sets v, (Nat.log 2 (α.natAbs + 1) + 1) := by
    refine Finset.sum_le_sum fun v _ ↦ ?_
    calc
      (B.sets v).card = ∑ _α ∈ B.sets v, 1 := by simp
      _ ≤ ∑ α ∈ B.sets v, (Nat.log 2 (α.natAbs + 1) + 1) :=
        Finset.sum_le_sum fun _ _ ↦ by omega
  omega

theorem size_le_valuatedBitSize {V : Type*} [Fintype V] (B : JumpBox V) (M : ℕ) :
    B.size ≤ valuatedBitSize B M := by
  rw [B.size_eq_sum, valuatedBitSize]
  have h : ∑ v : V, (B.sets v).card ≤
      ∑ v : V, ∑ α ∈ B.sets v, (Nat.log 2 (α.natAbs + 1) + 1) := by
    refine Finset.sum_le_sum fun v _ ↦ ?_
    calc
      (B.sets v).card = ∑ _α ∈ B.sets v, 1 := by simp
      _ ≤ ∑ α ∈ B.sets v, (Nat.log 2 (α.natAbs + 1) + 1) :=
        Finset.sum_le_sum fun _ _ ↦ by omega
  omega

/-- Bounding `Nat.log 2 (cᵀ x* - cᵀ x₀).toNat` by `linearBitSize B c + 1`. -/
theorem log_linear_gap_le {V : Type*} [Fintype V] (B : JumpBox V) (c : V → ℤ)
    {xstar x₀ : V → ℤ} (hxstar : B.mem xstar) (hx₀ : B.mem x₀) :
    Nat.log 2 (dotInt c xstar - dotInt c x₀).toNat ≤ linearBitSize B c + 1 := by
  set Bbits := ∑ v : V, ∑ α ∈ B.sets v, (Nat.log 2 (α.natAbs + 1) + 1)
  set Cbits := ∑ v : V, (Nat.log 2 ((c v).natAbs + 1) + 1)
  have hC_sum : ∑ v : V, (c v).natAbs ≤ 2 ^ Cbits := by
    calc
      ∑ v : V, (c v).natAbs ≤ ∏ v : V, ((c v).natAbs + 1) := sum_le_prod_add_one _ _
      _ ≤ ∏ v : V, 2 ^ (Nat.log 2 ((c v).natAbs + 1) + 1) :=
        Finset.prod_le_prod fun v _ ↦
          (Nat.le_succ _).trans (add_one_le_two_pow_log_succ ((c v).natAbs + 1))
      _ = 2 ^ Cbits := by rw [← Finset.prod_pow_eq_pow_sum]
  have hB_sum : ∑ v : V, ∑ α ∈ B.sets v, α.natAbs ≤ 2 ^ Bbits := by
    calc
      ∑ v : V, ∑ α ∈ B.sets v, α.natAbs ≤
          ∏ v : V, ((∑ α ∈ B.sets v, α.natAbs) + 1) := sum_le_prod_add_one _ _
      _ ≤ ∏ v : V, 2 ^ (∑ α ∈ B.sets v, (Nat.log 2 (α.natAbs + 1) + 1)) := by
        refine Finset.prod_le_prod fun v _ ↦ ?_
        have hpow_le : ∀ (s : Finset ℤ), s.Nonempty →
            (∑ α ∈ s, α.natAbs) + 1 ≤ 2 ^ (∑ α ∈ s, (Nat.log 2 (α.natAbs + 1) + 1)) := by
          intro s hs
          have hmul : ∑ α ∈ s, α.natAbs ≤ ∏ α ∈ s, (α.natAbs + 1) := sum_le_prod_add_one s _
          have hstrict : (∏ α ∈ s, (α.natAbs + 1)) <
              ∏ α ∈ s, 2 ^ (Nat.log 2 (α.natAbs + 1) + 1) := by
            obtain ⟨α₀, hα₀⟩ := hs
            rw [← Finset.mul_prod_erase _ _ hα₀, ← Finset.mul_prod_erase _ _ hα₀]
            have hlt0 : α₀.natAbs + 1 < 2 ^ (Nat.log 2 (α₀.natAbs + 1) + 1) :=
              Nat.lt_pow_succ_log_self (by omega : 1 < 2) (α₀.natAbs + 1)
            have hle_rest : ∏ α ∈ s.erase α₀, (α.natAbs + 1) ≤
                ∏ α ∈ s.erase α₀, 2 ^ (Nat.log 2 (α.natAbs + 1) + 1) :=
              Finset.prod_le_prod fun α _ ↦
                (Nat.le_succ _).trans (add_one_le_two_pow_log_succ (α.natAbs + 1))
            have hpos_rest : 0 < ∏ α ∈ s.erase α₀, (α.natAbs + 1) := by
              have h1 := Finset.one_le_prod (s := s.erase α₀)
                (f := fun α : ℤ ↦ α.natAbs + 1) fun _ _ ↦ by omega
              omega
            calc
              (α₀.natAbs + 1) * ∏ α ∈ s.erase α₀, (α.natAbs + 1) <
                  2 ^ (Nat.log 2 (α₀.natAbs + 1) + 1) * ∏ α ∈ s.erase α₀, (α.natAbs + 1) :=
                Nat.mul_lt_mul_of_pos_right hlt0 hpos_rest
              _ ≤ 2 ^ (Nat.log 2 (α₀.natAbs + 1) + 1) *
                  ∏ α ∈ s.erase α₀, 2 ^ (Nat.log 2 (α.natAbs + 1) + 1) :=
                Nat.mul_le_mul_left _ hle_rest
          rw [Finset.prod_pow_eq_pow_sum] at hstrict
          omega
        exact hpow_le (B.sets v) (B.nonempty v)
      _ = 2 ^ Bbits := by rw [← Finset.prod_pow_eq_pow_sum]
  have hdiff_le : (dotInt c xstar - dotInt c x₀).toNat ≤ 2 ^ (Bbits + Cbits + 1) := by
    have hnatAbs : (dotInt c xstar - dotInt c x₀).natAbs ≤
        ∑ v : V, (c v).natAbs * ((xstar v).natAbs + (x₀ v).natAbs) := by
      rw [dotInt_eq_sum, dotInt_eq_sum, ← Finset.sum_sub_distrib]
      calc
        (∑ v : V, (c v * xstar v - c v * x₀ v)).natAbs ≤
            ∑ v : V, (c v * xstar v - c v * x₀ v).natAbs := natAbs_sum_le _ _
        _ ≤ ∑ v : V, (c v).natAbs * ((xstar v).natAbs + (x₀ v).natAbs) := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          rw [← mul_sub, Int.natAbs_mul]
          exact Nat.mul_le_mul_left _ (Int.natAbs_sub_le _ _)
    have hcoord_le : ∀ v : V, (xstar v).natAbs + (x₀ v).natAbs ≤
        2 * ∑ u : V, ∑ α ∈ B.sets u, α.natAbs := fun v ↦ by
      have h1 : (xstar v).natAbs ≤ ∑ α ∈ B.sets v, α.natAbs :=
        Finset.single_le_sum (f := fun α : ℤ ↦ α.natAbs) (fun _ _ ↦ Nat.zero_le _) (hxstar.coord v)
      have h2 : (x₀ v).natAbs ≤ ∑ α ∈ B.sets v, α.natAbs :=
        Finset.single_le_sum (f := fun α : ℤ ↦ α.natAbs) (fun _ _ ↦ Nat.zero_le _) (hx₀.coord v)
      have h3 : ∑ α ∈ B.sets v, α.natAbs ≤ ∑ u : V, ∑ α ∈ B.sets u, α.natAbs :=
        Finset.single_le_sum (f := fun u ↦ ∑ α ∈ B.sets u, α.natAbs)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
      omega
    have hmul_le : ∑ v : V, (c v).natAbs * ((xstar v).natAbs + (x₀ v).natAbs) ≤
        (∑ v : V, (c v).natAbs) * (2 * ∑ u : V, ∑ α ∈ B.sets u, α.natAbs) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun v _ ↦ Nat.mul_le_mul_left _ (hcoord_le v)
    have htoNat : (dotInt c xstar - dotInt c x₀).toNat ≤ (dotInt c xstar - dotInt c x₀).natAbs := by
      omega
    calc
      (dotInt c xstar - dotInt c x₀).toNat ≤ (dotInt c xstar - dotInt c x₀).natAbs := htoNat
      _ ≤ (∑ v : V, (c v).natAbs) * (2 * ∑ u : V, ∑ α ∈ B.sets u, α.natAbs) := hnatAbs.trans hmul_le
      _ ≤ 2 ^ Cbits * (2 * 2 ^ Bbits) :=
        Nat.mul_le_mul hC_sum (Nat.mul_le_mul_left 2 hB_sum)
      _ = 2 ^ (Bbits + Cbits + 1) := by rw [pow_succ, pow_add]; ring
  calc
    Nat.log 2 (dotInt c xstar - dotInt c x₀).toNat ≤ Nat.log 2 (2 ^ (Bbits + Cbits + 1)) :=
      Nat.log_mono_right hdiff_le
    _ = Bbits + Cbits + 1 := Nat.log_pow (by omega : 1 < 2) _
    _ = linearBitSize B c + 1 := rfl

end GeometricDecayAndBitSize

section ValuatedAlgorithm

universe u

/-- Lifting a `FreeM` program into `TimeM ℕ` with uniform per-query cost `k` preserves the
return value of `Cslib.FreeM.eval`. -/
theorem freeM_liftM_timeM_ret {Q : Type u → Type u} {α : Type u}
    (oracle : {ι : Type u} → Q ι → ι) (k : ℕ) (p : Cslib.FreeM Q α) :
    (p.liftM fun op ↦ (⟨oracle op, k⟩ : Cslib.Algorithms.Lean.TimeM ℕ _)).ret =
      p.eval oracle := by
  induction p with
  | pure a => exact (Cslib.FreeM.eval_pure oracle a).symm
  | lift_bind op cont ih =>
    exact (ih (oracle op)).trans (Cslib.FreeM.eval_liftBind oracle op cont).symm

/-- Lifting a `FreeM` program into `TimeM ℕ` with uniform per-query cost `k` accumulates total
cost `k * p.countQueries oracle`. -/
theorem freeM_liftM_timeM_time {Q : Type u → Type u} {α : Type u}
    (oracle : {ι : Type u} → Q ι → ι) (k : ℕ) (p : Cslib.FreeM Q α) :
    (p.liftM fun op ↦ (⟨oracle op, k⟩ : Cslib.Algorithms.Lean.TimeM ℕ _)).time =
      k * p.countQueries oracle := by
  change Cslib.FreeM.cost oracle (fun _ ↦ k) p = k * p.countQueries oracle
  induction p with
  | pure a => simp
  | lift_bind op cont ih =>
    change k + Cslib.FreeM.cost oracle (fun _ ↦ k) (cont (oracle op)) =
      k * (1 + Cslib.FreeM.countQueries oracle (cont (oracle op)))
    rw [ih (oracle op)]
    ring

/-- Oracle query functor for `(C3')` (`thm:mainweighted`, `main.tex:1071-1074`): given a direct
product of parity intervals `P : V → ParityInterval`, return `some (x, f x)` for a maximizer
`x ∈ J ∩ P`, or `none` if `J ∩ P = ∅`. -/
inductive ValuatedBoxQuery (V : Type u) : Type u → Type u
  | maxOnBox (P : V → ParityInterval) : ValuatedBoxQuery V (Option ((V → ℤ) × ℤ))

/-- Validity predicate for a `(C3')` valuated parity-interval box oracle (`main.tex:1071-1074`). -/
def IsValuatedBoxOracle {V : Type u} (J : Set (V → ℤ)) (f : (V → ℤ) → ℤ)
    (oracle : {ι : Type u} → ValuatedBoxQuery V ι → ι) : Prop :=
  ∀ P : V → ParityInterval,
    (∀ x val, oracle (ValuatedBoxQuery.maxOnBox P) = some (x, val) →
      x ∈ J ∧ x ∈ ParityInterval.prodSet P ∧ val = f x ∧
      ∀ z ∈ J, z ∈ ParityInterval.prodSet P → f z ≤ f x) ∧
    (oracle (ValuatedBoxQuery.maxOnBox P) = none →
      ∀ z ∈ J, z ∉ ParityInterval.prodSet P)

theorem isValuatedBoxOracle_iff {V : Type u} (J : Set (V → ℤ)) (f : (V → ℤ) → ℤ)
    (oracle : {ι : Type u} → ValuatedBoxQuery V ι → ι) :
    IsValuatedBoxOracle J f oracle ↔
      ∀ P : V → ParityInterval,
        (∀ x val, oracle (ValuatedBoxQuery.maxOnBox P) = some (x, val) →
          x ∈ J ∧ x ∈ ParityInterval.prodSet P ∧ val = f x ∧
          ∀ z ∈ J, z ∈ ParityInterval.prodSet P → f z ≤ f x) ∧
        (oracle (ValuatedBoxQuery.maxOnBox P) = none →
          ∀ z ∈ J, z ∉ ParityInterval.prodSet P) := Iff.rfl

variable {V : Type u} [Fintype V] [DecidableEq V] [LinearOrder V]

/-- Scan a list of parity-interval boxes using the `(C3')` oracle, tracking the best candidate. -/
def scanValuatedBoxes (boxes : List (V → ParityInterval)) (bestX : V → ℤ) (bestVal : ℤ) :
    Cslib.FreeM (ValuatedBoxQuery V) ((V → ℤ) × ℤ) :=
  match boxes with
  | [] => pure (bestX, bestVal)
  | P :: Ps => do
    let ans ← Cslib.FreeM.lift (ValuatedBoxQuery.maxOnBox P)
    match ans with
    | some (candX, candVal) =>
      if bestVal < candVal then scanValuatedBoxes Ps candX candVal
      else scanValuatedBoxes Ps bestX bestVal
    | none => scanValuatedBoxes Ps bestX bestVal

/-- Local-search loop of **Algorithm 2 (`alg:02`, `main.tex:1083-1093`)** with early termination
when `f(x') = f(x)`. -/
def alg2Loop (B : JumpBox V) : ℕ → (V → ℤ) → ℤ → Cslib.FreeM (ValuatedBoxQuery V) (V → ℤ)
  | 0, x, _ => pure x
  | fuel + 1, x, curVal => do
    let res ← scanValuatedBoxes (distLeTwoBoxes B x) x curVal
    if res.2 ≤ curVal then pure x
    else alg2Loop B fuel res.1 res.2

/-- **Algorithm 2 (`alg:02`, `main.tex:1083-1093`)** in `Cslib.FreeM` using only the `(C3')` oracle
and inputs `(B, x₀)`. -/
def alg2Query (B : JumpBox V) (x₀ : V → ℤ) : Cslib.FreeM (ValuatedBoxQuery V) (V → ℤ) := do
  let init ← Cslib.FreeM.lift
    (ValuatedBoxQuery.maxOnBox (fun v ↦ ParityInterval.singleton (x₀ v)))
  match init with
  | some (_, val₀) => alg2Loop B ((∏ v : V, (B.sets v).card) + 1) x₀ val₀
  | none => pure x₀

/-- Host + oracle time-tracked interpretation of **Algorithm 2** in `Cslib.Algorithms.Lean.TimeM ℕ`,
charging `Fintype.card V + 1` host/oracle steps per box query. -/
def alg2Time (oracle : {ι : Type u} → ValuatedBoxQuery V ι → ι) (B : JumpBox V) (x₀ : V → ℤ) :
    Cslib.Algorithms.Lean.TimeM ℕ (V → ℤ) :=
  (alg2Query B x₀).liftM fun op ↦ ⟨oracle op, Fintype.card V + 1⟩

omit [Fintype V] [DecidableEq V] [LinearOrder V] in
private theorem scanValuatedBoxes_countQueries
    (oracle : {ι : Type u} → ValuatedBoxQuery V ι → ι)
    (boxes : List (V → ParityInterval)) (bestX : V → ℤ) (bestVal : ℤ) :
    (scanValuatedBoxes boxes bestX bestVal).countQueries oracle = boxes.length := by
  induction boxes generalizing bestX bestVal with
  | nil => simp [scanValuatedBoxes]
  | cons P Ps ih =>
    simp only [scanValuatedBoxes, Cslib.FreeM.countQueries_liftBind, List.length_cons]
    cases oracle (ValuatedBoxQuery.maxOnBox P) with
    | none => dsimp only; rw [ih]; omega
    | some p =>
      dsimp only
      split_ifs <;> (rw [ih]; omega)

omit [DecidableEq V] [LinearOrder V] in
private theorem scanValuatedBoxes_eval_spec {J : Set (V → ℤ)} {f : (V → ℤ) → ℤ}
    {oracle : {ι : Type u} → ValuatedBoxQuery V ι → ι}
    (horacle : IsValuatedBoxOracle J f oracle)
    (B : JumpBox V) {x : V → ℤ}
    (boxes : List (V → ParityInterval))
    (hsound : ∀ P ∈ boxes, ∀ y ∈ ParityInterval.prodSet P, B.mem y ∧ B.dist x y ≤ 2)
    {bestX : V → ℤ} (hbxJ : bestX ∈ J) (hbxB : B.mem bestX) (hbxD : B.dist x bestX ≤ 2) :
    let res := (scanValuatedBoxes boxes bestX (f bestX)).eval oracle
    res.1 ∈ J ∧ B.mem res.1 ∧ B.dist x res.1 ≤ 2 ∧ res.2 = f res.1 ∧
    f bestX ≤ f res.1 ∧
    ∀ P ∈ boxes, ∀ z ∈ J, z ∈ ParityInterval.prodSet P → f z ≤ f res.1 := by
  induction boxes generalizing bestX with
  | nil =>
    simp only [scanValuatedBoxes, Cslib.FreeM.eval_pure, List.not_mem_nil, false_implies,
      implies_true, and_true, le_rfl]
    exact ⟨hbxJ, hbxB, hbxD⟩
  | cons P Ps ih =>
    simp only [scanValuatedBoxes, Cslib.FreeM.eval_liftBind]
    have hP_sound := fun y hy ↦ hsound P (List.mem_cons_self ..) y hy
    have hPs_sound := fun Q hQ y hy ↦ hsound Q (List.mem_cons_of_mem P hQ) y hy
    cases h_ans : oracle (ValuatedBoxQuery.maxOnBox P) with
    | none =>
      dsimp only
      have hnone := (horacle P).2 h_ans
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih hPs_sound hbxJ hbxB hbxD
      refine ⟨h1, h2, h3, h4, h5, fun Q hQ z hzJ hzQ ↦ ?_⟩
      rcases List.mem_cons.mp hQ with rfl | hQ'
      · exact absurd hzQ (hnone z hzJ)
      · exact h6 Q hQ' z hzJ hzQ
    | some cand =>
      rcases cand with ⟨candX, candVal⟩
      dsimp only
      obtain ⟨hcJ, hcP, rfl, hcMax⟩ := (horacle P).1 candX candVal h_ans
      obtain ⟨hcB, hcD⟩ := hP_sound candX hcP
      split_ifs with hlt
      · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih hPs_sound hcJ hcB hcD
        refine ⟨h1, h2, h3, h4, (le_of_lt hlt).trans h5, fun Q hQ z hzJ hzQ ↦ ?_⟩
        rcases List.mem_cons.mp hQ with rfl | hQ'
        · exact (hcMax z hzJ hzQ).trans h5
        · exact h6 Q hQ' z hzJ hzQ
      · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih hPs_sound hbxJ hbxB hbxD
        refine ⟨h1, h2, h3, h4, h5, fun Q hQ z hzJ hzQ ↦ ?_⟩
        rcases List.mem_cons.mp hQ with rfl | hQ'
        · exact (hcMax z hzJ hzQ).trans ((not_lt.mp hlt).trans h5)
        · exact h6 Q hQ' z hzJ hzQ

/-- One local-improvement scan over `distLeTwoBoxes B x` finds a maximizer on
`{z ∈ J ∩ B | dist_B(x, z) ≤ 2}`. -/
private theorem scan_distLeTwo_spec {J : Set (V → ℤ)} {f : (V → ℤ) → ℤ}
    {oracle : {ι : Type u} → ValuatedBoxQuery V ι → ι}
    (horacle : IsValuatedBoxOracle J f oracle)
    (B : JumpBox V) {x : V → ℤ} (hxJ : x ∈ J) (hxB : B.mem x) :
    let res := (scanValuatedBoxes (distLeTwoBoxes B x) x (f x)).eval oracle
    res.1 ∈ J ∧ B.mem res.1 ∧ B.dist x res.1 ≤ 2 ∧ res.2 = f res.1 ∧
    ∀ z ∈ J, B.mem z → B.dist x z ≤ 2 → f z ≤ f res.1 := by
  obtain ⟨_, hsound, hcomp⟩ := distLeTwoBoxes_spec B x
  obtain ⟨h1, h2, h3, h4, _, h6⟩ :=
    scanValuatedBoxes_eval_spec horacle B (distLeTwoBoxes B x) hsound hxJ hxB
      (by rw [B.dist_self]; omega)
  refine ⟨h1, h2, h3, h4, fun z hzJ hzB hzD ↦ ?_⟩
  obtain ⟨P, hP, hzP⟩ := hcomp z hzB hzD
  exact h6 P hP z hzJ hzP

/-- Count of strictly improving iterations executed by `alg2Loop` before termination. -/
private def alg2IterCount (oracle : {ι : Type u} → ValuatedBoxQuery V ι → ι)
    (B : JumpBox V) : ℕ → (V → ℤ) → ℤ → ℕ
  | 0, _, _ => 0
  | fuel + 1, x, curVal =>
    let res := (scanValuatedBoxes (distLeTwoBoxes B x) x curVal).eval oracle
    if res.2 ≤ curVal then 0
    else 1 + alg2IterCount oracle B fuel res.1 res.2

/-- State after `t` steps of `alg2Loop`. -/
private def alg2State (oracle : {ι : Type u} → ValuatedBoxQuery V ι → ι)
    (B : JumpBox V) (x₀ : V → ℤ) (val₀ : ℤ) : ℕ → (V → ℤ) × ℤ
  | 0 => (x₀, val₀)
  | t + 1 =>
    let cur := alg2State oracle B x₀ val₀ t
    (scanValuatedBoxes (distLeTwoBoxes B cur.1) cur.1 cur.2).eval oracle

private theorem alg2Loop_countQueries_le
    (oracle : {ι : Type u} → ValuatedBoxQuery V ι → ι)
    (B : JumpBox V) (fuel : ℕ) (x : V → ℤ) (curVal : ℤ) :
    (alg2Loop B fuel x curVal).countQueries oracle ≤
      (alg2IterCount oracle B fuel x curVal + 1) *
        (2 * (Fintype.card V) ^ 2 + 2 * Fintype.card V + 1) := by
  induction fuel generalizing x curVal with
  | zero => simp [alg2Loop]
  | succ fuel ih =>
    simp only [alg2Loop, alg2IterCount, Cslib.FreeM.countQueries_bind]
    have hlen : (distLeTwoBoxes B x).length ≤
        2 * (Fintype.card V) ^ 2 + 2 * Fintype.card V + 1 := (distLeTwoBoxes_spec B x).1
    have hq := scanValuatedBoxes_countQueries oracle (distLeTwoBoxes B x) x curVal
    set res := (scanValuatedBoxes (distLeTwoBoxes B x) x curVal).eval oracle
    split_ifs with hle
    · simp only [Cslib.FreeM.countQueries_pure, add_zero, hq]; omega
    · have hih := ih res.1 res.2
      have h1 : (1 + alg2IterCount oracle B fuel res.1 res.2 + 1) *
          (2 * (Fintype.card V) ^ 2 + 2 * Fintype.card V + 1) =
          (2 * (Fintype.card V) ^ 2 + 2 * Fintype.card V + 1) +
          (alg2IterCount oracle B fuel res.1 res.2 + 1) *
          (2 * (Fintype.card V) ^ 2 + 2 * Fintype.card V + 1) := by ring
      omega

private theorem alg2Loop_optimal_of_pigeonhole {J : Set (V → ℤ)} {f : (V → ℤ) → ℤ}
    (hf : IsSBOMJump J f) {oracle : {ι : Type u} → ValuatedBoxQuery V ι → ι}
    (horacle : IsValuatedBoxOracle J f oracle) (B : JumpBox V)
    (Bfin : Finset (V → ℤ)) (hBfin : ∀ z, z ∈ Bfin ↔ B.mem z) :
    ∀ (fuel : ℕ) (x : V → ℤ), x ∈ J → B.mem x →
      (Bfin.filter fun y ↦ f x < f y).card + 1 ≤ fuel →
      let out := (alg2Loop B fuel x (f x)).eval oracle
      out ∈ J ∧ B.mem out ∧ ∀ z ∈ J, B.mem z → f z ≤ f out := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h; omega
  | succ fuel ih =>
    intro x hxJ hxB hfuel
    simp only [alg2Loop, Cslib.FreeM.eval_bind]
    have hscan := scan_distLeTwo_spec horacle B hxJ hxB
    set res := (scanValuatedBoxes (distLeTwoBoxes B x) x (f x)).eval oracle
    obtain ⟨hrJ, hrB, hrD, hrVal, hrMax⟩ := hscan
    split_ifs with hle
    · simp only [Cslib.FreeM.eval_pure]
      refine ⟨hxJ, hxB, (optimal_iff_local_optimal_valuated hf hxJ hxB).mpr ?_⟩
      intro y hyJ hyB hyD
      have h1 := hrMax y hyJ hyB hyD
      omega
    · have hlt : f x < f res.1 := by omega
      have hsub : (Bfin.filter fun y ↦ f res.1 < f y) ⊂ (Bfin.filter fun y ↦ f x < f y) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun y hy ↦ ?_, fun heq ↦ ?_⟩
        · simp only [Finset.mem_filter] at hy ⊢; exact ⟨hy.1, lt_trans hlt hy.2⟩
        · have hmem : res.1 ∈ Bfin.filter fun y ↦ f x < f y :=
            Finset.mem_filter.mpr ⟨(hBfin res.1).mpr hrB, hlt⟩
          rw [← heq, Finset.mem_filter] at hmem
          exact lt_irrefl _ hmem.2
      have hcard_lt := Finset.card_lt_card hsub
      rw [hrVal]
      exact ih res.1 hrJ hrB (by omega)

private theorem alg2IterCount_le_geometric {J : Set (V → ℤ)} {f : (V → ℤ) → ℤ}
    (hf : IsSBOMJump J f) {oracle : {ι : Type u} → ValuatedBoxQuery V ι → ι}
    (horacle : IsValuatedBoxOracle J f oracle) (B : JumpBox V)
    {xstar : V → ℤ} (hxstarJ : xstar ∈ J) (hxstarB : B.mem xstar)
    (hopt : ∀ z ∈ J, B.mem z → f z ≤ f xstar) :
    ∀ (fuel : ℕ) (x : V → ℤ), x ∈ J → B.mem x →
      alg2IterCount oracle B fuel x (f x) ≤
        B.size * (Nat.log 2 (f xstar - f x).toNat + 1) := by
  intro fuel x hxJ hxB
  set r := alg2IterCount oracle B fuel x (f x)
  -- Track the exact chain of `r + 1` states `s 0, ..., s r` executed by `alg2Loop`.
  have htrace : ∀ (k : ℕ) (z : V → ℤ), z ∈ J → B.mem z →
      ∀ t ≤ alg2IterCount oracle B k z (f z),
        let st := alg2State oracle B z (f z) t
        st.1 ∈ J ∧ B.mem st.1 ∧ st.2 = f st.1 ∧
        (t < alg2IterCount oracle B k z (f z) →
          let nxt := alg2State oracle B z (f z) (t + 1)
          f st.1 < f nxt.1 ∧
          ∀ y ∈ J, B.mem y → B.dist st.1 y ≤ 2 → f y ≤ f nxt.1) := by
    intro k
    induction k with
    | zero =>
      intro z hzJ hzB t ht
      have ht0 : t = 0 := by simpa [alg2IterCount] using ht
      subst ht0
      simp [alg2State, alg2IterCount, hzJ, hzB]
    | succ k ih =>
      intro z hzJ hzB t ht
      have hscan := scan_distLeTwo_spec horacle B hzJ hzB
      set res := (scanValuatedBoxes (distLeTwoBoxes B z) z (f z)).eval oracle
      obtain ⟨hrJ, hrB, hrD, hrVal, hrMax⟩ := hscan
      by_cases hle : res.2 ≤ f z
      · have hit0 : alg2IterCount oracle B (k + 1) z (f z) = 0 := by
          simp [alg2IterCount, res, hle]
        have ht0 : t = 0 := by omega
        subst ht0
        simp [alg2State, hit0, hzJ, hzB]
      · have hit_eq : alg2IterCount oracle B (k + 1) z (f z) =
            1 + alg2IterCount oracle B k res.1 (f res.1) := by
          rw [alg2IterCount]
          change (if res.2 ≤ f z then 0 else 1 + alg2IterCount oracle B k res.1 res.2) = _
          rw [ite_eq_right hle, hrVal]
        cases t with
        | zero =>
          refine ⟨hzJ, hzB, rfl, fun _ ↦ ?_⟩
          have h1 : alg2State oracle B z (f z) 1 = res := rfl
          rw [h1]
          dsimp only [alg2State]
          exact ⟨by omega, hrMax⟩
        | succ t =>
          have hshift : ∀ n, alg2State oracle B z (f z) (n + 1) =
              alg2State oracle B res.1 (f res.1) n := by
            intro n
            induction n with
            | zero =>
              change res = (res.1, f res.1)
              exact Prod.ext rfl hrVal
            | succ n ihn =>
              change (scanValuatedBoxes (distLeTwoBoxes B (alg2State oracle B z (f z) (n + 1)).1)
                  (alg2State oracle B z (f z) (n + 1)).1
                  (alg2State oracle B z (f z) (n + 1)).2).eval oracle =
                (scanValuatedBoxes (distLeTwoBoxes B (alg2State oracle B res.1 (f res.1) n).1)
                  (alg2State oracle B res.1 (f res.1) n).1
                  (alg2State oracle B res.1 (f res.1) n).2).eval oracle
              rw [ihn]
          rw [hshift t]
          have hrec := ih res.1 hrJ hrB t (by omega)
          refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, fun hlt ↦ ?_⟩
          rw [hshift (t + 1)]
          exact hrec.2.2.2 (by omega)
  by_cases hr0 : r = 0
  · omega
  · have hBpos : 1 ≤ B.size := by
      have hst0 := htrace fuel x hxJ hxB 0 (Nat.zero_le _)
      obtain ⟨hlt0, _⟩ := hst0.2.2.2 (by omega)
      by_contra h0
      have hcard0 : Fintype.card V = 0 := by have := card_le_size B; omega
      have hE : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard0
      have heq : (alg2State oracle B x (f x) 1).1 = x := funext fun v ↦ hE.elim v
      rw [heq] at hlt0; exact lt_irrefl _ hlt0
    by_contra hgt
    push Not at hgt
    let Δ : ℕ → ℕ := fun t ↦ (f xstar - f (alg2State oracle B x (f x) t).1).toNat
    have hdecay : ∀ t < r, (Δ (t + 1) : ℝ) ≤ (1 - 1 / (B.size : ℝ)) * (Δ t : ℝ) := by
      intro t ht
      have hst := htrace fuel x hxJ hxB t (le_of_lt ht)
      have hnxt := htrace fuel x hxJ hxB (t + 1) ht
      obtain ⟨hlt, hmax⟩ := hst.2.2.2 ht
      have hne : (alg2State oracle B x (f x) t).1 ≠ xstar := by
        intro heq
        have hle := hopt (alg2State oracle B x (f x) (t + 1)).1 hnxt.1 hnxt.2.1
        rw [heq] at hlt; omega
      have hratio := update_ratio_valuated hf hxstarJ hxstarB hopt hst.1 hst.2.1 hne hmax
      have hl1_le : l1Norm (xstar - (alg2State oracle B x (f x) t).1) ≤ 2 * B.size :=
        B.l1Norm_le_two_mul_size hxstarB hst.2.1
      have hl1_pos : 0 < l1Norm (xstar - (alg2State oracle B x (f x) t).1) := by
        by_contra h0
        have hz : l1Norm (xstar - (alg2State oracle B x (f x) t).1) = 0 := by omega
        have hsub := l1Norm_eq_zero_iff.mp hz
        apply hne; ext v; have hv := congrFun hsub v
        simp only [Pi.sub_apply, Pi.zero_apply] at hv; omega
      have hinv_le : 1 / (B.size : ℝ) ≤
          2 / (l1Norm (xstar - (alg2State oracle B x (f x) t).1) : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : (l1Norm (xstar - (alg2State oracle B x (f x) t).1) : ℝ) ≤ 2 * (B.size : ℝ) := by
          exact_mod_cast hl1_le
        linarith
      have hopt_t : f (alg2State oracle B x (f x) t).1 ≤ f xstar := hopt _ hst.1 hst.2.1
      have hopt_n : f (alg2State oracle B x (f x) (t + 1)).1 ≤ f xstar := hopt _ hnxt.1 hnxt.2.1
      have hΔt : (Δ t : ℝ) = (f xstar : ℝ) - (f (alg2State oracle B x (f x) t).1 : ℝ) := by
        dsimp only [Δ]; rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]; push_cast; ring
      have hΔn : (Δ (t + 1) : ℝ) =
          (f xstar : ℝ) - (f (alg2State oracle B x (f x) (t + 1)).1 : ℝ) := by
        dsimp only [Δ]; rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]; push_cast; ring
      have h1 : (1 / (B.size : ℝ)) * (Δ t : ℝ) ≤
          2 / (l1Norm (xstar - (alg2State oracle B x (f x) t).1) : ℝ) * (Δ t : ℝ) :=
        mul_le_mul_of_nonneg_right hinv_le (Nat.cast_nonneg _)
      rw [hΔt] at h1
      rw [hΔt, hΔn]
      linarith
    have hΔ0 : Δ 0 = (f xstar - f x).toNat := rfl
    have hzero := geometric_decay_eq_zero hBpos hdecay (by rw [hΔ0]; exact le_of_lt hgt)
    have hst_T := htrace fuel x hxJ hxB (B.size * (Nat.log 2 (Δ 0) + 1))
      (by rw [hΔ0]; exact le_of_lt hgt)
    obtain ⟨hlt_T, _⟩ := hst_T.2.2.2 (by rw [hΔ0]; exact hgt)
    have hnxt_T := htrace fuel x hxJ hxB (B.size * (Nat.log 2 (Δ 0) + 1) + 1)
      (by rw [hΔ0]; exact hgt)
    have hopt_nxt := hopt _ hnxt_T.1 hnxt_T.2.1
    have hopt_T := hopt _ hst_T.1 hst_T.2.1
    dsimp only [Δ, alg2State] at hzero
    rw [hΔ0] at hst_T hlt_T hnxt_T hopt_nxt hopt_T
    omega

/-- **Theorem 5.1 (`thm:mainweighted`, `main.tex:1061-1075`)**: Given `(C1')` `x₀ ∈ J ∩ B`,
`(C2')` `f` satisfies `(SBO-M-JUMP)`, and `(C3')` a valuated parity-interval box oracle `oracle`,
Algorithm 2 (`alg2Query` / `alg2Time`) computes a global maximizer `x* ∈ J ∩ B` of `f`, using
at most `1 + (2|V|² + 2|V| + 1) * (B_size * (⌊log₂(OPT - f(x₀))⌋ + 1) + 1)` oracle queries
(bounded by `8 * (L + 1) ^ 4` in input bit-size `L = valuatedBitSize B M`, and total host+oracle
time `alg2Time.time ≤ 8 * (L + 1) ^ 5`). -/
theorem theorem_valuated_jump_system_intersection {J : Set (V → ℤ)} {f : (V → ℤ) → ℤ}
    (B : JumpBox V) {x₀ : V → ℤ}
    (hC1' : x₀ ∈ J ∧ B.mem x₀) (hC2' : IsSBOMJump J f)
    {oracle : {ι : Type u} → ValuatedBoxQuery V ι → ι}
    (hC3' : IsValuatedBoxOracle J f oracle)
    {M : ℕ} (hM : ∀ z ∈ J, B.mem z → (f z).natAbs ≤ M) :
    let xOut := (alg2Query B x₀).eval oracle
    let L := valuatedBitSize B M
    xOut ∈ J ∧ B.mem xOut ∧ (∀ z ∈ J, B.mem z → f z ≤ f xOut) ∧
    (alg2Query B x₀).countQueries oracle ≤
      1 + (2 * (Fintype.card V) ^ 2 + 2 * Fintype.card V + 1) *
        (B.size * (Nat.log 2 (f xOut - f x₀).toNat + 1) + 1) ∧
    (alg2Query B x₀).countQueries oracle ≤ 8 * (L + 1) ^ 4 ∧
    (alg2Time oracle B x₀).ret = xOut ∧
    (alg2Time oracle B x₀).time ≤ 8 * (L + 1) ^ 5 := by
  classical
  have hsing_mem : x₀ ∈ ParityInterval.prodSet (fun v ↦ ParityInterval.singleton (x₀ v)) :=
    (ParityInterval.mem_prodSet_iff _ _).mpr fun v ↦
      (ParityInterval.mem_singleton_iff (x₀ v) (x₀ v)).mpr rfl
  have hinit_some : ∃ val₀, oracle (ValuatedBoxQuery.maxOnBox
      (fun v ↦ ParityInterval.singleton (x₀ v))) = some (x₀, val₀) ∧ val₀ = f x₀ := by
    cases h : oracle (ValuatedBoxQuery.maxOnBox (fun v ↦ ParityInterval.singleton (x₀ v))) with
    | none => exact absurd hsing_mem ((hC3' _).2 h x₀ hC1'.1)
    | some p =>
      rcases p with ⟨x1, val1⟩
      obtain ⟨_, hx1P, rfl, _⟩ := (hC3' _).1 x1 val1 h
      have hx1_eq : x1 = x₀ := funext fun v ↦
        (ParityInterval.mem_singleton_iff _ _).mp ((ParityInterval.mem_prodSet_iff _ _).mp hx1P v)
      subst hx1_eq
      exact ⟨f x1, rfl, rfl⟩
  obtain ⟨val₀, hinit, rfl⟩ := hinit_some
  let Bfin : Finset (V → ℤ) := Fintype.piFinset B.sets
  have hBfin : ∀ z, z ∈ Bfin ↔ B.mem z := fun z ↦ by
    simp [Bfin, Fintype.mem_piFinset, JumpBox.mem_iff]
  have hBfin_card : Bfin.card = ∏ v : V, (B.sets v).card := Fintype.card_piFinset B.sets
  have hfuel : (Bfin.filter fun y ↦ f x₀ < f y).card + 1 ≤ (∏ v : V, (B.sets v).card) + 1 := by
    rw [← hBfin_card]
    exact Nat.add_le_add_right (Finset.card_le_card (Finset.filter_subset _ _)) 1
  have hopt_loop := alg2Loop_optimal_of_pigeonhole hC2' hC3' B Bfin hBfin
    ((∏ v : V, (B.sets v).card) + 1) x₀ hC1'.1 hC1'.2 hfuel
  have heval_eq : (alg2Query B x₀).eval oracle =
      (alg2Loop B ((∏ v : V, (B.sets v).card) + 1) x₀ (f x₀)).eval oracle := by
    simp [alg2Query, hinit]
  have hq_eq : (alg2Query B x₀).countQueries oracle =
      1 + (alg2Loop B ((∏ v : V, (B.sets v).card) + 1) x₀ (f x₀)).countQueries oracle := by
    simp [alg2Query, hinit]
  set xOut := (alg2Query B x₀).eval oracle
  have hxOutJ : xOut ∈ J := heval_eq ▸ hopt_loop.1
  have hxOutB : B.mem xOut := heval_eq ▸ hopt_loop.2.1
  have hxOutOpt : ∀ z ∈ J, B.mem z → f z ≤ f xOut := heval_eq ▸ hopt_loop.2.2
  have hiter_le := alg2IterCount_le_geometric hC2' hC3' B hxOutJ hxOutB hxOutOpt
    ((∏ v : V, (B.sets v).card) + 1) x₀ hC1'.1 hC1'.2
  have hq_loop := alg2Loop_countQueries_le oracle B ((∏ v : V, (B.sets v).card) + 1) x₀ (f x₀)
  have hq_exact : (alg2Query B x₀).countQueries oracle ≤
      1 + (2 * (Fintype.card V) ^ 2 + 2 * Fintype.card V + 1) *
        (B.size * (Nat.log 2 (f xOut - f x₀).toNat + 1) + 1) := by
    rw [hq_eq]
    have h1 : (alg2IterCount oracle B ((∏ v : V, (B.sets v).card) + 1) x₀ (f x₀) + 1) *
        (2 * (Fintype.card V) ^ 2 + 2 * Fintype.card V + 1) ≤
        (B.size * (Nat.log 2 (f xOut - f x₀).toNat + 1) + 1) *
          (2 * (Fintype.card V) ^ 2 + 2 * Fintype.card V + 1) :=
      Nat.mul_le_mul_right _ (Nat.add_le_add_right hiter_le 1)
    have h2 := hq_loop.trans h1
    rw [Nat.mul_comm] at h2
    omega
  set L := valuatedBitSize B M
  have hB_le : B.size ≤ L := size_le_valuatedBitSize B M
  have hV_le : Fintype.card V ≤ L := (card_le_size B).trans hB_le
  have hlog_le : Nat.log 2 (f xOut - f x₀).toNat + 1 ≤ L + 1 := by
    have h1 : (f xOut).natAbs ≤ M := hM xOut hxOutJ hxOutB
    have h2 : (f x₀).natAbs ≤ M := hM x₀ hC1'.1 hC1'.2
    have hgap : (f xOut - f x₀).toNat ≤ 2 * (M + 1) := by omega
    have hlog2 : Nat.log 2 (2 * (M + 1)) = Nat.log 2 (M + 1) + 1 := by
      rw [Nat.mul_comm]
      exact Nat.log_mul_base (by omega : 1 < 2) (by omega : M + 1 ≠ 0)
    have hmono : Nat.log 2 (f xOut - f x₀).toNat ≤ Nat.log 2 (M + 1) + 1 := by
      rw [← hlog2]; exact Nat.log_mono_right hgap
    have hM_le : Nat.log 2 (M + 1) + 1 ≤ L := Nat.le_add_left _ _
    omega
  have hq_poly : (alg2Query B x₀).countQueries oracle ≤ 8 * (L + 1) ^ 4 := by
    have h1 : 2 * (Fintype.card V) ^ 2 + 2 * Fintype.card V + 1 ≤ 4 * (L + 1) ^ 2 := by
      have hsq : (Fintype.card V) ^ 2 ≤ L ^ 2 := Nat.pow_le_pow_left hV_le 2
      nlinarith
    have h2 : B.size * (Nat.log 2 (f xOut - f x₀).toNat + 1) + 1 ≤ (L + 1) ^ 2 := by
      have hm : B.size * (Nat.log 2 (f xOut - f x₀).toNat + 1) ≤ L * (L + 1) :=
        Nat.mul_le_mul hB_le hlog_le
      nlinarith
    have h3 : (2 * (Fintype.card V) ^ 2 + 2 * Fintype.card V + 1) *
        (B.size * (Nat.log 2 (f xOut - f x₀).toNat + 1) + 1) ≤
        (4 * (L + 1) ^ 2) * (L + 1) ^ 2 := Nat.mul_le_mul h1 h2
    have h4 : 1 ≤ (L + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
    have h5 : 4 * (L + 1) ^ 2 * (L + 1) ^ 2 = 4 * (L + 1) ^ 4 := by ring
    omega
  have htime_ret : (alg2Time oracle B x₀).ret = xOut :=
    freeM_liftM_timeM_ret oracle (Fintype.card V + 1) (alg2Query B x₀)
  have htime_eq : (alg2Time oracle B x₀).time =
      (Fintype.card V + 1) * (alg2Query B x₀).countQueries oracle :=
    freeM_liftM_timeM_time oracle (Fintype.card V + 1) (alg2Query B x₀)
  have htime_poly : (alg2Time oracle B x₀).time ≤ 8 * (L + 1) ^ 5 := by
    rw [htime_eq]
    have h1 : Fintype.card V + 1 ≤ L + 1 := Nat.add_le_add_right hV_le 1
    calc
      (Fintype.card V + 1) * (alg2Query B x₀).countQueries oracle ≤
          (L + 1) * (8 * (L + 1) ^ 4) := Nat.mul_le_mul h1 hq_poly
      _ = 8 * (L + 1) ^ 5 := by ring
  exact ⟨hxOutJ, hxOutB, hxOutOpt, hq_exact, hq_poly, htime_ret, htime_poly⟩

end ValuatedAlgorithm

section LinearAlgorithm

universe u

/-- Oracle query functor for `(C3)` (`thm:main`, `main.tex:266-269`): given a direct product of
parity intervals `P : V → ParityInterval`, return `some x` for a maximizer `x ∈ J ∩ P` of `cᵀ x`,
or `none` if `J ∩ P = ∅`. -/
inductive LinearBoxQuery (V : Type u) : Type u → Type u
  | maxOnBox (P : V → ParityInterval) : LinearBoxQuery V (Option (V → ℤ))

/-- Validity predicate for a `(C3)` linear parity-interval box oracle (`main.tex:266-269`). -/
def IsLinearBoxOracle {V : Type u} [Fintype V] (J : Set (V → ℤ)) (c : V → ℤ)
    (oracle : {ι : Type u} → LinearBoxQuery V ι → ι) : Prop :=
  ∀ P : V → ParityInterval,
    (∀ x, oracle (LinearBoxQuery.maxOnBox P) = some x →
      x ∈ J ∧ x ∈ ParityInterval.prodSet P ∧
      ∀ z ∈ J, z ∈ ParityInterval.prodSet P → dotInt c z ≤ dotInt c x) ∧
    (oracle (LinearBoxQuery.maxOnBox P) = none →
      ∀ z ∈ J, z ∉ ParityInterval.prodSet P)

theorem isLinearBoxOracle_iff {V : Type u} [Fintype V] (J : Set (V → ℤ)) (c : V → ℤ)
    (oracle : {ι : Type u} → LinearBoxQuery V ι → ι) :
    IsLinearBoxOracle J c oracle ↔
      ∀ P : V → ParityInterval,
        (∀ x, oracle (LinearBoxQuery.maxOnBox P) = some x →
          x ∈ J ∧ x ∈ ParityInterval.prodSet P ∧
          ∀ z ∈ J, z ∈ ParityInterval.prodSet P → dotInt c z ≤ dotInt c x) ∧
        (oracle (LinearBoxQuery.maxOnBox P) = none →
          ∀ z ∈ J, z ∉ ParityInterval.prodSet P) := Iff.rfl

variable {V : Type u} [Fintype V] [DecidableEq V] [LinearOrder V]

/-- Scan parity-interval boxes using the `(C3)` linear oracle, evaluating `cᵀ x` directly. -/
def scanLinearBoxes (c : V → ℤ) (boxes : List (V → ParityInterval)) (bestX : V → ℤ) :
    Cslib.FreeM (LinearBoxQuery V) (V → ℤ) :=
  match boxes with
  | [] => pure bestX
  | P :: Ps => do
    let ans ← Cslib.FreeM.lift (LinearBoxQuery.maxOnBox P)
    match ans with
    | some candX =>
      if dotInt c bestX < dotInt c candX then scanLinearBoxes c Ps candX
      else scanLinearBoxes c Ps bestX
    | none => scanLinearBoxes c Ps bestX

/-- Local-search loop of **Algorithm 1 (`alg:01`, `main.tex:383-391`)** with early exit when
`cᵀ x' = cᵀ x`. -/
def alg1Loop (B : JumpBox V) (c : V → ℤ) :
    ℕ → (V → ℤ) → Cslib.FreeM (LinearBoxQuery V) (V → ℤ)
  | 0, x => pure x
  | fuel + 1, x => do
    let x' ← scanLinearBoxes c (distLeTwoBoxes B x) x
    if dotInt c x' ≤ dotInt c x then pure x
    else alg1Loop B c fuel x'

/-- **Algorithm 1 (`alg:01`, `main.tex:383-391`)** in `Cslib.FreeM` using only the `(C3)` oracle
and inputs `(B, c, x₀)`. -/
def alg1Query (B : JumpBox V) (c : V → ℤ) (x₀ : V → ℤ) :
    Cslib.FreeM (LinearBoxQuery V) (V → ℤ) :=
  alg1Loop B c ((∏ v : V, (B.sets v).card) + 1) x₀

/-- Host + oracle time-tracked interpretation of **Algorithm 1** in `Cslib.Algorithms.Lean.TimeM ℕ`,
charging `Fintype.card V + 1` host/oracle steps per box query. -/
def alg1Time (oracle : {ι : Type u} → LinearBoxQuery V ι → ι) (B : JumpBox V) (c : V → ℤ)
    (x₀ : V → ℤ) : Cslib.Algorithms.Lean.TimeM ℕ (V → ℤ) :=
  (alg1Query B c x₀).liftM fun op ↦ ⟨oracle op, Fintype.card V + 1⟩

/-- Lift a `(C3)` linear oracle to a `(C3')` valuated oracle for `f = dotInt c`. -/
private def liftLinearOracle (c : V → ℤ) (oracle : {ι : Type u} → LinearBoxQuery V ι → ι) :
    {ι : Type u} → ValuatedBoxQuery V ι → ι
  | _, ValuatedBoxQuery.maxOnBox P =>
    (oracle (LinearBoxQuery.maxOnBox P)).map fun x ↦ (x, dotInt c x)

omit [DecidableEq V] [LinearOrder V] in
private theorem isValuatedBoxOracle_liftLinearOracle {J : Set (V → ℤ)} {c : V → ℤ}
    {oracle : {ι : Type u} → LinearBoxQuery V ι → ι} (h : IsLinearBoxOracle J c oracle) :
    IsValuatedBoxOracle J (dotInt c) (liftLinearOracle c oracle) := by
  intro P
  constructor
  · intro x val hsome
    simp only [liftLinearOracle, Option.map_eq_some_iff] at hsome
    obtain ⟨x', hx', hpair⟩ := hsome
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    obtain ⟨h1, h2, h3⟩ := (h P).1 x' hx'
    exact ⟨h1, h2, rfl, h3⟩
  · intro hnone
    simp only [liftLinearOracle, Option.map_eq_none_iff] at hnone
    exact (h P).2 hnone

omit [DecidableEq V] [LinearOrder V] in
private theorem scanLinearBoxes_equiv (c : V → ℤ)
    (oracle : {ι : Type u} → LinearBoxQuery V ι → ι)
    (boxes : List (V → ParityInterval)) (bestX : V → ℤ) :
    (scanLinearBoxes c boxes bestX).eval oracle =
      ((scanValuatedBoxes boxes bestX (dotInt c bestX)).eval (liftLinearOracle c oracle)).1 ∧
    (scanLinearBoxes c boxes bestX).countQueries oracle =
      (scanValuatedBoxes boxes bestX (dotInt c bestX)).countQueries
        (liftLinearOracle c oracle) := by
  induction boxes generalizing bestX with
  | nil => simp [scanLinearBoxes, scanValuatedBoxes]
  | cons P Ps ih =>
    simp only [scanLinearBoxes, scanValuatedBoxes, Cslib.FreeM.eval_liftBind,
      Cslib.FreeM.countQueries_liftBind, liftLinearOracle]
    cases oracle (LinearBoxQuery.maxOnBox P) with
    | none => simpa using ih bestX
    | some candX =>
      simp only [Option.map_some]
      split_ifs <;> [simpa using ih candX; simpa using ih bestX]

private theorem alg1Loop_equiv {J : Set (V → ℤ)} {c : V → ℤ}
    {oracle : {ι : Type u} → LinearBoxQuery V ι → ι} (hC3 : IsLinearBoxOracle J c oracle)
    (B : JumpBox V) :
    ∀ (fuel : ℕ) (x : V → ℤ), x ∈ J → B.mem x →
      (alg1Loop B c fuel x).eval oracle =
        (alg2Loop B fuel x (dotInt c x)).eval (liftLinearOracle c oracle) ∧
      (alg1Loop B c fuel x).countQueries oracle =
        (alg2Loop B fuel x (dotInt c x)).countQueries (liftLinearOracle c oracle) := by
  intro fuel
  have hval := isValuatedBoxOracle_liftLinearOracle hC3
  induction fuel with
  | zero => intro _ _ _; simp [alg1Loop, alg2Loop]
  | succ fuel ih =>
    intro x hxJ hxB
    simp only [alg1Loop, alg2Loop, Cslib.FreeM.eval_bind, Cslib.FreeM.countQueries_bind]
    obtain ⟨heval_sc, hq_sc⟩ := scanLinearBoxes_equiv c oracle (distLeTwoBoxes B x) x
    have hscan := scan_distLeTwo_spec hval B hxJ hxB
    set res := (scanValuatedBoxes (distLeTwoBoxes B x) x (dotInt c x)).eval
      (liftLinearOracle c oracle)
    rw [heval_sc, hq_sc, hscan.2.2.2.1]
    split_ifs with hle
    · simp
    · obtain ⟨he, hq⟩ := ih res.1 hscan.1 hscan.2.1
      rw [he, hq]
      exact ⟨rfl, rfl⟩

/-- **Theorem 1.4 (`thm:main`, `main.tex:256-270`)**: Given `(C1)` `x₀ ∈ J ∩ B`, `(C2)` `J`
satisfies `(SBO-JUMP)`, and `(C3)` a linear parity-interval box oracle `oracle`, Algorithm 1
(`alg1Query` / `alg1Time`) computes a global maximizer `x* ∈ J ∩ B` of `cᵀ x`, using at most
`(2|V|² + 2|V| + 1) * (B_size * (⌊log₂(OPT - cᵀ x₀)⌋ + 1) + 1)` oracle queries (bounded by
`8 * (L + 1) ^ 4` in input bit-size `L = linearBitSize B c`, and total host+oracle time
`alg1Time.time ≤ 8 * (L + 1) ^ 5`). -/
theorem theorem_jump_system_intersection {J : Set (V → ℤ)}
    (B : JumpBox V) (c : V → ℤ) {x₀ : V → ℤ}
    (hC1 : x₀ ∈ J ∧ B.mem x₀) (hC2 : IsSBOJumpSystem J)
    {oracle : {ι : Type u} → LinearBoxQuery V ι → ι}
    (hC3 : IsLinearBoxOracle J c oracle) :
    let xOut := (alg1Query B c x₀).eval oracle
    let L := linearBitSize B c
    xOut ∈ J ∧ B.mem xOut ∧ (∀ z ∈ J, B.mem z → dotInt c z ≤ dotInt c xOut) ∧
    (alg1Query B c x₀).countQueries oracle ≤
      (2 * (Fintype.card V) ^ 2 + 2 * Fintype.card V + 1) *
        (B.size * (Nat.log 2 (dotInt c xOut - dotInt c x₀).toNat + 1) + 1) ∧
    (alg1Query B c x₀).countQueries oracle ≤ 8 * (L + 1) ^ 4 ∧
    (alg1Time oracle B c x₀).ret = xOut ∧
    (alg1Time oracle B c x₀).time ≤ 8 * (L + 1) ^ 5 := by
  classical
  let oracle' : {ι : Type u} → ValuatedBoxQuery V ι → ι := liftLinearOracle c oracle
  have hC2' : IsSBOMJump J (dotInt c) := hC2.isSBOMJump_dotInt c
  have hC3' : IsValuatedBoxOracle J (dotInt c) oracle' := isValuatedBoxOracle_liftLinearOracle hC3
  let Bfin : Finset (V → ℤ) := Fintype.piFinset B.sets
  have hBfin : ∀ z, z ∈ Bfin ↔ B.mem z := fun z ↦ by
    simp [Bfin, Fintype.mem_piFinset, JumpBox.mem_iff]
  have hBfin_card : Bfin.card = ∏ v : V, (B.sets v).card := Fintype.card_piFinset B.sets
  have hfuel : (Bfin.filter fun y ↦ dotInt c x₀ < dotInt c y).card + 1 ≤
      (∏ v : V, (B.sets v).card) + 1 := by
    rw [← hBfin_card]
    exact Nat.add_le_add_right (Finset.card_le_card (Finset.filter_subset _ _)) 1
  obtain ⟨heval_eq, hq_eq⟩ := alg1Loop_equiv hC3 B ((∏ v : V, (B.sets v).card) + 1) x₀ hC1.1 hC1.2
  have hopt_loop := alg2Loop_optimal_of_pigeonhole hC2' hC3' B Bfin hBfin
    ((∏ v : V, (B.sets v).card) + 1) x₀ hC1.1 hC1.2 hfuel
  set xOut := (alg1Query B c x₀).eval oracle
  have hxOut_eq : xOut =
      (alg2Loop B ((∏ v : V, (B.sets v).card) + 1) x₀ (dotInt c x₀)).eval oracle' := heval_eq
  have hxOutJ : xOut ∈ J := hxOut_eq ▸ hopt_loop.1
  have hxOutB : B.mem xOut := hxOut_eq ▸ hopt_loop.2.1
  have hxOutOpt : ∀ z ∈ J, B.mem z → dotInt c z ≤ dotInt c xOut := hxOut_eq ▸ hopt_loop.2.2
  have hiter_le := alg2IterCount_le_geometric hC2' hC3' B hxOutJ hxOutB hxOutOpt
    ((∏ v : V, (B.sets v).card) + 1) x₀ hC1.1 hC1.2
  have hq_loop := alg2Loop_countQueries_le oracle' B
    ((∏ v : V, (B.sets v).card) + 1) x₀ (dotInt c x₀)
  have hq_exact : (alg1Query B c x₀).countQueries oracle ≤
      (2 * (Fintype.card V) ^ 2 + 2 * Fintype.card V + 1) *
        (B.size * (Nat.log 2 (dotInt c xOut - dotInt c x₀).toNat + 1) + 1) := by
    change (alg1Loop B c ((∏ v : V, (B.sets v).card) + 1) x₀).countQueries oracle ≤ _
    rw [hq_eq]
    have h1 : (alg2IterCount oracle' B ((∏ v : V, (B.sets v).card) + 1) x₀ (dotInt c x₀) + 1) *
        (2 * (Fintype.card V) ^ 2 + 2 * Fintype.card V + 1) ≤
        (B.size * (Nat.log 2 (dotInt c xOut - dotInt c x₀).toNat + 1) + 1) *
          (2 * (Fintype.card V) ^ 2 + 2 * Fintype.card V + 1) :=
      Nat.mul_le_mul_right _ (Nat.add_le_add_right hiter_le 1)
    have h2 := hq_loop.trans h1
    rwa [Nat.mul_comm] at h2
  set L := linearBitSize B c
  have hB_le : B.size ≤ L := size_le_linearBitSize B c
  have hV_le : Fintype.card V ≤ L := (card_le_size B).trans hB_le
  have hlog_le : Nat.log 2 (dotInt c xOut - dotInt c x₀).toNat + 1 ≤ L + 2 := by
    have := log_linear_gap_le B c hxOutB hC1.2
    omega
  have hq_poly : (alg1Query B c x₀).countQueries oracle ≤ 8 * (L + 1) ^ 4 := by
    have h1 : 2 * (Fintype.card V) ^ 2 + 2 * Fintype.card V + 1 ≤ 4 * (L + 1) ^ 2 := by
      have hsq : (Fintype.card V) ^ 2 ≤ L ^ 2 := Nat.pow_le_pow_left hV_le 2
      nlinarith
    have h2 : B.size * (Nat.log 2 (dotInt c xOut - dotInt c x₀).toNat + 1) + 1 ≤
        2 * (L + 1) ^ 2 := by
      have hm : B.size * (Nat.log 2 (dotInt c xOut - dotInt c x₀).toNat + 1) ≤ L * (L + 2) :=
        Nat.mul_le_mul hB_le hlog_le
      nlinarith
    have h3 : (2 * (Fintype.card V) ^ 2 + 2 * Fintype.card V + 1) *
        (B.size * (Nat.log 2 (dotInt c xOut - dotInt c x₀).toNat + 1) + 1) ≤
        (4 * (L + 1) ^ 2) * (2 * (L + 1) ^ 2) := Nat.mul_le_mul h1 h2
    have h4 : 4 * (L + 1) ^ 2 * (2 * (L + 1) ^ 2) = 8 * (L + 1) ^ 4 := by ring
    omega
  have htime_ret : (alg1Time oracle B c x₀).ret = xOut :=
    freeM_liftM_timeM_ret oracle (Fintype.card V + 1) (alg1Query B c x₀)
  have htime_eq : (alg1Time oracle B c x₀).time =
      (Fintype.card V + 1) * (alg1Query B c x₀).countQueries oracle :=
    freeM_liftM_timeM_time oracle (Fintype.card V + 1) (alg1Query B c x₀)
  have htime_poly : (alg1Time oracle B c x₀).time ≤ 8 * (L + 1) ^ 5 := by
    rw [htime_eq]
    have h1 : Fintype.card V + 1 ≤ L + 1 := Nat.add_le_add_right hV_le 1
    calc
      (Fintype.card V + 1) * (alg1Query B c x₀).countQueries oracle ≤
          (L + 1) * (8 * (L + 1) ^ 4) := Nat.mul_le_mul h1 hq_poly
      _ = 8 * (L + 1) ^ 5 := by ring
  exact ⟨hxOutJ, hxOutB, hxOutOpt, hq_exact, hq_poly, htime_ret, htime_poly⟩

end LinearAlgorithm

end Papers.arxiv_2209_00779
