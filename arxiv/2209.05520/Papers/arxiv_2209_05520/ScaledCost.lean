module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Grandoni, Claire Mathieu, Hang
   Zhou, "Unsplittable Euclidean Capacitated Vehicle Routing: A $(2+\epsilon)$-Approximation
   Algorithm", arXiv:2209.05520, https://arxiv.org/abs/2209.05520. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05520.RatPolarGrid
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time List Deduplication, Integer-Scaled Euclidean Cost, and Dyadic Annulus Index

Reusable computational primitives supporting the polynomial-time algorithms in Sections 2–5:

- `getD_of_lt`, `getD_of_ge`: totalized list indexing lemmas used throughout all rational
  algorithmic modules.
- `dedupByEq`: order-preserving deduplication via `List.zipIdx` and `List.take`, with
  `mem_dedupByEq`, `nodup_dedupByEq`, and `computableInPolyTime_dedupByEq`.
- `commonDen`, `intScaledDist`, `intTourCost`, `intSolCost`: common-denominator `ℕ`-scaled
  Euclidean distance and CVRP solution cost evaluation with `(1 - 1 / M)` relative accuracy and
  `ComputableInPolyTime` certificates (summing pure binary naturals with zero rational denominator
  blowup).
- `intFloorDivNat`, `intModNat`, `dyadicAnnulus`: exact polynomial-time integer floor division,
  Euclidean remainder, and dyadic annulus index `j : ℤ` satisfying `2^j ≤ √q < 2^(j+1)`.
-/

public section

namespace Papers.arxiv_2209_05520

open Turing.MultiTapeTM

/-! ### Reusable List Helpers -/

theorem getD_of_lt {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

theorem getD_of_ge {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : l.length ≤ i) :
    l.getD i d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi, Option.getD_none]

theorem map_val_finRange (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  refine List.ext_getElem (by simp) fun i hi1 hi2 => by simp

theorem idxOf_getElem_of_nodup {α : Type*} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    (k : ℕ) (hk : k < l.length) : l.idxOf l[k] = k := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    cases k with
    | zero => simp
    | succ k =>
      have hk' : k < as.length := by simpa using hk
      have hne : a ≠ as[k]'hk' := fun h => hnd.1 (h ▸ List.getElem_mem hk')
      have hbeq : (a == as[k]'hk') = false := beq_false_of_ne hne
      simp only [List.getElem_cons_succ, List.idxOf_cons, hbeq, Bool.false_eq_true, ↓reduceIte]
      rw [ih hnd.2 k hk']

theorem list_sum_mul_left_real (c : ℝ) (l : List ℝ) :
    c * l.sum = (l.map fun x => c * x).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.sum_cons, List.map_cons, mul_add, ih]

private theorem mem_zipIdx_iff {α : Type*} {l : List α} {p : α × ℕ} :
    p ∈ l.zipIdx ↔ ∃ h : p.2 < l.length, l[p.2] = p.1 := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, hget⟩
    rw [List.length_zipIdx] at hi
    rw [List.getElem_zipIdx] at hget
    rcases p with ⟨x, k⟩
    simp only [Nat.zero_add, Prod.mk.injEq] at hget
    exact ⟨hget.2 ▸ hi, hget.2 ▸ hget.1⟩
  · rintro ⟨h, hget⟩
    refine ⟨p.2, by simpa using h, ?_⟩
    rw [List.getElem_zipIdx]
    exact Prod.ext hget (Nat.zero_add _)

private theorem nodup_zipIdx_list {α : Type*} (l : List α) : l.zipIdx.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  have hi : i.1 < l.length := by simpa using i.2
  have hj : j.1 < l.length := by simpa using j.2
  simp only [List.getElem_zipIdx, Nat.zero_add, Prod.mk.injEq] at hij
  exact Fin.ext hij.2

/-! ### Order-Preserving Polynomial-Time Deduplication -/

/-- Order-preserving deduplication keeping the first occurrence of each element. -/
@[expose] def dedupByEq {α : Type} [DecidableEq α] (l : List α) : List α :=
  ((l.zipIdx).filter fun p => !((l.take p.2).any fun x => decide (x = p.1))).map Prod.fst

theorem mem_dedupByEq {α : Type} [DecidableEq α] {l : List α} {a : α} :
    a ∈ dedupByEq l ↔ a ∈ l := by
  unfold dedupByEq
  constructor
  · intro ha
    obtain ⟨⟨x, i⟩, hmem, rfl⟩ := List.mem_map.mp ha
    obtain ⟨hi, hget⟩ := mem_zipIdx_iff.mp (List.mem_filter.mp hmem).1
    rw [← hget]
    exact List.getElem_mem hi
  · intro ha
    have hex : ∃ i : ℕ, ∃ h : i < l.length, l[i] = a := by
      obtain ⟨i, hi, hget⟩ := List.getElem_of_mem ha
      exact ⟨i, hi, hget⟩
    classical
    let i0 := Nat.find hex
    obtain ⟨hi0, hget0⟩ := Nat.find_spec hex
    have hmin : ∀ j < i0, ∀ hj : j < l.length, l[j] ≠ a := fun j hj hjl heq =>
      Nat.find_min hex hj ⟨hjl, heq⟩
    refine List.mem_map.mpr ⟨(a, i0), List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
    · exact mem_zipIdx_iff.mpr ⟨hi0, hget0⟩
    · rw [Bool.not_eq_true', List.any_eq_false]
      intro x hx
      rw [decide_eq_true_iff]
      obtain ⟨j, hj, hgetj⟩ := List.getElem_of_mem hx
      rw [List.length_take] at hj
      have hj_lt : j < i0 := lt_of_lt_of_le hj (Nat.min_le_left _ _)
      have hj_len : j < l.length := lt_of_lt_of_le hj (Nat.min_le_right _ _)
      rw [List.getElem_take] at hgetj
      rw [← hgetj]
      exact hmin j hj_lt hj_len

theorem nodup_dedupByEq {α : Type} [DecidableEq α] (l : List α) : (dedupByEq l).Nodup := by
  unfold dedupByEq
  set kept := (l.zipIdx).filter fun p => !((l.take p.2).any fun x => decide (x = p.1))
  have hnd_kept : kept.Nodup := (nodup_zipIdx_list l).filter _
  refine (List.nodup_map_iff_inj_on hnd_kept).mpr ?_
  intro p hp q hq hfst
  rcases p with ⟨x, i⟩
  rcases q with ⟨y, j⟩
  dsimp only at hfst
  subst hfst
  have hpf := List.mem_filter.mp hp
  have hqf := List.mem_filter.mp hq
  obtain ⟨hli, hpi⟩ := mem_zipIdx_iff.mp hpf.1
  obtain ⟨hlj, hqj⟩ := mem_zipIdx_iff.mp hqf.1
  dsimp only at hli hpi hlj hqj
  have hij : i = j := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hnot := hqf.2
      dsimp only at hnot
      rw [Bool.not_eq_true', List.any_eq_false] at hnot
      have hi_take : i < (l.take j).length := by rw [List.length_take]; omega
      have hmem_take : x ∈ l.take j := by
        rw [← hpi, ← List.getElem_take (xs := l) (i := i) (j := j) (h := hi_take)]
        exact List.getElem_mem hi_take
      exact (decide_eq_true_iff.not.mp (hnot x hmem_take)) rfl
    · have hnot := hpf.2
      dsimp only at hnot
      rw [Bool.not_eq_true', List.any_eq_false] at hnot
      have hj_take : j < (l.take i).length := by rw [List.length_take]; omega
      have hmem_take : x ∈ l.take i := by
        rw [← hqj, ← List.getElem_take (xs := l) (i := j) (j := i) (h := hj_take)]
        exact List.getElem_mem hj_take
      exact (decide_eq_true_iff.not.mp (hnot x hmem_take)) rfl
  rw [hij]

theorem computableInPolyTime_dedupByEq {α : Type} [DecidableEq α] (encA : α ↪ List Bool) :
    ComputableInPolyTime (dedupByEq (α := α)) (encList encA) (encList encA) := by
  have hzip : ComputableInPolyTime (fun l : List α => l.zipIdx)
      (encList encA) (encList (encPair encA encUnary)) :=
    ComputableInPolyTime.zipIdx encA
  have htake : ComputableInPolyTime
      (fun p : List α × (α × ℕ) => p.1.take p.2.2)
      (encPair (encList encA) (encPair encA encUnary)) (encList encA) :=
    ComputableInPolyTime.listTakeWithInput
      (ComputableInPolyTime.fst (encList encA) (encPair encA encUnary))
      ((ComputableInPolyTime.snd encA encUnary).comp
        (ComputableInPolyTime.snd (encList encA) (encPair encA encUnary)))
  have htest_eq : ComputableInPolyTime
      (fun q : (List α × (α × ℕ)) × α => decide (q.2 = q.1.2.1))
      (encPair (encPair (encList encA) (encPair encA encUnary)) encA) encBool :=
    ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.snd (encPair (encList encA) (encPair encA encUnary)) encA)
      ((ComputableInPolyTime.fst encA encUnary).comp
        ((ComputableInPolyTime.snd (encList encA) (encPair encA encUnary)).comp
          (ComputableInPolyTime.fst (encPair (encList encA) (encPair encA encUnary)) encA)))
  have hany : ComputableInPolyTime
      (fun p : List α × (α × ℕ) => (p.1.take p.2.2).any fun x => decide (x = p.2.1))
      (encPair (encList encA) (encPair encA encUnary)) encBool :=
    ComputableInPolyTime.anyWithInput htake htest_eq
  have hpred : ComputableInPolyTime
      (fun p : List α × (α × ℕ) => !((p.1.take p.2.2).any fun x => decide (x = p.2.1)))
      (encPair (encList encA) (encPair encA encUnary)) encBool :=
    ComputableInPolyTime.bool_not.comp hany
  have hfilt : ComputableInPolyTime
      (fun l : List α => l.zipIdx.filter fun p => !((l.take p.2).any fun x => decide (x = p.1)))
      (encList encA) (encList (encPair encA encUnary)) :=
    ComputableInPolyTime.filterWithInput hzip hpred
  have hmap : ComputableInPolyTime
      (fun l : List α =>
        (l.zipIdx.filter fun p => !((l.take p.2).any fun x => decide (x = p.1))).map Prod.fst)
      (encList encA) (encList encA) :=
    (ComputableInPolyTime.map (ComputableInPolyTime.fst encA encUnary)).comp hfilt
  exact computableInPolyTime_congr hmap fun _ => rfl

/-! ### Common Denominator and Integer-Scaled Euclidean Cost -/

/-- Common positive denominator `D ≥ 1` divisible by all coordinate denominators of `x`. -/
@[expose] def commonDen (x : RatCVRPInput) : ℕ :=
  (((x.1 :: x.2.map Prod.fst).flatMap fun p => [(p.1.den : ℤ), (p.2.den : ℤ)]).prod).natAbs

theorem commonDen_pos (x : RatCVRPInput) : 0 < commonDen x := by
  unfold commonDen
  have hpos : ∀ l : List ℤ, (∀ z ∈ l, (0 : ℤ) < z) → 0 < l.prod := by
    intro l hl
    induction l with
    | nil => simp
    | cons a as ih =>
      rw [List.prod_cons]
      exact mul_pos (hl a List.mem_cons_self) (ih fun z hz => hl z (List.mem_cons_of_mem _ hz))
  have hall : ∀ z ∈ (x.1 :: x.2.map Prod.fst).flatMap
      (fun p => [(p.1.den : ℤ), (p.2.den : ℤ)]), (0 : ℤ) < z := by
    intro z hz
    obtain ⟨p, _, hzp⟩ := List.mem_flatMap.mp hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hzp
    rcases hzp with rfl | rfl
    · exact Int.natCast_pos.mpr p.1.pos
    · exact Int.natCast_pos.mpr p.2.pos
  have hp := hpos _ hall
  omega

theorem dvd_commonDen_of_mem {x : RatCVRPInput} {p : RatPoint}
    (hp : p ∈ x.1 :: x.2.map Prod.fst) : p.1.den ∣ commonDen x ∧ p.2.den ∣ commonDen x := by
  unfold commonDen
  set L : List ℤ := (x.1 :: x.2.map Prod.fst).flatMap fun q => [(q.1.den : ℤ), (q.2.den : ℤ)]
  have h1 : (p.1.den : ℤ) ∈ L := List.mem_flatMap.mpr ⟨p, hp, by simp⟩
  have h2 : (p.2.den : ℤ) ∈ L := List.mem_flatMap.mpr ⟨p, hp, by simp⟩
  have hdvd : ∀ z ∈ L, z.natAbs ∣ L.prod.natAbs := fun z hz =>
    Int.natAbs_dvd_natAbs.mpr (List.dvd_prod hz)
  exact ⟨by simpa using hdvd _ h1, by simpa using hdvd _ h2⟩

private theorem computableInPolyTime_ptDens :
    ComputableInPolyTime (fun p : RatPoint => [(p.1.den : ℤ), (p.2.den : ℤ)])
      encRatPoint (encList encIntBin) := by
  have hd1 : ComputableInPolyTime (fun p : RatPoint => (p.1.den : ℤ)) encRatPoint encIntBin :=
    ComputableInPolyTime.intBin_natCast.comp
      (ComputableInPolyTime.rat_den.comp (ComputableInPolyTime.fst encRat encRat))
  have hd2 : ComputableInPolyTime (fun p : RatPoint => (p.2.den : ℤ)) encRatPoint encIntBin :=
    ComputableInPolyTime.intBin_natCast.comp
      (ComputableInPolyTime.rat_den.comp (ComputableInPolyTime.snd encRat encRat))
  exact (ComputableInPolyTime.cons encIntBin).comp
    (hd1.prod ((ComputableInPolyTime.cons encIntBin).comp
      (hd2.prod (ComputableInPolyTime.const (encIn := encRatPoint)
        (encOut := encList encIntBin) []))))

theorem computableInPolyTime_commonDen :
    ComputableInPolyTime commonDen encCVRPInput encNat := by
  have hdep := ComputableInPolyTime.fst encRatPoint (encList encTerminal)
  have hterms := ComputableInPolyTime.snd encRatPoint (encList encTerminal)
  have hpts_tail :=
    (ComputableInPolyTime.map (ComputableInPolyTime.fst encRatPoint encRat)).comp hterms
  have hpts := (ComputableInPolyTime.cons encRatPoint).comp (hdep.prod hpts_tail)
  have hmapped := (ComputableInPolyTime.map computableInPolyTime_ptDens).comp hpts
  have hflat := (ComputableInPolyTime.flatten encIntBin).comp hmapped
  have hprod :=
    ComputableInPolyTime.intBin_natAbs.comp (ComputableInPolyTime.intBin_prod.comp hflat)
  exact computableInPolyTime_congr hprod fun x => by
    unfold commonDen; simp only [Function.comp_apply, List.flatten_eq_flatMap, List.flatMap_map]
    rfl

/-- Integer-scaled Euclidean distance `⌊M * D * dist(p, q)⌋` for rational points `p, q` whose
coordinate denominators divide `D`. -/
@[expose] def intScaledDist (M D : ℕ) (p q : RatPoint) : ℕ :=
  let ix : ℤ := ((D / p.1.den : ℕ) : ℤ) * p.1.num
  let iy : ℤ := ((D / p.2.den : ℕ) : ℤ) * p.2.num
  let jx : ℤ := ((D / q.1.den : ℕ) : ℤ) * q.1.num
  let jy : ℤ := ((D / q.2.den : ℕ) : ℤ) * q.2.num
  let dx : ℕ := (ix - jx).natAbs
  let dy : ℕ := (iy - jy).natAbs
  Nat.sqrt (M * M * (dx * dx + dy * dy))

private theorem cast_scaled_coord {D : ℕ} (q : ℚ) (hdvd : q.den ∣ D) :
    ((((D / q.den : ℕ) : ℤ) * q.num : ℤ) : ℝ) = (D : ℝ) * (q : ℝ) := by
  have hq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := Rat.cast_def q
  have hden_ne : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
  have hmul : (D / q.den : ℕ) * q.den = D := Nat.div_mul_cancel hdvd
  have hmulR : ((D / q.den : ℕ) : ℝ) * (q.den : ℝ) = (D : ℝ) := by exact_mod_cast hmul
  rw [Int.cast_mul, Int.cast_natCast, hq]
  field_simp [hden_ne]
  rw [mul_right_comm, hmulR, mul_comm]

theorem intScaledDist_bounds {M D : ℕ} (hM : 2 ≤ M) (hD : 1 ≤ D) {p q : RatPoint}
    (hp1 : p.1.den ∣ D) (hp2 : p.2.den ∣ D) (hq1 : q.1.den ∣ D) (hq2 : q.2.den ∣ D) :
    (1 - 1 / (M : ℝ)) * ((M : ℝ) * (D : ℝ)) * dist (ratPointToPlane p) (ratPointToPlane q) ≤
      (intScaledDist M D p q : ℝ) ∧
    (intScaledDist M D p q : ℝ) ≤
      ((M : ℝ) * (D : ℝ)) * dist (ratPointToPlane p) (ratPointToPlane q) := by
  unfold intScaledDist
  set ix : ℤ := ((D / p.1.den : ℕ) : ℤ) * p.1.num
  set iy : ℤ := ((D / p.2.den : ℕ) : ℤ) * p.2.num
  set jx : ℤ := ((D / q.1.den : ℕ) : ℤ) * q.1.num
  set jy : ℤ := ((D / q.2.den : ℕ) : ℤ) * q.2.num
  set dx : ℕ := (ix - jx).natAbs
  set dy : ℕ := (iy - jy).natAbs
  set Nsq : ℕ := dx * dx + dy * dy
  have hNsq : (Nsq : ℝ) = ((D : ℝ) * dist (ratPointToPlane p) (ratPointToPlane q)) ^ 2 := by
    have hx : ((ix - jx : ℤ) : ℝ) = (D : ℝ) * ((p.1 : ℝ) - (q.1 : ℝ)) := by
      rw [Int.cast_sub, cast_scaled_coord p.1 hp1, cast_scaled_coord q.1 hq1]; ring
    have hy : ((iy - jy : ℤ) : ℝ) = (D : ℝ) * ((p.2 : ℝ) - (q.2 : ℝ)) := by
      rw [Int.cast_sub, cast_scaled_coord p.2 hp2, cast_scaled_coord q.2 hq2]; ring
    have hdx2 : ((dx : ℝ) * (dx : ℝ)) = ((ix - jx : ℤ) : ℝ) ^ 2 := by
      have h1 : (((dx : ℤ) ^ 2 : ℤ) : ℝ) = (((ix - jx) ^ 2 : ℤ) : ℝ) := by
        exact_mod_cast Int.natAbs_sq (ix - jx)
      rw [Int.cast_pow, Int.cast_natCast, Int.cast_pow] at h1
      nlinarith
    have hdy2 : ((dy : ℝ) * (dy : ℝ)) = ((iy - jy : ℤ) : ℝ) ^ 2 := by
      have h1 : (((dy : ℤ) ^ 2 : ℤ) : ℝ) = (((iy - jy) ^ 2 : ℤ) : ℝ) := by
        exact_mod_cast Int.natAbs_sq (iy - jy)
      rw [Int.cast_pow, Int.cast_natCast, Int.cast_pow] at h1
      nlinarith
    have hsq : dist (ratPointToPlane p) (ratPointToPlane q) ^ 2 =
        ((p.1 : ℝ) - (q.1 : ℝ)) ^ 2 + ((p.2 : ℝ) - (q.2 : ℝ)) ^ 2 := by
      rw [dist_ratPointToPlane_sq, ratSqDist_eq]; push_cast; ring
    have hNcast : (Nsq : ℝ) = (dx : ℝ) * (dx : ℝ) + (dy : ℝ) * (dy : ℝ) := by
      dsimp [Nsq]; push_cast; ring
    rw [hNcast, hdx2, hdy2, hx, hy, mul_pow (D : ℝ) (dist _ _), hsq]
    ring
  set k : ℕ := Nat.sqrt (M * M * Nsq)
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
  have hk_sq_le : k * k ≤ M * M * Nsq := Nat.sqrt_le (M * M * Nsq)
  have hle_upper : (k : ℝ) ≤ (M : ℝ) * (D : ℝ) * dist (ratPointToPlane p) (ratPointToPlane q) := by
    have h1 : (k : ℝ) ^ 2 ≤
        ((M : ℝ) * (D : ℝ) * dist (ratPointToPlane p) (ratPointToPlane q)) ^ 2 := by
      have hc : ((k * k : ℕ) : ℝ) ≤ ((M * M * Nsq : ℕ) : ℝ) := by exact_mod_cast hk_sq_le
      push_cast at hc
      rw [hNsq] at hc
      nlinarith
    have hnn : 0 ≤ (M : ℝ) * (D : ℝ) * dist (ratPointToPlane p) (ratPointToPlane q) :=
      mul_nonneg (mul_nonneg hMpos.le hDpos.le) dist_nonneg
    nlinarith [sq_nonneg
      ((k : ℝ) - (M : ℝ) * (D : ℝ) * dist (ratPointToPlane p) (ratPointToPlane q))]
  refine ⟨?_, hle_upper⟩
  by_cases hN0 : Nsq = 0
  · have hzero : dist (ratPointToPlane p) (ratPointToPlane q) = 0 := by
      have hsq0 : ((D : ℝ) * dist (ratPointToPlane p) (ratPointToPlane q)) ^ 2 = 0 := by
        rw [← hNsq, hN0]; simp
      rcases mul_eq_zero.mp (sq_eq_zero_iff.mp hsq0) with hD0 | hd0
      · linarith
      · exact hd0
    rw [hzero, mul_zero]; positivity
  · have hNpos : 1 ≤ Nsq := Nat.pos_of_ne_zero hN0
    have hlt_succ : M * M * Nsq < (k + 1) * (k + 1) := Nat.lt_succ_sqrt (M * M * Nsq)
    have hltR : (M : ℝ) * (D : ℝ) * dist (ratPointToPlane p) (ratPointToPlane q) < (k : ℝ) + 1 := by
      have hc : ((M * M * Nsq : ℕ) : ℝ) < (((k + 1) * (k + 1) : ℕ) : ℝ) := by
        exact_mod_cast hlt_succ
      push_cast at hc
      rw [hNsq] at hc
      have hnn : 0 ≤ (M : ℝ) * (D : ℝ) * dist (ratPointToPlane p) (ratPointToPlane q) :=
        mul_nonneg (mul_nonneg hMpos.le hDpos.le) dist_nonneg
      nlinarith
    have hDdist_ge1 : (1 : ℝ) ≤ (D : ℝ) * dist (ratPointToPlane p) (ratPointToPlane q) := by
      have h1 : (1 : ℝ) ≤ ((D : ℝ) * dist (ratPointToPlane p) (ratPointToPlane q)) ^ 2 := by
        rw [← hNsq]; exact_mod_cast hNpos
      have hnn : 0 ≤ (D : ℝ) * dist (ratPointToPlane p) (ratPointToPlane q) :=
        mul_nonneg hDpos.le dist_nonneg
      nlinarith
    have hMne : (M : ℝ) ≠ 0 := hMpos.ne'
    have hlhs : (1 - 1 / (M : ℝ)) * ((M : ℝ) * (D : ℝ)) *
        dist (ratPointToPlane p) (ratPointToPlane q) =
        (M : ℝ) * (D : ℝ) * dist (ratPointToPlane p) (ratPointToPlane q) -
          (D : ℝ) * dist (ratPointToPlane p) (ratPointToPlane q) := by
      field_simp [hMne]
    linarith

theorem computableInPolyTime_intScaledDist (M : ℕ) :
    ComputableInPolyTime (fun p : (ℕ × RatPoint) × RatPoint => intScaledDist M p.1.1 p.1.2 p.2)
      (encPair (encPair encNat encRatPoint) encRatPoint) encNat := by
  let encIn := encPair (encPair encNat encRatPoint) encRatPoint
  have hD : ComputableInPolyTime (fun p : (ℕ × RatPoint) × RatPoint => p.1.1) encIn encNat :=
    (ComputableInPolyTime.fst encNat encRatPoint).comp
      (ComputableInPolyTime.fst (encPair encNat encRatPoint) encRatPoint)
  have hp : ComputableInPolyTime (fun p : (ℕ × RatPoint) × RatPoint => p.1.2) encIn encRatPoint :=
    (ComputableInPolyTime.snd encNat encRatPoint).comp
      (ComputableInPolyTime.fst (encPair encNat encRatPoint) encRatPoint)
  have hq : ComputableInPolyTime (fun p : (ℕ × RatPoint) × RatPoint => p.2) encIn encRatPoint :=
    ComputableInPolyTime.snd (encPair encNat encRatPoint) encRatPoint
  have hcoord : ∀ (f : ((ℕ × RatPoint) × RatPoint) → ℚ),
      ComputableInPolyTime f encIn encRat →
      ComputableInPolyTime (fun p => ((p.1.1 / (f p).den : ℕ) : ℤ) * (f p).num) encIn encIntBin :=
    fun f hf =>
      ComputableInPolyTime.intBin_mul'
        (ComputableInPolyTime.intBin_natCast.comp
          (ComputableInPolyTime.binary_div' hD (ComputableInPolyTime.rat_den.comp hf)))
        (ComputableInPolyTime.rat_num.comp hf)
  have hix := hcoord (fun p => p.1.2.1) ((ComputableInPolyTime.fst encRat encRat).comp hp)
  have hiy := hcoord (fun p => p.1.2.2) ((ComputableInPolyTime.snd encRat encRat).comp hp)
  have hjx := hcoord (fun p => p.2.1) ((ComputableInPolyTime.fst encRat encRat).comp hq)
  have hjy := hcoord (fun p => p.2.2) ((ComputableInPolyTime.snd encRat encRat).comp hq)
  have hdx : ComputableInPolyTime
      (fun p : (ℕ × RatPoint) × RatPoint =>
        (((p.1.1 / p.1.2.1.den : ℕ) : ℤ) * p.1.2.1.num -
          ((p.1.1 / p.2.1.den : ℕ) : ℤ) * p.2.1.num).natAbs) encIn encNat :=
    ComputableInPolyTime.intBin_natAbs.comp (ComputableInPolyTime.intBin_sub' hix hjx)
  have hdy : ComputableInPolyTime
      (fun p : (ℕ × RatPoint) × RatPoint =>
        (((p.1.1 / p.1.2.2.den : ℕ) : ℤ) * p.1.2.2.num -
          ((p.1.1 / p.2.2.den : ℕ) : ℤ) * p.2.2.num).natAbs) encIn encNat :=
    ComputableInPolyTime.intBin_natAbs.comp (ComputableInPolyTime.intBin_sub' hiy hjy)
  have hsum : ComputableInPolyTime
      (fun p : (ℕ × RatPoint) × RatPoint =>
        M * M *
          ((((p.1.1 / p.1.2.1.den : ℕ) : ℤ) * p.1.2.1.num -
              ((p.1.1 / p.2.1.den : ℕ) : ℤ) * p.2.1.num).natAbs *
            (((p.1.1 / p.1.2.1.den : ℕ) : ℤ) * p.1.2.1.num -
              ((p.1.1 / p.2.1.den : ℕ) : ℤ) * p.2.1.num).natAbs +
          (((p.1.1 / p.1.2.2.den : ℕ) : ℤ) * p.1.2.2.num -
              ((p.1.1 / p.2.2.den : ℕ) : ℤ) * p.2.2.num).natAbs *
            (((p.1.1 / p.1.2.2.den : ℕ) : ℤ) * p.1.2.2.num -
              ((p.1.1 / p.2.2.den : ℕ) : ℤ) * p.2.2.num).natAbs)) encIn encNat :=
    ComputableInPolyTime.binary_mul'
      (ComputableInPolyTime.const (encIn := encIn) (encOut := encNat) (M * M))
      (ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_mul' hdx hdx)
        (ComputableInPolyTime.binary_mul' hdy hdy))
  exact computableInPolyTime_congr (ComputableInPolyTime.binary_sqrt' hsum) fun _ => rfl

/-- Integer-scaled tour cost for a list of rational points starting and ending at `depot`. -/
@[expose] def intTourPointsCost (M D : ℕ) (depot : RatPoint) (pts : List RatPoint) : ℕ :=
  if pts.isEmpty then 0
  else
    intScaledDist M D depot (pts.headD depot) +
      ((pts.zip (pts.tail ++ [depot])).map fun e => intScaledDist M D e.1 e.2).sum

theorem intTourPointsCost_eq (M D : ℕ) (depot : RatPoint) (pts : List RatPoint) :
    intTourPointsCost M D depot pts =
      if pts.isEmpty then 0
      else
        intScaledDist M D depot (pts.headD depot) +
          ((pts.zip (pts.tail ++ [depot])).map fun e => intScaledDist M D e.1 e.2).sum := rfl

/-- Integer-scaled tour cost for a single tour `t` under common denominator `D`. -/
@[expose] def intTourCost (M D : ℕ) (x : RatCVRPInput) (t : List ℕ) : ℕ :=
  intTourPointsCost M D x.1 (t.map fun i => (x.2.getD i (x.1, 0)).1)

/-- Integer-scaled total cost of a CVRP solution `S` under common denominator `D`. -/
@[expose] def intSolCost (M D : ℕ) (x : RatCVRPInput) (S : CVRPSolution) : ℕ :=
  (S.map (intTourCost M D x)).sum

private theorem walkCostPoints_eq_zip_sum (O : RatPoint) (p0 : RatPoint) (ps : List RatPoint) :
    tourCostPoints (ratPointToPlane O) ((p0 :: ps).map ratPointToPlane) =
      dist (ratPointToPlane O) (ratPointToPlane p0) +
        (((p0 :: ps).zip (ps ++ [O])).map
          fun e => dist (ratPointToPlane e.1) (ratPointToPlane e.2)).sum := by
  rw [List.map_cons, tourCostPoints_cons, walkCostPoints_cons]
  congr 1
  induction ps generalizing p0 with
  | nil => simp
  | cons p1 ps ih =>
    simp only [List.map_cons, walkCostPoints_cons, List.cons_append, List.zip_cons_cons,
      List.sum_cons]
    rw [ih p1]

theorem intTourCost_bounds {M : ℕ} (hM : 2 ≤ M) (x : RatCVRPInput) (hx : x.ValidNonneg)
    (t : List ℕ) (ht : ∀ i ∈ t, i < x.2.length) :
    (1 - 1 / (M : ℝ)) * ((M : ℝ) * (commonDen x : ℝ)) * tourCost (x.toInstance hx) t ≤
      (intTourCost M (commonDen x) x t : ℝ) ∧
    (intTourCost M (commonDen x) x t : ℝ) ≤
      ((M : ℝ) * (commonDen x : ℝ)) * tourCost (x.toInstance hx) t := by
  set D := commonDen x
  have hD : 1 ≤ D := commonDen_pos x
  let pts : List RatPoint := t.map fun i => (x.2.getD i (x.1, 0)).1
  have hpts_mem : ∀ p ∈ pts, p ∈ x.1 :: x.2.map Prod.fst := by
    intro p hp
    obtain ⟨i, hi_mem, rfl⟩ := List.mem_map.mp hp
    have hi : i < x.2.length := ht i hi_mem
    rw [getD_of_lt _ _ hi]
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x.2[i], List.getElem_mem hi, rfl⟩)
  have hpts_map : pts.map ratPointToPlane = t.map (x.toInstance hx).posNat := by
    dsimp only [pts]; rw [List.map_map]
    refine List.map_congr_left fun i hi_mem => ?_
    simp only [Function.comp_apply]
    have hi : i < x.2.length := ht i hi_mem
    rw [getD_of_lt _ _ hi, (x.toInstance hx).posNat_of_lt hi]; rfl
  cases hpts_eq : pts with
  | nil =>
    have ht_nil : t = [] := List.map_eq_nil_iff.mp hpts_eq
    subst ht_nil
    simp [intTourCost, intTourPointsCost, tourCost_nil]
  | cons p0 ps =>
    have htour : tourCost (x.toInstance hx) t =
        dist (ratPointToPlane x.1) (ratPointToPlane p0) +
          (((p0 :: ps).zip (ps ++ [x.1])).map
            fun e => dist (ratPointToPlane e.1) (ratPointToPlane e.2)).sum := by
      rw [tourCost_eq, ← hpts_map, hpts_eq]
      exact walkCostPoints_eq_zip_sum x.1 p0 ps
    have hint : (intTourCost M D x t : ℝ) =
        (intScaledDist M D x.1 p0 : ℝ) +
          (((p0 :: ps).zip (ps ++ [x.1])).map
            fun e => (intScaledDist M D e.1 e.2 : ℝ)).sum := by
      unfold intTourCost intTourPointsCost
      change (((if pts.isEmpty then 0 else intScaledDist M D x.1 (pts.headD x.1) +
        ((pts.zip (pts.tail ++ [x.1])).map fun e => intScaledDist M D e.1 e.2).sum) : ℕ) : ℝ) = _
      rw [hpts_eq]
      simp [List.map_map, Function.comp_def]
    have hp0_mem : p0 ∈ x.1 :: x.2.map Prod.fst :=
      hpts_mem p0 (hpts_eq ▸ List.mem_cons_self)
    have hO_dvd := dvd_commonDen_of_mem (x := x) List.mem_cons_self
    have hp0_dvd := dvd_commonDen_of_mem (x := x) hp0_mem
    have hfirst := intScaledDist_bounds hM hD hO_dvd.1 hO_dvd.2 hp0_dvd.1 hp0_dvd.2
    have hedges : ∀ e ∈ (p0 :: ps).zip (ps ++ [x.1]),
        (1 - 1 / (M : ℝ)) * ((M : ℝ) * (D : ℝ)) *
            dist (ratPointToPlane e.1) (ratPointToPlane e.2) ≤
          (intScaledDist M D e.1 e.2 : ℝ) ∧
        (intScaledDist M D e.1 e.2 : ℝ) ≤
          ((M : ℝ) * (D : ℝ)) * dist (ratPointToPlane e.1) (ratPointToPlane e.2) := by
      intro e he
      have h1 : e.1 ∈ p0 :: ps := (List.of_mem_zip he).1
      have h2 : e.2 ∈ ps ++ [x.1] := (List.of_mem_zip he).2
      have h1m : e.1 ∈ x.1 :: x.2.map Prod.fst := hpts_mem e.1 (hpts_eq ▸ h1)
      have h2m : e.2 ∈ x.1 :: x.2.map Prod.fst := by
        rcases List.mem_append.mp h2 with hm | hm
        · exact hpts_mem e.2 (hpts_eq ▸ List.mem_cons_of_mem _ hm)
        · rw [List.mem_singleton.mp hm]; exact List.mem_cons_self
      have hd1 := dvd_commonDen_of_mem h1m
      have hd2 := dvd_commonDen_of_mem h2m
      exact intScaledDist_bounds hM hD hd1.1 hd1.2 hd2.1 hd2.2
    have hsum_lo : (1 - 1 / (M : ℝ)) * ((M : ℝ) * (D : ℝ)) *
        (((p0 :: ps).zip (ps ++ [x.1])).map
          fun e => dist (ratPointToPlane e.1) (ratPointToPlane e.2)).sum ≤
        (((p0 :: ps).zip (ps ++ [x.1])).map
          fun e => (intScaledDist M D e.1 e.2 : ℝ)).sum := by
      rw [list_sum_mul_left_real, List.map_map]
      exact List.sum_le_sum fun e he => (hedges e he).1
    have hsum_hi :
        (((p0 :: ps).zip (ps ++ [x.1])).map
          fun e => (intScaledDist M D e.1 e.2 : ℝ)).sum ≤
        ((M : ℝ) * (D : ℝ)) *
          (((p0 :: ps).zip (ps ++ [x.1])).map
            fun e => dist (ratPointToPlane e.1) (ratPointToPlane e.2)).sum := by
      rw [list_sum_mul_left_real, List.map_map]
      exact List.sum_le_sum fun e he => (hedges e he).2
    rw [htour, hint]
    constructor <;> linarith

theorem intSolCost_bounds {M : ℕ} (hM : 2 ≤ M) (x : RatCVRPInput) (hx : x.ValidNonneg)
    (S : CVRPSolution) (hS : ∀ t ∈ S, ∀ i ∈ t, i < x.2.length) :
    (1 - 1 / (M : ℝ)) * ((M : ℝ) * (commonDen x : ℝ)) * solCost (x.toInstance hx) S ≤
      (intSolCost M (commonDen x) x S : ℝ) ∧
    (intSolCost M (commonDen x) x S : ℝ) ≤
      ((M : ℝ) * (commonDen x : ℝ)) * solCost (x.toInstance hx) S := by
  unfold intSolCost
  rw [solCost_eq, Nat.cast_list_sum, List.map_map]
  constructor
  · rw [list_sum_mul_left_real, List.map_map]
    exact List.sum_le_sum fun t ht => (intTourCost_bounds hM x hx t (hS t ht)).1
  · rw [list_sum_mul_left_real, List.map_map]
    exact List.sum_le_sum fun t ht => (intTourCost_bounds hM x hx t (hS t ht)).2

private theorem computableInPolyTime_intTourPointsCost (M : ℕ) :
    ComputableInPolyTime
      (fun p : (ℕ × RatPoint) × List RatPoint => intTourPointsCost M p.1.1 p.1.2 p.2)
      (encPair (encPair encNat encRatPoint) (encList encRatPoint)) encNat := by
  let encP := encPair encNat encRatPoint
  let encIn := encPair encP (encList encRatPoint)
  have hD := (ComputableInPolyTime.fst encNat encRatPoint).comp
    (ComputableInPolyTime.fst encP (encList encRatPoint))
  have hdep := (ComputableInPolyTime.snd encNat encRatPoint).comp
    (ComputableInPolyTime.fst encP (encList encRatPoint))
  have hpts := ComputableInPolyTime.snd encP (encList encRatPoint)
  have hempty := (ComputableInPolyTime.listIsEmpty' encRatPoint).comp hpts
  have hhead := ComputableInPolyTime.listHeadDWithInput hpts hdep
  have hfirst := (computableInPolyTime_intScaledDist M).comp ((hD.prod hdep).prod hhead)
  have htail_app := (ComputableInPolyTime.listAppend encRatPoint).comp
    (((ComputableInPolyTime.listTail encRatPoint).comp hpts).prod
      ((ComputableInPolyTime.cons encRatPoint).comp
        (hdep.prod (ComputableInPolyTime.const (encIn := encIn)
          (encOut := encList encRatPoint) []))))
  have hzip := (ComputableInPolyTime.zip encRatPoint encRatPoint).comp (hpts.prod htail_app)
  have hedge := (computableInPolyTime_intScaledDist M).comp
    (((ComputableInPolyTime.fst encNat (encPair encRatPoint encRatPoint)).prod
      ((ComputableInPolyTime.fst encRatPoint encRatPoint).comp
        (ComputableInPolyTime.snd encNat (encPair encRatPoint encRatPoint)))).prod
      ((ComputableInPolyTime.snd encRatPoint encRatPoint).comp
        (ComputableInPolyTime.snd encNat (encPair encRatPoint encRatPoint))))
  have hmap_edges := ComputableInPolyTime.mapWith hedge hD hzip
  have hedges_sum := ComputableInPolyTime.binary_sum.comp hmap_edges
  have hbody := hempty.ite (ComputableInPolyTime.const (encIn := encIn) (encOut := encNat) 0)
    (ComputableInPolyTime.binary_add' hfirst hedges_sum)
  exact computableInPolyTime_congr hbody fun _ => rfl

private theorem computableInPolyTime_lookupPt :
    ComputableInPolyTime
      (fun p : RatCVRPInput × ℕ => (p.1.2.getD p.2 (p.1.1, 0)).1)
      (encPair encCVRPInput encNat) encRatPoint := by
  let encQ := encPair encCVRPInput encNat
  have hX : ComputableInPolyTime (fun q : RatCVRPInput × ℕ => q.1) encQ encCVRPInput :=
    ComputableInPolyTime.fst encCVRPInput encNat
  have hdep : ComputableInPolyTime (fun q : RatCVRPInput × ℕ => q.1.1) encQ encRatPoint :=
    (ComputableInPolyTime.fst encRatPoint (encList encTerminal)).comp hX
  have hterms : ComputableInPolyTime (fun q : RatCVRPInput × ℕ => q.1.2)
      encQ (encList encTerminal) :=
    (ComputableInPolyTime.snd encRatPoint (encList encTerminal)).comp hX
  have hidx : ComputableInPolyTime (fun q : RatCVRPInput × ℕ => q.2) encQ encNat :=
    ComputableInPolyTime.snd encCVRPInput encNat
  have hlen : ComputableInPolyTime (fun q : RatCVRPInput × ℕ => q.1.2.length) encQ encUnary :=
    (ComputableInPolyTime.length_list encTerminal).comp hterms
  have hin : ComputableInPolyTime
      (fun q : RatCVRPInput × ℕ => decide (q.2 < q.1.2.length)) encQ encBool :=
    ComputableInPolyTime.binary_lt.comp
      (hidx.prod (ComputableInPolyTime.unary_to_binary.comp hlen))
  have hget : ComputableInPolyTime
      (fun q : RatCVRPInput × ℕ => (q.1.2.getD q.2 ((0, 0), 0)).1) encQ encRatPoint :=
    (ComputableInPolyTime.fst encRatPoint encRat).comp
      (ComputableInPolyTime.listGetD_binary (encA := encTerminal)
        (encL := encList encTerminal) ((0, 0), 0) hterms hidx)
  refine computableInPolyTime_congr (hin.ite hget hdep) fun q => ?_
  by_cases hi : q.2 < q.1.2.length
  · simp [hi]
  · simp [hi]

theorem computableInPolyTime_intSolCost (M : ℕ) :
    ComputableInPolyTime (fun p : RatCVRPInput × CVRPSolution =>
        intSolCost M (commonDen p.1) p.1 p.2)
      (encPair encCVRPInput encCVRPSolution) encNat := by
  let encTourIn := encPair (encPair encCVRPInput encNat) (encList encNat)
  have hX : ComputableInPolyTime (fun p : (RatCVRPInput × ℕ) × List ℕ => p.1.1)
      encTourIn encCVRPInput :=
    (ComputableInPolyTime.fst encCVRPInput encNat).comp
      (ComputableInPolyTime.fst (encPair encCVRPInput encNat) (encList encNat))
  have hD : ComputableInPolyTime (fun p : (RatCVRPInput × ℕ) × List ℕ => p.1.2)
      encTourIn encNat :=
    (ComputableInPolyTime.snd encCVRPInput encNat).comp
      (ComputableInPolyTime.fst (encPair encCVRPInput encNat) (encList encNat))
  have ht : ComputableInPolyTime (fun p : (RatCVRPInput × ℕ) × List ℕ => p.2)
      encTourIn (encList encNat) :=
    ComputableInPolyTime.snd (encPair encCVRPInput encNat) (encList encNat)
  have hdep : ComputableInPolyTime (fun p : (RatCVRPInput × ℕ) × List ℕ => p.1.1.1)
      encTourIn encRatPoint :=
    (ComputableInPolyTime.fst encRatPoint (encList encTerminal)).comp hX
  have hpts : ComputableInPolyTime
      (fun p : (RatCVRPInput × ℕ) × List ℕ => p.2.map fun i => (p.1.1.2.getD i (p.1.1.1, 0)).1)
      encTourIn (encList encRatPoint) :=
    ComputableInPolyTime.mapWith computableInPolyTime_lookupPt hX ht
  have htour : ComputableInPolyTime
      (fun p : (RatCVRPInput × ℕ) × List ℕ => intTourCost M p.1.2 p.1.1 p.2)
      encTourIn encNat :=
    computableInPolyTime_congr
      ((computableInPolyTime_intTourPointsCost M).comp ((hD.prod hdep).prod hpts))
      fun _ => rfl
  let encSolIn := encPair encCVRPInput encCVRPSolution
  have hsol_par : ComputableInPolyTime
      (fun p : RatCVRPInput × CVRPSolution => (p.1, commonDen p.1))
      encSolIn (encPair encCVRPInput encNat) :=
    (ComputableInPolyTime.fst encCVRPInput encCVRPSolution).prod
      (computableInPolyTime_commonDen.comp (ComputableInPolyTime.fst encCVRPInput encCVRPSolution))
  have hsol_list : ComputableInPolyTime
      (fun p : RatCVRPInput × CVRPSolution => p.2)
      encSolIn (encList (encList encNat)) :=
    ComputableInPolyTime.snd encCVRPInput encCVRPSolution
  have hsol_map : ComputableInPolyTime
      (fun p : RatCVRPInput × CVRPSolution => p.2.map (intTourCost M (commonDen p.1) p.1))
      encSolIn (encList encNat) :=
    ComputableInPolyTime.mapWith htour hsol_par hsol_list
  exact computableInPolyTime_congr (ComputableInPolyTime.binary_sum.comp hsol_map) fun _ => rfl

/-! ### Exact Polynomial-Time Integer Floor Division, Remainder, and Dyadic Annulus Index -/

/-- Euclidean floor division `⌊z / M⌋` for integer `z` and positive natural `M` via sign-magnitude
arithmetic (directly compatible with `ComputableInPolyTime`). -/
@[expose] def intFloorDivNat (z : ℤ) (M : ℕ) : ℤ :=
  if z < 0 then -(((z.natAbs + M - 1) / M : ℕ) : ℤ) else ((z.natAbs / M : ℕ) : ℤ)

/-- Euclidean remainder `z mod M ∈ {0, ..., M - 1}` for integer `z` and positive natural `M`. -/
@[expose] def intModNat (z : ℤ) (M : ℕ) : ℕ :=
  if z < 0 then
    if z.natAbs % M = 0 then 0 else M - z.natAbs % M
  else z.natAbs % M

theorem intFloorDivNat_spec (z : ℤ) {M : ℕ} (hM : 0 < M) :
    intFloorDivNat z M * (M : ℤ) + (intModNat z M : ℤ) = z ∧ intModNat z M < M := by
  unfold intFloorDivNat intModNat
  have hdm : z.natAbs % M + M * (z.natAbs / M) = z.natAbs := Nat.mod_add_div z.natAbs M
  have hmod_lt : z.natAbs % M < M := Nat.mod_lt _ hM
  by_cases hneg : z < 0
  · simp only [hneg, ↓reduceIte]
    have hzn : (z.natAbs : ℤ) = -z := by omega
    by_cases hr : z.natAbs % M = 0
    · simp only [hr, ↓reduceIte]
      have hdiv : z.natAbs = M * (z.natAbs / M) := by omega
      have hq : (z.natAbs + M - 1) / M = z.natAbs / M := by
        have h1 : z.natAbs + M - 1 = (M - 1) + M * (z.natAbs / M) := by omega
        rw [h1, Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt (by omega), zero_add]
      rw [hq]
      refine ⟨?_, hM⟩
      have hcast : ((z.natAbs / M : ℕ) : ℤ) * (M : ℤ) = (z.natAbs : ℤ) := by
        have : (z.natAbs / M) * M = z.natAbs := by rw [Nat.mul_comm]; exact hdiv.symm
        exact_mod_cast this
      rw [Int.natCast_zero, add_zero]
      linarith
    · simp only [hr, ↓reduceIte]
      have hq : (z.natAbs + M - 1) / M = z.natAbs / M + 1 := by
        have h1 : z.natAbs + M - 1 = (z.natAbs % M - 1) + M * (z.natAbs / M + 1) := by
          have : M * (z.natAbs / M + 1) = M * (z.natAbs / M) + M := by ring
          omega
        rw [h1, Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt (by omega), zero_add]
      rw [hq]
      refine ⟨?_, by omega⟩
      have hcast : ((z.natAbs % M : ℕ) : ℤ) + (M : ℤ) * ((z.natAbs / M : ℕ) : ℤ) =
          (z.natAbs : ℤ) := by
        exact_mod_cast hdm
      have hsub : ((M - z.natAbs % M : ℕ) : ℤ) = (M : ℤ) - ((z.natAbs % M : ℕ) : ℤ) := by omega
      have hcast_q : ((z.natAbs / M + 1 : ℕ) : ℤ) = ((z.natAbs / M : ℕ) : ℤ) + 1 := by
        exact Nat.cast_succ _
      rw [hcast_q, hsub]
      linarith
  · simp only [hneg, ↓reduceIte]
    refine ⟨?_, hmod_lt⟩
    have hzn : (z.natAbs : ℤ) = z := by omega
    have hcast : ((z.natAbs % M : ℕ) : ℤ) + (M : ℤ) * ((z.natAbs / M : ℕ) : ℤ) =
        (z.natAbs : ℤ) := by
      exact_mod_cast hdm
    linarith

theorem intFloorDivNat_bounds (z : ℤ) {M : ℕ} (hM : 0 < M) :
    intFloorDivNat z M * (M : ℤ) ≤ z ∧ z < (intFloorDivNat z M + 1) * (M : ℤ) := by
  obtain ⟨heq, hlt⟩ := intFloorDivNat_spec z hM
  have : (intFloorDivNat z M + 1) * (M : ℤ) = intFloorDivNat z M * (M : ℤ) + (M : ℤ) := by ring
  omega

theorem computableInPolyTime_intFloorDivNat (M : ℕ) :
    ComputableInPolyTime (fun z : ℤ => intFloorDivNat z M) encIntBin encIntBin := by
  have hneg : ComputableInPolyTime (fun z : ℤ => decide (z < 0)) encIntBin encBool :=
    ComputableInPolyTime.intBin_isNeg
  have habs : ComputableInPolyTime Int.natAbs encIntBin encNat :=
    ComputableInPolyTime.intBin_natAbs
  have hM : ComputableInPolyTime (fun _ : ℤ => M) encIntBin encNat :=
    ComputableInPolyTime.const (encIn := encIntBin) (encOut := encNat) M
  have hM1 : ComputableInPolyTime (fun _ : ℤ => M - 1) encIntBin encNat :=
    ComputableInPolyTime.const (encIn := encIntBin) (encOut := encNat) (M - 1)
  have hmag_neg : ComputableInPolyTime (fun z : ℤ => (z.natAbs + (M - 1)) / M) encIntBin encNat :=
    ComputableInPolyTime.binary_div' (ComputableInPolyTime.binary_add' habs hM1) hM
  have hmag_pos : ComputableInPolyTime (fun z : ℤ => z.natAbs / M) encIntBin encNat :=
    ComputableInPolyTime.binary_div' habs hM
  have hmag : ComputableInPolyTime
      (fun z : ℤ => if decide (z < 0) then (z.natAbs + (M - 1)) / M else z.natAbs / M)
      encIntBin encNat :=
    hneg.ite hmag_neg hmag_pos
  have hres := ComputableInPolyTime.intBin_signMagnitude' hneg hmag
  refine computableInPolyTime_congr hres fun z => ?_
  unfold intFloorDivNat
  by_cases hz : z < 0
  · simp only [hz, decide_true, ↓reduceIte]
    by_cases hM0 : M = 0
    · simp [hM0]
    · have : z.natAbs + M - 1 = z.natAbs + (M - 1) := by omega
      rw [this]
  · simp [hz]

theorem computableInPolyTime_intModNat (M : ℕ) :
    ComputableInPolyTime (fun z : ℤ => intModNat z M) encIntBin encNat := by
  have hneg : ComputableInPolyTime (fun z : ℤ => decide (z < 0)) encIntBin encBool :=
    ComputableInPolyTime.intBin_isNeg
  have habs : ComputableInPolyTime Int.natAbs encIntBin encNat :=
    ComputableInPolyTime.intBin_natAbs
  have hM : ComputableInPolyTime (fun _ : ℤ => M) encIntBin encNat :=
    ComputableInPolyTime.const (encIn := encIntBin) (encOut := encNat) M
  have hrem : ComputableInPolyTime (fun z : ℤ => z.natAbs % M) encIntBin encNat :=
    ComputableInPolyTime.binary_mod' habs hM
  have his0 : ComputableInPolyTime (fun z : ℤ => decide (z.natAbs % M = 0)) encIntBin encBool :=
    ComputableInPolyTime.decide_eq' hrem
      (ComputableInPolyTime.const (encIn := encIntBin) (encOut := encNat) 0)
  have hsub : ComputableInPolyTime (fun z : ℤ => M - z.natAbs % M) encIntBin encNat :=
    ComputableInPolyTime.binary_sub' hM hrem
  have hneg_branch : ComputableInPolyTime
      (fun z : ℤ => if decide (z.natAbs % M = 0) then 0 else M - z.natAbs % M) encIntBin encNat :=
    his0.ite (ComputableInPolyTime.const (encIn := encIntBin) (encOut := encNat) 0) hsub
  exact computableInPolyTime_congr (hneg.ite hneg_branch hrem) fun z => by
    unfold intModNat; split_ifs <;> simp_all

/-- Exact dyadic annulus index `j : ℤ` of a positive rational squared distance `q > 0`:
satisfies `(2 : ℝ) ^ j ≤ Real.sqrt (q : ℝ) < (2 : ℝ) ^ (j + 1)`. -/
@[expose] def dyadicAnnulus (q : ℚ) : ℤ :=
  let a : ℕ := q.num.natAbs
  let b : ℕ := q.den
  let sa : ℕ := a.size - 1
  let sb : ℕ := b.size - 1
  let e0 : ℤ := (sa : ℤ) - (sb : ℤ)
  let e : ℤ :=
    if sb ≤ sa then
      if a < b * 2 ^ (sa - sb) then e0 - 1 else e0
    else
      if a * 2 ^ (sb - sa) < b then e0 - 1 else e0
  intFloorDivNat e 2

theorem dyadicAnnulus_spec {q : ℚ} (hq : 0 < q) :
    (2 : ℝ) ^ (dyadicAnnulus q) ≤ Real.sqrt (q : ℝ) ∧
      Real.sqrt (q : ℝ) < (2 : ℝ) ^ (dyadicAnnulus q + 1) := by
  unfold dyadicAnnulus
  set a : ℕ := q.num.natAbs
  set b : ℕ := q.den
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq
  have ha_pos : 0 < a := by dsimp [a]; omega
  have hb_pos : 0 < b := q.pos
  have hqR : (q : ℝ) = (a : ℝ) / (b : ℝ) := by
    rw [Rat.cast_def]
    have hna : (a : ℤ) = q.num := Int.natAbs_of_nonneg hnum_pos.le
    have : (q.num : ℝ) = (a : ℝ) := by exact_mod_cast hna.symm
    rw [this]
  set sa : ℕ := a.size - 1
  set sb : ℕ := b.size - 1
  have hsa_pos : 0 < a.size := Nat.size_pos.mpr ha_pos
  have hsb_pos : 0 < b.size := Nat.size_pos.mpr hb_pos
  have ha_lo : 2 ^ sa ≤ a := Nat.lt_size.mp (by omega)
  have ha_hi : a < 2 ^ (sa + 1) := by
    have : sa + 1 = a.size := by omega
    rw [this]; exact Nat.lt_size_self a
  have hb_lo : 2 ^ sb ≤ b := Nat.lt_size.mp (by omega)
  have hb_hi : b < 2 ^ (sb + 1) := by
    have : sb + 1 = b.size := by omega
    rw [this]; exact Nat.lt_size_self b
  set e0 : ℤ := (sa : ℤ) - (sb : ℤ)
  set e : ℤ :=
    if sb ≤ sa then
      if a < b * 2 ^ (sa - sb) then e0 - 1 else e0
    else
      if a * 2 ^ (sb - sa) < b then e0 - 1 else e0
  have he_bounds : (2 : ℝ) ^ e ≤ (q : ℝ) ∧ (q : ℝ) < (2 : ℝ) ^ (e + 1) := by
    rw [hqR]
    have hbR : (0 : ℝ) < (b : ℝ) := by positivity
    have ha_loR : (2 : ℝ) ^ sa ≤ (a : ℝ) := by exact_mod_cast ha_lo
    have ha_hiR : (a : ℝ) < (2 : ℝ) ^ (sa + 1) := by exact_mod_cast ha_hi
    have hb_loR : (2 : ℝ) ^ sb ≤ (b : ℝ) := by exact_mod_cast hb_lo
    have hb_hiR : (b : ℝ) < (2 : ℝ) ^ (sb + 1) := by exact_mod_cast hb_hi
    dsimp only [e]
    split_ifs with hle hlt1 hlt2
    · have hsub : (sa : ℤ) - (sb : ℤ) = ((sa - sb : ℕ) : ℤ) := by omega
      have h1 : (a : ℝ) < (b : ℝ) * (2 : ℝ) ^ (sa - sb) := by exact_mod_cast hlt1
      have hpow0 : (2 : ℝ) ^ e0 = (2 : ℝ) ^ (sa - sb) := by
        dsimp [e0]; rw [hsub, zpow_natCast]
      have hpow_m1 : (2 : ℝ) ^ (e0 - 1) = (2 : ℝ) ^ sa / (2 : ℝ) ^ (sb + 1) := by
        dsimp [e0]
        rw [show (sa : ℤ) - (sb : ℤ) - 1 = (sa : ℤ) - ((sb + 1 : ℕ) : ℤ) by omega,
          zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_natCast]
      constructor
      · rw [hpow_m1, div_le_div_iff₀ (by positivity) hbR]
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) sa]
      · rw [sub_add_cancel, hpow0, div_lt_iff₀ hbR]; linarith
    · have hsub : (sa : ℤ) - (sb : ℤ) = ((sa - sb : ℕ) : ℤ) := by omega
      have h1 : (b : ℝ) * (2 : ℝ) ^ (sa - sb) ≤ (a : ℝ) := by
        exact_mod_cast Nat.le_of_not_lt hlt1
      have hpow0 : (2 : ℝ) ^ e0 = (2 : ℝ) ^ (sa - sb) := by
        dsimp [e0]; rw [hsub, zpow_natCast]
      have hpow_p1 : (2 : ℝ) ^ (e0 + 1) = (2 : ℝ) ^ (sa + 1) / (2 : ℝ) ^ sb := by
        dsimp [e0]
        rw [show (sa : ℤ) - (sb : ℤ) + 1 = ((sa + 1 : ℕ) : ℤ) - (sb : ℤ) by omega,
          zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_natCast]
      constructor
      · rw [hpow0, le_div_iff₀ hbR]; linarith
      · rw [hpow_p1, div_lt_div_iff₀ hbR (by positivity)]
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (sa + 1)]
    · have hsub : (sa : ℤ) - (sb : ℤ) = -((sb - sa : ℕ) : ℤ) := by omega
      have h1 : (a : ℝ) * (2 : ℝ) ^ (sb - sa) < (b : ℝ) := by exact_mod_cast hlt2
      have hpow0 : (2 : ℝ) ^ e0 = ((2 : ℝ) ^ (sb - sa))⁻¹ := by
        dsimp [e0]; rw [hsub, zpow_neg, zpow_natCast]
      have hpow_m1 : (2 : ℝ) ^ (e0 - 1) = (2 : ℝ) ^ sa / (2 : ℝ) ^ (sb + 1) := by
        dsimp [e0]
        rw [show (sa : ℤ) - (sb : ℤ) - 1 = (sa : ℤ) - ((sb + 1 : ℕ) : ℤ) by omega,
          zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_natCast]
      constructor
      · rw [hpow_m1, div_le_div_iff₀ (by positivity) hbR]
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) sa]
      · rw [sub_add_cancel, hpow0, ← one_div, div_lt_div_iff₀ hbR (by positivity)]
        linarith
    · have hsub : (sa : ℤ) - (sb : ℤ) = -((sb - sa : ℕ) : ℤ) := by omega
      have h1 : (b : ℝ) ≤ (a : ℝ) * (2 : ℝ) ^ (sb - sa) := by
        exact_mod_cast Nat.le_of_not_lt hlt2
      have hpow0 : (2 : ℝ) ^ e0 = ((2 : ℝ) ^ (sb - sa))⁻¹ := by
        dsimp [e0]; rw [hsub, zpow_neg, zpow_natCast]
      have hpow_p1 : (2 : ℝ) ^ (e0 + 1) = (2 : ℝ) ^ (sa + 1) / (2 : ℝ) ^ sb := by
        dsimp [e0]
        rw [show (sa : ℤ) - (sb : ℤ) + 1 = ((sa + 1 : ℕ) : ℤ) - (sb : ℤ) by omega,
          zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_natCast]
      constructor
      · rw [hpow0, ← one_div, div_le_div_iff₀ (by positivity) hbR]
        linarith
      · rw [hpow_p1, div_lt_div_iff₀ hbR (by positivity)]
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (sa + 1)]
  set j : ℤ := intFloorDivNat e 2
  have hj := intFloorDivNat_bounds e (by norm_num : 0 < 2)
  have h2j_le : 2 * j ≤ e := by omega
  have he_lt : e + 1 ≤ 2 * (j + 1) := by omega
  have hlo_sq : ((2 : ℝ) ^ j) ^ 2 ≤ (q : ℝ) := by
    calc
      ((2 : ℝ) ^ j) ^ 2 = (2 : ℝ) ^ (2 * j) := by
        rw [← zpow_natCast ((2 : ℝ) ^ j) 2, ← zpow_mul]; congr 1; ring
      _ ≤ (2 : ℝ) ^ e := zpow_le_zpow_right₀ (by norm_num) h2j_le
      _ ≤ (q : ℝ) := he_bounds.1
  have hhi_sq : (q : ℝ) < ((2 : ℝ) ^ (j + 1)) ^ 2 := by
    calc
      (q : ℝ) < (2 : ℝ) ^ (e + 1) := he_bounds.2
      _ ≤ (2 : ℝ) ^ (2 * (j + 1)) := zpow_le_zpow_right₀ (by norm_num) he_lt
      _ = ((2 : ℝ) ^ (j + 1)) ^ 2 := by
        rw [← zpow_natCast ((2 : ℝ) ^ (j + 1)) 2, ← zpow_mul]; congr 1; ring
  have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos (by norm_num) j
  have h2jp_pos : (0 : ℝ) < (2 : ℝ) ^ (j + 1) := zpow_pos (by norm_num) (j + 1)
  constructor
  · rw [← Real.sqrt_sq h2j_pos.le]
    exact Real.sqrt_le_sqrt hlo_sq
  · rw [← Real.sqrt_sq h2jp_pos.le]
    exact Real.sqrt_lt_sqrt (by exact_mod_cast hq.le) hhi_sq

theorem computableInPolyTime_dyadicAnnulus :
    ComputableInPolyTime dyadicAnnulus encRat encIntBin := by
  have ha : ComputableInPolyTime (fun q : ℚ => q.num.natAbs) encRat encNat :=
    ComputableInPolyTime.intBin_natAbs.comp ComputableInPolyTime.rat_num
  have hb : ComputableInPolyTime (fun q : ℚ => q.den) encRat encNat :=
    ComputableInPolyTime.rat_den
  have hsa : ComputableInPolyTime (fun q : ℚ => q.num.natAbs.size - 1) encRat encUnary :=
    ComputableInPolyTime.unary_sub' (ComputableInPolyTime.binary_size.comp ha)
      (ComputableInPolyTime.const (encIn := encRat) (encOut := encUnary) 1)
  have hsb : ComputableInPolyTime (fun q : ℚ => q.den.size - 1) encRat encUnary :=
    ComputableInPolyTime.unary_sub' (ComputableInPolyTime.binary_size.comp hb)
      (ComputableInPolyTime.const (encIn := encRat) (encOut := encUnary) 1)
  have he0 : ComputableInPolyTime
      (fun q : ℚ => ((q.num.natAbs.size - 1 : ℕ) : ℤ) - ((q.den.size - 1 : ℕ) : ℤ))
      encRat encIntBin :=
    ComputableInPolyTime.intBin_sub'
      (ComputableInPolyTime.intBin_natCast_unary.comp hsa)
      (ComputableInPolyTime.intBin_natCast_unary.comp hsb)
  have he0m1 : ComputableInPolyTime
      (fun q : ℚ => (((q.num.natAbs.size - 1 : ℕ) : ℤ) - ((q.den.size - 1 : ℕ) : ℤ)) - 1)
      encRat encIntBin :=
    ComputableInPolyTime.intBin_sub' he0
      (ComputableInPolyTime.const (encIn := encRat) (encOut := encIntBin) 1)
  have hle : ComputableInPolyTime
      (fun q : ℚ => decide (q.den.size - 1 ≤ q.num.natAbs.size - 1)) encRat encBool :=
    ComputableInPolyTime.unary_le' hsb hsa
  have hpow1 : ComputableInPolyTime
      (fun q : ℚ => 2 ^ ((q.num.natAbs.size - 1) - (q.den.size - 1))) encRat encNat :=
    ComputableInPolyTime.binary_two_pow.comp (ComputableInPolyTime.unary_sub' hsa hsb)
  have hpow2 : ComputableInPolyTime
      (fun q : ℚ => 2 ^ ((q.den.size - 1) - (q.num.natAbs.size - 1))) encRat encNat :=
    ComputableInPolyTime.binary_two_pow.comp (ComputableInPolyTime.unary_sub' hsb hsa)
  have hlt1 : ComputableInPolyTime
      (fun q : ℚ =>
        decide (q.num.natAbs < q.den * 2 ^ ((q.num.natAbs.size - 1) - (q.den.size - 1))))
      encRat encBool :=
    ComputableInPolyTime.binary_lt.comp (ha.prod (ComputableInPolyTime.binary_mul' hb hpow1))
  have hlt2 : ComputableInPolyTime
      (fun q : ℚ =>
        decide (q.num.natAbs * 2 ^ ((q.den.size - 1) - (q.num.natAbs.size - 1)) < q.den))
      encRat encBool :=
    ComputableInPolyTime.binary_lt.comp ((ComputableInPolyTime.binary_mul' ha hpow2).prod hb)
  have he : ComputableInPolyTime
      (fun q : ℚ =>
        if decide (q.den.size - 1 ≤ q.num.natAbs.size - 1) then
          if decide (q.num.natAbs < q.den * 2 ^ ((q.num.natAbs.size - 1) - (q.den.size - 1)))
          then (((q.num.natAbs.size - 1 : ℕ) : ℤ) - ((q.den.size - 1 : ℕ) : ℤ)) - 1
          else ((q.num.natAbs.size - 1 : ℕ) : ℤ) - ((q.den.size - 1 : ℕ) : ℤ)
        else
          if decide (q.num.natAbs * 2 ^ ((q.den.size - 1) - (q.num.natAbs.size - 1)) < q.den)
          then (((q.num.natAbs.size - 1 : ℕ) : ℤ) - ((q.den.size - 1 : ℕ) : ℤ)) - 1
          else ((q.num.natAbs.size - 1 : ℕ) : ℤ) - ((q.den.size - 1 : ℕ) : ℤ))
      encRat encIntBin :=
    hle.ite (hlt1.ite he0m1 he0) (hlt2.ite he0m1 he0)
  exact computableInPolyTime_congr ((computableInPolyTime_intFloorDivNat 2).comp he) fun q => by
    unfold dyadicAnnulus; simp

end Papers.arxiv_2209_05520
