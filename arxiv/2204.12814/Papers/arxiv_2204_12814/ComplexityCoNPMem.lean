module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurent Doyen, Marie van den Bogaard,
   "Bounds for Synchronizing Markov Decision Processes", arXiv:2204.12814,
   https://arxiv.org/abs/2204.12814. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_12814.ComplexityMEC
public import CslibFrontier.Computability.Complexity.Reduction

import CslibFrontier.Computability.Complexity.Classes.NP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Foundations.Data.BitString.List.Binary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# coNP Membership of Always and Strongly Synchronizing MDPs

This module proves that `PosAlwaysSync`, `PosStronglySync`, `BoundStronglySync`, and
`BoundAlwaysSync` belong to `coNP encMDP` via polynomial-time binary repeated squaring of the
uniform adjacency matrix and the `2 ^ n` eventual-periodicity bound.

## Main results

* `posAlwaysSync_mem_coNP`, `posStronglySync_mem_coNP`, `boundStronglySync_mem_coNP`,
  `boundAlwaysSync_mem_coNP`: membership in `coNP encMDP`.
-/

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM

public section

namespace Papers.arxiv_2204_12814

section CoNPMembership

private theorem getD_flatMap_range_map {n : ℕ} (f : ℕ → ℕ → Bool) {u v : ℕ}
    (hu : u < n) (hv : v < n) :
    ((List.range n).flatMap fun x => (List.range n).map (f x)).getD (u * n + v) false = f u v := by
  let rowFn (x : ℕ) : List Bool := (List.range n).map (f x)
  have hult : u < (List.range n).length := by simp [hu]
  have hsp : List.range n = (List.range n).take u ++ u :: (List.range n).drop (u + 1) := by
    conv_lhs => rw [← List.take_append_drop u (List.range n)]
    rw [List.drop_eq_getElem_cons hult]; simp
  have htl : (((List.range n).take u).flatMap rowFn).length = u * n := by
    rw [List.length_flatMap]
    have hm : (((List.range n).take u).map fun x => (rowFn x).length) = List.replicate u n :=
      List.ext_getElem (by simp [hu.le]) fun _ _ _ => by simp [rowFn]
    rw [hm, List.sum_replicate, smul_eq_mul]
  change ((List.range n).flatMap rowFn).getD (u * n + v) false = f u v
  rw [hsp, List.flatMap_append, List.flatMap_cons, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega), htl, Nat.add_sub_cancel_left,
    List.getElem?_append_left (by simp [rowFn, hv])]
  simp [rowFn, hv]

private theorem length_flatMap_range_map (n : ℕ) (f : ℕ → ℕ → Bool) :
    ((List.range n).flatMap fun x => (List.range n).map (f x)).length = n * n := by
  simp [List.length_flatMap, List.map_const']

/-- Identity Boolean matrix of size `n × n`. -/
private def boolMatId (n : ℕ) : List Bool :=
  (List.range n).flatMap fun u => (List.range n).map fun v => decide (u = v)

/-- Boolean matrix multiplication `A · B` of size `n × n`. -/
private def boolMatMul (n : ℕ) (A B : List Bool) : List Bool :=
  (List.range n).flatMap fun u =>
    (List.range n).map fun v =>
      (List.range n).any fun w => A.getD (u * n + w) false && B.getD (w * n + v) false

/-- Boolean matrix squaring `M ↦ M · M`. -/
private def boolMatSq (n : ℕ) (M : List Bool) : List Bool :=
  boolMatMul n M M

/-- Repeated squaring computing `A ^ (2 ^ k)`. -/
private def boolMatPow2Pow (n : ℕ) (A : List Bool) (k : ℕ) : List Bool :=
  (boolMatSq n)^[k] A

/-- Binary exponentiation computing `A ^ (Cslib.BitString.binaryValue w)`. -/
private def boolMatPowBits (n : ℕ) (A w : List Bool) : List Bool :=
  w.foldl (fun M b =>
    let M2 := boolMatMul n M M
    if b then boolMatMul n M2 A else M2) (boolMatId n)

private theorem boolMatPowBits_snoc (n : ℕ) (A w : List Bool) (b : Bool) :
    boolMatPowBits n A (w ++ [b]) =
      let M2 := boolMatMul n (boolMatPowBits n A w) (boolMatPowBits n A w)
      if b then boolMatMul n M2 A else M2 := by
  simp [boolMatPowBits]

private theorem length_boolMatId (n : ℕ) : (boolMatId n).length = n * n :=
  length_flatMap_range_map n _

private theorem length_boolMatMul (n : ℕ) (A B : List Bool) :
    (boolMatMul n A B).length = n * n :=
  length_flatMap_range_map n _

private theorem length_boolMatPowBits (n : ℕ) (A w : List Bool) :
    (boolMatPowBits n A w).length = n * n := by
  induction w using List.reverseRecOn with
  | nil => exact length_boolMatId n
  | append_singleton w b _ =>
    rw [boolMatPowBits_snoc]
    split_ifs <;> exact length_boolMatMul n _ _

private theorem boolMatMul_getD_iff {n : ℕ} (A B : List Bool) (u v : Fin n) :
    (boolMatMul n A B).getD (u.1 * n + v.1) false = true ↔
      ∃ w : Fin n, A.getD (u.1 * n + w.1) false = true ∧ B.getD (w.1 * n + v.1) false = true := by
  rw [boolMatMul, getD_flatMap_range_map _ u.isLt v.isLt]
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true]
  exact ⟨fun ⟨w, hw, h1, h2⟩ => ⟨⟨w, hw⟩, h1, h2⟩, fun ⟨w, h1, h2⟩ => ⟨w.1, w.isLt, h1, h2⟩⟩

private theorem boolMatPow2Pow_getD_iff {n : ℕ} (A : List Bool) (k : ℕ) (u v : Fin n) :
    (boolMatPow2Pow n A k).getD (u.1 * n + v.1) false = true ↔
      WalkRel (fun x y : Fin n => A.getD (x.1 * n + y.1) false = true) (2 ^ k) u v := by
  induction k generalizing u v with
  | zero =>
    simp only [boolMatPow2Pow, Function.iterate_zero, id_eq, pow_zero, walkRel_one_iff]
  | succ k ih =>
    rw [boolMatPow2Pow, Function.iterate_succ_apply', boolMatSq, boolMatMul_getD_iff]
    rw [pow_succ, Nat.mul_two, walkRel_add_iff]
    exact exists_congr fun w => and_congr (ih u w) (ih w v)

private theorem boolMatPowBits_getD_iff {n : ℕ} (A w : List Bool) (u v : Fin n) :
    (boolMatPowBits n A w).getD (u.1 * n + v.1) false = true ↔
      WalkRel (fun x y : Fin n => A.getD (x.1 * n + y.1) false = true)
        (Cslib.BitString.binaryValue w) u v := by
  induction w using List.reverseRecOn generalizing u v with
  | nil =>
    simp only [boolMatPowBits, List.foldl_nil, boolMatId,
      getD_flatMap_range_map _ u.isLt v.isLt, decide_eq_true_eq, Cslib.BitString.binaryValue,
      walkRel_zero, Fin.ext_iff]
  | append_singleton w b ih =>
    rw [boolMatPowBits_snoc, Cslib.BitString.binaryValue_snoc]
    have hsq : ∀ x y : Fin n,
        (boolMatMul n (boolMatPowBits n A w) (boolMatPowBits n A w)).getD (x.1 * n + y.1) false =
          true ↔
        WalkRel (fun p q : Fin n => A.getD (p.1 * n + q.1) false = true)
          (2 * Cslib.BitString.binaryValue w) x y := fun x y => by
      rw [boolMatMul_getD_iff, Nat.two_mul, walkRel_add_iff]
      exact exists_congr fun z => and_congr (ih x z) (ih z y)
    cases b with
    | false =>
      simpa only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Nat.add_zero] using hsq u v
    | true =>
      simp only [↓reduceIte, Bool.toNat_true]
      rw [boolMatMul_getD_iff, walkRel_succ]
      exact exists_congr fun z => and_congr (hsq u z) Iff.rfl

@[fun_prop]
private theorem computableInPolyTime_boolMatId :
    ComputableInPolyTime boolMatId encUnary encBits := by
  refine ComputableInPolyTime.flatMapToBitsWithInput (by fun_prop)
    (ComputableInPolyTime.mapToBitsWithInput (by fun_prop) (by fun_prop))

@[fun_prop]
private theorem computableInPolyTime_boolMatMul :
    ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => boolMatMul p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encBits) encBits) encBits := by
  refine ComputableInPolyTime.flatMapToBitsWithInput (by fun_prop)
    (ComputableInPolyTime.mapToBitsWithInput (by fun_prop) (by fun_prop))

@[fun_prop]
private theorem computableInPolyTime_boolMatMul' {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {A B : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hA : ComputableInPolyTime A enc encBits)
    (hB : ComputableInPolyTime B enc encBits) :
    ComputableInPolyTime (fun x => boolMatMul (n x) (A x) (B x)) enc encBits :=
  computableInPolyTime_boolMatMul.comp ((hn.prod hA).prod hB)

@[fun_prop]
private theorem computableInPolyTime_boolMatPow2Pow :
    ComputableInPolyTime (fun p : (ℕ × List Bool) × ℕ => boolMatPow2Pow p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encBits) encUnary) encBits := by
  have hstep : ComputableInPolyTime (fun p : ℕ × List Bool => boolMatSq p.1 p.2)
      (encPair encUnary encBits) encBits := by
    change ComputableInPolyTime (fun p : ℕ × List Bool => boolMatMul p.1 p.2 p.2) _ _
    fun_prop
  have hB : PolyBounded (fun p : (ℕ × List Bool) × ℕ =>
      (encPair (encPair encUnary encBits) encUnary p).length)
      (fun p => p.1.2.length + p.1.1 * p.1.1) := by
    refine PolyBounded.of_forall_le 1 2 fun p => ?_
    have h1 : p.1.1 ≤ (encPair (encPair encUnary encBits) encUnary p).length := by
      simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
    have h2 : p.1.2.length ≤ (encPair (encPair encUnary encBits) encUnary p).length := by
      simp only [length_encPair, encBits_apply]; omega
    have h3 : p.1.1 * p.1.1 ≤ ((encPair (encPair encUnary encBits) encUnary p).length) ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul h1 h1
    nlinarith
  refine ComputableInPolyTime.iterateWith (par := fun p : (ℕ × List Bool) × ℕ => p.1.1)
    (count := fun p => p.2) (init := fun p => p.1.2) (step := boolMatSq)
    (by fun_prop) (by fun_prop) (by fun_prop) hstep hB fun p i _ => ?_
  cases i with
  | zero => simp only [Function.iterate_zero, id_eq, encBits_apply]; omega
  | succ i =>
    rw [Function.iterate_succ_apply', encBits_apply, boolMatSq, length_boolMatMul]; omega

@[fun_prop]
private theorem computableInPolyTime_boolMatPow2Pow' {α : Type} {enc : α ↪ List Bool}
    {n k : α → ℕ} {A : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hA : ComputableInPolyTime A enc encBits)
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun x => boolMatPow2Pow (n x) (A x) (k x)) enc encBits :=
  computableInPolyTime_boolMatPow2Pow.comp ((hn.prod hA).prod hk)

@[fun_prop]
private theorem computableInPolyTime_boolMatPowBits :
    ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => boolMatPowBits p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encBits) encBits) encBits := by
  have hstep : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List Bool) × Bool =>
        let M2 := boolMatMul p.1.1.1 p.1.2 p.1.2
        if p.2 then boolMatMul p.1.1.1 M2 p.1.1.2 else M2)
      (encPair (encPair (encPair encUnary encBits) encBits) encBool) encBits := by
    have hM2 : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × List Bool) × Bool => boolMatMul p.1.1.1 p.1.2 p.1.2)
        (encPair (encPair (encPair encUnary encBits) encBits) encBool) encBits := by fun_prop
    have hM2A : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × List Bool) × Bool =>
          boolMatMul p.1.1.1 (boolMatMul p.1.1.1 p.1.2 p.1.2) p.1.1.2)
        (encPair (encPair (encPair encUnary encBits) encBits) encBool) encBits := by fun_prop
    exact (ComputableInPolyTime.snd _ _).ite' hM2A hM2
  have hB : PolyBounded (fun p : (ℕ × List Bool) × List Bool =>
      (encPair (encPair encUnary encBits) encBits p).length)
      (fun p => p.1.1 * p.1.1) := by
    refine PolyBounded.of_forall_le 1 2 fun p => ?_
    have h1 : p.1.1 ≤ (encPair (encPair encUnary encBits) encBits p).length + 1 := by
      simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
    rw [one_mul, sq]; exact Nat.mul_le_mul h1 h1
  refine ComputableInPolyTime.foldlWith (encA := encBool) (encL := encBits)
    (encP := encPair encUnary encBits) (encB := encBits)
    (par := fun p : (ℕ × List Bool) × List Bool => p.1)
    (list := fun p => p.2) (init := fun p => boolMatId p.1.1)
    (step := fun par M b => let M2 := boolMatMul par.1 M M; if b then boolMatMul par.1 M2 par.2
      else M2)
    (by fun_prop) (by fun_prop) (by fun_prop) hstep hB fun p i _ => ?_
  change (boolMatPowBits p.1.1 p.1.2 (p.2.take i)).length ≤ p.1.1 * p.1.1
  exact (length_boolMatPowBits p.1.1 p.1.2 (p.2.take i)).le

@[fun_prop]
private theorem computableInPolyTime_boolMatPowBits' {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {A w : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hA : ComputableInPolyTime A enc encBits)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun x => boolMatPowBits (n x) (A x) (w x)) enc encBits :=
  computableInPolyTime_boolMatPowBits.comp ((hn.prod hA).prod hw)

/-- Flat `n × n` Boolean adjacency matrix of `I.toMDP.uniformEdge`. -/
private def uniformAdjMat (I : MDPInstance) : List Bool :=
  (List.range I.n).flatMap fun u =>
    (List.range I.n).map fun v =>
      (List.range I.m).any fun a =>
        (List.range I.bitWidth).any fun k =>
          I.transWord.getD (((u * I.m + a) * I.n + v) * I.bitWidth + k) false

private theorem uniformAdjMat_getD_iff (I : MDPInstance) (u v : Fin I.n) :
    (uniformAdjMat I).getD (u.1 * I.n + v.1) false = true ↔ I.toMDP.uniformEdge u v := by
  rw [uniformAdjMat, getD_flatMap_range_map _ u.isLt v.isLt, I.toMDP.uniformEdge_iff]
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨a, ha, k, hk, hbit⟩
    refine ⟨⟨a, ha⟩, (I.mem_delta_support_iff u ⟨a, ha⟩ v).mpr ⟨⟨k, hk⟩, ?_⟩⟩
    rwa [← I.getD_transWord u ⟨a, ha⟩ v ⟨k, hk⟩]
  · rintro ⟨a, hmem⟩
    obtain ⟨k, hbit⟩ := (I.mem_delta_support_iff u a v).mp hmem
    refine ⟨a.1, a.isLt, k.1, k.isLt, ?_⟩
    rwa [I.getD_transWord u a v k]

@[fun_prop]
private theorem computableInPolyTime_uniformAdjMat :
    ComputableInPolyTime uniformAdjMat encMDP encBits := by
  refine ComputableInPolyTime.flatMapToBitsWithInput (by fun_prop)
    (ComputableInPolyTime.mapToBitsWithInput (by fun_prop) (by fun_prop))

private theorem MDPInstance.n_le_length_encode (I : MDPInstance) : I.n ≤ (encMDP I).length := by
  rw [encMDP_apply, I.length_encode]; omega

private theorem support_dist_uniform_shift_period (I : MDPInstance) [Nonempty (Fin I.m)] {k₀ p : ℕ}
    (hper : ∀ i ≥ k₀,
      (I.toMDP.dist I.initDist Strategy.uniform (i + p)).support =
        (I.toMDP.dist I.initDist Strategy.uniform i).support)
    {i : ℕ} (hi : k₀ ≤ i) (m : ℕ) :
    (I.toMDP.dist I.initDist Strategy.uniform (i + m * p)).support =
      (I.toMDP.dist I.initDist Strategy.uniform i).support := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show i + (m + 1) * p = (i + m * p) + p by ring, hper _ (by omega), ih]

private theorem not_mem_posAlwaysSync_iff_exists_lt (I : MDPInstance) :
    I ∉ PosAlwaysSync ↔
      ∃ r < 2 ^ I.n, ∀ q₀ ∈ I.initDist.support, ∀ q ∈ I.targetSet,
        ¬ WalkRel I.toMDP.uniformEdge r q₀ q := by
  let _ : Nonempty (Fin I.m) := I.nonemptyAction
  rw [mem_posAlwaysSync_iff]
  push Not
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨k₀, p, hkp, hp1, hper⟩ := I.toMDP.dist_uniform_support_eventually_periodic I.initDist
    rw [Fintype.card_fin] at hkp
    by_cases hlt : j < 2 ^ I.n
    · exact ⟨j, hlt, hj⟩
    · let r := k₀ + (j - k₀) % p
      have hrlt : r < 2 ^ I.n := by
        have := Nat.mod_lt (j - k₀) hp1; dsimp [r]; omega
      have hj_eq : r + ((j - k₀) / p) * p = j := by
        have hdiv := Nat.div_add_mod (j - k₀) p
        dsimp [r]; rw [Nat.mul_comm]; omega
      have hsupp := support_dist_uniform_shift_period I hper (Nat.le_add_right k₀ ((j - k₀) % p))
        ((j - k₀) / p)
      rw [hj_eq] at hsupp
      refine ⟨r, hrlt, fun q₀ hq₀ q hqT hwalk => ?_⟩
      have hmem : q ∈ (I.toMDP.dist I.initDist Strategy.uniform j).support := by
        rw [hsupp]
        exact (I.toMDP.mem_dist_uniform_support_iff_walk I.initDist r q).mpr ⟨q₀, hq₀, hwalk⟩
      obtain ⟨q₀', hq₀', hwalk'⟩ :=
        (I.toMDP.mem_dist_uniform_support_iff_walk I.initDist j q).mp hmem
      exact hj q₀' hq₀' q hqT hwalk'
  · rintro ⟨r, _, hr⟩; exact ⟨r, hr⟩

private theorem not_mem_posStronglySync_iff_exists_lt (I : MDPInstance) :
    I ∉ PosStronglySync ↔
      ∃ r < 2 ^ I.n, ∀ q₀ ∈ I.initDist.support, ∀ q ∈ I.targetSet,
        ¬ WalkRel I.toMDP.uniformEdge (2 ^ I.n + r) q₀ q := by
  let _ : Nonempty (Fin I.m) := I.nonemptyAction
  rw [mem_posStronglySync_iff]
  push Not
  constructor
  · rintro ⟨j, hjge, hj⟩
    obtain ⟨k₀, p, hkp, hp1, hper⟩ := I.toMDP.dist_uniform_support_eventually_periodic I.initDist
    rw [Fintype.card_fin] at hkp
    let r := (j - 2 ^ I.n) % p
    have hrlt : r < 2 ^ I.n := lt_of_lt_of_le (Nat.mod_lt _ hp1) (by omega)
    have hj_eq : (2 ^ I.n + r) + ((j - 2 ^ I.n) / p) * p = j := by
      have hdiv := Nat.div_add_mod (j - 2 ^ I.n) p
      dsimp [r]; rw [Nat.mul_comm]; omega
    have hsupp := support_dist_uniform_shift_period I hper (by omega : k₀ ≤ 2 ^ I.n + r)
      ((j - 2 ^ I.n) / p)
    rw [hj_eq] at hsupp
    refine ⟨r, hrlt, fun q₀ hq₀ q hqT hwalk => ?_⟩
    have hmem : q ∈ (I.toMDP.dist I.initDist Strategy.uniform j).support := by
      rw [hsupp]
      exact (I.toMDP.mem_dist_uniform_support_iff_walk I.initDist _ q).mpr ⟨q₀, hq₀, hwalk⟩
    obtain ⟨q₀', hq₀', hwalk'⟩ :=
      (I.toMDP.mem_dist_uniform_support_iff_walk I.initDist j q).mp hmem
    exact hj q₀' hq₀' q hqT hwalk'
  · rintro ⟨r, _, hr⟩; exact ⟨2 ^ I.n + r, Nat.le_add_right _ _, hr⟩

private theorem not_mem_boundStronglySync_iff_exists_lt (I : MDPInstance) :
    I ∉ BoundStronglySync ↔
      ∃ r < 2 ^ I.n, ∀ q₀ ∈ I.initDist.support, ∀ q ∈ I.toMDP.endComponentUnion ∩ I.targetSet,
        ¬ WalkRel I.toMDP.uniformEdge (2 ^ I.n + r) q₀ q := by
  let _ : Nonempty (Fin I.m) := I.nonemptyAction
  rw [mem_boundStronglySync_iff]
  push Not
  constructor
  · rintro ⟨j, hjge, hj⟩
    obtain ⟨k₀, p, hkp, hp1, hper⟩ := I.toMDP.dist_uniform_support_eventually_periodic I.initDist
    rw [Fintype.card_fin] at hkp
    let r := (j - 2 ^ I.n) % p
    have hrlt : r < 2 ^ I.n := lt_of_lt_of_le (Nat.mod_lt _ hp1) (by omega)
    have hj_eq : (2 ^ I.n + r) + ((j - 2 ^ I.n) / p) * p = j := by
      have hdiv := Nat.div_add_mod (j - 2 ^ I.n) p
      dsimp [r]; rw [Nat.mul_comm]; omega
    have hsupp := support_dist_uniform_shift_period I hper (by omega : k₀ ≤ 2 ^ I.n + r)
      ((j - 2 ^ I.n) / p)
    rw [hj_eq] at hsupp
    refine ⟨r, hrlt, fun q₀ hq₀ q hqET hwalk => ?_⟩
    have hmem : q ∈ (I.toMDP.dist I.initDist Strategy.uniform j).support := by
      rw [hsupp]
      exact (I.toMDP.mem_dist_uniform_support_iff_walk I.initDist _ q).mpr ⟨q₀, hq₀, hwalk⟩
    obtain ⟨q₀', hq₀', hwalk'⟩ :=
      (I.toMDP.mem_dist_uniform_support_iff_walk I.initDist j q).mp hmem
    exact hj q₀' hq₀' q hqET hwalk'
  · rintro ⟨r, _, hr⟩; exact ⟨2 ^ I.n + r, Nat.le_add_right _ _, hr⟩

/-- Tests whether a matrix `M` avoids all `(q₀, q)` pairs with `q₀ ∈ init` and `mask[q] = true`. -/
private def matAvoidsMask (I : MDPInstance) (mask M : List Bool) : Bool :=
  !((List.range I.n).any fun q₀ =>
    ((List.range I.bitWidth).any fun k => I.initWord.getD (q₀ * I.bitWidth + k) false) &&
    (List.range I.n).any fun q => mask.getD q false && M.getD (q₀ * I.n + q) false)

private theorem matAvoidsMask_eq_true_iff (I : MDPInstance) (mask M : List Bool) :
    matAvoidsMask I mask M = true ↔
      ∀ q₀ ∈ I.initDist.support, ∀ q : Fin I.n, mask.getD q.1 false = true →
        M.getD (q₀.1 * I.n + q.1) false ≠ true := by
  have hinit : ∀ q₀ : Fin I.n,
      (∃ k < I.bitWidth, I.initWord.getD (q₀.1 * I.bitWidth + k) false = true) ↔
        q₀ ∈ I.initDist.support := fun q₀ => by
    rw [I.mem_initDist_support_iff]
    constructor
    · rintro ⟨k, hk, hbit⟩
      refine ⟨⟨k, hk⟩, ?_⟩
      rwa [← I.getD_initWord q₀ ⟨k, hk⟩]
    · rintro ⟨k, hbit⟩
      refine ⟨k.1, k.isLt, ?_⟩
      rwa [I.getD_initWord q₀ k]
  simp only [matAvoidsMask, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.any_eq_true,
    List.mem_range, Bool.and_eq_true, not_exists, not_and]
  constructor
  · intro h q₀ hq₀ q hmq hM
    exact h q₀.1 q₀.isLt ((hinit q₀).mpr hq₀) q.1 q.isLt hmq hM
  · intro h q₀ hq₀lt hi q hqlt hmq hM
    exact h ⟨q₀, hq₀lt⟩ ((hinit ⟨q₀, hq₀lt⟩).mp hi) ⟨q, hqlt⟩ hmq hM

@[fun_prop]
private theorem computableInPolyTime_matAvoidsMask :
    ComputableInPolyTime (fun p : (MDPInstance × List Bool) × List Bool =>
      matAvoidsMask p.1.1 p.1.2 p.2)
      (encPair (encPair encMDP encBits) encBits) encBool := by
  unfold matAvoidsMask
  fun_prop

@[fun_prop]
private theorem computableInPolyTime_matAvoidsMask' {α : Type} {enc : α ↪ List Bool}
    {I : α → MDPInstance} {mask M : α → List Bool}
    (hI : ComputableInPolyTime I enc encMDP)
    (hmask : ComputableInPolyTime mask enc encBits)
    (hM : ComputableInPolyTime M enc encBits) :
    ComputableInPolyTime (fun x => matAvoidsMask (I x) (mask x) (M x)) enc encBool :=
  computableInPolyTime_matAvoidsMask.comp ((hI.prod hmask).prod hM)

private theorem walkRel_uniformAdjMat_iff (I : MDPInstance) (k : ℕ) (u v : Fin I.n) :
    WalkRel (fun x y : Fin I.n => (uniformAdjMat I).getD (x.1 * I.n + y.1) false = true) k u v ↔
      WalkRel I.toMDP.uniformEdge k u v := by
  induction k generalizing v with
  | zero => simp only [walkRel_zero]
  | succ k ih =>
    simp only [walkRel_succ]
    exact exists_congr fun w => and_congr (ih w) (uniformAdjMat_getD_iff I w v)

/-- `NP` verifier for `PosAlwaysSyncᶜ`. -/
private def posAlwaysComplVerifier (p : MDPInstance × List Bool) : Bool :=
  let I := p.1
  let A := uniformAdjMat I
  let M := boolMatPowBits I.n A (p.2.take I.n)
  matAvoidsMask I I.targetWord M

/-- `NP` verifier for `PosStronglySyncᶜ`. -/
private def posStronglyComplVerifier (p : MDPInstance × List Bool) : Bool :=
  let I := p.1
  let A := uniformAdjMat I
  let M := boolMatMul I.n (boolMatPow2Pow I.n A I.n) (boolMatPowBits I.n A (p.2.take I.n))
  matAvoidsMask I I.targetWord M

/-- `NP` verifier for `BoundStronglySyncᶜ`. -/
private def boundStronglyComplVerifier (p : MDPInstance × List Bool) : Bool :=
  let I := p.1
  let A := uniformAdjMat I
  let M := boolMatMul I.n (boolMatPow2Pow I.n A I.n) (boolMatPowBits I.n A (p.2.take I.n))
  let mask := (List.range I.n).map fun q => I.ecMask.getD q false && I.targetWord.getD q false
  matAvoidsMask I mask M

/-- `NP` verifier for `BoundAlwaysSyncᶜ`: leading bit selects `PosAlwaysSyncᶜ` vs
`BoundStronglySyncᶜ`. -/
private def boundAlwaysComplVerifier (p : MDPInstance × List Bool) : Bool :=
  if p.2.headD false then boundStronglyComplVerifier (p.1, p.2.drop 1)
  else posAlwaysComplVerifier (p.1, p.2.drop 1)

private theorem posAlwaysComplVerifier_eq_true_iff (I : MDPInstance) (w : List Bool) :
    posAlwaysComplVerifier (I, w) = true ↔
      ∀ q₀ ∈ I.initDist.support, ∀ q ∈ I.targetSet,
        ¬ WalkRel I.toMDP.uniformEdge (Cslib.BitString.binaryValue (w.take I.n)) q₀ q := by
  dsimp only [posAlwaysComplVerifier]
  rw [matAvoidsMask_eq_true_iff]
  refine forall₂_congr fun q₀ _ => forall_congr' fun q => ?_
  rw [I.getD_targetWord q, ← I.mem_targetSet_iff q, ne_eq, boolMatPowBits_getD_iff,
    walkRel_uniformAdjMat_iff]

private theorem posStronglyComplVerifier_eq_true_iff (I : MDPInstance) (w : List Bool) :
    posStronglyComplVerifier (I, w) = true ↔
      ∀ q₀ ∈ I.initDist.support, ∀ q ∈ I.targetSet,
        ¬ WalkRel I.toMDP.uniformEdge
          (2 ^ I.n + Cslib.BitString.binaryValue (w.take I.n)) q₀ q := by
  dsimp only [posStronglyComplVerifier]
  rw [matAvoidsMask_eq_true_iff]
  refine forall₂_congr fun q₀ _ => forall_congr' fun q => ?_
  rw [I.getD_targetWord q, ← I.mem_targetSet_iff q, ne_eq, boolMatMul_getD_iff, walkRel_add_iff]
  refine imp_congr_right fun _ => not_congr (exists_congr fun z => ?_)
  rw [boolMatPow2Pow_getD_iff, boolMatPowBits_getD_iff, walkRel_uniformAdjMat_iff,
    walkRel_uniformAdjMat_iff]

private theorem boundStronglyComplVerifier_eq_true_iff (I : MDPInstance) (w : List Bool) :
    boundStronglyComplVerifier (I, w) = true ↔
      ∀ q₀ ∈ I.initDist.support, ∀ q ∈ I.toMDP.endComponentUnion ∩ I.targetSet,
        ¬ WalkRel I.toMDP.uniformEdge
          (2 ^ I.n + Cslib.BitString.binaryValue (w.take I.n)) q₀ q := by
  dsimp only [boundStronglyComplVerifier]
  rw [matAvoidsMask_eq_true_iff]
  refine forall₂_congr fun q₀ _ => forall_congr' fun q => ?_
  have hmask : ((List.range I.n).map fun x =>
      I.ecMask.getD x false && I.targetWord.getD x false).getD q.1 false = true ↔
      q ∈ I.toMDP.endComponentUnion ∩ I.targetSet := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range q.isLt,
      Option.map_some, Option.getD_some]
    simp only [Bool.and_eq_true, I.ecMask_getD_iff, I.getD_targetWord,
      ← I.mem_targetSet_iff, Set.mem_inter_iff]
  rw [hmask, ne_eq, boolMatMul_getD_iff, walkRel_add_iff]
  refine imp_congr_right fun _ => not_congr (exists_congr fun z => ?_)
  rw [boolMatPow2Pow_getD_iff, boolMatPowBits_getD_iff, walkRel_uniformAdjMat_iff,
    walkRel_uniformAdjMat_iff]

private theorem exists_lt_iff_exists_witness (I : MDPInstance) {P : ℕ → Prop}
    {ver : MDPInstance × List Bool → Bool}
    (hver : ∀ w : List Bool,
      ver (I, w) = true ↔ P (Cslib.BitString.binaryValue (w.take I.n))) :
    (∃ r < 2 ^ I.n, P r) ↔
      ∃ w : List Bool, w.length = (encMDP I).length ∧ ver (I, w) = true := by
  constructor
  · rintro ⟨r, hr, hno⟩
    let u := Cslib.BitString.binaryWord I.n r
    have hulen : u.length = I.n := Cslib.BitString.length_binaryWord hr
    have hlen : I.n ≤ (encMDP I).length := I.n_le_length_encode
    refine ⟨u ++ List.replicate ((encMDP I).length - I.n) false,
      by simp only [List.length_append, List.length_replicate, hulen]; omega, ?_⟩
    rw [hver, List.take_left' hulen, Cslib.BitString.binaryValue_binaryWord]
    exact hno
  · rintro ⟨w, _, hw⟩
    rw [hver] at hw
    have hlt : Cslib.BitString.binaryValue (w.take I.n) < 2 ^ I.n :=
      lt_of_lt_of_le (Cslib.BitString.binaryValue_lt_two_pow _)
        (Nat.pow_le_pow_right (by omega) (List.length_take_le I.n w))
    exact ⟨_, hlt, hw⟩

/-- `PosAlwaysSync` belongs to `coNP encMDP`. -/
theorem posAlwaysSync_mem_coNP : PosAlwaysSync ∈ coNP encMDP := by
  rw [mem_coNP, mem_NP]
  refine ⟨Polynomial.X, posAlwaysComplVerifier, ?_, fun I => ?_⟩
  · unfold posAlwaysComplVerifier
    fun_prop
  · simp only [Set.mem_compl_iff, not_mem_posAlwaysSync_iff_exists_lt, Polynomial.eval_X]
    exact exists_lt_iff_exists_witness I (posAlwaysComplVerifier_eq_true_iff I)

/-- `PosStronglySync` belongs to `coNP encMDP`. -/
theorem posStronglySync_mem_coNP : PosStronglySync ∈ coNP encMDP := by
  rw [mem_coNP, mem_NP]
  refine ⟨Polynomial.X, posStronglyComplVerifier, ?_, fun I => ?_⟩
  · unfold posStronglyComplVerifier
    fun_prop
  · simp only [Set.mem_compl_iff, not_mem_posStronglySync_iff_exists_lt, Polynomial.eval_X]
    exact exists_lt_iff_exists_witness I (posStronglyComplVerifier_eq_true_iff I)

/-- `BoundStronglySync` belongs to `coNP encMDP`. -/
theorem boundStronglySync_mem_coNP : BoundStronglySync ∈ coNP encMDP := by
  rw [mem_coNP, mem_NP]
  refine ⟨Polynomial.X, boundStronglyComplVerifier, ?_, fun I => ?_⟩
  · have hmask : ComputableInPolyTime
        (fun p : MDPInstance × List Bool =>
          (List.range p.1.n).map fun q => p.1.ecMask.getD q false && p.1.targetWord.getD q false)
        (encPair encMDP encBits) encBits :=
      ComputableInPolyTime.mapToBitsWithInput (by fun_prop) (by fun_prop)
    have hM : ComputableInPolyTime
        (fun p : MDPInstance × List Bool =>
          boolMatMul p.1.n (boolMatPow2Pow p.1.n (uniformAdjMat p.1) p.1.n)
            (boolMatPowBits p.1.n (uniformAdjMat p.1) (p.2.take p.1.n)))
        (encPair encMDP encBits) encBits := by fun_prop
    exact computableInPolyTime_matAvoidsMask.comp
      (((ComputableInPolyTime.fst _ _).prod hmask).prod hM)
  · simp only [Set.mem_compl_iff, not_mem_boundStronglySync_iff_exists_lt, Polynomial.eval_X]
    exact exists_lt_iff_exists_witness I (boundStronglyComplVerifier_eq_true_iff I)

/-- `BoundAlwaysSync` belongs to `coNP encMDP`. -/
theorem boundAlwaysSync_mem_coNP : BoundAlwaysSync ∈ coNP encMDP := by
  rw [mem_coNP, mem_NP]
  refine ⟨Polynomial.X + 1, boundAlwaysComplVerifier, ?_, fun I => ?_⟩
  · have hpos : ComputableInPolyTime
        (fun p : MDPInstance × List Bool => posAlwaysComplVerifier (p.1, p.2.drop 1))
        (encPair encMDP encBits) encBool := by
      unfold posAlwaysComplVerifier
      fun_prop
    have hbs : ComputableInPolyTime
        (fun p : MDPInstance × List Bool => boundStronglyComplVerifier (p.1, p.2.drop 1))
        (encPair encMDP encBits) encBool := by
      have hmask : ComputableInPolyTime
          (fun p : MDPInstance × List Bool =>
            (List.range p.1.n).map fun q => p.1.ecMask.getD q false && p.1.targetWord.getD q false)
          (encPair encMDP encBits) encBits :=
        ComputableInPolyTime.mapToBitsWithInput (by fun_prop) (by fun_prop)
      have hM : ComputableInPolyTime
          (fun p : MDPInstance × List Bool =>
            boolMatMul p.1.n (boolMatPow2Pow p.1.n (uniformAdjMat p.1) p.1.n)
              (boolMatPowBits p.1.n (uniformAdjMat p.1) ((p.2.drop 1).take p.1.n)))
          (encPair encMDP encBits) encBits := by fun_prop
      exact computableInPolyTime_matAvoidsMask.comp
        (((ComputableInPolyTime.fst _ _).prod hmask).prod hM)
    have hhead : ComputableInPolyTime (fun p : MDPInstance × List Bool => p.2.headD false)
        (encPair encMDP encBits) encBool := by fun_prop
    exact hhead.ite' hbs hpos
  · simp only [Set.mem_compl_iff, mem_boundAlwaysSync_iff, not_and_or,
      not_mem_posAlwaysSync_iff_exists_lt, not_mem_boundStronglySync_iff_exists_lt,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    constructor
    · rintro (⟨r, hr, hno⟩ | ⟨r, hr, hno⟩)
      · let u := Cslib.BitString.binaryWord I.n r
        have hulen : u.length = I.n := Cslib.BitString.length_binaryWord hr
        have hlen : I.n ≤ (encMDP I).length := I.n_le_length_encode
        refine ⟨false :: (u ++ List.replicate ((encMDP I).length - I.n) false),
          by simp only [List.length_cons, List.length_append, List.length_replicate, hulen]; omega,
          ?_⟩
        simp only [boundAlwaysComplVerifier, List.headD_cons, Bool.false_eq_true, ↓reduceIte,
          List.drop_succ_cons, List.drop_zero, posAlwaysComplVerifier_eq_true_iff,
          List.take_left' hulen, u, Cslib.BitString.binaryValue_binaryWord]
        exact hno
      · let u := Cslib.BitString.binaryWord I.n r
        have hulen : u.length = I.n := Cslib.BitString.length_binaryWord hr
        have hlen : I.n ≤ (encMDP I).length := I.n_le_length_encode
        refine ⟨true :: (u ++ List.replicate ((encMDP I).length - I.n) false),
          by simp only [List.length_cons, List.length_append, List.length_replicate, hulen]; omega,
          ?_⟩
        simp only [boundAlwaysComplVerifier, List.headD_cons, ↓reduceIte, List.drop_succ_cons,
          List.drop_zero, boundStronglyComplVerifier_eq_true_iff, List.take_left' hulen,
          u, Cslib.BitString.binaryValue_binaryWord]
        exact hno
    · rintro ⟨w, _, hw⟩
      unfold boundAlwaysComplVerifier at hw
      split_ifs at hw with hhead
      · rw [boundStronglyComplVerifier_eq_true_iff] at hw
        have hlt : Cslib.BitString.binaryValue ((w.drop 1).take I.n) < 2 ^ I.n :=
          lt_of_lt_of_le (Cslib.BitString.binaryValue_lt_two_pow _)
            (Nat.pow_le_pow_right (by omega) (List.length_take_le I.n (w.drop 1)))
        exact Or.inr ⟨_, hlt, hw⟩
      · rw [posAlwaysComplVerifier_eq_true_iff] at hw
        have hlt : Cslib.BitString.binaryValue ((w.drop 1).take I.n) < 2 ^ I.n :=
          lt_of_lt_of_le (Cslib.BitString.binaryValue_lt_two_pow _)
            (Nat.pow_le_pow_right (by omega) (List.length_take_le I.n (w.drop 1)))
        exact Or.inl ⟨_, hlt, hw⟩

end CoNPMembership

end Papers.arxiv_2204_12814
