module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Elhamdadi, Tushar Gona, Hitakshi
   Lahrani, "Topologies, Posets and Finite Quandles", arXiv:2209.14518,
   https://arxiv.org/abs/2209.14518. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_14518.Defs
public import Papers.arxiv_2209_14518.NonConnected
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.ZMod.Basic

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic.Ring

/-!
# Right-Continuous Posets on Even Dihedral Quandles

Formalizes right-continuous posets on `Quandle.Dihedral (2 * n)` from Mohamed Elhamdadi,
Tushar Gona, and Hitakshi Lahrani, "Topologies, Posets and Finite Quandles"
(`arXiv:2209.14518v1`), under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2209_14518

open scoped Quandles
open Quandle (Dihedral)
open Quandle.Dihedral

/-! ### 1. Even Dihedral Orbits -/

/-- Even-residue orbit `{0, 2, ..., 2n - 2}` of `Dihedral (2 * n)`. -/
def dihedralEvenOrbit (n : ℕ) : Set (Dihedral (2 * n)) := {x | (toZMod x).val % 2 = 0}
/-- Odd-residue orbit `{1, 3, ..., 2n - 1}` of `Dihedral (2 * n)`. -/
def dihedralOddOrbit (n : ℕ) : Set (Dihedral (2 * n)) := {x | (toZMod x).val % 2 = 1}
/-- Membership characterization for `dihedralEvenOrbit`. -/
@[simp] theorem mem_dihedralEvenOrbit {n : ℕ} {x : Dihedral (2 * n)} :
    x ∈ dihedralEvenOrbit n ↔ (toZMod x).val % 2 = 0 := Iff.rfl
/-- Membership characterization for `dihedralOddOrbit`. -/
@[simp] theorem mem_dihedralOddOrbit {n : ℕ} {x : Dihedral (2 * n)} :
    x ∈ dihedralOddOrbit n ↔ (toZMod x).val % 2 = 1 := Iff.rfl
/-- `dihedralEvenOrbit n` and `dihedralOddOrbit n` are disjoint. -/
theorem disjoint_dihedralEvenOrbit_dihedralOddOrbit (n : ℕ) :
    Disjoint (dihedralEvenOrbit n) (dihedralOddOrbit n) :=
  Set.disjoint_left.mpr fun _ (h1 : _ = 0) (h2 : _ = 1) ↦ by omega
/-- `dihedralEvenOrbit n` and `dihedralOddOrbit n` cover `Dihedral (2 * n)`. -/
theorem dihedralEvenOrbit_union_dihedralOddOrbit (n : ℕ) :
    dihedralEvenOrbit n ∪ dihedralOddOrbit n = Set.univ :=
  Set.ext fun x ↦ by simpa [Set.mem_union] using Nat.mod_two_eq_zero_or_one (toZMod x).val
/-- Canonical parity ring homomorphism `ZMod (2 * n) →+* ZMod 2`. -/
def dihedralParityHom (n : ℕ) : ZMod (2 * n) →+* ZMod 2 := ZMod.castHom (dvd_mul_right 2 n) _
/-- For `1 ≤ n`, `(dihedralParityHom n x).val = x.val % 2`. -/
theorem dihedralParityHom_val {n : ℕ} (hn : 1 ≤ n) (x : ZMod (2 * n)) :
    (dihedralParityHom n x).val = x.val % 2 := by
  have _ : NeZero (2 * n) := ⟨by omega⟩
  nth_rw 1 [← ZMod.natCast_zmod_val x]; rw [map_natCast, ZMod.val_natCast]
private lemma parity_of_mod {n k : ℕ} (hn : 1 ≤ n) (x : ZMod (2 * n)) (hk : k < 2)
    (hx : x.val % 2 = k) : dihedralParityHom n x = k :=
  ZMod.val_injective 2 <| by rw [dihedralParityHom_val hn, hx, ZMod.val_natCast_of_lt hk]
private lemma parity_nat_odd {n d : ℕ} (hd : d % 2 = 1) :
    dihedralParityHom n (d : ZMod (2 * n)) = 1 :=
  ZMod.val_injective 2 <| by rw [map_natCast, ZMod.val_natCast, hd, ZMod.val_one]
private lemma val_mod_two_act {n : ℕ} (hn : 1 ≤ n) (z x : ZMod (2 * n)) :
    (2 * z - x).val % 2 = x.val % 2 := by
  rw [← dihedralParityHom_val hn, ← dihedralParityHom_val hn, map_sub, map_mul, map_ofNat]
  generalize dihedralParityHom n z = b; generalize dihedralParityHom n x = a; revert a b; decide
/-- Right multiplication `qMul · z` preserves `dihedralEvenOrbit n` (`1 ≤ n`). -/
theorem qMul_mem_dihedralEvenOrbit {n : ℕ} (hn : 1 ≤ n) {x : Dihedral (2 * n)}
    (hx : x ∈ dihedralEvenOrbit n) (z : Dihedral (2 * n)) : qMul x z ∈ dihedralEvenOrbit n := by
  rw [mem_dihedralEvenOrbit, qMul_eq_act, toZMod_act, val_mod_two_act hn]; exact hx
/-- Right multiplication `qMul · z` preserves `dihedralOddOrbit n` (`1 ≤ n`). -/
theorem qMul_mem_dihedralOddOrbit {n : ℕ} (hn : 1 ≤ n) {x : Dihedral (2 * n)}
    (hx : x ∈ dihedralOddOrbit n) (z : Dihedral (2 * n)) : qMul x z ∈ dihedralOddOrbit n := by
  rw [mem_dihedralOddOrbit, qMul_eq_act, toZMod_act, val_mod_two_act hn]; exact hx
/-- Inner automorphism translating residues by `+2` modulo `2 * n`. -/
def shiftTwoAut (n : ℕ) : Dihedral (2 * n) ≃◃ Dihedral (2 * n) :=
  Rack.innerAut (ofZMod 1) * Rack.innerAut (ofZMod 0)
/-- `shiftTwoAut n` belongs to `Rack.innerAutSubgroup (Dihedral (2 * n))`. -/
theorem shiftTwoAut_mem_innerAutSubgroup (n : ℕ) :
    shiftTwoAut n ∈ Rack.innerAutSubgroup (Dihedral (2 * n)) :=
  Subgroup.mul_mem _ (Rack.innerAut_mem_innerAutSubgroup _) (Rack.innerAut_mem_innerAutSubgroup _)
/-- `shiftTwoAut n` acts by adding `2` in `ZMod (2 * n)`. -/
@[simp] theorem shiftTwoAut_apply (n : ℕ) (x : Dihedral (2 * n)) :
    shiftTwoAut n x = ofZMod (toZMod x + 2) := Dihedral.ext <| by
  change toZMod (ofZMod 1 ◃ (ofZMod 0 ◃ x)) = toZMod x + 2; simp [toZMod_act]; ring
/-- Iterating `shiftTwoAut n` `k` times adds `2 * k` in `ZMod (2 * n)`. -/
@[simp] theorem shiftTwoAut_pow_apply (n k : ℕ) (x : Dihedral (2 * n)) :
    (shiftTwoAut n ^ k) x = ofZMod (toZMod x + 2 * (k : ZMod (2 * n))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ShelfEquiv.mul_apply, ih, shiftTwoAut_apply]
    exact Dihedral.ext (by simp only [toZMod_ofZMod, Nat.cast_add, Nat.cast_one]; ring)
/-- Every inner automorphism of `Dihedral (2 * n)` (`1 ≤ n`) preserves parity. -/
theorem val_mod_two_of_mem_innerAutSubgroup {n : ℕ} (hn : 1 ≤ n)
    {g : Dihedral (2 * n) ≃◃ Dihedral (2 * n)}
    (hg : g ∈ Rack.innerAutSubgroup (Dihedral (2 * n))) (x : Dihedral (2 * n)) :
    (toZMod (g x)).val % 2 = (toZMod x).val % 2 := by
  induction hg using Subgroup.closure_induction generalizing x with
  | mem _ hm => obtain ⟨z, rfl⟩ := hm; exact (toZMod_act z x).symm ▸ val_mod_two_act hn _ _
  | one => rfl | mul _ _ _ _ i1 i2 => exact (i1 _).trans (i2 x)
  | inv u _ ih => exact (ih (u⁻¹ x)).symm.trans (by rw [ShelfEquiv.apply_inv_self])
/-- Equal-parity elements of `Dihedral (2 * n)` (`1 ≤ n`) lie in the same `Inn`-orbit. -/
theorem exists_innerAutSubgroup_smul_eq_of_val_mod_two_eq {n : ℕ} (hn : 1 ≤ n)
    {x y : Dihedral (2 * n)} (hpar : (toZMod x).val % 2 = (toZMod y).val % 2) :
    ∃ g : Rack.innerAutSubgroup (Dihedral (2 * n)), g • x = y := by
  have _ : NeZero (2 * n) := ⟨by omega⟩; have _ := ZMod.val_lt (toZMod x)
  let k := ((toZMod y).val + 2 * n - (toZMod x).val) / 2
  have hk : 2 * k = (toZMod y).val + 2 * n - (toZMod x).val := by omega
  refine ⟨⟨shiftTwoAut n ^ k, Subgroup.pow_mem _ (shiftTwoAut_mem_innerAutSubgroup n) k⟩,
    Dihedral.ext (by
      change toZMod ((shiftTwoAut n ^ k) x) = toZMod y; rw [shiftTwoAut_pow_apply, toZMod_ofZMod]
      rw [← ZMod.natCast_zmod_val (toZMod x), ← ZMod.natCast_zmod_val (toZMod y)]
      norm_cast; rw [hk, Nat.add_sub_cancel' (by omega)]; simp)⟩
/-- Same `Inn`-orbit in `Dihedral (2 * n)` (`1 ≤ n`) iff equal residue parity. -/
theorem orbitRel_dihedral_even_iff {n : ℕ} (hn : 1 ≤ n) {x y : Dihedral (2 * n)} :
    MulAction.orbitRel (Rack.innerAutSubgroup (Dihedral (2 * n))) (Dihedral (2 * n)) x y ↔
      (toZMod x).val % 2 = (toZMod y).val % 2 := orbitRel_innerAutSubgroup_iff.trans
  ⟨fun ⟨⟨_, hg⟩, hy⟩ ↦ hy ▸ val_mod_two_of_mem_innerAutSubgroup hn hg y,
   fun h ↦ exists_innerAutSubgroup_smul_eq_of_val_mod_two_eq hn h.symm⟩
/-- The `Inn`-orbit of `0` in `Dihedral (2 * n)` (`1 ≤ n`) is `dihedralEvenOrbit n`. -/
theorem orbit_dihedralEvenOrbit {n : ℕ} (hn : 1 ≤ n) :
    MulAction.orbit (Rack.innerAutSubgroup (Dihedral (2 * n))) (ofZMod 0) =
      dihedralEvenOrbit n := Set.ext fun y ↦
  MulAction.orbitRel_apply.symm.trans <| (orbitRel_dihedral_even_iff hn).trans <| by simp
/-- The `Inn`-orbit of `1` in `Dihedral (2 * n)` (`1 ≤ n`) is `dihedralOddOrbit n`. -/
theorem orbit_dihedralOddOrbit {n : ℕ} (hn : 1 ≤ n) :
    MulAction.orbit (Rack.innerAutSubgroup (Dihedral (2 * n))) (ofZMod 1) =
      dihedralOddOrbit n := Set.ext fun y ↦
  MulAction.orbitRel_apply.symm.trans <| (orbitRel_dihedral_even_iff hn).trans <| by
    rw [show (toZMod (ofZMod 1 : Dihedral (2 * n))).val % 2 = 1 from by
      rw [toZMod_ofZMod, ← dihedralParityHom_val hn, map_one]; rfl, mem_dihedralOddOrbit]
/-- Complete bipartite right-continuous poset `K_{n,n}` on `Dihedral (2 * n)`. -/
@[instance_reducible]
def dihedralCompleteBipartitePoset (n : ℕ) : PartialOrder (Dihedral (2 * n)) :=
  bipartiteOrbitPoset (disjoint_dihedralEvenOrbit_dihedralOddOrbit n)
/-- Strict-order characterization of `dihedralCompleteBipartitePoset n`. -/
theorem dihedralCompleteBipartitePoset_lt_iff {n : ℕ} {x y : Dihedral (2 * n)} :
    (dihedralCompleteBipartitePoset n).lt x y ↔
      x ∈ dihedralEvenOrbit n ∧ y ∈ dihedralOddOrbit n :=
  bipartiteOrbitPoset_lt_iff (disjoint_dihedralEvenOrbit_dihedralOddOrbit n)
/-- `dihedralCompleteBipartitePoset n` is right-continuous for all `1 ≤ n`. -/
theorem isRightContinuousPoset_dihedralCompleteBipartitePoset (n : ℕ) (hn : 1 ≤ n) :
    @IsRightContinuousPoset (Dihedral (2 * n)) _ (dihedralCompleteBipartitePoset n) :=
  isRightContinuousPoset_bipartiteOrbitPoset (disjoint_dihedralEvenOrbit_dihedralOddOrbit n)
    (fun _ z hx ↦ qMul_mem_dihedralEvenOrbit hn hx z)
    (fun _ z hy ↦ qMul_mem_dihedralOddOrbit hn hy z)

/-! ### 2. Odd Generators and Subset Posets -/

/-- Odd positive integers `≤ n`. -/
def oddGenerators (n : ℕ) : Finset ℕ := (Finset.Icc 1 n).filter (fun d ↦ d % 2 = 1)
/-- Membership characterization for `oddGenerators n`. -/
@[simp] theorem mem_oddGenerators {n d : ℕ} :
    d ∈ oddGenerators n ↔ 1 ≤ d ∧ d ≤ n ∧ d % 2 = 1 := by simp [oddGenerators, and_assoc]
/-- Exact cardinality of `oddGenerators n`: `(n + 1) / 2`. -/
theorem oddGenerators_card (n : ℕ) : (oddGenerators n).card = (n + 1) / 2 := by
  have himg : (Finset.range ((n + 1) / 2)).image (fun k ↦ 2 * k + 1) = oddGenerators n := by
    ext d; simp only [Finset.mem_image, Finset.mem_range, mem_oddGenerators]
    exact ⟨fun ⟨_, _, h⟩ ↦ h ▸ ⟨by omega, by omega, by omega⟩,
      fun _ ↦ ⟨d / 2, by omega, by omega⟩⟩
  rw [← himg, Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), Finset.card_range]
/-- Generating bipartite relation on `Dihedral (2 * n)` associated to `S : Finset ℕ`. -/
def dihedralSubsetRel (n : ℕ) (S : Finset ℕ) (x y : Dihedral (2 * n)) : Prop :=
  x ∈ dihedralEvenOrbit n ∧
    ∃ d ∈ S, d ∈ oddGenerators n ∧ (toZMod y = toZMod x + d ∨ toZMod y = toZMod x - d)
private lemma rel_even_odd {n : ℕ} {S : Finset ℕ} {x y : Dihedral (2 * n)}
    (h : dihedralSubsetRel n S x y) : x ∈ dihedralEvenOrbit n ∧ y ∈ dihedralOddOrbit n := by
  rcases h with ⟨hx, d, _, hd, hxy⟩; obtain ⟨_, _, hdm⟩ := mem_oddGenerators.mp hd
  have hn : 1 ≤ n := by omega
  refine ⟨hx, ?_⟩; rw [mem_dihedralOddOrbit, ← dihedralParityHom_val hn]
  rcases hxy with hy | hy <;> rw [hy] <;> [rw [map_add]; rw [map_sub]] <;>
    rw [parity_of_mod hn _ (by omega) hx, parity_nat_odd hdm] <;> decide
private lemma bipartite_lt_iff {n : ℕ} {r : Dihedral (2 * n) → Dihedral (2 * n) → Prop}
    {P₁ P₂ : Set (Dihedral (2 * n))} (hdisj : Disjoint P₁ P₂)
    (hr : ∀ x y, r x y → x ∈ P₁ ∧ y ∈ P₂) (hacyc : ∀ x, ¬ Relation.TransGen r x x)
    (x y : Dihedral (2 * n)) : (acyclic_reflTransGen_partialOrder r hacyc).lt x y ↔ r x y := by
  rw [acyclic_reflTransGen_partialOrder_lt_iff_transGen]
  refine ⟨fun h ↦ ?_, Relation.TransGen.single⟩; induction h with
  | single hxy => exact hxy
  | tail _ hbc ih => exact absurd (hr _ _ ih).2 (Set.disjoint_left.mp hdisj (hr _ _ hbc).1)
/-- `dihedralSubsetRel n S` is acyclic. -/
theorem dihedralSubsetRel_acyclic (n : ℕ) (S : Finset ℕ) :
    ∀ x : Dihedral (2 * n), ¬ Relation.TransGen (dihedralSubsetRel n S) x x :=
  acyclic_of_rank (dihedralSubsetRel n S) (fun x ↦ (toZMod x).val % 2) fun _ _ h ↦ by
    have ⟨hx, hy⟩ := rel_even_odd h; rw [mem_dihedralEvenOrbit.mp hx, hy]; decide
/-- Poset on `Dihedral (2 * n)` generated by `dihedralSubsetRel n S`. -/
@[instance_reducible]
def dihedralSubsetPoset (n : ℕ) (S : Finset ℕ) : PartialOrder (Dihedral (2 * n)) :=
  acyclic_reflTransGen_partialOrder (dihedralSubsetRel n S) (dihedralSubsetRel_acyclic n S)
/-- Strict-order characterization of `dihedralSubsetPoset n S`. -/
@[simp] theorem dihedralSubsetPoset_lt_iff {n : ℕ} {S : Finset ℕ} {x y : Dihedral (2 * n)} :
    (dihedralSubsetPoset n S).lt x y ↔ dihedralSubsetRel n S x y :=
  bipartite_lt_iff (disjoint_dihedralEvenOrbit_dihedralOddOrbit n)
    (fun _ _ ↦ rel_even_odd) (dihedralSubsetRel_acyclic n S) x y
/-- Every `dihedralSubsetPoset n S` is right-continuous. -/
theorem isRightContinuousPoset_dihedralSubsetPoset (n : ℕ) (S : Finset ℕ) :
    @IsRightContinuousPoset (Dihedral (2 * n)) _ (dihedralSubsetPoset n S) := by
  refine isRightContinuousPoset_acyclic_reflTransGen _ _ fun x y z ⟨hx, d, hdS, hd, hy⟩ ↦
    Relation.ReflTransGen.single ⟨qMul_mem_dihedralEvenOrbit
      ((mem_oddGenerators.mp hd).1.trans (mem_oddGenerators.mp hd).2.1) hx z, d, hdS, hd, ?_⟩
  rcases hy with hy | hy <;> [right; left] <;> simp only [qMul_eq_act, toZMod_act, hy] <;> ring
private lemma odd_diff_gen {n : ℕ} (hn : 1 ≤ n) {x y : Dihedral (2 * n)}
    (hx : x ∈ dihedralEvenOrbit n) (hy : y ∈ dihedralOddOrbit n) :
    ∃ d ∈ oddGenerators n, toZMod y = toZMod x + d ∨ toZMod y = toZMod x - d := by
  have _ : NeZero (2 * n) := ⟨by omega⟩; let w := toZMod y - toZMod x; have := ZMod.val_lt w
  have hw : w.val % 2 = 1 := by rw [← dihedralParityHom_val hn w, map_sub,
    parity_of_mod hn _ (by omega) hy, parity_of_mod hn _ (by omega) hx]; decide
  by_cases hle : w.val ≤ n
  · exact ⟨w.val, mem_oddGenerators.mpr ⟨by omega, hle, hw⟩, Or.inl (by simp [w])⟩
  · exact ⟨2 * n - w.val, mem_oddGenerators.mpr ⟨by omega, by omega, by omega⟩,
      Or.inr (by rw [Nat.cast_sub (by omega)]; simp [w])⟩
/-- Choosing `S = oddGenerators n` recovers `dihedralCompleteBipartitePoset n`. -/
theorem dihedralSubsetPoset_oddGenerators_eq_completeBipartite (n : ℕ) (hn : 1 ≤ n) :
    dihedralSubsetPoset n (oddGenerators n) = dihedralCompleteBipartitePoset n :=
  @PartialOrder.ext_lt _ _ _ fun x y ↦ by
    rw [dihedralSubsetPoset_lt_iff, dihedralCompleteBipartitePoset_lt_iff]
    exact ⟨rel_even_odd, fun ⟨hx, hy⟩ ↦
      let ⟨d, hd, hxy⟩ := odd_diff_gen hn hx hy; ⟨hx, d, hd, hd, hxy⟩⟩
/-- Single-generator right-continuous poset `≤_d` on `Dihedral (2 * n)`. -/
@[instance_reducible]
def dihedralGenPoset (n d : ℕ) : PartialOrder (Dihedral (2 * n)) := dihedralSubsetPoset n {d}
/-- Strict-order characterization of `dihedralGenPoset n d`. -/
theorem dihedralGenPoset_lt_iff {n d : ℕ} {x y : Dihedral (2 * n)} :
    (dihedralGenPoset n d).lt x y ↔ x ∈ dihedralEvenOrbit n ∧ d ∈ oddGenerators n ∧
      (toZMod y = toZMod x + d ∨ toZMod y = toZMod x - d) := by
  rw [dihedralGenPoset, dihedralSubsetPoset_lt_iff, dihedralSubsetRel]; simp
/-- `dihedralGenPoset n d` is right-continuous. -/
theorem isRightContinuousPoset_dihedralGenPoset (n d : ℕ) :
    @IsRightContinuousPoset (Dihedral (2 * n)) _ (dihedralGenPoset n d) :=
  isRightContinuousPoset_dihedralSubsetPoset n {d}
/-- Outer quandle automorphism `x ↦ x + 1` of `Dihedral (2 * n)`. -/
def dihedralShiftEquiv (n : ℕ) : Dihedral (2 * n) ≃◃ Dihedral (2 * n) where
  toFun x := ofZMod (toZMod x + 1); invFun x := ofZMod (toZMod x - 1)
  left_inv x := Dihedral.ext (by simp); right_inv x := Dihedral.ext (by simp)
  map_act' {x y} := Dihedral.ext (by simp only [toZMod_act, toZMod_ofZMod]; ring)
/-- Evaluation of `dihedralShiftEquiv n`. -/
@[simp] theorem dihedralShiftEquiv_apply (n : ℕ) (x : Dihedral (2 * n)) :
    dihedralShiftEquiv n x = ofZMod (toZMod x + 1) := rfl
/-- Evaluation of `(dihedralShiftEquiv n).symm`. -/
@[simp] theorem dihedralShiftEquiv_symm_apply (n : ℕ) (x : Dihedral (2 * n)) :
    (dihedralShiftEquiv n).symm x = ofZMod (toZMod x - 1) := rfl
/-- `dihedralShiftEquiv n` maps `dihedralOddOrbit n` onto `dihedralEvenOrbit n` (`1 ≤ n`). -/
theorem dihedralShiftEquiv_mem_even_iff {n : ℕ} (hn : 1 ≤ n) (x : Dihedral (2 * n)) :
    dihedralShiftEquiv n x ∈ dihedralEvenOrbit n ↔ x ∈ dihedralOddOrbit n := by
  rw [mem_dihedralEvenOrbit, mem_dihedralOddOrbit, dihedralShiftEquiv_apply, toZMod_ofZMod,
    ← dihedralParityHom_val hn, ← dihedralParityHom_val hn, map_add, map_one]
  generalize dihedralParityHom n (toZMod x) = a; revert a; decide
/-- Dual generating relation `dihedralSubsetRel n S y x`. -/
def dihedralDualSubsetRel (n : ℕ) (S : Finset ℕ) (x y : Dihedral (2 * n)) : Prop :=
  dihedralSubsetRel n S y x
/-- `dihedralDualSubsetRel n S` is acyclic. -/
theorem dihedralDualSubsetRel_acyclic (n : ℕ) (S : Finset ℕ) :
    ∀ x : Dihedral (2 * n), ¬ Relation.TransGen (dihedralDualSubsetRel n S) x x :=
  acyclic_of_rank (dihedralDualSubsetRel n S) (fun x ↦ 1 - (toZMod x).val % 2) fun _ _ h ↦ by
    have ⟨hy, hx⟩ := rel_even_odd h; rw [mem_dihedralEvenOrbit.mp hy, hx]; decide
/-- Dual right-continuous poset on `Dihedral (2 * n)` orienting `X₂` below `X₁`. -/
@[instance_reducible]
def dihedralDualSubsetPoset (n : ℕ) (S : Finset ℕ) : PartialOrder (Dihedral (2 * n)) :=
  acyclic_reflTransGen_partialOrder
    (dihedralDualSubsetRel n S) (dihedralDualSubsetRel_acyclic n S)
/-- Strict-order characterization of `dihedralDualSubsetPoset n S`. -/
@[simp] theorem dihedralDualSubsetPoset_lt_iff {n : ℕ} {S : Finset ℕ} {x y : Dihedral (2 * n)} :
    (dihedralDualSubsetPoset n S).lt x y ↔ dihedralSubsetRel n S y x :=
  bipartite_lt_iff (disjoint_dihedralEvenOrbit_dihedralOddOrbit n).symm
    (fun _ _ h ↦ (rel_even_odd h).symm) (dihedralDualSubsetRel_acyclic n S) x y
/-- Shift equivalence characterization of `dihedralDualSubsetPoset n S`. -/
theorem dihedralDualSubsetPoset_lt_iff_shift {n : ℕ} {S : Finset ℕ} {x y : Dihedral (2 * n)} :
    (dihedralDualSubsetPoset n S).lt x y ↔
      (dihedralSubsetPoset n S).lt (dihedralShiftEquiv n x) (dihedralShiftEquiv n y) := by
  rw [dihedralDualSubsetPoset_lt_iff, dihedralSubsetPoset_lt_iff]
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp [dihedralSubsetRel]
  refine ⟨fun ⟨hy, d, hdS, hd, hxy⟩ ↦ ⟨(dihedralShiftEquiv_mem_even_iff hn x).mpr
      (rel_even_odd ⟨hy, d, hdS, hd, hxy⟩).2, d, hdS, hd,
      by rcases hxy with h | h <;> [right; left] <;> · simp [h]; ring⟩,
    fun ⟨hx, d, hdS, hd, hxy⟩ ↦ ⟨?_, d, hdS, hd, ?_⟩⟩
  · have ho := (rel_even_odd ⟨hx, d, hdS, hd, hxy⟩).2
    rw [mem_dihedralOddOrbit, dihedralShiftEquiv_apply, toZMod_ofZMod, ← dihedralParityHom_val hn,
      map_add, map_one] at ho; rw [mem_dihedralEvenOrbit, ← dihedralParityHom_val hn]
    generalize dihedralParityHom n (toZMod y) = a at ho ⊢; revert a ho; decide
  · simp only [dihedralShiftEquiv_apply, toZMod_ofZMod] at hxy
    rcases hxy with h | h <;> [right; left] <;> exact add_right_cancel (b := 1) <| by
      first | (rw [sub_add_eq_add_sub, h]; ring) | (rw [add_right_comm, h]; ring)
/-- `dihedralShiftEquiv n` induces `dihedralDualSubsetPoset n S ≃o dihedralSubsetPoset n S`. -/
def dihedralShiftOrderIso (n : ℕ) (S : Finset ℕ) :
    @OrderIso (Dihedral (2 * n)) (Dihedral (2 * n))
      (dihedralDualSubsetPoset n S).toLE (dihedralSubsetPoset n S).toLE where
  toEquiv := (dihedralShiftEquiv n).toEquiv
  map_rel_iff' :=
    (@le_iff_lt_or_eq _ (dihedralSubsetPoset n S)).trans ((Iff.or
      dihedralDualSubsetPoset_lt_iff_shift.symm (dihedralShiftEquiv n).injective.eq_iff).trans
      (@le_iff_lt_or_eq _ (dihedralDualSubsetPoset n S)).symm)
/-- Every `dihedralDualSubsetPoset n S` is right-continuous. -/
theorem isRightContinuousPoset_dihedralDualSubsetPoset (n : ℕ) (S : Finset ℕ) :
    @IsRightContinuousPoset (Dihedral (2 * n)) _ (dihedralDualSubsetPoset n S) := by
  let _ := dihedralDualSubsetPoset n S; refine ⟨fun z x y hxy ↦ ?_⟩
  rw [← (dihedralShiftOrderIso n S).map_rel_iff] at hxy ⊢
  exact (dihedralShiftEquiv n).map_act z x ▸ (dihedralShiftEquiv n).map_act z y ▸
    (isRightContinuousPoset_dihedralSubsetPoset n S).monotone_qRightMul
      (dihedralShiftEquiv n z) hxy

/-! ### 3. Full Classification and Exact Count (`n ≥ 1`) -/

private lemma odd_eq_of_zmod {n d d' : ℕ} (hd : d ∈ oddGenerators n) (hd' : d' ∈ oddGenerators n)
    (heq : (d : ZMod (2 * n)) = d' ∨ (d : ZMod (2 * n)) = -d') : d = d' := by
  rcases mem_oddGenerators.mp hd with ⟨_, _, _⟩; rcases mem_oddGenerators.mp hd' with ⟨_, _, _⟩
  rcases heq with h | h
  · have := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this
  · obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff (d + d') (2 * n)).mp (by push_cast; rw [h]; ring)
    rcases k with (_ | _ | k) <;> [ (simp at hk; omega); omega; nlinarith ]
/-- Distinct subsets of `oddGenerators n` yield distinct `dihedralSubsetPoset n S`. -/
theorem dihedralSubsetPoset_inj {n : ℕ} {S₁ S₂ : Finset ℕ}
    (h1 : S₁ ⊆ oddGenerators n) (h2 : S₂ ⊆ oddGenerators n)
    (heq : dihedralSubsetPoset n S₁ = dihedralSubsetPoset n S₂) : S₁ = S₂ := by
  have hsub (A B : Finset ℕ) (hA : A ⊆ oddGenerators n)
      (hAB : dihedralSubsetPoset n A = dihedralSubsetPoset n B) : A ⊆ B := fun d hdA ↦ by
    have hlt : (dihedralSubsetPoset n A).lt (ofZMod 0) (ofZMod d) :=
      dihedralSubsetPoset_lt_iff.mpr ⟨by simp, d, hdA, hA hdA, Or.inl (by simp)⟩
    rw [hAB, dihedralSubsetPoset_lt_iff] at hlt; rcases hlt with ⟨_, d', _, hd', hrel⟩
    simp only [toZMod_ofZMod, zero_add, zero_sub] at hrel; rwa [odd_eq_of_zmod (hA hdA) hd' hrel]
  exact Finset.Subset.antisymm (hsub S₁ S₂ h1 heq) (hsub S₂ S₁ h2 heq.symm)
/-- Distinct subsets of `oddGenerators n` yield distinct `dihedralDualSubsetPoset n S`. -/
theorem dihedralDualSubsetPoset_inj {n : ℕ} {S₁ S₂ : Finset ℕ}
    (h1 : S₁ ⊆ oddGenerators n) (h2 : S₂ ⊆ oddGenerators n)
    (heq : dihedralDualSubsetPoset n S₁ = dihedralDualSubsetPoset n S₂) : S₁ = S₂ :=
  dihedralSubsetPoset_inj h1 h2 (@PartialOrder.ext_lt _ _ _ fun x y ↦ by
    simpa using congrArg (fun p : PartialOrder (Dihedral (2 * n)) ↦ p.lt y x) heq)
/-- Nonempty `S₁ ⊆ oddGenerators n` gives `dihedralSubsetPoset n S₁ ≠ dihedralDualSubsetPoset`. -/
theorem dihedralSubsetPoset_ne_dihedralDualSubsetPoset {n : ℕ} {S₁ S₂ : Finset ℕ}
    (h1 : S₁ ⊆ oddGenerators n) (hne : S₁.Nonempty) :
    dihedralSubsetPoset n S₁ ≠ dihedralDualSubsetPoset n S₂ := by
  intro heq; obtain ⟨d, hdS₁⟩ := hne
  have hlt : (dihedralSubsetPoset n S₁).lt (ofZMod 0) (ofZMod d) :=
    dihedralSubsetPoset_lt_iff.mpr ⟨by simp, d, hdS₁, h1 hdS₁, Or.inl (by simp)⟩
  rw [heq, dihedralDualSubsetPoset_lt_iff] at hlt; have hodd := (rel_even_odd hlt).2; simp at hodd
private lemma even_odd_dichotomy {n : ℕ} (hn : 1 ≤ n) (p : PartialOrder (Dihedral (2 * n)))
    (hp : @IsRightContinuousPoset (Dihedral (2 * n)) _ p) :
    (∀ u v, p.lt u v → u ∈ dihedralEvenOrbit n ∧ v ∈ dihedralOddOrbit n) ∨
    (∀ u v, p.lt u v → u ∈ dihedralOddOrbit n ∧ v ∈ dihedralEvenOrbit n) := by
  have _ : NeZero (2 * n) := ⟨by omega⟩; let _ := p
  have hdiff {u v : Dihedral (2 * n)} (huv : p.lt u v) : (u ∈ dihedralEvenOrbit n ∧
      v ∈ dihedralOddOrbit n) ∨ (u ∈ dihedralOddOrbit n ∧ v ∈ dihedralEvenOrbit n) := by
    have hne := (orbitRel_dihedral_even_iff hn).not.mp fun h ↦ not_lt_in_same_orbit h huv
    rcases Nat.mod_two_eq_zero_or_one (toZMod u).val with hu | hu <;>
      rcases Nat.mod_two_eq_zero_or_one (toZMod v).val with hv | hv <;> first
      | exact absurd (hu.trans hv.symm) hne | exact Or.inl ⟨hu, hv⟩ | exact Or.inr ⟨hu, hv⟩
  by_contra! h; rcases h with ⟨⟨u₁, v₁, huv₁, hn₁⟩, ⟨u₂, v₂, huv₂, hn₂⟩⟩
  have ⟨hu₁, hv₁⟩ := (hdiff huv₁).resolve_left fun h ↦ hn₁ h.1 h.2
  have ⟨hu₂, hv₂⟩ := (hdiff huv₂).resolve_right fun h ↦ hn₂ h.1 h.2
  obtain ⟨⟨g, hg⟩, hgv⟩ :=
    exists_innerAutSubgroup_smul_eq_of_val_mod_two_eq hn (hv₂.trans hu₁.symm)
  have hlt₂ : p.lt (g u₂) (g v₂) := (lt_iff_of_mem_innerAutSubgroup_of_finite hg u₂ v₂).mpr huv₂
  change g v₂ = u₁ at hgv; rw [hgv] at hlt₂
  exact not_lt_in_same_orbit ((orbitRel_dihedral_even_iff hn).mpr
    ((val_mod_two_of_mem_innerAutSubgroup hn hg u₂).trans (hu₂.trans hv₁.symm))) (hlt₂.trans huv₁)
private lemma even_half {n : ℕ} [NeZero (2 * n)] {u : Dihedral (2 * n)}
    (hu : u ∈ dihedralEvenOrbit n) :
    (2 : ZMod (2 * n)) * ((toZMod u).val / 2 : ℕ) = toZMod u := by
  have := mem_dihedralEvenOrbit.mp hu; norm_cast
  rw [show 2 * ((toZMod u).val / 2) = (toZMod u).val by omega, ZMod.natCast_zmod_val]
private lemma subset_of_even_lt_odd {n : ℕ} (hn : 1 ≤ n) (p : PartialOrder (Dihedral (2 * n)))
    (hp : @IsRightContinuousPoset (Dihedral (2 * n)) _ p) (hnt : ∃ u v, p.lt u v)
    (heo : ∀ u v, p.lt u v → u ∈ dihedralEvenOrbit n ∧ v ∈ dihedralOddOrbit n) :
    ∃ S : Finset ℕ, S ⊆ oddGenerators n ∧ S.Nonempty ∧ p = dihedralSubsetPoset n S := by
  classical
  have _ : NeZero (2 * n) := ⟨by omega⟩; let _ := p
  let S : Finset ℕ := (oddGenerators n).filter (fun d ↦ p.lt (ofZMod 0) (ofZMod d))
  have hτ {u : Dihedral (2 * n)} (hu : u ∈ dihedralEvenOrbit n) (a : ZMod (2 * n)) :
      p.lt (ofZMod 0) (ofZMod a) ↔ p.lt u (ofZMod (a + toZMod u)) := by
    simpa [even_half hu] using (lt_iff_of_mem_innerAutSubgroup_of_finite (Subgroup.pow_mem _
      (shiftTwoAut_mem_innerAutSubgroup n) ((toZMod u).val / 2)) (ofZMod 0) (ofZMod a)).symm
  have hflip {u : Dihedral (2 * n)} (hu : u ∈ dihedralEvenOrbit n) (a : ZMod (2 * n)) :
      p.lt (ofZMod 0) (ofZMod a) ↔ p.lt u (ofZMod (toZMod u - a)) := by
    let z : Dihedral (2 * n) := ofZMod (((toZMod u).val / 2 : ℕ) : ZMod (2 * n))
    have hz (x) : Rack.innerAut z x = ofZMod (toZMod u - toZMod x) :=
      Dihedral.ext (by simp [z, Rack.innerAut_apply, even_half hu])
    simpa [hz] using (lt_iff_of_mem_innerAutSubgroup_of_finite
      (Rack.innerAut_mem_innerAutSubgroup z) (ofZMod 0) (ofZMod a)).symm
  have hiff (u v : Dihedral (2 * n)) : p.lt u v ↔ dihedralSubsetRel n S u v := by
    refine ⟨fun huv ↦ ?_, fun ⟨hu_even, d, hdS, _, hy⟩ ↦ ?_⟩
    · obtain ⟨hu_even, hv_odd⟩ := heo u v huv
      have hlt0 := (hτ hu_even (toZMod v - toZMod u)).mpr (by simpa [sub_add_cancel] using huv)
      obtain ⟨d, hd, hrel⟩ := @odd_diff_gen n hn (ofZMod 0) (ofZMod (toZMod v - toZMod u))
        (by simp) (by
          rw [mem_dihedralOddOrbit, toZMod_ofZMod, ← dihedralParityHom_val hn, map_sub,
            parity_of_mod hn _ (by omega) hv_odd, parity_of_mod hn _ (by omega) hu_even]; decide)
      simp only [toZMod_ofZMod, zero_add, zero_sub] at hrel; rcases hrel with h | h
      · exact ⟨hu_even, d, Finset.mem_filter.mpr ⟨hd, h ▸ hlt0⟩, hd, Or.inl (by rw [← h]; ring)⟩
      · exact ⟨hu_even, d, Finset.mem_filter.mpr ⟨hd, (hflip (u := ofZMod 0) (by simp) d).mpr
          (by simpa [← h] using hlt0)⟩, hd, Or.inr (by rw [sub_eq_add_neg, ← h]; ring)⟩
    · have hd_lt : p.lt (ofZMod 0) (ofZMod d) := (Finset.mem_filter.mp hdS).2
      rcases hy with hy | hy
      · rw [← ofZMod_toZMod v, hy]; simpa [add_comm] using (hτ hu_even d).mp hd_lt
      · rw [← ofZMod_toZMod v, hy]; exact (hflip hu_even d).mp hd_lt
  obtain ⟨u₀, v₀, huv₀⟩ := hnt; obtain ⟨_, d₀, hd₀, _⟩ := (hiff u₀ v₀).mp huv₀
  exact ⟨S, Finset.filter_subset _ _, ⟨d₀, hd₀⟩, @PartialOrder.ext_lt _ p
    (dihedralSubsetPoset n S) fun u v ↦ (hiff u v).trans dihedralSubsetPoset_lt_iff.symm⟩
/-- Full classification of nontrivial right-continuous posets on `Dihedral (2 * n)` (`1 ≤ n`). -/
theorem dihedral_rightContinuous_classification (n : ℕ) (hn : 1 ≤ n)
    (p : PartialOrder (Dihedral (2 * n)))
    (hp : @IsRightContinuousPoset (Dihedral (2 * n)) _ p) (hnt : ∃ u v, p.lt u v) :
    (∃! S : Finset ℕ, S ⊆ oddGenerators n ∧ S.Nonempty ∧ p = dihedralSubsetPoset n S) ∨
    (∃! S : Finset ℕ, S ⊆ oddGenerators n ∧ S.Nonempty ∧ p = dihedralDualSubsetPoset n S) := by
  rcases even_odd_dichotomy hn p hp with heo | hoe
  · left; obtain ⟨S, hsub, hne, rfl⟩ := subset_of_even_lt_odd hn p hp hnt heo
    exact ⟨S, ⟨hsub, hne, rfl⟩, fun T ⟨hT, _, hE⟩ ↦ dihedralSubsetPoset_inj hT hsub hE.symm⟩
  · right; let pDual : PartialOrder (Dihedral (2 * n)) :=
      { le := fun x y ↦ p.le y x, lt := fun x y ↦ p.lt y x, le_refl := p.le_refl,
        le_trans := fun _ _ _ h1 h2 ↦ p.le_trans _ _ _ h2 h1,
        le_antisymm := fun _ _ h1 h2 ↦ p.le_antisymm _ _ h2 h1,
        lt_iff_le_not_ge := fun _ b ↦ @lt_iff_le_not_ge _ p.toPreorder b _ }
    have hpDual : @IsRightContinuousPoset (Dihedral (2 * n)) _ pDual :=
      @IsRightContinuousPoset.mk _ _ pDual fun z _ _ hxy ↦ hp.monotone_qRightMul z hxy
    obtain ⟨S, hsub, hne, heq⟩ := subset_of_even_lt_odd hn pDual hpDual
      (let ⟨u, v, huv⟩ := hnt; ⟨v, u, huv⟩) fun _ _ h ↦ (hoe _ _ h).symm
    have hp_eq : p = dihedralDualSubsetPoset n S := @PartialOrder.ext_lt _ p _ fun x y ↦ by
      change pDual.lt y x ↔ _; rw [heq]; simp
    exact ⟨S, ⟨hsub, hne, hp_eq⟩,
      fun T ⟨hT, _, hE⟩ ↦ dihedralDualSubsetPoset_inj hT hsub (hp_eq ▸ hE.symm)⟩
/-- Bijection with `Bool × ↥((oddGenerators n).powerset.erase ∅)` for `1 ≤ n`. -/
noncomputable def nontrivialDihedralRCPosetEquiv (n : ℕ) (hn : 1 ≤ n) :
    {p : PartialOrder (Dihedral (2 * n)) //
      @IsRightContinuousPoset (Dihedral (2 * n)) _ p ∧ ∃ u v, p.lt u v} ≃
      Bool × ↥((oddGenerators n).powerset.erase ∅) := by
  classical
  let P := (oddGenerators n).powerset.erase ∅
  let unP (S : ↥P) : S.1 ⊆ oddGenerators n ∧ S.1.Nonempty :=
    ⟨Finset.mem_powerset.mp (Finset.mem_erase.mp S.2).2,
     Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp S.2).1⟩
  let φ : Bool × ↥P → {p // @IsRightContinuousPoset (Dihedral (2 * n)) _ p ∧ ∃ u v, p.lt u v}
    | (false, S) => ⟨_, isRightContinuousPoset_dihedralSubsetPoset n S.1, let ⟨d, hd⟩ := (unP S).2
        ⟨ofZMod 0, ofZMod d, dihedralSubsetPoset_lt_iff.mpr ⟨by simp, d, hd, (unP S).1 hd,
          Or.inl (by simp)⟩⟩⟩
    | (true, S) => ⟨_, isRightContinuousPoset_dihedralDualSubsetPoset n S.1,
        let ⟨d, hd⟩ := (unP S).2
        ⟨ofZMod d, ofZMod 0, dihedralDualSubsetPoset_lt_iff.mpr ⟨by simp, d, hd, (unP S).1 hd,
          Or.inl (by simp)⟩⟩⟩
  refine (Equiv.ofBijective φ ⟨fun a b hab ↦ ?_, fun ⟨p, hp, hnt⟩ ↦ ?_⟩).symm
  · rcases a with ⟨_ | _, S₁⟩ <;> rcases b with ⟨_ | _, S₂⟩ <;>
      have h := congrArg Subtype.val hab <;> dsimp only [φ] at h
    · exact Prod.ext rfl (Subtype.ext (dihedralSubsetPoset_inj (unP S₁).1 (unP S₂).1 h))
    · exact absurd h (dihedralSubsetPoset_ne_dihedralDualSubsetPoset (unP S₁).1 (unP S₁).2)
    · exact absurd h.symm (dihedralSubsetPoset_ne_dihedralDualSubsetPoset (unP S₂).1 (unP S₂).2)
    · exact Prod.ext rfl (Subtype.ext (dihedralDualSubsetPoset_inj (unP S₁).1 (unP S₂).1 h))
  · rcases dihedral_rightContinuous_classification n hn p hp hnt with
        ⟨S, ⟨hsub, hne, rfl⟩, _⟩ | ⟨S, ⟨hsub, hne, rfl⟩, _⟩ <;>
      [refine ⟨(false, ⟨S, ?_⟩), rfl⟩; refine ⟨(true, ⟨S, ?_⟩), rfl⟩] <;>
      exact Finset.mem_erase.mpr ⟨hne.ne_empty, Finset.mem_powerset.mpr hsub⟩
/-- Exact count of nontrivial right-continuous posets on `Dihedral (2 * n)` (`1 ≤ n`). -/
theorem card_nontrivialDihedralRCPoset (n : ℕ) (hn : 1 ≤ n) :
    Nat.card {p : PartialOrder (Dihedral (2 * n)) //
      @IsRightContinuousPoset (Dihedral (2 * n)) _ p ∧ ∃ u v, p.lt u v} =
      2 * (2 ^ ((n + 1) / 2) - 1) := by
  rw [Nat.card_congr (nontrivialDihedralRCPosetEquiv n hn), Nat.card_prod,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_bool, Fintype.card_coe,
    Finset.card_erase_of_mem (Finset.empty_mem_powerset _), Finset.card_powerset,
    oddGenerators_card]
/-- Exact count of all right-continuous posets (including the discrete poset) on
`Dihedral (2 * n)` (`1 ≤ n`). -/
theorem card_dihedralRCPoset (n : ℕ) (hn : 1 ≤ n) :
    Nat.card {p : PartialOrder (Dihedral (2 * n)) //
      @IsRightContinuousPoset (Dihedral (2 * n)) _ p} =
      2 * 2 ^ ((n + 1) / 2) - 1 := by
  classical
  let e : {p : PartialOrder (Dihedral (2 * n)) //
      @IsRightContinuousPoset (Dihedral (2 * n)) _ p} ≃
      Unit ⊕ {p : PartialOrder (Dihedral (2 * n)) //
        @IsRightContinuousPoset (Dihedral (2 * n)) _ p ∧ ∃ u v, p.lt u v} :=
    { toFun p := if hnt : ∃ u v, p.1.lt u v then Sum.inr ⟨p.1, p.2, hnt⟩ else Sum.inl ()
      invFun
        | Sum.inl () => ⟨dihedralSubsetPoset n ∅, isRightContinuousPoset_dihedralSubsetPoset n ∅⟩
        | Sum.inr q => ⟨q.1, q.2.1⟩
      left_inv p := by
        by_cases hnt : ∃ u v, p.1.lt u v
        · simp [hnt]
        · simp only [hnt, ↓reduceDIte]
          apply Subtype.ext; apply @PartialOrder.ext_lt _ (dihedralSubsetPoset n ∅) p.1; intro x y
          rw [dihedralSubsetPoset_lt_iff]
          refine ⟨fun hrel ↦ by simp [dihedralSubsetRel] at hrel,
            fun hlt ↦ False.elim (hnt ⟨x, y, hlt⟩)⟩
      right_inv
        | Sum.inl () => by simp [dihedralSubsetPoset_lt_iff, dihedralSubsetRel]
        | Sum.inr q => by simp [q.2.2] }
  have _ : Finite {p : PartialOrder (Dihedral (2 * n)) //
      @IsRightContinuousPoset (Dihedral (2 * n)) _ p ∧ ∃ u v, p.lt u v} :=
    Finite.of_equiv _ (nontrivialDihedralRCPosetEquiv n hn).symm
  rw [Nat.card_congr e, Nat.card_sum, Nat.card_unique, card_nontrivialDihedralRCPoset n hn]
  have hpow : 1 ≤ 2 ^ ((n + 1) / 2) := Nat.one_le_two_pow
  omega

/-! ### 4. Connectedness and Isomorphism Criterion for `dihedralGenPoset` -/

private lemma gen_adj_step {n d : ℕ} (hn : 1 ≤ n) (hd : d ∈ oddGenerators n)
    (z : Dihedral (2 * n)) : (@Order.comparabilityGraph (Dihedral (2 * n))
      (dihedralGenPoset n d)).Adj z (ofZMod (toZMod z + (d : ZMod (2 * n)))) := by
  let _ := dihedralGenPoset n d; rw [Order.comparabilityGraph_adj]
  rcases Nat.mod_two_eq_zero_or_one (toZMod z).val with hz | hz
  · exact Or.inl <| dihedralGenPoset_lt_iff.mpr ⟨hz, hd, Or.inl (by simp)⟩
  · refine Or.inr <| dihedralGenPoset_lt_iff.mpr ⟨?_, hd, Or.inr (by simp)⟩
    rw [mem_dihedralEvenOrbit, toZMod_ofZMod, ← dihedralParityHom_val hn, map_add,
      parity_of_mod hn _ (by omega) hz, parity_nat_odd (mem_oddGenerators.mp hd).2.2]; decide
/-- Repeated `+ d` steps stay in the same connected component of `dihedralGenPoset n d`. -/
theorem dihedralGenPoset_reachable_add_mul {n d : ℕ} (hn : 1 ≤ n) (hd : d ∈ oddGenerators n)
    (x : Dihedral (2 * n)) (r : ℕ) :
    (@Order.comparabilityGraph (Dihedral (2 * n)) (dihedralGenPoset n d)).Reachable
      x (ofZMod (toZMod x + (r : ZMod (2 * n)) * d)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    exact ih.trans <| SimpleGraph.Adj.reachable <| by
      simpa only [toZMod_ofZMod, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc] using
        gen_adj_step hn hd (ofZMod (toZMod x + (r : ZMod (2 * n)) * d))
/-- Connected components of `dihedralGenPoset n d` biject with `ZMod (Nat.gcd d n)`. -/
def dihedralGenPoset_connectedComponentEquiv (n d : ℕ) (hn : 1 ≤ n) (hd : d ∈ oddGenerators n) :
    (@Order.comparabilityGraph (Dihedral (2 * n))
      (dihedralGenPoset n d)).ConnectedComponent ≃ ZMod (Nat.gcd d n) := by
  let G := @Order.comparabilityGraph (Dihedral (2 * n)) (dihedralGenPoset n d)
  let g := Nat.gcd d n; have _ : NeZero g := ⟨(Nat.gcd_pos_of_pos_right d (by omega)).ne'⟩
  have _ : NeZero (2 * n) := ⟨by omega⟩
  let q : ZMod (2 * n) →+* ZMod g :=
    ZMod.castHom (dvd_trans (Nat.gcd_dvd_right d n) (dvd_mul_left n 2)) (ZMod g)
  have hq_d : q (d : ZMod (2 * n)) = 0 :=
    (map_natCast q d).trans ((ZMod.natCast_eq_zero_iff d g).mpr (Nat.gcd_dvd_left d n))
  have hq_inv (x y : Dihedral (2 * n)) (hadj : G.Adj x y) : q (toZMod x) = q (toZMod y) := by
    rcases hadj with h | h <;> rw [dihedralGenPoset_lt_iff] at h <;>
      rcases h.2.2 with heq | heq <;> rw [heq] <;> simp [hq_d]
  have hq_reach (x y : Dihedral (2 * n)) (hqxy : q (toZMod x) = q (toZMod y)) :
      G.Reachable x y := by
    obtain ⟨m, hm⟩ : g ∣ (toZMod y - toZMod x).val := by
      rw [← ZMod.natCast_eq_zero_iff, ← map_natCast q, ZMod.natCast_zmod_val, map_sub, hqxy,
        sub_self]
    have hgcd_eq : Nat.gcd d (2 * n) = g := Nat.dvd_antisymm
      (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (((Nat.coprime_two_right.mpr
        (Nat.odd_iff.mpr (mem_oddGenerators.mp hd).2.2)).coprime_dvd_left
          (Nat.gcd_dvd_left d (2 * n))).dvd_of_dvd_mul_left (Nat.gcd_dvd_right _ _)))
      (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_trans (Nat.gcd_dvd_right _ _) (dvd_mul_left n 2)))
    have hg_z : (g : ZMod (2 * n)) =
        (d : ZMod (2 * n)) * (Nat.gcdA d (2 * n) : ZMod (2 * n)) := by
      have h := congrArg (Int.cast : ℤ → ZMod (2 * n)) (hgcd_eq ▸ Nat.gcd_eq_gcd_ab d (2 * n))
      rw [Int.cast_natCast, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast,
        Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero] at h; exact h
    let k : ℕ := (Nat.gcdA d (2 * n) : ZMod (2 * n)).val
    suffices h : y = ofZMod (toZMod x + ((k * m : ℕ) : ZMod (2 * n)) * (d : ZMod (2 * n))) from
      h ▸ dihedralGenPoset_reachable_add_mul hn hd x (k * m)
    exact Dihedral.ext (by
      rw [toZMod_ofZMod, show toZMod y = toZMod x + (toZMod y - toZMod x) from by ring,
        ← ZMod.natCast_zmod_val (toZMod y - toZMod x), hm, Nat.cast_mul, hg_z]
      push_cast; rw [ZMod.natCast_zmod_val]; ring)
  refine ⟨SimpleGraph.ConnectedComponent.lift (fun x ↦ q (toZMod x)) fun _ _ p hp ↦ by
      clear hp; induction p with
      | nil => rfl | cons h _ ih => exact (hq_inv _ _ h).trans ih,
    fun z ↦ G.connectedComponentMk (ofZMod z.val),
    SimpleGraph.ConnectedComponent.ind fun x ↦ SimpleGraph.ConnectedComponent.eq.mpr
      (hq_reach _ _ (by simp)), fun z ↦ by
      change SimpleGraph.ConnectedComponent.lift (fun x ↦ q (toZMod x)) _
        (G.connectedComponentMk _) = z; simp⟩
/-- `dihedralGenPoset n d` is connected iff `Nat.Coprime d n` (`1 ≤ n`, `d ∈ oddGenerators n`). -/
theorem isConnectedPoset_dihedralGenPoset_iff (n d : ℕ) (hn : 1 ≤ n)
    (hd : d ∈ oddGenerators n) :
    @IsConnectedPoset (Dihedral (2 * n)) (dihedralGenPoset n d) ↔ Nat.Coprime d n := by
  let _ := dihedralGenPoset n d; have hg := Nat.gcd_pos_of_pos_right (n := n) d hn
  have _ : NeZero (Nat.gcd d n) := ⟨hg.ne'⟩
  rw [isConnectedPoset_iff, ← SimpleGraph.subsingleton_connectedComponent_iff,
    (dihedralGenPoset_connectedComponentEquiv n d hn hd).subsingleton_congr,
    ← Fintype.card_le_one_iff_subsingleton, ZMod.card, Nat.Coprime]; omega
/-- Odd `d₁, d₂` with equal `gcd · n` (`1 ≤ n`) differ by a unit in `ZMod (2 * n)`. -/
theorem exists_unit_mul_eq_of_gcd_eq (n d₁ d₂ : ℕ) (hn : 1 ≤ n)
    (hd₁ : d₁ % 2 = 1) (hd₂ : d₂ % 2 = 1) (hgcd : Nat.gcd d₁ n = Nat.gcd d₂ n) :
    ∃ u : (ZMod (2 * n))ˣ, (u : ZMod (2 * n)) * (d₁ : ZMod (2 * n)) = (d₂ : ZMod (2 * n)) := by
  let g := Nat.gcd d₁ n; let m := n / g; let M := 2 * m; let N := 2 * n
  let a₁ := d₁ / g; let a₂ := d₂ / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right d₁ (by omega)
  have hgd₁ := Nat.gcd_dvd_left d₁ n
  have hgd₂ : g ∣ d₂ := show d₁.gcd n ∣ d₂ from hgcd ▸ Nat.gcd_dvd_left d₂ n
  have hga₁ := Nat.mul_div_cancel' hgd₁; have hga₂ := Nat.mul_div_cancel' hgd₂
  have hgM : g * M = N := by dsimp [M, N, m]; rw [← mul_assoc, mul_comm g 2, mul_assoc,
    Nat.mul_div_cancel' (Nat.gcd_dvd_right d₁ n)]
  have hcopM (a d : ℕ) (hga : g * a = d) (hd : d % 2 = 1) (hm : Nat.Coprime a m) :
      Nat.Coprime a M :=
    (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr <| Nat.mod_two_ne_zero.mp fun h ↦ by
      have : 2 ∣ g * a := dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h) g; omega)).mul_right hm
  let S := N.factorization.support
  let A := ∏ p ∈ S.filter (· ∣ M), p ^ N.factorization p
  let B := ∏ p ∈ S.filter (fun p ↦ ¬ p ∣ M), p ^ N.factorization p
  have hAB_eq : A * B = N := by dsimp [A, B]; rw [Finset.prod_filter_mul_prod_filter_not]; exact
    Nat.prod_factorization_pow_eq_self (by omega)
  have hcopB {k : ℕ} (hk : ∀ q ∈ S, ¬ q ∣ M → ¬ q ∣ k) : Nat.Coprime k B :=
    Nat.coprime_prod_right_iff.mpr fun q hq ↦ have ⟨hqS, hqM⟩ := Finset.mem_filter.mp hq
      ((Nat.prime_of_mem_primeFactors (by rwa [← Nat.support_factorization N]))
        |>.coprime_iff_not_dvd.mpr (hk q hqS hqM)).symm.pow_right _
  have hAB_cop : Nat.Coprime A B := Nat.coprime_prod_left_iff.mpr fun p hp ↦ (hcopB fun q _ hqM
    hqp ↦ hqM (hqp.trans (Finset.mem_filter.mp hp).2)).pow_left _
  have hcopA {a : ℕ} (ha : Nat.Coprime a M) : Nat.Coprime a A := Nat.coprime_prod_right_iff.mpr
    fun p hp ↦ (ha.coprime_dvd_right (Finset.mem_filter.mp hp).2).pow_right _
  have hBM : Nat.Coprime B M := (hcopB fun _ _ h ↦ h).symm
  have hBg : B ∣ g := hBM.dvd_of_dvd_mul_left ⟨A, by rw [mul_comm M g, hgM, ← hAB_eq, mul_comm]⟩
  have hA₁ := hcopA (hcopM a₁ d₁ hga₁ hd₁ (Nat.coprime_div_gcd_div_gcd hg_pos))
  have hA₂ := hcopA (hcopM a₂ d₂ hga₂ hd₂
    (by simpa only [a₂, m, ← hgcd] using @Nat.coprime_div_gcd_div_gcd d₂ n (hgcd ▸ hg_pos)))
  let u₁ := ZMod.unitOfCoprime a₁ hA₁; let u₂ := ZMod.unitOfCoprime a₂ hA₂
  let uA : (ZMod A)ˣ := u₂ * u₁⁻¹; let e := ZMod.chineseRemainder hAB_cop
  change ∃ u : (ZMod N)ˣ, (u : ZMod N) * (d₁ : ZMod N) = (d₂ : ZMod N); rw [← hAB_eq]
  refine ⟨⟨e.symm ((uA : ZMod A), (1 : ZMod B)), e.symm ((uA⁻¹ : ZMod A), (1 : ZMod B)),
    by rw [← map_mul]; simp, by rw [← map_mul]; simp⟩, e.injective ?_⟩
  rw [map_mul, map_natCast, map_natCast, show e _ = ((uA : ZMod A), (1 : ZMod B)) from
    e.apply_symm_apply _]
  refine Prod.ext ?_ (by
    change (1 : ZMod B) * (d₁ : ZMod B) = (d₂ : ZMod B)
    rw [one_mul, (ZMod.natCast_eq_zero_iff d₁ B).mpr (dvd_trans hBg hgd₁),
      (ZMod.natCast_eq_zero_iff d₂ B).mpr (dvd_trans hBg hgd₂)])
  change (uA : ZMod A) * (d₁ : ZMod A) = (d₂ : ZMod A)
  rw [← hga₁, ← hga₂, Nat.cast_mul, Nat.cast_mul, ← ZMod.coe_unitOfCoprime a₁ hA₁,
    ← ZMod.coe_unitOfCoprime a₂ hA₂, show (uA : ZMod A) * ((g : ZMod A) * u₁) =
    (g : ZMod A) * ↑(uA * u₁) by push_cast; ring, inv_mul_cancel_right]
/-- A unit `u : (ZMod (2 * n))ˣ` with `u * d₁ = d₂` induces `dihedralGenPoset n d₁ ≃o d₂`. -/
def dihedralGenPoset_orderIso_of_unit (n d₁ d₂ : ℕ) (hn : 1 ≤ n)
    (hd₁ : d₁ ∈ oddGenerators n) (hd₂ : d₂ ∈ oddGenerators n)
    (u : (ZMod (2 * n))ˣ) (hu : (u : ZMod (2 * n)) * (d₁ : ZMod (2 * n)) = (d₂ : ZMod (2 * n))) :
    @OrderIso (Dihedral (2 * n)) (Dihedral (2 * n))
      (dihedralGenPoset n d₁).toLE (dihedralGenPoset n d₂).toLE := by
  have hu_par : dihedralParityHom n (u : ZMod (2 * n)) = 1 := by
    have hunit := u.isUnit.map (dihedralParityHom n)
    generalize dihedralParityHom n (u : ZMod (2 * n)) = a at hunit; revert a hunit; decide
  have heven (x : Dihedral (2 * n)) : ofZMod ((u : ZMod (2 * n)) * toZMod x) ∈
      dihedralEvenOrbit n ↔ x ∈ dihedralEvenOrbit n := by
    simp only [mem_dihedralEvenOrbit, toZMod_ofZMod]
    rw [← dihedralParityHom_val hn, ← dihedralParityHom_val hn, map_mul, hu_par, one_mul]
  let f : Dihedral (2 * n) ≃ Dihedral (2 * n) :=
    ⟨fun x ↦ ofZMod ((u : ZMod (2 * n)) * toZMod x),
      fun x ↦ ofZMod ((u⁻¹ : ZMod (2 * n)) * toZMod x),
      fun x ↦ Dihedral.ext (by simp [← mul_assoc]), fun x ↦ Dihedral.ext (by simp [← mul_assoc])⟩
  have huc {a b : ZMod (2 * n)} (h : (u : ZMod (2 * n)) * a = (u : ZMod (2 * n)) * b) :
      a = b := by simpa [← mul_assoc] using congrArg (fun t ↦ (u⁻¹ : ZMod (2 * n)) * t) h
  refine { toEquiv := f, map_rel_iff' := fun {x y} ↦ ?_ }
  rw [@le_iff_lt_or_eq _ (dihedralGenPoset n d₂), @le_iff_lt_or_eq _ (dihedralGenPoset n d₁),
    f.injective.eq_iff]; refine or_congr ?_ Iff.rfl
  simp only [dihedralGenPoset_lt_iff, f, Equiv.coe_fn_mk, toZMod_ofZMod]
  refine ⟨fun ⟨hfx, _, hfxy⟩ ↦ ⟨(heven x).mp hfx, hd₁, ?_⟩,
    fun ⟨hx, _, hxy⟩ ↦ ⟨(heven x).mpr hx, hd₂, ?_⟩⟩ <;>
    [rcases hfxy with h | h; rcases hxy with h | h] <;> [left; right; left; right] <;>
    first | exact huc (by rw [mul_add, hu, ← h]) | exact huc (by rw [mul_sub, hu, ← h])
          | (rw [h, mul_add, hu]) | (rw [h, mul_sub, hu])
/-- `dihedralGenPoset n d₁ ≃o dihedralGenPoset n d₂` iff `Nat.gcd d₁ n = Nat.gcd d₂ n`. -/
theorem nonempty_orderIso_dihedralGenPoset_iff (n d₁ d₂ : ℕ) (hn : 1 ≤ n)
    (hd₁ : d₁ ∈ oddGenerators n) (hd₂ : d₂ ∈ oddGenerators n) :
    Nonempty (@OrderIso (Dihedral (2 * n)) (Dihedral (2 * n))
      (dihedralGenPoset n d₁).toLE (dihedralGenPoset n d₂).toLE) ↔
      Nat.gcd d₁ n = Nat.gcd d₂ n := by
  refine ⟨fun ⟨iso⟩ ↦ ?_, fun hgcd ↦ ?_⟩
  · have _ : NeZero (Nat.gcd d₁ n) := ⟨(Nat.gcd_pos_of_pos_right d₁ (by omega)).ne'⟩
    have _ : NeZero (Nat.gcd d₂ n) := ⟨(Nat.gcd_pos_of_pos_right d₂ (by omega)).ne'⟩
    let gIso : (@Order.comparabilityGraph _ (dihedralGenPoset n d₁)) ≃g
        (@Order.comparabilityGraph _ (dihedralGenPoset n d₂)) :=
      { toEquiv := iso.toEquiv, map_rel_iff' := fun {x y} ↦ by
          have h := @OrderIso.lt_iff_lt _ _
            (dihedralGenPoset n d₁).toPreorder (dihedralGenPoset n d₂).toPreorder iso
          exact or_congr h h }
    have hc := Fintype.card_congr <| (dihedralGenPoset_connectedComponentEquiv n d₁ hn hd₁).symm
      |>.trans (gIso.connectedComponentEquiv.trans
        (dihedralGenPoset_connectedComponentEquiv n d₂ hn hd₂))
    rwa [ZMod.card, ZMod.card] at hc
  · obtain ⟨u, hu⟩ := exists_unit_mul_eq_of_gcd_eq n d₁ d₂ hn
      (mem_oddGenerators.mp hd₁).2.2 (mem_oddGenerators.mp hd₂).2.2 hgcd
    exact ⟨dihedralGenPoset_orderIso_of_unit n d₁ d₂ hn hd₁ hd₂ u hu⟩

/-! ### 5. Tabular Verifications, $3k - 2$ Isomorphisms, and Errata Counterexamples -/

private lemma gen_lt_dec {n d : ℕ} (hd : d ∈ oddGenerators n) (x y : Dihedral (2 * n)) :
    (dihedralGenPoset n d).lt x y ↔
      (toZMod x).val % 2 = 0 ∧ (toZMod y = toZMod x + d ∨ toZMod y = toZMod x - d) := by
  rw [dihedralGenPoset_lt_iff, mem_dihedralEvenOrbit]
  exact ⟨fun ⟨hx, _, h⟩ ↦ ⟨hx, h⟩, fun ⟨hx, h⟩ ↦ ⟨hx, hd, h⟩⟩
private lemma gen_not_iso {n d : ℕ} [NeZero (2 * n)] (hd : d ∈ oddGenerators n)
    (p : PartialOrder (Dihedral (2 * n))) (r : Dihedral (2 * n) → Dihedral (2 * n) → Prop)
    [DecidableRel r] (hp : ∀ x y, p.lt x y ↔ r x y)
    (hne : (Finset.univ.filter fun xy : Dihedral (2 * n) × Dihedral (2 * n) ↦
      (toZMod xy.1).val % 2 = 0 ∧
        (toZMod xy.2 = toZMod xy.1 + d ∨ toZMod xy.2 = toZMod xy.1 - d)).card ≠
      (Finset.univ.filter fun xy : Dihedral (2 * n) × Dihedral (2 * n) ↦ r xy.1 xy.2).card) :
    IsEmpty (@OrderIso (Dihedral (2 * n)) (Dihedral (2 * n))
      (dihedralGenPoset n d).toLE p.toLE) := ⟨fun e ↦ hne <| by
  let hi := @OrderIso.lt_iff_lt _ _ (dihedralGenPoset n d).toPreorder p.toPreorder e
  let es := @OrderIso.symm _ _ (dihedralGenPoset n d).toLE p.toLE e
  have has (z) := @OrderIso.apply_symm_apply _ _ (dihedralGenPoset n d).toLE p.toLE e z
  let einj := @RelIso.injective _ _ (@LE.le _ (dihedralGenPoset n d).toLE) (@LE.le _ p.toLE) e
  exact Finset.card_bij (fun xy _ ↦ (e xy.1, e xy.2))
    (fun _ h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (hp _ _).mp (hi.mpr ((gen_lt_dec hd _ _).mpr (Finset.mem_filter.mp h).2))⟩)
    (fun _ _ _ _ h ↦ Prod.ext (einj (Prod.ext_iff.mp h).1) (einj (Prod.ext_iff.mp h).2))
    (fun uv h ↦ ⟨(es uv.1, es uv.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (gen_lt_dec hd _ _).mp (hi.mp <| by
        rw [has, has]; exact (hp _ _).mpr (Finset.mem_filter.mp h).2)⟩,
      Prod.ext (has _) (has _)⟩)⟩
private lemma bip_lt_dec {n : ℕ} (x y : Dihedral (2 * n)) :
    (dihedralCompleteBipartitePoset n).lt x y ↔
      (toZMod x).val % 2 = 0 ∧ (toZMod y).val % 2 = 1 := dihedralCompleteBipartitePoset_lt_iff
/-- Strict-order pairs of `dihedralGenPoset 2 1` on `R_4`. -/
theorem table1_R4_lt_iff (x y : Dihedral (2 * 2)) : (dihedralGenPoset 2 1).lt x y ↔
    (toZMod x, toZMod y) ∈ ([(0, 1), (2, 1), (0, 3), (2, 3)] : List (ZMod 4 × ZMod 4)) := by
  rw [gen_lt_dec (by decide)]; revert x y; decide
/-- `dihedralGenPoset 2 1` coincides with `dihedralCompleteBipartitePoset 2` on `R_4`. -/
theorem dihedralGenPoset_2_1_eq_completeBipartite :
    dihedralGenPoset 2 1 = dihedralCompleteBipartitePoset 2 := @PartialOrder.ext_lt _ _ _
  fun x y ↦ by rw [gen_lt_dec (by decide), bip_lt_dec]; revert x y; decide
/-- Strict-order pairs of `dihedralGenPoset 3 1` on `R_6`. -/
theorem table1_R6_first_lt_iff (x y : Dihedral (2 * 3)) : (dihedralGenPoset 3 1).lt x y ↔
    (toZMod x, toZMod y) ∈ ([(0, 1), (0, 5), (2, 1), (2, 3), (4, 3), (4, 5)] :
      List (ZMod 6 × ZMod 6)) := by rw [gen_lt_dec (by decide)]; revert x y; decide
/-- Strict-order pairs of `dihedralGenPoset 3 3` on `R_6`. -/
theorem table1_R6_second_lt_iff (x y : Dihedral (2 * 3)) : (dihedralGenPoset 3 3).lt x y ↔
    (toZMod x, toZMod y) ∈ ([(0, 3), (2, 5), (4, 1)] :
      List (ZMod 6 × ZMod 6)) := by rw [gen_lt_dec (by decide)]; revert x y; decide
/-- Comparability-graph adjacency for `dihedralGenPoset 3 3` on `R_6`. -/
theorem tikz_R6_left_adj_iff (x y : Dihedral (2 * 3)) :
    (@Order.comparabilityGraph (Dihedral (2 * 3)) (dihedralGenPoset 3 3)).Adj x y ↔
      (toZMod x, toZMod y) ∈ [(0, 3), (3, 0), (2, 5), (5, 2), (4, 1), (1, 4)] := by
  change (dihedralGenPoset 3 3).lt x y ∨ (dihedralGenPoset 3 3).lt y x ↔ _
  rw [table1_R6_second_lt_iff, table1_R6_second_lt_iff]; revert x y; decide
/-- Comparability-graph adjacency for `dihedralGenPoset 3 1` on `R_6`. -/
theorem tikz_R6_right_adj_iff (x y : Dihedral (2 * 3)) :
    (@Order.comparabilityGraph (Dihedral (2 * 3)) (dihedralGenPoset 3 1)).Adj x y ↔
      (toZMod x, toZMod y) ∈ ([(0, 1), (1, 0), (2, 1), (1, 2), (4, 5), (5, 4),
        (2, 3), (3, 2), (0, 5), (5, 0), (4, 3), (3, 4)] : List (ZMod 6 × ZMod 6)) := by
  change (dihedralGenPoset 3 1).lt x y ∨ (dihedralGenPoset 3 1).lt y x ↔ _
  rw [table1_R6_first_lt_iff, table1_R6_first_lt_iff]; revert x y; decide
/-- Strict-order pairs of `dihedralGenPoset 4 3` on `R_8`. -/
theorem table1_R8_first_lt_iff (x y : Dihedral (2 * 4)) : (dihedralGenPoset 4 3).lt x y ↔
    (toZMod x, toZMod y) ∈ ([(2, 7), (4, 7), (6, 1), (6, 3), (0, 5), (2, 5), (4, 1), (0, 3)] :
      List (ZMod 8 × ZMod 8)) := by rw [gen_lt_dec (by decide)]; revert x y; decide
/-- Strict-order pairs of `dihedralGenPoset 4 1` on `R_8`. -/
theorem table1_R8_second_lt_iff (x y : Dihedral (2 * 4)) : (dihedralGenPoset 4 1).lt x y ↔
    (toZMod x, toZMod y) ∈ ([(0, 1), (6, 7), (4, 5), (0, 7), (2, 1), (2, 3), (4, 3), (6, 5)] :
      List (ZMod 8 × ZMod 8)) := by rw [gen_lt_dec (by decide)]; revert x y; decide
/-- Strict-order pairs of `dihedralGenPoset 5 1` on `R_{10}`. -/
theorem table1_R10_first_lt_iff (x y : Dihedral (2 * 5)) : (dihedralGenPoset 5 1).lt x y ↔
    (toZMod x, toZMod y) ∈ [(0, 1), (6, 7), (4, 5), (2, 1), (8, 9), (2, 3), (4, 3), (8, 7),
      (0, 9), (6, 5)] := by rw [gen_lt_dec (by decide)]; revert x y; decide
/-- Strict-order pairs of `dihedralGenPoset 5 3` on `R_{10}`. -/
theorem table1_R10_second_lt_iff (x y : Dihedral (2 * 5)) : (dihedralGenPoset 5 3).lt x y ↔
    (toZMod x, toZMod y) ∈ [(4, 7), (6, 9), (2, 9), (8, 1), (8, 5), (0, 7), (6, 3), (2, 5),
      (4, 1), (0, 3)] := by rw [gen_lt_dec (by decide)]; revert x y; decide
/-- Strict-order pairs of `dihedralGenPoset 5 5` on `R_{10}`. -/
theorem table1_R10_third_lt_iff (x y : Dihedral (2 * 5)) : (dihedralGenPoset 5 5).lt x y ↔
    (toZMod x, toZMod y) ∈ ([(2, 7), (8, 3), (0, 5), (4, 9), (6, 1)] :
      List (ZMod 10 × ZMod 10)) := by rw [gen_lt_dec (by decide)]; revert x y; decide
/-- Isomorphism `f(k) = 3k - 2` from `dihedralGenPoset 4 1` to `dihedralGenPoset 4 3`. -/
def r8_threeMulSubTwo_orderIso : @OrderIso (Dihedral (2 * 4)) (Dihedral (2 * 4))
    (dihedralGenPoset 4 1).toLE (dihedralGenPoset 4 3).toLE where
  toEquiv := ⟨fun x ↦ ofZMod (3 * toZMod x - 2), fun x ↦ ofZMod (3 * toZMod x - 2),
    fun x ↦ Dihedral.ext (by revert x; decide), fun x ↦ Dihedral.ext (by revert x; decide)⟩
  map_rel_iff' {x y} := by rw [@le_iff_lt_or_eq _ (dihedralGenPoset 4 3), @le_iff_lt_or_eq _
    (dihedralGenPoset 4 1), gen_lt_dec (by decide), gen_lt_dec (by decide)]; revert x y; decide
/-- Isomorphism `f(k) = 3k - 2` from `dihedralGenPoset 5 1` to `dihedralGenPoset 5 3`. -/
def r10_threeMulSubTwo_orderIso : @OrderIso (Dihedral (2 * 5)) (Dihedral (2 * 5))
    (dihedralGenPoset 5 1).toLE (dihedralGenPoset 5 3).toLE where
  toEquiv := ⟨fun x ↦ ofZMod (3 * toZMod x - 2), fun x ↦ ofZMod (7 * toZMod x + 4),
    fun x ↦ Dihedral.ext (by revert x; decide), fun x ↦ Dihedral.ext (by revert x; decide)⟩
  map_rel_iff' {x y} := by rw [@le_iff_lt_or_eq _ (dihedralGenPoset 5 3), @le_iff_lt_or_eq _
    (dihedralGenPoset 5 1), gen_lt_dec (by decide), gen_lt_dec (by decide)]; revert x y; decide
/-- `R_6` (`s = 0`) has `3` pairwise non-isomorphic orienting posets (`6` nontrivial total). -/
theorem r6_errata_disproof :
    ((Finset.Icc 1 2).filter (fun d ↦ d % 2 = 1 ∧ ¬ Nat.Coprime d 3)).card = 0 ∧
      IsEmpty (@OrderIso (Dihedral (2 * 3)) (Dihedral (2 * 3))
        (dihedralGenPoset 3 1).toLE (dihedralGenPoset 3 3).toLE) ∧
      IsEmpty (@OrderIso (Dihedral (2 * 3)) (Dihedral (2 * 3))
        (dihedralGenPoset 3 1).toLE (dihedralCompleteBipartitePoset 3).toLE) ∧
      IsEmpty (@OrderIso (Dihedral (2 * 3)) (Dihedral (2 * 3))
        (dihedralGenPoset 3 3).toLE (dihedralCompleteBipartitePoset 3).toLE) ∧
      Nat.card {p : PartialOrder (Dihedral (2 * 3)) //
        @IsRightContinuousPoset (Dihedral (2 * 3)) _ p ∧ ∃ u v, p.lt u v} = 6 :=
  ⟨by decide, gen_not_iso (by decide) _ _ (gen_lt_dec (by decide)) (by decide),
   gen_not_iso (by decide) _ _ bip_lt_dec (by decide),
   gen_not_iso (by decide) _ _ bip_lt_dec (by decide),
   by rw [card_nontrivialDihedralRCPoset 3 (by decide)]; decide⟩
/-- Order isomorphism `f(k) = 13k - 12` between `dihedralGenPoset 15 3` and `15 9`. -/
def r30_orderIso_13kSub12 : @OrderIso (Dihedral (2 * 15)) (Dihedral (2 * 15))
    (dihedralGenPoset 15 3).toLE (dihedralGenPoset 15 9).toLE where
  toEquiv := ⟨fun x ↦ ofZMod (13 * toZMod x - 12), fun x ↦ ofZMod (7 * toZMod x + 24),
    fun x ↦ Dihedral.ext (by revert x; decide), fun x ↦ Dihedral.ext (by revert x; decide)⟩
  map_rel_iff' {x y} := by rw [@le_iff_lt_or_eq _ (dihedralGenPoset 15 9), @le_iff_lt_or_eq _
    (dihedralGenPoset 15 3), gen_lt_dec (by decide), gen_lt_dec (by decide)]; revert x y; decide
/-- `R_{30}` has non-coprime odd generators `3, 9 < 15` with isomorphic posets. -/
theorem r30_errata_disproof :
    3 < 15 ∧ 9 < 15 ∧ 3 % 2 = 1 ∧ 9 % 2 = 1 ∧ ¬ Nat.Coprime 3 15 ∧ ¬ Nat.Coprime 9 15 ∧
      Nonempty (@OrderIso (Dihedral (2 * 15)) (Dihedral (2 * 15))
        (dihedralGenPoset 15 3).toLE (dihedralGenPoset 15 9).toLE) :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, ⟨r30_orderIso_13kSub12⟩⟩
/-- `R_8` separates `dihedralGenPoset 4 1` (`8` pairs) from `K_{4,4}` (`16` pairs; `6` total). -/
theorem r8_errata_disproof :
    (Finset.univ.filter fun xy : Dihedral (2 * 4) × Dihedral (2 * 4) ↦
      (toZMod xy.1).val % 2 = 0 ∧
        (toZMod xy.2 = toZMod xy.1 + 1 ∨ toZMod xy.2 = toZMod xy.1 - 1)).card = 8 ∧
      (Finset.univ.filter fun xy : Dihedral (2 * 4) × Dihedral (2 * 4) ↦
        (toZMod xy.1).val % 2 = 0 ∧ (toZMod xy.2).val % 2 = 1).card = 16 ∧
      IsEmpty (@OrderIso (Dihedral (2 * 4)) (Dihedral (2 * 4))
        (dihedralGenPoset 4 1).toLE (dihedralCompleteBipartitePoset 4).toLE) ∧
      Nat.card {p : PartialOrder (Dihedral (2 * 4)) //
        @IsRightContinuousPoset (Dihedral (2 * 4)) _ p ∧ ∃ u v, p.lt u v} = 6 :=
  ⟨by decide, by decide, gen_not_iso (by decide) _ _ bip_lt_dec (by decide),
   by rw [card_nontrivialDihedralRCPoset 4 (by decide)]; decide⟩

end Papers.arxiv_2209_14518
