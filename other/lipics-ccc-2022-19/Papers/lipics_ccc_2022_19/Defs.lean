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

public import CslibFrontier.Probability.Entropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Data.Finset.Order
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for "The Composition Complexity of Majority"

This module defines the fundamental objects of Lecomte, Ramakrishnan, and Tan (CCC 2022):
coordinate updates and bit flips (Definition 5), `k`-local Boolean functions (Definition 6),
`k`-composition complexity `CC_k(f)` (Definitions 1 and 7), self-containing function families
(Definition 9), Shannon mutual information and binary entropy in bits (Definitions 14, 15, 19),
Hamming weight `HW_n` (Definition 21), majority `MAJ_n` (Definition 25), and parity.

Entropy and conditional entropy reuse the canonical bit-valued PMF API
`Cslib.Probability.PMF.entropy` and `Cslib.Probability.PMF.conditionalEntropy`.
-/

public section

namespace Papers.lipics_ccc_2022_19

open Cslib.Probability.PMF

/-! ### Coordinate updates, bit flips, and standard Boolean functions -/

/-- Setting coordinate `i` of `x : Fin n → Bool` to `b`, denoted `x^{(i ↦ b)}` (Definition 5). -/
@[expose] def updateBit {n : ℕ} (x : Fin n → Bool) (i : Fin n) (b : Bool) : Fin n → Bool :=
  Function.update x i b

/-- Flipping coordinate `i` of `x : Fin n → Bool`, denoted `x^{⊕ i}` (Definition 5). -/
@[expose] def flipBit {n : ℕ} (x : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  Function.update x i (!x i)

@[simp]
theorem updateBit_self {n : ℕ} (x : Fin n → Bool) (i : Fin n) (b : Bool) :
    updateBit x i b i = b := by
  simp [updateBit]

@[simp]
theorem updateBit_ne {n : ℕ} (x : Fin n → Bool) {i j : Fin n} (h : j ≠ i) (b : Bool) :
    updateBit x i b j = x j := by
  simp [updateBit, h]

@[simp]
theorem updateBit_idem {n : ℕ} (x : Fin n → Bool) (i : Fin n) (b₁ b₂ : Bool) :
    updateBit (updateBit x i b₁) i b₂ = updateBit x i b₂ := by
  simp [updateBit]

@[simp]
theorem updateBit_eq_self {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    updateBit x i (x i) = x := by
  simp [updateBit]

@[simp]
theorem flipBit_self {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    flipBit x i i = !x i := by
  simp [flipBit]

@[simp]
theorem flipBit_ne {n : ℕ} (x : Fin n → Bool) {i j : Fin n} (h : j ≠ i) :
    flipBit x i j = x j := by
  simp [flipBit, h]

@[simp]
theorem flipBit_flipBit {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    flipBit (flipBit x i) i = x := by
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem flipBit_involutive {n : ℕ} (i : Fin n) : Function.Involutive (fun x => flipBit x i) :=
  fun x => flipBit_flipBit x i

theorem flipBit_injective {n : ℕ} (i : Fin n) : Function.Injective (fun x => flipBit x i) :=
  (flipBit_involutive i).injective

@[simp]
theorem updateBit_flipBit {n : ℕ} (x : Fin n → Bool) (i : Fin n) (b : Bool) :
    updateBit (flipBit x i) i b = updateBit x i b := by
  simp [updateBit, flipBit]

/-- The Hamming weight `HW_n(x) = |{i | x_i = true}|` (Definition 21). -/
def hammingWeight {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i => x i = true).card

theorem hammingWeight_eq_card {n : ℕ} (x : Fin n → Bool) :
    hammingWeight x = (Finset.univ.filter fun i => x i = true).card := by
  rfl

theorem hammingWeight_le {n : ℕ} (x : Fin n → Bool) : hammingWeight x ≤ n := by
  simpa [hammingWeight] using
    Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => x i = true)

@[simp]
theorem hammingWeight_const_false {n : ℕ} :
    hammingWeight (fun _ : Fin n => false) = 0 := by
  simp [hammingWeight]

@[simp]
theorem hammingWeight_const_true {n : ℕ} :
    hammingWeight (fun _ : Fin n => true) = n := by
  simp [hammingWeight]

theorem hammingWeight_updateBit_false {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    hammingWeight (updateBit x i false) =
      if x i = true then hammingWeight x - 1 else hammingWeight x := by
  have hset : (Finset.univ.filter fun j => updateBit x i false j = true) =
      (Finset.univ.filter fun j => x j = true).erase i := by
    ext j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  rw [hammingWeight, hset]
  split_ifs with hx
  · exact Finset.card_erase_of_mem (by simp [hx])
  · rw [Finset.erase_eq_of_notMem (by simp [hx])]; rfl

theorem hammingWeight_updateBit_true {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    hammingWeight (updateBit x i true) =
      if x i = true then hammingWeight x else hammingWeight x + 1 := by
  have hset : (Finset.univ.filter fun j => updateBit x i true j = true) =
      insert i (Finset.univ.filter fun j => x j = true) := by
    ext j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  rw [hammingWeight, hset]
  split_ifs with hx
  · rw [Finset.insert_eq_of_mem (by simp [hx])]; rfl
  · exact Finset.card_insert_of_notMem (by simp [hx])

theorem hammingWeight_flipBit_of_false {n : ℕ} {x : Fin n → Bool} {i : Fin n}
    (hx : x i = false) : hammingWeight (flipBit x i) = hammingWeight x + 1 := by
  have h : flipBit x i = updateBit x i true := by simp [flipBit, updateBit, hx]
  rw [h, hammingWeight_updateBit_true, hx]; simp

theorem hammingWeight_flipBit_of_true {n : ℕ} {x : Fin n → Bool} {i : Fin n}
    (hx : x i = true) : hammingWeight (flipBit x i) + 1 = hammingWeight x := by
  have h : flipBit x i = updateBit x i false := by simp [flipBit, updateBit, hx]
  have hpos : 0 < hammingWeight x := by
    rw [hammingWeight]
    exact Finset.card_pos.mpr ⟨i, by simp [hx]⟩
  rw [h, hammingWeight_updateBit_false, hx]
  simp; omega

theorem hammingWeight_eq_updateBit_false_add {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    hammingWeight x = hammingWeight (updateBit x i false) + if x i = true then 1 else 0 := by
  rw [hammingWeight_updateBit_false]
  split_ifs with hx
  · have hpos : 0 < hammingWeight x :=
      Finset.card_pos.mpr ⟨i, by simp [hx]⟩
    omega
  · simp

theorem hammingWeight_flipBit_ne {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    hammingWeight (flipBit x i) ≠ hammingWeight x := by
  cases hx : x i
  · rw [hammingWeight_flipBit_of_false hx]; omega
  · have := hammingWeight_flipBit_of_true hx; omega

/-- The majority function `MAJ_n(x) = 1` iff `|x| ≥ n / 2` (Definition 25). -/
def majority {n : ℕ} (x : Fin n → Bool) : Bool :=
  decide (n ≤ 2 * hammingWeight x)

theorem majority_eq_true_iff {n : ℕ} (x : Fin n → Bool) :
    majority x = true ↔ n ≤ 2 * hammingWeight x := by
  simp [majority]

theorem majority_eq_true_iff_ceil {n : ℕ} (x : Fin n → Bool) :
    majority x = true ↔ (n + 1) / 2 ≤ hammingWeight x := by
  rw [majority_eq_true_iff]
  omega

/-- The parity function `Parity_n(x) = 1` iff `|x|` is odd. -/
def parity {n : ℕ} (x : Fin n → Bool) : Bool :=
  decide (hammingWeight x % 2 = 1)

theorem parity_eq_true_iff {n : ℕ} (x : Fin n → Bool) :
    parity x = true ↔ hammingWeight x % 2 = 1 := by
  simp [parity]

/-! ### Locality, query count, and composition complexity -/

/-- Function `g` genuinely depends on coordinate `i` if flipping `i` changes `g` on some input. -/
def DependsOn {n : ℕ} {D : Type*} (g : (Fin n → Bool) → D) (i : Fin n) : Prop :=
  ∃ x : Fin n → Bool, g (flipBit x i) ≠ g x

theorem dependsOn_iff {n : ℕ} {D : Type*} (g : (Fin n → Bool) → D) (i : Fin n) :
    DependsOn g i ↔ ∃ x : Fin n → Bool, g (flipBit x i) ≠ g x := Iff.rfl

/-- The finite set of essential coordinates of `g`. -/
noncomputable def essentialVars {n : ℕ} {D : Type*} (g : (Fin n → Bool) → D) : Finset (Fin n) := by
  classical exact Finset.univ.filter (DependsOn g)

theorem mem_essentialVars_iff {n : ℕ} {D : Type*} (g : (Fin n → Bool) → D) (i : Fin n) :
    i ∈ essentialVars g ↔ DependsOn g i := by
  classical simp [essentialVars]

theorem apply_flipBit_of_not_dependsOn {n : ℕ} {D : Type*} {g : (Fin n → Bool) → D} {i : Fin n}
    (h : ¬DependsOn g i) (x : Fin n → Bool) : g (flipBit x i) = g x := by
  by_contra hne
  exact h ⟨x, hne⟩

theorem apply_eq_of_eq_on_essentialVars {n : ℕ} {D : Type*} (g : (Fin n → Bool) → D)
    {x y : Fin n → Bool} (hxy : ∀ i ∈ essentialVars g, x i = y i) : g x = g y := by
  classical
  let diff := Finset.univ.filter fun i : Fin n => x i ≠ y i
  have haux : ∀ (s : Finset (Fin n)) (u : Fin n → Bool),
      (∀ i ∈ s, i ∉ essentialVars g) →
      (∀ i, u i ≠ y i → i ∈ s) →
      g u = g y := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro u _ hu
      have : u = y := by
        ext i
        by_contra hne
        exact Finset.notMem_empty i (hu i hne)
      rw [this]
    | @insert a t ha ih =>
      intro u hnot hu
      by_cases hua : u a = y a
      · refine ih u (fun i hi => hnot i (Finset.mem_insert_of_mem hi)) ?_
        intro i hi
        have hmem := hu i hi
        rcases Finset.mem_insert.mp hmem with rfl | ht
        · exact absurd hua hi
        · exact ht
      · have hnotdep : ¬DependsOn g a := by
          rw [← mem_essentialVars_iff]
          exact hnot a (Finset.mem_insert_self a t)
        rw [← apply_flipBit_of_not_dependsOn hnotdep u]
        refine ih (flipBit u a) (fun i hi => hnot i (Finset.mem_insert_of_mem hi)) ?_
        intro i hi
        by_cases hia : i = a
        · subst hia
          have : flipBit u i i = y i := by
            simp only [flipBit_self]
            cases hu_val : u i <;> cases hy_val : y i <;> simp_all
          exact absurd this hi
        · rw [flipBit_ne _ hia] at hi
          rcases Finset.mem_insert.mp (hu i hi) with rfl | ht
          · exact absurd rfl hia
          · exact ht
  refine haux diff x ?_ ?_
  · intro i hi hmem
    simp only [diff, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact hi (hxy i hmem)
  · intro i hi
    simp [diff, hi]

/-- A Boolean function `g : (Fin n → Bool) → Bool` is `k`-local if it depends only on some
set of at most `k` input coordinates (Definition 6). For `k ≤ n`, this is equivalent to the
existence of a set of size exactly `k` (see `isKLocal_iff_exists_card_eq`). -/
def IsKLocal {n : ℕ} (k : ℕ) (g : (Fin n → Bool) → Bool) : Prop :=
  ∃ I : Finset (Fin n), I.card ≤ k ∧ ∀ x i, i ∉ I → g x = g (flipBit x i)

theorem isKLocal_iff_card_essentialVars_le {n : ℕ} (k : ℕ) (g : (Fin n → Bool) → Bool) :
    IsKLocal k g ↔ (essentialVars g).card ≤ k := by
  constructor
  · rintro ⟨I, hcard, hdep⟩
    have hsub : essentialVars g ⊆ I := by
      intro i hi
      by_contra hni
      rw [mem_essentialVars_iff] at hi
      obtain ⟨x, hx⟩ := hi
      exact hx (hdep x i hni).symm
    exact (Finset.card_le_card hsub).trans hcard
  · intro hcard
    refine ⟨essentialVars g, hcard, fun x i hi => ?_⟩
    rw [mem_essentialVars_iff] at hi
    exact (apply_flipBit_of_not_dependsOn hi x).symm

theorem isKLocal_iff_exists_card_eq {n k : ℕ} (hk : k ≤ n) (g : (Fin n → Bool) → Bool) :
    IsKLocal k g ↔ ∃ I : Finset (Fin n), I.card = k ∧ ∀ x i, i ∉ I → g x = g (flipBit x i) := by
  constructor
  · rintro ⟨I, hcard, hdep⟩
    have hle : k - I.card ≤ (Finset.univ \ I).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hle
    have hdisj : Disjoint I S :=
      Finset.disjoint_sdiff.mono_right hSsub
    refine ⟨I ∪ S, ?_, fun x i hi => hdep x i (fun hI => hi (Finset.mem_union_left S hI))⟩
    rw [Finset.card_union_of_disjoint hdisj, hScard]
    omega
  · rintro ⟨I, hcard, hdep⟩
    exact ⟨I, hcard.le, hdep⟩

theorem IsKLocal.mono {n k₁ k₂ : ℕ} {g : (Fin n → Bool) → Bool}
    (hg : IsKLocal k₁ g) (hle : k₁ ≤ k₂) : IsKLocal k₂ g := by
  rw [isKLocal_iff_card_essentialVars_le] at hg ⊢
  exact hg.trans hle

/-- The number of inner functions among `g : Fin m → (Fin n → Bool) → Bool` that query
(depend on) coordinate `i`. -/
noncomputable def queryCount {n m : ℕ} (g : Fin m → (Fin n → Bool) → Bool) (i : Fin n) : ℕ := by
  classical exact (Finset.univ.filter fun j : Fin m => DependsOn (g j) i).card

theorem queryCount_eq_card {n m : ℕ} (g : Fin m → (Fin n → Bool) → Bool) (i : Fin n) :
    queryCount g i = (Finset.univ.filter fun j : Fin m => i ∈ essentialVars (g j)).card := by
  classical
  simp [queryCount, mem_essentialVars_iff]

theorem sum_queryCount_eq_sum_card_essentialVars {n m : ℕ}
    (g : Fin m → (Fin n → Bool) → Bool) :
    ∑ i : Fin n, queryCount g i = ∑ j : Fin m, (essentialVars (g j)).card := by
  classical
  simp only [queryCount_eq_card, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.card_filter]
  congr 1
  ext i
  simp

theorem sum_queryCount_le {n m k : ℕ} {g : Fin m → (Fin n → Bool) → Bool}
    (hloc : ∀ j, IsKLocal k (g j)) :
    ∑ i : Fin n, queryCount g i ≤ m * k := by
  rw [sum_queryCount_eq_sum_card_essentialVars]
  calc
    ∑ j : Fin m, (essentialVars (g j)).card ≤ ∑ _j : Fin m, k :=
      Finset.sum_le_sum fun j _ => (isKLocal_iff_card_essentialVars_le k (g j)).mp (hloc j)
    _ = m * k := by simp

/-- `HasComposition k f m` asserts that `f` can be written as `h (g_1, ..., g_m)` where each
inner function `g_j` is `k`-local (Definitions 1 and 7). -/
def HasComposition {n : ℕ} {D : Type*} (k : ℕ) (f : (Fin n → Bool) → D) (m : ℕ) : Prop :=
  ∃ (g : Fin m → (Fin n → Bool) → Bool) (h : (Fin m → Bool) → D),
    (∀ x, f x = h (fun j => g j x)) ∧ ∀ j, IsKLocal k (g j)

theorem hasComposition_iff {n : ℕ} {D : Type*} (k : ℕ) (f : (Fin n → Bool) → D) (m : ℕ) :
    HasComposition k f m ↔
      ∃ (g : Fin m → (Fin n → Bool) → Bool) (h : (Fin m → Bool) → D),
        (∀ x, f x = h (fun j => g j x)) ∧ ∀ j, IsKLocal k (g j) := Iff.rfl

theorem hasComposition_self {n k : ℕ} {D : Type*} (hk : 1 ≤ k) (f : (Fin n → Bool) → D) :
    HasComposition k f n := by
  refine ⟨fun j x => x j, f, fun x => rfl, fun j => ?_⟩
  refine ⟨{j}, by simpa using hk, fun x i hi => ?_⟩
  have hne : j ≠ i := fun h => hi (by simp [h])
  simp [flipBit_ne x hne]

/-- The `k`-composition complexity `CC_k(f)` of `f : (Fin n → Bool) → D` (Definitions 1 and 7). -/
noncomputable def compositionComplexity {n : ℕ} {D : Type*} (k : ℕ)
    (f : (Fin n → Bool) → D) : ℕ :=
  sInf {m : ℕ | HasComposition k f m}

theorem compositionComplexity_le {n k m : ℕ} {D : Type*} {f : (Fin n → Bool) → D}
    (hm : HasComposition k f m) : compositionComplexity k f ≤ m :=
  Nat.sInf_le hm

theorem hasComposition_compositionComplexity {n k : ℕ} {D : Type*} (hk : 1 ≤ k)
    (f : (Fin n → Bool) → D) : HasComposition k f (compositionComplexity k f) := by
  exact Nat.sInf_mem (s := {m : ℕ | HasComposition k f m}) ⟨n, hasComposition_self hk f⟩

theorem le_compositionComplexity_of_forall {n k b : ℕ} {D : Type*} (hk : 1 ≤ k)
    {f : (Fin n → Bool) → D} (hb : ∀ m, HasComposition k f m → b ≤ m) :
    b ≤ compositionComplexity k f :=
  hb _ (hasComposition_compositionComplexity hk f)

/-! ### Subfunctions and self-containing families (Definition 9) -/

/-- Extending a vector `y : Fin I.card → Bool` on the coordinates of `I ⊆ Fin n` by a fixed
background assignment `c : Fin n → Bool` outside `I`. -/
def extendBy {n : ℕ} (I : Finset (Fin n)) (c : Fin n → Bool) (y : Fin I.card → Bool) :
    Fin n → Bool :=
  fun i =>
    if hi : i ∈ I then
      y ((I.orderIsoOfFin rfl).symm ⟨i, hi⟩)
    else
      c i

theorem extendBy_mem {n : ℕ} (I : Finset (Fin n)) (c : Fin n → Bool) (y : Fin I.card → Bool)
    (r : Fin I.card) :
    extendBy I c y (I.orderEmbOfFin rfl r) = y r := by
  have hmem : I.orderEmbOfFin rfl r ∈ I := Finset.orderEmbOfFin_mem I rfl r
  simp only [extendBy, hmem, dite_true]
  congr 1
  have h : (⟨I.orderEmbOfFin rfl r, hmem⟩ : I) = I.orderIsoOfFin rfl r := rfl
  rw [h, OrderIso.symm_apply_apply]

theorem extendBy_notMem {n : ℕ} (I : Finset (Fin n)) (c : Fin n → Bool) (y : Fin I.card → Bool)
    {i : Fin n} (hi : i ∉ I) :
    extendBy I c y i = c i := by
  simp [extendBy, hi]

theorem extendBy_flipBit {n : ℕ} (I : Finset (Fin n)) (c : Fin n → Bool) (y : Fin I.card → Bool)
    (r : Fin I.card) :
    extendBy I c (flipBit y r) = flipBit (extendBy I c y) (I.orderEmbOfFin rfl r) := by
  ext i
  by_cases hi : i ∈ I
  · by_cases hir : i = I.orderEmbOfFin rfl r
    · subst hir
      rw [extendBy_mem, flipBit_self, flipBit_self, extendBy_mem]
    · have hne : (I.orderIsoOfFin rfl).symm ⟨i, hi⟩ ≠ r := by
        intro heq
        apply hir
        have := congrArg (fun k => (I.orderIsoOfFin rfl k).val) heq
        simpa using this
      simp [extendBy, hi, hir, hne]
  · have hne : i ≠ I.orderEmbOfFin rfl r := fun h => hi (h ▸ Finset.orderEmbOfFin_mem I rfl r)
    rw [extendBy_notMem _ _ _ hi, flipBit_ne _ hne, extendBy_notMem _ _ _ hi]

theorem hammingWeight_extendBy {n : ℕ} (I : Finset (Fin n)) (c : Fin n → Bool)
    (y : Fin I.card → Bool) :
    hammingWeight (extendBy I c y) =
      hammingWeight y + ((Finset.univ \ I).filter fun i => c i = true).card := by
  rw [hammingWeight, hammingWeight]
  have hsplit : (Finset.univ.filter fun i : Fin n => extendBy I c y i = true) =
      (I.filter fun i => extendBy I c y i = true) ∪
      ((Finset.univ \ I).filter fun i => c i = true) := by
    ext i
    by_cases hi : i ∈ I
    · simp [hi]
    · simp [hi, extendBy_notMem _ _ _ hi]
  have hdisj : Disjoint (I.filter fun i => extendBy I c y i = true)
      ((Finset.univ \ I).filter fun i => c i = true) := by
    refine Finset.disjoint_left.mpr fun i hi1 hi2 => ?_
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi2).1).2 (Finset.mem_filter.mp hi1).1
  rw [hsplit, Finset.card_union_of_disjoint hdisj]
  congr 1
  symm
  refine Finset.card_bij (fun r _ => I.orderEmbOfFin rfl r) ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    exact Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem I rfl r, by rwa [extendBy_mem]⟩
  · intro r₁ _ r₂ _ h
    exact (I.orderEmbOfFin rfl).injective h
  · intro i hi
    obtain ⟨hiI, htrue⟩ := Finset.mem_filter.mp hi
    refine ⟨(I.orderIsoOfFin rfl).symm ⟨i, hiI⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [extendBy, hiI] using htrue
    · change (I.orderIsoOfFin rfl ((I.orderIsoOfFin rfl).symm ⟨i, hiI⟩)).val = i
      simp

/-- `f'` is a subfunction of `f` on coordinate set `I ⊆ Fin n` if `f'` is obtained from `f` by
fixing all coordinates outside `I` to constants. -/
def IsSubfunction {n : ℕ} {D : Type*} (f : (Fin n → Bool) → D) (I : Finset (Fin n))
    (f' : (Fin I.card → Bool) → D) : Prop :=
  ∃ c : Fin n → Bool, ∀ y : Fin I.card → Bool, f' y = f (extendBy I c y)

theorem isSubfunction_iff {n : ℕ} {D : Type*} (f : (Fin n → Bool) → D) (I : Finset (Fin n))
    (f' : (Fin I.card → Bool) → D) :
    IsSubfunction f I f' ↔ ∃ c : Fin n → Bool, ∀ y : Fin I.card → Bool, f' y = f (extendBy I c y) :=
  Iff.rfl

/-- A family `{f_n}_{n ∈ ℕ}` is *self-containing* if for every `n` and every `I ⊆ Fin n`,
there is a subfunction of `f_n` on `I` computing `f_{|I|}` (Definition 9). -/
def IsSelfContaining {D : Type*} (F : ∀ n : ℕ, (Fin n → Bool) → D) : Prop :=
  ∀ (n : ℕ) (I : Finset (Fin n)), IsSubfunction (F n) I (F I.card)

theorem isSelfContaining_iff {D : Type*} (F : ∀ n : ℕ, (Fin n → Bool) → D) :
    IsSelfContaining F ↔ ∀ (n : ℕ) (I : Finset (Fin n)), IsSubfunction (F n) I (F I.card) :=
  Iff.rfl

/-! ### Mutual information, binary entropy, and hypercube boundary probability -/

/-- Mutual information `I[X : Y]` of a finite joint distribution in bits (Definition 19). -/
noncomputable def mutualInfo {α β : Type*} [Finite α] [Finite β] (joint : PMF (α × β)) : ℝ :=
  entropy (joint.map Prod.fst) + entropy (joint.map Prod.snd) - entropy joint

theorem mutualInfo_eq {α β : Type*} [Finite α] [Finite β] (joint : PMF (α × β)) :
    mutualInfo joint =
      entropy (joint.map Prod.fst) + entropy (joint.map Prod.snd) - entropy joint := by
  rfl

/-- The binary entropy function `H_2(p) = -p log₂ p - (1 - p) log₂ (1 - p)` in bits
(Section 5.2). -/
noncomputable def binEntropy (p : ℝ) : ℝ :=
  -(p * Real.logb 2 p + (1 - p) * Real.logb 2 (1 - p))

theorem binEntropy_eq (p : ℝ) :
    binEntropy p = -(p * Real.logb 2 p + (1 - p) * Real.logb 2 (1 - p)) := by
  rfl

/-- The probability `Pr_{X ~ D}[X^{⊕ i} ∉ D]` that flipping coordinate `i` of a uniformly
random element of `D ⊆ {0, 1}^n` exits `D` (Lemma 26). -/
noncomputable def probFlipOut {n : ℕ} (D : Finset (Fin n → Bool)) (i : Fin n) : ℝ :=
  ((D.filter fun x => flipBit x i ∉ D).card : ℝ) / (D.card : ℝ)

theorem probFlipOut_eq {n : ℕ} (D : Finset (Fin n → Bool)) (i : Fin n) :
    probFlipOut D i = ((D.filter fun x => flipBit x i ∉ D).card : ℝ) / (D.card : ℝ) := by
  rfl

theorem probFlipOut_nonneg {n : ℕ} (D : Finset (Fin n → Bool)) (i : Fin n) :
    0 ≤ probFlipOut D i := by
  unfold probFlipOut
  positivity

theorem probFlipOut_le_one {n : ℕ} (D : Finset (Fin n → Bool)) (i : Fin n) :
    probFlipOut D i ≤ 1 := by
  unfold probFlipOut
  by_cases hD : D.card = 0
  · simp [hD]
  · rw [div_le_one (by positivity)]
    exact_mod_cast Finset.card_filter_le D _

theorem probFlipOut_univ {n : ℕ} (i : Fin n) :
    probFlipOut (Finset.univ : Finset (Fin n → Bool)) i = 0 := by
  simp [probFlipOut]

end Papers.lipics_ccc_2022_19
