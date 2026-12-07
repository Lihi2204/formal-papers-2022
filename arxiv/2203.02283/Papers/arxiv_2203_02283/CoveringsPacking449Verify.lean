module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Tan, "An attack on Zarankiewicz's
   problem through SAT solving", arXiv:2203.02283, https://arxiv.org/abs/2203.02283. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02283.Bounds
public import Papers.arxiv_2203_02283.CoveringsBase
public import Papers.arxiv_2203_02283.CoveringsPacking449Base

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Soundness Proof for `T_{4,4}(9) ≤ 69` Certificate Verifier (`arXiv:2203.02283`)

This module bridges the `ℕ`-only verifier in `Papers.arxiv_2203_02283.CoveringsPacking449Base` to
`Finset (Fin 9)` and proves `checkState_sound` under standard Lean axioms.
-/

public section

open Finset

namespace Papers.arxiv_2203_02283

/-! ### 2. Bitmask Bridges and Soundness of `checkState` -/

/-- Bitmask of the `i`-th 4-subset of `Fin 9`. -/
@[expose] def s4Mask (i : Fin 126) : ℕ := b8Get s4MaskB8 i.1

/-- Bitmask of the `j`-th 5-subset of `Fin 9`. -/
@[expose] def s5Mask (j : Fin 126) : ℕ := b8Get s5MaskB8 j.1

/-- The `i`-th 4-subset of `Fin 9` as a `Finset (Fin 9)`. -/
@[expose] def s4Set (i : Fin 126) : Finset (Fin 9) := maskToFinset 9 (s4Mask i)

/-- The `j`-th 5-subset of `Fin 9` as a `Finset (Fin 9)`. -/
@[expose] def s5Set (j : Fin 126) : Finset (Fin 9) := maskToFinset 9 (s5Mask j)

/-- Boolean test whether `s4Set i ⊆ s5Set j`. -/
@[expose] def s4Sub5 (i j : Fin 126) : Bool := (s4Mask i &&& s5Mask j) == s4Mask i

/-- Boolean test whether `v ∈ s5Set j`. -/
@[expose] def vMem5 (j : Fin 126) (v : Fin 9) : Bool := (s5Mask j).testBit v.1

/-- Boolean test whether `s5Set j` is disjoint from `{0, 1, 2}`. -/
@[expose] def inN0 (j : Fin 126) : Bool := (s5Mask j &&& 7) == 0

/-- Boolean test whether `s5Set j` meets `{0, 1, 2, 3, 4}` in 4 elements. -/
@[expose] def inC4 (j : Fin 126) : Bool :=
  let m := s5Mask j
  (m.testBit 0).toNat + (m.testBit 1).toNat + (m.testBit 2).toNat +
    (m.testBit 3).toNat + (m.testBit 4).toNat == 4

/-- Boolean test whether `{8, v} ⊆ s5Set j`. -/
@[expose] def inPair8 (j : Fin 126) (v : Fin 9) : Bool := vMem5 j 8 && vMem5 j v

/-- Vertex degree of `v` with respect to vector `x : Fin 126 → ℕ`. -/
@[expose] def degX (x : Fin 126 → ℕ) (v : Fin 9) : ℕ :=
  ∑ j : Fin 126, if vMem5 j v then x j else 0

/-- Count of sets disjoint from `{0, 1, 2}`. -/
@[expose] def n0X (x : Fin 126 → ℕ) : ℕ :=
  ∑ j : Fin 126, if inN0 j then x j else 0

/-- Count of sets meeting `{0, 1, 2, 3, 4}` in 4 elements. -/
@[expose] def c4X (x : Fin 126 → ℕ) : ℕ :=
  ∑ j : Fin 126, if inC4 j then x j else 0

/-- Pair degree of `{8, v}` with respect to `x : Fin 126 → ℕ`. -/
@[expose] def pair8X (x : Fin 126 → ℕ) (v : Fin 9) : ℕ :=
  ∑ j : Fin 126, if inPair8 j v then x j else 0

/-- Coverage of the `i`-th 4-subset with respect to `x : Fin 126 → ℕ`. -/
@[expose] def s4CovX (x : Fin 126 → ℕ) (i : Fin 126) : ℕ :=
  ∑ j : Fin 126, if s4Sub5 i j then x j else 0

lemma s4Set_def (i : Fin 126) : s4Set i = maskToFinset 9 (s4Mask i) := rfl

lemma s5Set_def (j : Fin 126) : s5Set j = maskToFinset 9 (s5Mask j) := rfl

lemma s4Sub5_def (i j : Fin 126) : s4Sub5 i j = ((s4Mask i &&& s5Mask j) == s4Mask i) := rfl

lemma vMem5_def (j : Fin 126) (v : Fin 9) : vMem5 j v = (s5Mask j).testBit v.1 := rfl

lemma inN0_def (j : Fin 126) : inN0 j = ((s5Mask j &&& 7) == 0) := rfl

lemma inPair8_def (j : Fin 126) (v : Fin 9) : inPair8 j v = (vMem5 j 8 && vMem5 j v) := rfl

lemma degX_def (x : Fin 126 → ℕ) (v : Fin 9) :
    degX x v = ∑ j : Fin 126, if vMem5 j v then x j else 0 := rfl

lemma n0X_def (x : Fin 126 → ℕ) :
    n0X x = ∑ j : Fin 126, if inN0 j then x j else 0 := rfl

lemma c4X_def (x : Fin 126 → ℕ) :
    c4X x = ∑ j : Fin 126, if inC4 j then x j else 0 := rfl

lemma pair8X_def (x : Fin 126 → ℕ) (v : Fin 9) :
    pair8X x v = ∑ j : Fin 126, if inPair8 j v then x j else 0 := rfl

lemma s4CovX_def (x : Fin 126 → ℕ) (i : Fin 126) :
    s4CovX x i = ∑ j : Fin 126, if s4Sub5 i j then x j else 0 := rfl

lemma s4Mask_lt (i : Fin 126) : s4Mask i < 512 := by
  revert i; decide

lemma s5Mask_lt (j : Fin 126) : s5Mask j < 512 := by
  revert j; decide

private lemma s4Mask_strictMono : StrictMono s4Mask :=
  Fin.strictMono_iff_lt_succ.mpr (by decide)

private lemma s4Mask_inj : Function.Injective s4Mask := s4Mask_strictMono.injective

private lemma s5Mask_strictMono : StrictMono s5Mask :=
  Fin.strictMono_iff_lt_succ.mpr (by decide)

private lemma s5Mask_inj : Function.Injective s5Mask := s5Mask_strictMono.injective

lemma maskToFinset9_inj {u v : ℕ} (hu : u < 512) (hv : v < 512)
    (h : maskToFinset 9 u = maskToFinset 9 v) : u = v := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 9
  · have hm := Finset.ext_iff.mp h ⟨k, hk⟩
    simp only [mem_maskToFinset] at hm
    cases hu' : u.testBit k <;> cases hv' : v.testBit k <;> simp_all
  · have hk9 : 9 ≤ k := Nat.le_of_not_lt hk
    have hpow : 512 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk9
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hu hpow),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hv hpow)]

lemma s4Set_inj : Function.Injective s4Set := fun i₁ i₂ h ↦
  s4Mask_inj (maskToFinset9_inj (s4Mask_lt i₁) (s4Mask_lt i₂) h)

lemma s5Set_inj : Function.Injective s5Set := fun j₁ j₂ h ↦
  s5Mask_inj (maskToFinset9_inj (s5Mask_lt j₁) (s5Mask_lt j₂) h)

private def bitVecSum : ∀ {n : ℕ}, (Fin n → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, b => (if b 0 then 1 else 0) + 2 * bitVecSum fun i ↦ b i.succ

private lemma bitVecSum_spec : ∀ {n : ℕ} (b : Fin n → Bool),
    bitVecSum b < 2 ^ n ∧ ∀ k : Fin n, (bitVecSum b).testBit k.1 = b k
  | 0, _ => ⟨by simp [bitVecSum], fun k ↦ Fin.elim0 k⟩
  | n + 1, b => by
    have ih := bitVecSum_spec (n := n) fun i ↦ b i.succ
    refine ⟨?_, ?_⟩
    · simp only [bitVecSum]; split_ifs <;> omega
    · intro k
      refine Fin.cases ?_ (fun k' ↦ ?_) k
      · simp only [Fin.val_zero, bitVecSum]
        cases hb : b 0 <;> simp [Nat.testBit_zero]
      · simp only [Fin.val_succ, bitVecSum, ← ih.2 k']
        cases hb : b 0
        · simp [Nat.testBit_succ]
        · have hdiv : (1 + 2 * bitVecSum fun i ↦ b i.succ) / 2 = bitVecSum fun i ↦ b i.succ := by
            omega
          simp [Nat.testBit_succ, hdiv]

private def pop9 (m : ℕ) : ℕ :=
  (m.testBit 0).toNat + (m.testBit 1).toNat + (m.testBit 2).toNat +
  (m.testBit 3).toNat + (m.testBit 4).toNat + (m.testBit 5).toNat +
  (m.testBit 6).toNat + (m.testBit 7).toNat + (m.testBit 8).toNat

private lemma pop9_eq_card (m : ℕ) : pop9 m = (maskToFinset 9 m).card := by
  have h1 : maskToFinset 9 m = Finset.univ.filter fun v : Fin 9 ↦ m.testBit v.1 = true := by
    ext v; simp [mem_maskToFinset]
  rw [h1, Finset.card_filter, Fin.sum_univ_def, show List.finRange 9 =
    [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
     ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩] from rfl]
  have hbt : ∀ b : Bool, (if b = true then 1 else 0) = b.toNat := fun b ↦ by cases b <;> rfl
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hbt, pop9]
  ring

private lemma s5Mask_pop9_all :
    (List.finRange 126).all (fun j ↦ pop9 (s5Mask j) == 5) = true := by
  decide

private lemma s4Mask_pop9_all :
    (List.finRange 126).all (fun i ↦ pop9 (s4Mask i) == 4) = true := by
  decide

private lemma all_pop9_eq5 :
    (List.finRange 32).all (fun q ↦ (List.finRange 16).all (fun r ↦
      let m := 16 * q.1 + r.1
      !(pop9 m == 5) || (List.finRange 126).any (fun j ↦ s5Mask j == m))) = true := by
  decide

private lemma all_pop9_eq4 :
    (List.finRange 32).all (fun q ↦ (List.finRange 16).all (fun r ↦
      let m := 16 * q.1 + r.1
      !(pop9 m == 4) || (List.finRange 126).any (fun i ↦ s4Mask i == m))) = true := by
  decide

lemma forall_card_five_exists_s5Set (E : Finset (Fin 9)) (hE : E.card = 5) :
    ∃ j : Fin 126, s5Set j = E := by
  let b : Fin 9 → Bool := fun v ↦ decide (v ∈ E)
  have hspec := bitVecSum_spec b
  let m : ℕ := bitVecSum b
  have hm_lt : m < 512 := by simpa using hspec.1
  have hmask : maskToFinset 9 m = E := by
    ext v
    simp only [mem_maskToFinset, m, hspec.2 v, b, decide_eq_true_eq]
  have hpop : pop9 m = 5 := by rw [pop9_eq_card, hmask, hE]
  have hqr := List.all_eq_true.mp (List.all_eq_true.mp all_pop9_eq5
    ⟨m / 16, by omega⟩ (List.mem_finRange _))
    ⟨m % 16, Nat.mod_lt _ (by omega)⟩ (List.mem_finRange _)
  have hm_eq : 16 * (m / 16) + m % 16 = m := by omega
  simp only [hm_eq, hpop, beq_self_eq_true, Bool.not_true, Bool.false_or,
    List.any_eq_true, beq_iff_eq] at hqr
  rcases hqr with ⟨j, _, hj⟩
  exact ⟨j, by simpa [s5Set, hj] using hmask⟩

lemma forall_card_four_exists_s4Set (S : Finset (Fin 9)) (hS : S.card = 4) :
    ∃ i : Fin 126, s4Set i = S := by
  let b : Fin 9 → Bool := fun v ↦ decide (v ∈ S)
  have hspec := bitVecSum_spec b
  let m : ℕ := bitVecSum b
  have hm_lt : m < 512 := by simpa using hspec.1
  have hmask : maskToFinset 9 m = S := by
    ext v
    simp only [mem_maskToFinset, m, hspec.2 v, b, decide_eq_true_eq]
  have hpop : pop9 m = 4 := by rw [pop9_eq_card, hmask, hS]
  have hqr := List.all_eq_true.mp (List.all_eq_true.mp all_pop9_eq4
    ⟨m / 16, by omega⟩ (List.mem_finRange _))
    ⟨m % 16, Nat.mod_lt _ (by omega)⟩ (List.mem_finRange _)
  have hm_eq : 16 * (m / 16) + m % 16 = m := by omega
  simp only [hm_eq, hpop, beq_self_eq_true, Bool.not_true, Bool.false_or,
    List.any_eq_true, beq_iff_eq] at hqr
  rcases hqr with ⟨i, _, hi⟩
  exact ⟨i, by simpa [s4Set, hi] using hmask⟩

lemma vMem5_iff_mem_s5Set {j : Fin 126} {v : Fin 9} :
    vMem5 j v = true ↔ v ∈ s5Set j := by
  simp [vMem5, s5Set, mem_maskToFinset]

lemma s4Sub5_iff_subset {i j : Fin 126} : s4Sub5 i j = true ↔ s4Set i ⊆ s5Set j := by
  rw [s4Sub5, beq_iff_eq, Finset.subset_iff]
  constructor
  · intro h v hv
    have h1 : (s4Mask i).testBit v.1 = true := (mem_maskToFinset.mp hv)
    have h2 : (s4Mask i &&& s5Mask j).testBit v.1 = true := h.symm ▸ h1
    rw [Nat.testBit_and, Bool.and_eq_true] at h2
    exact mem_maskToFinset.mpr h2.2
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and]
    by_cases hk : k < 9
    · cases hb : (s4Mask i).testBit k
      · simp
      · have hv : (⟨k, hk⟩ : Fin 9) ∈ s4Set i := mem_maskToFinset.mpr hb
        have hv' : (⟨k, hk⟩ : Fin 9) ∈ s5Set j := h hv
        simp [mem_maskToFinset.mp hv']
    · have hk9 : 9 ≤ k := Nat.le_of_not_lt hk
      have hpow : 512 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk9
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (s4Mask_lt i) hpow), Bool.false_and]

lemma inN0_iff_s5Set {j : Fin 126} :
    inN0 j = true ↔ (0 : Fin 9) ∉ s5Set j ∧ (1 : Fin 9) ∉ s5Set j ∧ (2 : Fin 9) ∉ s5Set j := by
  rw [inN0, beq_iff_eq]
  simp only [s5Set, mem_maskToFinset, Bool.not_eq_true]
  have ht7 : Nat.testBit 7 0 = true ∧ Nat.testBit 7 1 = true ∧ Nat.testBit 7 2 = true := by decide
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · have := congrArg (·.testBit 0) h
      simpa [Nat.testBit_and, ht7.1] using this
    · have := congrArg (·.testBit 1) h
      simpa [Nat.testBit_and, ht7.2.1] using this
    · have := congrArg (·.testBit 2) h
      simpa [Nat.testBit_and, ht7.2.2] using this
  · rintro ⟨h0, h1, h2⟩
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, Nat.zero_testBit]
    rcases Nat.lt_or_ge k 3 with hk | hk
    · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> simp_all
    · have h7 : (7 : ℕ) < 2 ^ k :=
        lt_of_lt_of_le (by decide : 7 < 2 ^ 3) (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk)
      rw [Nat.testBit_lt_two_pow h7, Bool.and_false]

lemma inC4_iff_s5Set {j : Fin 126} :
    inC4 j = true ↔ ((s5Set j).filter fun v : Fin 9 ↦ v.1 < 5).card = 4 := by
  have hfilt : ((s5Set j).filter fun v : Fin 9 ↦ v.1 < 5) =
      Finset.univ.filter fun v : Fin 9 ↦ v ∈ s5Set j ∧ v.1 < 5 := by
    ext v; simp
  have hbt : ∀ b : Bool, (if b = true then 1 else 0) = b.toNat := fun b ↦ by cases b <;> rfl
  have hcard : ((s5Set j).filter fun v : Fin 9 ↦ v.1 < 5).card =
      ((s5Mask j).testBit 0).toNat + ((s5Mask j).testBit 1).toNat +
      ((s5Mask j).testBit 2).toNat + ((s5Mask j).testBit 3).toNat +
      ((s5Mask j).testBit 4).toNat := by
    rw [hfilt, Finset.card_filter, Fin.sum_univ_def,
      show List.finRange 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] from rfl]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      s5Set, mem_maskToFinset]
    change (if (s5Mask j).testBit 0 = true ∧ 0 < 5 then 1 else 0) +
      ((if (s5Mask j).testBit 1 = true ∧ 1 < 5 then 1 else 0) +
      ((if (s5Mask j).testBit 2 = true ∧ 2 < 5 then 1 else 0) +
      ((if (s5Mask j).testBit 3 = true ∧ 3 < 5 then 1 else 0) +
      ((if (s5Mask j).testBit 4 = true ∧ 4 < 5 then 1 else 0) +
      ((if (s5Mask j).testBit 5 = true ∧ 5 < 5 then 1 else 0) +
      ((if (s5Mask j).testBit 6 = true ∧ 6 < 5 then 1 else 0) +
      ((if (s5Mask j).testBit 7 = true ∧ 7 < 5 then 1 else 0) +
      (if (s5Mask j).testBit 8 = true ∧ 8 < 5 then 1 else 0)))))))) = _
    simp only [show (0 < 5 ↔ True) by decide, show (1 < 5 ↔ True) by decide,
      show (2 < 5 ↔ True) by decide, show (3 < 5 ↔ True) by decide,
      show (4 < 5 ↔ True) by decide, show (5 < 5 ↔ False) by decide,
      show (6 < 5 ↔ False) by decide, show (7 < 5 ↔ False) by decide,
      show (8 < 5 ↔ False) by decide, and_true, and_false, ↓reduceIte, add_zero, hbt]
    ring
  rw [inC4, beq_iff_eq, hcard]

lemma inPair8_iff_s5Set {j : Fin 126} {v : Fin 9} :
    inPair8 j v = true ↔ (8 : Fin 9) ∈ s5Set j ∧ v ∈ s5Set j := by
  simp [inPair8, vMem5_iff_mem_s5Set]

private lemma b16Get_def (b : B16 ℕ) (r : ℕ) : b16Get b r =
    match r with
    | 0 => b.x0 | 1 => b.x1 | 2 => b.x2 | 3 => b.x3
    | 4 => b.x4 | 5 => b.x5 | 6 => b.x6 | 7 => b.x7
    | 8 => b.x8 | 9 => b.x9 | 10 => b.x10 | 11 => b.x11
    | 12 => b.x12 | 13 => b.x13 | 14 => b.x14 | _ => b.x15 := rfl

private lemma b8Get_def {α : Type} (t : B8 (B16 α)) (j : ℕ) : b8Get t j =
    b16Get (match j / 16 with
      | 0 => t.b0 | 1 => t.b1 | 2 => t.b2 | 3 => t.b3
      | 4 => t.b4 | 5 => t.b5 | 6 => t.b6 | _ => t.b7) (j % 16) := rfl

private lemma colTerms_def (wp wn l u : ℕ) :
    colTerms wp wn l u = if wn ≤ wp then ((wp - wn) * l, 0) else (0, (wn - wp) * u) := rfl

private lemma addP_def (a b : ℕ × ℕ) : addP a b = (a.1 + b.1, a.2 + b.2) := rfl

private lemma b16Get_b16Set (b : B16 ℕ) (r r' : Fin 16) (v : ℕ) :
    b16Get (b16Set b r.1 v) r'.1 = if r' = r then v else b16Get b r'.1 := by
  fin_cases r <;> fin_cases r' <;> rfl

private def b8Blk (t : B8 (B16 ℕ)) (q : Fin 8) : B16 ℕ :=
  match q.1 with
  | 0 => t.b0 | 1 => t.b1 | 2 => t.b2 | 3 => t.b3
  | 4 => t.b4 | 5 => t.b5 | 6 => t.b6 | _ => t.b7

private lemma b8Get_eq_b16Get (t : B8 (B16 ℕ)) (j : ℕ) (hj : j < 128) :
    b8Get t j = b16Get (b8Blk t ⟨j / 16, by omega⟩) (j % 16) := by
  have hq : j / 16 = 0 ∨ j / 16 = 1 ∨ j / 16 = 2 ∨ j / 16 = 3 ∨
      j / 16 = 4 ∨ j / 16 = 5 ∨ j / 16 = 6 ∨ j / 16 = 7 := by omega
  rcases hq with h | h | h | h | h | h | h | h <;> simp [b8Get_def, b8Blk, h]

private lemma b8Blk_b8Set_aux (t : B8 (B16 ℕ)) (q q' : Fin 8) (r v : ℕ) :
    b8Blk (match q.1 with
      | 0 => { t with b0 := b16Set t.b0 r v } | 1 => { t with b1 := b16Set t.b1 r v }
      | 2 => { t with b2 := b16Set t.b2 r v } | 3 => { t with b3 := b16Set t.b3 r v }
      | 4 => { t with b4 := b16Set t.b4 r v } | 5 => { t with b5 := b16Set t.b5 r v }
      | 6 => { t with b6 := b16Set t.b6 r v } | _ => { t with b7 := b16Set t.b7 r v }) q' =
      if q' = q then b16Set (b8Blk t q) r v else b8Blk t q' := by
  fin_cases q <;> fin_cases q' <;> rfl

private lemma b8Get_b8Set (t : B8 (B16 ℕ)) (j j' : ℕ) (hj : j < 128) (hj' : j' < 128) (v : ℕ) :
    b8Get (b8Set t j v) j' = if j' = j then v else b8Get t j' := by
  rw [b8Get_eq_b16Get _ j' hj', b8Get_eq_b16Get t j' hj']
  have hblk := b8Blk_b8Set_aux t ⟨j / 16, by omega⟩ ⟨j' / 16, by omega⟩ (j % 16) v
  change b16Get (b8Blk (match j / 16 with
    | 0 => { t with b0 := b16Set t.b0 (j % 16) v }
    | 1 => { t with b1 := b16Set t.b1 (j % 16) v }
    | 2 => { t with b2 := b16Set t.b2 (j % 16) v }
    | 3 => { t with b3 := b16Set t.b3 (j % 16) v }
    | 4 => { t with b4 := b16Set t.b4 (j % 16) v }
    | 5 => { t with b5 := b16Set t.b5 (j % 16) v }
    | 6 => { t with b6 := b16Set t.b6 (j % 16) v }
    | _ => { t with b7 := b16Set t.b7 (j % 16) v }) ⟨j' / 16, by omega⟩) (j' % 16) = _
  rw [hblk]
  split_ifs with hqq hjj₁ hjj₂
  · have hr := b16Get_b16Set (b8Blk t ⟨j / 16, by omega⟩)
      ⟨j % 16, Nat.mod_lt _ (by omega)⟩ ⟨j' % 16, Nat.mod_lt _ (by omega)⟩ v
    simp only [Fin.ext_iff] at hr hqq
    rw [hr]
    split_ifs with hrr
    · rfl
    · exfalso; apply hrr; omega
  · have hr := b16Get_b16Set (b8Blk t ⟨j / 16, by omega⟩)
      ⟨j % 16, Nat.mod_lt _ (by omega)⟩ ⟨j' % 16, Nat.mod_lt _ (by omega)⟩ v
    rw [hr]
    split_ifs with hrr
    · exfalso; apply hjj₁
      have h1 := congrArg Fin.val hqq
      have h2 := congrArg Fin.val hrr
      dsimp at h1 h2; omega
    · rw [hqq]
  · exfalso; subst hjj₂; exact absurd rfl hqq
  · rfl

private lemma v9Get_v9Set (a : V9) (i i' : Fin 9) (v : ℕ) :
    v9Get (v9Set a i.1 v) i'.1 = if i' = i then v else v9Get a i'.1 := by
  fin_cases i <;> fin_cases i' <;> rfl

private def colDiff (wp wn l u : ℕ) : ℤ :=
  ((colTerms wp wn l u).1 : ℤ) - (colTerms wp wn l u).2

private lemma colDiff_le {wp wn l u x : ℕ} (hlx : l ≤ x) (hxu : x ≤ u) :
    colDiff wp wn l u ≤ ((wp : ℤ) - wn) * x := by
  simp only [colDiff, colTerms_def]
  split_ifs with h
  · have : ((wp - wn : ℕ) : ℤ) = (wp : ℤ) - wn := Int.ofNat_sub h
    simp only [Nat.cast_mul, Nat.cast_zero, sub_zero, this]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hlx) (by omega)
  · have hlt : wp ≤ wn := by omega
    have : ((wn - wp : ℕ) : ℤ) = (wn : ℤ) - wp := Int.ofNat_sub hlt
    simp only [Nat.cast_mul, Nat.cast_zero, zero_sub, this]
    have hm : ((wn : ℤ) - wp) * x ≤ ((wn : ℤ) - wp) * u :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hxu) (by omega)
    linarith

private lemma addP_diff (a b : ℕ × ℕ) :
    ((addP a b).1 : ℤ) - (addP a b).2 = ((a.1 : ℤ) - a.2) + ((b.1 : ℤ) - b.2) := by
  simp [addP_def]; ring

private def wpJ (yS4 : B8 (B16 ℕ)) (ysp yn0p yc4 : ℕ) (yvp y8p : V9) (j : ℕ) : ℕ :=
  let info := b8Get jInfoTable j
  let vsum := v9Get yvp info.v0.1 + v9Get yvp info.v1.1 + v9Get yvp info.v2.1 +
    v9Get yvp info.v3.1 + v9Get yvp info.v4.1 + ysp
  let w0 := if info.inN0 then vsum + yn0p else vsum
  let w1 := if info.inC4 then w0 + yc4 else w0
  let w2 := if info.has8 then
    w1 + v9Get y8p info.v0.1 + v9Get y8p info.v1.1 +
      v9Get y8p info.v2.1 + v9Get y8p info.v3.1
    else w1
  w2 + b8Get yS4 info.s0.1 + b8Get yS4 info.s1.1 + b8Get yS4 info.s2.1 +
    b8Get yS4 info.s3.1 + b8Get yS4 info.s4.1

private def wnJ (ysn yn0n : ℕ) (yvn y8n : V9) (j : ℕ) : ℕ :=
  let info := b8Get jInfoTable j
  let vsum := v9Get yvn info.v0.1 + v9Get yvn info.v1.1 + v9Get yvn info.v2.1 +
    v9Get yvn info.v3.1 + v9Get yvn info.v4.1 + ysn
  let w0 := if info.inN0 then vsum + yn0n else vsum
  if info.has8 then
    w0 + v9Get y8n info.v0.1 + v9Get y8n info.v1.1 +
      v9Get y8n info.v2.1 + v9Get y8n info.v3.1
  else w0

private lemma sum_fin16_tree (f : Fin 16 → ℤ) :
    ((((f 0 + f 1) + (f 2 + f 3)) + ((f 4 + f 5) + (f 6 + f 7))) +
      (((f 8 + f 9) + (f 10 + f 11)) + ((f 12 + f 13) + (f 14 + f 15)))) =
      ∑ k : Fin 16, f k := by
  rw [Fin.sum_univ_def,
    show List.finRange 16 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] from rfl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  ring

private lemma sum_fin14_tree (f : Fin 14 → ℤ) :
    (((f 0 + (f 1 + f 2)) + ((f 3 + f 4) + (f 5 + f 6))) +
      ((f 7 + (f 8 + f 9)) + ((f 10 + f 11) + (f 12 + f 13)))) =
      ∑ k : Fin 14, f k := by
  rw [Fin.sum_univ_def,
    show List.finRange 14 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] from rfl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  ring

private lemma dotBlk0_diff (yS4 : B8 (B16 ℕ)) (lb ub : B16 ℕ) (ysp ysn yn0p yn0n yc4 : ℕ)
    (yvp yvn y8p y8n : V9) :
    ((dotBlk0 yS4 lb ub ysp ysn yvp yvn yc4).1 : ℤ) -
      (dotBlk0 yS4 lb ub ysp ysn yvp yvn yc4).2 =
        ∑ k : Fin 16, colDiff (wpJ yS4 ysp yn0p yc4 yvp y8p k.1)
          (wnJ ysn yn0n yvn y8n k.1) (b16Get lb k.1) (b16Get ub k.1) := by
  rw [← sum_fin16_tree]
  erw [addP_diff]
  simp only [addP_diff]
  rfl

private lemma dotBlk1_diff (yS4 : B8 (B16 ℕ)) (lb ub : B16 ℕ) (ysp ysn yn0p yn0n yc4 : ℕ)
    (yvp yvn y8p y8n : V9) :
    ((dotBlk1 yS4 lb ub ysp ysn yvp yvn yc4).1 : ℤ) -
      (dotBlk1 yS4 lb ub ysp ysn yvp yvn yc4).2 =
        ∑ k : Fin 16, colDiff (wpJ yS4 ysp yn0p yc4 yvp y8p (16 + k.1))
          (wnJ ysn yn0n yvn y8n (16 + k.1)) (b16Get lb k.1) (b16Get ub k.1) := by
  rw [← sum_fin16_tree]
  erw [addP_diff]
  simp only [addP_diff]
  rfl

private lemma dotBlk2_diff (yS4 : B8 (B16 ℕ)) (lb ub : B16 ℕ) (ysp ysn yn0p yn0n yc4 : ℕ)
    (yvp yvn y8p y8n : V9) :
    ((dotBlk2 yS4 lb ub ysp ysn yvp yvn).1 : ℤ) -
      (dotBlk2 yS4 lb ub ysp ysn yvp yvn).2 =
        ∑ k : Fin 16, colDiff (wpJ yS4 ysp yn0p yc4 yvp y8p (32 + k.1))
          (wnJ ysn yn0n yvn y8n (32 + k.1)) (b16Get lb k.1) (b16Get ub k.1) := by
  rw [← sum_fin16_tree]
  erw [addP_diff]
  simp only [addP_diff]
  rfl

private lemma dotBlk3_diff (yS4 : B8 (B16 ℕ)) (lb ub : B16 ℕ) (ysp ysn yn0p yn0n yc4 : ℕ)
    (yvp yvn y8p y8n : V9) :
    ((dotBlk3 yS4 lb ub ysp ysn yvp yvn yn0p yn0n yc4 y8p y8n).1 : ℤ) -
      (dotBlk3 yS4 lb ub ysp ysn yvp yvn yn0p yn0n yc4 y8p y8n).2 =
        ∑ k : Fin 16, colDiff (wpJ yS4 ysp yn0p yc4 yvp y8p (48 + k.1))
          (wnJ ysn yn0n yvn y8n (48 + k.1)) (b16Get lb k.1) (b16Get ub k.1) := by
  rw [← sum_fin16_tree]
  erw [addP_diff]
  simp only [addP_diff]
  rfl

private lemma dotBlk4_diff (yS4 : B8 (B16 ℕ)) (lb ub : B16 ℕ) (ysp ysn yn0p yn0n yc4 : ℕ)
    (yvp yvn y8p y8n : V9) :
    ((dotBlk4 yS4 lb ub ysp ysn yvp yvn y8p y8n).1 : ℤ) -
      (dotBlk4 yS4 lb ub ysp ysn yvp yvn y8p y8n).2 =
        ∑ k : Fin 16, colDiff (wpJ yS4 ysp yn0p yc4 yvp y8p (64 + k.1))
          (wnJ ysn yn0n yvn y8n (64 + k.1)) (b16Get lb k.1) (b16Get ub k.1) := by
  rw [← sum_fin16_tree]
  erw [addP_diff]
  simp only [addP_diff]
  rfl

private lemma dotBlk5_diff (yS4 : B8 (B16 ℕ)) (lb ub : B16 ℕ) (ysp ysn yn0p yn0n yc4 : ℕ)
    (yvp yvn y8p y8n : V9) :
    ((dotBlk5 yS4 lb ub ysp ysn yvp yvn yn0p yn0n y8p y8n).1 : ℤ) -
      (dotBlk5 yS4 lb ub ysp ysn yvp yvn yn0p yn0n y8p y8n).2 =
        ∑ k : Fin 16, colDiff (wpJ yS4 ysp yn0p yc4 yvp y8p (80 + k.1))
          (wnJ ysn yn0n yvn y8n (80 + k.1)) (b16Get lb k.1) (b16Get ub k.1) := by
  rw [← sum_fin16_tree]
  erw [addP_diff]
  simp only [addP_diff]
  rfl

private lemma dotBlk6_diff (yS4 : B8 (B16 ℕ)) (lb ub : B16 ℕ) (ysp ysn yn0p yn0n yc4 : ℕ)
    (yvp yvn y8p y8n : V9) :
    ((dotBlk6 yS4 lb ub ysp ysn yvp yvn yn0p yn0n y8p y8n).1 : ℤ) -
      (dotBlk6 yS4 lb ub ysp ysn yvp yvn yn0p yn0n y8p y8n).2 =
        ∑ k : Fin 16, colDiff (wpJ yS4 ysp yn0p yc4 yvp y8p (96 + k.1))
          (wnJ ysn yn0n yvn y8n (96 + k.1)) (b16Get lb k.1) (b16Get ub k.1) := by
  rw [← sum_fin16_tree]
  erw [addP_diff]
  simp only [addP_diff]
  rfl

private lemma dotBlk7_diff (yS4 : B8 (B16 ℕ)) (lb ub : B16 ℕ) (ysp ysn yn0p yn0n yc4 : ℕ)
    (yvp yvn y8p y8n : V9) :
    ((dotBlk7 yS4 lb ub ysp ysn yvp yvn yn0p yn0n y8p y8n).1 : ℤ) -
      (dotBlk7 yS4 lb ub ysp ysn yvp yvn yn0p yn0n y8p y8n).2 =
        ∑ k : Fin 14, colDiff (wpJ yS4 ysp yn0p yc4 yvp y8p (112 + k.1))
          (wnJ ysn yn0n yvn y8n (112 + k.1)) (b16Get lb k.1) (b16Get ub k.1) := by
  rw [← sum_fin14_tree]
  erw [addP_diff]
  simp only [addP_diff]
  rfl

private lemma b8Get_blk0 (t : B8 (B16 ℕ)) (k : Fin 16) : b16Get t.b0 k.1 = b8Get t k.1 := by
  fin_cases k <;> rfl
private lemma b8Get_blk1 (t : B8 (B16 ℕ)) (k : Fin 16) : b16Get t.b1 k.1 = b8Get t (16 + k.1) := by
  fin_cases k <;> rfl
private lemma b8Get_blk2 (t : B8 (B16 ℕ)) (k : Fin 16) : b16Get t.b2 k.1 = b8Get t (32 + k.1) := by
  fin_cases k <;> rfl
private lemma b8Get_blk3 (t : B8 (B16 ℕ)) (k : Fin 16) : b16Get t.b3 k.1 = b8Get t (48 + k.1) := by
  fin_cases k <;> rfl
private lemma b8Get_blk4 (t : B8 (B16 ℕ)) (k : Fin 16) : b16Get t.b4 k.1 = b8Get t (64 + k.1) := by
  fin_cases k <;> rfl
private lemma b8Get_blk5 (t : B8 (B16 ℕ)) (k : Fin 16) : b16Get t.b5 k.1 = b8Get t (80 + k.1) := by
  fin_cases k <;> rfl
private lemma b8Get_blk6 (t : B8 (B16 ℕ)) (k : Fin 16) : b16Get t.b6 k.1 = b8Get t (96 + k.1) := by
  fin_cases k <;> rfl
private lemma b8Get_blk7 (t : B8 (B16 ℕ)) (k : Fin 14) : b16Get t.b7 k.1 = b8Get t (112 + k.1) := by
  fin_cases k <;> rfl

private lemma sum_fin_eq_sum_range {n : ℕ} {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    (∑ k : Fin n, f k.1) = ∑ k ∈ Finset.range n, f k :=
  Finset.sum_bij (fun k _ ↦ k.1) (fun k _ ↦ Finset.mem_range.mpr k.2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun k hk ↦ ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

private lemma dotAll_diff (yS4 lb ub : B8 (B16 ℕ)) (ysp ysn yn0p yn0n yc4 : ℕ)
    (yvp yvn y8p y8n : V9) :
    ((dotAll yS4 lb ub ysp ysn yn0p yn0n yc4 yvp yvn y8p y8n).1 : ℤ) -
      (dotAll yS4 lb ub ysp ysn yn0p yn0n yc4 yvp yvn y8p y8n).2 =
        ∑ j : Fin 126, colDiff (wpJ yS4 ysp yn0p yc4 yvp y8p j.1)
          (wnJ ysn yn0n yvn y8n j.1) (b8Get lb j.1) (b8Get ub j.1) := by
  erw [addP_diff]
  simp only [addP_diff]
  rw [dotBlk0_diff yS4 lb.b0 ub.b0 ysp ysn yn0p yn0n yc4 yvp yvn y8p y8n,
    dotBlk1_diff yS4 lb.b1 ub.b1 ysp ysn yn0p yn0n yc4 yvp yvn y8p y8n,
    dotBlk2_diff yS4 lb.b2 ub.b2 ysp ysn yn0p yn0n yc4 yvp yvn y8p y8n,
    dotBlk3_diff yS4 lb.b3 ub.b3 ysp ysn yn0p yn0n yc4 yvp yvn y8p y8n,
    dotBlk4_diff yS4 lb.b4 ub.b4 ysp ysn yn0p yn0n yc4 yvp yvn y8p y8n,
    dotBlk5_diff yS4 lb.b5 ub.b5 ysp ysn yn0p yn0n yc4 yvp yvn y8p y8n,
    dotBlk6_diff yS4 lb.b6 ub.b6 ysp ysn yn0p yn0n yc4 yvp yvn y8p y8n,
    dotBlk7_diff yS4 lb.b7 ub.b7 ysp ysn yn0p yn0n yc4 yvp yvn y8p y8n]
  simp_rw [b8Get_blk0, b8Get_blk1, b8Get_blk2, b8Get_blk3,
    b8Get_blk4, b8Get_blk5, b8Get_blk6, b8Get_blk7]
  let g : ℕ → ℤ := fun j ↦
    colDiff (wpJ yS4 ysp yn0p yc4 yvp y8p j) (wnJ ysn yn0n yvn y8n j) (b8Get lb j) (b8Get ub j)
  rw [sum_fin_eq_sum_range (f := fun x ↦ g x),
    sum_fin_eq_sum_range (f := fun x ↦ g (16 + x)),
    sum_fin_eq_sum_range (f := fun x ↦ g (32 + x)),
    sum_fin_eq_sum_range (f := fun x ↦ g (48 + x)),
    sum_fin_eq_sum_range (f := fun x ↦ g (64 + x)),
    sum_fin_eq_sum_range (f := fun x ↦ g (80 + x)),
    sum_fin_eq_sum_range (f := fun x ↦ g (96 + x)),
    sum_fin_eq_sum_range (f := fun x ↦ g (112 + x)),
    sum_fin_eq_sum_range (n := 126) (f := fun x ↦ g x)]
  have h01 : ∀ (f : ℕ → ℤ),
      (∑ x ∈ range 16, f x) + ∑ x ∈ range 16, f (16 + x) = ∑ x ∈ range 32, f x := fun f ↦ by
    rw [show (32 : ℕ) = 16 + 16 by decide, Finset.sum_range_add]
  have h23 : ∀ (f : ℕ → ℤ),
      (∑ x ∈ range 16, f (32 + x)) + ∑ x ∈ range 16, f (48 + x) =
        ∑ x ∈ range 32, f (32 + x) := fun f ↦ by
    rw [show (32 : ℕ) = 16 + 16 by decide, Finset.sum_range_add]
    simp_rw [show ∀ x, 32 + (16 + x) = 48 + x by intro x; omega]
  have h45 : ∀ (f : ℕ → ℤ),
      (∑ x ∈ range 16, f (64 + x)) + ∑ x ∈ range 16, f (80 + x) =
        ∑ x ∈ range 32, f (64 + x) := fun f ↦ by
    rw [show (32 : ℕ) = 16 + 16 by decide, Finset.sum_range_add]
    simp_rw [show ∀ x, 64 + (16 + x) = 80 + x by intro x; omega]
  have h67 : ∀ (f : ℕ → ℤ),
      (∑ x ∈ range 16, f (96 + x)) + ∑ x ∈ range 14, f (112 + x) =
        ∑ x ∈ range 30, f (96 + x) := fun f ↦ by
    rw [show (30 : ℕ) = 16 + 14 by decide, Finset.sum_range_add]
    simp_rw [show ∀ x, 96 + (16 + x) = 112 + x by intro x; omega]
  rw [h01, h23, h45, h67]
  have h03 : ∀ (f : ℕ → ℤ),
      (∑ x ∈ range 32, f x) + ∑ x ∈ range 32, f (32 + x) = ∑ x ∈ range 64, f x := fun f ↦ by
    rw [show (64 : ℕ) = 32 + 32 by decide, Finset.sum_range_add]
  have h47 : ∀ (f : ℕ → ℤ),
      (∑ x ∈ range 32, f (64 + x)) + ∑ x ∈ range 30, f (96 + x) =
        ∑ x ∈ range 62, f (64 + x) := fun f ↦ by
    rw [show (62 : ℕ) = 32 + 30 by decide, Finset.sum_range_add]
    simp_rw [show ∀ x, 64 + (32 + x) = 96 + x by intro x; omega]
  rw [h03, h47]
  rw [show (126 : ℕ) = 64 + 62 by decide, Finset.sum_range_add]

private lemma jInfo_v_spec (j : Fin 126) :
    let info := b8Get jInfoTable j.1
    info.v0 < info.v1 ∧ info.v1 < info.v2 ∧ info.v2 < info.v3 ∧ info.v3 < info.v4 ∧
    (∀ v : Fin 9, vMem5 j v =
      (v == info.v0 || v == info.v1 || v == info.v2 || v == info.v3 || v == info.v4)) ∧
    info.inN0 = inN0 j ∧ info.inC4 = inC4 j ∧ info.has8 = vMem5 j 8 ∧
    (info.has8 = true → info.v4 = 8) := by
  revert j; decide

private def checkJInfoS5 (j : Fin 126) : Bool :=
  let info := b8Get jInfoTable j.1
  (info.s0 < info.s1) && (info.s1 < info.s2) && (info.s2 < info.s3) && (info.s3 < info.s4) &&
  s4Sub5 info.s0 j && s4Sub5 info.s1 j && s4Sub5 info.s2 j && s4Sub5 info.s3 j && s4Sub5 info.s4 j

private lemma checkJInfoS5_all : (List.finRange 126).all checkJInfoS5 = true := by
  decide

lemma s4Set_card (i : Fin 126) : (s4Set i).card = 4 := by
  have hs := List.all_eq_true.mp s4Mask_pop9_all i (List.mem_finRange i)
  rw [s4Set, ← pop9_eq_card, beq_iff_eq.mp hs]

lemma s5Set_card (j : Fin 126) : (s5Set j).card = 5 := by
  have hs := List.all_eq_true.mp s5Mask_pop9_all j (List.mem_finRange j)
  rw [s5Set, ← pop9_eq_card, beq_iff_eq.mp hs]

lemma s5Set_zero : s5Set 0 = {0, 1, 2, 3, 4} := by
  have hm : s5Mask 0 = 31 := by decide
  ext v
  rw [s5Set, hm, mem_maskToFinset]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  fin_cases v <;> decide

private lemma jInfo_s_spec (j : Fin 126) :
    let info := b8Get jInfoTable j.1
    info.s0 < info.s1 ∧ info.s1 < info.s2 ∧ info.s2 < info.s3 ∧ info.s3 < info.s4 ∧
    (∀ i : Fin 126, s4Sub5 i j =
      (i == info.s0 || i == info.s1 || i == info.s2 || i == info.s3 || i == info.s4)) := by
  have hj := List.all_eq_true.mp checkJInfoS5_all j (List.mem_finRange j)
  simp only [checkJInfoS5, Bool.and_eq_true, decide_eq_true_eq] at hj
  rcases hj with ⟨⟨⟨⟨⟨⟨⟨⟨h01, h12⟩, h23⟩, h34⟩, hs0⟩, hs1⟩, hs2⟩, hs3⟩, hs4⟩
  refine ⟨h01, h12, h23, h34, fun i ↦ ?_⟩
  set info := b8Get jInfoTable j.1
  let T : Finset (Finset (Fin 9)) :=
    {s4Set info.s0, s4Set info.s1, s4Set info.s2, s4Set info.s3, s4Set info.s4}
  have hTsub : T ⊆ (s5Set j).powersetCard 4 := by
    intro S hS
    simp only [Finset.mem_insert, Finset.mem_singleton, T] at hS
    rw [Finset.mem_powersetCard]
    rcases hS with rfl | rfl | rfl | rfl | rfl
    · exact ⟨s4Sub5_iff_subset.mp hs0, s4Set_card info.s0⟩
    · exact ⟨s4Sub5_iff_subset.mp hs1, s4Set_card info.s1⟩
    · exact ⟨s4Sub5_iff_subset.mp hs2, s4Set_card info.s2⟩
    · exact ⟨s4Sub5_iff_subset.mp hs3, s4Set_card info.s3⟩
    · exact ⟨s4Sub5_iff_subset.mp hs4, s4Set_card info.s4⟩
  have hTcard : T.card = 5 := by
    have hinj : ∀ a b : Fin 126, a < b → s4Set a ≠ s4Set b := fun a b hab h ↦ hab.ne (s4Set_inj h)
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simpa using hinj _ _ h34
    · simpa using ⟨hinj _ _ h23, hinj _ _ (h23.trans h34)⟩
    · simpa using ⟨hinj _ _ h12, hinj _ _ (h12.trans h23),
        hinj _ _ (h12.trans (h23.trans h34))⟩
    · simpa using ⟨hinj _ _ h01, hinj _ _ (h01.trans h12),
        hinj _ _ (h01.trans (h12.trans h23)),
        hinj _ _ (h01.trans (h12.trans (h23.trans h34)))⟩
  have hTeq : T = (s5Set j).powersetCard 4 := Finset.eq_of_subset_of_card_le hTsub (by
    rw [Finset.card_powersetCard, s5Set_card j, hTcard]; decide)
  by_cases hsub : s4Sub5 i j = true
  · have hiT : s4Set i ∈ T := by
      rw [hTeq, Finset.mem_powersetCard]
      exact ⟨s4Sub5_iff_subset.mp hsub, s4Set_card i⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, T] at hiT
    rcases hiT with h | h | h | h | h
    · have := s4Set_inj h; subst this; simp [hs0]
    · have := s4Set_inj h; subst this; simp [hs1]
    · have := s4Set_inj h; subst this; simp [hs2]
    · have := s4Set_inj h; subst this; simp [hs3]
    · have := s4Set_inj h; subst this; simp [hs4]
  · have hsf : s4Sub5 i j = false := Bool.eq_false_iff.mpr hsub
    rw [hsf]; symm
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · intro h; subst h; exact hsub hs0
    · intro h; subst h; exact hsub hs1
    · intro h; subst h; exact hsub hs2
    · intro h; subst h; exact hsub hs3
    · intro h; subst h; exact hsub hs4

private lemma sum_five_eq_filter {α : Type*} [Fintype α] [DecidableEq α] [LinearOrder α]
    (f : α → ℕ) (p : α → Bool) (a b c d e : α)
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e)
    (hp : ∀ x : α, p x = (x == a || x == b || x == c || x == d || x == e)) :
    (∑ x : α, if p x then f x else 0) = f a + f b + f c + f d + f e := by
  have hfilt : (Finset.univ.filter fun x ↦ p x = true) = {a, b, c, d, e} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hp x, Bool.or_eq_true, beq_iff_eq,
      Finset.mem_insert, Finset.mem_singleton]
    tauto
  rw [← Finset.sum_filter, hfilt]
  rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
    Finset.sum_singleton]
  · ring
  · simp [hde.ne]
  · simp [hcd.ne, (hcd.trans hde).ne]
  · simp [hbc.ne, (hbc.trans hcd).ne, (hbc.trans (hcd.trans hde)).ne]
  · simp [hab.ne, (hab.trans hbc).ne, (hab.trans (hbc.trans hcd)).ne,
      (hab.trans (hbc.trans (hcd.trans hde))).ne]

private lemma sum_pair8_eq_filter (f : V9) (j : Fin 126) :
    (∑ v : Fin 8, if inPair8 j v.castSucc then v9Get f v.1 else 0) =
      if (b8Get jInfoTable j.1).has8 then
        v9Get f (b8Get jInfoTable j.1).v0.1 + v9Get f (b8Get jInfoTable j.1).v1.1 +
          v9Get f (b8Get jInfoTable j.1).v2.1 + v9Get f (b8Get jInfoTable j.1).v3.1
      else 0 := by
  have h := jInfo_v_spec j
  set info := b8Get jInfoTable j.1
  by_cases h8 : info.has8 = true
  · simp only [h8, ↓reduceIte]
    have hv4 : info.v4 = 8 := h.2.2.2.2.2.2.2.2 h8
    have h8v : vMem5 j 8 = true := by rw [← h.2.2.2.2.2.2.2.1]; exact h8
    have hv0 : info.v0.1 < 8 := by
      have := h.1.trans (h.2.1.trans (h.2.2.1.trans h.2.2.2.1)); rw [hv4] at this; exact this
    have hv1 : info.v1.1 < 8 := by
      have := h.2.1.trans (h.2.2.1.trans h.2.2.2.1); rw [hv4] at this; exact this
    have hv2 : info.v2.1 < 8 := by
      have := h.2.2.1.trans h.2.2.2.1; rw [hv4] at this; exact this
    have hv3 : info.v3.1 < 8 := by
      have := h.2.2.2.1; rw [hv4] at this; exact this
    let w0 : Fin 8 := ⟨info.v0.1, hv0⟩
    let w1 : Fin 8 := ⟨info.v1.1, hv1⟩
    let w2 : Fin 8 := ⟨info.v2.1, hv2⟩
    let w3 : Fin 8 := ⟨info.v3.1, hv3⟩
    have hfilt : (Finset.univ.filter fun v : Fin 8 ↦ inPair8 j v.castSucc = true) =
        {w0, w1, w2, w3} := by
      ext v
      have h8val : info.v4.1 = 8 := congrArg Fin.val hv4
      have hvlt : v.1 < 8 := v.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, inPair8, h8v, Bool.true_and,
        h.2.2.2.2.1 v.castSucc, Bool.or_eq_true, beq_iff_eq, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff, Fin.val_castSucc, w0, w1, w2, w3, or_assoc]
      constructor
      · intro hv
        rcases hv with h0 | h1 | h2 | h3 | h4
        · exact Or.inl h0
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (Or.inl h2))
        · exact Or.inr (Or.inr (Or.inr h3))
        · exfalso; omega
      · intro hv
        rcases hv with h0 | h1 | h2 | h3
        · exact Or.inl h0
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (Or.inl h2))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
    rw [← Finset.sum_filter, hfilt]
    rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · simp only [w0, w1, w2, w3]; ring
    · simp only [Finset.mem_singleton, Fin.ext_iff, w2, w3]; have := h.2.2.1; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, w1, w2, w3]
      have := h.2.1; have := h.2.2.1; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, w0, w1, w2, w3]
      have := h.1; have := h.2.1; have := h.2.2.1; omega
  · have h8f : vMem5 j 8 = false := by
      rw [← h.2.2.2.2.2.2.2.1]; cases h' : info.has8 <;> simp_all
    simp [h8, inPair8, h8f]

private lemma wpJ_eq (yS4 : B8 (B16 ℕ)) (ysp yn0p yc4 : ℕ) (yvp y8p : V9) (j : Fin 126) :
    wpJ yS4 ysp yn0p yc4 yvp y8p j.1 =
      (∑ v : Fin 9, if vMem5 j v then v9Get yvp v.1 else 0) + ysp +
      (if inN0 j then yn0p else 0) + (if inC4 j then yc4 else 0) +
      (∑ v : Fin 8, if inPair8 j v.castSucc then v9Get y8p v.1 else 0) +
      (∑ i : Fin 126, if s4Sub5 i j then b8Get yS4 i.1 else 0) := by
  have hv := jInfo_v_spec j
  have hs := jInfo_s_spec j
  set info := b8Get jInfoTable j.1
  have h1 := sum_five_eq_filter (fun v : Fin 9 ↦ v9Get yvp v.1) (vMem5 j)
    info.v0 info.v1 info.v2 info.v3 info.v4 hv.1 hv.2.1 hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2.1
  have h2 := sum_five_eq_filter (fun i : Fin 126 ↦ b8Get yS4 i.1) (fun i ↦ s4Sub5 i j)
    info.s0 info.s1 info.s2 info.s3 info.s4 hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2
  have h3 := sum_pair8_eq_filter y8p j
  rw [h1, h2, h3, ← hv.2.2.2.2.2.1, ← hv.2.2.2.2.2.2.1]
  simp only [wpJ]
  cases info.inN0 <;> cases info.inC4 <;> cases info.has8 <;> simp <;> ring

private lemma wnJ_eq (ysn yn0n : ℕ) (yvn y8n : V9) (j : Fin 126) :
    wnJ ysn yn0n yvn y8n j.1 =
      (∑ v : Fin 9, if vMem5 j v then v9Get yvn v.1 else 0) + ysn +
      (if inN0 j then yn0n else 0) +
      (∑ v : Fin 8, if inPair8 j v.castSucc then v9Get y8n v.1 else 0) := by
  have hv := jInfo_v_spec j
  set info := b8Get jInfoTable j.1
  have h1 := sum_five_eq_filter (fun v : Fin 9 ↦ v9Get yvn v.1) (vMem5 j)
    info.v0 info.v1 info.v2 info.v3 info.v4 hv.1 hv.2.1 hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2.1
  have h3 := sum_pair8_eq_filter y8n j
  rw [h1, h3, ← hv.2.2.2.2.2.1]
  simp only [wnJ]
  cases info.inN0 <;> cases info.has8 <;> simp <;> ring

/-- Validity invariant linking a vector `x : Fin 126 → ℕ` to a `TreeState`. -/
@[expose] def StateValid (x : Fin 126 → ℕ) (st : TreeState) : Prop :=
  (∀ j : Fin 126, b8Get st.lb j.1 ≤ x j ∧ x j ≤ b8Get st.ub j.1) ∧
  (∀ v : Fin 9, v9Get st.degLo v.1 ≤ degX x v ∧ degX x v ≤ v9Get st.degHi v.1) ∧
  (st.n0Lo ≤ n0X x ∧ n0X x ≤ st.n0Hi) ∧
  (st.hasNondeg = true → ∀ v : Fin 9, 35 ≤ degX x v) ∧
  (st.c4le4 = true → c4X x ≤ 4) ∧
  (st.symMode = 1 →
    (∀ v : Fin 8, degX x v.succ ≤ degX x 0) ∧
    degX x 2 ≤ degX x 1 ∧ degX x 4 ≤ degX x 3 ∧ degX x 5 ≤ degX x 4 ∧
    degX x 7 ≤ degX x 6 ∧ degX x 8 ≤ degX x 7 ∧ degX x 6 ≤ degX x 3) ∧
  (st.symMode = 2 →
    (∀ v : Fin 8, degX x v.succ ≤ degX x 0) ∧
    degX x 2 ≤ degX x 1 ∧
    degX x 4 + degX x 7 ≤ degX x 3 + degX x 6 ∧
    degX x 5 + degX x 8 ≤ degX x 4 + degX x 7 ∧
    degX x 6 + degX x 7 + degX x 8 ≤ degX x 3 + degX x 4 + degX x 5) ∧
  (st.pair8 = true →
    (st.symMode = 1 ∨ st.symMode = 2) ∧
    pair8X x 1 ≤ pair8X x 0 ∧ pair8X x 2 ≤ pair8X x 1 ∧
    (st.symMode = 1 →
      pair8X x 4 ≤ pair8X x 3 ∧ pair8X x 5 ≤ pair8X x 4 ∧ pair8X x 7 ≤ pair8X x 6) ∧
    (st.symMode = 2 → pair8X x 4 ≤ pair8X x 3)) ∧
  st.symMode ≤ 2

private lemma sum_fin16_nat (f : ℕ → ℕ) :
    (∑ k : Fin 16, f k.1) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 +
      f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 := by
  rw [Fin.sum_univ_def, show List.finRange 16 =
    [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
     ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩,
     ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩,
     ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩] from rfl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  ring

private lemma sum_fin14_nat (f : ℕ → ℕ) :
    (∑ k : Fin 14, f k.1) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 +
      f 8 + f 9 + f 10 + f 11 + f 12 + f 13 := by
  rw [Fin.sum_univ_def, show List.finRange 14 =
    [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
     ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩,
     ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩,
     ⟨12, by decide⟩, ⟨13, by decide⟩] from rfl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  ring

private lemma sumB8_def (t : B8 (B16 ℕ)) :
    let s (b : B16 ℕ) :=
      ((b.x0 + b.x1) + (b.x2 + b.x3)) + ((b.x4 + b.x5) + (b.x6 + b.x7)) +
      (((b.x8 + b.x9) + (b.x10 + b.x11)) + ((b.x12 + b.x13) + (b.x14 + b.x15)))
    sumB8 t = ((s t.b0 + s t.b1) + (s t.b2 + s t.b3)) +
      ((s t.b4 + s t.b5) + (s t.b6 + s t.b7)) := rfl

private lemma sumB8_eq_sum_fin126 (t : B8 (B16 ℕ)) (hz : t.b7.x14 + t.b7.x15 = 0) :
    sumB8 t = ∑ i : Fin 126, b8Get t i.1 := by
  have hx14 : t.b7.x14 = 0 := by omega
  have hx15 : t.b7.x15 = 0 := by omega
  let sb (b : B16 ℕ) : ℕ :=
    ((b.x0 + b.x1) + (b.x2 + b.x3)) + ((b.x4 + b.x5) + (b.x6 + b.x7)) +
    (((b.x8 + b.x9) + (b.x10 + b.x11)) + ((b.x12 + b.x13) + (b.x14 + b.x15)))
  have hsb : ∀ b : B16 ℕ, sb b = ∑ k : Fin 16, b16Get b k.1 := fun b ↦ by
    rw [sum_fin16_nat (f := fun k ↦ b16Get b k)]; simp only [sb, b16Get_def]; ring
  have hsb14 : ∀ b : B16 ℕ, b.x14 = 0 → b.x15 = 0 → sb b = ∑ k : Fin 14, b16Get b k.1 :=
    fun b h4 h5 ↦ by
      rw [sum_fin14_nat (f := fun k ↦ b16Get b k)]; simp [sb, b16Get_def, h4, h5]; ring
  have hs0 : sumB8 t = sb t.b0 + sb t.b1 + sb t.b2 + sb t.b3 +
      sb t.b4 + sb t.b5 + sb t.b6 + sb t.b7 := by
    rw [sumB8_def]; dsimp only [sb]; ring
  rw [hs0, hsb, hsb, hsb, hsb, hsb, hsb, hsb, hsb14 t.b7 hx14 hx15]
  simp_rw [b8Get_blk0, b8Get_blk1, b8Get_blk2, b8Get_blk3,
    b8Get_blk4, b8Get_blk5, b8Get_blk6, b8Get_blk7]
  rw [sum_fin_eq_sum_range (f := fun x ↦ b8Get t x),
    sum_fin_eq_sum_range (f := fun x ↦ b8Get t (16 + x)),
    sum_fin_eq_sum_range (f := fun x ↦ b8Get t (32 + x)),
    sum_fin_eq_sum_range (f := fun x ↦ b8Get t (48 + x)),
    sum_fin_eq_sum_range (f := fun x ↦ b8Get t (64 + x)),
    sum_fin_eq_sum_range (f := fun x ↦ b8Get t (80 + x)),
    sum_fin_eq_sum_range (f := fun x ↦ b8Get t (96 + x)),
    sum_fin_eq_sum_range (f := fun x ↦ b8Get t (112 + x)),
    sum_fin_eq_sum_range (n := 126) (f := fun x ↦ b8Get t x)]
  have h01 : ∀ (f : ℕ → ℕ),
      (∑ x ∈ range 16, f x) + ∑ x ∈ range 16, f (16 + x) = ∑ x ∈ range 32, f x := fun f ↦ by
    rw [show (32 : ℕ) = 16 + 16 by decide, Finset.sum_range_add]
  have h23 : ∀ (f : ℕ → ℕ),
      (∑ x ∈ range 16, f (32 + x)) + ∑ x ∈ range 16, f (48 + x) =
        ∑ x ∈ range 32, f (32 + x) := fun f ↦ by
    rw [show (32 : ℕ) = 16 + 16 by decide, Finset.sum_range_add]
    simp_rw [show ∀ x, 32 + (16 + x) = 48 + x by intro x; omega]
  have h45 : ∀ (f : ℕ → ℕ),
      (∑ x ∈ range 16, f (64 + x)) + ∑ x ∈ range 16, f (80 + x) =
        ∑ x ∈ range 32, f (64 + x) := fun f ↦ by
    rw [show (32 : ℕ) = 16 + 16 by decide, Finset.sum_range_add]
    simp_rw [show ∀ x, 64 + (16 + x) = 80 + x by intro x; omega]
  have h67 : ∀ (f : ℕ → ℕ),
      (∑ x ∈ range 16, f (96 + x)) + ∑ x ∈ range 14, f (112 + x) =
        ∑ x ∈ range 30, f (96 + x) := fun f ↦ by
    rw [show (30 : ℕ) = 16 + 14 by decide, Finset.sum_range_add]
    simp_rw [show ∀ x, 96 + (16 + x) = 112 + x by intro x; omega]
  have h03 : ∀ (f : ℕ → ℕ),
      (∑ x ∈ range 32, f x) + ∑ x ∈ range 32, f (32 + x) = ∑ x ∈ range 64, f x := fun f ↦ by
    rw [show (64 : ℕ) = 32 + 32 by decide, Finset.sum_range_add]
  have h47 : ∀ (f : ℕ → ℕ),
      (∑ x ∈ range 32, f (64 + x)) + ∑ x ∈ range 30, f (96 + x) =
        ∑ x ∈ range 62, f (64 + x) := fun f ↦ by
    rw [show (62 : ℕ) = 32 + 30 by decide, Finset.sum_range_add]
    simp_rw [show ∀ x, 64 + (32 + x) = 96 + x by intro x; omega]
  have hall : ∀ (f : ℕ → ℕ),
      (∑ x ∈ range 64, f x) + ∑ x ∈ range 62, f (64 + x) = ∑ x ∈ range 126, f x := fun f ↦ by
    rw [show (126 : ℕ) = 64 + 62 by decide, Finset.sum_range_add]
  linarith [h01 (fun i ↦ b8Get t i), h23 (fun i ↦ b8Get t i), h45 (fun i ↦ b8Get t i),
    h67 (fun i ↦ b8Get t i), h03 (fun i ↦ b8Get t i), h47 (fun i ↦ b8Get t i),
    hall (fun i ↦ b8Get t i)]

private lemma sum_ite_mul_comm {α β : Type*} [Fintype α] [Fintype β]
    (p : α → β → Bool) (a : α → ℕ) (b : β → ℕ) :
    (∑ j : β, (∑ i : α, if p i j then (a i : ℤ) else 0) * (b j : ℤ)) =
      ∑ i : α, (a i : ℤ) * ∑ j : β, if p i j then (b j : ℤ) else 0 := by
  have hrw : ∀ j : β, (∑ i : α, if p i j then (a i : ℤ) else 0) * (b j : ℤ) =
      ∑ i : α, if p i j then (a i : ℤ) * (b j : ℤ) else 0 := fun j ↦ by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases p i j <;> simp
  simp_rw [hrw]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  cases p i j <;> simp

private lemma sum_v9_mul_degX (f : V9) (x : Fin 126 → ℕ) :
    (∑ j : Fin 126, (∑ v : Fin 9, if vMem5 j v then (v9Get f v.1 : ℤ) else 0) * (x j : ℤ)) =
      ∑ v : Fin 9, (v9Get f v.1 : ℤ) * (degX x v : ℤ) := by
  have hc := sum_ite_mul_comm (fun v j ↦ vMem5 j v) (fun v ↦ v9Get f v.1) x
  rw [hc]
  refine Finset.sum_congr rfl fun v _ ↦ congrArg ((v9Get f v.1 : ℤ) * ·) ?_
  simp only [degX, Nat.cast_sum, apply_ite (Nat.cast : ℕ → ℤ), Nat.cast_zero]

private lemma sum_v8_mul_pair8X (f : V9) (x : Fin 126 → ℕ) :
    (∑ j : Fin 126,
      (∑ v : Fin 8, if inPair8 j v.castSucc then (v9Get f v.1 : ℤ) else 0) * (x j : ℤ)) =
      ∑ v : Fin 8, (v9Get f v.1 : ℤ) * (pair8X x v.castSucc : ℤ) := by
  have hc := sum_ite_mul_comm (fun (v : Fin 8) j ↦ inPair8 j v.castSucc) (fun v ↦ v9Get f v.1) x
  rw [hc]
  refine Finset.sum_congr rfl fun v _ ↦ congrArg ((v9Get f v.1 : ℤ) * ·) ?_
  simp only [pair8X, Nat.cast_sum, apply_ite (Nat.cast : ℕ → ℤ), Nat.cast_zero]

private lemma sum_fin9_nat (f : ℕ → ℕ) :
    (∑ v : Fin 9, f v.1) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  rw [Fin.sum_univ_def, show List.finRange 9 =
    [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
     ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩] from rfl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  ring

private lemma v9Get_def (a : V9) (i : ℕ) : v9Get a i =
    match i with
    | 0 => a.v0 | 1 => a.v1 | 2 => a.v2 | 3 => a.v3 | 4 => a.v4
    | 5 => a.v5 | 6 => a.v6 | 7 => a.v7 | _ => a.v8 := rfl

private lemma sumV9_def (a : V9) :
    sumV9 a = (((a.v0 + a.v1) + (a.v2 + a.v3)) + ((a.v4 + a.v5) + (a.v6 + a.v7))) + a.v8 := rfl

private lemma dotV9_def (a b : V9) : dotV9 a b =
    (((a.v0 * b.v0 + a.v1 * b.v1) + (a.v2 * b.v2 + a.v3 * b.v3)) +
     ((a.v4 * b.v4 + a.v5 * b.v5) + (a.v6 * b.v6 + a.v7 * b.v7))) + a.v8 * b.v8 := rfl

private lemma sumV9_eq (f : V9) : sumV9 f = ∑ v : Fin 9, v9Get f v.1 := by
  rw [sum_fin9_nat (f := fun v ↦ v9Get f v)]
  simp only [sumV9_def, v9Get_def]
  ring

private lemma dotV9_eq (a b : V9) : dotV9 a b = ∑ v : Fin 9, v9Get a v.1 * v9Get b v.1 := by
  rw [sum_fin9_nat (f := fun v ↦ v9Get a v * v9Get b v)]
  simp only [dotV9_def, v9Get_def]
  ring

private lemma int_mul_le_of_nat_le (c : ℕ) {a b : ℕ} (h : a ≤ b) :
    (c : ℤ) * a ≤ (c : ℤ) * b :=
  mul_le_mul_of_nonneg_left (by exact_mod_cast h) (Int.natCast_nonneg c)

private lemma int_mul_sub_nonpos (c : ℕ) {a b : ℕ} (h : a ≤ b) :
    (c : ℤ) * ((a : ℤ) - b) ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg c) (by omega)

private lemma int_mul_sub2_nonpos (c : ℕ) {a₁ a₂ b₁ b₂ : ℕ} (h : a₁ + a₂ ≤ b₁ + b₂) :
    (c : ℤ) * (((a₁ : ℤ) + a₂) - (b₁ + b₂)) ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg c) (by omega)

private lemma int_mul_sub3_nonpos (c : ℕ) {a₁ a₂ a₃ b₁ b₂ b₃ : ℕ}
    (h : a₁ + a₂ + a₃ ≤ b₁ + b₂ + b₃) :
    (c : ℤ) * (((a₁ : ℤ) + a₂ + a₃) - (b₁ + b₂ + b₃)) ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg c) (by omega)

private lemma sum_v9_int (g : Fin 9 → ℤ) :
    (∑ v : Fin 9, g v) = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change g 0 + (g 1 + (g 2 + (g 3 + (g 4 + (g 5 + (g 6 + (g 7 + g 8))))))) = _
  ring

private lemma sum_v9_v9Get (f : V9) (d : Fin 9 → ℤ) :
    (∑ v : Fin 9, (v9Get f v.1 : ℤ) * d v) =
      (f.v0 : ℤ) * d 0 + (f.v1 : ℤ) * d 1 + (f.v2 : ℤ) * d 2 +
      (f.v3 : ℤ) * d 3 + (f.v4 : ℤ) * d 4 + (f.v5 : ℤ) * d 5 +
      (f.v6 : ℤ) * d 6 + (f.v7 : ℤ) * d 7 + (f.v8 : ℤ) * d 8 := by
  rw [sum_v9_int]
  rfl

private lemma sum_v9_v9Get_add (f g : V9) (d : Fin 9 → ℤ) :
    (∑ v : Fin 9, ((v9Get f v.1 : ℤ) + v9Get g v.1) * d v) =
      ((f.v0 : ℤ) + g.v0) * d 0 + ((f.v1 : ℤ) + g.v1) * d 1 + ((f.v2 : ℤ) + g.v2) * d 2 +
      ((f.v3 : ℤ) + g.v3) * d 3 + ((f.v4 : ℤ) + g.v4) * d 4 + ((f.v5 : ℤ) + g.v5) * d 5 +
      ((f.v6 : ℤ) + g.v6) * d 6 + ((f.v7 : ℤ) + g.v7) * d 7 + ((f.v8 : ℤ) + g.v8) * d 8 := by
  rw [sum_v9_int]
  rfl

private lemma sum_v8_v9Get (f : V9) (d : Fin 8 → ℤ) :
    (∑ v : Fin 8, (v9Get f v.1 : ℤ) * d v) =
      (f.v0 : ℤ) * d 0 + (f.v1 : ℤ) * d 1 + (f.v2 : ℤ) * d 2 + (f.v3 : ℤ) * d 3 +
      (f.v4 : ℤ) * d 4 + (f.v5 : ℤ) * d 5 + (f.v6 : ℤ) * d 6 + (f.v7 : ℤ) * d 7 := by
  rw [Fin.sum_univ_eight]
  rfl

private lemma int_mul_le_const (c a k : ℕ) (h : a ≤ k) :
    (c : ℤ) * a ≤ (k : ℤ) * c := by
  have h1 : (c : ℤ) * a ≤ (c : ℤ) * k :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast h) (Int.natCast_nonneg c)
  linarith

private lemma int_const_le_mul (c a k : ℕ) (h : k ≤ a) :
    (k : ℤ) * c ≤ (c : ℤ) * a := by
  have h1 : (c : ℤ) * k ≤ (c : ℤ) * a :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast h) (Int.natCast_nonneg c)
  linarith

private lemma leaf_linarith_contra
    {d1 d2 rhsS4 ysp ysn yn0hi yn0lo stN0Hi stN0Lo yc4 stDegHi stDegLo yd35Sum : ℤ}
    {wpS wnS ddiffSum vpSum vnSum n0p n0n c4t p8p p8n s4t : ℤ}
    {degBaseHi degBaseLo symTerm : ℤ}
    (hlt : d2 + (rhsS4 + 70 * ysp + stDegHi + stN0Hi * yn0hi + 4 * yc4) <
      d1 + (70 * ysn + 35 * yd35Sum + stDegLo + stN0Lo * yn0lo))
    (hdiff : d1 - d2 ≤ ddiffSum)
    (hsplit : ddiffSum = wpS - wnS)
    (hwp : wpS = vpSum + ysp * 70 + yn0hi * n0p + yc4 * c4t + p8p + s4t)
    (hwn : wnS = vnSum + ysn * 70 + yn0lo * n0n + p8n)
    (hs4 : s4t ≤ rhsS4)
    (hc4 : yc4 * c4t ≤ 4 * yc4)
    (hn0 : yn0hi * n0p - yn0lo * n0n ≤ stN0Hi * yn0hi - stN0Lo * yn0lo)
    (hp8 : p8p - p8n ≤ 0)
    (hdeg_base : degBaseHi - degBaseLo ≤ stDegHi - (35 * yd35Sum + stDegLo))
    (hdeg_split : vpSum - vnSum = (degBaseHi - degBaseLo) + symTerm)
    (hsym : symTerm ≤ 0)
    (hn0eq : n0p = n0n) : False := by
  subst hn0eq
  linarith

/-- Soundness of a single verified leaf refutation. -/
lemma checkLeaf_sound {x : Fin 126 → ℕ} {st : TreeState} {lf : CertLeaf}
    (hxSum : ∑ j : Fin 126, x j = 70)
    (hxS4 : ∀ i : Fin 126, s4CovX x i ≤ 3)
    (hvalid : StateValid x st)
    (hcheck : checkLeaf st lf = true) : False := by
  rcases hvalid with ⟨hbounds, hdeg, hn0, hnondeg, hc4, hsym1, hsym2, hp8, hsym_le2⟩
  let yvp : V9 :=
    { v0 := lf.ydhi.v0
    , v1 := lf.ydhi.v1 + lf.sym0
    , v2 := lf.ydhi.v2 + lf.sym1 + lf.sym8
    , v3 := lf.ydhi.v3 + lf.sym2
    , v4 := lf.ydhi.v4 + lf.sym3 + lf.sym9
    , v5 := lf.ydhi.v5 + lf.sym4 + lf.sym10
    , v6 := lf.ydhi.v6 + lf.sym5 + (if st.symMode == 1 then lf.sym13 else lf.sym11)
    , v7 := lf.ydhi.v7 + lf.sym6 + (if st.symMode == 1 then lf.sym11 else lf.sym9 + lf.sym11)
    , v8 := lf.ydhi.v8 + lf.sym7 + (if st.symMode == 1 then lf.sym12 else lf.sym10 + lf.sym11) }
  let yvn : V9 :=
    { v0 := lf.ydlo.v0 + lf.yd35.v0 +
        (lf.sym0 + lf.sym1 + lf.sym2 + lf.sym3 + lf.sym4 + lf.sym5 + lf.sym6 + lf.sym7)
    , v1 := lf.ydlo.v1 + lf.yd35.v1 + lf.sym8
    , v2 := lf.ydlo.v2 + lf.yd35.v2
    , v3 := lf.ydlo.v3 + lf.yd35.v3 +
        (if st.symMode == 1 then lf.sym9 + lf.sym13 else lf.sym9 + lf.sym11)
    , v4 := lf.ydlo.v4 + lf.yd35.v4 + (if st.symMode == 1 then lf.sym10 else lf.sym10 + lf.sym11)
    , v5 := lf.ydlo.v5 + lf.yd35.v5 + (if st.symMode == 1 then 0 else lf.sym11)
    , v6 := lf.ydlo.v6 + lf.yd35.v6 + (if st.symMode == 1 then lf.sym11 else lf.sym9)
    , v7 := lf.ydlo.v7 + lf.yd35.v7 + (if st.symMode == 1 then lf.sym12 else lf.sym10)
    , v8 := lf.ydlo.v8 + lf.yd35.v8 }
  let y8p : V9 :=
    { v0 := 0, v1 := lf.p80, v2 := lf.p81, v3 := 0, v4 := lf.p82
    , v5 := lf.p83, v6 := 0, v7 := lf.p84, v8 := 0 }
  let y8n : V9 :=
    { v0 := lf.p80, v1 := lf.p81, v2 := 0, v3 := lf.p82, v4 := lf.p83
    , v5 := 0, v6 := lf.p84, v7 := 0, v8 := 0 }
  set d := dotAll lf.yS4 st.lb st.ub lf.ysp lf.ysn lf.yn0hi lf.yn0lo lf.yc4 yvp yvn y8p y8n
  change
    (((((((lf.yS4.b7.x14 + lf.yS4.b7.x15 == 0) &&
      (st.hasNondeg || sumV9 lf.yd35 == 0)) &&
      (st.c4le4 || lf.yc4 == 0)) &&
      (st.symMode != 0 || (lf.sym0 + lf.sym1 + lf.sym2 + lf.sym3 + lf.sym4 + lf.sym5 +
        lf.sym6 + lf.sym7 + lf.sym8 + lf.sym9 + lf.sym10 + lf.sym11 + lf.sym12 + lf.sym13 ==
        0))) &&
      (st.symMode == 1 || (lf.sym12 + lf.sym13 == 0))) &&
      (st.pair8 || (lf.p80 + lf.p81 + lf.p82 + lf.p83 + lf.p84 == 0))) &&
      (st.symMode == 1 || (lf.p83 + lf.p84 == 0))) &&
    decide (d.2 + (3 * sumB8 lf.yS4 + 70 * lf.ysp + dotV9 st.degHi lf.ydhi +
        st.n0Hi * lf.yn0hi + 4 * lf.yc4) <
      d.1 + (70 * lf.ysn + 35 * sumV9 lf.yd35 + dotV9 st.degLo lf.ydlo +
        st.n0Lo * lf.yn0lo)) = true at hcheck
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne, ne_eq,
    decide_eq_true_eq] at hcheck
  rcases hcheck with ⟨⟨⟨⟨⟨⟨⟨hs4z, hndf⟩, hc4f⟩, hsy0f⟩, hsyKf⟩, hp8f⟩, hp8Kf⟩, hlt⟩
  have hlt_int : (d.2 : ℤ) + (3 * (sumB8 lf.yS4 : ℤ) + 70 * (lf.ysp : ℤ) +
      (dotV9 st.degHi lf.ydhi : ℤ) + (st.n0Hi : ℤ) * (lf.yn0hi : ℤ) + 4 * (lf.yc4 : ℤ)) <
      (d.1 : ℤ) + (70 * (lf.ysn : ℤ) + 35 * (sumV9 lf.yd35 : ℤ) +
      (dotV9 st.degLo lf.ydlo : ℤ) + (st.n0Lo : ℤ) * (lf.yn0lo : ℤ)) := by
    exact_mod_cast hlt
  have hdiff : (d.1 : ℤ) - d.2 ≤
      ∑ j : Fin 126, ((wpJ lf.yS4 lf.ysp lf.yn0hi lf.yc4 yvp y8p j.1 : ℤ) -
        wnJ lf.ysn lf.yn0lo yvn y8n j.1) * (x j : ℤ) := by
    rw [dotAll_diff]
    exact Finset.sum_le_sum fun j _ ↦ colDiff_le (hbounds j).1 (hbounds j).2
  have hwp_sum : (∑ j : Fin 126,
      (wpJ lf.yS4 lf.ysp lf.yn0hi lf.yc4 yvp y8p j.1 : ℤ) * (x j : ℤ)) =
        (∑ v : Fin 9, (v9Get yvp v.1 : ℤ) * degX x v) +
        (lf.ysp : ℤ) * 70 + (lf.yn0hi : ℤ) * n0X x + (lf.yc4 : ℤ) * c4X x +
        (∑ v : Fin 8, (v9Get y8p v.1 : ℤ) * pair8X x v.castSucc) +
        (∑ i : Fin 126, ((b8Get lf.yS4 i.1 : ℕ) : ℤ) * s4CovX x i) := by
    have hrw : ∀ j : Fin 126, (wpJ lf.yS4 lf.ysp lf.yn0hi lf.yc4 yvp y8p j.1 : ℤ) * (x j : ℤ) =
        (∑ v : Fin 9, if vMem5 j v then (v9Get yvp v.1 : ℤ) else 0) * (x j : ℤ) +
        (lf.ysp : ℤ) * (x j : ℤ) +
        (if inN0 j then (lf.yn0hi : ℤ) else 0) * (x j : ℤ) +
        (if inC4 j then (lf.yc4 : ℤ) else 0) * (x j : ℤ) +
        (∑ v : Fin 8, if inPair8 j v.castSucc then (v9Get y8p v.1 : ℤ) else 0) * (x j : ℤ) +
        (∑ i : Fin 126, if s4Sub5 i j then ((b8Get lf.yS4 i.1 : ℕ) : ℤ) else 0) * (x j : ℤ) :=
      fun j ↦ by
        rw [wpJ_eq]
        simp only [Nat.cast_add, Nat.cast_sum, apply_ite (Nat.cast : ℕ → ℤ), Nat.cast_zero]
        cases inN0 j <;> cases inC4 j <;>
          simp only [Bool.false_eq_true, ↓reduceIte, add_zero] <;> ring
    simp_rw [hrw, Finset.sum_add_distrib]
    rw [sum_v9_mul_degX, sum_v8_mul_pair8X]
    have hs70 : (∑ j : Fin 126, (lf.ysp : ℤ) * (x j : ℤ)) = (lf.ysp : ℤ) * 70 := by
      rw [← Finset.mul_sum]; exact congrArg ((lf.ysp : ℤ) * ·) (by exact_mod_cast hxSum)
    have hn0p : (∑ j : Fin 126, (if inN0 j then (lf.yn0hi : ℤ) else 0) * (x j : ℤ)) =
        (lf.yn0hi : ℤ) * n0X x := by
      simp only [n0X, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      cases inN0 j <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_zero,
        mul_zero, mul_comm]
    have hc4p : (∑ j : Fin 126, (if inC4 j then (lf.yc4 : ℤ) else 0) * (x j : ℤ)) =
        (lf.yc4 : ℤ) * c4X x := by
      simp only [c4X, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      cases inC4 j <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_zero,
        mul_zero, mul_comm]
    have hs4p : (∑ j : Fin 126,
        (∑ i : Fin 126, if s4Sub5 i j then ((b8Get lf.yS4 i.1 : ℕ) : ℤ) else 0) * (x j : ℤ)) =
        ∑ i : Fin 126, ((b8Get lf.yS4 i.1 : ℕ) : ℤ) * s4CovX x i := by
      rw [sum_ite_mul_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsc :
          (∑ j : Fin 126, if s4Sub5 i j = true then (x j : ℤ) else 0) = (s4CovX x i : ℤ) := by
        simp only [s4CovX, Nat.cast_sum, apply_ite (Nat.cast : ℕ → ℤ), Nat.cast_zero]
      rw [hsc]
    rw [hs70, hn0p, hc4p, hs4p]
  have hwn_sum : ∑ j : Fin 126,
      (wnJ lf.ysn lf.yn0lo yvn y8n j.1 : ℤ) * (x j : ℤ) =
        (∑ v : Fin 9, (v9Get yvn v.1 : ℤ) * degX x v) +
        (lf.ysn : ℤ) * 70 + (lf.yn0lo : ℤ) * n0X x +
        (∑ v : Fin 8, (v9Get y8n v.1 : ℤ) * pair8X x v.castSucc) := by
    have hrw : ∀ j : Fin 126, (wnJ lf.ysn lf.yn0lo yvn y8n j.1 : ℤ) * (x j : ℤ) =
        (∑ v : Fin 9, if vMem5 j v then (v9Get yvn v.1 : ℤ) else 0) * (x j : ℤ) +
        (lf.ysn : ℤ) * (x j : ℤ) +
        (if inN0 j then (lf.yn0lo : ℤ) else 0) * (x j : ℤ) +
        (∑ v : Fin 8, if inPair8 j v.castSucc then (v9Get y8n v.1 : ℤ) else 0) * (x j : ℤ) :=
      fun j ↦ by
        rw [wnJ_eq]
        simp only [Nat.cast_add, Nat.cast_sum, apply_ite (Nat.cast : ℕ → ℤ), Nat.cast_zero]
        cases inN0 j <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero] <;> ring
    simp_rw [hrw, Finset.sum_add_distrib]
    rw [sum_v9_mul_degX, sum_v8_mul_pair8X]
    have hs70 : (∑ j : Fin 126, (lf.ysn : ℤ) * (x j : ℤ)) = (lf.ysn : ℤ) * 70 := by
      rw [← Finset.mul_sum]; exact congrArg ((lf.ysn : ℤ) * ·) (by exact_mod_cast hxSum)
    have hn0n : (∑ j : Fin 126, (if inN0 j then (lf.yn0lo : ℤ) else 0) * (x j : ℤ)) =
        (lf.yn0lo : ℤ) * n0X x := by
      simp only [n0X, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      cases inN0 j <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_zero,
        mul_zero, mul_comm]
    rw [hs70, hn0n]
  have hs4_le : (∑ i : Fin 126, ((b8Get lf.yS4 i.1 : ℕ) : ℤ) * s4CovX x i) ≤
      3 * (sumB8 lf.yS4 : ℤ) := by
    rw [sumB8_eq_sum_fin126 lf.yS4 hs4z, Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ int_mul_le_const (b8Get lf.yS4 i.1) (s4CovX x i) 3 (hxS4 i)
  have hc4_le : (lf.yc4 : ℤ) * c4X x ≤ 4 * (lf.yc4 : ℤ) := by
    rcases hc4f with hc4t | hc4z
    · exact int_mul_le_const lf.yc4 (c4X x) 4 (hc4 hc4t)
    · simp only [hc4z, Nat.cast_zero, zero_mul, mul_zero, le_refl]
  have hn0_le : (lf.yn0hi : ℤ) * n0X x - (lf.yn0lo : ℤ) * n0X x ≤
      (st.n0Hi : ℤ) * lf.yn0hi - (st.n0Lo : ℤ) * lf.yn0lo := by
    have h1 := int_mul_le_of_nat_le lf.yn0hi hn0.2
    have h2 := int_mul_le_of_nat_le lf.yn0lo hn0.1
    linarith
  have hp8_le : (∑ v : Fin 8, (v9Get y8p v.1 : ℤ) * pair8X x v.castSucc) -
      (∑ v : Fin 8, (v9Get y8n v.1 : ℤ) * pair8X x v.castSucc) ≤ 0 := by
    rw [sum_v8_v9Get y8p, sum_v8_v9Get y8n]
    dsimp only [y8p, y8n]
    rw [show (0 : Fin 8).castSucc = 0 from rfl, show (1 : Fin 8).castSucc = 1 from rfl,
      show (2 : Fin 8).castSucc = 2 from rfl, show (3 : Fin 8).castSucc = 3 from rfl,
      show (4 : Fin 8).castSucc = 4 from rfl, show (5 : Fin 8).castSucc = 5 from rfl,
      show (6 : Fin 8).castSucc = 6 from rfl, show (7 : Fin 8).castSucc = 7 from rfl]
    have hcomb :
        ((0 : ℕ) : ℤ) * pair8X x 0 + (lf.p80 : ℤ) * pair8X x 1 + (lf.p81 : ℤ) * pair8X x 2 +
          ((0 : ℕ) : ℤ) * pair8X x 3 + (lf.p82 : ℤ) * pair8X x 4 + (lf.p83 : ℤ) * pair8X x 5 +
          ((0 : ℕ) : ℤ) * pair8X x 6 + (lf.p84 : ℤ) * pair8X x 7 -
        ((lf.p80 : ℤ) * pair8X x 0 + (lf.p81 : ℤ) * pair8X x 1 + ((0 : ℕ) : ℤ) * pair8X x 2 +
          (lf.p82 : ℤ) * pair8X x 3 + (lf.p83 : ℤ) * pair8X x 4 + ((0 : ℕ) : ℤ) * pair8X x 5 +
          (lf.p84 : ℤ) * pair8X x 6 + ((0 : ℕ) : ℤ) * pair8X x 7) =
        (lf.p80 : ℤ) * ((pair8X x 1 : ℤ) - pair8X x 0) +
        (lf.p81 : ℤ) * ((pair8X x 2 : ℤ) - pair8X x 1) +
        (lf.p82 : ℤ) * ((pair8X x 4 : ℤ) - pair8X x 3) +
        (lf.p83 : ℤ) * ((pair8X x 5 : ℤ) - pair8X x 4) +
        (lf.p84 : ℤ) * ((pair8X x 7 : ℤ) - pair8X x 6) := by ring
    rw [hcomb]
    rcases hp8f with hp8t | hp8z
    · have hp := hp8 hp8t
      have h0 := int_mul_sub_nonpos lf.p80 hp.2.1
      have h1 := int_mul_sub_nonpos lf.p81 hp.2.2.1
      rcases hp.1 with hm1 | hm2
      · have hm := hp.2.2.2.1 hm1
        have h2 := int_mul_sub_nonpos lf.p82 hm.1
        have h3 := int_mul_sub_nonpos lf.p83 hm.2.1
        have h4 := int_mul_sub_nonpos lf.p84 hm.2.2
        linarith
      · have hm1 : st.symMode ≠ 1 := by omega
        have hp34 : lf.p83 = 0 ∧ lf.p84 = 0 :=
          hp8Kf.elim (fun he1 ↦ absurd he1 hm1) (fun hz ↦ by omega)
        have h2 := int_mul_sub_nonpos lf.p82 (hp.2.2.2.2 hm2)
        simp only [hp34.1, hp34.2, Nat.cast_zero, zero_mul, add_zero]
        linarith
    · have hpz : lf.p80 = 0 ∧ lf.p81 = 0 ∧ lf.p82 = 0 ∧ lf.p83 = 0 ∧ lf.p84 = 0 := by omega
      simp only [hpz.1, hpz.2.1, hpz.2.2.1, hpz.2.2.2.1, hpz.2.2.2.2,
        Nat.cast_zero, zero_mul, add_zero, le_refl]
  have hdhi_le : ∀ v : Fin 9, (v9Get lf.ydhi v.1 : ℤ) * degX x v ≤
      (v9Get st.degHi v.1 : ℤ) * v9Get lf.ydhi v.1 := fun v ↦ by
    have h1 := int_mul_le_of_nat_le (v9Get lf.ydhi v.1) (hdeg v).2; linarith
  have hdlo_le : ∀ v : Fin 9, (v9Get st.degLo v.1 : ℤ) * v9Get lf.ydlo v.1 ≤
      (v9Get lf.ydlo v.1 : ℤ) * degX x v := fun v ↦ by
    have h1 := int_mul_le_of_nat_le (v9Get lf.ydlo v.1) (hdeg v).1; linarith
  have hd35_le : ∀ v : Fin 9, 35 * (v9Get lf.yd35 v.1 : ℤ) ≤
      (v9Get lf.yd35 v.1 : ℤ) * degX x v := fun v ↦ by
    rcases hndf with hndt | hndz
    · exact int_const_le_mul (v9Get lf.yd35 v.1) (degX x v) 35 (hnondeg hndt v)
    · have hvz : v9Get lf.yd35 v.1 = 0 := by
        fin_cases v <;> simp only [sumV9_def, v9Get_def] at hndz ⊢ <;> omega
      simp only [hvz, Nat.cast_zero, mul_zero, zero_mul, le_refl]
  have hdeg_base_le :
      (∑ v : Fin 9, (v9Get lf.ydhi v.1 : ℤ) * degX x v) -
      (∑ v : Fin 9, ((v9Get lf.ydlo v.1 : ℤ) + v9Get lf.yd35 v.1) * degX x v) ≤
      (dotV9 st.degHi lf.ydhi : ℤ) - (35 * (sumV9 lf.yd35 : ℤ) + dotV9 st.degLo lf.ydlo) := by
    rw [dotV9_eq, dotV9_eq, sumV9_eq]
    have hmul : ∀ v : Fin 9, ((v9Get lf.ydlo v.1 : ℤ) + v9Get lf.yd35 v.1) * degX x v =
        (v9Get lf.ydlo v.1 : ℤ) * degX x v + (v9Get lf.yd35 v.1 : ℤ) * degX x v := fun v ↦ by
      ring
    simp_rw [hmul, Finset.sum_add_distrib, Nat.cast_sum, Finset.mul_sum, Nat.cast_mul]
    have hs1 : ∑ v : Fin 9, (v9Get lf.ydhi v.1 : ℤ) * degX x v ≤
        ∑ v : Fin 9, (v9Get st.degHi v.1 : ℤ) * v9Get lf.ydhi v.1 :=
      Finset.sum_le_sum fun v _ ↦ hdhi_le v
    have hs2 : ∑ v : Fin 9, (v9Get st.degLo v.1 : ℤ) * v9Get lf.ydlo v.1 ≤
        ∑ v : Fin 9, (v9Get lf.ydlo v.1 : ℤ) * degX x v :=
      Finset.sum_le_sum fun v _ ↦ hdlo_le v
    have hs3 : ∑ v : Fin 9, 35 * (v9Get lf.yd35 v.1 : ℤ) ≤
        ∑ v : Fin 9, (v9Get lf.yd35 v.1 : ℤ) * degX x v :=
      Finset.sum_le_sum fun v _ ↦ hd35_le v
    linarith
  have hdeg_split :
      (∑ v : Fin 9, (v9Get yvp v.1 : ℤ) * degX x v) -
      (∑ v : Fin 9, (v9Get yvn v.1 : ℤ) * degX x v) =
      ((∑ v : Fin 9, (v9Get lf.ydhi v.1 : ℤ) * degX x v) -
        ∑ v : Fin 9, ((v9Get lf.ydlo v.1 : ℤ) + v9Get lf.yd35 v.1) * degX x v) +
      ((lf.sym0 : ℤ) * ((degX x 1 : ℤ) - degX x 0) +
       (lf.sym1 : ℤ) * ((degX x 2 : ℤ) - degX x 0) +
       (lf.sym2 : ℤ) * ((degX x 3 : ℤ) - degX x 0) +
       (lf.sym3 : ℤ) * ((degX x 4 : ℤ) - degX x 0) +
       (lf.sym4 : ℤ) * ((degX x 5 : ℤ) - degX x 0) +
       (lf.sym5 : ℤ) * ((degX x 6 : ℤ) - degX x 0) +
       (lf.sym6 : ℤ) * ((degX x 7 : ℤ) - degX x 0) +
       (lf.sym7 : ℤ) * ((degX x 8 : ℤ) - degX x 0) +
       (lf.sym8 : ℤ) * ((degX x 2 : ℤ) - degX x 1) +
       (if st.symMode == 1 then
         (lf.sym9 : ℤ) * ((degX x 4 : ℤ) - degX x 3) +
         (lf.sym10 : ℤ) * ((degX x 5 : ℤ) - degX x 4) +
         (lf.sym11 : ℤ) * ((degX x 7 : ℤ) - degX x 6) +
         (lf.sym12 : ℤ) * ((degX x 8 : ℤ) - degX x 7) +
         (lf.sym13 : ℤ) * ((degX x 6 : ℤ) - degX x 3)
       else
         (lf.sym9 : ℤ) * (((degX x 4 : ℤ) + degX x 7) - (degX x 3 + degX x 6)) +
         (lf.sym10 : ℤ) * (((degX x 5 : ℤ) + degX x 8) - (degX x 4 + degX x 7)) +
         (lf.sym11 : ℤ) * (((degX x 6 : ℤ) + degX x 7 + degX x 8) -
           (degX x 3 + degX x 4 + degX x 5)))) := by
    rw [sum_v9_v9Get yvp, sum_v9_v9Get yvn, sum_v9_v9Get lf.ydhi,
      sum_v9_v9Get_add lf.ydlo lf.yd35]
    dsimp only [yvp, yvn]
    by_cases hm1 : st.symMode = 1
    · simp only [hm1, beq_self_eq_true, ↓reduceIte, Nat.cast_add]; ring
    · have hne : (st.symMode == 1) = false := beq_false_of_ne hm1
      simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.cast_add]; ring
  have hsym_le :
      (lf.sym0 : ℤ) * ((degX x 1 : ℤ) - degX x 0) +
      (lf.sym1 : ℤ) * ((degX x 2 : ℤ) - degX x 0) +
      (lf.sym2 : ℤ) * ((degX x 3 : ℤ) - degX x 0) +
      (lf.sym3 : ℤ) * ((degX x 4 : ℤ) - degX x 0) +
      (lf.sym4 : ℤ) * ((degX x 5 : ℤ) - degX x 0) +
      (lf.sym5 : ℤ) * ((degX x 6 : ℤ) - degX x 0) +
      (lf.sym6 : ℤ) * ((degX x 7 : ℤ) - degX x 0) +
      (lf.sym7 : ℤ) * ((degX x 8 : ℤ) - degX x 0) +
      (lf.sym8 : ℤ) * ((degX x 2 : ℤ) - degX x 1) +
      (if st.symMode == 1 then
        (lf.sym9 : ℤ) * ((degX x 4 : ℤ) - degX x 3) +
        (lf.sym10 : ℤ) * ((degX x 5 : ℤ) - degX x 4) +
        (lf.sym11 : ℤ) * ((degX x 7 : ℤ) - degX x 6) +
        (lf.sym12 : ℤ) * ((degX x 8 : ℤ) - degX x 7) +
        (lf.sym13 : ℤ) * ((degX x 6 : ℤ) - degX x 3)
      else
        (lf.sym9 : ℤ) * (((degX x 4 : ℤ) + degX x 7) - (degX x 3 + degX x 6)) +
        (lf.sym10 : ℤ) * (((degX x 5 : ℤ) + degX x 8) - (degX x 4 + degX x 7)) +
        (lf.sym11 : ℤ) * (((degX x 6 : ℤ) + degX x 7 + degX x 8) -
          (degX x 3 + degX x 4 + degX x 5))) ≤ 0 := by
    by_cases hm1 : st.symMode = 1
    · have hs := hsym1 hm1
      simp only [hm1, beq_self_eq_true, ↓reduceIte]
      linarith [int_mul_sub_nonpos lf.sym0 (show degX x 1 ≤ degX x 0 from hs.1 0),
        int_mul_sub_nonpos lf.sym1 (show degX x 2 ≤ degX x 0 from hs.1 1),
        int_mul_sub_nonpos lf.sym2 (show degX x 3 ≤ degX x 0 from hs.1 2),
        int_mul_sub_nonpos lf.sym3 (show degX x 4 ≤ degX x 0 from hs.1 3),
        int_mul_sub_nonpos lf.sym4 (show degX x 5 ≤ degX x 0 from hs.1 4),
        int_mul_sub_nonpos lf.sym5 (show degX x 6 ≤ degX x 0 from hs.1 5),
        int_mul_sub_nonpos lf.sym6 (show degX x 7 ≤ degX x 0 from hs.1 6),
        int_mul_sub_nonpos lf.sym7 (show degX x 8 ≤ degX x 0 from hs.1 7),
        int_mul_sub_nonpos lf.sym8 hs.2.1, int_mul_sub_nonpos lf.sym9 hs.2.2.1,
        int_mul_sub_nonpos lf.sym10 hs.2.2.2.1, int_mul_sub_nonpos lf.sym11 hs.2.2.2.2.1,
        int_mul_sub_nonpos lf.sym12 hs.2.2.2.2.2.1, int_mul_sub_nonpos lf.sym13 hs.2.2.2.2.2.2]
    · have hne : (st.symMode == 1) = false := beq_false_of_ne hm1
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      by_cases hm2 : st.symMode = 2
      · have hs := hsym2 hm2
        linarith [int_mul_sub_nonpos lf.sym0 (show degX x 1 ≤ degX x 0 from hs.1 0),
          int_mul_sub_nonpos lf.sym1 (show degX x 2 ≤ degX x 0 from hs.1 1),
          int_mul_sub_nonpos lf.sym2 (show degX x 3 ≤ degX x 0 from hs.1 2),
          int_mul_sub_nonpos lf.sym3 (show degX x 4 ≤ degX x 0 from hs.1 3),
          int_mul_sub_nonpos lf.sym4 (show degX x 5 ≤ degX x 0 from hs.1 4),
          int_mul_sub_nonpos lf.sym5 (show degX x 6 ≤ degX x 0 from hs.1 5),
          int_mul_sub_nonpos lf.sym6 (show degX x 7 ≤ degX x 0 from hs.1 6),
          int_mul_sub_nonpos lf.sym7 (show degX x 8 ≤ degX x 0 from hs.1 7),
          int_mul_sub_nonpos lf.sym8 hs.2.1, int_mul_sub2_nonpos lf.sym9 hs.2.2.1,
          int_mul_sub2_nonpos lf.sym10 hs.2.2.2.1, int_mul_sub3_nonpos lf.sym11 hs.2.2.2.2]
      · have hsyz : st.symMode = 0 := by omega
        have hsz : lf.sym0 = 0 ∧ lf.sym1 = 0 ∧ lf.sym2 = 0 ∧ lf.sym3 = 0 ∧
            lf.sym4 = 0 ∧ lf.sym5 = 0 ∧ lf.sym6 = 0 ∧ lf.sym7 = 0 ∧
            lf.sym8 = 0 ∧ lf.sym9 = 0 ∧ lf.sym10 = 0 ∧ lf.sym11 = 0 := by
          rcases hsy0f with h | hsum
          · exact absurd hsyz h
          · simp only [Nat.add_eq_zero_iff] at hsum
            omega
        simp only [hsz.1, hsz.2.1, hsz.2.2.1, hsz.2.2.2.1, hsz.2.2.2.2.1, hsz.2.2.2.2.2.1,
          hsz.2.2.2.2.2.2.1, hsz.2.2.2.2.2.2.2.1, hsz.2.2.2.2.2.2.2.2.1,
          hsz.2.2.2.2.2.2.2.2.2.1, hsz.2.2.2.2.2.2.2.2.2.2.1, hsz.2.2.2.2.2.2.2.2.2.2.2,
          Nat.cast_zero, zero_mul, add_zero, le_refl]
  have hsum_split :
      ∑ j : Fin 126, ((wpJ lf.yS4 lf.ysp lf.yn0hi lf.yc4 yvp y8p j.1 : ℤ) -
        wnJ lf.ysn lf.yn0lo yvn y8n j.1) * (x j : ℤ) =
        (∑ j : Fin 126, (wpJ lf.yS4 lf.ysp lf.yn0hi lf.yc4 yvp y8p j.1 : ℤ) * (x j : ℤ)) -
          ∑ j : Fin 126, (wnJ lf.ysn lf.yn0lo yvn y8n j.1 : ℤ) * (x j : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  exact leaf_linarith_contra hlt_int hdiff hsum_split hwp_sum hwn_sum hs4_le hc4_le hn0_le
    hp8_le hdeg_base_le hdeg_split hsym_le rfl

/-- Soundness of the branch-and-bound certificate checker. -/
theorem checkState_sound {x : Fin 126 → ℕ} (hxSum : ∑ j : Fin 126, x j = 70)
    (hxS4 : ∀ i : Fin 126, s4CovX x i ≤ 3) :
    ∀ {tr : CertTree} {st : TreeState}, StateValid x st → checkState st tr = true → False
  | .leaf lf, st, hv, hc => checkLeaf_sound hxSum hxS4 hv hc
  | .brVar j k l r, st, hv, hc => by
      change (decide (j < 126) && checkState (stepVarL st j k) l &&
        checkState (stepVarR st j k) r) = true at hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      rcases hc with ⟨⟨hj, hl⟩, hr⟩
      let jF : Fin 126 := ⟨j, hj⟩
      by_cases hle : x jF ≤ k
      · refine checkState_sound hxSum hxS4 (tr := l) (st := stepVarL st j k) ?_ hl
        refine ⟨fun j' ↦ ?_, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1,
          hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2⟩
        have hb := hv.1 j'
        change b8Get st.lb j'.1 ≤ x j' ∧
          x j' ≤ b8Get (b8Set st.ub j (min (b8Get st.ub j) k)) j'.1
        rw [b8Get_b8Set _ j j'.1 (by omega) (by omega)]
        split_ifs with heq
        · have hj' : j' = jF := Fin.ext heq; subst hj'; exact ⟨hb.1, le_min hb.2 hle⟩
        · exact hb
      · refine checkState_sound hxSum hxS4 (tr := r) (st := stepVarR st j k) ?_ hr
        refine ⟨fun j' ↦ ?_, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1,
          hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2⟩
        have hb := hv.1 j'
        change b8Get (b8Set st.lb j (max (b8Get st.lb j) (k + 1))) j'.1 ≤ x j' ∧
          x j' ≤ b8Get st.ub j'.1
        rw [b8Get_b8Set _ j j'.1 (by omega) (by omega)]
        split_ifs with heq
        · have hj' : j' = jF := Fin.ext heq; subst hj'; exact ⟨max_le hb.1 (by omega), hb.2⟩
        · exact hb
  | .brN0 k l r, st, hv, hc => by
      change (checkState (stepN0L st k) l && checkState (stepN0R st k) r) = true at hc
      simp only [Bool.and_eq_true] at hc
      rcases hc with ⟨hl, hr⟩
      by_cases hle : n0X x ≤ k
      · refine checkState_sound hxSum hxS4 (tr := l) (st := stepN0L st k) ?_ hl
        exact ⟨hv.1, hv.2.1, ⟨hv.2.2.1.1, le_min hv.2.2.1.2 hle⟩,
          hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.1,
          hv.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2⟩
      · refine checkState_sound hxSum hxS4 (tr := r) (st := stepN0R st k) ?_ hr
        exact ⟨hv.1, hv.2.1, ⟨max_le hv.2.2.1.1 (by omega), hv.2.2.1.2⟩,
          hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.1,
          hv.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2⟩
  | .brDeg v k l r, st, hv, hc => by
      change (decide (v < 9) && checkState (stepDegL st v k) l &&
        checkState (stepDegR st v k) r) = true at hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      rcases hc with ⟨⟨hvlt, hl⟩, hr⟩
      let vF : Fin 9 := ⟨v, hvlt⟩
      by_cases hle : degX x vF ≤ k
      · refine checkState_sound hxSum hxS4 (tr := l) (st := stepDegL st v k) ?_ hl
        refine ⟨hv.1, fun v' ↦ ?_, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1,
          hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2⟩
        have hb := hv.2.1 v'
        change v9Get st.degLo v'.1 ≤ degX x v' ∧
          degX x v' ≤ v9Get (v9Set st.degHi v (min (v9Get st.degHi v) k)) v'.1
        rw [v9Get_v9Set _ vF v']
        split_ifs with heq
        · subst heq; exact ⟨hb.1, le_min hb.2 hle⟩
        · exact hb
      · refine checkState_sound hxSum hxS4 (tr := r) (st := stepDegR st v k) ?_ hr
        refine ⟨hv.1, fun v' ↦ ?_, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1,
          hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2⟩
        have hb := hv.2.1 v'
        change v9Get (v9Set st.degLo v (max (v9Get st.degLo v) (k + 1))) v'.1 ≤ degX x v' ∧
          degX x v' ≤ v9Get st.degHi v'.1
        rw [v9Get_v9Set _ vF v']
        split_ifs with heq
        · subst heq; exact ⟨max_le hb.1 (by omega), hb.2⟩
        · exact hb

end Papers.arxiv_2203_02283
