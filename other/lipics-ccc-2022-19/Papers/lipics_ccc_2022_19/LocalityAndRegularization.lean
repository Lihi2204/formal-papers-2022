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

public import Papers.lipics_ccc_2022_19.Defs
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Locality, Regularization, and Basic Composition Bounds

This module formalizes the foundational upper bounds, trivial lower bounds, self-containment
properties, regularization lemma, and the Section 5.1 warmup from Lecomte, Ramakrishnan, and Tan
(CCC 2022):

* **Sections 1, 1.1, and 3**: Every coordinate is essential for `hammingWeight`, `majority`, and
  `parity`, giving the `n / k` lower bound on `CC_k`, together with the block-partition upper
  bounds for `parity` (`⌈n / k⌉`), `hammingWeight` (`⌈n / k⌉ * (⌊log₂ k⌋ + 1)`), and `majority`.
* **Section 2.2 (Fact 10, Lemma 11, Corollary 12)**: Self-containment of `hammingWeight` and
  `majority`, monotonicity of `CC_k` for self-containing families, the regularization lemma bounding
  `queryCount g i ≤ m * k / n` on a half-size subfunction, and the resulting lower-bound reduction.
* **Section 5.1 (Proposition 29)**: When `hammingWeight` is computed by a composition querying
  coordinate `i` at most once, `x_i` is deterministically recoverable from `g(x)` and
  `I[X_i : g(X)] = 1`.
-/

public section

namespace Papers.lipics_ccc_2022_19

open Cslib.Probability.PMF
open scoped ENNReal

private theorem isKLocal_of_subset {n k : ℕ} {g : (Fin n → Bool) → Bool}
    (I : Finset (Fin n)) (hcard : I.card ≤ k)
    (hindep : ∀ x i, i ∉ I → g (flipBit x i) = g x) : IsKLocal k g := by
  rw [isKLocal_iff_card_essentialVars_le]
  refine le_trans (Finset.card_le_card fun i hi => ?_) hcard
  rw [mem_essentialVars_iff, dependsOn_iff] at hi
  by_contra hni
  obtain ⟨x, hx⟩ := hi
  exact hx (hindep x i hni)

/-! ### Sections 1, 1.1, and 3: Essential coordinates and basic composition bounds -/

/-- Every coordinate `i` is essential for `hammingWeight`. -/
theorem dependsOn_hammingWeight {n : ℕ} (i : Fin n) :
    DependsOn (hammingWeight (n := n)) i :=
  (dependsOn_iff _ _).mpr ⟨fun _ => false, hammingWeight_flipBit_ne _ i⟩

/-- Every coordinate `i` is essential for `majority`. -/
theorem dependsOn_majority {n : ℕ} (i : Fin n) :
    DependsOn (majority (n := n)) i := by
  rw [dependsOn_iff]
  have hn : 1 ≤ n := Fin.pos i
  have hle : (n + 1) / 2 - 1 ≤ (Finset.univ.erase i : Finset (Fin n)).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨S', hS'sub, hS'card⟩ := Finset.exists_subset_card_eq hle
  let S : Finset (Fin n) := insert i S'
  have hiS' : i ∉ S' := fun h => (Finset.mem_erase.mp (hS'sub h)).1 rfl
  have hScard : S.card = (n + 1) / 2 := by
    simp only [S, Finset.card_insert_of_notMem hiS', hS'card]
    omega
  let x : Fin n → Bool := fun j => decide (j ∈ S)
  have hxi : x i = true := by simp [x, S]
  have hwx : hammingWeight x = (n + 1) / 2 := by
    rw [hammingWeight_eq_card, ← hScard]
    congr 1
    ext j
    simp [x]
  have hwflip : hammingWeight (flipBit x i) = (n + 1) / 2 - 1 := by
    have := hammingWeight_flipBit_of_true hxi
    omega
  refine ⟨x, ?_⟩
  have hmaj_x : majority x = true := by
    rw [majority_eq_true_iff_ceil, hwx]
  have hmaj_flip : majority (flipBit x i) = false := by
    rw [Bool.eq_false_iff, ne_eq, majority_eq_true_iff_ceil, hwflip]
    omega
  rw [hmaj_x, hmaj_flip]
  decide

/-- Every coordinate `i` is essential for `parity`. -/
theorem dependsOn_parity {n : ℕ} (i : Fin n) :
    DependsOn (parity (n := n)) i := by
  rw [dependsOn_iff]
  refine ⟨fun _ => false, ?_⟩
  have hw0 : hammingWeight (fun _ : Fin n => false) = 0 := hammingWeight_const_false
  have hw1 : hammingWeight (flipBit (fun _ : Fin n => false) i) = 1 := by
    rw [hammingWeight_flipBit_of_false rfl, hw0]
  have hp0 : parity (fun _ : Fin n => false) = false := by
    rw [Bool.eq_false_iff, ne_eq, parity_eq_true_iff, hw0]
    omega
  have hp1 : parity (flipBit (fun _ : Fin n => false) i) = true := by
    rw [parity_eq_true_iff, hw1]
  rw [hp0, hp1]
  decide

/-- Any `k`-local composition of size `m` for a function depending on all `n` coordinates satisfies
`n ≤ m * k`. -/
theorem le_mul_of_hasComposition_of_forall_dependsOn {n k m : ℕ} {D : Type*}
    {f : (Fin n → Bool) → D} (hdep : ∀ i, DependsOn f i) (hc : HasComposition k f m) :
    n ≤ m * k := by
  rw [hasComposition_iff] at hc
  obtain ⟨g, h, hcomp, hloc⟩ := hc
  have hpos : ∀ i : Fin n, 1 ≤ queryCount g i := by
    intro i
    obtain ⟨x, hx⟩ := (dependsOn_iff f i).mp (hdep i)
    have hex : ∃ j : Fin m, i ∈ essentialVars (g j) := by
      by_contra hnone
      push Not at hnone
      apply hx
      calc
        f (flipBit x i) = h (fun j => g j (flipBit x i)) := hcomp _
        _ = h (fun j => g j x) := by
          congr 1
          ext j
          have hnd : ¬DependsOn (g j) i := by
            simpa [mem_essentialVars_iff] using hnone j
          exact apply_flipBit_of_not_dependsOn hnd x
        _ = f x := (hcomp x).symm
    obtain ⟨j, hj⟩ := hex
    rw [queryCount_eq_card]
    exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  calc
    n = ∑ _i : Fin n, 1 := by simp
    _ ≤ ∑ i : Fin n, queryCount g i := Finset.sum_le_sum fun i _ => hpos i
    _ ≤ m * k := sum_queryCount_le hloc

/-- Any function depending on all `n` coordinates satisfies `n ≤ CC_k(f) * k` for `k ≥ 1`. -/
theorem le_mul_compositionComplexity_of_forall_dependsOn {n k : ℕ} {D : Type*}
    (hk : 1 ≤ k) {f : (Fin n → Bool) → D} (hdep : ∀ i, DependsOn f i) :
    n ≤ compositionComplexity k f * k :=
  le_mul_of_hasComposition_of_forall_dependsOn hdep (hasComposition_compositionComplexity hk f)

private theorem lt_ceil_div_of_lt {n k i : ℕ} (hk : 1 ≤ k) (hi : i < n) :
    i / k < (n + k - 1) / k := by
  have hlt : i < ((n + k - 1) / k) * k := by
    have hmod : n + k - 1 = ((n + k - 1) / k) * k + (n + k - 1) % k := by
      rw [Nat.mul_comm, Nat.div_add_mod]
    have hrem : (n + k - 1) % k < k := Nat.mod_lt _ hk
    omega
  exact (Nat.div_lt_iff_lt_mul hk).mpr hlt

private theorem block_card_le {n k b : ℕ} (hk : 1 ≤ k) :
    (Finset.univ.filter fun i : Fin n => i.val / k = b).card ≤ k := by
  have hle :
      (Finset.univ.filter fun i : Fin n => i.val / k = b).card ≤
        (Finset.univ : Finset (Fin k)).card := by
    refine Finset.card_le_card_of_injOn (fun i => ⟨i.val % k, Nat.mod_lt _ hk⟩) ?_ ?_
    · intro i _; exact Finset.mem_univ _
    · intro i₁ hi₁ i₂ hi₂ heq
      have hb₁ : i₁.val / k = b := (Finset.mem_filter.mp hi₁).2
      have hb₂ : i₂.val / k = b := (Finset.mem_filter.mp hi₂).2
      have hmod : i₁.val % k = i₂.val % k := congrArg Fin.val heq
      apply Fin.ext
      calc
        i₁.val = k * (i₁.val / k) + i₁.val % k := (Nat.div_add_mod i₁.val k).symm
        _ = k * (i₂.val / k) + i₂.val % k := by rw [hb₁, hb₂, hmod]
        _ = i₂.val := Nat.div_add_mod i₂.val k
  simpa using hle

private def blockWeight {n k : ℕ} (b : ℕ) (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n => i.val / k = b ∧ x i = true).card

private theorem blockWeight_le {n k : ℕ} (hk : 1 ≤ k) (b : ℕ) (x : Fin n → Bool) :
    blockWeight (k := k) b x ≤ k := by
  have hsub :
      (Finset.univ.filter fun i : Fin n => i.val / k = b ∧ x i = true) ⊆
        (Finset.univ.filter fun i : Fin n => i.val / k = b) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.1
  exact (Finset.card_le_card hsub).trans (block_card_le hk)

private theorem blockWeight_flipBit_of_div_ne {n k b : ℕ} (x : Fin n → Bool) {i : Fin n}
    (hi : i.val / k ≠ b) :
    blockWeight (k := k) b (flipBit x i) = blockWeight (k := k) b x := by
  simp only [blockWeight]
  congr 1
  ext j
  by_cases hj : j = i
  · subst hj; simp [hi]
  · simp [flipBit_ne _ hj]

private theorem sum_blockWeight_eq_hammingWeight {n k : ℕ} (hk : 1 ≤ k) (x : Fin n → Bool) :
    ∑ b : Fin ((n + k - 1) / k), blockWeight (k := k) b.val x = hammingWeight x := by
  rw [hammingWeight_eq_card]
  simp only [blockWeight]
  rw [← Finset.card_biUnion]
  · congr 1
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
    constructor
    · rintro ⟨_, _, hxi⟩; exact hxi
    · intro hxi
      exact ⟨⟨i.val / k, lt_ceil_div_of_lt hk i.isLt⟩, rfl, hxi⟩
  · intro b₁ _ b₂ _ hne
    refine Finset.disjoint_left.mpr fun i hi₁ hi₂ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    exact hne (Fin.ext (hi₁.1.symm.trans hi₂.1))

private theorem sum_binary_digits {L w : ℕ} (hw : w < 2 ^ L) :
    ∑ r : Fin L, (if (w / 2 ^ r.val) % 2 = 1 then 2 ^ r.val else 0) = w := by
  induction L generalizing w with
  | zero =>
    have hw0 : w = 0 := by simpa using hw
    simp [hw0]
  | succ L ih =>
    rw [Fin.sum_univ_succ]
    have hw' : w / 2 < 2 ^ L := by
      rw [pow_succ'] at hw
      omega
    have htail :
        (∑ r : Fin L, if (w / 2 ^ r.succ.val) % 2 = 1 then 2 ^ r.succ.val else 0) =
          2 * (w / 2) := by
      have hterm :
          (∑ r : Fin L, if (w / 2 ^ r.succ.val) % 2 = 1 then 2 ^ r.succ.val else 0) =
            2 * ∑ r : Fin L, if ((w / 2) / 2 ^ r.val) % 2 = 1 then 2 ^ r.val else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hpow : 2 ^ r.succ.val = 2 * 2 ^ r.val := by
          simp [Fin.val_succ, pow_succ']
        rw [hpow, ← Nat.div_div_eq_div_mul]
        split_ifs <;> ring
      rw [hterm, ih hw']
    rw [htail]
    simp only [Fin.val_zero, pow_zero, Nat.div_one]
    have hbit : (if w % 2 = 1 then 1 else 0) = w % 2 := by
      split_ifs <;> omega
    rw [hbit]
    omega

/-- `CC_k(Parity_n) ≤ ⌈n / k⌉` for `k ≥ 1`. -/
theorem compositionComplexity_parity_le {n k : ℕ} (hk : 1 ≤ k) :
    compositionComplexity k (parity (n := n)) ≤ (n + k - 1) / k := by
  refine compositionComplexity_le ?_
  rw [hasComposition_iff]
  let B := (n + k - 1) / k
  let g : Fin B → (Fin n → Bool) → Bool :=
    fun b x => decide (blockWeight (k := k) b.val x % 2 = 1)
  let h : (Fin B → Bool) → Bool := parity
  refine ⟨g, h, fun x => ?_, fun b => ?_⟩
  · have hmod :
        hammingWeight x % 2 =
          (∑ b : Fin B, if g b x = true then 1 else 0) % 2 := by
      rw [← sum_blockWeight_eq_hammingWeight hk x, Finset.sum_nat_mod]
      congr 1
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [g, decide_eq_true_eq]
      split_ifs with hbw <;> omega
    have hhw : hammingWeight (fun b : Fin B => g b x) =
        ∑ b : Fin B, if g b x = true then 1 else 0 := by
      rw [hammingWeight_eq_card, Finset.card_filter]
    rw [Bool.eq_iff_iff, parity_eq_true_iff]
    dsimp only [h]
    rw [parity_eq_true_iff, hhw, hmod]
  · refine isKLocal_of_subset
      (Finset.univ.filter fun i : Fin n => i.val / k = b.val) (block_card_le hk) ?_
    intro x i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [g, blockWeight_flipBit_of_div_ne x hi]

private theorem hasComposition_hammingWeight_bound {n k : ℕ} (hk : 1 ≤ k) :
    HasComposition k (hammingWeight (n := n)) (((n + k - 1) / k) * (Nat.log 2 k + 1)) := by
  rw [hasComposition_iff]
  let B := (n + k - 1) / k
  let L := Nat.log 2 k + 1
  let e : Fin B × Fin L ≃ Fin (B * L) := finProdFinEquiv
  let g : Fin (B * L) → (Fin n → Bool) → Bool := fun j x =>
    let br := e.symm j
    decide ((blockWeight (k := k) br.1.val x / 2 ^ br.2.val) % 2 = 1)
  let h : (Fin (B * L) → Bool) → ℕ := fun y =>
    ∑ b : Fin B, ∑ r : Fin L, if y (e (b, r)) = true then 2 ^ r.val else 0
  refine ⟨g, h, fun x => ?_, fun j => ?_⟩
  · have hlt : ∀ b : Fin B, blockWeight (k := k) b.val x < 2 ^ L := fun b =>
      lt_of_le_of_lt (blockWeight_le hk b.val x) (Nat.lt_pow_succ_log_self (by norm_num) k)
    have hsum : h (fun j => g j x) = ∑ b : Fin B, blockWeight (k := k) b.val x := by
      simp only [h, g, Equiv.symm_apply_apply, decide_eq_true_eq]
      refine Finset.sum_congr rfl fun b _ => ?_
      exact sum_binary_digits (hlt b)
    rw [hsum, sum_blockWeight_eq_hammingWeight hk x]
  · refine isKLocal_of_subset
      (Finset.univ.filter fun i : Fin n => i.val / k = (e.symm j).1.val)
      (block_card_le hk) ?_
    intro x i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [g, blockWeight_flipBit_of_div_ne x hi]

/-- `CC_k(HW_n) ≤ ⌈n / k⌉ · (⌊log₂ k⌋ + 1)` for `k ≥ 1`. -/
theorem compositionComplexity_hammingWeight_le {n k : ℕ} (hk : 1 ≤ k) :
    compositionComplexity k (hammingWeight (n := n)) ≤
      ((n + k - 1) / k) * (Nat.log 2 k + 1) :=
  compositionComplexity_le (hasComposition_hammingWeight_bound hk)

/-- `CC_k(MAJ_n) ≤ ⌈n / k⌉ · (⌊log₂ k⌋ + 1)` for `k ≥ 1`. -/
theorem compositionComplexity_majority_le {n k : ℕ} (hk : 1 ≤ k) :
    compositionComplexity k (majority (n := n)) ≤
      ((n + k - 1) / k) * (Nat.log 2 k + 1) := by
  have hc := hasComposition_hammingWeight_bound (n := n) hk
  rw [hasComposition_iff] at hc
  obtain ⟨g, h, hcomp, hloc⟩ := hc
  refine compositionComplexity_le ((hasComposition_iff _ _ _).mpr ?_)
  refine ⟨g, fun y => decide (n ≤ 2 * h y), fun x => ?_, hloc⟩
  rw [Bool.eq_iff_iff, majority_eq_true_iff, hcomp x, decide_eq_true_eq]

/-! ### Section 2.2: Self-containment, regularization, and lower-bound reduction -/

/-- Fact 10 (part 1): `HW` is a self-containing family (fix coordinates outside `I` to `false`). -/
theorem isSelfContaining_hammingWeight :
    IsSelfContaining (fun n => hammingWeight (n := n)) := by
  rw [isSelfContaining_iff]
  intro n I
  rw [isSubfunction_iff]
  refine ⟨fun _ => false, fun y => ?_⟩
  rw [hammingWeight_extendBy]
  simp

/-- Fact 10 (part 2): `MAJ` is a self-containing family. -/
theorem isSelfContaining_majority :
    IsSelfContaining (fun n => majority (n := n)) := by
  rw [isSelfContaining_iff]
  intro n I
  rw [isSubfunction_iff]
  have hm : I.card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ I
  let w := (n + 1) / 2 - (I.card + 1) / 2
  have hw_le : w ≤ (Finset.univ \ I).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hw_le
  let c : Fin n → Bool := fun i => decide (i ∈ S)
  refine ⟨c, fun y => ?_⟩
  have hwt_c : ((Finset.univ \ I).filter fun i => c i = true).card = w := by
    rw [← hScard]
    congr 1
    ext i
    simp only [Finset.mem_filter, c, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hSsub h, h⟩⟩
  have hwt : hammingWeight (extendBy I c y) = hammingWeight y + w := by
    rw [hammingWeight_extendBy, hwt_c]
  rw [Bool.eq_iff_iff, majority_eq_true_iff_ceil, majority_eq_true_iff_ceil, hwt]
  omega

private theorem apply_castFn {D : Type*} (F : ∀ n, (Fin n → Bool) → D)
    {a b : ℕ} (h : a = b) (x : Fin b → Bool) :
    F a (fun r => x (r.cast h)) = F b x := by
  subst h
  rfl

private theorem extendBy_castFn_flipBit {n a : ℕ} (I : Finset (Fin n)) (c : Fin n → Bool)
    (hI : I.card = a) (x : Fin a → Bool) (i : Fin a) :
    extendBy I c (fun r => flipBit x i (r.cast hI)) =
      flipBit (extendBy I c (fun r => x (r.cast hI)))
        (I.orderEmbOfFin rfl (i.cast hI.symm)) := by
  have hflip :
      (fun r : Fin I.card => flipBit x i (r.cast hI)) =
        flipBit (fun r : Fin I.card => x (r.cast hI)) (i.cast hI.symm) := by
    ext r
    by_cases hr : r = i.cast hI.symm
    · subst hr
      have hcast : (i.cast hI.symm).cast hI = i := Fin.ext rfl
      simp only [hcast, flipBit_self]
    · have hrc : r.cast hI ≠ i := by
        intro heq
        exact hr (Fin.ext (by simpa using congrArg Fin.val heq))
      simp [flipBit_ne _ hr, flipBit_ne _ hrc]
  rw [hflip, extendBy_flipBit]

/-- Taking a subfunction does not increase `k`-composition complexity. -/
theorem hasComposition_of_isSubfunction {n k m : ℕ} {D : Type*} {f : (Fin n → Bool) → D}
    {I : Finset (Fin n)} {f' : (Fin I.card → Bool) → D}
    (hsub : IsSubfunction f I f') (hc : HasComposition k f m) :
    HasComposition k f' m := by
  rw [isSubfunction_iff] at hsub
  rw [hasComposition_iff] at hc ⊢
  obtain ⟨c, hsub_eq⟩ := hsub
  obtain ⟨g, h, hcomp, hloc⟩ := hc
  let g' : Fin m → (Fin I.card → Bool) → Bool := fun j y => g j (extendBy I c y)
  refine ⟨g', h, fun y => ?_, fun j => ?_⟩
  · rw [hsub_eq y, hcomp]
  · rw [isKLocal_iff_card_essentialVars_le]
    have hcard : (essentialVars (g' j)).card ≤ (essentialVars (g j)).card := by
      refine Finset.card_le_card_of_injOn (I.orderEmbOfFin rfl) ?_ ?_
      · intro r hr
        rw [Finset.mem_coe, mem_essentialVars_iff, dependsOn_iff] at hr ⊢
        obtain ⟨y, hy⟩ := hr
        refine ⟨extendBy I c y, ?_⟩
        simpa [g', extendBy_flipBit] using hy
      · intro r₁ _ r₂ _ heq
        exact (I.orderEmbOfFin rfl).injective heq
    exact hcard.trans ((isKLocal_iff_card_essentialVars_le k (g j)).mp (hloc j))

/-- For a self-containing family `F`, `CC_k(F_n)` is monotone in `n` for `k ≥ 1`. -/
theorem compositionComplexity_mono_of_selfContaining {D : Type*}
    {F : ∀ n, (Fin n → Bool) → D} (hF : IsSelfContaining F) {n₁ n₂ k : ℕ}
    (hle : n₁ ≤ n₂) (hk : 1 ≤ k) :
    compositionComplexity k (F n₁) ≤ compositionComplexity k (F n₂) := by
  rw [isSelfContaining_iff] at hF
  have hcard : n₁ ≤ (Finset.univ : Finset (Fin n₂)).card := by simpa using hle
  obtain ⟨I, _, hI⟩ := Finset.exists_subset_card_eq hcard
  have hc : HasComposition k (F I.card) (compositionComplexity k (F n₂)) :=
    hasComposition_of_isSubfunction (hF n₂ I) (hasComposition_compositionComplexity hk (F n₂))
  have hle' : compositionComplexity k (F I.card) ≤ compositionComplexity k (F n₂) :=
    compositionComplexity_le hc
  rw [hI] at hle'
  exact hle'

/-- Lemma 11 (Regularization): Given a `k`-local composition of size `m` for `F_{2n}`, a
self-containing family admits a `k`-local composition of size `m` for `F_n` where every
coordinate is queried by at most `⌊m * k / n⌋` inner functions. -/
theorem lemma_11_bounded_queryCount {D : Type*} {F : ∀ n, (Fin n → Bool) → D}
    (hF : IsSelfContaining F) {n k m : ℕ} (hn : 1 ≤ n)
    (hc : HasComposition k (F (2 * n)) m) :
    ∃ (g : Fin m → (Fin n → Bool) → Bool) (h : (Fin m → Bool) → D),
      (∀ x, F n x = h (fun j => g j x)) ∧
      (∀ j, IsKLocal k (g j)) ∧
      (∀ i, queryCount g i ≤ m * k / n) := by
  rw [isSelfContaining_iff] at hF
  rw [hasComposition_iff] at hc
  obtain ⟨g₀, h₀, hcomp₀, hloc₀⟩ := hc
  let B : Finset (Fin (2 * n)) :=
    Finset.univ.filter fun i => m * k / n < queryCount g₀ i
  have hBsum : B.card * (m * k / n + 1) ≤ m * k := by
    calc
      B.card * (m * k / n + 1) = ∑ _i ∈ B, (m * k / n + 1) := by simp
      _ ≤ ∑ i ∈ B, queryCount g₀ i :=
        Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
      _ ≤ ∑ i : Fin (2 * n), queryCount g₀ i :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ B)
      _ ≤ m * k := sum_queryCount_le hloc₀
  have hlt_mul : m * k < n * (m * k / n + 1) := by
    have hdiv := Nat.div_add_mod (m * k) n
    have hmod : m * k % n < n := Nat.mod_lt _ hn
    nlinarith
  have hBcard : B.card < n := by
    by_contra hge
    push Not at hge
    have : n * (m * k / n + 1) ≤ B.card * (m * k / n + 1) :=
      Nat.mul_le_mul_right _ hge
    omega
  have hcomp_card : n ≤ (Finset.univ \ B).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq hcomp_card
  obtain ⟨c, hsub⟩ := (isSubfunction_iff _ _ _).mp (hF (2 * n) I)
  let emb : Fin n → Fin (2 * n) := fun i => I.orderEmbOfFin rfl (i.cast hIcard.symm)
  let g : Fin m → (Fin n → Bool) → Bool :=
    fun j x => g₀ j (extendBy I c (fun r => x (r.cast hIcard)))
  have hdep_imp : ∀ j i, DependsOn (g j) i → DependsOn (g₀ j) (emb i) := by
    intro j i hi
    rw [dependsOn_iff] at hi ⊢
    obtain ⟨x, hx⟩ := hi
    refine ⟨extendBy I c (fun r => x (r.cast hIcard)), ?_⟩
    simpa [g, emb, extendBy_castFn_flipBit] using hx
  refine ⟨g, h₀, fun x => ?_, fun j => ?_, fun i => ?_⟩
  · rw [← apply_castFn F hIcard x, hsub, hcomp₀]
  · rw [isKLocal_iff_card_essentialVars_le]
    have hle_card : (essentialVars (g j)).card ≤ (essentialVars (g₀ j)).card := by
      refine Finset.card_le_card_of_injOn emb ?_ ?_
      · intro i hi
        rw [Finset.mem_coe, mem_essentialVars_iff] at hi ⊢
        exact hdep_imp j i hi
      · intro i₁ _ i₂ _ heq
        exact Fin.ext (by simpa using congrArg Fin.val ((I.orderEmbOfFin rfl).injective heq))
    exact hle_card.trans ((isKLocal_iff_card_essentialVars_le k (g₀ j)).mp (hloc₀ j))
  · have hq_le : queryCount g i ≤ queryCount g₀ (emb i) := by
      simp only [queryCount_eq_card]
      refine Finset.card_le_card fun j hj => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_essentialVars_iff] at hj ⊢
      exact hdep_imp j i hj
    have hemb_mem : emb i ∈ I := Finset.orderEmbOfFin_mem I rfl (i.cast hIcard.symm)
    have hemb_notB : emb i ∉ B := (Finset.mem_sdiff.mp (hIsub hemb_mem)).2
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hemb_notB
    exact hq_le.trans hemb_notB

/-- Corollary 12: Any lower bound `B(n, k)` established for compositions with bounded query count
`≤ m * k / n` yields `B(⌊n / 2⌋, k) ≤ CC_k(F_n)` for self-containing families. -/
theorem corollary_12_reduction {D : Type*} {F : ∀ n, (Fin n → Bool) → D}
    (hF : IsSelfContaining F) (B : ℕ → ℕ → ℝ)
    (hB : ∀ n ≥ 1, ∀ k ≥ 1, ∀ m,
      (∃ (g : Fin m → (Fin n → Bool) → Bool) (h : (Fin m → Bool) → D),
        (∀ x, F n x = h (fun j => g j x)) ∧
        (∀ j, IsKLocal k (g j)) ∧
        (∀ i, queryCount g i ≤ m * k / n)) →
      B n k ≤ (m : ℝ))
    {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    B (n / 2) k ≤ (compositionComplexity k (F n) : ℝ) := by
  let n' := n / 2
  have hn' : 1 ≤ n' := by omega
  let m' := compositionComplexity k (F (2 * n'))
  have hm'_le : m' ≤ compositionComplexity k (F n) :=
    compositionComplexity_mono_of_selfContaining hF (by omega : 2 * n' ≤ n) hk
  have hc : HasComposition k (F (2 * n')) m' :=
    hasComposition_compositionComplexity hk (F (2 * n'))
  have hreg := lemma_11_bounded_queryCount hF hn' hc
  have hB' : B n' k ≤ (m' : ℝ) := hB n' hn' k hk m' hreg
  exact hB'.trans (Nat.cast_le.mpr hm'_le)

/-! ### Section 5.1 Warmup: Proposition 29 -/

/-- Proposition 29 (deterministic recovery): If `g : Fin m → (Fin n → Bool) → Bool` and
`h : (Fin m → Bool) → ℕ` compute `HW_n` while querying coordinate `i` at most once, then `x_i`
is uniquely determined by `g(x)`. -/
theorem proposition_29_baby_recovery {n m : ℕ}
    {g : Fin m → (Fin n → Bool) → Bool} {h : (Fin m → Bool) → ℕ} {i : Fin n}
    (hcomp : ∀ x, hammingWeight x = h (fun j => g j x)) (hq : queryCount g i ≤ 1) :
    ∃ recover : (Fin m → Bool) → Bool,
      ∀ x : Fin n → Bool, recover (fun j => g j x) = x i := by
  let S : Finset (Fin m) := Finset.univ.filter fun j => i ∈ essentialVars (g j)
  have hSne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    let x₀ : Fin n → Bool := fun _ => false
    have hsame : (fun j => g j (flipBit x₀ i)) = (fun j => g j x₀) := by
      ext j
      have hnd : ¬DependsOn (g j) i := by
        intro hd
        have hj : j ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, (mem_essentialVars_iff _ _).mpr hd⟩
        simp [hemp] at hj
      exact apply_flipBit_of_not_dependsOn hnd x₀
    have hhw : hammingWeight (flipBit x₀ i) = hammingWeight x₀ := by
      rw [hcomp, hcomp, hsame]
    exact hammingWeight_flipBit_ne x₀ i hhw
  have hq' : S.card ≤ 1 := by
    simpa [S, queryCount_eq_card] using hq
  have hScard : S.card = 1 :=
    le_antisymm hq' (Finset.card_pos.mpr hSne)
  obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hScard
  have hnd : ∀ j : Fin m, j ≠ j₀ → ¬DependsOn (g j) i := by
    intro j hne hd
    have hmem : j ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, (mem_essentialVars_iff _ _).mpr hd⟩
    rw [hj₀, Finset.mem_singleton] at hmem
    exact hne hmem
  let recover : (Fin m → Bool) → Bool := fun y =>
    decide (h y = max (h (Function.update y j₀ false)) (h (Function.update y j₀ true)))
  refine ⟨recover, fun x => ?_⟩
  let y : Fin m → Bool := fun j => g j x
  have hflip_ne : g j₀ (flipBit x i) ≠ g j₀ x := by
    intro heq
    have hsame : (fun j => g j (flipBit x i)) = y := by
      ext j
      by_cases hj : j = j₀
      · subst hj; exact heq
      · exact apply_flipBit_of_not_dependsOn (hnd j hj) x
    have hhw : hammingWeight (flipBit x i) = hammingWeight x := by
      rw [hcomp, hcomp, hsame]
    exact hammingWeight_flipBit_ne x i hhw
  have hupd_self : Function.update y j₀ (g j₀ x) = y := by
    ext j
    by_cases hj : j = j₀ <;> simp [y, hj]
  have hupd_flip : Function.update y j₀ (!g j₀ x) = fun j => g j (flipBit x i) := by
    ext j
    by_cases hj : j = j₀
    · subst hj
      simp only [Function.update_self]
      cases hg0 : g j x <;> cases hg1 : g j (flipBit x i) <;> simp_all
    · simp only [Function.update_of_ne hj, y]
      exact (apply_flipBit_of_not_dependsOn (hnd j hj) x).symm
  have hpair :
      max (h (Function.update y j₀ false)) (h (Function.update y j₀ true)) =
        max (hammingWeight x) (hammingWeight (flipBit x i)) := by
    cases hb : g j₀ x
    · have h0 : Function.update y j₀ false = y := by simpa [hb] using hupd_self
      have h1 : Function.update y j₀ true = fun j => g j (flipBit x i) := by
        simpa [hb] using hupd_flip
      rw [h0, h1, ← hcomp x, ← hcomp (flipBit x i)]
    · have h0 : Function.update y j₀ false = fun j => g j (flipBit x i) := by
        simpa [hb] using hupd_flip
      have h1 : Function.update y j₀ true = y := by simpa [hb] using hupd_self
      rw [h0, h1, ← hcomp x, ← hcomp (flipBit x i), max_comm]
  have hy_hw : h y = hammingWeight x := (hcomp x).symm
  simp only [recover, show (fun j => g j x) = y from rfl, hpair, hy_hw]
  cases hxi : x i
  · have hlt : hammingWeight x < hammingWeight (flipBit x i) := by
      rw [hammingWeight_flipBit_of_false hxi]; omega
    simp [max_eq_right hlt.le, hlt.ne]
  · have hlt : hammingWeight (flipBit x i) < hammingWeight x := by
      have := hammingWeight_flipBit_of_true hxi; omega
    simp [max_eq_left hlt.le]

private theorem map_coord_uniform {n : ℕ} (i : Fin n) :
    (uniformOfFintype (Fin n → Bool)).map (fun x => x i) =
      uniformOfFintype Bool := by
  ext b
  rw [PMF.map_apply, uniformOfFintype_apply, tsum_fintype]
  simp only [uniformOfFintype_apply]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hfilt :
      (Finset.univ.filter fun x : Fin n → Bool => b = x i) =
        Finset.univ.filter fun x : Fin n → Bool => x i = b := by
    ext x
    simp [eq_comm]
  rw [hfilt]
  have hbij :
      (Finset.univ.filter fun x : Fin n → Bool => x i = false).card =
        (Finset.univ.filter fun x : Fin n → Bool => x i = true).card := by
    refine Finset.card_bij (fun x _ => flipBit x i) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      simp [hx]
    · intro x₁ _ x₂ _ heq
      exact flipBit_injective i heq
    · intro x hx
      refine ⟨flipBit x i, ?_, flipBit_flipBit x i⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      simp [hx]
  have hsplit :
      (Finset.univ.filter fun x : Fin n → Bool => x i = false).card +
        (Finset.univ.filter fun x : Fin n → Bool => x i = true).card =
        Fintype.card (Fin n → Bool) := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases x i <;> simp
    · refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rw [h1] at h2
      contradiction
  have hcard :
      (Finset.univ.filter fun x : Fin n → Bool => x i = b).card * 2 =
        Fintype.card (Fin n → Bool) := by
    cases b <;> omega
  have hpow : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
  have hpos : (Fintype.card (Fin n → Bool) : ℝ≥0∞) ≠ 0 := by
    rw [hpow]
    positivity
  have htop : (Fintype.card (Fin n → Bool) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  calc
    ((Finset.univ.filter fun x : Fin n → Bool => x i = b).card : ℝ≥0∞) *
        (Fintype.card (Fin n → Bool) : ℝ≥0∞)⁻¹ =
      (((Finset.univ.filter fun x : Fin n → Bool => x i = b).card * 2 : ℕ) : ℝ≥0∞) *
        ((2 : ℝ≥0∞)⁻¹ * (Fintype.card (Fin n → Bool) : ℝ≥0∞)⁻¹) := by
      push_cast
      rw [mul_assoc, ← mul_assoc (2 : ℝ≥0∞), ENNReal.mul_inv_cancel (by norm_num) (by norm_num),
        one_mul]
    _ = (Fintype.card (Fin n → Bool) : ℝ≥0∞) *
        ((2 : ℝ≥0∞)⁻¹ * (Fintype.card (Fin n → Bool) : ℝ≥0∞)⁻¹) := by
      rw [hcard]
    _ = (2 : ℝ≥0∞)⁻¹ := by
      rw [mul_left_comm, ENNReal.mul_inv_cancel hpos htop, mul_one]
    _ = (Fintype.card Bool : ℝ≥0∞)⁻¹ := by simp

/-- Proposition 29 (mutual information): Under the same hypotheses, `I[X_i : g(X)] = 1` when `X`
is uniform on `{0, 1}^n`. -/
theorem proposition_29_baby_mutualInfo {n m : ℕ}
    {g : Fin m → (Fin n → Bool) → Bool} {h : (Fin m → Bool) → ℕ} {i : Fin n}
    (hcomp : ∀ x, hammingWeight x = h (fun j => g j x)) (hq : queryCount g i ≤ 1) :
    mutualInfo ((uniformOfFintype (Fin n → Bool)).map fun x => (x i, fun j => g j x)) = 1 := by
  let μ := uniformOfFintype (Fin n → Bool)
  let joint := μ.map fun x => (x i, fun j => g j x)
  obtain ⟨recover, hrec⟩ := proposition_29_baby_recovery hcomp hq
  have hfst : joint.map Prod.fst = uniformOfFintype Bool := by
    calc
      joint.map Prod.fst = μ.map (fun x => x i) := by
        rw [PMF.map_comp]
        rfl
      _ = uniformOfFintype Bool := map_coord_uniform i
  have hH_fst : entropy (joint.map Prod.fst) = 1 := by
    rw [hfst, entropy_uniform, Fintype.card_bool]
    norm_num
  let φ : (Fin m → Bool) → Bool × (Fin m → Bool) := fun y => (recover y, y)
  have hφ_inj : Function.Injective φ := fun _ _ heq => congrArg Prod.snd heq
  have hjoint_eq : (joint.map Prod.snd).map φ = joint := by
    calc
      (joint.map Prod.snd).map φ = μ.map (fun x => (recover (fun j => g j x), fun j => g j x)) := by
        rw [PMF.map_comp, PMF.map_comp]
        rfl
      _ = joint := by
        congr 1
        ext x
        · exact hrec x
        · rfl
  have hH_joint : entropy joint = entropy (joint.map Prod.snd) := by
    conv_lhs => rw [← hjoint_eq]
    exact entropy_map_of_injective (joint.map Prod.snd) hφ_inj
  rw [mutualInfo_eq, hH_fst, hH_joint]
  ring

end Papers.lipics_ccc_2022_19
