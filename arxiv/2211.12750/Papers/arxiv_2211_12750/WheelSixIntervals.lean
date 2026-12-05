module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Bérczi, Bence Mátravölgyi, Tamás
   Schwarcz, "Weighted exchange distance of basis pairs", arXiv:2211.12750 (v1),
   https://arxiv.org/abs/2211.12750. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12750.WheelFourIntervals

import Mathlib.Tactic.Linarith

/-!
# Opposite-Orientation Exchanges for Six-or-More-Interval Wheel Colorings

This module formalizes the simultaneous two-weight opposite-orientation exchange lemma (Section 4,
Lemma 6: colorings with at least `6` spoke intervals) on `wheelMatroid m` (`3 ≤ m`) from Kristóf
Bérczi, Bence Mátravölgyi, and Tamás Schwarcz, *Weighted exchange distance of basis pairs*
(`arXiv:2211.12750v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2211_12750.exists_isExchangeSeq_wheelMatroid_two_weights_of_six_le`: for any
  two colorings `P₁, P₂` of `wheelMatroid m` (`3 ≤ m`) with opposite orientations where `P₁` has
  at least `6` spoke intervals, and any two weight functions `w₁, w₂` nonnegative on
  `(wheelMatroid m).E`, there exists a valid symmetric exchange sequence from `P₁` to `P₂` with
  `w₁`-weight at most `setWeight w₁ (wheelMatroid m).E`, `w₂`-weight at most
  `setWeight w₂ (wheelMatroid m).E`, and using every edge at most twice.

## Source correspondence

In `weighted.tex`:
- Section 4, Lemma 6 (, lines 448–516):
  `exists_isExchangeSeq_wheelMatroid_two_weights_of_six_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_12750

open Set Matroid
open scoped Graph Sym2 ENNReal

/-! ### 1. Cyclic modular arithmetic and boundary interval partition -/

section CyclicIntervalPartition

private lemma sub_add_mod_eq {n s t : ℕ} (hn : 0 < n) (ht : t < n) :
    ((s + t) % n + n - s % n) % n = t := by
  have hs : s % n < n := Nat.mod_lt _ hn
  rw [Nat.add_mod s t n, Nat.mod_eq_of_lt ht]
  by_cases hst : s % n + t < n
  · rw [Nat.mod_eq_of_lt hst, show s % n + t + n - s % n = t + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt ht]
  · rw [show s % n + t = (s % n + t - n) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : s % n + t - n < n),
      show s % n + t - n + n - s % n = t by omega, Nat.mod_eq_of_lt ht]

private lemma add_mod_eq_add_mod_iff {n s a b : ℕ} (hn : 0 < n) (ha : a < n) (hb : b < n) :
    (s + a) % n = (s + b) % n ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  rw [← sub_add_mod_eq hn ha, h, sub_add_mod_eq hn hb]

private lemma add_sub_mod_eq {n s r : ℕ} (hn : 0 < n) (hr : r < n) :
    (s + (r + n - s % n) % n) % n = r := by
  have hs : s % n < n := Nat.mod_lt _ hn
  have h1 := Nat.add_mod (s % n) (r + n - s % n) n
  rw [Nat.mod_mod] at h1
  calc
    (s + (r + n - s % n) % n) % n
        = (s % n + (r + n - s % n) % n % n) % n := Nat.add_mod _ _ _
    _ = (s % n + (r + n - s % n) % n) % n := by rw [Nat.mod_mod]
    _ = (s % n + (r + n - s % n)) % n := h1.symm
    _ = (r + n) % n := by rw [show s % n + (r + n - s % n) = r + n by omega]
    _ = r := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hr]

private noncomputable def bndSeq {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) (b₀ : Fin m) (j : ℕ) : Fin m :=
  (wheelStepBnd hm hS hSc)^[j] b₀

private lemma bndSeq_succ {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) (b₀ : Fin m) (j : ℕ) :
    bndSeq hm hS hSc b₀ (j + 1) = wheelStepBnd hm hS hSc (bndSeq hm hS hSc b₀ j) :=
  Function.iterate_succ_apply' _ _ _

private lemma bndSeq_mem {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) {b₀ : Fin m}
    (hb₀ : b₀ ∈ wheelBoundaryIndices hm S) (j : ℕ) :
    bndSeq hm hS hSc b₀ j ∈ wheelBoundaryIndices hm S := by
  induction j with
  | zero => exact hb₀
  | succ j _ => rw [bndSeq_succ]; exact wheelStepBnd_mem hm hS hSc _

private lemma bndSeq_add_mem_iff {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) {b₀ : Fin m}
    (hb₀ : b₀ ∈ wheelBoundaryIndices hm S) (j t : ℕ) :
    bndSeq hm hS hSc b₀ (j + t) ∈ S ↔ (bndSeq hm hS hSc b₀ j ∈ S ↔ Even t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← add_assoc, bndSeq_succ,
      wheelStepBnd_mem_iff hm hS hSc (bndSeq_mem hm hS hSc hb₀ (j + t)), ih, Nat.even_add_one]
    tauto

private lemma bndSeq_period_le {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) {b₀ : Fin m}
    (hb₀ : b₀ ∈ wheelBoundaryIndices hm S) {p : ℕ} (hp : 0 < p)
    (hper : bndSeq hm hS hSc b₀ p = b₀) :
    wheelIntervalCount hm S ≤ p := by
  have hadd : ∀ j, bndSeq hm hS hSc b₀ (j + p) = bndSeq hm hS hSc b₀ j := fun j ↦ by
    rw [bndSeq, Function.iterate_add_apply]; exact congrArg ((wheelStepBnd hm hS hSc)^[j]) hper
  have hmul : ∀ q r, bndSeq hm hS hSc b₀ (p * q + r) = bndSeq hm hS hSc b₀ r := by
    intro q; induction q with
    | zero => intro r; simp
    | succ q ih => intro r; rw [Nat.mul_succ, add_right_comm, hadd, ih]
  have hmod : ∀ k, bndSeq hm hS hSc b₀ k = bndSeq hm hS hSc b₀ (k % p) := fun k ↦ by
    conv_lhs => rw [← Nat.div_add_mod k p]
    exact hmul (k / p) (k % p)
  have hsub : wheelBoundaryIndices hm S ⊆
      Set.range (fun i : Fin p ↦ bndSeq hm hS hSc b₀ i.val) := by
    intro y hy
    obtain ⟨r, hr⟩ := exists_wheelStepBnd_iterate_eq hm hS hSc hb₀ hy
    change bndSeq hm hS hSc b₀ (r + 1) = y at hr
    rw [hmod] at hr
    exact ⟨⟨(r + 1) % p, Nat.mod_lt _ hp⟩, hr⟩
  have hle := ncard_le_ncard hsub (Set.toFinite _)
  have hrange : (Set.range (fun i : Fin p ↦ bndSeq hm hS hSc b₀ i.val)).ncard ≤ p := by
    rw [← Set.image_univ]
    calc ((fun i : Fin p ↦ bndSeq hm hS hSc b₀ i.val) '' Set.univ).ncard
        ≤ (Set.univ : Set (Fin p)).ncard := Set.ncard_image_le (Set.toFinite _)
      _ = p := by rw [Set.ncard_univ, Nat.card_fin]
  rw [← wheelIntervalCount_def] at hle
  omega

private lemma bndSeq_cancel {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) {b₀ : Fin m}
    (hb₀ : b₀ ∈ wheelBoundaryIndices hm S) (a d : ℕ)
    (heq : bndSeq hm hS hSc b₀ (a + d) = bndSeq hm hS hSc b₀ a) :
    bndSeq hm hS hSc b₀ d = b₀ := by
  induction a with
  | zero => simpa [bndSeq] using heq
  | succ a ih =>
    rw [Nat.succ_add, bndSeq_succ, bndSeq_succ] at heq
    exact ih (wheelStepBnd_injOn hm hS hSc (bndSeq_mem hm hS hSc hb₀ (a + d))
      (bndSeq_mem hm hS hSc hb₀ a) heq)

private lemma bndSeq_injOn_lt {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) {b₀ : Fin m}
    (hb₀ : b₀ ∈ wheelBoundaryIndices hm S) {a b : ℕ}
    (ha : a < wheelIntervalCount hm S) (hb : b < wheelIntervalCount hm S)
    (heq : bndSeq hm hS hSc b₀ a = bndSeq hm hS hSc b₀ b) : a = b := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have h0 := bndSeq_cancel hm hS hSc hb₀ a (b - a)
      (by rw [Nat.add_sub_cancel' hlt.le]; exact heq.symm)
    have hle := bndSeq_period_le hm hS hSc hb₀ (by omega) h0
    omega
  · rfl
  · have h0 := bndSeq_cancel hm hS hSc hb₀ b (a - b)
      (by rw [Nat.add_sub_cancel' hgt.le]; exact heq)
    have hle := bndSeq_period_le hm hS hSc hb₀ (by omega) h0
    omega

private lemma bndSeq_range_eq {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) {b₀ : Fin m}
    (hb₀ : b₀ ∈ wheelBoundaryIndices hm S) :
    Set.range (fun i : Fin (wheelIntervalCount hm S) ↦ bndSeq hm hS hSc b₀ i.val) =
      wheelBoundaryIndices hm S := by
  refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
  · rintro _ ⟨i, rfl⟩; exact bndSeq_mem hm hS hSc hb₀ i.val
  · have hinj : Function.Injective
        (fun i : Fin (wheelIntervalCount hm S) ↦ bndSeq hm hS hSc b₀ i.val) :=
      fun i j h ↦ Fin.ext (bndSeq_injOn_lt hm hS hSc hb₀ i.isLt j.isLt h)
    rw [Set.ncard_range_of_injective hinj, Nat.card_fin, wheelIntervalCount_def]

private lemma bndSeq_period {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) {b₀ : Fin m}
    (hb₀ : b₀ ∈ wheelBoundaryIndices hm S) :
    bndSeq hm hS hSc b₀ (wheelIntervalCount hm S) = b₀ := by
  let n := wheelIntervalCount hm S
  have hmem : bndSeq hm hS hSc b₀ n ∈ wheelBoundaryIndices hm S := bndSeq_mem hm hS hSc hb₀ n
  rw [← bndSeq_range_eq hm hS hSc hb₀] at hmem
  obtain ⟨i, hi⟩ := hmem
  dsimp only at hi
  by_cases hi0 : i.val = 0
  · rw [← hi, hi0]; rfl
  · exfalso
    have h0 := bndSeq_cancel hm hS hSc hb₀ i.val (n - i.val)
      (by rw [Nat.add_sub_cancel' i.isLt.le]; exact hi.symm)
    have hle := bndSeq_period_le hm hS hSc hb₀ (by omega) h0
    omega

private lemma bndSeq_mod {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) {b₀ : Fin m}
    (hb₀ : b₀ ∈ wheelBoundaryIndices hm S) (j : ℕ) :
    bndSeq hm hS hSc b₀ (j % wheelIntervalCount hm S) = bndSeq hm hS hSc b₀ j := by
  let n := wheelIntervalCount hm S
  have hadd : ∀ k, bndSeq hm hS hSc b₀ (k + n) = bndSeq hm hS hSc b₀ k := fun k ↦ by
    rw [bndSeq, Function.iterate_add_apply]
    exact congrArg ((wheelStepBnd hm hS hSc)^[k]) (bndSeq_period hm hS hSc hb₀)
  have hmul : ∀ q r, bndSeq hm hS hSc b₀ (n * q + r) = bndSeq hm hS hSc b₀ r := by
    intro q; induction q with
    | zero => intro r; simp
    | succ q ih => intro r; rw [Nat.mul_succ, add_right_comm, hadd, ih]
  conv_rhs => rw [← Nat.div_add_mod j n]
  exact (hmul (j / n) (j % n)).symm

private lemma bndSeq_mod_eq_iff {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) {b₀ : Fin m}
    (hb₀ : b₀ ∈ wheelBoundaryIndices hm S) (a b : ℕ) :
    bndSeq hm hS hSc b₀ a = bndSeq hm hS hSc b₀ b ↔
      a % wheelIntervalCount hm S = b % wheelIntervalCount hm S := by
  have hn : 0 < wheelIntervalCount hm S := by
    have := two_le_wheelIntervalCount hm hS hSc; omega
  constructor
  · intro heq
    rw [← bndSeq_mod hm hS hSc hb₀ a, ← bndSeq_mod hm hS hSc hb₀ b] at heq
    exact bndSeq_injOn_lt hm hS hSc hb₀ (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) heq
  · intro hmod
    rw [← bndSeq_mod hm hS hSc hb₀ a, ← bndSeq_mod hm hS hSc hb₀ b, hmod]

private noncomputable def cycInt {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) (b₀ : Fin m) (j : ℕ) : Set (Fin m) :=
  wheelIntervalAt hm hS hSc (bndSeq hm hS hSc b₀ j)

private lemma cycInt_mod {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) {b₀ : Fin m}
    (hb₀ : b₀ ∈ wheelBoundaryIndices hm S) (j : ℕ) :
    cycInt hm hS hSc b₀ (j % wheelIntervalCount hm S) = cycInt hm hS hSc b₀ j := by
  rw [cycInt, bndSeq_mod hm hS hSc hb₀, cycInt]

private lemma cycInt_add_mod {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) {b₀ : Fin m}
    (hb₀ : b₀ ∈ wheelBoundaryIndices hm S) (s r : ℕ) :
    cycInt hm hS hSc b₀ (s + r % wheelIntervalCount hm S) = cycInt hm hS hSc b₀ (s + r) := by
  let n := wheelIntervalCount hm S
  rw [← cycInt_mod hm hS hSc hb₀ (s + r % n), ← cycInt_mod hm hS hSc hb₀ (s + r),
    Nat.add_mod s (r % n) n, Nat.mod_mod, ← Nat.add_mod s r n]

private lemma cycInt_nonempty {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) {b₀ : Fin m}
    (hb₀ : b₀ ∈ wheelBoundaryIndices hm S) (j : ℕ) :
    (cycInt hm hS hSc b₀ j).Nonempty :=
  ⟨bndSeq hm hS hSc b₀ j, self_mem_wheelIntervalAt hm hS hSc (bndSeq_mem hm hS hSc hb₀ j)⟩

private lemma cycInt_disjoint_of_mod_ne {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) {b₀ : Fin m}
    (hb₀ : b₀ ∈ wheelBoundaryIndices hm S) {a b : ℕ}
    (hne : a % wheelIntervalCount hm S ≠ b % wheelIntervalCount hm S) :
    Disjoint (cycInt hm hS hSc b₀ a) (cycInt hm hS hSc b₀ b) :=
  wheelIntervalAt_disjoint hm hS hSc (mt (bndSeq_mod_eq_iff hm hS hSc hb₀ a b).mp hne)

private lemma iUnion_cycInt_eq_univ {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) {b₀ : Fin m}
    (hb₀ : b₀ ∈ wheelBoundaryIndices hm S) :
    (⋃ i : Fin (wheelIntervalCount hm S), cycInt hm hS hSc b₀ i.val) = Set.univ := by
  refine Subset.antisymm (subset_univ _) fun z _ ↦ ?_
  have hbz := wheelNextBnd_mem hm hS hSc z
  rw [← bndSeq_range_eq hm hS hSc hb₀] at hbz
  obtain ⟨i, hi⟩ := hbz
  exact mem_iUnion.mpr ⟨i, (mem_wheelIntervalAt hm hS hSc).mpr hi.symm⟩

private lemma exists_unique_cycInt {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) {b₀ : Fin m}
    (hb₀ : b₀ ∈ wheelBoundaryIndices hm S) (s : ℕ) (z : Fin m) :
    ∃ t < wheelIntervalCount hm S, z ∈ cycInt hm hS hSc b₀ (s + t) := by
  let n := wheelIntervalCount hm S
  have hn : 0 < n := by have := two_le_wheelIntervalCount hm hS hSc; omega
  have hz := iUnion_cycInt_eq_univ hm hS hSc hb₀ ▸ mem_univ z
  obtain ⟨i, hi⟩ := mem_iUnion.mp hz
  let t := (i.val + n - s % n) % n
  refine ⟨t, Nat.mod_lt _ hn, ?_⟩
  rw [← cycInt_mod hm hS hSc hb₀, add_sub_mod_eq hn i.isLt]
  exact hi

end CyclicIntervalPartition

/-! ### 2. Block intervals, spoke-flip subsets, and weight decomposition -/

section BlockIntervalsAndWeights

private noncomputable def blockSet {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) (b₀ : Fin m)
    (s len : ℕ) : Set (Fin m) :=
  ⋃ t : Fin len, cycInt hm hS hSc b₀ (s + t.val)

private lemma mem_blockSet_of_cycInt {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) {b₀ : Fin m}
    (hb₀ : b₀ ∈ wheelBoundaryIndices hm S) {s len r : ℕ}
    (hlen : len ≤ wheelIntervalCount hm S) (hr : r < wheelIntervalCount hm S)
    {z : Fin m} (hz : z ∈ cycInt hm hS hSc b₀ (s + r)) :
    z ∈ blockSet hm hS hSc b₀ s len ↔ r < len := by
  have hn : 0 < wheelIntervalCount hm S := by
    have := two_le_wheelIntervalCount hm hS hSc; omega
  constructor
  · intro hzB
    obtain ⟨u, hu⟩ := mem_iUnion.mp hzB
    by_contra hge
    have hdj := cycInt_disjoint_of_mod_ne hm hS hSc hb₀
      (mt (add_mod_eq_add_mod_iff (s := s) hn hr (u.isLt.trans_le hlen)).mp (by omega))
    exact hdj.notMem_of_mem_left hz hu
  · intro hlt
    exact mem_iUnion.mpr ⟨⟨r, hlt⟩, hz⟩

private lemma cycInt_subset_blockSet_iff {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) {b₀ : Fin m}
    (hb₀ : b₀ ∈ wheelBoundaryIndices hm S) {s len r : ℕ}
    (hlen : len ≤ wheelIntervalCount hm S) :
    cycInt hm hS hSc b₀ (s + r) ⊆ blockSet hm hS hSc b₀ s len ↔
      r % wheelIntervalCount hm S < len := by
  let n := wheelIntervalCount hm S
  have hn : 0 < n := by have := two_le_wheelIntervalCount hm hS hSc; omega
  have hr_eq : cycInt hm hS hSc b₀ (s + r) = cycInt hm hS hSc b₀ (s + r % n) := by
    rw [← cycInt_mod hm hS hSc hb₀ (s + r), ← cycInt_mod hm hS hSc hb₀ (s + r % n),
      Nat.add_mod s r n, Nat.add_mod s (r % n) n, Nat.mod_mod]
  rw [hr_eq]
  obtain ⟨z, hz⟩ := cycInt_nonempty hm hS hSc hb₀ (s + r % n)
  exact ⟨fun hsub ↦ (mem_blockSet_of_cycInt hm hS hSc hb₀ hlen (Nat.mod_lt _ hn) hz).mp (hsub hz),
    fun hlt w hw ↦ (mem_blockSet_of_cycInt hm hS hSc hb₀ hlen (Nat.mod_lt _ hn) hw).mpr hlt⟩

private lemma two_le_ncard_blockSet {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) {b₀ : Fin m}
    (hb₀ : b₀ ∈ wheelBoundaryIndices hm S) {s len : ℕ}
    (hlen2 : 2 ≤ len) (hlen_le : len ≤ wheelIntervalCount hm S) :
    2 ≤ (blockSet hm hS hSc b₀ s len).ncard := by
  have hn : 0 < wheelIntervalCount hm S := by omega
  obtain ⟨z₀, hz₀⟩ := cycInt_nonempty hm hS hSc hb₀ (s + 0)
  obtain ⟨z₁, hz₁⟩ := cycInt_nonempty hm hS hSc hb₀ (s + 1)
  have hne : z₀ ≠ z₁ := by
    intro h
    have hdj := cycInt_disjoint_of_mod_ne hm hS hSc hb₀
      (mt (add_mod_eq_add_mod_iff (s := s) (a := 0) (b := 1) hn
        (by omega) (by omega)).mp (by omega))
    exact hdj.notMem_of_mem_left hz₀ (h ▸ hz₁)
  have hsub : ({z₀, z₁} : Set (Fin m)) ⊆ blockSet hm hS hSc b₀ s len := by
    rintro z (rfl | rfl)
    · exact mem_iUnion.mpr ⟨⟨0, by omega⟩, hz₀⟩
    · exact mem_iUnion.mpr ⟨⟨1, by omega⟩, hz₁⟩
  have hle := ncard_le_ncard hsub (Set.toFinite _)
  rwa [Set.ncard_pair hne] at hle

private lemma two_le_ncard_compl_blockSet {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) {b₀ : Fin m}
    (hb₀ : b₀ ∈ wheelBoundaryIndices hm S) {s len : ℕ}
    (hlen2 : 2 ≤ len) (hlen_add : len + 2 ≤ wheelIntervalCount hm S) :
    2 ≤ (Set.univ \ blockSet hm hS hSc b₀ s len).ncard := by
  have hn : 0 < wheelIntervalCount hm S := by omega
  obtain ⟨z₀, hz₀⟩ := cycInt_nonempty hm hS hSc hb₀ (s + len)
  obtain ⟨z₁, hz₁⟩ := cycInt_nonempty hm hS hSc hb₀ (s + (len + 1))
  have hnot0 : z₀ ∉ blockSet hm hS hSc b₀ s len :=
    (mem_blockSet_of_cycInt hm hS hSc hb₀ (by omega) (by omega) hz₀).not.mpr (by omega)
  have hnot1 : z₁ ∉ blockSet hm hS hSc b₀ s len :=
    (mem_blockSet_of_cycInt hm hS hSc hb₀ (by omega) (by omega) hz₁).not.mpr (by omega)
  have hne : z₀ ≠ z₁ := by
    intro h
    have hdj := cycInt_disjoint_of_mod_ne hm hS hSc hb₀
      (mt (add_mod_eq_add_mod_iff (s := s) (a := len) (b := len + 1) hn
        (by omega) (by omega)).mp (by omega))
    exact hdj.notMem_of_mem_left hz₀ (h ▸ hz₁)
  have hsub : ({z₀, z₁} : Set (Fin m)) ⊆ Set.univ \ blockSet hm hS hSc b₀ s len := by
    rintro z (rfl | rfl) <;> exact ⟨trivial, by assumption⟩
  have hle := ncard_le_ncard hsub (Set.toFinite _)
  rwa [Set.ncard_pair hne] at hle

private lemma wheelIntervalCount_blockSet {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) {b₀ : Fin m}
    (hb₀ : b₀ ∈ wheelBoundaryIndices hm S) {s len : ℕ}
    (hlen2 : 2 ≤ len) (hlen_add : len + 2 ≤ wheelIntervalCount hm S) :
    wheelIntervalCount hm (blockSet hm hS hSc b₀ s len) = 2 := by
  let n := wheelIntervalCount hm S
  have hn : 0 < n := by omega
  let B := blockSet hm hS hSc b₀ s len
  have hbnd_eq : wheelBoundaryIndices hm B =
      {bndSeq hm hS hSc b₀ (s + (len - 1)), bndSeq hm hS hSc b₀ (s + (n - 1))} := by
    ext z
    rw [mem_wheelBoundaryIndices_iff, mem_insert_iff, mem_singleton_iff]
    by_cases hzb : z ∈ wheelBoundaryIndices hm S
    · obtain ⟨t, ht_lt, hzt⟩ := exists_unique_cycInt hm hS hSc hb₀ s z
      have hzb_eq : z = bndSeq hm hS hSc b₀ (s + t) := by
        change wheelNextBnd hm hS hSc z = bndSeq hm hS hSc b₀ (s + t) at hzt
        rwa [wheelNextBnd_of_mem hm hS hSc hzb] at hzt
      have hnz : wheelNext hm z ∈ cycInt hm hS hSc b₀ (s + (t + 1)) := by
        change wheelNextBnd hm hS hSc (wheelNext hm z) = bndSeq hm hS hSc b₀ (s + (t + 1))
        rw [← wheelStepBnd_def, hzb_eq, ← add_assoc, bndSeq_succ]
      have hzB : z ∈ B ↔ t < len :=
        mem_blockSet_of_cycInt hm hS hSc hb₀ (by omega) ht_lt hzt
      have hnzB : wheelNext hm z ∈ B ↔ (t + 1) % n < len := by
        by_cases hlast : t + 1 < n
        · rw [Nat.mod_eq_of_lt hlast]
          exact mem_blockSet_of_cycInt hm hS hSc hb₀ (by omega) hlast hnz
        · have htn : t + 1 = n := by omega
          rw [htn, Nat.mod_self]
          have hnz0 : wheelNext hm z ∈ cycInt hm hS hSc b₀ (s + 0) := by
            rw [← Nat.mod_self n, cycInt_add_mod hm hS hSc hb₀, ← htn]
            exact hnz
          exact mem_blockSet_of_cycInt hm hS hSc hb₀ (by omega) hn hnz0
      rw [hzB, hnzB, hzb_eq, bndSeq_mod_eq_iff hm hS hSc hb₀, bndSeq_mod_eq_iff hm hS hSc hb₀,
        add_mod_eq_add_mod_iff (s := s) hn ht_lt (by omega),
        add_mod_eq_add_mod_iff (s := s) hn ht_lt (by omega)]
      by_cases hlast : t + 1 < n
      · rw [Nat.mod_eq_of_lt hlast]; omega
      · have htn : t = n - 1 := by omega
        rw [htn, show n - 1 + 1 = n by omega, Nat.mod_self]; omega
    · have hnb : wheelNextBnd hm hS hSc z = wheelNextBnd hm hS hSc (wheelNext hm z) :=
        wheelNextBnd_of_notMem hm hS hSc hzb
      have hiff_z : z ∈ B ↔ wheelNext hm z ∈ B := by
        simp only [B, blockSet, mem_iUnion, cycInt, mem_wheelIntervalAt, hnb]
      refine iff_of_false (not_not.mpr hiff_z) ?_
      rintro (rfl | rfl) <;> exact hzb (bndSeq_mem hm hS hSc hb₀ _)
  have hne : bndSeq hm hS hSc b₀ (s + (len - 1)) ≠ bndSeq hm hS hSc b₀ (s + (n - 1)) := by
    rw [ne_eq, bndSeq_mod_eq_iff hm hS hSc hb₀,
      add_mod_eq_add_mod_iff (s := s) hn (by omega) (by omega)]
    omega
  rw [wheelIntervalCount_def, hbnd_eq, Set.ncard_pair hne]

private def flipIdx {n : ℕ} (_hn : 0 < n) (len s : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun r : Fin n ↦
    let t := (r.val + n - s % n) % n
    (t < len ∧ Odd t) ∨ (len ≤ t ∧ Even t)

private lemma mem_flipIdx_add {n : ℕ} (hn : 0 < n) {len s t : ℕ} (ht : t < n) :
    (⟨(s + t) % n, Nat.mod_lt _ hn⟩ : Fin n) ∈ flipIdx hn len s ↔
      (t < len ∧ Odd t) ∨ (len ≤ t ∧ Even t) := by
  simp only [flipIdx, Finset.mem_filter, Finset.mem_univ, true_and, sub_add_mod_eq hn ht]

private lemma fin_eq_add_sub_mod {n : ℕ} (hn : 0 < n) (s : ℕ) (r : Fin n) :
    r = ⟨(s + (r.val + n - s % n) % n) % n, Nat.mod_lt _ hn⟩ :=
  Fin.ext (add_sub_mod_eq hn r.isLt).symm

private noncomputable def flipSet {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) (b₀ : Fin m)
    (F : Finset (Fin (wheelIntervalCount hm S))) : Set (Fin m) :=
  ⋃ i ∈ F, cycInt hm hS hSc b₀ i.val

private lemma mem_flipSet_iff {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) {b₀ : Fin m}
    (hb₀ : b₀ ∈ wheelBoundaryIndices hm S) (hn : 0 < wheelIntervalCount hm S)
    {s len t : ℕ} (ht : t < wheelIntervalCount hm S) {z : Fin m}
    (hz : z ∈ cycInt hm hS hSc b₀ (s + t)) :
    z ∈ flipSet hm hS hSc b₀ (flipIdx hn len s) ↔
      (t < len ∧ Odd t) ∨ (len ≤ t ∧ Even t) := by
  let n := wheelIntervalCount hm S
  let r : Fin n := ⟨(s + t) % n, Nat.mod_lt _ hn⟩
  have hzr : z ∈ cycInt hm hS hSc b₀ r.val := by
    change z ∈ cycInt hm hS hSc b₀ ((s + t) % n)
    rwa [cycInt_mod hm hS hSc hb₀]
  constructor
  · intro hmem
    obtain ⟨i, hiF, hzi⟩ := mem_iUnion₂.mp hmem
    have hir : i = r := by
      by_contra hne
      have hdj := cycInt_disjoint_of_mod_ne hm hS hSc hb₀ (a := i.val) (b := r.val) (by
        rw [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt r.isLt]
        exact fun heq ↦ hne (Fin.ext heq))
      exact hdj.notMem_of_mem_left hzi hzr
    exact (mem_flipIdx_add hn ht).mp (hir ▸ hiF)
  · intro hcond
    exact mem_iUnion₂.mpr ⟨r, (mem_flipIdx_add hn ht).mpr hcond, hzr⟩

private lemma symmDiff_flipSet_of_mem {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) {b₀ : Fin m}
    (hb₀ : b₀ ∈ wheelBoundaryIndices hm S) (hn : 0 < wheelIntervalCount hm S)
    {s len : ℕ} (hlen : len ≤ wheelIntervalCount hm S)
    (hbs : bndSeq hm hS hSc b₀ s ∈ S) :
    symmDiff S (flipSet hm hS hSc b₀ (flipIdx hn len s)) = blockSet hm hS hSc b₀ s len := by
  ext z
  obtain ⟨t, ht_lt, hzt⟩ := exists_unique_cycInt hm hS hSc hb₀ s z
  have hzS : z ∈ S ↔ Even t := by
    have hnb : wheelNextBnd hm hS hSc z = bndSeq hm hS hSc b₀ (s + t) := hzt
    simp only [mem_iff_wheelNextBnd_mem hm hS hSc z, hnb, bndSeq_add_mem_iff hm hS hSc hb₀,
      hbs, true_iff]
  have hzF : z ∈ flipSet hm hS hSc b₀ (flipIdx hn len s) ↔
      (t < len ∧ Odd t) ∨ (len ≤ t ∧ Even t) :=
    mem_flipSet_iff hm hS hSc hb₀ hn ht_lt hzt
  have hzB : z ∈ blockSet hm hS hSc b₀ s len ↔ t < len :=
    mem_blockSet_of_cycInt hm hS hSc hb₀ hlen ht_lt hzt
  rw [symmDiff_def, mem_union, mem_sdiff, mem_sdiff, hzS, hzF, hzB]
  rcases lt_or_ge t len with hlt | hge <;> rcases Nat.even_or_odd t with hev | hodd
  · have hno := Nat.not_odd_iff_even.mpr hev
    have hnl := not_le_of_gt hlt
    tauto
  · have hne := Nat.not_even_iff_odd.mpr hodd
    tauto
  · have hnlt := not_lt_of_ge hge
    tauto
  · have hne := Nat.not_even_iff_odd.mpr hodd
    have hnlt := not_lt_of_ge hge
    tauto

private lemma symmDiff_flipSet_of_notMem {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) {b₀ : Fin m}
    (hb₀ : b₀ ∈ wheelBoundaryIndices hm S) (hn : 0 < wheelIntervalCount hm S)
    {s len : ℕ} (hlen : len ≤ wheelIntervalCount hm S)
    (hbs : bndSeq hm hS hSc b₀ s ∉ S) :
    symmDiff S (flipSet hm hS hSc b₀ (flipIdx hn len s)) =
      Set.univ \ blockSet hm hS hSc b₀ s len := by
  ext z
  obtain ⟨t, ht_lt, hzt⟩ := exists_unique_cycInt hm hS hSc hb₀ s z
  have hzS : z ∈ S ↔ Odd t := by
    have hnb : wheelNextBnd hm hS hSc z = bndSeq hm hS hSc b₀ (s + t) := hzt
    simp only [mem_iff_wheelNextBnd_mem hm hS hSc z, hnb, bndSeq_add_mem_iff hm hS hSc hb₀,
      hbs, false_iff, Nat.not_even_iff_odd]
  have hzF : z ∈ flipSet hm hS hSc b₀ (flipIdx hn len s) ↔
      (t < len ∧ Odd t) ∨ (len ≤ t ∧ Even t) :=
    mem_flipSet_iff hm hS hSc hb₀ hn ht_lt hzt
  have hzB : z ∈ blockSet hm hS hSc b₀ s len ↔ t < len :=
    mem_blockSet_of_cycInt hm hS hSc hb₀ hlen ht_lt hzt
  simp only [symmDiff_def, mem_union, mem_sdiff, mem_univ, true_and, hzS, hzF, hzB]
  rcases lt_or_ge t len with hlt | hge <;> rcases Nat.even_or_odd t with hev | hodd
  · have hno := Nat.not_odd_iff_even.mpr hev
    have hnl := not_le_of_gt hlt
    tauto
  · have hne := Nat.not_even_iff_odd.mpr hodd
    tauto
  · have hno := Nat.not_odd_iff_even.mpr hev
    have hnlt := not_lt_of_ge hge
    tauto
  · have hne := Nat.not_even_iff_odd.mpr hodd
    have hnlt := not_lt_of_ge hge
    tauto

private lemma disjoint_flipIdx_succ {n : ℕ} (hn : 0 < n) {len : ℕ}
    (hlen_odd : Odd len) (hlen2 : 2 ≤ len) (hlen_le : len ≤ n) (s : ℕ) :
    Disjoint (flipIdx hn len s) (flipIdx hn len (s + 1)) := by
  rw [Finset.disjoint_left]
  intro r hr1 hr2
  let t := (r.val + n - s % n) % n
  have ht_lt : t < n := Nat.mod_lt _ hn
  have hr_eq : r = ⟨(s + t) % n, Nat.mod_lt _ hn⟩ := fin_eq_add_sub_mod hn s r
  rw [hr_eq, mem_flipIdx_add hn ht_lt] at hr1
  rcases Nat.eq_or_lt_of_le (Nat.zero_le t) with h0 | ht_pos
  · rw [← h0] at hr1
    rcases hr1 with ⟨_, hodd⟩ | ⟨hle, _⟩
    · exact absurd hodd (by decide)
    · omega
  · have hr_eq' : r = ⟨(s + 1 + (t - 1)) % n, Nat.mod_lt _ hn⟩ := by
      rw [hr_eq]; congr 2; omega
    rw [hr_eq', mem_flipIdx_add hn (by omega : t - 1 < n)] at hr2
    have hlt_eq : t ≠ len := by
      rintro rfl
      rcases hr1 with ⟨hlt, _⟩ | ⟨_, hev⟩
      · exact absurd hlt (lt_irrefl _)
      · exact (Nat.not_even_iff_odd.mpr hlen_odd) hev
    rcases hr1 with ⟨hlt1, hodd1⟩ | ⟨hle1, hev1⟩ <;>
      rcases hr2 with ⟨hlt2, hodd2⟩ | ⟨hle2, hev2⟩
    · obtain ⟨k, hk⟩ := hodd1
      have : Even (t - 1) := by
        rw [hk, show 2 * k + 1 - 1 = 2 * k by omega]; exact even_two_mul k
      exact absurd hodd2 (Nat.not_odd_iff_even.mpr this)
    · omega
    · omega
    · obtain ⟨k, hk⟩ := hev1
      have : Odd (t - 1) := by
        rw [hk, show k + k - 1 = 2 * (k - 1) + 1 by omega]; exact odd_two_mul_add_one (k - 1)
      exact absurd hev2 (Nat.not_even_iff_odd.mpr this)

private lemma flipIdx_add_period_odd {k : ℕ} (hk : 1 ≤ k) (s : ℕ) :
    flipIdx (n := 4 * k + 2) (by omega) (2 * k + 1) (s + (2 * k + 1)) =
      flipIdx (n := 4 * k + 2) (by omega) (2 * k + 1) s := by
  let n := 4 * k + 2
  have hn : 0 < n := by omega
  ext r
  let t := (r.val + n - s % n) % n
  have ht_lt : t < n := Nat.mod_lt _ hn
  have hr_eq : r = ⟨(s + t) % n, Nat.mod_lt _ hn⟩ := fin_eq_add_sub_mod hn s r
  by_cases hlt : t < 2 * k + 1
  · have hr_eq' : r = ⟨(s + (2 * k + 1) + (t + (2 * k + 1))) % n, Nat.mod_lt _ hn⟩ := by
      rw [hr_eq]; ext; dsimp only; rw [← Nat.add_mod_right (s + t) n]; congr 1; omega
    conv_lhs => rw [hr_eq', mem_flipIdx_add hn (by omega : t + (2 * k + 1) < n)]
    conv_rhs => rw [hr_eq, mem_flipIdx_add hn ht_lt]
    have hev : Even (t + (2 * k + 1)) ↔ Odd t := by
      rw [Nat.even_add, ← Nat.not_even_iff_odd]
      have hodd : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr (odd_two_mul_add_one k)
      tauto
    constructor <;> intro h
    · rcases h with ⟨_, _⟩ | ⟨_, h2⟩
      · omega
      · exact Or.inl ⟨hlt, hev.mp h2⟩
    · rcases h with ⟨_, h2⟩ | ⟨_, _⟩
      · exact Or.inr ⟨by omega, hev.mpr h2⟩
      · omega
  · have hr_eq' : r = ⟨(s + (2 * k + 1) + (t - (2 * k + 1))) % n, Nat.mod_lt _ hn⟩ := by
      rw [hr_eq]; ext; dsimp only; congr 1; omega
    conv_lhs => rw [hr_eq', mem_flipIdx_add hn (by omega : t - (2 * k + 1) < n)]
    conv_rhs => rw [hr_eq, mem_flipIdx_add hn ht_lt]
    have hodd : Odd (t - (2 * k + 1)) ↔ Even t := by
      rw [← Nat.not_even_iff_odd]
      have hadd : t = (t - (2 * k + 1)) + (2 * k + 1) := by omega
      have h2k : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr (odd_two_mul_add_one k)
      conv_rhs => rw [hadd, Nat.even_add]
      tauto
    constructor <;> intro h
    · rcases h with ⟨_, h2⟩ | ⟨_, _⟩
      · exact Or.inr ⟨by omega, hodd.mp h2⟩
      · omega
    · rcases h with ⟨_, _⟩ | ⟨_, h2⟩
      · omega
      · exact Or.inl ⟨by omega, hodd.mpr h2⟩

private lemma disjoint_flipIdx_half_even {k : ℕ} (hk : 2 ≤ k) (s : ℕ) :
    Disjoint (flipIdx (n := 4 * k) (by omega) (2 * k - 1) s)
      (flipIdx (n := 4 * k) (by omega) (2 * k - 1) (s + 2 * k)) := by
  let n := 4 * k
  have hn : 0 < n := by omega
  rw [Finset.disjoint_left]
  intro r hr1 hr2
  let t := (r.val + n - s % n) % n
  have ht_lt : t < n := Nat.mod_lt _ hn
  have hr_eq : r = ⟨(s + t) % n, Nat.mod_lt _ hn⟩ := fin_eq_add_sub_mod hn s r
  rw [hr_eq, mem_flipIdx_add hn ht_lt] at hr1
  by_cases hlt : t < 2 * k
  · have hr_eq' : r = ⟨(s + 2 * k + (t + 2 * k)) % n, Nat.mod_lt _ hn⟩ := by
      rw [hr_eq]; ext; dsimp only; rw [← Nat.add_mod_right (s + t) n]; congr 1; omega
    rw [hr_eq', mem_flipIdx_add hn (by omega : t + 2 * k < n)] at hr2
    have hev : Even (t + 2 * k) ↔ Even t := by rw [Nat.even_add]; simp [even_two_mul k]
    rcases hr1 with ⟨_, hodd1⟩ | ⟨_, hev1⟩ <;> rcases hr2 with ⟨_, hodd2⟩ | ⟨_, hev2⟩
    · omega
    · exact absurd (hev.mp hev2) (Nat.not_even_iff_odd.mpr hodd1)
    · omega
    · exact absurd hev1 (Nat.not_even_iff_odd.mpr (by
        rw [show t = 2 * (k - 1) + 1 by omega]; exact odd_two_mul_add_one (k - 1)))
  · have hr_eq' : r = ⟨(s + 2 * k + (t - 2 * k)) % n, Nat.mod_lt _ hn⟩ := by
      rw [hr_eq]; ext; dsimp only; congr 1; omega
    rw [hr_eq', mem_flipIdx_add hn (by omega : t - 2 * k < n)] at hr2
    have hodd : Odd (t - 2 * k) ↔ Odd t := by
      have hadd : t = (t - 2 * k) + 2 * k := by omega
      conv_rhs => rw [hadd, Nat.odd_add]
      simp [even_two_mul k]
    rcases hr1 with ⟨_, hodd1⟩ | ⟨_, hev1⟩ <;> rcases hr2 with ⟨_, hodd2⟩ | ⟨_, hev2⟩
    · omega
    · omega
    · exact absurd (hodd.mp hodd2) (Nat.not_odd_iff_even.mpr hev1)
    · exact absurd hev2 (Nat.not_even_iff_odd.mpr (by
        rw [show t - 2 * k = 2 * (k - 1) + 1 by omega]; exact odd_two_mul_add_one (k - 1)))

private noncomputable def intervalBlockWeight {m : ℕ} (hm : 3 ≤ m) {S₁ : Set (Fin m)}
    (S₂ : Set (Fin m)) (hS₁ : S₁.Nonempty) (hSc₁ : (Set.univ \ S₁).Nonempty) (b₀ : Fin m)
    (w : Sym2 (Option (Fin m)) → ℝ) (i : Fin (wheelIntervalCount hm S₁)) : ℝ :=
  let D := symmDiff (wheelColoring hm .pos S₁).1 (wheelColoring hm .neg S₂).1
  let I := cycInt hm hS₁ hSc₁ b₀ i.val
  setWeight w ((wheelSpoke m '' I ∪ wheelPhiMinus hm .pos '' I) \ D)

private lemma intervalBlockWeight_nonneg {m : ℕ} (hm : 3 ≤ m) {S₁ : Set (Fin m)}
    (S₂ : Set (Fin m)) (hS₁ : S₁.Nonempty) (hSc₁ : (Set.univ \ S₁).Nonempty) (b₀ : Fin m)
    {w : Sym2 (Option (Fin m)) → ℝ} (hw : ∀ e ∈ (wheelMatroid m).E, 0 ≤ w e)
    (i : Fin (wheelIntervalCount hm S₁)) :
    0 ≤ intervalBlockWeight hm S₂ hS₁ hSc₁ b₀ w i := by
  refine setWeight_nonneg fun e he ↦ hw e ?_
  rw [wheelMatroid_ground]
  rcases he.1 with ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩
  · exact wheelSpoke_mem_edgeSet m j
  · exact wheelRimEdge_mem_edgeSet hm _

private lemma setWeight_flipSet_eq_sum {m : ℕ} (hm : 3 ≤ m) {S₁ : Set (Fin m)}
    (S₂ : Set (Fin m)) (hS₁ : S₁.Nonempty) (hSc₁ : (Set.univ \ S₁).Nonempty) {b₀ : Fin m}
    (hb₀ : b₀ ∈ wheelBoundaryIndices hm S₁) (w : Sym2 (Option (Fin m)) → ℝ)
    (F : Finset (Fin (wheelIntervalCount hm S₁))) :
    let D := symmDiff (wheelColoring hm .pos S₁).1 (wheelColoring hm .neg S₂).1
    let X := flipSet hm hS₁ hSc₁ b₀ F
    setWeight w ((wheelSpoke m '' X ∪ wheelPhiMinus hm .pos '' X) \ D) =
      ∑ i ∈ F, intervalBlockWeight hm S₂ hS₁ hSc₁ b₀ w i := by
  classical
  intro D
  let U : Fin (wheelIntervalCount hm S₁) → Set (Sym2 (Option (Fin m))) := fun i ↦
    (wheelSpoke m '' cycInt hm hS₁ hSc₁ b₀ i.val ∪
      wheelPhiMinus hm .pos '' cycInt hm hS₁ hSc₁ b₀ i.val) \ D
  have hU_dj : Pairwise fun i j ↦ Disjoint (U i) (U j) := by
    intro i j hij
    rw [disjoint_left]
    rintro e ⟨he1, _⟩ ⟨he2, _⟩
    have hI := cycInt_disjoint_of_mod_ne hm hS₁ hSc₁ hb₀ (a := i.val) (b := j.val) (by
      rw [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt]
      exact fun h ↦ hij (Fin.ext h))
    rcases he1 with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;> rcases he2 with ⟨b, hb, heq⟩ | ⟨b, hb, heq⟩
    · exact hI.notMem_of_mem_left ha ((wheelSpoke_injective m heq) ▸ hb)
    · exact wheelSpoke_ne_wheelRimEdge hm a (wheelPrev hm b) heq.symm
    · exact wheelSpoke_ne_wheelRimEdge hm b (wheelPrev hm a) heq
    · exact hI.notMem_of_mem_left ha ((wheelPhiMinus_injective hm .pos heq) ▸ hb)
  have hUX : ∀ G : Finset (Fin (wheelIntervalCount hm S₁)),
      (wheelSpoke m '' flipSet hm hS₁ hSc₁ b₀ G ∪
        wheelPhiMinus hm .pos '' flipSet hm hS₁ hSc₁ b₀ G) \ D = ⋃ i ∈ G, U i := by
    intro G; ext e
    simp only [U, flipSet, mem_sdiff, mem_union, mem_image, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨⟨a, ⟨i, hiG, ha⟩, rfl⟩ | ⟨a, ⟨i, hiG, ha⟩, rfl⟩, heD⟩
      · exact ⟨i, hiG, Or.inl ⟨a, ha, rfl⟩, heD⟩
      · exact ⟨i, hiG, Or.inr ⟨a, ha, rfl⟩, heD⟩
    · rintro ⟨i, hiG, (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩), heD⟩
      · exact ⟨Or.inl ⟨a, ⟨i, hiG, ha⟩, rfl⟩, heD⟩
      · exact ⟨Or.inr ⟨a, ⟨i, hiG, ha⟩, rfl⟩, heD⟩
  dsimp only
  rw [hUX F]
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a G haG ih =>
    rw [Finset.sum_insert haG, ← ih]
    have hun : (⋃ i ∈ insert a G, U i) = U a ∪ ⋃ i ∈ G, U i := by
      ext e; simp [Finset.mem_insert]
    have hdj : Disjoint (U a) (⋃ i ∈ G, U i) := by
      rw [disjoint_iUnion₂_right]; intro b hbG; exact hU_dj (fun h ↦ haG (h ▸ hbG))
    rw [hun, setWeight_union hdj (Set.toFinite _) (Set.toFinite _)]
    rfl

private lemma sum_intervalBlockWeight_eq_ground_sdiff {m : ℕ} (hm : 3 ≤ m) {S₁ : Set (Fin m)}
    (S₂ : Set (Fin m)) (hS₁ : S₁.Nonempty) (hSc₁ : (Set.univ \ S₁).Nonempty) {b₀ : Fin m}
    (hb₀ : b₀ ∈ wheelBoundaryIndices hm S₁) (w : Sym2 (Option (Fin m)) → ℝ) :
    let D := symmDiff (wheelColoring hm .pos S₁).1 (wheelColoring hm .neg S₂).1
    ∑ i : Fin (wheelIntervalCount hm S₁), intervalBlockWeight hm S₂ hS₁ hSc₁ b₀ w i =
      setWeight w ((wheelMatroid m).E \ D) := by
  have h1 := setWeight_flipSet_eq_sum hm S₂ hS₁ hSc₁ hb₀ w Finset.univ
  have hflip : flipSet hm hS₁ hSc₁ b₀ Finset.univ = Set.univ := by
    rw [flipSet]
    simp only [Finset.mem_univ, iUnion_true]
    exact iUnion_cycInt_eq_univ hm hS₁ hSc₁ hb₀
  have hE :
      wheelSpoke m '' Set.univ ∪ wheelPhiMinus hm .pos '' Set.univ = (wheelMatroid m).E := by
    rw [image_univ, image_univ, wheelMatroid_ground, edgeSet_wheelGraph hm]
    congr 1; ext e; simp only [mem_range, wheelPhiMinus_pos]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨wheelPrev hm i, hi⟩,
      fun ⟨i, hi⟩ ↦ ⟨wheelNext hm i, by rwa [wheelPrev_wheelNext]⟩⟩
  dsimp only at h1
  rw [hflip, hE] at h1
  exact h1.symm

end BlockIntervalsAndWeights

/-! ### 3. Two-weight pigeonhole for Case 1 (`q = 2 * k + 1`) and Case 2 (`q = 2 * k`) -/

section SixIntervalsMain

private lemma exists_seq_of_flipIdx_two_weights {m : ℕ} (hm : 3 ≤ m)
    {S₁ S₂ : Set (Fin m)}
    (hS₁ : S₁.Nonempty) (hSc₁ : (Set.univ \ S₁).Nonempty)
    (hS₂ : S₂.Nonempty) (hSc₂ : (Set.univ \ S₂).Nonempty)
    {b₀ : Fin m} (hb₀ : b₀ ∈ wheelBoundaryIndices hm S₁)
    (hn : 0 < wheelIntervalCount hm S₁)
    {len s : ℕ} (hlen2 : 2 ≤ len) (hlen_add : len + 2 ≤ wheelIntervalCount hm S₁)
    {w₁ w₂ : Sym2 (Option (Fin m)) → ℝ}
    (hbw₁ : 2 * ∑ i ∈ flipIdx hn len s, intervalBlockWeight hm S₂ hS₁ hSc₁ b₀ w₁ i ≤
      ∑ i : Fin (wheelIntervalCount hm S₁), intervalBlockWeight hm S₂ hS₁ hSc₁ b₀ w₁ i)
    (hbw₂ : 2 * ∑ i ∈ flipIdx hn len s, intervalBlockWeight hm S₂ hS₁ hSc₁ b₀ w₂ i ≤
      ∑ i : Fin (wheelIntervalCount hm S₁), intervalBlockWeight hm S₂ hS₁ hSc₁ b₀ w₂ i) :
    ∃ seq, IsExchangeSeq (wheelMatroid m)
        (wheelColoring hm .pos S₁) seq (wheelColoring hm .neg S₂) ∧
      seqWeight w₁ seq ≤ setWeight w₁ (wheelMatroid m).E ∧
      seqWeight w₂ seq ≤ setWeight w₂ (wheelMatroid m).E ∧
      ∀ e, elemUseCount seq e ≤ 2 := by
  let F := flipIdx hn len s
  let X := flipSet hm hS₁ hSc₁ b₀ F
  let B := blockSet hm hS₁ hSc₁ b₀ s len
  have hB2 := two_le_ncard_blockSet hm hS₁ hSc₁ hb₀ (s := s) hlen2 (by omega)
  have hBc2 := two_le_ncard_compl_blockSet hm hS₁ hSc₁ hb₀ (s := s) hlen2 hlen_add
  have hBcnt := wheelIntervalCount_blockSet hm hS₁ hSc₁ hb₀ (s := s) hlen2 hlen_add
  have hSX_props : 2 ≤ (symmDiff S₁ X).ncard ∧ 2 ≤ (Set.univ \ symmDiff S₁ X).ncard ∧
      wheelIntervalCount hm (symmDiff S₁ X) = 2 := by
    by_cases hbs : bndSeq hm hS₁ hSc₁ b₀ s ∈ S₁
    · have hsym := symmDiff_flipSet_of_mem hm hS₁ hSc₁ hb₀ hn
        (by omega : len ≤ wheelIntervalCount hm S₁) hbs
      change symmDiff S₁ X = B at hsym
      rw [hsym]
      exact ⟨hB2, hBc2, hBcnt⟩
    · have hsym := symmDiff_flipSet_of_notMem hm hS₁ hSc₁ hb₀ hn
        (by omega : len ≤ wheelIntervalCount hm S₁) hbs
      change symmDiff S₁ X = Set.univ \ B at hsym
      rw [hsym, show Set.univ \ (Set.univ \ B) = B from by ext z; simp, wheelIntervalCount_compl]
      exact ⟨hBc2, hB2, hBcnt⟩
  obtain ⟨hSX_2, hSXc_2, hSX_cnt⟩ := hSX_props
  have hSX_ne : (symmDiff S₁ X).Nonempty := (Set.ncard_pos (Set.toFinite _)).mp (by omega)
  have hSXc_ne : (Set.univ \ symmDiff S₁ X).Nonempty :=
    (Set.ncard_pos (Set.toFinite _)).mp (by omega)
  obtain ⟨seq₂, hmono₂⟩ := exists_isStrictlyMonotoneSeq_of_intervalCount_eq_two_and_two_le
    hm hSX_cnt hSX_2 hSXc_2 hS₂ hSc₂
  obtain ⟨seq, hseq, _, huse, hw_eq⟩ :=
    exists_two_stage_monotone_wheelSeq hm .pos hS₁ hSc₁ hSX_ne hSXc_ne hmono₂
  let D := symmDiff (wheelColoring hm .pos S₁).1 (wheelColoring hm .neg S₂).1
  have hDE : D ⊆ (wheelMatroid m).E := by
    have hP₁ := isColoring_wheelColoring hm .pos hS₁ hSc₁
    have hP₂ := isColoring_wheelColoring hm .neg hS₂ hSc₂
    rintro e (⟨he1, _⟩ | ⟨he2, _⟩)
    · exact hP₁.isBasisPair.subset_ground_fst he1
    · exact hP₂.isBasisPair.subset_ground_fst he2
  refine ⟨seq, hseq, ?_, ?_, huse⟩
  · rw [hw_eq w₁, setWeight_flipSet_eq_sum hm S₂ hS₁ hSc₁ hb₀ w₁ F]
    have htot := sum_intervalBlockWeight_eq_ground_sdiff hm S₂ hS₁ hSc₁ hb₀ w₁
    have hsplit := setWeight_ground_sdiff_add w₁ hDE
    linarith
  · rw [hw_eq w₂, setWeight_flipSet_eq_sum hm S₂ hS₁ hSc₁ hb₀ w₂ F]
    have htot := sum_intervalBlockWeight_eq_ground_sdiff hm S₂ hS₁ hSc₁ hb₀ w₂
    have hsplit := setWeight_ground_sdiff_add w₂ hDE
    linarith

private lemma flipIdx_two_weights_odd {n : ℕ} (hn : 0 < n) (k : ℕ) (hk : 1 ≤ k)
    (hn_eq : n = 4 * k + 2) {x₁ x₂ : Fin n → ℝ}
    (hx₁ : ∀ i, 0 ≤ x₁ i) (hx₂ : ∀ i, 0 ≤ x₂ i) :
    ∃ s : ℕ,
      (2 * ∑ i ∈ flipIdx hn (2 * k + 1) s, x₁ i ≤ ∑ i : Fin n, x₁ i) ∧
      (2 * ∑ i ∈ flipIdx hn (2 * k + 1) s, x₂ i ≤ ∑ i : Fin n, x₂ i) := by
  subst hn_eq
  let A : (Fin (4 * k + 2) → ℝ) → ℕ → Prop := fun x s ↦
    2 * ∑ i ∈ flipIdx hn (2 * k + 1) s, x i ≤ ∑ i : Fin (4 * k + 2), x i
  have hadj : ∀ (x : Fin (4 * k + 2) → ℝ), (∀ i, 0 ≤ x i) → ∀ s : ℕ, A x s ∨ A x (s + 1) := by
    intro x hx s
    have hdj := disjoint_flipIdx_succ hn (odd_two_mul_add_one k) (by omega) (by omega) s
    have hsum : ∑ i ∈ flipIdx hn (2 * k + 1) s, x i +
        ∑ i ∈ flipIdx hn (2 * k + 1) (s + 1), x i ≤ ∑ i : Fin (4 * k + 2), x i := by
      rw [← Finset.sum_union hdj]; exact Finset.sum_le_univ_sum_of_nonneg hx
    by_contra! hboth; linarith
  have hper : ∀ (x : Fin (4 * k + 2) → ℝ) (s : ℕ), A x (s + (2 * k + 1)) ↔ A x s := fun x s ↦ by
    simp only [A, flipIdx_add_period_odd hk s]
  have hcount : ∀ (x : Fin (4 * k + 2) → ℝ), (∀ i, 0 ≤ x i) →
      k + 1 ≤ (Finset.univ.filter fun j : Fin (2 * k + 1) ↦ A x j.val).card := by
    classical
    intro x hx
    let good := Finset.univ.filter fun j : Fin (2 * k + 1) ↦ A x j.val
    change k + 1 ≤ good.card
    let bad := Finset.univ.filter fun j : Fin (2 * k + 1) ↦ ¬ A x j.val
    let step : Fin (2 * k + 1) → Fin (2 * k + 1) := fun j ↦
      ⟨(j.val + 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩
    have hstep_inj : Function.Injective step := fun a b h ↦ Fin.ext (by
      have hv := congrArg Fin.val h; dsimp only [step] at hv
      rw [add_comm a.val 1, add_comm b.val 1] at hv
      exact (add_mod_eq_add_mod_iff (s := 1) (by omega) a.isLt b.isLt).mp hv)
    have hdj : Disjoint bad (bad.image step) := by
      rw [Finset.disjoint_left]
      rintro j hj himg
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp himg
      have hy_bad : ¬ A x y.val := (Finset.mem_filter.mp hy).2
      have hj_bad : ¬ A x (step y).val := (Finset.mem_filter.mp hj).2
      rcases hadj x hx y.val with ha | ha
      · exact hy_bad ha
      · by_cases hy' : y.val + 1 < 2 * k + 1
        · have hs_eq : (step y).val = y.val + 1 := Nat.mod_eq_of_lt hy'
          rw [hs_eq] at hj_bad
          exact hj_bad ha
        · have hy2 : y.val + 1 = 2 * k + 1 := by omega
          have hs_eq : (step y).val = 0 := by simp [step, hy2]
          rw [hy2, ← zero_add (2 * k + 1), hper x 0] at ha
          rw [hs_eq] at hj_bad
          exact hj_bad ha
    have hle : bad.card + (bad.image step).card ≤ 2 * k + 1 := by
      rw [← Finset.card_union_of_disjoint hdj]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin (2 * k + 1))
    rw [Finset.card_image_of_injective bad hstep_inj] at hle
    have hgb : good.card + bad.card = 2 * k + 1 := by
      rw [← Finset.card_union_of_disjoint
        (Finset.disjoint_filter.mpr fun j _ h1 h2 ↦ h2 h1),
        show good ∪ bad = Finset.univ from Finset.ext fun j ↦ by
          by_cases h : A x j.val <;> simp [good, bad, h],
        Finset.card_univ, Fintype.card_fin]
    omega
  let g₁ := Finset.univ.filter fun j : Fin (2 * k + 1) ↦ A x₁ j.val
  let g₂ := Finset.univ.filter fun j : Fin (2 * k + 1) ↦ A x₂ j.val
  have hc1 : k + 1 ≤ g₁.card := hcount x₁ hx₁
  have hc2 : k + 1 ≤ g₂.card := hcount x₂ hx₂
  have hinter : (g₁ ∩ g₂).Nonempty := by
    by_contra hno
    rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hno
    have hle := (Finset.card_union_of_disjoint hno).symm.trans_le
      ((Finset.card_le_univ _).trans_eq (Fintype.card_fin (2 * k + 1)))
    omega
  obtain ⟨j, hj⟩ := hinter
  rw [Finset.mem_inter] at hj
  exact ⟨j.val, (Finset.mem_filter.mp hj.1).2, (Finset.mem_filter.mp hj.2).2⟩

private lemma flipIdx_two_weights_even {n : ℕ} (hn : 0 < n) (k : ℕ) (hk : 2 ≤ k)
    (hn_eq : n = 4 * k) {x₁ x₂ : Fin n → ℝ}
    (hx₁ : ∀ i, 0 ≤ x₁ i) (hx₂ : ∀ i, 0 ≤ x₂ i) :
    ∃ s : ℕ,
      (2 * ∑ i ∈ flipIdx hn (2 * k - 1) s, x₁ i ≤ ∑ i : Fin n, x₁ i) ∧
      (2 * ∑ i ∈ flipIdx hn (2 * k - 1) s, x₂ i ≤ ∑ i : Fin n, x₂ i) := by
  subst hn_eq
  let B : (Fin (4 * k) → ℝ) → ℕ → Prop := fun x s ↦
    2 * ∑ i ∈ flipIdx hn (2 * k - 1) s, x i ≤ ∑ i : Fin (4 * k), x i
  have hlen_odd : Odd (2 * k - 1) := by
    rw [show 2 * k - 1 = 2 * (k - 1) + 1 by omega]; exact odd_two_mul_add_one (k - 1)
  have hadj : ∀ (x : Fin (4 * k) → ℝ), (∀ i, 0 ≤ x i) → ∀ s : ℕ, B x s ∨ B x (s + 1) := by
    intro x hx s
    have hdj := disjoint_flipIdx_succ hn hlen_odd (by omega) (by omega) s
    have hsum : ∑ i ∈ flipIdx hn (2 * k - 1) s, x i +
        ∑ i ∈ flipIdx hn (2 * k - 1) (s + 1), x i ≤ ∑ i : Fin (4 * k), x i := by
      rw [← Finset.sum_union hdj]; exact Finset.sum_le_univ_sum_of_nonneg hx
    by_contra! hboth; linarith
  have hhalf : ∀ (x : Fin (4 * k) → ℝ), (∀ i, 0 ≤ x i) →
      ∀ s : ℕ, B x s ∨ B x (s + 2 * k) := by
    intro x hx s
    have hdj := disjoint_flipIdx_half_even hk s
    have hsum : ∑ i ∈ flipIdx hn (2 * k - 1) s, x i +
        ∑ i ∈ flipIdx hn (2 * k - 1) (s + 2 * k), x i ≤ ∑ i : Fin (4 * k), x i := by
      rw [← Finset.sum_union hdj]; exact Finset.sum_le_univ_sum_of_nonneg hx
    by_contra! hboth; linarith
  have hper : ∀ (x : Fin (4 * k) → ℝ) (s : ℕ), B x (s + 4 * k) ↔ B x s := fun x s ↦ by
    have hfeq : flipIdx hn (2 * k - 1) (s + 4 * k) = flipIdx hn (2 * k - 1) s := by
      ext r; simp only [flipIdx, Finset.mem_filter, Finset.mem_univ, true_and, Nat.add_mod_right]
    simp only [B, hfeq]
  have hcount : ∀ (x : Fin (4 * k) → ℝ), (∀ i, 0 ≤ x i) →
      2 * k + 1 ≤ (Finset.univ.filter fun j : Fin (4 * k) ↦ B x j.val).card := by
    classical
    intro x hx
    let good := Finset.univ.filter fun j : Fin (4 * k) ↦ B x j.val
    change 2 * k + 1 ≤ good.card
    let bad := Finset.univ.filter fun j : Fin (4 * k) ↦ ¬ B x j.val
    let shift : ℕ → Fin (4 * k) → Fin (4 * k) := fun d j ↦
      ⟨(j.val + d) % (4 * k), Nat.mod_lt _ (by omega)⟩
    have hshift_inj : ∀ d, Function.Injective (shift d) := fun d a b h ↦ Fin.ext (by
      have hv := congrArg Fin.val h; dsimp only [shift] at hv
      have h1 : (d + a.val) % (4 * k) = (d + b.val) % (4 * k) := by
        simpa [add_comm] using hv
      exact (add_mod_eq_add_mod_iff (by omega) a.isLt b.isLt).mp h1)
    have hshift_add : ∀ d₁ d₂ j, shift d₂ (shift d₁ j) = shift (d₁ + d₂) j := fun d₁ d₂ j ↦ by
      ext; dsimp only [shift]; rw [Nat.mod_add_mod, add_assoc]
    have hshift_mod : ∀ j d, B x (shift d j).val ↔ B x (j.val + d) := fun j d ↦ by
      have hmul : ∀ q r, B x (r + q * (4 * k)) ↔ B x r := fun q r ↦ by
        induction q with
        | zero => simp
        | succ q ih => rw [Nat.succ_mul, ← add_assoc, hper, ih]
      dsimp only [shift]
      have hdiv : j.val + d = (j.val + d) % (4 * k) + (j.val + d) / (4 * k) * (4 * k) := by
        have h := (Nat.mod_add_div (j.val + d) (4 * k)).symm
        rwa [Nat.mul_comm (4 * k) ((j.val + d) / (4 * k))] at h
      conv_rhs => rw [hdiv, hmul]
    have hdj : Disjoint bad (bad.image (shift 1)) := by
      rw [Finset.disjoint_left]
      rintro j hj himg
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp himg
      have hy_bad : ¬ B x y.val := (Finset.mem_filter.mp hy).2
      have hj_bad : ¬ B x (shift 1 y).val := (Finset.mem_filter.mp hj).2
      rcases hadj x hx y.val with hb | hb
      · exact hy_bad hb
      · exact hj_bad ((hshift_mod y 1).mpr hb)
    have hle : bad.card + (bad.image (shift 1)).card ≤ 4 * k := by
      rw [← Finset.card_union_of_disjoint hdj]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin (4 * k))
    rw [Finset.card_image_of_injective bad (hshift_inj 1)] at hle
    have hne2k : bad.card ≠ 2 * k := by
      intro hcard2k
      have huniv : bad ∪ bad.image (shift 1) = Finset.univ := by
        refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
        rw [Finset.card_union_of_disjoint hdj, Finset.card_image_of_injective bad (hshift_inj 1),
          Finset.card_univ, Fintype.card_fin]
        omega
      have hstep2 : ∀ y ∈ bad, shift 2 y ∈ bad := fun y hy ↦ by
        have hy1_not : shift 1 y ∉ bad := fun hmem ↦
          Finset.disjoint_left.mp hdj hmem (Finset.mem_image_of_mem _ hy)
        have hmem_u : shift 2 y ∈ bad ∪ bad.image (shift 1) := by
          rw [huniv]; exact Finset.mem_univ _
        refine (Finset.mem_union.mp hmem_u).resolve_right fun himg ↦ ?_
        obtain ⟨z, hz, hz_eq⟩ := Finset.mem_image.mp himg
        rw [← hshift_add 1 1 y] at hz_eq
        exact hy1_not ((hshift_inj 1 hz_eq) ▸ hz)
      have hiter : ∀ t : ℕ, ∀ y ∈ bad, shift (2 * t) y ∈ bad := fun t ↦ by
        induction t with
        | zero =>
          intro y hy
          have h0 : shift (2 * 0) y = y := Fin.ext (Nat.mod_eq_of_lt y.isLt)
          rwa [h0]
        | succ t ih =>
          intro y hy
          rw [Nat.mul_succ, ← hshift_add]
          exact hstep2 _ (ih y hy)
      have hne_bad : bad.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨y₀, hy₀⟩ := hne_bad
      have hy₁ := hiter k y₀ hy₀
      have hy₀_not : ¬ B x y₀.val := (Finset.mem_filter.mp hy₀).2
      have hy₁_not : ¬ B x (shift (2 * k) y₀).val := (Finset.mem_filter.mp hy₁).2
      rw [hshift_mod y₀ (2 * k)] at hy₁_not
      rcases hhalf x hx y₀.val with hb | hb
      · exact hy₀_not hb
      · exact hy₁_not hb
    have hgb : good.card + bad.card = 4 * k := by
      rw [← Finset.card_union_of_disjoint
        (Finset.disjoint_filter.mpr fun j _ h1 h2 ↦ h2 h1),
        show good ∪ bad = Finset.univ from Finset.ext fun j ↦ by
          by_cases h : B x j.val <;> simp [good, bad, h],
        Finset.card_univ, Fintype.card_fin]
    omega
  let g₁ := Finset.univ.filter fun j : Fin (4 * k) ↦ B x₁ j.val
  let g₂ := Finset.univ.filter fun j : Fin (4 * k) ↦ B x₂ j.val
  have hc1 : 2 * k + 1 ≤ g₁.card := hcount x₁ hx₁
  have hc2 : 2 * k + 1 ≤ g₂.card := hcount x₂ hx₂
  have hinter : (g₁ ∩ g₂).Nonempty := by
    by_contra hno
    rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hno
    have hle := (Finset.card_union_of_disjoint hno).symm.trans_le
      ((Finset.card_le_univ _).trans_eq (Fintype.card_fin (4 * k)))
    omega
  obtain ⟨j, hj⟩ := hinter
  rw [Finset.mem_inter] at hj
  exact ⟨j.val, (Finset.mem_filter.mp hj.1).2, (Finset.mem_filter.mp hj.2).2⟩

private lemma exists_seq_two_weights_of_six_le_pos {m : ℕ} (hm : 3 ≤ m)
    {S₁ S₂ : Set (Fin m)}
    (hS₁ : S₁.Nonempty) (hSc₁ : (Set.univ \ S₁).Nonempty)
    (hS₂ : S₂.Nonempty) (hSc₂ : (Set.univ \ S₂).Nonempty)
    (h6 : 6 ≤ wheelIntervalCount hm S₁)
    (w₁ w₂ : Sym2 (Option (Fin m)) → ℝ)
    (hw₁ : ∀ e ∈ (wheelMatroid m).E, 0 ≤ w₁ e)
    (hw₂ : ∀ e ∈ (wheelMatroid m).E, 0 ≤ w₂ e) :
    ∃ seq, IsExchangeSeq (wheelMatroid m)
        (wheelColoring hm .pos S₁) seq (wheelColoring hm .neg S₂) ∧
      seqWeight w₁ seq ≤ setWeight w₁ (wheelMatroid m).E ∧
      seqWeight w₂ seq ≤ setWeight w₂ (wheelMatroid m).E ∧
      ∀ e, elemUseCount seq e ≤ 2 := by
  have hb_pos : 1 ≤ (wheelBoundaryIndices hm S₁).ncard := by
    rw [← wheelIntervalCount_def]; omega
  obtain ⟨b₀, hb₀⟩ := (Set.ncard_pos (Set.toFinite _)).mp hb_pos
  obtain ⟨q, hq_even⟩ := even_wheelIntervalCount hm S₁
  have hnq : wheelIntervalCount hm S₁ = 2 * q := by omega
  have hq3 : 3 ≤ q := by omega
  have hn : 0 < wheelIntervalCount hm S₁ := by omega
  let x₁ := intervalBlockWeight hm S₂ hS₁ hSc₁ b₀ w₁
  let x₂ := intervalBlockWeight hm S₂ hS₁ hSc₁ b₀ w₂
  have hx₁ : ∀ i, 0 ≤ x₁ i := intervalBlockWeight_nonneg hm S₂ hS₁ hSc₁ b₀ hw₁
  have hx₂ : ∀ i, 0 ≤ x₂ i := intervalBlockWeight_nonneg hm S₂ hS₁ hSc₁ b₀ hw₂
  rcases Nat.even_or_odd q with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk : 2 ≤ k := by omega
    have h4k : wheelIntervalCount hm S₁ = 4 * k := by omega
    obtain ⟨s, hs₁, hs₂⟩ := flipIdx_two_weights_even hn k hk h4k hx₁ hx₂
    exact exists_seq_of_flipIdx_two_weights hm hS₁ hSc₁ hS₂ hSc₂ hb₀ hn (by omega : 2 ≤ 2 * k - 1)
      (by omega : 2 * k - 1 + 2 ≤ wheelIntervalCount hm S₁) hs₁ hs₂
  · have hk : 1 ≤ k := by omega
    have h4k2 : wheelIntervalCount hm S₁ = 4 * k + 2 := by omega
    obtain ⟨s, hs₁, hs₂⟩ := flipIdx_two_weights_odd hn k hk h4k2 hx₁ hx₂
    exact exists_seq_of_flipIdx_two_weights hm hS₁ hSc₁ hS₂ hSc₂ hb₀ hn (by omega : 2 ≤ 2 * k + 1)
      (by omega : 2 * k + 1 + 2 ≤ wheelIntervalCount hm S₁) hs₁ hs₂

/-- Two-weight bounded-multiplicity exchange lemma for opposite-orientation colorings: for any
two colorings `P₁, P₂` of `wheelMatroid m` (`3 ≤ m`) with opposite orientations where `P₁` has at
least `6` spoke intervals, and any two weight functions `w₁, w₂` nonnegative on
`(wheelMatroid m).E`, there exists a valid symmetric exchange sequence from `P₁` to `P₂` of
`w₁`-weight at most `setWeight w₁ (wheelMatroid m).E`, `w₂`-weight at most
`setWeight w₂ (wheelMatroid m).E`, and using every edge at most twice. -/
theorem exists_isExchangeSeq_wheelMatroid_two_weights_of_six_le {m : ℕ} (hm : 3 ≤ m)
    {P₁ P₂ : Set (Sym2 (Option (Fin m))) × Set (Sym2 (Option (Fin m)))}
    (h₁ : IsColoring (wheelMatroid m) P₁) (h₂ : IsColoring (wheelMatroid m) P₂)
    (hne : wheelOrientationOf hm h₁ ≠ wheelOrientationOf hm h₂)
    (h6 : 6 ≤ wheelIntervalCount hm (wheelRedSpokes m P₁))
    {w₁ w₂ : Sym2 (Option (Fin m)) → ℝ}
    (hw₁ : ∀ e ∈ (wheelMatroid m).E, 0 ≤ w₁ e)
    (hw₂ : ∀ e ∈ (wheelMatroid m).E, 0 ≤ w₂ e) :
    ∃ seq, IsExchangeSeq (wheelMatroid m) P₁ seq P₂ ∧
      seqWeight w₁ seq ≤ setWeight w₁ (wheelMatroid m).E ∧
      seqWeight w₂ seq ≤ setWeight w₂ (wheelMatroid m).E ∧
      ∀ e, elemUseCount seq e ≤ 2 := by
  let S₁ := wheelRedSpokes m P₁
  let S₂ := wheelRedSpokes m P₂
  have hS₁ : S₁.Nonempty := h₁.wheelRedSpokes_nonempty hm
  have hSc₁ : (Set.univ \ S₁).Nonempty := h₁.compl_wheelRedSpokes_nonempty hm
  have hS₂ : S₂.Nonempty := h₂.wheelRedSpokes_nonempty hm
  have hSc₂ : (Set.univ \ S₂).Nonempty := h₂.compl_wheelRedSpokes_nonempty hm
  have hP₁_eq := (wheelColoring_wheelOrientationOf hm h₁).symm
  have hP₂_eq := (wheelColoring_wheelOrientationOf hm h₂).symm
  cases ho₁ : wheelOrientationOf hm h₁ <;> cases ho₂ : wheelOrientationOf hm h₂
  · exact (hne (ho₁.trans ho₂.symm)).elim
  · rw [hP₁_eq, hP₂_eq, ho₁, ho₂]
    exact exists_seq_two_weights_of_six_le_pos hm hS₁ hSc₁ hS₂ hSc₂ h6 w₁ w₂ hw₁ hw₂
  · rw [hP₁_eq, hP₂_eq, ho₁, ho₂]
    let iso := graphicMatroidIso (wheelReflectIso hm)
    have hR₁_ne : (wheelRev m '' S₁).Nonempty := hS₁.image _
    have hRc₁_ne : (Set.univ \ (wheelRev m '' S₁)).Nonempty := by
      rw [← wheelRev_image_compl]; exact hSc₁.image _
    have hR₂_ne : (wheelRev m '' S₂).Nonempty := hS₂.image _
    have hRc₂_ne : (Set.univ \ (wheelRev m '' S₂)).Nonempty := by
      rw [← wheelRev_image_compl]; exact hSc₂.image _
    have hw₁_g : ∀ e ∈ (graphicMatroid (SimpleGraph.wheelGraph m)).E, 0 ≤ w₁ e := by
      simpa [← wheelMatroid_def m] using hw₁
    have hw₂_g : ∀ e ∈ (graphicMatroid (SimpleGraph.wheelGraph m)).E, 0 ≤ w₂ e := by
      simpa [← wheelMatroid_def m] using hw₂
    obtain ⟨seq₀, hseq₀, hw₁₀, hw₂₀, huse₀⟩ :=
      exists_seq_two_weights_of_six_le_pos hm hR₁_ne hRc₁_ne hR₂_ne hRc₂_ne
        (by simpa using h6) (isoPullbackWeight iso w₁) (isoPullbackWeight iso w₂)
        (by simpa [← wheelMatroid_def m] using isoPullbackWeight_nonneg iso hw₁_g)
        (by simpa [← wheelMatroid_def m] using isoPullbackWeight_nonneg iso hw₂_g)
    have hseq₀_g : IsExchangeSeq (graphicMatroid (SimpleGraph.wheelGraph m))
        (wheelColoring hm .pos (wheelRev m '' S₁)) seq₀
        (wheelColoring hm .neg (wheelRev m '' S₂)) :=
      wheelMatroid_def m ▸ hseq₀
    have himg₁ : (iso.image (wheelColoring hm .pos (wheelRev m '' S₁)).1,
        iso.image (wheelColoring hm .pos (wheelRev m '' S₁)).2) = wheelColoring hm .neg S₁ := by
      rw [graphicMatroidIso_wheelReflectIso_wheelColoring, WheelOrientation.flip_pos,
        ← image_comp, show wheelRev m ∘ wheelRev m = id from funext (wheelRev_wheelRev m),
        image_id]
    have himg₂ : (iso.image (wheelColoring hm .neg (wheelRev m '' S₂)).1,
        iso.image (wheelColoring hm .neg (wheelRev m '' S₂)).2) = wheelColoring hm .pos S₂ := by
      rw [graphicMatroidIso_wheelReflectIso_wheelColoring, WheelOrientation.flip_neg,
        ← image_comp, show wheelRev m ∘ wheelRev m = id from funext (wheelRev_wheelRev m),
        image_id]
    have hmap := hseq₀_g.map_iso iso
    rw [himg₁, himg₂] at hmap
    refine ⟨isoMapSeq iso seq₀, hmap, ?_, ?_, hseq₀_g.elemUseCount_isoMapSeq_le iso huse₀⟩
    · rw [hseq₀_g.seqWeight_isoMapSeq iso w₁]
      have hE_img : iso.image (graphicMatroid (SimpleGraph.wheelGraph m)).E =
          (graphicMatroid (SimpleGraph.wheelGraph m)).E := iso.image_ground
      have hw_E : setWeight w₁ (graphicMatroid (SimpleGraph.wheelGraph m)).E =
          setWeight (isoPullbackWeight iso w₁) (graphicMatroid (SimpleGraph.wheelGraph m)).E := by
        conv_lhs => rw [← hE_img]
        exact setWeight_iso_image iso w₁ Subset.rfl
      rw [wheelMatroid_def m] at hw₁₀ ⊢
      linarith
    · rw [hseq₀_g.seqWeight_isoMapSeq iso w₂]
      have hE_img : iso.image (graphicMatroid (SimpleGraph.wheelGraph m)).E =
          (graphicMatroid (SimpleGraph.wheelGraph m)).E := iso.image_ground
      have hw_E : setWeight w₂ (graphicMatroid (SimpleGraph.wheelGraph m)).E =
          setWeight (isoPullbackWeight iso w₂) (graphicMatroid (SimpleGraph.wheelGraph m)).E := by
        conv_lhs => rw [← hE_img]
        exact setWeight_iso_image iso w₂ Subset.rfl
      rw [wheelMatroid_def m] at hw₂₀ ⊢
      linarith
  · exact (hne (ho₁.trans ho₂.symm)).elim

end SixIntervalsMain

end Papers.arxiv_2211_12750
