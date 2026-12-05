module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Mansur Zubairu, Abdullahi Umar,
   Muhammad Jada Aliyu, "On the combinatorial and rank properties of certain subsemigroups of
   full contractions of a finite chain", arXiv:2205.00438, https://arxiv.org/abs/2205.00438.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00438.Structure
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Interval.Finset.Basic

/-!
# Combinatorial Properties of $\mathrm{Reg}(\mathcal{OCT}_n)$,
  $\mathrm{Reg}(\mathcal{ORCT}_n)$, and $\mathrm{E}(\mathcal{ORCT}_n)$

Exact cardinalities of the rank layers $K_p$, $K_p^*$, $J_p$, and $E_p$, together with the orders
of the regular and idempotent subsemigroups $\mathrm{Reg}(\mathcal{OCT}_n)$,
$\mathrm{Reg}(\mathcal{ORCT}_n)$, $\mathrm{E}(\mathcal{ORCT}_n)$, and $\mathrm{E}(\mathcal{OCT}_n)$
for $n \ge 1$.

## Main declarations

- `ncard_kpSet_one`, `ncard_kpSet`, `ncard_kpStarSet_one`, `ncard_kpStarSet`,
  `ncard_jpSet_one`, `ncard_jpSet`, `ncard_epSet`.
- `ncard_regOCTSet`, `card_regOCTSubsemigroup`, `six_mul_card_regOCTSubsemigroup`.
- `ncard_regORCTSet`, `card_regORCTSubsemigroup_eq_two_mul_sub`, `card_regORCTSubsemigroup`,
  `three_mul_card_regORCTSubsemigroup_add`.
- `ncard_idempORCTSet`, `card_idempORCTSubsemigroup`, `two_mul_card_idempORCTSubsemigroup`,
  `card_idempOCTSubsemigroup_eq_idempORCT`, `card_idempOCTSubsemigroup`,
  `epSet_card_erratum_counterexample`, `not_forall_ncard_epSet_eq_sub_sub_one`.

## Source correspondence

- `main.tex` (`arXiv:2205.00438v1`):
  - Section 2 (`\eqref{j}`, `\eqref{tabl}`, lines 206): `ncard_kpSet_one`, `ncard_kpSet`.
  - Section 2 (Theorem `\ref{cadreg}`, lines 209–214): `card_regOCTSubsemigroup`,
    `six_mul_card_regOCTSubsemigroup`.
  - Section 2 (Corollary `\ref{cadreg2}`, lines 216–222):
    `card_regORCTSubsemigroup_eq_two_mul_sub`, `card_regORCTSubsemigroup`,
    `three_mul_card_regORCTSubsemigroup_add`.
  - Section 2 (lines 229–231; Theorem `\ref{cidemp}`, lines 232–237; Remark, lines 238–239):
    `ncard_epSet`, `epSet_card_erratum_counterexample`, `not_forall_ncard_epSet_eq_sub_sub_one`,
    `card_idempORCTSubsemigroup`, `two_mul_card_idempORCTSubsemigroup`,
    `card_idempOCTSubsemigroup_eq_idempORCT`, `card_idempOCTSubsemigroup`.
  - Section 3 (lines 377–382): `ncard_kpStarSet_one`, `ncard_kpStarSet`,
    `ncard_jpSet_one`, `ncard_jpSet`.

## Formalization notes

- Section 2 (`main.tex`, line 231) prints $|E_P| = n - p - 1$ instead of $n - p + 1$ (e.g., for
  $n = 2, p = 2$, $|E_2| = 1$ whereas $2 - 2 - 1 = -1$, and for $n = 4, p = 2$, $|E_2| = 3$
  whereas $4 - 2 - 1 = 1$, witnessed by `epSet_card_erratum_counterexample` and refuted universally
  by `not_forall_ncard_epSet_eq_sub_sub_one`); the proof of Theorem `\ref{cidemp}` (line 235) uses
  the true count $n - p + 1$, formalized in `ncard_epSet`.

## Axioms

All declarations in this module rely only on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2205_00438

section LayerCardinalities

private lemma finite_endOp {n : ℕ} (s : Set (Function.End (Fin n))ᵐᵒᵖ) : s.Finite := by
  have : Finite (Function.End (Fin n))ᵐᵒᵖ :=
    Finite.of_equiv (Fin n → Fin n) MulOpposite.opEquiv
  exact Set.toFinite s

/-- For `1 ≤ n`, the rank-1 layer `K_1` of `\mathrm{Reg}(\mathcal{OCT}_n)` has cardinality `n`. -/
theorem ncard_kpSet_one {n : ℕ} (hn : 1 ≤ n) : (kpSet n 1).ncard = n := by
  let f : Fin n → kpSet n 1 := fun b ↦
    ⟨shiftOP 1 0 b.1 le_rfl (by omega),
      (mem_kpSet_iff_exists_shiftOP le_rfl hn).mpr ⟨0, b.1, by omega, by omega, rfl⟩⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun b₁ b₂ h ↦ Fin.ext ?_, fun ⟨α, hα⟩ ↦ ?_⟩
    · have heq := congrArg Subtype.val h
      exact (shiftOP_one_eq_shiftOP_one_iff (by omega) (by omega)).mp heq
    · obtain ⟨a, b, _, hbn, rfl⟩ := (mem_kpSet_iff_exists_shiftOP le_rfl hn).mp hα
      refine ⟨⟨b, by omega⟩, Subtype.ext ?_⟩
      exact (shiftOP_one_eq_shiftOP_one_iff (by omega) hbn).mpr rfl
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_fin]

/-- For `2 ≤ p ≤ n`, the rank-`p` layer `K_p` of `\mathrm{Reg}(\mathcal{OCT}_n)` has cardinality
`(n - p + 1) ^ 2`. -/
theorem ncard_kpSet {n p : ℕ} (hp : 2 ≤ p) (hpn : p ≤ n) :
    (kpSet n p).ncard = (n - p + 1) ^ 2 := by
  let f : Fin (n - p + 1) × Fin (n - p + 1) → kpSet n p := fun ⟨a, b⟩ ↦
    ⟨shiftOP p a.1 b.1 (by omega) (by omega),
      (mem_kpSet_iff_exists_shiftOP (by omega) hpn).mpr ⟨a.1, b.1, by omega, by omega, rfl⟩⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ ?_, fun ⟨α, hα⟩ ↦ ?_⟩
    · have heq := congrArg Subtype.val h
      obtain ⟨ha, hb⟩ := shiftOP_inj hp (by omega) (by omega) (by omega) heq
      exact Prod.ext (Fin.ext ha) (Fin.ext hb)
    · obtain ⟨a, b, hap, hbn, rfl⟩ := (mem_kpSet_iff_exists_shiftOP (by omega) hpn).mp hα
      exact ⟨(⟨a, by omega⟩, ⟨b, by omega⟩), rfl⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_prod,
    Nat.card_fin, sq]

/-- For `1 ≤ n`, the order-reversing rank-1 layer `K_1^*` has cardinality `n`. -/
theorem ncard_kpStarSet_one {n : ℕ} (hn : 1 ≤ n) : (kpStarSet n 1).ncard = n := by
  rw [← kpSet_one_eq_kpStarSet_one]; exact ncard_kpSet_one hn

/-- For `2 ≤ p ≤ n`, the order-reversing rank-`p` layer `K_p^*` has cardinality
`(n - p + 1) ^ 2`. -/
theorem ncard_kpStarSet {n p : ℕ} (hp : 2 ≤ p) (hpn : p ≤ n) :
    (kpStarSet n p).ncard = (n - p + 1) ^ 2 := by
  let f : Fin (n - p + 1) × Fin (n - p + 1) → kpStarSet n p := fun ⟨a, b⟩ ↦
    ⟨shiftOR p a.1 b.1 (by omega) (by omega),
      (mem_kpStarSet_iff_exists_shiftOR (by omega) hpn).mpr ⟨a.1, b.1, by omega, by omega, rfl⟩⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ ?_, fun ⟨α, hα⟩ ↦ ?_⟩
    · have heq := congrArg Subtype.val h
      obtain ⟨ha, hb⟩ := shiftOR_inj hp (by omega) (by omega) (by omega) heq
      exact Prod.ext (Fin.ext ha) (Fin.ext hb)
    · obtain ⟨a, b, hap, hbn, rfl⟩ := (mem_kpStarSet_iff_exists_shiftOR (by omega) hpn).mp hα
      exact ⟨(⟨a, by omega⟩, ⟨b, by omega⟩), rfl⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_prod,
    Nat.card_fin, sq]

/-- For `1 ≤ n`, the rank-1 layer `J_1` of `\mathrm{Reg}(\mathcal{ORCT}_n)` has cardinality `n`. -/
theorem ncard_jpSet_one {n : ℕ} (hn : 1 ≤ n) : (jpSet n 1).ncard = n := by
  rw [jpSet_eq_kpSet_union_kpStarSet, ← kpSet_one_eq_kpStarSet_one, Set.union_self]
  exact ncard_kpSet_one hn

/-- For `2 ≤ p ≤ n`, the rank-`p` layer `J_p` of `\mathrm{Reg}(\mathcal{ORCT}_n)` has cardinality
`2 * (n - p + 1) ^ 2`. -/
theorem ncard_jpSet {n p : ℕ} (hp : 2 ≤ p) (hpn : p ≤ n) :
    (jpSet n p).ncard = 2 * (n - p + 1) ^ 2 := by
  rw [jpSet_eq_kpSet_union_kpStarSet,
    Set.ncard_union_eq (disjoint_kpSet_kpStarSet hp) (finite_endOp _) (finite_endOp _),
    ncard_kpSet hp hpn, ncard_kpStarSet hp hpn, two_mul]

/-- For `1 ≤ p ≤ n`, the rank-`p` idempotent layer `E_p` has cardinality `n - p + 1`. -/
theorem ncard_epSet {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) :
    (epSet n p).ncard = n - p + 1 := by
  let f : Fin (n - p + 1) → epSet n p := fun a ↦
    ⟨shiftOP p a.1 a.1 hp (by omega),
      (mem_epSet_iff_exists_shiftOP hp hpn).mpr ⟨a.1, by omega, rfl⟩⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun a₁ a₂ h ↦ Fin.ext ?_, fun ⟨α, hα⟩ ↦ ?_⟩
    · have heq := congrArg (fun x : epSet n p ↦ (x.1.unop ⟨0, by omega⟩).val) h
      simp only [f, unop_shiftOP, val_shiftOPFun_apply, Nat.zero_sub, Nat.zero_min, Nat.add_zero]
        at heq
      exact heq
    · obtain ⟨a, ha, rfl⟩ := (mem_epSet_iff_exists_shiftOP hp hpn).mp hα
      exact ⟨⟨a, by omega⟩, rfl⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_fin]

end LayerCardinalities

section CardinalityTheorems

private lemma ncard_biUnion_finset {n : ℕ} (t : Finset ℕ)
    (L : ℕ → Set (Function.End (Fin n))ᵐᵒᵖ)
    (hdisj : (t : Set ℕ).PairwiseDisjoint L) :
    (⋃ p ∈ t, L p).ncard = ∑ p ∈ t, (L p).ncard := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hdisj_s : (s : Set ℕ).PairwiseDisjoint L :=
      hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a s))
    have hdisj_a : Disjoint (L a) (⋃ p ∈ s, L p) := by
      refine Set.disjoint_iUnion₂_right.mpr fun b hb ↦ ?_
      exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hb)) (fun h ↦ ha (h ▸ hb))
    rw [Finset.set_biUnion_insert,
      Set.ncard_union_eq hdisj_a (finite_endOp _) (finite_endOp _),
      ih hdisj_s, Finset.sum_insert ha]

private lemma ncard_eq_sum_Icc_of_rank {n : ℕ} (hn : 1 ≤ n)
    (S : Set (Function.End (Fin n))ᵐᵒᵖ) (L : ℕ → Set (Function.End (Fin n))ᵐᵒᵖ)
    (hL : ∀ p α, α ∈ L p ↔ α ∈ S ∧ mapRank α = p) :
    S.ncard = ∑ p ∈ Finset.Icc 1 n, (L p).ncard := by
  have hunion : S = ⋃ p ∈ Finset.Icc 1 n, L p := by
    ext α
    simp only [Set.mem_iUnion, Finset.mem_Icc, hL]
    refine ⟨fun hα ↦ ⟨mapRank α, ⟨mapRank_pos hn α, mapRank_le α⟩, hα, rfl⟩,
      fun ⟨_, _, hα, _⟩ ↦ hα⟩
  have hdisj : (Finset.Icc 1 n : Set ℕ).PairwiseDisjoint L := fun p _ q _ hpq ↦
    Set.disjoint_left.mpr fun α hp hq ↦
      hpq (((hL p α).mp hp).2.symm.trans ((hL q α).mp hq).2)
  rw [hunion, ncard_biUnion_finset (Finset.Icc 1 n) L hdisj]

private lemma sum_Icc_two_sq (n : ℕ) :
    ∑ p ∈ Finset.Icc 2 n, (n - p + 1) ^ 2 = ∑ k ∈ Finset.range n, k ^ 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ k =>
      have hIcc : Finset.Icc 2 (k + 2) = insert 2 (Finset.Icc 3 (k + 2)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hshift : ∑ p ∈ Finset.Icc 3 (k + 2), (k + 2 - p + 1) ^ 2 =
          ∑ q ∈ Finset.Icc 2 (k + 1), (k + 1 - q + 1) ^ 2 := by
        refine Finset.sum_bij (fun p _ ↦ p - 1) ?_ ?_ ?_ ?_
        · intro p hp; simp only [Finset.mem_Icc] at hp ⊢; omega
        · intro p₁ hp₁ p₂ hp₂ h; simp only [Finset.mem_Icc] at hp₁ hp₂; omega
        · intro q hq; refine ⟨q + 1, ?_, by omega⟩
          simp only [Finset.mem_Icc] at hq ⊢; omega
        · intro p hp; simp only [Finset.mem_Icc] at hp; congr 1; omega
      rw [hshift, ih, Finset.sum_range_succ (fun x : ℕ ↦ x ^ 2) (k + 1), Nat.add_comm]
      congr 1

private lemma six_mul_sum_range_sq (n : ℕ) :
    6 * ∑ k ∈ Finset.range n, k ^ 2 = n * (n - 1) * (2 * n - 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    cases m with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel]
      have h2k1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      have h2k2 : 2 * (k + 2) - 1 = 2 * k + 3 := by omega
      rw [h2k1, h2k2]
      linarith [show (k + 1) * k * (2 * k + 1) + 6 * (k + 1) ^ 2 =
          (k + 2) * (k + 1) * (2 * k + 3) by ring]

private lemma two_mul_sum_Icc_sub (n : ℕ) :
    2 * ∑ p ∈ Finset.Icc 1 n, (n - p + 1) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert 1 (Finset.Icc 2 (m + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hshift : ∑ p ∈ Finset.Icc 2 (m + 1), (m + 1 - p + 1) =
        ∑ q ∈ Finset.Icc 1 m, (m - q + 1) := by
      refine Finset.sum_bij (fun p _ ↦ p - 1) ?_ ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_Icc] at hp ⊢; omega
      · intro p₁ hp₁ p₂ hp₂ h; simp only [Finset.mem_Icc] at hp₁ hp₂; omega
      · intro q hq; refine ⟨q + 1, ?_, by omega⟩
        simp only [Finset.mem_Icc] at hq ⊢; omega
      · intro p hp; simp only [Finset.mem_Icc] at hp; omega
    rw [hshift, Nat.mul_add, ih]
    have h1 : m + 1 - 1 + 1 = m + 1 := by omega
    rw [h1]
    linarith

private lemma sum_Icc_one_split {n : ℕ} (hn : 1 ≤ n) (f : ℕ → ℕ) :
    ∑ p ∈ Finset.Icc 1 n, f p = f 1 + ∑ p ∈ Finset.Icc 2 n, f p := by
  have hIcc : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp)]

/-- Rank-layer decomposition for `(regOCTSet n).ncard` when `1 ≤ n`. -/
theorem ncard_regOCTSet {n : ℕ} (hn : 1 ≤ n) :
    (regOCTSet n).ncard = n + ∑ p ∈ Finset.Icc 2 n, (n - p + 1) ^ 2 := by
  rw [ncard_eq_sum_Icc_of_rank hn (regOCTSet n) (kpSet n) (fun _ _ ↦ mem_kpSet_iff),
    sum_Icc_one_split hn, ncard_kpSet_one hn]
  congr 1
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.mem_Icc] at hp
  exact ncard_kpSet hp.1 hp.2

/-- Cleared-denominator order of `\mathrm{Reg}(\mathcal{OCT}_n)` for `1 ≤ n`. -/
theorem six_mul_card_regOCTSubsemigroup {n : ℕ} (hn : 1 ≤ n) :
    6 * Nat.card (regOCTSubsemigroup n) = n * (n - 1) * (2 * n - 1) + 6 * n := by
  have hcard : Nat.card (regOCTSubsemigroup n) = (regOCTSet n).ncard := by
    rw [← Nat.card_coe_set_eq, ← coe_regOCTSubsemigroup]; rfl
  rw [hcard, ncard_regOCTSet hn, sum_Icc_two_sq, Nat.mul_add, six_mul_sum_range_sq, Nat.add_comm]

/-- For `1 ≤ n`, `|\mathrm{Reg}(\mathcal{OCT}_n)| = (n(n - 1)(2n - 1) + 6n) / 6`. -/
theorem card_regOCTSubsemigroup {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (regOCTSubsemigroup n) = (n * (n - 1) * (2 * n - 1) + 6 * n) / 6 :=
  Nat.eq_div_of_mul_eq_right (by norm_num) (six_mul_card_regOCTSubsemigroup hn)

/-- Rank-layer decomposition for `(regORCTSet n).ncard` when `1 ≤ n`. -/
theorem ncard_regORCTSet {n : ℕ} (hn : 1 ≤ n) :
    (regORCTSet n).ncard = n + 2 * ∑ p ∈ Finset.Icc 2 n, (n - p + 1) ^ 2 := by
  rw [ncard_eq_sum_Icc_of_rank hn (regORCTSet n) (jpSet n) (fun _ _ ↦ mem_jpSet_iff),
    sum_Icc_one_split hn, ncard_jpSet_one hn, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.mem_Icc] at hp
  exact ncard_jpSet hp.1 hp.2

/-- For `1 ≤ n`, `|\mathrm{Reg}(\mathcal{ORCT}_n)| = 2 |\mathrm{Reg}(\mathcal{OCT}_n)| - n`. -/
theorem card_regORCTSubsemigroup_eq_two_mul_sub {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (regORCTSubsemigroup n) = 2 * Nat.card (regOCTSubsemigroup n) - n := by
  have h1 : Nat.card (regORCTSubsemigroup n) = (regORCTSet n).ncard := by
    rw [← Nat.card_coe_set_eq, ← coe_regORCTSubsemigroup]; rfl
  have h2 : Nat.card (regOCTSubsemigroup n) = (regOCTSet n).ncard := by
    rw [← Nat.card_coe_set_eq, ← coe_regOCTSubsemigroup]; rfl
  rw [h1, h2, ncard_regORCTSet hn, ncard_regOCTSet hn]
  omega

/-- Cleared-denominator order of `\mathrm{Reg}(\mathcal{ORCT}_n)` for `1 ≤ n`. -/
theorem three_mul_card_regORCTSubsemigroup_add {n : ℕ} (hn : 1 ≤ n) :
    3 * (Nat.card (regORCTSubsemigroup n) + n) = n * (n - 1) * (2 * n - 1) + 6 * n := by
  have h2 : Nat.card (regOCTSubsemigroup n) = (regOCTSet n).ncard := by
    rw [← Nat.card_coe_set_eq, ← coe_regOCTSubsemigroup]; rfl
  have hge : n ≤ Nat.card (regOCTSubsemigroup n) := by
    rw [h2, ncard_regOCTSet hn]; omega
  rw [card_regORCTSubsemigroup_eq_two_mul_sub hn]
  have hsum : 2 * Nat.card (regOCTSubsemigroup n) - n + n =
      2 * Nat.card (regOCTSubsemigroup n) := by omega
  rw [hsum, show 3 * (2 * Nat.card (regOCTSubsemigroup n)) =
      6 * Nat.card (regOCTSubsemigroup n) by ring]
  exact six_mul_card_regOCTSubsemigroup hn

/-- For `1 ≤ n`, `|\mathrm{Reg}(\mathcal{ORCT}_n)| = (n(n - 1)(2n - 1) + 6n) / 3 - n`. -/
theorem card_regORCTSubsemigroup {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (regORCTSubsemigroup n) = (n * (n - 1) * (2 * n - 1) + 6 * n) / 3 - n := by
  have hdiv : Nat.card (regORCTSubsemigroup n) + n =
      (n * (n - 1) * (2 * n - 1) + 6 * n) / 3 :=
    Nat.eq_div_of_mul_eq_right (by norm_num) (three_mul_card_regORCTSubsemigroup_add hn)
  omega

/-- Rank-layer decomposition for `(idempORCTSet n).ncard` when `1 ≤ n`. -/
theorem ncard_idempORCTSet {n : ℕ} (hn : 1 ≤ n) :
    (idempORCTSet n).ncard = ∑ p ∈ Finset.Icc 1 n, (n - p + 1) := by
  rw [ncard_eq_sum_Icc_of_rank hn (idempORCTSet n) (epSet n) (fun _ _ ↦ mem_epSet_iff)]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.mem_Icc] at hp
  exact ncard_epSet hp.1 hp.2

/-- Cleared-denominator order of `\mathrm{E}(\mathcal{ORCT}_n)` for `1 ≤ n`. -/
theorem two_mul_card_idempORCTSubsemigroup {n : ℕ} (hn : 1 ≤ n) :
    2 * Nat.card (idempORCTSubsemigroup n) = n * (n + 1) := by
  have hcard : Nat.card (idempORCTSubsemigroup n) = (idempORCTSet n).ncard := by
    rw [← Nat.card_coe_set_eq, ← coe_idempORCTSubsemigroup]; rfl
  rw [hcard, ncard_idempORCTSet hn, two_mul_sum_Icc_sub]

/-- For `1 ≤ n`, `|\mathrm{E}(\mathcal{ORCT}_n)| = n(n + 1) / 2`. -/
theorem card_idempORCTSubsemigroup {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (idempORCTSubsemigroup n) = n * (n + 1) / 2 :=
  Nat.eq_div_of_mul_eq_right (by norm_num) (two_mul_card_idempORCTSubsemigroup hn)

/-- For all `n : ℕ`, `|\mathrm{E}(\mathcal{OCT}_n)| = |\mathrm{E}(\mathcal{ORCT}_n)|`. -/
theorem card_idempOCTSubsemigroup_eq_idempORCT (n : ℕ) :
    Nat.card (idempOCTSubsemigroup n) = Nat.card (idempORCTSubsemigroup n) := by
  rw [idempORCTSubsemigroup_eq_idempOCTSubsemigroup]

/-- For `1 ≤ n`, `|\mathrm{E}(\mathcal{OCT}_n)| = n(n + 1) / 2`. -/
theorem card_idempOCTSubsemigroup {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (idempOCTSubsemigroup n) = n * (n + 1) / 2 := by
  rw [card_idempOCTSubsemigroup_eq_idempORCT, card_idempORCTSubsemigroup hn]

/-- Concrete counterexample at $n = 4, p = 2$ refuting $|E_p| = n - p - 1$:
`(epSet 4 2).ncard = 3` whereas `4 - 2 - 1 = 1`. -/
theorem epSet_card_erratum_counterexample :
    (epSet 4 2).ncard = 3 ∧ 4 - 2 - 1 = 1 ∧ (epSet 4 2).ncard ≠ 4 - 2 - 1 := by
  have h : (epSet 4 2).ncard = 3 := ncard_epSet (n := 4) (p := 2) (by decide) (by decide)
  exact ⟨h, rfl, by omega⟩

/-- Universal negation of the formula `|E_p| = n - p - 1` for `1 ≤ p ≤ n`. -/
theorem not_forall_ncard_epSet_eq_sub_sub_one :
    ¬ (∀ n p : ℕ, 1 ≤ p → p ≤ n → (epSet n p).ncard = n - p - 1) :=
  fun h ↦ epSet_card_erratum_counterexample.2.2 (h 4 2 (by decide) (by decide))

end CardinalityTheorems

end Papers.arxiv_2205_00438
