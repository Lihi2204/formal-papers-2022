module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Konan, "The arithmetical
   combinatorics of k,l-regular partitions", arXiv:2207.12366, https://arxiv.org/abs/2207.12366,
   DOI: https://doi.org/10.1016/j.disc.2022.113278. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_12366.MixedRadixDecomp

import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.GCD.BigOperators
import TauCeti.Combinatorics.Enumerative.Partition.Basic

/-!
# Compatible Factorizations and the Main Bijection for the Little Glaisher Theorem

Formalization of Section 4.2 (`lines 340–392`) of Isaac Konan, *The arithmetical combinatorics of
$k,l$-regular partitions*, `arXiv:2207.12366` (`main.tex`),
under standard Lean axioms: compatible factorizations (`IsCompatibleDecomp`), the matrix
decomposition bijection $\Psi_{k, l}$ (`psiBijection`) and weight formula (`psiBijection_weight`),
the fixed-weight Little Glaisher bijection (`littleGlaisherBijection`, `littleGlaisherEquiv`,
`little_glaisher_bijective`), the $k = 2, l = 2^p \cdot o$ specialization, and both validity and
the `(6, 6)` non-optimality counterexample (`konanGcdDecomp_not_optimal_six_six`) for Konan's
prime-$\gcd$ decomposition.
-/

public section

namespace Papers.arxiv_2207_12366

open Nat (Partition)
open Nat.Partition

private theorem sigma_regularPartitions_ext {k l : ℕ}
    {x y : Σ n : ℕ, {p : Partition n // p ∈ regularPartitions n k l}}
    (hcnt : ∀ i, 0 < i → x.2.1.parts.count i = y.2.1.parts.count i) : x = y := by
  have hparts := parts_eq_of_count_succ fun m ↦ hcnt (m + 1) m.succ_pos
  rcases x with ⟨n₁, p₁, hp₁⟩; rcases y with ⟨n₂, p₂, hp₂⟩; dsimp only at hparts
  have hn : n₁ = n₂ := by rw [← p₁.parts_sum, ← p₂.parts_sum, hparts]
  subst hn; exact congrArg (Sigma.mk n₁) (Subtype.ext (Partition.ext hparts))
private theorem prod_fin_get (xs : List ℕ) : (∏ u : Fin xs.length, xs.get u) = xs.prod := by simp

/-! ### Compatible Factorizations -/

/-- Two factor lists `ks, ls : List ℕ` form a compatible decomposition of `(k, l)` if their
products equal `k` and `l`, all entries are positive, and every `x ∈ ks` and `y ∈ ls` satisfy
`x = y` or `Nat.Coprime x y`. -/
@[expose] def IsCompatibleDecomp (ks ls : List ℕ) (k l : ℕ) : Prop :=
  ks.prod = k ∧ ls.prod = l ∧ (∀ x ∈ ks, 0 < x) ∧ (∀ y ∈ ls, 0 < y) ∧
    ∀ x ∈ ks, ∀ y ∈ ls, x = y ∨ Nat.Coprime x y
/-- Definitional unfolding for `Papers.arxiv_2207_12366.IsCompatibleDecomp`. -/
theorem isCompatibleDecomp_def (ks ls : List ℕ) (k l : ℕ) :
    IsCompatibleDecomp ks ls k l ↔ ks.prod = k ∧ ls.prod = l ∧ (∀ x ∈ ks, 0 < x) ∧
      (∀ y ∈ ls, 0 < y) ∧ ∀ x ∈ ks, ∀ y ∈ ls, x = y ∨ Nat.Coprime x y := Iff.rfl
@[simp, grind =]
theorem isCompatibleDecomp_iff {ks ls : List ℕ} {k l : ℕ} :
    IsCompatibleDecomp ks ls k l ↔ ks.prod = k ∧ ls.prod = l ∧ (∀ x ∈ ks, 0 < x) ∧
      (∀ y ∈ ls, 0 < y) ∧ ∀ x ∈ ks, ∀ y ∈ ls, x = y ∨ Nat.Coprime x y := Iff.rfl

/-- Symmetry of `IsCompatibleDecomp` upon swapping `(ks, k)` and `(ls, l)`. -/
theorem IsCompatibleDecomp.symm {ks ls : List ℕ} {k l : ℕ} (h : IsCompatibleDecomp ks ls k l) :
    IsCompatibleDecomp ls ks l k :=
  ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, fun y hy x hx ↦
    (h.2.2.2.2 x hx y hy).imp Eq.symm Nat.Coprime.symm⟩
/-- Every compatible decomposition of `(k, l)` forces `0 < k`. -/
theorem IsCompatibleDecomp.pos_left {ks ls : List ℕ} {k l : ℕ}
    (h : IsCompatibleDecomp ks ls k l) : 0 < k := h.1 ▸ List.prod_pos h.2.2.1
/-- Every compatible decomposition of `(k, l)` forces `0 < l`. -/
theorem IsCompatibleDecomp.pos_right {ks ls : List ℕ} {k l : ℕ}
    (h : IsCompatibleDecomp ks ls k l) : 0 < l := h.2.1 ▸ List.prod_pos h.2.2.2.1
/-- Every indexed entry `ks.get u` in a compatible decomposition is positive. -/
theorem IsCompatibleDecomp.get_pos_left {ks ls : List ℕ} {k l : ℕ}
    (h : IsCompatibleDecomp ks ls k l) (u : Fin ks.length) : 0 < ks.get u :=
  h.2.2.1 _ (List.get_mem ks u)
/-- Every indexed entry `ls.get v` in a compatible decomposition is positive. -/
theorem IsCompatibleDecomp.get_pos_right {ks ls : List ℕ} {k l : ℕ}
    (h : IsCompatibleDecomp ks ls k l) (v : Fin ls.length) : 0 < ls.get v :=
  h.2.2.2.1 _ (List.get_mem ls v)
/-- Every indexed pair `(ks.get u, ls.get v)` is either equal or coprime. -/
theorem IsCompatibleDecomp.get_compat {ks ls : List ℕ} {k l : ℕ}
    (h : IsCompatibleDecomp ks ls k l) (u : Fin ks.length) (v : Fin ls.length) :
    ks.get u = ls.get v ∨ Nat.Coprime (ks.get u) (ls.get v) :=
  h.2.2.2.2 _ (List.get_mem ks u) _ (List.get_mem ls v)

/-- Prime factor lists `k.primeFactorsList` and `l.primeFactorsList` form a compatible
decomposition for all positive integers `k` and `l`. -/
theorem isCompatibleDecomp_primeFactorsList {k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    IsCompatibleDecomp k.primeFactorsList l.primeFactorsList k l := by
  refine ⟨Nat.prod_primeFactorsList hk.ne', Nat.prod_primeFactorsList hl.ne',
    fun _ hx ↦ (Nat.prime_of_mem_primeFactorsList hx).pos,
    fun _ hy ↦ (Nat.prime_of_mem_primeFactorsList hy).pos, fun x hx y hy ↦ ?_⟩
  exact if hxy : x = y then Or.inl hxy else Or.inr ((Nat.coprime_primes
    (Nat.prime_of_mem_primeFactorsList hx) (Nat.prime_of_mem_primeFactorsList hy)).mpr hxy)

/-- Existence of a compatible decomposition into factors strictly greater than `1` for all
positive integers `k` and `l`. -/
theorem exists_isCompatibleDecomp {k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    ∃ ks ls : List ℕ, IsCompatibleDecomp ks ls k l ∧ (∀ x ∈ ks, 1 < x) ∧ (∀ y ∈ ls, 1 < y) :=
  ⟨k.primeFactorsList, l.primeFactorsList, isCompatibleDecomp_primeFactorsList hk hl,
    fun _ hx ↦ (Nat.prime_of_mem_primeFactorsList hx).one_lt,
    fun _ hy ↦ (Nat.prime_of_mem_primeFactorsList hy).one_lt⟩

/-! ### Decomposition Bijection `\Psi_{k, l}` and Weight Identity -/

private abbrev PsiMatrix (ks ls : List ℕ) : Type :=
  (u : Fin ks.length) → (v : Fin ls.length) →
    Σ w : ℕ, {q : Partition w // q ∈ regularPartitions w (ks.get u) (ls.get v)}
private def psiCellFreq {n : ℕ} (ks ls : List ℕ) (p : Partition n)
    (u : Fin ks.length) (v : Fin ls.length) (γ : ℕ) : ℕ :=
  if ks.get u ∣ γ then 0
  else (p.parts.count (γ * prefixProd ks.get u) / prefixProd ls.get v) % ls.get v
private theorem psiCellFreq_def {n : ℕ} (ks ls : List ℕ) (p : Partition n)
    (u : Fin ks.length) (v : Fin ls.length) (γ : ℕ) :
    psiCellFreq ks ls p u v γ = if ks.get u ∣ γ then 0
      else (p.parts.count (γ * prefixProd ks.get u) / prefixProd ls.get v) % ls.get v := rfl
private theorem psiCellFreq_of_dvd {n : ℕ} (ks ls : List ℕ) (p : Partition n)
    (u : Fin ks.length) (v : Fin ls.length) {γ : ℕ} (hdvd : ks.get u ∣ γ) :
    psiCellFreq ks ls p u v γ = 0 := ite_eq_left_iff.mpr fun h ↦ absurd hdvd h
private theorem psiCellFreq_of_not_dvd {n : ℕ} (ks ls : List ℕ) (p : Partition n)
    (u : Fin ks.length) (v : Fin ls.length) {γ : ℕ} (hnd : ¬ ks.get u ∣ γ) :
    psiCellFreq ks ls p u v γ =
      (p.parts.count (γ * prefixProd ks.get u) / prefixProd ls.get v) % ls.get v :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hnd

private theorem psiCellFreq_eq_zero_of_gt {k l n : ℕ} {ks ls : List ℕ}
    (hcomp : IsCompatibleDecomp ks ls k l) (p : Partition n)
    (u : Fin ks.length) (v : Fin ls.length) {γ : ℕ} (hγ : n < γ) :
    psiCellFreq ks ls p u v γ = 0 := by
  rw [psiCellFreq_def]; split_ifs with hdvd
  · rfl
  · have hgt := hγ.trans_le (Nat.le_mul_of_pos_right γ (prefixProd_pos hcomp.get_pos_left u))
    rw [Multiset.count_eq_zero.mpr fun hm ↦ Nat.not_le_of_gt hgt (le_of_mem_parts hm),
      Nat.zero_div, Nat.zero_mod]
private theorem psiCellFreq_eq_zero_of_gt_sum {k l n : ℕ} {ks ls : List ℕ}
    (hcomp : IsCompatibleDecomp ks ls k l) (p : Partition n)
    (u : Fin ks.length) (v : Fin ls.length) {γ : ℕ}
    (hgt_w : ∑ a ∈ Finset.Icc 1 n, psiCellFreq ks ls p u v a * a < γ) :
    psiCellFreq ks ls p u v γ = 0 := by
  rcases Nat.eq_zero_or_pos γ with rfl | hγpos
  · exact psiCellFreq_of_dvd ks ls p u v (dvd_zero _)
  · by_cases hgt : n < γ
    · exact psiCellFreq_eq_zero_of_gt hcomp p u v hgt
    · by_contra hne
      have hle := Finset.single_le_sum (s := Finset.Icc 1 n)
        (f := fun a ↦ psiCellFreq ks ls p u v a * a) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_Icc.mpr ⟨hγpos, by omega⟩)
      have hγle := Nat.le_mul_of_pos_left γ (Nat.pos_of_ne_zero hne); omega
private def psiFwdCell {k l n : ℕ} (ks ls : List ℕ) (hcomp : IsCompatibleDecomp ks ls k l)
    (p : Partition n) (u : Fin ks.length) (v : Fin ls.length) :
    Σ w : ℕ, {q : Partition w // q ∈ regularPartitions w (ks.get u) (ls.get v)} :=
  let w := ∑ γ ∈ Finset.Icc 1 n, psiCellFreq ks ls p u v γ * γ
  have hbound : ∑ γ ∈ Finset.Icc 1 w, psiCellFreq ks ls p u v γ * γ = w := by
    by_cases hwn : w ≤ n
    · refine Finset.sum_subset (Finset.Icc_subset_Icc_right hwn) fun γ hγn hnot ↦ ?_
      rw [psiCellFreq_eq_zero_of_gt_sum hcomp p u v
        (by rw [Finset.mem_Icc] at hγn hnot; omega), zero_mul]
    · refine (Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.le_of_not_ge hwn))
        fun γ hγw hnot ↦ ?_).symm
      rw [psiCellFreq_eq_zero_of_gt hcomp p u v
        (by rw [Finset.mem_Icc] at hγw hnot; omega), zero_mul]
  ⟨w, ⟨partitionOfFreq w (psiCellFreq ks ls p u v) hbound, by
    have hlv := hcomp.get_pos_right v; rw [mem_regularPartitions_iff_count hlv]
    refine ⟨fun γ hku ↦ ?_, fun γ ↦ ?_⟩
    · rw [count_partitionOfFreq, psiCellFreq_of_dvd ks ls p u v hku]; split_ifs <;> rfl
    · rw [count_partitionOfFreq, psiCellFreq_def]; split_ifs
      exacts [hlv, Nat.mod_lt _ hlv, hlv]⟩⟩
private theorem count_psiFwdCell {k l n : ℕ} (ks ls : List ℕ)
    (hcomp : IsCompatibleDecomp ks ls k l) (p : Partition n)
    (u : Fin ks.length) (v : Fin ls.length) (γ : ℕ) :
    (psiFwdCell ks ls hcomp p u v).2.1.parts.count γ = psiCellFreq ks ls p u v γ := by
  dsimp [psiFwdCell]; rw [count_partitionOfFreq]; split_ifs with hmem
  · rfl
  · rcases Nat.eq_zero_or_pos γ with rfl | hγpos
    exacts [(psiCellFreq_of_dvd ks ls p u v (dvd_zero _)).symm,
      (psiCellFreq_eq_zero_of_gt_sum hcomp p u v (by rw [Finset.mem_Icc] at hmem; omega)).symm]
private theorem psiFwdCell_weight_sum {k l n : ℕ} (ks ls : List ℕ)
    (hcomp : IsCompatibleDecomp ks ls k l) {p : Partition n} (hp : p ∈ regularPartitions n k l) :
    ∑ u : Fin ks.length, ∑ v : Fin ls.length,
      prefixProd ks.get u * prefixProd ls.get v * (psiFwdCell ks ls hcomp p u v).1 = n := by
  have hk_prod : (∏ u : Fin ks.length, ks.get u) = k := (prod_fin_get ks).trans hcomp.1
  have hl_prod : (∏ v : Fin ls.length, ls.get v) = l := (prod_fin_get ls).trans hcomp.2.1
  have hcnt_lt : ∀ i, p.parts.count i < ∏ v, ls.get v := fun i ↦
    hl_prod ▸ ((mem_regularPartitions_iff_count hcomp.pos_right).mp hp).2 i
  have hu_sum : ∀ u : Fin ks.length,
      ∑ v : Fin ls.length,
        prefixProd ks.get u * prefixProd ls.get v * (psiFwdCell ks ls hcomp p u v).1 =
        ∑ γ ∈ (Finset.Icc 1 n).filter (¬ ks.get u ∣ ·),
          p.parts.count (γ * prefixProd ks.get u) * (γ * prefixProd ks.get u) := fun u ↦ by
    dsimp only [psiFwdCell]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    by_cases hnd : ¬ ks.get u ∣ γ
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hnd h]
      have hrad := congrArg Fin.val ((mixedRadixEquiv ls.get hcomp.get_pos_right).apply_symm_apply
        ⟨p.parts.count (γ * prefixProd ks.get u), hcnt_lt _⟩)
      simp only [mixedRadixEquiv_apply, mixedRadixEquiv_symm_apply] at hrad
      rw [← hrad, Finset.sum_mul]
      exact Finset.sum_congr rfl fun v _ ↦ by rw [psiCellFreq_of_not_dvd ks ls p u v hnd]; ring
    · push Not at hnd; rw [ite_eq_right_iff.mpr fun h ↦ absurd hnd h]
      exact Finset.sum_eq_zero fun v _ ↦ by
        rw [psiCellFreq_of_dvd ks ls p u v hnd, zero_mul, mul_zero]
  simp_rw [hu_sum]
  rw [← sum_Icc_filter_not_dvd_prod ks.get hcomp.get_pos_left n (fun i ↦ p.parts.count i * i)
    fun i hi ↦ by
      rw [Multiset.count_eq_zero.mpr fun hm ↦ Nat.not_le_of_gt hi (le_of_mem_parts hm), zero_mul],
    hk_prod]
  exact sum_Icc_filter_not_dvd_eq_weight hp
private def psiInvFreq {k l : ℕ} (ks ls : List ℕ) (hcomp : IsCompatibleDecomp ks ls k l)
    (F : PsiMatrix ks ls) (i : ℕ) : ℕ :=
  if hi : 0 < i ∧ ¬ (∏ u, ks.get u) ∣ i then
    let y := natNotDvdEquiv ks.get hcomp.get_pos_left ⟨i, hi⟩
    ∑ v : Fin ls.length, (F y.1 v).2.1.parts.count y.2.1 * prefixProd ls.get v
  else 0
private theorem psiInvFreq_def {k l : ℕ} (ks ls : List ℕ) (hcomp : IsCompatibleDecomp ks ls k l)
    (F : PsiMatrix ks ls) (i : ℕ) :
    psiInvFreq ks ls hcomp F i = if hi : 0 < i ∧ ¬ (∏ u, ks.get u) ∣ i then
      let y := natNotDvdEquiv ks.get hcomp.get_pos_left ⟨i, hi⟩
      ∑ v : Fin ls.length, (F y.1 v).2.1.parts.count y.2.1 * prefixProd ls.get v else 0 := rfl
private theorem psiInvFreq_of_dvd {k l : ℕ} (ks ls : List ℕ)
    (hcomp : IsCompatibleDecomp ks ls k l) (F : PsiMatrix ks ls) {i : ℕ}
    (hdvd : (∏ u, ks.get u) ∣ i) : psiInvFreq ks ls hcomp F i = 0 := by
  rw [psiInvFreq_def]; split_ifs with hi; exacts [absurd hdvd hi.2, rfl]
private theorem psiInvFreq_mul_prefixProd {k l : ℕ} (ks ls : List ℕ)
    (hcomp : IsCompatibleDecomp ks ls k l) (F : PsiMatrix ks ls)
    (u : Fin ks.length) {γ : ℕ} (hγ_pos : 0 < γ) (hγ_nd : ¬ ks.get u ∣ γ) :
    psiInvFreq ks ls hcomp F (γ * prefixProd ks.get u) =
      ∑ v : Fin ls.length, (F u v).2.1.parts.count γ * prefixProd ls.get v := by
  have hi : 0 < γ * prefixProd ks.get u ∧ ¬ (∏ u', ks.get u') ∣ γ * prefixProd ks.get u :=
    ⟨Nat.mul_pos hγ_pos (prefixProd_pos hcomp.get_pos_left u),
      not_dvd_prod_of_not_dvd ks.get hcomp.get_pos_left u hγ_nd⟩
  rw [psiInvFreq_def]; split_ifs; dsimp only
  rw [natNotDvdEquiv_mul_prefixProd ks.get hcomp.get_pos_left u hγ_pos hγ_nd hi]
private theorem psiInvFreq_eq_zero_of_gt {k l : ℕ} (ks ls : List ℕ)
    (hcomp : IsCompatibleDecomp ks ls k l) (F : PsiMatrix ks ls) {i : ℕ}
    (hi_gt : (∑ u, ∑ v, prefixProd ks.get u * prefixProd ls.get v * (F u v).1) < i) :
    psiInvFreq ks ls hcomp F i = 0 := by
  rw [psiInvFreq_def]; split_ifs with hi
  · dsimp only; set y := natNotDvdEquiv ks.get hcomp.get_pos_left ⟨i, hi⟩
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    have hmul : y.2.1 * prefixProd ks.get y.1 = i :=
      natNotDvdEquiv_apply_mul ks.get hcomp.get_pos_left ⟨i, hi⟩
    have hnot_mem : y.2.1 ∉ (F y.1 v).2.1.parts := fun hmem ↦ by
      have hcell : i ≤ prefixProd ks.get y.1 * prefixProd ls.get v * (F y.1 v).1 := by
        calc i = prefixProd ks.get y.1 * y.2.1 := by rw [← hmul, mul_comm]
          _ ≤ prefixProd ks.get y.1 * (prefixProd ls.get v * (F y.1 v).1) :=
              Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_left _
                (prefixProd_pos hcomp.get_pos_right v)).trans
                (Nat.mul_le_mul_left _ (le_of_mem_parts hmem)))
          _ = prefixProd ks.get y.1 * prefixProd ls.get v * (F y.1 v).1 := (mul_assoc _ _ _).symm
      have hle_tot := term_le_sum_sum
        (fun u v' ↦ prefixProd ks.get u * prefixProd ls.get v' * (F u v').1) y.1 v; omega
    rw [Multiset.count_eq_zero.mpr hnot_mem, zero_mul]
  · rfl
private theorem psiInvFreq_sum {k l : ℕ} (ks ls : List ℕ) (hcomp : IsCompatibleDecomp ks ls k l)
    (F : PsiMatrix ks ls) :
    let N := ∑ u, ∑ v, prefixProd ks.get u * prefixProd ls.get v * (F u v).1
    ∑ i ∈ Finset.Icc 1 N, psiInvFreq ks ls hcomp F i * i = N := by
  intro N
  have hfilt : ∑ i ∈ Finset.Icc 1 N, psiInvFreq ks ls hcomp F i * i =
      ∑ i ∈ (Finset.Icc 1 N).filter (¬ (∏ u, ks.get u) ∣ ·), psiInvFreq ks ls hcomp F i * i := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hdvd : (∏ u, ks.get u) ∣ i
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd hdvd h, psiInvFreq_of_dvd ks ls hcomp F hdvd,
        zero_mul]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hdvd h]
  rw [hfilt, sum_Icc_filter_not_dvd_prod ks.get hcomp.get_pos_left N
    (fun i ↦ psiInvFreq ks ls hcomp F i * i) fun i hi ↦ by
      rw [psiInvFreq_eq_zero_of_gt ks ls hcomp F hi, zero_mul]]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hinner : ∀ γ ∈ (Finset.Icc 1 N).filter (¬ ks.get u ∣ ·),
      psiInvFreq ks ls hcomp F (γ * prefixProd ks.get u) * (γ * prefixProd ks.get u) =
        ∑ v : Fin ls.length, prefixProd ks.get u * prefixProd ls.get v *
          ((F u v).2.1.parts.count γ * γ) := fun γ hγ ↦ by
    rw [psiInvFreq_mul_prefixProd ks ls hcomp F u
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hγ).1).1 (Finset.mem_filter.mp hγ).2,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← Finset.mul_sum]; congr 1
  have hwN : (F u v).1 ≤ N :=
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (prefixProd_pos hcomp.get_pos_left u)
      (prefixProd_pos hcomp.get_pos_right v))).trans (term_le_sum_sum
      (fun u' v' ↦ prefixProd ks.get u' * prefixProd ls.get v' * (F u' v').1) u v)
  refine (Finset.sum_subset (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hwN))
    fun γ _ hnot ↦ ?_).symm.trans (sum_Icc_filter_not_dvd_eq_weight (F u v).2.2)
  rw [Multiset.count_eq_zero.mpr fun hm ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
    ⟨(F u v).2.1.parts_pos hm, le_of_mem_parts hm⟩,
    ((mem_regularPartitions.mp (F u v).2.2) γ hm).1⟩), zero_mul]
private def psiInv {k l : ℕ} (ks ls : List ℕ) (hcomp : IsCompatibleDecomp ks ls k l)
    (F : PsiMatrix ks ls) : Σ n : ℕ, {p : Partition n // p ∈ regularPartitions n k l} :=
  let N := ∑ u, ∑ v, prefixProd ks.get u * prefixProd ls.get v * (F u v).1
  ⟨N, ⟨partitionOfFreq N (psiInvFreq ks ls hcomp F) (psiInvFreq_sum ks ls hcomp F), by
    have hk_prod : (∏ u : Fin ks.length, ks.get u) = k := (prod_fin_get ks).trans hcomp.1
    have hl_prod : (∏ v : Fin ls.length, ls.get v) = l := (prod_fin_get ls).trans hcomp.2.1
    rw [mem_regularPartitions_iff_count hcomp.pos_right]; refine ⟨fun i hdvd ↦ ?_, fun i ↦ ?_⟩
    · rw [count_partitionOfFreq, ← hk_prod] at *
      rw [psiInvFreq_of_dvd ks ls hcomp F hdvd]; split_ifs <;> rfl
    · rw [count_partitionOfFreq]; split_ifs
      · rw [psiInvFreq_def]; split_ifs with hi
        · dsimp only; set y := natNotDvdEquiv ks.get hcomp.get_pos_left ⟨i, hi⟩
          let β : (v : Fin ls.length) → Fin (ls.get v) := fun v ↦
            ⟨(F y.1 v).2.1.parts.count y.2.1,
              ((mem_regularPartitions_iff_count (hcomp.get_pos_right v)).mp
                (F y.1 v).2.2).2 y.2.1⟩
          rw [← hl_prod]; simpa only [mixedRadixEquiv_apply] using
            (mixedRadixEquiv ls.get hcomp.get_pos_right β).2
        · exact hcomp.pos_right
      · exact hcomp.pos_right⟩⟩
private theorem count_psiInv {k l : ℕ} (ks ls : List ℕ) (hcomp : IsCompatibleDecomp ks ls k l)
    (F : PsiMatrix ks ls) (i : ℕ) :
    (psiInv ks ls hcomp F).2.1.parts.count i = psiInvFreq ks ls hcomp F i := by
  dsimp [psiInv]; rw [count_partitionOfFreq]; split_ifs with hmem
  · rfl
  · rcases Nat.eq_zero_or_pos i with rfl | hipos
    exacts [(psiInvFreq_of_dvd ks ls hcomp F (dvd_zero _)).symm,
      (psiInvFreq_eq_zero_of_gt ks ls hcomp F (by rw [Finset.mem_Icc] at hmem; omega)).symm]

/-- Explicit decomposition bijection `\Psi_{k, l}` from `(k, l)`-regular partitions across all
weights to `ks.length × ls.length` matrices of `(ks.get u, ls.get v)`-regular partitions for any
compatible factorization `IsCompatibleDecomp ks ls k l`. -/
def psiBijection {k l : ℕ} (ks ls : List ℕ) (hcomp : IsCompatibleDecomp ks ls k l) :
    (Σ n : ℕ, {p : Partition n // p ∈ regularPartitions n k l}) ≃
      ((u : Fin ks.length) → (v : Fin ls.length) →
        Σ w : ℕ, {q : Partition w // q ∈ regularPartitions w (ks.get u) (ls.get v)}) where
  toFun x u v := psiFwdCell ks ls hcomp x.2.1 u v
  invFun F := psiInv ks ls hcomp F
  left_inv x := by
    have hk_prod : (∏ u : Fin ks.length, ks.get u) = k := (prod_fin_get ks).trans hcomp.1
    have hl_prod : (∏ v : Fin ls.length, ls.get v) = l := (prod_fin_get ls).trans hcomp.2.1
    refine sigma_regularPartitions_ext fun i hipos ↦ ?_
    rw [count_psiInv, psiInvFreq_def]; split_ifs with hi
    · dsimp only; set y := natNotDvdEquiv ks.get hcomp.get_pos_left ⟨i, hi⟩
      have hmul := natNotDvdEquiv_apply_mul ks.get hcomp.get_pos_left ⟨i, hi⟩
      have hcnt_lt : x.2.1.parts.count i < ∏ v, ls.get v :=
        hl_prod ▸ ((mem_regularPartitions_iff_count hcomp.pos_right).mp x.2.2).2 i
      have hrad := congrArg Fin.val ((mixedRadixEquiv ls.get hcomp.get_pos_right).apply_symm_apply
        ⟨x.2.1.parts.count i, hcnt_lt⟩)
      simp only [mixedRadixEquiv_apply, mixedRadixEquiv_symm_apply] at hrad
      refine (Finset.sum_congr rfl fun v _ ↦ ?_).trans hrad
      rw [count_psiFwdCell, psiCellFreq_of_not_dvd ks ls x.2.1 y.1 v y.2.2.2, hmul]
    · have hdvd : k ∣ i := hk_prod ▸ (by push Not at hi; exact hi hipos)
      exact (((mem_regularPartitions_iff_count hcomp.pos_right).mp x.2.2).1 i hdvd).symm
  right_inv F := by
    ext u v : 2; refine sigma_regularPartitions_ext fun γ hγpos ↦ ?_
    rw [count_psiFwdCell, psiCellFreq_def]; split_ifs with hdvd
    · exact (((mem_regularPartitions_iff_count (hcomp.get_pos_right v)).mp
        (F u v).2.2).1 γ hdvd).symm
    · rw [count_psiInv, psiInvFreq_mul_prefixProd ks ls hcomp F u hγpos hdvd]
      let β : (v' : Fin ls.length) → Fin (ls.get v') := fun v' ↦ ⟨(F u v').2.1.parts.count γ,
        ((mem_regularPartitions_iff_count (hcomp.get_pos_right v')).mp (F u v').2.2).2 γ⟩
      simpa only [mixedRadixEquiv_symm_apply, mixedRadixEquiv_apply, β] using congrArg
        (fun g ↦ (g v).1) ((mixedRadixEquiv ls.get hcomp.get_pos_right).symm_apply_apply β)

/-- Weight decomposition identity `|\lambda| = \sum_{u, v} K_u L_v |\lambda_{u, v}|` for
`psiBijection`. -/
theorem psiBijection_weight {k l : ℕ} (ks ls : List ℕ) (hcomp : IsCompatibleDecomp ks ls k l)
    (p : Σ n : ℕ, {q : Partition n // q ∈ regularPartitions n k l}) :
    p.1 = ∑ u : Fin ks.length, ∑ v : Fin ls.length,
      prefixProd ks.get u * prefixProd ls.get v * (psiBijection ks ls hcomp p u v).1 := by
  dsimp [psiBijection]; exact (psiFwdCell_weight_sum ks ls hcomp p.2.2).symm

/-- Weight assembly identity for `(psiBijection ks ls hcomp).symm`. -/
@[simp]
theorem psiBijection_symm_weight {k l : ℕ} (ks ls : List ℕ) (hcomp : IsCompatibleDecomp ks ls k l)
    (F : (u : Fin ks.length) → (v : Fin ls.length) →
      Σ w : ℕ, {q : Partition w // q ∈ regularPartitions w (ks.get u) (ls.get v)}) :
    ((psiBijection ks ls hcomp).symm F).1 = ∑ u : Fin ks.length, ∑ v : Fin ls.length,
      prefixProd ks.get u * prefixProd ls.get v * (F u v).1 := by
  dsimp [psiBijection, psiInv]; rfl

/-- Frequency of `γ` (`¬ ks.get u ∣ γ`) in cell `(u, v)` of `psiBijection ks ls hcomp p`. -/
theorem count_psiBijection_of_not_dvd {k l : ℕ} (ks ls : List ℕ)
    (hcomp : IsCompatibleDecomp ks ls k l)
    (p : Σ n : ℕ, {q : Partition n // q ∈ regularPartitions n k l})
    (u : Fin ks.length) (v : Fin ls.length) {γ : ℕ} (hnd : ¬ ks.get u ∣ γ) :
    (psiBijection ks ls hcomp p u v).2.1.parts.count γ =
      (p.2.1.parts.count (γ * prefixProd ks.get u) / prefixProd ls.get v) % ls.get v := by
  change (psiFwdCell ks ls hcomp p.2.1 u v).2.1.parts.count γ = _
  rw [count_psiFwdCell, psiCellFreq_of_not_dvd ks ls p.2.1 u v hnd]

/-- Assembled frequency of `γ * prefixProd ks.get u` (`0 < γ`, `¬ ks.get u ∣ γ`) in
`(psiBijection ks ls hcomp).symm F`. -/
theorem count_psiBijection_symm_mul_prefixProd {k l : ℕ} (ks ls : List ℕ)
    (hcomp : IsCompatibleDecomp ks ls k l)
    (F : (u : Fin ks.length) → (v : Fin ls.length) →
      Σ w : ℕ, {q : Partition w // q ∈ regularPartitions w (ks.get u) (ls.get v)})
    (u : Fin ks.length) {γ : ℕ} (hγ_pos : 0 < γ) (hγ_nd : ¬ ks.get u ∣ γ) :
    ((psiBijection ks ls hcomp).symm F).2.1.parts.count (γ * prefixProd ks.get u) =
      ∑ v : Fin ls.length, (F u v).2.1.parts.count γ * prefixProd ls.get v := by
  change (psiInv ks ls hcomp F).2.1.parts.count (γ * prefixProd ks.get u) = _
  rw [count_psiInv, psiInvFreq_mul_prefixProd ks ls hcomp F u hγ_pos hγ_nd]

/-- Assembled frequency of any multiple of `k` in `(psiBijection ks ls hcomp).symm F` is `0`. -/
theorem count_psiBijection_symm_of_dvd {k l : ℕ} (ks ls : List ℕ)
    (hcomp : IsCompatibleDecomp ks ls k l)
    (F : (u : Fin ks.length) → (v : Fin ls.length) →
      Σ w : ℕ, {q : Partition w // q ∈ regularPartitions w (ks.get u) (ls.get v)})
    {i : ℕ} (hdvd : k ∣ i) : ((psiBijection ks ls hcomp).symm F).2.1.parts.count i = 0 :=
  ((mem_regularPartitions_iff_count hcomp.pos_right).mp
    ((psiBijection ks ls hcomp).symm F).2.2).1 i hdvd

/-- Fixed-weight fiber form of `psiBijection`: `(k, l)`-regular partitions of weight `n`
correspond bijectively to pairs of a cell-weight matrix `w` satisfying
`∑ u, ∑ v, K_u * L_v * w u v = n` and `(k_u, l_v)`-regular partitions of weights `w u v`. -/
def psiFixedWeightEquiv (n : ℕ) {k l : ℕ} (ks ls : List ℕ)
    (hcomp : IsCompatibleDecomp ks ls k l) :
    {p : Partition n // p ∈ regularPartitions n k l} ≃
      Σ w : {w : Fin ks.length → Fin ls.length → ℕ //
          ∑ u, ∑ v, prefixProd ks.get u * prefixProd ls.get v * w u v = n},
        (u : Fin ks.length) → (v : Fin ls.length) →
          {q : Partition (w.1 u v) // q ∈ regularPartitions (w.1 u v) (ks.get u) (ls.get v)} where
  toFun p := ⟨⟨fun u v ↦ (psiBijection ks ls hcomp ⟨n, p⟩ u v).1,
    (psiBijection_weight ks ls hcomp ⟨n, p⟩).symm⟩,
    fun u v ↦ (psiBijection ks ls hcomp ⟨n, p⟩ u v).2⟩
  invFun wq := sigmaCastSecond ((psiBijection ks ls hcomp).symm fun u v ↦ ⟨wq.1.1 u v, wq.2 u v⟩)
    ((psiBijection_symm_weight ks ls hcomp _).trans wq.1.2)
  left_inv p := sigmaCastSecond_eq_of_sigma_eq
    (P := fun m ↦ {r : Partition m // r ∈ regularPartitions m k l}) _ _ p
    ((psiBijection ks ls hcomp).symm_apply_apply ⟨n, p⟩)
  right_inv := by
    rintro ⟨⟨w, hw⟩, q⟩; dsimp only
    set x := (psiBijection ks ls hcomp).symm fun u v ↦ ⟨w u v, q u v⟩ with hx_def
    have hx : x.1 = n := (psiBijection_symm_weight ks ls hcomp _).trans hw
    have hfx' : psiBijection ks ls hcomp ⟨n, sigmaCastSecond x hx⟩ =
        fun u v ↦ ⟨w u v, q u v⟩ := by
      rw [sigma_sigmaCastSecond x hx, hx_def, Equiv.apply_symm_apply]
    generalize (psiBijection_weight ks ls hcomp ⟨n, sigmaCastSecond x hx⟩).symm = hw'
    revert hw'; rw [hfx']; intro hw'; rfl

/-! ### Cellwise and Main Little Glaisher Bijections -/

/-- Cellwise weight-preserving bijection between `(k, l)`-regular and `(l, k)`-regular partitions
of `n` when `0 < k`, `0 < l`, and `k = l ∨ Nat.Coprime k l`. -/
noncomputable def cellBijection (n : ℕ) {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hkl : k = l ∨ Nat.Coprime k l) :
    {p : Partition n // p ∈ regularPartitions n k l} ≃
      {q : Partition n // q ∈ regularPartitions n l k} :=
  if h : k = l then sameBaseBijection n h else coprimeBijection n k l hk hl (hkl.resolve_left h)

/-- When `k = l`, `cellBijection` simplifies to `sameBaseBijection`. -/
theorem cellBijection_of_eq (n : ℕ) {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hkl : k = l ∨ Nat.Coprime k l) (h : k = l) :
    cellBijection n hk hl hkl = sameBaseBijection n h := by simp [cellBijection, h]

/-- When `Nat.Coprime k l`, `cellBijection` coincides with `coprimeBijection`. -/
theorem cellBijection_of_coprime (n : ℕ) {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hkl : k = l ∨ Nat.Coprime k l) (hcop : Nat.Coprime k l) :
    cellBijection n hk hl hkl = coprimeBijection n k l hk hl hcop := by
  dsimp [cellBijection]; split_ifs with h
  exacts [(coprimeBijection_eq_sameBaseBijection n hk hl h hcop).symm, rfl]

@[simp]
theorem cellBijection_symm (n : ℕ) {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hkl : k = l ∨ Nat.Coprime k l) :
    (cellBijection n hk hl hkl).symm =
      cellBijection n hl hk (hkl.imp Eq.symm Nat.Coprime.symm) := by
  dsimp [cellBijection]; by_cases h : k = l <;> [subst h; skip] <;> simp [*, Ne.symm]

/-- Unconstrained-weight Little Glaisher bijection
`\Psi_{l, k}^{-1} \circ (\prod_{u, v} (\Phi_{k_u} \circ \Phi_{l_v}^{-1})) \circ \Psi_{k, l}`
associated to a compatible decomposition `IsCompatibleDecomp ks ls k l`. -/
noncomputable def littleGlaisherSigmaBijection {k l : ℕ} (ks ls : List ℕ)
    (hcomp : IsCompatibleDecomp ks ls k l) :
    (Σ n : ℕ, {p : Partition n // p ∈ regularPartitions n k l}) ≃
      (Σ n : ℕ, {q : Partition n // q ∈ regularPartitions n l k}) :=
  ((psiBijection ks ls hcomp).trans
    { toFun := fun F v u ↦ ⟨(F u v).1, cellBijection (F u v).1 (hcomp.get_pos_left u)
        (hcomp.get_pos_right v) (hcomp.get_compat u v) (F u v).2⟩
      invFun := fun G u v ↦ ⟨(G v u).1, cellBijection (G v u).1 (hcomp.get_pos_right v)
        (hcomp.get_pos_left u) (hcomp.symm.get_compat v u) (G v u).2⟩
      left_inv := fun F ↦ by
        ext u v : 2; dsimp only
        rw [show hcomp.symm.get_compat v u = (hcomp.get_compat u v).imp Eq.symm Nat.Coprime.symm
          from Subsingleton.elim _ _,
          ← cellBijection_symm (F u v).1 (hcomp.get_pos_left u) (hcomp.get_pos_right v)
            (hcomp.get_compat u v), Equiv.symm_apply_apply]
      right_inv := fun G ↦ by
        ext v u : 2; dsimp only
        rw [show hcomp.get_compat u v = (hcomp.symm.get_compat v u).imp Eq.symm Nat.Coprime.symm
          from Subsingleton.elim _ _,
          ← cellBijection_symm (G v u).1 (hcomp.get_pos_right v) (hcomp.get_pos_left u)
            (hcomp.symm.get_compat v u), Equiv.symm_apply_apply] }).trans
    (psiBijection ls ks hcomp.symm).symm

private theorem littleGlaisherSigmaBijection_apply {k l : ℕ} (ks ls : List ℕ)
    (hcomp : IsCompatibleDecomp ks ls k l)
    (x : Σ n : ℕ, {p : Partition n // p ∈ regularPartitions n k l}) :
    littleGlaisherSigmaBijection ks ls hcomp x = (psiBijection ls ks hcomp.symm).symm fun v u ↦
      ⟨(psiBijection ks ls hcomp x u v).1, cellBijection (psiBijection ks ls hcomp x u v).1
        (hcomp.get_pos_left u) (hcomp.get_pos_right v) (hcomp.get_compat u v)
        (psiBijection ks ls hcomp x u v).2⟩ := rfl

/-- `littleGlaisherSigmaBijection` preserves partition weight identically. -/
@[simp]
theorem littleGlaisherSigmaBijection_weight {k l : ℕ} (ks ls : List ℕ)
    (hcomp : IsCompatibleDecomp ks ls k l)
    (x : Σ n : ℕ, {p : Partition n // p ∈ regularPartitions n k l}) :
    (littleGlaisherSigmaBijection ks ls hcomp x).1 = x.1 := by
  rw [littleGlaisherSigmaBijection_apply, psiBijection_symm_weight, Finset.sum_comm,
    psiBijection_weight ks ls hcomp x]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp]
theorem littleGlaisherSigmaBijection_symm {k l : ℕ} (ks ls : List ℕ)
    (hcomp : IsCompatibleDecomp ks ls k l) :
    (littleGlaisherSigmaBijection ks ls hcomp).symm =
      littleGlaisherSigmaBijection ls ks hcomp.symm := by
  ext1 x; dsimp [littleGlaisherSigmaBijection]

/-- Fixed-weight explicit Little Glaisher bijection between `(k, l)`-regular and `(l, k)`-regular
partitions of `n` associated to any compatible decomposition `IsCompatibleDecomp ks ls k l`. -/
noncomputable def littleGlaisherBijection (n : ℕ) {k l : ℕ} (ks ls : List ℕ)
    (hcomp : IsCompatibleDecomp ks ls k l) :
    {p : Partition n // p ∈ regularPartitions n k l} ≃
      {q : Partition n // q ∈ regularPartitions n l k} where
  toFun p := sigmaCastSecond (littleGlaisherSigmaBijection ks ls hcomp ⟨n, p⟩)
    (littleGlaisherSigmaBijection_weight ks ls hcomp ⟨n, p⟩)
  invFun q := sigmaCastSecond (littleGlaisherSigmaBijection ls ks hcomp.symm ⟨n, q⟩)
    (littleGlaisherSigmaBijection_weight ls ks hcomp.symm ⟨n, q⟩)
  left_inv p := sigmaCastSecond_eq_of_sigma_eq
    (P := fun m ↦ {r : Partition m // r ∈ regularPartitions m k l}) _ _ p (by
    rw [sigma_sigmaCastSecond, ← littleGlaisherSigmaBijection_symm ks ls hcomp,
      Equiv.symm_apply_apply])
  right_inv q := sigmaCastSecond_eq_of_sigma_eq
    (P := fun m ↦ {r : Partition m // r ∈ regularPartitions m l k}) _ _ q (by
    rw [sigma_sigmaCastSecond, show hcomp = hcomp.symm.symm from Subsingleton.elim _ _,
      ← littleGlaisherSigmaBijection_symm ls ks hcomp.symm, Equiv.symm_apply_apply])

/-- Embedding `littleGlaisherBijection n ks ls hcomp p` into `Sigma` yields
`littleGlaisherSigmaBijection ks ls hcomp ⟨n, p⟩`. -/
theorem sigma_littleGlaisherBijection (n : ℕ) {k l : ℕ} (ks ls : List ℕ)
    (hcomp : IsCompatibleDecomp ks ls k l)
    (p : {p : Partition n // p ∈ regularPartitions n k l}) :
    (⟨n, littleGlaisherBijection n ks ls hcomp p⟩ :
      Σ m : ℕ, {q : Partition m // q ∈ regularPartitions m l k}) =
      littleGlaisherSigmaBijection ks ls hcomp ⟨n, p⟩ := by
  dsimp [littleGlaisherBijection]; exact sigma_sigmaCastSecond _ _

@[simp]
theorem littleGlaisherBijection_symm (n : ℕ) {k l : ℕ} (ks ls : List ℕ)
    (hcomp : IsCompatibleDecomp ks ls k l) :
    (littleGlaisherBijection n ks ls hcomp).symm =
      littleGlaisherBijection n ls ks hcomp.symm := by ext1 q; dsimp [littleGlaisherBijection]

/-- Canonical fixed-weight Little Glaisher equivalence between `(k, l)`-regular and
`(l, k)`-regular partitions of `n` (`0 < k`, `0 < l`), using prime factor lists. -/
noncomputable def littleGlaisherEquiv (n : ℕ) {k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    {p : Partition n // p ∈ regularPartitions n k l} ≃
      {q : Partition n // q ∈ regularPartitions n l k} :=
  littleGlaisherBijection n k.primeFactorsList l.primeFactorsList
    (isCompatibleDecomp_primeFactorsList hk hl)

/-- Purely bijective proof of the Little Glaisher theorem via `littleGlaisherEquiv`. -/
theorem little_glaisher_bijective (n : ℕ) {k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    (regularPartitions n k l).card = (regularPartitions n l k).card := by
  rw [← Fintype.card_coe (regularPartitions n k l), ← Fintype.card_coe (regularPartitions n l k)]
  exact Fintype.card_congr (littleGlaisherEquiv n hk hl)

/-! ### Specialization to `k = 2` and `l = 2 ^ p * o` with `Odd o` -/

/-- For `k = 2` and `l = 2 ^ p * o` with `Odd o`, `ks = [2]` and `ls = List.replicate p 2 ++ [o]`
form a compatible decomposition. -/
theorem isCompatibleDecomp_two_twoPow_mul_odd (p : ℕ) {o : ℕ} (ho : Odd o) :
    IsCompatibleDecomp [2] (List.replicate p 2 ++ [o]) 2 (2 ^ p * o) := by
  refine ⟨by simp, by simp [List.prod_replicate], by simp, fun y hy ↦ ?_, fun x hx y hy ↦ ?_⟩
  · rcases List.mem_append.mp hy with hy | hy
    exacts [List.eq_of_mem_replicate hy ▸ Nat.two_pos, List.mem_singleton.mp hy ▸ Odd.pos ho]
  · rw [List.mem_singleton.mp hx]; rcases List.mem_append.mp hy with hy | hy
    exacts [Or.inl (List.eq_of_mem_replicate hy).symm,
      List.mem_singleton.mp hy ▸ Or.inr (Nat.coprime_two_left.mpr ho)]
private theorem get_replicate_append_singleton_lt {p o : ℕ}
    {v : Fin (List.replicate p 2 ++ [o]).length} (hv : v.1 < p) :
    (List.replicate p 2 ++ [o]).get v = 2 := by
  rw [List.get_eq_getElem, List.getElem_append_left (by simpa using hv), List.getElem_replicate]
private theorem get_replicate_append_singleton_last (p o : ℕ) :
    (List.replicate p 2 ++ [o]).get ⟨p, by simp⟩ = o := by simp [List.get_eq_getElem]
/-- Every prefix product of `List.replicate p 2 ++ [o]` at index `v` equals `2 ^ v.1`. -/
theorem prefixProd_replicate_two_append_singleton (p o : ℕ)
    (v : Fin (List.replicate p 2 ++ [o]).length) :
    prefixProd (List.replicate p 2 ++ [o]).get v = 2 ^ v.1 := by
  rw [prefixProd_def, Finset.prod_congr rfl fun u hu ↦ get_replicate_append_singleton_lt (by
    have hv_lt : v.1 < p + 1 := by simpa [List.length_replicate] using v.2
    have huv : u.1 < v.1 := Fin.lt_def.mp (Finset.mem_filter.mp hu).2; omega), Finset.prod_const]
  congr 1; rw [← Finset.card_image_of_injective _ Fin.val_injective]
  suffices (Finset.univ.filter (· < v)).image Fin.val = Finset.range v.1 by
    rw [this, Finset.card_range]
  ext m; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
    Finset.mem_range]
  exact ⟨by rintro ⟨u, hlt, rfl⟩; exact hlt, fun hm ↦ ⟨⟨m, hm.trans v.2⟩, hm, rfl⟩⟩

/-- Dyadic-digit frequency action of `littleGlaisherBijection` for `ks = [2]` and
`ls = List.replicate p 2 ++ [o]` (`Odd o`): for `j < p` and odd `γ`, the multiplicity of
`γ * 2 ^ j` in the image equals `(q.1.parts.count γ / 2 ^ j) % 2`. -/
theorem count_littleGlaisherBijection_two_dyadic (n p : ℕ) {o : ℕ} (ho : Odd o)
    (q : {q : Partition n // q ∈ regularPartitions n 2 (2 ^ p * o)})
    {j : ℕ} (hj : j < p) {γ : ℕ} (hγ_pos : 0 < γ) (hγ_odd : ¬ 2 ∣ γ) :
    (littleGlaisherBijection n [2] (List.replicate p 2 ++ [o])
      (isCompatibleDecomp_two_twoPow_mul_odd p ho) q).1.parts.count (γ * 2 ^ j) =
      (q.1.parts.count γ / 2 ^ j) % 2 := by
  set ks : List ℕ := [2]; set ls := List.replicate p 2 ++ [o]
  set hcomp := isCompatibleDecomp_two_twoPow_mul_odd p ho
  let v : Fin ls.length := ⟨j, by simp [ls]; omega⟩; let u0 : Fin ks.length := ⟨0, by decide⟩
  have hku : ks.get u0 = 2 := rfl; have hlv : ls.get v = 2 := get_replicate_append_singleton_lt hj
  have hpref_v : prefixProd ls.get v = 2 ^ j := prefixProd_replicate_two_append_singleton p o v
  have hsum1 : ∀ f : Fin ks.length → ℕ, ∑ u, f u = f u0 := Fin.sum_univ_one
  have hsig := congrArg (fun x ↦ x.2.1.parts.count (γ * 2 ^ j))
    (sigma_littleGlaisherBijection n ks ls hcomp q); dsimp only at hsig
  rw [hsig, show γ * 2 ^ j = γ * prefixProd ls.get v by rw [hpref_v],
    littleGlaisherSigmaBijection_apply,
    count_psiBijection_symm_mul_prefixProd ls ks hcomp.symm _ v hγ_pos (by rwa [hlv]), hsum1,
    show prefixProd ks.get u0 = 1 from prefixProd_zero _, mul_one]
  set cell := psiBijection ks ls hcomp ⟨n, q⟩ u0 v
  change (cellBijection cell.1 _ _ _ cell.2).1.parts.count γ = _
  rw [cellBijection_of_eq cell.1 _ _ _ (hku.trans hlv.symm), sameBaseBijection_apply_val,
    count_psiBijection_of_not_dvd ks ls hcomp ⟨n, q⟩ u0 v (by rwa [hku]),
    show prefixProd ks.get u0 = 1 from prefixProd_zero _, mul_one, hpref_v, hlv]

/-- Top-level (`j = p`) frequency action of `littleGlaisherBijection` for `ks = [2]` and
`ls = List.replicate p 2 ++ [o]` (`Odd o`): for `δ > 0` with `¬ o ∣ δ`, the multiplicity of
`δ * 2 ^ p` in the image equals that of `δ` under `coprimeBijection` on cell `(0, p)`. -/
theorem count_littleGlaisherBijection_two_top (n p : ℕ) {o : ℕ} (ho : Odd o)
    (q : {q : Partition n // q ∈ regularPartitions n 2 (2 ^ p * o)})
    {δ : ℕ} (hδ_pos : 0 < δ) (hδ_nd : ¬ o ∣ δ) :
    let hcomp := isCompatibleDecomp_two_twoPow_mul_odd p ho
    let vp : Fin (List.replicate p 2 ++ [o]).length := ⟨p, by simp⟩
    let u0 : Fin ([2] : List ℕ).length := ⟨0, by decide⟩
    let cell := psiBijection [2] (List.replicate p 2 ++ [o]) hcomp ⟨n, q⟩ u0 vp
    (littleGlaisherBijection n [2] (List.replicate p 2 ++ [o]) hcomp q).1.parts.count
      (δ * 2 ^ p) =
      (coprimeBijection cell.1 _ _ (hcomp.get_pos_left u0) (hcomp.get_pos_right vp)
        (by rw [show ([2] : List ℕ).get u0 = 2 from rfl,
          get_replicate_append_singleton_last]; exact Nat.coprime_two_left.mpr ho)
        cell.2).1.parts.count δ := by
  intro hcomp vp u0 cell; let ls := List.replicate p 2 ++ [o]
  have hvp : ls.get vp = o := get_replicate_append_singleton_last p o
  have hpref : prefixProd ls.get vp = 2 ^ p := prefixProd_replicate_two_append_singleton p o vp
  have hsum1 : ∀ f : Fin ([2] : List ℕ).length → ℕ, ∑ u, f u = f u0 := Fin.sum_univ_one
  have hsig := congrArg (fun x ↦ x.2.1.parts.count (δ * 2 ^ p))
    (sigma_littleGlaisherBijection n [2] ls hcomp q); dsimp only at hsig
  rw [hsig, show δ * 2 ^ p = δ * prefixProd ls.get vp by rw [hpref],
    littleGlaisherSigmaBijection_apply,
    count_psiBijection_symm_mul_prefixProd ls [2] hcomp.symm _ vp hδ_pos (by rwa [hvp]), hsum1,
    show prefixProd ([2] : List ℕ).get u0 = 1 from prefixProd_zero _, mul_one]
  change (cellBijection cell.1 _ _ _ cell.2).1.parts.count δ = _
  rw [cellBijection_of_coprime cell.1 _ _ _ (by
    rw [show ([2] : List ℕ).get u0 = 2 from rfl, hvp]; exact Nat.coprime_two_left.mpr ho)]

/-! ### Prime-GCD Factorization and Optimality Counterexample -/

/-- Product `\prod_{b_p = 0} p^{a_p}` of prime powers dividing `k` whose prime base does not
divide `l`. -/
def konanUnsharedProd (k l : ℕ) : ℕ :=
  (((k * l).primeFactorsList.dedup.filter fun p ↦ l.primeFactorsList.count p = 0).map
    fun p ↦ p ^ k.primeFactorsList.count p).prod

/-- List of shared prime-power blocks `p ^ gcd(a_p, b_p)` repeated `a_p / gcd(a_p, b_p)` times
across primes `p ∣ k * l` with `b_p > 0`. -/
def konanSharedBlocks (k l : ℕ) : List ℕ :=
  ((k * l).primeFactorsList.dedup.filter fun p ↦ 0 < l.primeFactorsList.count p).flatMap fun p ↦
    let a := k.primeFactorsList.count p; let g := Nat.gcd a (l.primeFactorsList.count p)
    List.replicate (a / g) (p ^ g)

/-- Left factor list of Konan's prime-`gcd` decomposition of `(k, l)`. -/
def konanGcdDecompLeft (k l : ℕ) : List ℕ :=
  konanSharedBlocks k l ++ if 1 < konanUnsharedProd k l then [konanUnsharedProd k l] else []
/-- Right factor list of Konan's prime-`gcd` decomposition of `(k, l)`. -/
def konanGcdDecompRight (k l : ℕ) : List ℕ :=
  konanSharedBlocks l k ++ if 1 < konanUnsharedProd l k then [konanUnsharedProd l k] else []

private theorem konanGcdDecompLeft_prod {k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    (konanGcdDecompLeft k l).prod = k := by
  dsimp [konanGcdDecompLeft]; rw [List.prod_append]; let P := (k * l).primeFactorsList.dedup
  have hshared : (konanSharedBlocks k l).prod =
      ((P.filter fun p ↦ decide (0 < l.primeFactorsList.count p)).map
        fun p ↦ p ^ k.primeFactorsList.count p).prod := by
    dsimp [konanSharedBlocks, P]; rw [prod_flatMap_eq_prod_map]
    exact congrArg List.prod (List.map_congr_left fun p _ ↦ by
      rw [List.prod_replicate, ← pow_mul, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)])
  have htail : (if 1 < konanUnsharedProd k l then [konanUnsharedProd k l] else []).prod =
      ((P.filter fun p ↦ !(decide (0 < l.primeFactorsList.count p))).map
        fun p ↦ p ^ k.primeFactorsList.count p).prod := by
    have hUpos : 0 < konanUnsharedProd k l := List.prod_pos fun x hx ↦ by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact Nat.pow_pos (Nat.prime_of_mem_primeFactorsList
        (List.mem_dedup.mp (List.mem_of_mem_filter hp))).pos
    have heqU : konanUnsharedProd k l =
        ((P.filter fun p ↦ !(decide (0 < l.primeFactorsList.count p))).map
          fun p ↦ p ^ k.primeFactorsList.count p).prod := by
      dsimp [konanUnsharedProd, P]; congr 2
      exact List.filter_congr fun p _ ↦ by cases l.primeFactorsList.count p <;> simp
    split_ifs with h1 <;> [simp [heqU]; (simp only [List.prod_nil]; omega)]
  rw [hshared, htail, prod_filter_mul_prod_filter_not]
  have hsub : ∀ p ∈ k.primeFactorsList, p ∈ P := fun p hp ↦
    let ⟨hpr, hdvd⟩ := (Nat.mem_primeFactorsList hk.ne').mp hp
    List.mem_dedup.mpr ((Nat.mem_primeFactorsList (Nat.mul_ne_zero hk.ne' hl.ne')).mpr
      ⟨hpr, dvd_mul_of_dvd_left hdvd l⟩)
  rw [prod_map_pow_count_eq_prod (List.nodup_dedup _) hsub, Nat.prod_primeFactorsList hk.ne']

/-- Every entry in `konanGcdDecompLeft k l` is strictly greater than `1`. -/
theorem one_lt_of_mem_konanGcdDecompLeft {k l x : ℕ} (hx : x ∈ konanGcdDecompLeft k l) :
    1 < x := by
  dsimp [konanGcdDecompLeft, konanSharedBlocks] at hx
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨p, hp, hrep⟩ := List.mem_flatMap.mp hx; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hrep
    have hp_pr := Nat.prime_of_mem_primeFactorsList
      (List.mem_dedup.mp (List.mem_of_mem_filter hp))
    have hb : 0 < l.primeFactorsList.count p := of_decide_eq_true (List.mem_filter.mp hp).2
    exact hp_pr.one_lt.trans_le (Nat.le_self_pow (Nat.gcd_pos_of_pos_right _ hb).ne' p)
  · split_ifs at hx with h1; exacts [List.mem_singleton.mp hx ▸ h1, by cases hx]

private theorem mem_konanUnshared_prime_coprime {k l p q : ℕ} (hp_prime : p.Prime)
    (hp_pos : 0 < l.primeFactorsList.count p)
    (hq_mem : q ∈ (k * l).primeFactorsList.dedup.filter fun r ↦ l.primeFactorsList.count r = 0) :
    Nat.Coprime p q := by
  have hq_pr := Nat.prime_of_mem_primeFactorsList
    (List.mem_dedup.mp (List.mem_of_mem_filter hq_mem))
  have hq0 : l.primeFactorsList.count q = 0 := of_decide_eq_true (List.mem_filter.mp hq_mem).2
  exact (Nat.coprime_primes hp_prime hq_pr).mpr fun h ↦ by subst h; omega
private theorem konanShared_coprime_unshared {k l x : ℕ} (hx : x ∈ konanSharedBlocks k l) :
    Nat.Coprime x (konanUnsharedProd l k) := by
  dsimp [konanSharedBlocks, konanUnsharedProd] at hx ⊢
  obtain ⟨p, hp, hxp⟩ := List.mem_flatMap.mp hx; obtain ⟨hne, rfl⟩ := List.mem_replicate.mp hxp
  have hp_pos : 0 < k.primeFactorsList.count p := Nat.pos_of_ne_zero fun hz ↦ hne (by simp [hz])
  have hp_pr := Nat.prime_of_mem_primeFactorsList
    (List.mem_dedup.mp (List.mem_of_mem_filter hp))
  refine Nat.coprime_list_prod_right_iff.mpr fun z hz ↦ ?_
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hz
  exact (mem_konanUnshared_prime_coprime hp_pr hp_pos hq).pow _ _

/-- **Validity of Konan's prime-`gcd` decomposition**: for all positive `k` and `l`,
`konanGcdDecompLeft k l` and `konanGcdDecompRight k l` form a compatible decomposition of
`(k, l)`. -/
theorem isCompatibleDecomp_konanGcdDecomp {k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    IsCompatibleDecomp (konanGcdDecompLeft k l) (konanGcdDecompRight k l) k l := by
  have hr_eq : konanGcdDecompRight k l = konanGcdDecompLeft l k := rfl
  refine ⟨konanGcdDecompLeft_prod hk hl, hr_eq ▸ konanGcdDecompLeft_prod hl hk,
    fun _ hx ↦ Nat.zero_lt_of_lt (one_lt_of_mem_konanGcdDecompLeft hx),
    fun _ hy ↦ Nat.zero_lt_of_lt (one_lt_of_mem_konanGcdDecompLeft (hr_eq ▸ hy)),
    fun x hx y hy ↦ ?_⟩
  dsimp [konanGcdDecompLeft, konanGcdDecompRight] at hx hy
  rcases List.mem_append.mp hx with hx | hx <;> rcases List.mem_append.mp hy with hy | hy
  · dsimp [konanSharedBlocks] at hx hy
    obtain ⟨p, hp, hxp⟩ := List.mem_flatMap.mp hx; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hxp
    obtain ⟨q, hq, hyq⟩ := List.mem_flatMap.mp hy; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hyq
    exact if hpq : p = q then Or.inl (hpq ▸ congrArg (p ^ ·) (Nat.gcd_comm _ _))
      else Or.inr (((Nat.coprime_primes
        (Nat.prime_of_mem_primeFactorsList (List.mem_dedup.mp (List.mem_of_mem_filter hp)))
        (Nat.prime_of_mem_primeFactorsList (List.mem_dedup.mp (List.mem_of_mem_filter hq)))).mpr
        hpq).pow _ _)
  · split_ifs at hy with h1; exacts [List.mem_singleton.mp hy ▸ Or.inr
      (konanShared_coprime_unshared hx), by cases hy]
  · split_ifs at hx with h1; exacts [List.mem_singleton.mp hx ▸ Or.inr
      (konanShared_coprime_unshared hy).symm, by cases hx]
  · split_ifs at hx with h1x; swap; · cases hx
    split_ifs at hy with h1y; swap; · cases hy
    rw [List.mem_singleton.mp hx, List.mem_singleton.mp hy]; dsimp [konanUnsharedProd]
    refine Or.inr (Nat.coprime_list_prod_left_iff.mpr fun z₁ hz₁ ↦
      Nat.coprime_list_prod_right_iff.mpr fun z₂ hz₂ ↦ ?_)
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz₁; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hz₂
    by_cases hp0 : k.primeFactorsList.count p = 0
    · simp [hp0]
    · exact (mem_konanUnshared_prime_coprime
        (Nat.prime_of_mem_primeFactorsList (List.mem_dedup.mp (List.mem_of_mem_filter hp)))
        (Nat.pos_of_ne_zero hp0) hq).pow _ _
private theorem primeFactorsList_eq_of_sorted {n : ℕ} {l : List ℕ} (hprod : l.prod = n)
    (hprime : ∀ p ∈ l, p.Prime) (hsort : l.SortedLE) : n.primeFactorsList = l :=
  ((Nat.primeFactorsList_unique hprod hprime).symm).eq_of_sortedLE
    (Nat.primeFactorsList_sorted n) hsort

/-- **Counterexample to optimality of Konan's prime-`gcd` decomposition** at `(k, l) = (6, 6)`:
`konanGcdDecompLeft 6 6 = [2, 3]` and `konanGcdDecompRight 6 6 = [2, 3]` use `2 + 2 = 4` factors
`> 1`, whereas `ks = [6]`, `ls = [6]` is a valid compatible decomposition into factors `> 1`
using only `1 + 1 = 2 < 4` factors. -/
theorem konanGcdDecomp_not_optimal_six_six :
    konanGcdDecompLeft 6 6 = [2, 3] ∧ konanGcdDecompRight 6 6 = [2, 3] ∧
      IsCompatibleDecomp [6] [6] 6 6 ∧ (∀ x ∈ ([6] : List ℕ), 1 < x) ∧
      ([6] : List ℕ).length + ([6] : List ℕ).length <
        (konanGcdDecompLeft 6 6).length + (konanGcdDecompRight 6 6).length := by
  have hp6 : (6 : ℕ).primeFactorsList = [2, 3] :=
    primeFactorsList_eq_of_sorted (by decide) (by decide) (by decide)
  have hp36 : (36 : ℕ).primeFactorsList = [2, 2, 3, 3] :=
    primeFactorsList_eq_of_sorted (by decide) (by decide) (by decide)
  have hsh : konanSharedBlocks 6 6 = [2, 3] := by
    rw [konanSharedBlocks, show 6 * 6 = 36 from rfl, hp36, hp6]; decide
  have hun : konanUnsharedProd 6 6 = 1 := by
    rw [konanUnsharedProd, show 6 * 6 = 36 from rfl, hp36, hp6]; decide
  have hleft : konanGcdDecompLeft 6 6 = [2, 3] := by rw [konanGcdDecompLeft, hsh, hun]; decide
  refine ⟨hleft, hleft, by rw [isCompatibleDecomp_iff]; decide, by decide, ?_⟩
  rw [hleft, show konanGcdDecompRight 6 6 = [2, 3] from hleft]; decide

/-! ### Non-Vacuity Witness on Non-Coprime `(k, l) = (4, 6)` -/

private theorem one_le_count_two_of_mem_regularPartitions_two_three_two {μ : Partition 2}
    (hμ : μ ∈ regularPartitions 2 3 2) : 1 ≤ μ.parts.count 2 := by
  by_contra h0; have h2not : 2 ∉ μ.parts := fun hm ↦ h0 (Multiset.count_pos.mpr hm)
  have hall1 : ∀ a ∈ μ.parts, a = 1 := fun a ha ↦ by
    have := μ.parts_pos ha; have := le_of_mem_parts ha
    have : a ≠ 2 := fun h ↦ h2not (h ▸ ha); omega
  have hrep : μ.parts = Multiset.replicate μ.parts.card 1 :=
    Multiset.eq_replicate.mpr ⟨rfl, hall1⟩
  have hcard : μ.parts.card = 2 := by
    have := μ.parts_sum; rw [hrep, Multiset.sum_replicate, smul_eq_mul, mul_one] at this
    exact this
  have hcnt1 : μ.parts.count 1 = 2 := by rw [hrep, hcard, Multiset.count_replicate_self]
  have hlt := ((mem_regularPartitions_iff_count Nat.two_pos).mp hμ).2 1; omega
private theorem parts_eq_four_one_one (r : Partition 6)
    (hc1 : 2 ≤ r.parts.count 1) (hc4 : 1 ≤ r.parts.count 4) :
    r.parts = (4 ::ₘ 1 ::ₘ 1 ::ₘ 0 : Multiset ℕ) := by
  have hs1 := Multiset.cons_erase (Multiset.count_pos.mp hc4)
  have hc1_s1 : 2 ≤ (r.parts.erase 4).count 1 := by rwa [Multiset.count_erase_of_ne (by decide)]
  have h1a : 1 ∈ r.parts.erase 4 := Multiset.count_pos.mp (by omega)
  have hs2 := Multiset.cons_erase h1a
  have hc1_s2 : 1 ≤ ((r.parts.erase 4).erase 1).count 1 := by
    have := Multiset.count_erase_self 1 (r.parts.erase 4); omega
  have hs3 := Multiset.cons_erase (Multiset.count_pos.mp hc1_s2)
  have hsum : (((r.parts.erase 4).erase 1).erase 1).sum = 0 := by
    have := congrArg Multiset.sum hs1; have := congrArg Multiset.sum hs2
    have := congrArg Multiset.sum hs3; simp only [Multiset.sum_cons, r.parts_sum] at *; omega
  have hz : ((r.parts.erase 4).erase 1).erase 1 = 0 :=
    Multiset.eq_zero_iff_forall_notMem.mpr fun a ha ↦ by
      have := r.parts_pos (Multiset.erase_subset _ _
        (Multiset.erase_subset _ _ (Multiset.erase_subset _ _ ha)))
      have := Multiset.le_sum_of_mem ha; omega
  rw [← hs1, ← hs2, ← hs3, hz]
/-- Concrete evaluation of `littleGlaisherBijection` on non-coprime `(n, k, l) = (6, 4, 6)` with
compatible decomposition `ks = [2, 2]`, `ls = [2, 3]`: `[2, 1, 1, 1, 1]` maps to `[4, 1, 1]`. -/
theorem littleGlaisherBijection_six_four_six_witness :
    let p : Partition 6 := Partition.ofSums 6 ([2, 1, 1, 1, 1] : List ℕ) (by decide)
    let hp : p ∈ regularPartitions 6 4 6 := by
      rw [mem_regularPartitions, isRegularPartition_iff, Partition.ofSums_parts]; decide
    let hcomp : IsCompatibleDecomp [2, 2] [2, 3] 4 6 := by rw [isCompatibleDecomp_iff]; decide
    (littleGlaisherBijection 6 [2, 2] [2, 3] hcomp ⟨p, hp⟩).1 =
      Partition.ofSums 6 ([4, 1, 1] : List ℕ) (by decide) := by
  intro p hp hcomp; set ks : List ℕ := [2, 2]; set ls : List ℕ := [2, 3]
  set r := (littleGlaisherBijection 6 ks ls hcomp ⟨p, hp⟩).1; apply Partition.ext
  have hp_cnt : ∀ a, p.parts.count a = ([2, 1, 1, 1, 1] : List ℕ).count a := fun a ↦ by
    simp only [p, Partition.ofSums_parts]
    rw [Multiset.filter_eq_self.mpr (by decide), Multiset.coe_count]
  set F := psiBijection ks ls hcomp ⟨6, ⟨p, hp⟩⟩
  let u0 : Fin ks.length := ⟨0, by decide⟩; let u1 : Fin ks.length := ⟨1, by decide⟩
  let v0 : Fin ls.length := ⟨0, by decide⟩; let v1 : Fin ls.length := ⟨1, by decide⟩
  have hu0 : ks.get u0 = 2 := rfl; have hu1 : ks.get u1 = 2 := rfl
  have hv0 : ls.get v0 = 2 := rfl; have hv1 : ls.get v1 = 3 := rfl
  have hK0 : prefixProd ks.get u0 = 1 := by decide
  have hK1 : prefixProd ks.get u1 = 2 := by decide
  have hL0 : prefixProd ls.get v0 = 1 := by decide
  have hL1 : prefixProd ls.get v1 = 2 := by decide
  have hsum2 : ∀ g : Fin ks.length → ℕ, ∑ u, g u = g u0 + g u1 := Fin.sum_univ_two
  have hsig : ∀ a, r.parts.count a =
      (littleGlaisherSigmaBijection ks ls hcomp ⟨6, ⟨p, hp⟩⟩).2.1.parts.count a :=
    fun a ↦ congrArg (fun x ↦ x.2.1.parts.count a)
      (sigma_littleGlaisherBijection 6 ks ls hcomp ⟨p, hp⟩)
  let G := fun (v : Fin ls.length) (u : Fin ks.length) ↦
    (⟨(F u v).1, cellBijection (F u v).1 (hcomp.get_pos_left u) (hcomp.get_pos_right v)
      (hcomp.get_compat u v) (F u v).2⟩ :
      Σ w : ℕ, {s : Partition w // s ∈ regularPartitions w (ls.get v) (ks.get u)})
  have hc1 : 2 ≤ r.parts.count 1 := by
    have heq : r.parts.count 1 = ((psiBijection ls ks hcomp.symm).symm G).2.1.parts.count
        (1 * prefixProd ls.get v0) := by
      rw [hL0, mul_one, hsig, littleGlaisherSigmaBijection_apply]
    rw [heq, count_psiBijection_symm_mul_prefixProd ls ks hcomp.symm G v0
      Nat.one_pos (by decide), hsum2, hK0, hK1]
    have hG01 : (G v0 u1).2.1.parts.count 1 = 1 := by
      change (cellBijection _ _ _ _ (F u1 v0).2).1.parts.count 1 = 1
      rw [cellBijection_of_eq _ _ _ _ (hu1.trans hv0.symm), sameBaseBijection_apply_val,
        count_psiBijection_of_not_dvd ks ls hcomp ⟨6, ⟨p, hp⟩⟩ u1 v0 (by decide),
        hK1, hL0, hv0, hp_cnt]; decide
    omega
  have hc4 : 1 ≤ r.parts.count 4 := by
    have hp01 : (F u0 v1).2.1.parts = (TauCeti.Nat.Partition.ones 2).parts :=
      parts_eq_of_count_succ fun k ↦ by
        rw [TauCeti.Nat.Partition.ones_parts, Multiset.count_replicate]
        rcases eq_or_ne k 0 with rfl | hk0
        · rw [count_psiBijection_of_not_dvd ks ls hcomp ⟨6, ⟨p, hp⟩⟩ u0 v1 (by decide),
            hK0, hL1, hv1, hp_cnt]; decide
        · rw [ite_eq_right_iff.mpr fun h ↦ by omega]; by_cases hk2 : 2 ∣ k + 1
          · exact ((mem_regularPartitions_iff_count (by decide)).mp (F u0 v1).2.2).1 _ hk2
          · rw [count_psiBijection_of_not_dvd ks ls hcomp ⟨6, ⟨p, hp⟩⟩ u0 v1
              (by rwa [hu0]), hK0, hL1, hv1, mul_one, hp_cnt,
              List.count_eq_zero.mpr (by intro h; simp at h; omega)]
    have hw2 : (G v1 u0).1 = 2 := by
      change (F u0 v1).1 = 2
      rw [← (F u0 v1).2.1.parts_sum, hp01, (TauCeti.Nat.Partition.ones 2).parts_sum]
    have hG10 : 1 ≤ (G v1 u0).2.1.parts.count 2 := by
      rcases hGu : G v1 u0 with ⟨w, s, hs⟩; rw [hGu] at hw2; dsimp only at hw2 ⊢; subst hw2
      rw [hv1, hu0] at hs; exact one_le_count_two_of_mem_regularPartitions_two_three_two hs
    have heq : r.parts.count 4 = ((psiBijection ls ks hcomp.symm).symm G).2.1.parts.count
        (2 * prefixProd ls.get v1) := by
      rw [hL1, show 2 * 2 = 4 from rfl, hsig, littleGlaisherSigmaBijection_apply]
    rw [heq, count_psiBijection_symm_mul_prefixProd ls ks hcomp.symm G v1
      Nat.two_pos (by decide), hsum2, hK0, hK1]; omega
  rw [parts_eq_four_one_one r hc1 hc4, Partition.ofSums_parts,
    Multiset.filter_eq_self.mpr (by decide)]; rfl

end Papers.arxiv_2207_12366
