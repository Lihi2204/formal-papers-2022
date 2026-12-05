module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nathan Fox, "Connecting Slow Solutions to
Nested Recurrences with Linear Recurrent Sequences", arXiv:2203.09340 (v1),
https://arxiv.org/abs/2203.09340. Original paper copyright (c) 2022 Nathan Fox, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5
of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2203_09340.LeafCounting

import Mathlib.Algebra.BigOperators.Intervals

/-!
# Conversion Algorithms Between Generalized Zeckendorf Representations and Numbers

Lean 4 formalization of Appendix B (`\section{Algorithms}`, `TreeStuff.tex`, lines
1626–1752) of Nathan Fox, *Connecting Slow Solutions to Nested Recurrences with Linear Recurrent
Sequences* (`arXiv:2203.09340v1`), under standard Lean axioms.

## Main declarations

* `zeckToNumStep`, `zeckToNum`, `zeckToNum_eq_zeckValueFormula`,
  `zeckToNum_digits_eq_aZeckRank_add_one`, `zeckToNum_aZeckRep`: quadratic conversion from
  `a`-Zeckendorf representations to positive integers.
* `zeckToNumFastStep`, `zeckToNumFast`, `zeckToNumFast_eq_zeckToNum_of_msd_ne_zero`,
  `zeckToNumFast_eq_zeckToNum`, `zeckToNumFast_digits_eq_aZeckRank_add_one`,
  `zeckToNumFast_aZeckRep`: linear-time conversion from `a`-Zeckendorf representations to positive
  integers.
* `zeckTopIndex`, `zeckTopIndex_spec`, `zeckTopIndex_eq_iff`, `existsUnique_zeck_interval`,
  `numToZeckUnbranched`, `erratum_algNz_counterexample`, `numToZeckStep`, `numToZeck`,
  `numToZeck_zeckValueFormula`, `numToZeck_eq_digits_aZeckRep`: top-digit index search,
  `j = -1` discrepancy witness, and greedy conversion from positive integers to `a`-Zeckendorf
  representations.
* `numToZeckFastStep`, `numToZeckFast`, `numToZeckFast_eq_numToZeck`,
  `numToZeckFast_eq_digits_aZeckRep`, `zeckToNum_numToZeck`, `numToZeck_zeckToNum`,
  `zeckToNumFast_numToZeckFast`, `numToZeckFast_zeckToNumFast`: linear-time conversion from
  positive integers to `a`-Zeckendorf representations and mutual-inverse
  theorems.

## Source correspondence

* Appendix B (, `TreeStuff.tex`, lines 1631–1665): `zeckToNumStep`, `zeckToNum`,
  `zeckToNum_eq_zeckValueFormula`, `zeckToNum_digits_eq_aZeckRank_add_one`, `zeckToNum_aZeckRep`.
* Appendix B (, `TreeStuff.tex`, lines 1667–1692): `zeckToNumFastStep`,
  `zeckToNumFast`, `zeckToNumFast_eq_zeckToNum_of_msd_ne_zero`, `zeckToNumFast_eq_zeckToNum`,
  `zeckToNumFast_digits_eq_aZeckRank_add_one`, `zeckToNumFast_aZeckRep`.
* Appendix B (, `TreeStuff.tex`, lines 1694–1722): `zeckTopIndex`,
  `zeckTopIndex_spec`, `zeckTopIndex_eq_iff`, `existsUnique_zeck_interval`, `numToZeckStep`,
  `numToZeck`, `numToZeck_zeckValueFormula`, `numToZeck_eq_digits_aZeckRep`.
* Appendix B (, `TreeStuff.tex`, lines 1723–1752): `numToZeckFastStep`,
  `numToZeckFast`, `numToZeckFast_eq_numToZeck`, `numToZeckFast_eq_digits_aZeckRep`,
  `zeckToNumFast_numToZeckFast`, `numToZeckFast_zeckToNumFast`.

## Formalization Notes

*  (`TreeStuff.tex`, lines 1707 and 1710, `arXiv:2203.09340v1`): on the first loop
  iteration (`t = M`), `j = -1`, so lines 1707 and 1710 write `L(-1, M)` where `L(j, t)` is only
  defined for `0 ≤ t ≤ j` (, line 764), whereas  (lines 1653–1657)
  and  (`left <- a_M`, line 1733) use `a_M` when `j = -1` and `L(j, t)` when
  `j ≥ 0` (alongside a minor lowercase typo `n` for `N` on lines 1707 and 1738). Witnessed in
  `erratum_algNz_counterexample` and repaired in `numToZeckStep` / `numToZeck`.
-/

public section

namespace Papers.arxiv_2203_09340

section CountdownHelpers

private theorem foldl_reverse_range_succ {α : Type*} (f : α → ℕ → α) (s : α) (t : ℕ) :
    ((List.range (t + 1)).reverse).foldl f s = ((List.range t).reverse).foldl f (f s t) := by
  rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.foldl_cons]

private theorem add_one_le_seq_nat' (a : LinearRecSpec) (n : ℕ) : n + 1 ≤ a.seq n := by
  induction n with
  | zero => rw [Nat.cast_zero, a.seq_le_zero le_rfl]
  | succ n ih => have : a.seq (n : ℕ) < a.seq (n + 1 : ℕ) := a.seq_strictMono_nat (by omega); omega

private theorem drop_sub_succ_eq_msdDigit_cons' {d : List ℕ} {t : ℕ} (ht : t < d.length) :
    d.drop (d.length - (t + 1)) = msdDigit d t :: d.drop (d.length - t) := by
  have hlt : d.length - (t + 1) < d.length := by omega
  rw [List.drop_eq_getElem_cons hlt, msdDigit_of_lt ht]
  have aux : ∀ k (hk : k < d.length), k = d.length - 1 - t → d[k]'hk = d[d.length - 1 - t] := by
    rintro _ _ rfl; rfl
  rw [aux _ hlt (by omega), show d.length - (t + 1) + 1 = d.length - t by omega]

private def zeckTailContribution (a : LinearRecSpec) (d : List ℕ) (K : ℕ) : ℕ :=
  (∑ i ∈ (Finset.range K).filter (fun i ↦ msdDigit d i ≠ 0),
      (msdDigit d i - 1) * finiteSubtreeLeafCount a i i) +
    ∑ p ∈ (successiveNonzeroPairs d).filter (fun p ↦ p.1 < K), finiteSubtreeLeafCount a p.2 p.1

private theorem zeckTailContribution_zero (a : LinearRecSpec) (d : List ℕ) :
    zeckTailContribution a d 0 = 0 := by simp [zeckTailContribution]

private theorem filter_range_succ_of_eq_zero {d : List ℕ} {t : ℕ} (hz : msdDigit d t = 0) :
    (Finset.range (t + 1)).filter (fun i ↦ msdDigit d i ≠ 0) =
      (Finset.range t).filter (fun i ↦ msdDigit d i ≠ 0) := by
  ext i; simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun ⟨hi, h⟩ ↦ ⟨(Nat.lt_succ_iff_lt_or_eq.mp hi).elim id fun he ↦ absurd (he ▸ hz) h, h⟩,
    fun ⟨hi, h⟩ ↦ ⟨Nat.lt_succ_of_lt hi, h⟩⟩

private theorem filter_range_succ_of_ne_zero' {d : List ℕ} {t : ℕ} (hnz : msdDigit d t ≠ 0) :
    (Finset.range (t + 1)).filter (fun i ↦ msdDigit d i ≠ 0) =
      insert t ((Finset.range t).filter (fun i ↦ msdDigit d i ≠ 0)) := by
  ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
  exact ⟨fun ⟨hi, h⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp hi).elim (fun hlt ↦ Or.inr ⟨hlt, h⟩) Or.inl,
    fun h ↦ h.elim (fun hit ↦ ⟨hit ▸ Nat.lt_succ_self t, hit ▸ hnz⟩)
      fun ⟨hlt, h'⟩ ↦ ⟨Nat.lt_succ_of_lt hlt, h'⟩⟩

private theorem filter_pairs_lt_succ_of_eq_zero {d : List ℕ} {t : ℕ} (hz : msdDigit d t = 0) :
    (successiveNonzeroPairs d).filter (fun p ↦ p.1 < t + 1) =
      (successiveNonzeroPairs d).filter (fun p ↦ p.1 < t) := by
  ext p; simp only [Finset.mem_filter, mem_successiveNonzeroPairs]
  exact and_congr_right fun hp ↦
    ⟨fun hlt ↦ (Nat.lt_succ_iff_lt_or_eq.mp hlt).elim id fun he ↦ absurd (he ▸ hz) hp.2.1,
      Nat.lt_succ_of_lt⟩

private theorem filter_pairs_lt_succ_of_ne_zero' {d : List ℕ} {t idx : ℕ}
    (htidx : t < idx) (ht_nz : msdDigit d t ≠ 0) (hidx_nz : msdDigit d idx ≠ 0)
    (hzero : ∀ q, t < q → q < idx → msdDigit d q = 0) :
    (successiveNonzeroPairs d).filter (fun p ↦ p.1 < t + 1) =
      insert (t, idx) ((successiveNonzeroPairs d).filter (fun p ↦ p.1 < t)) := by
  ext ⟨x, y⟩
  simp only [Finset.mem_filter, mem_successiveNonzeroPairs, Finset.mem_insert, Prod.mk.injEq]
  refine ⟨fun ⟨hp, hx⟩ ↦ ?_, by rintro (⟨rfl, rfl⟩ | ⟨hp, hlt⟩); exacts
    [⟨⟨htidx, ht_nz, hidx_nz, hzero⟩, Nat.lt_succ_self _⟩, ⟨hp, Nat.lt_succ_of_lt hlt⟩]⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hlt | rfl
  · exact Or.inr ⟨hp, hlt⟩
  · refine Or.inl ⟨rfl, ?_⟩; rcases lt_trichotomy y idx with hy | rfl | hy
    · exact absurd (hzero y hp.1 hy) hp.2.2.1
    · rfl
    · exact absurd (hp.2.2.2 idx htidx hy) hidx_nz

private theorem zeckTailContribution_succ_of_eq_zero (a : LinearRecSpec) {d : List ℕ} {t : ℕ}
    (hz : msdDigit d t = 0) :
    zeckTailContribution a d (t + 1) = zeckTailContribution a d t := by
  rw [zeckTailContribution, zeckTailContribution,
    filter_range_succ_of_eq_zero hz, filter_pairs_lt_succ_of_eq_zero hz]

private theorem zeckTailContribution_succ_of_ne_zero (a : LinearRecSpec) {d : List ℕ} {t idx : ℕ}
    (htidx : t < idx) (ht_nz : msdDigit d t ≠ 0) (hidx_nz : msdDigit d idx ≠ 0)
    (hzero : ∀ q, t < q → q < idx → msdDigit d q = 0) :
    zeckTailContribution a d (t + 1) =
      finiteSubtreeLeafCount a idx t + (msdDigit d t - 1) * finiteSubtreeLeafCount a t t +
        zeckTailContribution a d t := by
  rw [zeckTailContribution, zeckTailContribution,
    filter_range_succ_of_ne_zero' ht_nz, Finset.sum_insert (by simp),
    filter_pairs_lt_succ_of_ne_zero' htidx ht_nz hidx_nz hzero, Finset.sum_insert (by simp)]
  dsimp only; omega

private theorem zeckValueFormula_eq_add_zeckTailContribution (a : LinearRecSpec) {d : List ℕ}
    (hd : d ≠ []) (hmsd : msdDigit d (d.length - 1) ≠ 0) :
    zeckValueFormula a d = a.seq (d.length - 1 : ℕ) +
      (msdDigit d (d.length - 1) - 1) * finiteSubtreeLeafCount a (d.length - 1) (d.length - 1) +
      zeckTailContribution a d (d.length - 1) := by
  set M := d.length - 1
  have hlen : d.length = M + 1 := by have := List.length_pos_of_ne_nil hd; omega
  have hpairs : (successiveNonzeroPairs d).filter (fun p ↦ p.1 < M) = successiveNonzeroPairs d := by
    ext p; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro hp
    obtain ⟨_, _, hp2_nz, _⟩ := mem_successiveNonzeroPairs.mp hp
    have : p.2 < M + 1 := by
      by_contra hge; exact hp2_nz (msdDigit_of_length_le (by rw [hlen]; omega))
    omega
  rw [zeckValueFormula_def, hlen, Nat.add_sub_cancel, filter_range_succ_of_ne_zero' hmsd,
    Finset.sum_insert (by simp), zeckTailContribution, hpairs]
  omega

private theorem bigLambda_one_mul_seq_le_seq_succ (a : LinearRecSpec) (t : ℕ) :
    a.bigLambda 1 * a.seq t ≤ a.seq (t + 1 : ℕ) := by
  have hb1 : a.bigLambda 1 = a.coeff 1 := by
    rw [a.bigLambda_def, Finset.Icc_self, Finset.sum_singleton]
  rw [hb1, a.seq_nat_rec (Nat.succ_pos t)]
  have hmem : 1 ∈ Finset.Icc 1 a.order := Finset.mem_Icc.mpr ⟨le_rfl, a.order_pos⟩
  have h1 : a.coeff 1 * a.seq (((t + 1 : ℕ) : ℤ) - (1 : ℕ)) ≤
      ∑ i ∈ Finset.Icc 1 a.order, a.coeff i * a.seq (((t + 1 : ℕ) : ℤ) - i) :=
    Finset.single_le_sum (f := fun i ↦ a.coeff i * a.seq (((t + 1 : ℕ) : ℤ) - i))
      (fun _ _ ↦ Nat.zero_le _) hmem
  rwa [show ((t + 1 : ℕ) : ℤ) - (1 : ℕ) = (t : ℤ) by omega] at h1

private theorem fastInitLeft_eq_finiteSubtreeLeafCount (a : LinearRecSpec) {t : ℕ} (ht : 1 ≤ t) :
    (a.seq (t + 1 : ℕ) - a.bigLambda 1 * a.seq t +
        (a.bigLambda 1 - 1) * a.seq ((t : ℤ) - 1)) /
      (a.totalLambda - 1) = finiteSubtreeLeafCount a t (t - 1) := by
  rw [finiteSubtreeLeafCount_eq_subtreeCountFormula a (Nat.sub_le t 1), subtreeCountFormula_def]
  have hb1 : a.bigLambda 1 = a.coeff 1 := by
    rw [a.bigLambda_def, Finset.Icc_self, Finset.sum_singleton]
  rw [show t - (t - 1) = 1 by omega, show (t : ℤ) - 1 = ((t - 1 : ℕ) : ℤ) by omega,
    Finset.Icc_self, Finset.sum_singleton, Nat.add_sub_cancel, ← hb1, Nat.sub_mul, one_mul]
  have := bigLambda_one_mul_seq_le_seq_succ a t
  have := Nat.le_mul_of_pos_left (a.seq (t - 1 : ℕ)) a.one_le_bigLambda_one
  congr 1; omega

private theorem fastStepLeft_eq_finiteSubtreeLeafCount (a : LinearRecSpec) {idx t : ℕ}
    (ht : 1 ≤ t) (htidx : t ≤ idx) :
    finiteSubtreeLeafCount a idx t -
      (a.bigLambda (idx - t + 1) - 1) * ((a.seq t - a.seq ((t : ℤ) - 1)) / (a.totalLambda - 1)) =
      finiteSubtreeLeafCount a idx (t - 1) := by
  have hrec := finiteSubtreeLeafCount_rec a (by omega : t - 1 < idx)
  rw [show t - 1 + 1 = t by omega, show idx - (t - 1) = idx - t + 1 by omega,
    show (((t - 1 : ℕ) : ℤ)) = (t : ℤ) - 1 by omega] at hrec
  exact hrec.symm

end CountdownHelpers

section ZeckToNum

/-- Single loop step at index `t` of the quadratic digit-to-number conversion algorithm on
accumulator state `(N, j)` (`j = none` representing `-1`) for top digit index `M`. -/
def zeckToNumStep (a : LinearRecSpec) (d : List ℕ) (M : ℕ)
    (st : ℕ × Option ℕ) (t : ℕ) : ℕ × Option ℕ :=
  if msdDigit d t ≠ 0 then
    let N₁ := match st.2 with
      | none => st.1 + a.seq M
      | some idx => st.1 + finiteSubtreeLeafCount a idx t
    (N₁ + (msdDigit d t - 1) * finiteSubtreeLeafCount a t t, some t)
  else st
/-- Definitional characterization of `zeckToNumStep`. -/
theorem zeckToNumStep_def (a : LinearRecSpec) (d : List ℕ) (M : ℕ)
    (st : ℕ × Option ℕ) (t : ℕ) :
    zeckToNumStep a d M st t =
      if msdDigit d t ≠ 0 then
        let N₁ := match st.2 with
          | none => st.1 + a.seq M
          | some idx => st.1 + finiteSubtreeLeafCount a idx t
        (N₁ + (msdDigit d t - 1) * finiteSubtreeLeafCount a t t, some t)
      else st := by rfl

/-- Quadratic-time conversion of an MSD-first digit sequence `d = [d_M, ..., d_0]` to its integer
value by accumulating `L(j, t)` and `(d_t - 1) L(t, t)` from `t = M` down to `0` (`0` on `[]`). -/
def zeckToNum (a : LinearRecSpec) (d : List ℕ) : ℕ :=
  if d = [] then 0
  else (((List.range d.length).reverse).foldl (zeckToNumStep a d (d.length - 1)) (0, none)).1
/-- Definitional characterization of `zeckToNum`. -/
theorem zeckToNum_def (a : LinearRecSpec) (d : List ℕ) :
    zeckToNum a d = if d = [] then 0
      else (((List.range d.length).reverse).foldl
        (zeckToNumStep a d (d.length - 1)) (0, none)).1 := by rfl
/-- `zeckToNum` maps the empty list to `0`. -/
@[simp] theorem zeckToNum_nil (a : LinearRecSpec) : zeckToNum a [] = 0 := by rfl

private theorem foldl_zeckToNumStep_eq (a : LinearRecSpec) (d : List ℕ) (M : ℕ) :
    ∀ (K N idx : ℕ), K ≤ idx → idx < d.length → msdDigit d idx ≠ 0 →
      (∀ q, K ≤ q → q < idx → msdDigit d q = 0) →
      (((List.range K).reverse).foldl (zeckToNumStep a d M) (N, some idx)).1 =
        N + zeckTailContribution a d K
  | 0, N, _, _, _, _, _ => by simp [zeckTailContribution_zero]
  | t + 1, N, idx, htidx, hidxd, hidx_nz, hzero => by
    rw [foldl_reverse_range_succ, zeckToNumStep_def]
    dsimp only; split_ifs with hnz
    · rw [foldl_zeckToNumStep_eq a d M t _ t le_rfl (by omega) hnz (fun _ h1 h2 ↦ by omega),
        zeckTailContribution_succ_of_ne_zero a htidx hnz hidx_nz (fun q h1 h2 ↦ hzero q h1 h2)]
      simp only [Nat.add_assoc]
    · have hz : msdDigit d t = 0 := not_ne_iff.mp hnz
      have hzero' : ∀ q, t ≤ q → q < idx → msdDigit d q = 0 := fun q hqt hqidx ↦
        (eq_or_lt_of_le hqt).elim (fun h ↦ h ▸ hz) fun hgt ↦ hzero q hgt hqidx
      rw [foldl_zeckToNumStep_eq a d M t N idx (Nat.le_of_succ_le htidx) hidxd hidx_nz hzero',
        zeckTailContribution_succ_of_eq_zero a hz]

/-- On any nonempty digit sequence `d` with nonzero most-significant digit, `zeckToNum a d` equals
`zeckValueFormula a d`. -/
theorem zeckToNum_eq_zeckValueFormula (a : LinearRecSpec) {d : List ℕ} (hd : d ≠ [])
    (hmsd : msdDigit d (d.length - 1) ≠ 0) :
    zeckToNum a d = zeckValueFormula a d := by
  have hval := zeckValueFormula_eq_add_zeckTailContribution a hd hmsd
  set M := d.length - 1
  have hlen : d.length = M + 1 := by have := List.length_pos_of_ne_nil hd; omega
  rw [zeckToNum_def, ite_eq_right hd, hlen, Nat.add_sub_cancel, foldl_reverse_range_succ,
    zeckToNumStep_def, ite_eq_left hmsd]
  dsimp only
  rw [zero_add, foldl_zeckToNumStep_eq a d M M _ M le_rfl (by omega) hmsd
    (fun _ h1 h2 ↦ by omega), hval]

/-- Every `a`-valid word `w` satisfies `zeckToNum a w.digits = zeckValueFormula a w.digits`. -/
theorem zeckToNum_digits_eq_zeckValueFormula (a : LinearRecSpec) (w : AZeckWord a) :
    zeckToNum a w.digits = zeckValueFormula a w.digits := by
  apply zeckToNum_eq_zeckValueFormula a w.isAZeck.ne_nil
  rw [msdDigit_length_sub_one w.isAZeck.length_pos]; exact w.isAZeck.head_ne_zero

/-- Every `a`-valid word `w` satisfies `zeckToNum a w.digits = aZeckRank a w + 1`. -/
theorem zeckToNum_digits_eq_aZeckRank_add_one (a : LinearRecSpec) (w : AZeckWord a) :
    zeckToNum a w.digits = aZeckRank a w + 1 := by
  rw [zeckToNum_digits_eq_zeckValueFormula, ← aZeckRank_add_one_eq_zeckValueFormula]

/-- Converting `aZeckRep a N` (`1 ≤ N`) via `zeckToNum` recovers `N`. -/
theorem zeckToNum_aZeckRep (a : LinearRecSpec) {N : ℕ} (hN : 1 ≤ N) :
    zeckToNum a (aZeckRep a N).digits = N := by
  rw [zeckToNum_digits_eq_aZeckRank_add_one, aZeckRank_aZeckRep, Nat.sub_add_cancel hN]

end ZeckToNum

section ZeckToNumFast

/-- Single loop step at index `t` of the linear-time digit-to-number conversion algorithm on
state `(N, left, j)` (`j = none` representing `-1`) with fallback top index `M`. -/
def zeckToNumFastStep (a : LinearRecSpec) (d : List ℕ) (M : ℕ)
    (st : ℕ × ℕ × Option ℕ) (t : ℕ) : ℕ × ℕ × Option ℕ :=
  let (N, left, j) := st
  if msdDigit d t ≠ 0 then
    (N + left + (msdDigit d t - 1) * ((a.seq (t + 1 : ℕ) - a.seq t) / (a.totalLambda - 1)),
      (a.seq (t + 1 : ℕ) - a.bigLambda 1 * a.seq t +
          (a.bigLambda 1 - 1) * a.seq ((t : ℤ) - 1)) / (a.totalLambda - 1),
      some t)
  else
    (N, left - (a.bigLambda (j.getD M - t + 1) - 1) *
      ((a.seq t - a.seq ((t : ℤ) - 1)) / (a.totalLambda - 1)), j)
/-- Definitional characterization of `zeckToNumFastStep`. -/
theorem zeckToNumFastStep_def (a : LinearRecSpec) (d : List ℕ) (M : ℕ)
    (st : ℕ × ℕ × Option ℕ) (t : ℕ) :
    zeckToNumFastStep a d M st t =
      let (N, left, j) := st
      if msdDigit d t ≠ 0 then
        (N + left + (msdDigit d t - 1) * ((a.seq (t + 1 : ℕ) - a.seq t) / (a.totalLambda - 1)),
          (a.seq (t + 1 : ℕ) - a.bigLambda 1 * a.seq t +
              (a.bigLambda 1 - 1) * a.seq ((t : ℤ) - 1)) / (a.totalLambda - 1),
          some t)
      else
        (N, left - (a.bigLambda (j.getD M - t + 1) - 1) *
          ((a.seq t - a.seq ((t : ℤ) - 1)) / (a.totalLambda - 1)), j) := by rfl

/-- Linear-time conversion of an MSD-first digit sequence `d = [d_M, ..., d_0]` to its integer
value by updating the left-subtree leaf count `left` in constant arithmetic steps from `t = M`
down to `0` (`0` on `[]`). -/
def zeckToNumFast (a : LinearRecSpec) (d : List ℕ) : ℕ :=
  if d = [] then 0
  else
    let M := d.length - 1
    (((List.range d.length).reverse).foldl (zeckToNumFastStep a d M) (0, a.seq M, none)).1
/-- Definitional characterization of `zeckToNumFast`. -/
theorem zeckToNumFast_def (a : LinearRecSpec) (d : List ℕ) :
    zeckToNumFast a d = if d = [] then 0 else
      let M := d.length - 1
      (((List.range d.length).reverse).foldl (zeckToNumFastStep a d M) (0, a.seq M, none)).1 := by
  rfl
/-- `zeckToNumFast` maps the empty list to `0`. -/
@[simp] theorem zeckToNumFast_nil (a : LinearRecSpec) : zeckToNumFast a [] = 0 := by rfl

private theorem foldl_zeckToNumFastStep_eq (a : LinearRecSpec) (d : List ℕ) (M : ℕ) :
    ∀ (K N left idx : ℕ), K ≤ idx →
      (1 ≤ K → left = finiteSubtreeLeafCount a idx (K - 1)) →
      (((List.range K).reverse).foldl (zeckToNumFastStep a d M) (N, left, some idx)).1 =
        (((List.range K).reverse).foldl (zeckToNumStep a d M) (N, some idx)).1
  | 0, _, _, _, _, _ => rfl
  | t + 1, N, left, idx, htidx, hleft => by
    have hleft_eq : left = finiteSubtreeLeafCount a idx t := by simpa using hleft (Nat.succ_pos t)
    rw [foldl_reverse_range_succ, foldl_reverse_range_succ, zeckToNumFastStep_def,
      zeckToNumStep_def]
    dsimp only; split_ifs with hnz
    · rw [hleft_eq, ← finiteSubtreeLeafCount_self]
      exact foldl_zeckToNumFastStep_eq a d M t _ _ t le_rfl fun ht ↦
        fastInitLeft_eq_finiteSubtreeLeafCount a ht
    · simp only [Option.getD_some]
      refine foldl_zeckToNumFastStep_eq a d M t N _ idx (Nat.le_of_succ_le htidx) fun ht ↦ ?_
      rw [hleft_eq]; exact fastStepLeft_eq_finiteSubtreeLeafCount a ht (Nat.le_of_succ_le htidx)

/-- On any nonempty digit sequence `d` with nonzero most-significant digit, `zeckToNumFast a d`
agrees with `zeckToNum a d`. -/
theorem zeckToNumFast_eq_zeckToNum_of_msd_ne_zero (a : LinearRecSpec) {d : List ℕ} (hd : d ≠ [])
    (hmsd : msdDigit d (d.length - 1) ≠ 0) :
    zeckToNumFast a d = zeckToNum a d := by
  set M := d.length - 1
  have hlen : d.length = M + 1 := by have := List.length_pos_of_ne_nil hd; omega
  rw [zeckToNumFast_def, zeckToNum_def, ite_eq_right hd, ite_eq_right hd]
  dsimp only
  rw [hlen, Nat.add_sub_cancel, foldl_reverse_range_succ, foldl_reverse_range_succ,
    zeckToNumFastStep_def, zeckToNumStep_def]
  dsimp only
  rw [ite_eq_left hmsd, ite_eq_left hmsd, zero_add, ← finiteSubtreeLeafCount_self]
  exact foldl_zeckToNumFastStep_eq a d M M _ _ M le_rfl fun ht ↦
    fastInitLeft_eq_finiteSubtreeLeafCount a ht

/-- For every `a`-valid word `w`, `zeckToNumFast a w.digits = zeckToNum a w.digits`. -/
theorem zeckToNumFast_eq_zeckToNum (a : LinearRecSpec) (w : AZeckWord a) :
    zeckToNumFast a w.digits = zeckToNum a w.digits := by
  apply zeckToNumFast_eq_zeckToNum_of_msd_ne_zero a w.isAZeck.ne_nil
  rw [msdDigit_length_sub_one w.isAZeck.length_pos]; exact w.isAZeck.head_ne_zero

/-- Every `a`-valid word `w` satisfies `zeckToNumFast a w.digits = aZeckRank a w + 1`. -/
theorem zeckToNumFast_digits_eq_aZeckRank_add_one (a : LinearRecSpec) (w : AZeckWord a) :
    zeckToNumFast a w.digits = aZeckRank a w + 1 := by
  rw [zeckToNumFast_eq_zeckToNum, zeckToNum_digits_eq_aZeckRank_add_one]

/-- Converting `aZeckRep a N` (`1 ≤ N`) via `zeckToNumFast` recovers `N`. -/
theorem zeckToNumFast_aZeckRep (a : LinearRecSpec) {N : ℕ} (hN : 1 ≤ N) :
    zeckToNumFast a (aZeckRep a N).digits = N := by
  rw [zeckToNumFast_eq_zeckToNum, zeckToNum_aZeckRep a hN]

end ZeckToNumFast

section NumToZeck

/-- For `N ≥ 1`, the unique top digit index `M : ℕ` satisfying `a_M ≤ N < a_{M+1}` (`0` at
`N = 0`). -/
def zeckTopIndex (a : LinearRecSpec) (N : ℕ) : ℕ :=
  let s := (Finset.range N).filter (fun M : ℕ ↦ a.seq M ≤ N)
  if h : s.Nonempty then s.max' h else 0
/-- Definitional characterization of `zeckTopIndex`. -/
theorem zeckTopIndex_def (a : LinearRecSpec) (N : ℕ) :
    zeckTopIndex a N =
      let s := (Finset.range N).filter (fun M : ℕ ↦ a.seq M ≤ N)
      if h : s.Nonempty then s.max' h else 0 := by rfl
/-- At `N = 0`, `zeckTopIndex a 0 = 0`. -/
@[simp] theorem zeckTopIndex_zero (a : LinearRecSpec) : zeckTopIndex a 0 = 0 := by
  rw [zeckTopIndex_def]; simp

/-- For every `N ≥ 1`, `M = zeckTopIndex a N` satisfies `a_M ≤ N < a_{M+1}`. -/
theorem zeckTopIndex_spec (a : LinearRecSpec) {N : ℕ} (hN : 1 ≤ N) :
    a.seq (zeckTopIndex a N) ≤ N ∧ N < a.seq (zeckTopIndex a N + 1 : ℕ) := by
  let s := (Finset.range N).filter (fun M : ℕ ↦ a.seq M ≤ N)
  have h0 : 0 ∈ s := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr hN, by rw [Nat.cast_zero, a.seq_le_zero le_rfl]; exact hN⟩
  have hs : s.Nonempty := ⟨0, h0⟩
  have hM_eq : zeckTopIndex a N = s.max' hs := by simp [zeckTopIndex_def, s, hs]
  rw [hM_eq]
  refine ⟨(Finset.mem_filter.mp (Finset.max'_mem s hs)).2, ?_⟩
  by_contra hge
  have hle : a.seq (s.max' hs + 1 : ℕ) ≤ N := Nat.le_of_not_lt hge
  have hltN : s.max' hs + 1 < N := by
    have := add_one_le_seq_nat' a (s.max' hs + 1); omega
  have hin : s.max' hs + 1 ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hltN, hle⟩
  have := Finset.le_max' s _ hin
  omega

/-- Uniqueness characterization of `zeckTopIndex a N` for `1 ≤ N`. -/
theorem zeckTopIndex_eq_iff (a : LinearRecSpec) {N : ℕ} (hN : 1 ≤ N) (M : ℕ) :
    zeckTopIndex a N = M ↔ a.seq M ≤ N ∧ N < a.seq (M + 1 : ℕ) := by
  refine ⟨fun h ↦ h ▸ zeckTopIndex_spec a hN, fun ⟨hle, hlt⟩ ↦ ?_⟩
  obtain ⟨hle', hlt'⟩ := zeckTopIndex_spec a hN
  rcases lt_trichotomy (zeckTopIndex a N) M with h1 | h1 | h1
  · have := a.seq_strictMono_nat.monotone (by omega : zeckTopIndex a N + 1 ≤ M); omega
  · exact h1
  · have := a.seq_strictMono_nat.monotone (by omega : M + 1 ≤ zeckTopIndex a N); omega

/-- For every `N ≥ 1`, there exists a unique `M : ℕ` with `a_M ≤ N < a_{M+1}`. -/
theorem existsUnique_zeck_interval (a : LinearRecSpec) {N : ℕ} (hN : 1 ≤ N) :
    ∃! M : ℕ, a.seq M ≤ N ∧ N < a.seq (M + 1 : ℕ) :=
  ⟨zeckTopIndex a N, zeckTopIndex_spec a hN, fun M hM ↦ ((zeckTopIndex_eq_iff a hN M).mpr hM).symm⟩

/-- For every `a`-valid word `w`, `zeckTopIndex a (zeckValueFormula a w.digits)` equals
`w.digits.length - 1`. -/
theorem zeckTopIndex_zeckValueFormula (a : LinearRecSpec) (w : AZeckWord a) :
    zeckTopIndex a (zeckValueFormula a w.digits) = w.digits.length - 1 := by
  rw [← aZeckRank_add_one_eq_zeckValueFormula]
  set M := w.digits.length - 1
  have hlen : w.digits.length = M + 1 := by have := w.isAZeck.length_pos; omega
  rw [zeckTopIndex_eq_iff a (Nat.le_add_left 1 _)]
  have hsub1 : wordFinsetLe a M ⊆ (wordFinsetLe a w.digits.length).filter (· < w) := fun u hu ↦ by
    have := mem_wordFinsetLe.mp hu
    exact Finset.mem_filter.mpr ⟨mem_wordFinsetLe.mpr (by omega),
      (AZeckWord.lt_iff u w).mpr (Or.inl (by omega))⟩
  have hlow : a.seq M - 1 ≤ aZeckRank a w := by
    rw [← card_wordFinsetLe a M, aZeckRank_def]; exact Finset.card_le_card hsub1
  have hsub2 : (wordFinsetLe a w.digits.length).filter (· < w) ⊂ wordFinsetLe a (M + 1) := by
    refine ⟨fun u hu ↦ mem_wordFinsetLe.mpr (by
        have := mem_wordFinsetLe.mp (Finset.mem_filter.mp hu).1; omega), fun h ↦ ?_⟩
    exact lt_irrefl w (Finset.mem_filter.mp (h (mem_wordFinsetLe.mpr (by omega)))).2
  have hhigh : aZeckRank a w < a.seq (M + 1 : ℕ) - 1 := by
    rw [← card_wordFinsetLe a (M + 1), aZeckRank_def]; exact Finset.card_lt_card hsub2
  have := a.one_le_seq M; omega

/-- Unbranched variant of `numToZeck` substituting `initLeft` for the undefined initial quantity
`L(-1, M)` when `j = none`. -/
def numToZeckUnbranched (initLeft : ℕ) (a : LinearRecSpec) (N : ℕ) : List ℕ :=
  if N = 0 then []
  else
    let M := zeckTopIndex a N
    let step := fun (st : ℕ × Option ℕ × List ℕ) (t : ℕ) ↦
      let (sofar, j, acc) := st
      let leftVal := match j with
        | none => initLeft
        | some idx => finiteSubtreeLeafCount a idx t
      if j = none ∨ leftVal ≤ N - sofar then
        let Ltt := finiteSubtreeLeafCount a t t
        let d := (N - sofar - leftVal) / Ltt
        (sofar + d * Ltt + leftVal, some t, acc ++ [d + 1])
      else (sofar, j, acc ++ [0])
    (((List.range (M + 1)).reverse).foldl step (0, none, [])).2.2
/-- Definitional characterization of `numToZeckUnbranched`. -/
theorem numToZeckUnbranched_def (initLeft : ℕ) (a : LinearRecSpec) (N : ℕ) :
    numToZeckUnbranched initLeft a N =
      if N = 0 then [] else
        let M := zeckTopIndex a N
        let step := fun (st : ℕ × Option ℕ × List ℕ) (t : ℕ) ↦
          let (sofar, j, acc) := st
          let leftVal := match j with
            | none => initLeft
            | some idx => finiteSubtreeLeafCount a idx t
          if j = none ∨ leftVal ≤ N - sofar then
            let Ltt := finiteSubtreeLeafCount a t t
            let d := (N - sofar - leftVal) / Ltt
            (sofar + d * Ltt + leftVal, some t, acc ++ [d + 1])
          else (sofar, j, acc ++ [0])
        (((List.range (M + 1)).reverse).foldl step (0, none, [])).2.2 := by rfl

/-- Counterexample witnessing why `numToZeck` must use `a_M` when `j = -1` on the initial iteration
`t = M`: on `a = LinearRecSpec.conolly` at `N = 2` (`M = 1`, `a_1 = 2`, `L(1, 1) = 2`), replacing
the out-of-domain term `L(-1, 1)` by `0` produces `[2, 0]` (and replacing it by `1` at `N = 3` also
produces `[2, 0]`), violating `IsAZeckWord a [2, 0]`, whereas `(aZeckRep a 2).digits = [1, 0]`. -/
theorem erratum_algNz_counterexample :
    let a := LinearRecSpec.conolly
    zeckTopIndex a 2 = 1 ∧ a.seq 1 = 2 ∧ finiteSubtreeLeafCount a 1 1 = 2 ∧
      numToZeckUnbranched 0 a 2 = [2, 0] ∧ numToZeckUnbranched 1 a 3 = [2, 0] ∧
      ¬ IsAZeckWord a [2, 0] ∧ (aZeckRep a 2).digits = [1, 0] := by
  intro a
  have htot : a.totalLambda = 2 := by decide
  have ha1 : a.seq (1 : ℕ) = 2 := by rw [Nat.cast_one, a.seq_one_eq_totalLambda, htot]
  have ha2 : a.seq (2 : ℕ) = 4 := by
    have ho : a.order = 1 := rfl; have hc1 : a.coeff 1 = 2 := rfl
    rw [a.seq_nat_rec (by omega), ho, Finset.Icc_self, Finset.sum_singleton, hc1,
      show ((2 : ℕ) : ℤ) - (1 : ℕ) = ((1 : ℕ) : ℤ) by omega, ha1]
  have htop2 : zeckTopIndex a 2 = 1 :=
    (zeckTopIndex_eq_iff a (by omega) 1).mpr
      ⟨by rw [ha1], by rw [show (1 + 1 : ℕ) = 2 from rfl, ha2]; omega⟩
  have htop3 : zeckTopIndex a 3 = 1 :=
    (zeckTopIndex_eq_iff a (by omega) 1).mpr
      ⟨by rw [ha1]; omega, by rw [show (1 + 1 : ℕ) = 2 from rfl, ha2]; omega⟩
  have hL11 : finiteSubtreeLeafCount a 1 1 = 2 := by
    rw [finiteSubtreeLeafCount_self, ha2, ha1, htot]
  have hrep2 : (aZeckRep a 2).digits = [1, 0] := by
    have h := digits_aZeckRep_seq a 1; rw [ha1] at h; exact h
  have hnot : ¬ IsAZeckWord a [2, 0] := fun hw ↦ by
    have := hw.lt_totalLambda (x := 2) (by simp); omega
  have hun0 : numToZeckUnbranched 0 a 2 = [2, 0] := by
    rw [numToZeckUnbranched_def, ite_eq_right (by omega)]
    dsimp only
    rw [htop2, foldl_reverse_range_succ, foldl_reverse_range_succ]
    simp [hL11, finiteSubtreeLeafCount_zero_right]
  have hun1 : numToZeckUnbranched 1 a 3 = [2, 0] := by
    rw [numToZeckUnbranched_def, ite_eq_right (by omega)]
    dsimp only
    rw [htop3, foldl_reverse_range_succ, foldl_reverse_range_succ]
    simp [hL11, finiteSubtreeLeafCount_zero_right]
  exact ⟨htop2, by simpa using ha1, hL11, hun0, hun1, hnot, hrep2⟩

/-- Single loop step at index `t` of the greedy number-to-Zeckendorf conversion algorithm on
state `(sofar, j, acc)` (`j = none` representing `-1`, using `a_M` for the initial left subtree). -/
def numToZeckStep (a : LinearRecSpec) (N M : ℕ)
    (st : ℕ × Option ℕ × List ℕ) (t : ℕ) : ℕ × Option ℕ × List ℕ :=
  let (sofar, j, acc) := st
  let leftVal := match j with
    | none => a.seq M
    | some idx => finiteSubtreeLeafCount a idx t
  if j = none ∨ leftVal ≤ N - sofar then
    let Ltt := finiteSubtreeLeafCount a t t
    let d := (N - sofar - leftVal) / Ltt
    (sofar + d * Ltt + leftVal, some t, acc ++ [d + 1])
  else (sofar, j, acc ++ [0])
/-- Definitional characterization of `numToZeckStep`. -/
theorem numToZeckStep_def (a : LinearRecSpec) (N M : ℕ)
    (st : ℕ × Option ℕ × List ℕ) (t : ℕ) :
    numToZeckStep a N M st t =
      let (sofar, j, acc) := st
      let leftVal := match j with
        | none => a.seq M
        | some idx => finiteSubtreeLeafCount a idx t
      if j = none ∨ leftVal ≤ N - sofar then
        let Ltt := finiteSubtreeLeafCount a t t
        let d := (N - sofar - leftVal) / Ltt
        (sofar + d * Ltt + leftVal, some t, acc ++ [d + 1])
      else (sofar, j, acc ++ [0]) := by rfl

/-- Greedy quadratic-time conversion of a positive integer `N` to its MSD-first `a`-Zeckendorf
digit list `[d_M, ..., d_0]` (`[]` at `N = 0`). -/
def numToZeck (a : LinearRecSpec) (N : ℕ) : List ℕ :=
  if N = 0 then []
  else
    let M := zeckTopIndex a N
    (((List.range (M + 1)).reverse).foldl (numToZeckStep a N M) (0, none, [])).2.2
/-- Definitional characterization of `numToZeck`. -/
theorem numToZeck_def (a : LinearRecSpec) (N : ℕ) :
    numToZeck a N = if N = 0 then [] else
      let M := zeckTopIndex a N
      (((List.range (M + 1)).reverse).foldl (numToZeckStep a N M) (0, none, [])).2.2 := by rfl
/-- `numToZeck` maps `0` to `[]`. -/
@[simp] theorem numToZeck_zero (a : LinearRecSpec) : numToZeck a 0 = [] := by rfl

private theorem zeckTailContribution_lt_finiteSubtreeLeafCount (a : LinearRecSpec) (d : List ℕ) :
    ∀ (K idx : ℕ), K ≤ idx → idx < d.length → msdDigit d idx ≠ 0 →
      (∀ q, K ≤ q → q < idx → msdDigit d q = 0) →
      IsAZeckTail a (idx - K) (d.drop (d.length - K)) →
      zeckTailContribution a d K < finiteSubtreeLeafCount a idx K
  | 0, _, _, _, _, _, _ => by simp [zeckTailContribution_zero]
  | t + 1, idx, htidx, hidxd, hidx_nz, hzero, htail => by
    have htd : t < d.length := by omega
    rw [drop_sub_succ_eq_msdDigit_cons' htd, isAZeckTail_cons,
      show idx - (t + 1) + 1 = idx - t by omega] at htail
    obtain ⟨hlt_lam, htail_rest⟩ := htail
    by_cases hnz : msdDigit d t ≠ 0
    · simp only [hnz, ↓reduceIte] at htail_rest
      have hih := zeckTailContribution_lt_finiteSubtreeLeafCount a d t t le_rfl htd hnz
        (fun _ h1 h2 ↦ by omega) (by simpa using htail_rest)
      rw [zeckTailContribution_succ_of_ne_zero a htidx hnz hidx_nz (fun q h1 h2 ↦ hzero q h1 h2),
        finiteSubtreeLeafCount_succ]
      have hl_pos : 1 ≤ msdDigit d t := Nat.pos_of_ne_zero hnz
      have hmul : (msdDigit d t - 1) * finiteSubtreeLeafCount a t t +
            finiteSubtreeLeafCount a t t ≤
          (a.bigLambda (idx - t) - 1) * finiteSubtreeLeafCount a t t := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel hl_pos]
        exact Nat.mul_le_mul_right _ (by omega)
      omega
    · have hz : msdDigit d t = 0 := not_ne_iff.mp hnz
      simp only [hz, ↓reduceIte] at htail_rest
      have hzero' : ∀ q, t ≤ q → q < idx → msdDigit d q = 0 := fun q hqt hqidx ↦
        (eq_or_lt_of_le hqt).elim (fun h ↦ h ▸ hz) fun hgt ↦ hzero q hgt hqidx
      have hih := zeckTailContribution_lt_finiteSubtreeLeafCount a d t idx
        (Nat.le_of_succ_le htidx) hidxd hidx_nz hzero' htail_rest
      rw [zeckTailContribution_succ_of_eq_zero a hz, finiteSubtreeLeafCount_succ]
      omega

private theorem mul_add_div_of_lt {q L r : ℕ} (hr : r < L) : (q * L + r) / L = q := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr, zero_add]

private theorem foldl_numToZeckStep_eq (a : LinearRecSpec) (d : List ℕ) (N M : ℕ) :
    ∀ (K sofar idx : ℕ) (acc : List ℕ),
      K ≤ idx → idx < d.length → msdDigit d idx ≠ 0 →
      (∀ q, K ≤ q → q < idx → msdDigit d q = 0) →
      IsAZeckTail a (idx - K) (d.drop (d.length - K)) →
      sofar + zeckTailContribution a d K = N →
      (((List.range K).reverse).foldl (numToZeckStep a N M) (sofar, some idx, acc)).2.2 =
        acc ++ d.drop (d.length - K)
  | 0, _, _, acc, _, _, _, _, _, _ => by simp
  | t + 1, sofar, idx, acc, htidx, hidxd, hidx_nz, hzero, htail, hsum => by
    have htd : t < d.length := by omega
    have hdrop := drop_sub_succ_eq_msdDigit_cons' htd
    have htail' := htail
    rw [hdrop, isAZeckTail_cons, show idx - (t + 1) + 1 = idx - t by omega] at htail'
    obtain ⟨_, htail_rest⟩ := htail'
    rw [foldl_reverse_range_succ, numToZeckStep_def, hdrop]
    by_cases hnz : msdDigit d t ≠ 0
    · simp only [hnz, ↓reduceIte] at htail_rest
      have hcontrib := zeckTailContribution_succ_of_ne_zero a htidx hnz hidx_nz
        (fun q h1 h2 ↦ hzero q h1 h2)
      have hrem_lt := zeckTailContribution_lt_finiteSubtreeLeafCount a d t t le_rfl htd hnz
        (fun _ h1 h2 ↦ by omega) (by simpa using htail_rest)
      have hdiv : (N - sofar - finiteSubtreeLeafCount a idx t) / finiteSubtreeLeafCount a t t =
          msdDigit d t - 1 := by
        rw [show N - sofar - finiteSubtreeLeafCount a idx t =
            (msdDigit d t - 1) * finiteSubtreeLeafCount a t t + zeckTailContribution a d t by omega]
        exact mul_add_div_of_lt hrem_lt
      dsimp only
      rw [ite_eq_left (Or.inr (by omega)), hdiv, Nat.sub_add_cancel (Nat.pos_of_ne_zero hnz),
        foldl_numToZeckStep_eq a d N M t _ t (acc ++ [msdDigit d t]) le_rfl htd hnz
          (fun _ h1 h2 ↦ by omega) (by simpa using htail_rest) (by omega)]
      simp
    · have hz : msdDigit d t = 0 := not_ne_iff.mp hnz
      simp only [hz, ↓reduceIte] at htail_rest
      have hzero' : ∀ q, t ≤ q → q < idx → msdDigit d q = 0 := fun q hqt hqidx ↦
        (eq_or_lt_of_le hqt).elim (fun h ↦ h ▸ hz) fun hgt ↦ hzero q hgt hqidx
      have hcontrib := zeckTailContribution_succ_of_eq_zero a hz
      have hrem_lt := zeckTailContribution_lt_finiteSubtreeLeafCount a d t idx
        (Nat.le_of_succ_le htidx) hidxd hidx_nz hzero' htail_rest
      dsimp only
      have hnot_cond : ¬ (some idx = none ∨ finiteSubtreeLeafCount a idx t ≤ N - sofar) := by
        rintro (hc | hc)
        · cases hc
        · omega
      rw [ite_eq_right hnot_cond, hz, foldl_numToZeckStep_eq a d N M t sofar idx (acc ++ [0])
        (Nat.le_of_succ_le htidx) hidxd hidx_nz hzero' htail_rest (by omega)]
      simp

/-- Running `numToZeck a` on `zeckValueFormula a w.digits` recovers `w.digits` for every `a`-valid
word `w`. -/
theorem numToZeck_zeckValueFormula (a : LinearRecSpec) (w : AZeckWord a) :
    numToZeck a (zeckValueFormula a w.digits) = w.digits := by
  have htop := zeckTopIndex_zeckValueFormula a w
  have hrank := aZeckRank_add_one_eq_zeckValueFormula a w
  rcases w with ⟨d, hd_valid⟩
  dsimp only at htop hrank ⊢
  obtain ⟨c₀, tail, rfl⟩ := List.exists_cons_of_ne_nil hd_valid.ne_nil
  obtain ⟨hc₀_pos, _, htail⟩ := (isAZeckWord_cons_iff a c₀ tail).mp hd_valid
  set M := tail.length
  have hlen_sub : (c₀ :: tail).length - 1 = M := by simp [M]
  have hc₀_msd : msdDigit (c₀ :: tail) M = c₀ := msdDigit_cons_length c₀ tail
  have hmsd_nz : msdDigit (c₀ :: tail) ((c₀ :: tail).length - 1) ≠ 0 := by
    rw [hlen_sub, hc₀_msd]; omega
  have hval := zeckValueFormula_eq_add_zeckTailContribution a (List.cons_ne_nil _ _) hmsd_nz
  rw [hlen_sub, hc₀_msd] at hval
  rw [hlen_sub] at htop
  set N := zeckValueFormula a (c₀ :: tail)
  have hdrop : (c₀ :: tail).drop ((c₀ :: tail).length - M) = tail := by
    simp [M]
  have hrem_lt := zeckTailContribution_lt_finiteSubtreeLeafCount a (c₀ :: tail) M M le_rfl
    (by simp [M]) (by rw [hc₀_msd]; omega) (fun _ h1 h2 ↦ by omega)
    (by rw [Nat.sub_self, hdrop]; exact htail)
  have hdiv : (N - 0 - a.seq M) / finiteSubtreeLeafCount a M M = c₀ - 1 := by
    rw [show N - 0 - a.seq M =
        (c₀ - 1) * finiteSubtreeLeafCount a M M + zeckTailContribution a (c₀ :: tail) M by omega]
    exact mul_add_div_of_lt hrem_lt
  rw [numToZeck_def]; split_ifs with hN0
  · omega
  · dsimp only
    rw [htop, foldl_reverse_range_succ, numToZeckStep_def]
    simp only [true_or, ↓reduceIte, hdiv, Nat.sub_add_cancel hc₀_pos, List.nil_append]
    rw [foldl_numToZeckStep_eq a (c₀ :: tail) N M M _ M [c₀] le_rfl (by simp [M])
      (by rw [hc₀_msd]; omega) (fun _ h1 h2 ↦ by omega)
      (by rw [Nat.sub_self, hdrop]; exact htail) (by omega), hdrop, List.singleton_append]

/-- For every positive integer `N`, `numToZeck a N` computes `(aZeckRep a N).digits`. -/
theorem numToZeck_eq_digits_aZeckRep (a : LinearRecSpec) {N : ℕ} (hN : 1 ≤ N) :
    numToZeck a N = (aZeckRep a N).digits := by
  have hval : zeckValueFormula a (aZeckRep a N).digits = N := by
    rw [← aZeckRank_add_one_eq_zeckValueFormula, aZeckRank_aZeckRep, Nat.sub_add_cancel hN]
  calc numToZeck a N = numToZeck a (zeckValueFormula a (aZeckRep a N).digits) := by rw [hval]
    _ = (aZeckRep a N).digits := numToZeck_zeckValueFormula a (aZeckRep a N)

/-- For every `N ≥ 1`, `numToZeck a N` produces an `a`-valid word. -/
theorem isAZeckWord_numToZeck (a : LinearRecSpec) {N : ℕ} (hN : 1 ≤ N) :
    IsAZeckWord a (numToZeck a N) := by
  rw [numToZeck_eq_digits_aZeckRep a hN]; exact (aZeckRep a N).isAZeck

end NumToZeck

section NumToZeckFast

/-- Single loop step at index `t` of the linear-time number-to-Zeckendorf conversion algorithm on
state `(sofar, left, j, acc)` (`j = none` representing `-1`) with fallback top index `M`. -/
def numToZeckFastStep (a : LinearRecSpec) (N M : ℕ)
    (st : ℕ × ℕ × Option ℕ × List ℕ) (t : ℕ) : ℕ × ℕ × Option ℕ × List ℕ :=
  let (sofar, left, j, acc) := st
  if left ≤ N - sofar then
    let Ltt := (a.seq (t + 1 : ℕ) - a.seq t) / (a.totalLambda - 1)
    let d := (N - sofar - left) / Ltt
    (sofar + d * Ltt + left,
      (a.seq (t + 1 : ℕ) - a.bigLambda 1 * a.seq t +
          (a.bigLambda 1 - 1) * a.seq ((t : ℤ) - 1)) / (a.totalLambda - 1),
      some t, acc ++ [d + 1])
  else
    (sofar, left - (a.bigLambda (j.getD M - t + 1) - 1) *
      ((a.seq t - a.seq ((t : ℤ) - 1)) / (a.totalLambda - 1)), j, acc ++ [0])
/-- Definitional characterization of `numToZeckFastStep`. -/
theorem numToZeckFastStep_def (a : LinearRecSpec) (N M : ℕ)
    (st : ℕ × ℕ × Option ℕ × List ℕ) (t : ℕ) :
    numToZeckFastStep a N M st t =
      let (sofar, left, j, acc) := st
      if left ≤ N - sofar then
        let Ltt := (a.seq (t + 1 : ℕ) - a.seq t) / (a.totalLambda - 1)
        let d := (N - sofar - left) / Ltt
        (sofar + d * Ltt + left,
          (a.seq (t + 1 : ℕ) - a.bigLambda 1 * a.seq t +
              (a.bigLambda 1 - 1) * a.seq ((t : ℤ) - 1)) / (a.totalLambda - 1),
          some t, acc ++ [d + 1])
      else
        (sofar, left - (a.bigLambda (j.getD M - t + 1) - 1) *
          ((a.seq t - a.seq ((t : ℤ) - 1)) / (a.totalLambda - 1)), j, acc ++ [0]) := by rfl

/-- Linear-time conversion of a positive integer `N` to its MSD-first `a`-Zeckendorf digit list
`[d_M, ..., d_0]` by maintaining the left-subtree leaf count `left` in constant arithmetic steps
from `t = M` down to `0` (`[]` at `N = 0`). -/
def numToZeckFast (a : LinearRecSpec) (N : ℕ) : List ℕ :=
  if N = 0 then []
  else
    let M := zeckTopIndex a N
    (((List.range (M + 1)).reverse).foldl (numToZeckFastStep a N M) (0, a.seq M, none, [])).2.2.2
/-- Definitional characterization of `numToZeckFast`. -/
theorem numToZeckFast_def (a : LinearRecSpec) (N : ℕ) :
    numToZeckFast a N = if N = 0 then [] else
      let M := zeckTopIndex a N
      (((List.range (M + 1)).reverse).foldl
        (numToZeckFastStep a N M) (0, a.seq M, none, [])).2.2.2 := by rfl
/-- `numToZeckFast` maps `0` to `[]`. -/
@[simp] theorem numToZeckFast_zero (a : LinearRecSpec) : numToZeckFast a 0 = [] := by rfl

private theorem foldl_numToZeckFastStep_eq (a : LinearRecSpec) (N M : ℕ) :
    ∀ (K sofar left idx : ℕ) (acc : List ℕ), K ≤ idx →
      (1 ≤ K → left = finiteSubtreeLeafCount a idx (K - 1)) →
      (((List.range K).reverse).foldl
          (numToZeckFastStep a N M) (sofar, left, some idx, acc)).2.2.2 =
        (((List.range K).reverse).foldl (numToZeckStep a N M) (sofar, some idx, acc)).2.2
  | 0, _, _, _, _, _, _ => rfl
  | t + 1, sofar, left, idx, acc, htidx, hleft => by
    have hleft_eq : left = finiteSubtreeLeafCount a idx t := by simpa using hleft (Nat.succ_pos t)
    rw [foldl_reverse_range_succ, foldl_reverse_range_succ, numToZeckFastStep_def,
      numToZeckStep_def]
    dsimp only
    by_cases h1 : left ≤ N - sofar
    · rw [ite_eq_left h1, ite_eq_left (Or.inr (hleft_eq ▸ h1))]
      simp only [hleft_eq, ← finiteSubtreeLeafCount_self]
      exact foldl_numToZeckFastStep_eq a N M t _ _ t _ le_rfl fun ht ↦
        fastInitLeft_eq_finiteSubtreeLeafCount a ht
    · have hnot_or : ¬ (some idx = none ∨ finiteSubtreeLeafCount a idx t ≤ N - sofar) := by
        rintro (hc | hc)
        · cases hc
        · exact h1 (hleft_eq.symm ▸ hc)
      rw [ite_eq_right h1, ite_eq_right hnot_or]
      simp only [Option.getD_some]
      refine foldl_numToZeckFastStep_eq a N M t sofar _ idx (acc ++ [0])
        (Nat.le_of_succ_le htidx) fun ht ↦ ?_
      rw [hleft_eq]; exact fastStepLeft_eq_finiteSubtreeLeafCount a ht (Nat.le_of_succ_le htidx)

/-- For every `N ≥ 1`, `numToZeckFast a N` produces the exact same digit list as `numToZeck a N`. -/
theorem numToZeckFast_eq_numToZeck (a : LinearRecSpec) {N : ℕ} (hN : 1 ≤ N) :
    numToZeckFast a N = numToZeck a N := by
  set M := zeckTopIndex a N
  have hle : a.seq M ≤ N - 0 := by simpa [M] using (zeckTopIndex_spec a hN).1
  rw [numToZeckFast_def, numToZeck_def, ite_eq_right (by omega), ite_eq_right (by omega)]
  dsimp only
  rw [foldl_reverse_range_succ, foldl_reverse_range_succ, numToZeckFastStep_def,
    numToZeckStep_def]
  dsimp only
  rw [ite_eq_left hle, ite_eq_left (Or.inl rfl)]
  simp only [← finiteSubtreeLeafCount_self]
  exact foldl_numToZeckFastStep_eq a N M M _ _ M _ le_rfl fun hM ↦
    fastInitLeft_eq_finiteSubtreeLeafCount a hM

/-- For every positive integer `N`, `numToZeckFast a N` produces `(aZeckRep a N).digits`. -/
theorem numToZeckFast_eq_digits_aZeckRep (a : LinearRecSpec) {N : ℕ} (hN : 1 ≤ N) :
    numToZeckFast a N = (aZeckRep a N).digits := by
  rw [numToZeckFast_eq_numToZeck a hN, numToZeck_eq_digits_aZeckRep a hN]

/-- For every `N ≥ 1`, `numToZeckFast a N` produces an `a`-valid word. -/
theorem isAZeckWord_numToZeckFast (a : LinearRecSpec) {N : ℕ} (hN : 1 ≤ N) :
    IsAZeckWord a (numToZeckFast a N) := by
  rw [numToZeckFast_eq_digits_aZeckRep a hN]; exact (aZeckRep a N).isAZeck

/-- Mutual-inverse round-trip: `zeckToNum` left-inverts `numToZeck` on positive integers. -/
theorem zeckToNum_numToZeck (a : LinearRecSpec) {N : ℕ} (hN : 1 ≤ N) :
    zeckToNum a (numToZeck a N) = N := by
  rw [numToZeck_eq_digits_aZeckRep a hN, zeckToNum_aZeckRep a hN]

/-- Mutual-inverse round-trip: `numToZeck` left-inverts `zeckToNum` on `a`-valid words. -/
theorem numToZeck_zeckToNum (a : LinearRecSpec) (w : AZeckWord a) :
    numToZeck a (zeckToNum a w.digits) = w.digits := by
  rw [zeckToNum_digits_eq_zeckValueFormula, numToZeck_zeckValueFormula]

/-- Mutual-inverse round-trip: `zeckToNumFast` left-inverts `numToZeckFast` on positive integers. -/
theorem zeckToNumFast_numToZeckFast (a : LinearRecSpec) {N : ℕ} (hN : 1 ≤ N) :
    zeckToNumFast a (numToZeckFast a N) = N := by
  rw [numToZeckFast_eq_digits_aZeckRep a hN, zeckToNumFast_aZeckRep a hN]

/-- Mutual-inverse round-trip: `numToZeckFast` left-inverts `zeckToNumFast` on `a`-valid words. -/
theorem numToZeckFast_zeckToNumFast (a : LinearRecSpec) (w : AZeckWord a) :
    numToZeckFast a (zeckToNumFast a w.digits) = w.digits := by
  have hpos : 1 ≤ zeckToNumFast a w.digits := by
    rw [zeckToNumFast_digits_eq_aZeckRank_add_one]; omega
  rw [numToZeckFast_eq_numToZeck a hpos, zeckToNumFast_eq_zeckToNum, numToZeck_zeckToNum]

/-- Concrete verification of `numToZeckFast` and `zeckToNumFast` on the order-`4` specification
`LinearRecSpec.ex1203 = [1, 2, 0, 3]` from Appendix A.3. -/
theorem ex1203_algorithms_checks :
    let a := LinearRecSpec.ex1203
    numToZeckFast a 1 = [1] ∧ numToZeckFast a 6 = [1, 0] ∧
      zeckToNumFast a [2, 0, 2] = 16 ∧ numToZeckFast a 16 = [2, 0, 2] := by
  dsimp only
  obtain ⟨⟨hb1, hb2, _, htot⟩, _, _⟩ := LinearRecSpec.ex1203_checks
  have ho : LinearRecSpec.ex1203.order = 4 := rfl
  have hc1 : LinearRecSpec.ex1203.coeff 1 = 1 := rfl
  have hc2 : LinearRecSpec.ex1203.coeff 2 = 2 := rfl
  have hc3 : LinearRecSpec.ex1203.coeff 3 = 0 := rfl
  have hc4 : LinearRecSpec.ex1203.coeff 4 = 3 := rfl
  have hsm1 : LinearRecSpec.ex1203.seq (-1 : ℤ) = 1 := LinearRecSpec.ex1203.seq_le_zero (by omega)
  have hsm2 : LinearRecSpec.ex1203.seq (-2 : ℤ) = 1 := LinearRecSpec.ex1203.seq_le_zero (by omega)
  have hs0 : LinearRecSpec.ex1203.seq 0 = 1 := LinearRecSpec.ex1203.seq_le_zero le_rfl
  have hs1 : LinearRecSpec.ex1203.seq 1 = 6 :=
    LinearRecSpec.ex1203.seq_one_eq_totalLambda.trans htot
  have hs2 : LinearRecSpec.ex1203.seq 2 = 11 := by
    rw [LinearRecSpec.ex1203.seq_pos_rec (by omega), ho]
    simp [Finset.sum_Icc_succ_top, hc1, hc2, hc3, hc4, hs1, hs0, hsm1, hsm2]
  have hs3 : LinearRecSpec.ex1203.seq 3 = 26 := by
    rw [LinearRecSpec.ex1203.seq_pos_rec (by omega), ho]
    simp [Finset.sum_Icc_succ_top, hc1, hc2, hc3, hc4, hs2, hs1, hs0, hsm1]
  have hn1 : numToZeckFast LinearRecSpec.ex1203 1 = [1] := by
    rw [numToZeckFast_eq_digits_aZeckRep _ le_rfl, digits_aZeckRep_one]
  have hn6 : numToZeckFast LinearRecSpec.ex1203 6 = [1, 0] := by
    have h6 := digits_aZeckRep_seq LinearRecSpec.ex1203 1
    rw [Nat.cast_one, hs1] at h6
    rw [numToZeckFast_eq_digits_aZeckRep _ (by omega), h6]; rfl
  have hz16 : zeckToNumFast LinearRecSpec.ex1203 [2, 0, 2] = 16 := by
    rw [zeckToNumFast_def, ite_eq_right (by simp)]
    change (((List.range (2 + 1)).reverse).foldl
      (zeckToNumFastStep LinearRecSpec.ex1203 [2, 0, 2] 2)
      (0, LinearRecSpec.ex1203.seq (2 : ℕ), none)).1 = 16
    rw [foldl_reverse_range_succ, foldl_reverse_range_succ, foldl_reverse_range_succ,
      zeckToNumFastStep_def, zeckToNumFastStep_def, zeckToNumFastStep_def]
    have hm2 : msdDigit [2, 0, 2] 2 = 2 := by rw [msdDigit_of_lt (by decide)]; rfl
    have hm1 : msdDigit [2, 0, 2] 1 = 0 := by rw [msdDigit_of_lt (by decide)]; rfl
    have hm0 : msdDigit [2, 0, 2] 0 = 2 := by rw [msdDigit_of_lt (by decide)]; rfl
    simp [hm2, hm1, hm0, hs0, hs1, hs2, hs3, hsm1, hb1, hb2, htot]
  have hn16 : numToZeckFast LinearRecSpec.ex1203 16 = [2, 0, 2] := by
    have hw : IsAZeckWord LinearRecSpec.ex1203 [2, 0, 2] := by decide
    have hr := numToZeckFast_zeckToNumFast LinearRecSpec.ex1203 ⟨[2, 0, 2], hw⟩
    simpa [hz16] using hr
  exact ⟨hn1, hn6, hz16, hn16⟩

end NumToZeckFast

end Papers.arxiv_2203_09340

end
