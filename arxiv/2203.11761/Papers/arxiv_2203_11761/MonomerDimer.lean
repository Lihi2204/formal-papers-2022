module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tomislav Došlić, Luka Podrug, "Tilings of a Honeycomb Strip and Higher Order Fibonacci Numbers",
arXiv:2203.11761 (v1), https://arxiv.org/abs/2203.11761. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2203_11761.Breakability
public import Papers.arxiv_2203_11761.HoneycombStrip
public import Papers.arxiv_2203_11761.Sequences

/-!
# Monomer-Dimer Tilings with a Prescribed Number of Dimers

Enumeration of monomer-dimer tilings of the honeycomb strip $H_n$ using a prescribed number $k$
of dimers ($c_{n,k}$, `mdTilingCount n k`) and total monomer-dimer tilings ($h_n$,
`totalMDTilingCount n`).

## Main declarations

- `mdTilingCountInt`, `mdTilingCount_eq_zero_of_lt`, `mdTilingCount_eq_zero_of_div_lt`,
  `mdTilingCount_zero_right`, `mdTilingCount_pos_of_two_mul_le`, `mdTilingCount_pos_iff`:
  integer-indexed extension of $c_{n,k}$, vanishing above $\lfloor n / 2 \rfloor$, leftmost
  column $c_{n,0} = 1$, and positivity across the entire triangular array
  $0 \le k \le \lfloor n / 2 \rfloor$.
- `mdTilingCount_add_four_add_two`, `mdTilingCount_recurrence`, `mdTilingCountInt_recurrence`:
  four-term bivariate recurrence
  $c_{n,k} = c_{n-1,k} + c_{n-2,k-1} + c_{n-3,k-1} + c_{n-4,k-2}$.
- `sum_mdTilingCount_eq_total`, `totalMDTilingCount_add_four`, `totalMDTilingCount_recurrence`,
  `totalMDTilingCount_eq_tetranacci`, `sum_mdTilingCount_eq_tetranacci`,
  `mdTilingCount_add_two_one`, `mdTilingCount_one_right`: row sums, Dresden-Ziqian tetranacci
  recurrence $h_n = Q_{n+3}$, second column $c_{n,1} = 2n - 3$, and explicit verification of
  initial rows $0 \le n \le 8$.
- `not_mem_parts_descending_dimer_of_all_dimers`, `mdTilingCount_two_mul`,
  `mdTilingCount_two_mul_eq_sum_choose`: parity obstruction for descending diagonal dimers
  $\{2j, 2j + 1\}$ in all-dimer tilings of $H_{2n}$ and Fibonacci evaluation $c_{2n,n} = F_{n+1}$
  on the rightmost diagonal.
- `mdTilingCount_two_mul_add_one_eq_conv`, `five_mul_mdTilingCount_two_mul_add_one`,
  `not_mdTilingCount_two_mul_add_one_eq_paper_sum`, `mdTilingCount_two_mul_add_one_eq_sum_choose`:
  Fibonacci convolution, closed-form evaluation $5 c_{2n+1,n} = (n + 2) F_{n+4} + (n - 1) F_{n+2}$,
  and binomial sum for the first descending subdiagonal $c_{2n+1,n}$ (OEIS A023610).
- `mdTilingCount_eq_sum_choose_sub`, `mdTilingCount_eq_sum_choose`, `tetranacci_add_three_eq_sum`:
  closed binomial sum for $c_{n,k}$ and resulting double-sum identity for shifted tetranacci
  numbers $Q_{n+3}$.

## Source correspondence

Source: Tomislav Došlić, Luka Podrug, *Tilings of a Honeycomb Strip and Higher Order Fibonacci
Numbers*, arXiv:2203.11761v1, Section 2 (lines 289–745):
- Lines 327–355 & Table 1: `mdTilingCountInt`,
  `monomerCount_eq_sub_of_mem_mdTilingsWithDimers`, `mdTilingCount_eq_zero_of_lt`,
  `mdTilingCount_eq_zero_of_div_lt`, `mdTilingCount_zero_right`,
  `mdTilingCount_pos_of_two_mul_le`, `mdTilingCount_pos_iff`, `mdTilingCount_zero_zero`,
  `mdTilingCount_one_zero`, `mdTilingCount_two_zero`, `mdTilingCount_two_one`,
  `mdTilingCount_three_zero` (together with `mdTilingCount_three_one` from `Breakability`).
- Theorem 1 (, lines 359–451):
  `mdTilingCount_add_four_add_two`, `mdTilingCount_recurrence`, `mdTilingCountInt_recurrence`.
- Lines 327–334, 453–484 & Table 2 (`\label{First values c_{n,k}}`):
  `sum_mdTilingCount_eq_total`, `totalMDTilingCount_zero`, `totalMDTilingCount_one`,
  `totalMDTilingCount_two`, `totalMDTilingCount_three`, `totalMDTilingCount_add_four`,
  `totalMDTilingCount_recurrence`, `totalMDTilingCount_eq_tetranacci`,
  `sum_mdTilingCount_eq_tetranacci`, `mdTilingCount_add_two_one`, `mdTilingCount_one_right`, and
  the Table 2 evaluations for $4 \le n \le 8$ (with `mdTilingCount_four_two` from `Breakability`).
- Lines 485–536 & 566–568: `not_mem_parts_descending_dimer_of_all_dimers`,
  `mdTilingCount_two_mul`, `mdTilingCount_two_mul_eq_sum_choose`.
- Lines 537–543 & 569–571: `mdTilingCount_two_mul_add_one_eq_conv`,
  `five_mul_mdTilingCount_two_mul_add_one`, `not_mdTilingCount_two_mul_add_one_eq_paper_sum`,
  `mdTilingCount_two_mul_add_one_eq_sum_choose`.
- Theorem 2 (, lines 576–582, 677–745):
  `mdTilingCount_eq_sum_choose_sub`, `mdTilingCount_eq_sum_choose`,
  `tetranacci_add_three_eq_sum`.

## Formalization Notes

- In Section 2, line 570 of `arXiv:2203.11761v1`, the motivating display for the first descending
  subdiagonal is printed with unshifted index $n$ instead of $n + 1$:
  $c_{2n+1,n} = \sum_{m=0}^{n-1} \binom{n-m}{m}\binom{n-m}{1}$ (which evaluates to $1$ at $n = 1$,
  whereas $c_{3,1} = 3$). Shifting $n \mapsto n + 1$ matches Theorem 2 (, which itself requires
  no modification):
  $c_{2n+1,n} = \sum_{m=0}^{n} \binom{n+1-m}{m}\binom{n+1-m}{1}$. Recorded by
  `not_mdTilingCount_two_mul_add_one_eq_paper_sum` and
  `mdTilingCount_two_mul_add_one_eq_sum_choose`.
-/

public section

namespace Papers.arxiv_2203_11761

open Finset

/-! ### 1. Integer-Indexed Extension, Boundary Values, and Positivity -/

/-- Integer-indexed extension of `mdTilingCount`: equals `mdTilingCount n.toNat k.toNat` for
`0 ≤ n` and `0 ≤ k`, and `0` whenever `n < 0` or `k < 0`. -/
def mdTilingCountInt (n k : ℤ) : ℕ :=
  if 0 ≤ n ∧ 0 ≤ k then mdTilingCount n.toNat k.toNat else 0

/-- Definitional unfolding of `mdTilingCountInt`. -/
theorem mdTilingCountInt_def (n k : ℤ) :
    mdTilingCountInt n k = if 0 ≤ n ∧ 0 ≤ k then mdTilingCount n.toNat k.toNat else 0 := by rfl

@[simp, grind =]
theorem mdTilingCountInt_ofNat (n k : ℕ) : mdTilingCountInt n k = mdTilingCount n k := by
  simp [mdTilingCountInt]

/-- `mdTilingCountInt n k` vanishes whenever `n < 0`. -/
theorem mdTilingCountInt_of_neg_left {n : ℤ} (hn : n < 0) (k : ℤ) :
    mdTilingCountInt n k = 0 := by
  simp [mdTilingCountInt, not_le.mpr hn]

/-- `mdTilingCountInt n k` vanishes whenever `k < 0`. -/
theorem mdTilingCountInt_of_neg_right (n : ℤ) {k : ℤ} (hk : k < 0) :
    mdTilingCountInt n k = 0 := by
  simp [mdTilingCountInt, not_le.mpr hk]

/-- Every monomer-dimer tiling of $H_n$ with `k` dimers has `n - 2 * k` monomers. -/
theorem monomerCount_eq_sub_of_mem_mdTilingsWithDimers {n k : ℕ}
    {T : Finpartition (Finset.Icc 1 n)} (hT : T ∈ mdTilingsWithDimers n k) :
    monomerCount T = n - 2 * k := by
  rcases mem_mdTilingsWithDimers_iff.mp hT with ⟨hm, hd⟩
  have hrel := monomerCount_add_two_mul_dimerCount hm
  omega

/-- No monomer-dimer tiling of $H_n$ can contain `k` dimers when `n < 2 * k`. -/
theorem mdTilingCount_eq_zero_of_lt {n k : ℕ} (h : n < 2 * k) : mdTilingCount n k = 0 := by
  rw [mdTilingCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro T hT
  rcases mem_mdTilingsWithDimers_iff.mp hT with ⟨hm, hd⟩
  have hrel := monomerCount_add_two_mul_dimerCount hm
  omega

/-- Equivalently, `mdTilingCount n k = 0` whenever `n / 2 < k`. -/
theorem mdTilingCount_eq_zero_of_div_lt {n k : ℕ} (h : n / 2 < k) : mdTilingCount n k = 0 :=
  mdTilingCount_eq_zero_of_lt (by omega)

/-- `mdTilingCountInt n k` vanishes whenever `n < 2 * k`. -/
theorem mdTilingCountInt_eq_zero_of_lt {n k : ℤ} (h : n < 2 * k) : mdTilingCountInt n k = 0 := by
  rw [mdTilingCountInt_def]
  split_ifs with hnk
  · exact mdTilingCount_eq_zero_of_lt (by omega)
  · rfl

private noncomputable def blockListOf {n : ℕ} (T : Finpartition (Finset.Icc 1 n)) :
    List UnbreakableBlock :=
  if hT : IsMDTiling T then (mdTilingsEquivBlockList n ⟨T, hT⟩).1 else []

private lemma blockListOf_of_isMDTiling {n : ℕ} {T : Finpartition (Finset.Icc 1 n)}
    (hT : IsMDTiling T) : blockListOf T = (mdTilingsEquivBlockList n ⟨T, hT⟩).1 := by
  unfold blockListOf; split_ifs; rfl

private lemma sum_length_blockListOf {n : ℕ} {T : Finpartition (Finset.Icc 1 n)}
    (hT : IsMDTiling T) : ((blockListOf T).map UnbreakableBlock.length).sum = n := by
  rw [blockListOf_of_isMDTiling hT]
  exact (mdTilingsEquivBlockList n ⟨T, hT⟩).2

private lemma sum_dimers_blockListOf {n : ℕ} {T : Finpartition (Finset.Icc 1 n)}
    (hT : IsMDTiling T) : ((blockListOf T).map UnbreakableBlock.dimers).sum = dimerCount T := by
  rw [blockListOf_of_isMDTiling hT, ← dimerCount_eq_sum_dimers_blockList ⟨T, hT⟩]

private lemma eq_replicate_M_of_sum_dimers_zero :
    ∀ L : List UnbreakableBlock, (L.map UnbreakableBlock.dimers).sum = 0 →
      L = List.replicate (L.map UnbreakableBlock.length).sum UnbreakableBlock.M
  | [], _ => rfl
  | b :: L, hd => by
    simp only [List.map_cons, List.sum_cons] at hd ⊢
    cases b with
    | M =>
      simp only [UnbreakableBlock.dimers_M, zero_add] at hd
      simp only [UnbreakableBlock.length_M]
      have ih := eq_replicate_M_of_sum_dimers_zero L hd
      rw [Nat.add_comm 1 _, List.replicate_succ]
      exact congrArg (List.cons .M) ih
    | D => simp at hd
    | T => simp at hd
    | V => simp at hd

/-- For every strip length `n`, there is a unique monomer-dimer tiling with `0` dimers
(all monomers). -/
@[simp]
theorem mdTilingCount_zero_right (n : ℕ) : mdTilingCount n 0 = 1 := by
  have hlen : ((List.replicate n UnbreakableBlock.M).map UnbreakableBlock.length).sum = n := by
    simp
  let T₀ := (mdTilingsEquivBlockList n).symm ⟨List.replicate n .M, hlen⟩
  rw [mdTilingCount_def, Finset.card_eq_one]
  refine ⟨T₀.1, Finset.ext fun T ↦ ?_⟩
  simp only [mem_mdTilingsWithDimers_iff, Finset.mem_singleton]
  refine ⟨fun ⟨hT, hd⟩ ↦ ?_, fun hEq ↦ ?_⟩
  · have hL : (mdTilingsEquivBlockList n ⟨T, hT⟩).1 = List.replicate n .M := by
      have hrep := eq_replicate_M_of_sum_dimers_zero (blockListOf T)
        ((sum_dimers_blockListOf hT).trans hd)
      rwa [sum_length_blockListOf hT, blockListOf_of_isMDTiling hT] at hrep
    have hsub : (⟨T, hT⟩ : {U : Finpartition (Finset.Icc 1 n) // IsMDTiling U}) = T₀ := by
      apply (mdTilingsEquivBlockList n).injective
      rw [(mdTilingsEquivBlockList n).apply_symm_apply]
      exact Subtype.ext hL
    exact congrArg Subtype.val hsub
  · subst hEq
    refine ⟨T₀.2, ?_⟩
    rw [dimerCount_eq_sum_dimers_blockList T₀]
    have happly := congrArg Subtype.val
      ((mdTilingsEquivBlockList n).apply_symm_apply ⟨List.replicate n .M, hlen⟩)
    rw [happly]
    simp

/-- Stacking `k` slanted dimers followed by `n - 2 * k` monomers yields a valid tiling whenever
`2 * k ≤ n`, so the array $c_{n,k}$ has no internal zeros. -/
theorem mdTilingCount_pos_of_two_mul_le {n k : ℕ} (h : 2 * k ≤ n) : 0 < mdTilingCount n k := by
  let L : List UnbreakableBlock :=
    List.replicate k .D ++ List.replicate (n - 2 * k) .M
  have hlen : (L.map UnbreakableBlock.length).sum = n := by
    simp only [L, List.map_append, List.sum_append, List.map_replicate,
      UnbreakableBlock.length_D, UnbreakableBlock.length_M, List.sum_replicate, smul_eq_mul]
    omega
  have hdim : (L.map UnbreakableBlock.dimers).sum = k := by
    simp [L]
  let T := (mdTilingsEquivBlockList n).symm ⟨L, hlen⟩
  rw [mdTilingCount_def, Finset.card_pos]
  refine ⟨T.1, mem_mdTilingsWithDimers_iff.mpr ⟨T.2, ?_⟩⟩
  rw [dimerCount_eq_sum_dimers_blockList T]
  have happly := congrArg Subtype.val ((mdTilingsEquivBlockList n).apply_symm_apply ⟨L, hlen⟩)
  rwa [happly]

/-- `mdTilingCount n k` is strictly positive if and only if `2 * k ≤ n`. -/
theorem mdTilingCount_pos_iff {n k : ℕ} : 0 < mdTilingCount n k ↔ 2 * k ≤ n :=
  ⟨fun hpos ↦ not_lt.mp fun hlt ↦ by rw [mdTilingCount_eq_zero_of_lt hlt] at hpos; omega,
    mdTilingCount_pos_of_two_mul_le⟩

/-! ### 2. Four-Term Bivariate Recurrence and Initial Values -/

private lemma card_filter_head_block {m k : ℕ} (b : UnbreakableBlock) :
    #((mdTilingsWithDimers m k).filter fun T ↦ (blockListOf T).head? = some b) =
      mdTilingCountInt ((m : ℤ) - b.length) ((k : ℤ) - b.dimers) := by
  by_cases hmk : b.length ≤ m ∧ b.dimers ≤ k
  · rcases hmk with ⟨hbm, hbk⟩
    have hpos : 0 ≤ (m : ℤ) - b.length ∧ 0 ≤ (k : ℤ) - b.dimers := ⟨by omega, by omega⟩
    have hInt : mdTilingCountInt ((m : ℤ) - b.length) ((k : ℤ) - b.dimers) =
        mdTilingCount (m - b.length) (k - b.dimers) := by
      rw [mdTilingCountInt_def]
      simp only [hpos, and_self, ite_true]
      congr 1 <;> omega
    rw [hInt, mdTilingCount_def]
    have hcons : ∀ {T : Finpartition (Finset.Icc 1 m)},
        T ∈ (mdTilingsWithDimers m k).filter (fun T ↦ (blockListOf T).head? = some b) →
        blockListOf T = b :: (blockListOf T).tail := by
      intro T hT
      exact (List.cons_head?_tail (Finset.mem_filter.mp hT).2).symm
    have htail_len : ∀ {T : Finpartition (Finset.Icc 1 m)},
        T ∈ (mdTilingsWithDimers m k).filter (fun T ↦ (blockListOf T).head? = some b) →
        ((blockListOf T).tail.map UnbreakableBlock.length).sum = m - b.length := by
      intro T hT
      have hmT := (mem_mdTilingsWithDimers_iff.mp (Finset.mem_filter.mp hT).1).1
      have hsum := sum_length_blockListOf hmT
      rw [hcons hT, List.map_cons, List.sum_cons] at hsum
      omega
    refine Finset.card_bij
      (fun T hT ↦ ((mdTilingsEquivBlockList (m - b.length)).symm
        ⟨(blockListOf T).tail, htail_len hT⟩).1)
      (fun T hT ↦ ?_) (fun T₁ hT₁ T₂ hT₂ hEq ↦ ?_) (fun U hU ↦ ?_)
    · rcases mem_mdTilingsWithDimers_iff.mp (Finset.mem_filter.mp hT).1 with ⟨hmT, hdT⟩
      let W := (mdTilingsEquivBlockList (m - b.length)).symm ⟨(blockListOf T).tail, htail_len hT⟩
      refine mem_mdTilingsWithDimers_iff.mpr ⟨W.2, ?_⟩
      rw [dimerCount_eq_sum_dimers_blockList W]
      have happ := congrArg Subtype.val ((mdTilingsEquivBlockList (m - b.length)).apply_symm_apply
        ⟨(blockListOf T).tail, htail_len hT⟩)
      rw [happ]
      dsimp only
      have hdsum := (sum_dimers_blockListOf hmT).trans hdT
      rw [hcons hT, List.map_cons, List.sum_cons] at hdsum
      omega
    · have hinj := (mdTilingsEquivBlockList (m - b.length)).symm.injective (Subtype.ext hEq)
      have htailEq : (blockListOf T₁).tail = (blockListOf T₂).tail := congrArg Subtype.val hinj
      have hLEq : blockListOf T₁ = blockListOf T₂ := by
        rw [hcons hT₁, hcons hT₂, htailEq]
      have hm1 := (mem_mdTilingsWithDimers_iff.mp (Finset.mem_filter.mp hT₁).1).1
      have hm2 := (mem_mdTilingsWithDimers_iff.mp (Finset.mem_filter.mp hT₂).1).1
      rw [blockListOf_of_isMDTiling hm1, blockListOf_of_isMDTiling hm2] at hLEq
      exact congrArg Subtype.val ((mdTilingsEquivBlockList m).injective (Subtype.ext hLEq))
    · rcases mem_mdTilingsWithDimers_iff.mp hU with ⟨hmU, hdU⟩
      let LU := (mdTilingsEquivBlockList (m - b.length) ⟨U, hmU⟩)
      have hblen : ((b :: LU.1).map UnbreakableBlock.length).sum = m := by
        simp only [List.map_cons, List.sum_cons, LU.2]
        omega
      let T := (mdTilingsEquivBlockList m).symm ⟨b :: LU.1, hblen⟩
      have hTL : blockListOf T.1 = b :: LU.1 := by
        rw [blockListOf_of_isMDTiling T.2]
        exact congrArg Subtype.val ((mdTilingsEquivBlockList m).apply_symm_apply ⟨b :: LU.1, hblen⟩)
      have hTmem : T.1 ∈ (mdTilingsWithDimers m k).filter
          (fun X ↦ (blockListOf X).head? = some b) := by
        refine Finset.mem_filter.mpr ⟨mem_mdTilingsWithDimers_iff.mpr ⟨T.2, ?_⟩, by simp [hTL]⟩
        rw [← sum_dimers_blockListOf T.2, hTL, List.map_cons, List.sum_cons]
        have hdLU : (LU.1.map UnbreakableBlock.dimers).sum = k - b.dimers :=
          (dimerCount_eq_sum_dimers_blockList ⟨U, hmU⟩).symm.trans hdU
        omega
      refine ⟨T.1, hTmem, ?_⟩
      have htail : (⟨(blockListOf T.1).tail, htail_len hTmem⟩ :
          {L : List UnbreakableBlock // (L.map UnbreakableBlock.length).sum = m - b.length}) =
          LU := Subtype.ext (by simp [hTL])
      rw [htail]
      exact congrArg Subtype.val
        ((mdTilingsEquivBlockList (m - b.length)).symm_apply_apply ⟨U, hmU⟩)
  · have hInt : mdTilingCountInt ((m : ℤ) - b.length) ((k : ℤ) - b.dimers) = 0 := by
      rw [mdTilingCountInt_def, ite_eq_right_iff]; exact fun h ↦ (hmk ⟨by omega, by omega⟩).elim
    rw [hInt, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro T hT
    rcases Finset.mem_filter.mp hT with ⟨hTd, hhead⟩
    rcases mem_mdTilingsWithDimers_iff.mp hTd with ⟨hmT, hdT⟩
    have hcons : blockListOf T = b :: (blockListOf T).tail := (List.cons_head?_tail hhead).symm
    have hsumL := sum_length_blockListOf hmT
    have hsumD := (sum_dimers_blockListOf hmT).trans hdT
    rw [hcons, List.map_cons, List.sum_cons] at hsumL hsumD
    omega

private lemma mdTilingCount_eq_sum_int_of_one_le {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    mdTilingCount m k =
      mdTilingCountInt ((m : ℤ) - 1) k +
        mdTilingCountInt ((m : ℤ) - 2) ((k : ℤ) - 1) +
        mdTilingCountInt ((m : ℤ) - 3) ((k : ℤ) - 1) +
        mdTilingCountInt ((m : ℤ) - 4) ((k : ℤ) - 2) := by
  let B : Finset (Option UnbreakableBlock) := {some .M, some .D, some .T, some .V}
  have hmaps : ∀ T ∈ mdTilingsWithDimers m k, (blockListOf T).head? ∈ B := by
    intro T hT
    have hmT := (mem_mdTilingsWithDimers_iff.mp hT).1
    have hlen := sum_length_blockListOf hmT
    cases hL : blockListOf T with
    | nil => simp [hL] at hlen; omega
    | cons b tail => cases b <;> simp [B]
  rw [mdTilingCount_def, Finset.card_eq_sum_card_fiberwise hmaps]
  have hB : ∑ x ∈ B, #((mdTilingsWithDimers m k).filter fun T ↦ (blockListOf T).head? = x) =
      #((mdTilingsWithDimers m k).filter fun T ↦ (blockListOf T).head? = some .M) +
        #((mdTilingsWithDimers m k).filter fun T ↦ (blockListOf T).head? = some .D) +
        #((mdTilingsWithDimers m k).filter fun T ↦ (blockListOf T).head? = some .T) +
        #((mdTilingsWithDimers m k).filter fun T ↦ (blockListOf T).head? = some .V) := by
    dsimp [B]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    omega
  rw [hB, card_filter_head_block .M, card_filter_head_block .D, card_filter_head_block .T,
    card_filter_head_block .V]
  simp only [UnbreakableBlock.length_M, UnbreakableBlock.dimers_M,
    UnbreakableBlock.length_D, UnbreakableBlock.dimers_D,
    UnbreakableBlock.length_T, UnbreakableBlock.dimers_T,
    UnbreakableBlock.length_V, UnbreakableBlock.dimers_V]
  simp

private lemma mdTilingCountInt_recurrence_of_one_le {n : ℤ} (hn : 1 ≤ n) (k : ℤ) :
    mdTilingCountInt n k =
      mdTilingCountInt (n - 1) k + mdTilingCountInt (n - 2) (k - 1) +
        mdTilingCountInt (n - 3) (k - 1) + mdTilingCountInt (n - 4) (k - 2) := by
  by_cases hk : 0 ≤ k
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m := ⟨n.toNat, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j := ⟨k.toNat, by omega⟩
    rw [mdTilingCountInt_ofNat]
    exact mdTilingCount_eq_sum_int_of_one_le (by omega) j
  · push Not at hk
    rw [mdTilingCountInt_of_neg_right _ hk, mdTilingCountInt_of_neg_right _ hk,
      mdTilingCountInt_of_neg_right _ (by omega), mdTilingCountInt_of_neg_right _ (by omega),
      mdTilingCountInt_of_neg_right _ (by omega)]

/-- Four-term bivariate recurrence for `mdTilingCount` in shifted index form:
$c_{n+4, k+2} = c_{n+3, k+2} + c_{n+2, k+1} + c_{n+1, k+1} + c_{n, k}$. -/
theorem mdTilingCount_add_four_add_two (n k : ℕ) :
    mdTilingCount (n + 4) (k + 2) =
      mdTilingCount (n + 3) (k + 2) + mdTilingCount (n + 2) (k + 1) +
        mdTilingCount (n + 1) (k + 1) + mdTilingCount n k := by
  have h := mdTilingCount_eq_sum_int_of_one_le (m := n + 4) (by omega) (k + 2)
  have h1 : ((n + 4 : ℕ) : ℤ) - 1 = ((n + 3 : ℕ) : ℤ) := by omega
  have h2 : ((n + 4 : ℕ) : ℤ) - 2 = ((n + 2 : ℕ) : ℤ) := by omega
  have h3 : ((n + 4 : ℕ) : ℤ) - 3 = ((n + 1 : ℕ) : ℤ) := by omega
  have h4 : ((n + 4 : ℕ) : ℤ) - 4 = (n : ℤ) := by omega
  have hk1 : ((k + 2 : ℕ) : ℤ) - 1 = ((k + 1 : ℕ) : ℤ) := by omega
  have hk2 : ((k + 2 : ℕ) : ℤ) - 2 = (k : ℤ) := by omega
  rw [h1, h2, h3, h4, hk1, hk2, mdTilingCountInt_ofNat, mdTilingCountInt_ofNat,
    mdTilingCountInt_ofNat, mdTilingCountInt_ofNat] at h
  exact h

/-- Four-term bivariate recurrence for `mdTilingCount` when `4 ≤ n` and `2 ≤ k`:
$c_{n,k} = c_{n-1,k} + c_{n-2,k-1} + c_{n-3,k-1} + c_{n-4,k-2}$. -/
theorem mdTilingCount_recurrence {n k : ℕ} (hn : 4 ≤ n) (hk : 2 ≤ k) :
    mdTilingCount n k =
      mdTilingCount (n - 1) k + mdTilingCount (n - 2) (k - 1) +
        mdTilingCount (n - 3) (k - 1) + mdTilingCount (n - 4) (k - 2) := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 4 := ⟨n - 4, by omega⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  simpa using mdTilingCount_add_four_add_two n' k'

/-- Integer-indexed four-term recurrence for `mdTilingCountInt`: holds for every integer `n ≥ 4`
and every `k : ℤ` (including `k = 0`, `k = 1`, and negative `k`). -/
theorem mdTilingCountInt_recurrence {n : ℤ} (hn : 4 ≤ n) (k : ℤ) :
    mdTilingCountInt n k =
      mdTilingCountInt (n - 1) k + mdTilingCountInt (n - 2) (k - 1) +
        mdTilingCountInt (n - 3) (k - 1) + mdTilingCountInt (n - 4) (k - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m + 4 : ℕ) := ⟨(n - 4).toNat, by omega⟩
  exact mdTilingCountInt_recurrence_of_one_le (by omega) k

/-- Initial value $c_{0,0} = 1$. -/
theorem mdTilingCount_zero_zero : mdTilingCount 0 0 = 1 := mdTilingCount_zero_right 0

/-- Initial value $c_{1,0} = 1$. -/
theorem mdTilingCount_one_zero : mdTilingCount 1 0 = 1 := mdTilingCount_zero_right 1

/-- Initial value $c_{2,0} = 1$. -/
theorem mdTilingCount_two_zero : mdTilingCount 2 0 = 1 := mdTilingCount_zero_right 2

/-- Initial value $c_{2,1} = 1$. -/
theorem mdTilingCount_two_one : mdTilingCount 2 1 = 1 := by
  have h := mdTilingCount_eq_sum_int_of_one_le (m := 2) (by omega) 1
  rw [show ((2 : ℕ) : ℤ) - 1 = ((1 : ℕ) : ℤ) by omega,
    show ((2 : ℕ) : ℤ) - 2 = ((0 : ℕ) : ℤ) by omega,
    show ((1 : ℕ) : ℤ) - 1 = ((0 : ℕ) : ℤ) by omega,
    mdTilingCountInt_of_neg_left (show ((2 : ℕ) : ℤ) - 3 < 0 by omega),
    mdTilingCountInt_of_neg_left (show ((2 : ℕ) : ℤ) - 4 < 0 by omega),
    mdTilingCountInt_ofNat, mdTilingCountInt_ofNat,
    mdTilingCount_eq_zero_of_lt (n := 1) (k := 1) (by omega), mdTilingCount_zero_right] at h
  omega

/-- Initial value $c_{3,0} = 1$. -/
theorem mdTilingCount_three_zero : mdTilingCount 3 0 = 1 := mdTilingCount_zero_right 3

/-! ### 3. Row Sums, Shifted Tetranacci Recurrence, Column 1, and Initial Rows -/

/-- Summing `mdTilingCount n k` over `0 ≤ k ≤ n / 2` yields `totalMDTilingCount n`. -/
theorem sum_mdTilingCount_eq_total (n : ℕ) :
    ∑ k ∈ Finset.range (n / 2 + 1), mdTilingCount n k = totalMDTilingCount n := by
  rw [totalMDTilingCount_def]
  have hmaps : ∀ T ∈ mdTilings n, dimerCount T ∈ Finset.range (n / 2 + 1) := fun T hT ↦ by
    have := monomerCount_add_two_mul_dimerCount (mem_mdTilings_iff.mp hT)
    exact Finset.mem_range.mpr (by omega)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [mdTilingCount_def, mdTilingsWithDimers_def]

private lemma sum_mdTilingCount_range_eq_total {n M : ℕ} (hM : n / 2 ≤ M) :
    ∑ k ∈ Finset.range (M + 1), mdTilingCount n k = totalMDTilingCount n := by
  rw [← sum_mdTilingCount_eq_total]; symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk; exact mdTilingCount_eq_zero_of_div_lt (by omega)

/-- The empty honeycomb strip $H_0$ has exactly `1` monomer-dimer tiling. -/
@[simp] theorem totalMDTilingCount_zero : totalMDTilingCount 0 = 1 := by
  rw [← sum_mdTilingCount_eq_total]; simp

/-- The strip $H_1$ has `1` monomer-dimer tiling. -/
theorem totalMDTilingCount_one : totalMDTilingCount 1 = 1 := by
  rw [← sum_mdTilingCount_eq_total]; simp

/-- The strip $H_2$ has `2` monomer-dimer tilings. -/
theorem totalMDTilingCount_two : totalMDTilingCount 2 = 2 := by
  rw [← sum_mdTilingCount_eq_total]; simp [Finset.sum_range_succ, mdTilingCount_two_one]

/-- The strip $H_3$ has `4` monomer-dimer tilings. -/
theorem totalMDTilingCount_three : totalMDTilingCount 3 = 4 := by
  rw [← sum_mdTilingCount_eq_total]; simp [Finset.sum_range_succ, mdTilingCount_three_one]

/-- Dresden-Ziqian four-step recurrence for total monomer-dimer tilings:
$h_{n+4} = h_{n+3} + h_{n+2} + h_{n+1} + h_n$. -/
theorem totalMDTilingCount_add_four (n : ℕ) :
    totalMDTilingCount (n + 4) =
      totalMDTilingCount (n + 3) + totalMDTilingCount (n + 2) +
        totalMDTilingCount (n + 1) + totalMDTilingCount n := by
  let M := n + 2
  rw [← sum_mdTilingCount_range_eq_total (n := n + 4) (M := M + 2) (by omega),
    ← sum_mdTilingCount_range_eq_total (n := n + 3) (M := M + 2) (by omega),
    ← sum_mdTilingCount_range_eq_total (n := n + 2) (M := M + 1) (by omega),
    ← sum_mdTilingCount_range_eq_total (n := n + 1) (M := M + 1) (by omega),
    ← sum_mdTilingCount_range_eq_total (n := n) (M := M) (by omega)]
  have hstep : ∀ k : ℕ, mdTilingCount (n + 4) k =
      mdTilingCount (n + 3) k + mdTilingCountInt ((n + 2 : ℕ) : ℤ) ((k : ℤ) - 1) +
        mdTilingCountInt ((n + 1 : ℕ) : ℤ) ((k : ℤ) - 1) +
        mdTilingCountInt (n : ℤ) ((k : ℤ) - 2) := by
    intro k
    have hr := mdTilingCountInt_recurrence (n := ((n + 4 : ℕ) : ℤ)) (by omega) k
    have h1 : ((n + 4 : ℕ) : ℤ) - 1 = ((n + 3 : ℕ) : ℤ) := by omega
    have h2 : ((n + 4 : ℕ) : ℤ) - 2 = ((n + 2 : ℕ) : ℤ) := by omega
    have h3 : ((n + 4 : ℕ) : ℤ) - 3 = ((n + 1 : ℕ) : ℤ) := by omega
    have h4 : ((n + 4 : ℕ) : ℤ) - 4 = (n : ℤ) := by omega
    rw [mdTilingCountInt_ofNat, h1, h2, h3, h4, mdTilingCountInt_ofNat] at hr
    exact hr
  simp_rw [hstep, Finset.sum_add_distrib]
  have hshift1 : ∀ m : ℕ,
      ∑ k ∈ Finset.range (M + 3), mdTilingCountInt m ((k : ℤ) - 1) =
        ∑ j ∈ Finset.range (M + 2), mdTilingCount m j := by
    intro m
    rw [Finset.sum_range_succ', mdTilingCountInt_of_neg_right _ (by omega), Nat.add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) by omega, mdTilingCountInt_ofNat]
  have hshift2 :
      ∑ k ∈ Finset.range (M + 3), mdTilingCountInt n ((k : ℤ) - 2) =
        ∑ j ∈ Finset.range (M + 1), mdTilingCount n j := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ',
      mdTilingCountInt_of_neg_right _ (by omega),
      mdTilingCountInt_of_neg_right _ (by omega), Nat.add_zero, Nat.add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show ((j + 1 + 1 : ℕ) : ℤ) - 2 = (j : ℤ) by omega, mdTilingCountInt_ofNat]
  rw [hshift1 (n + 2), hshift1 (n + 1), hshift2]

/-- Dresden-Ziqian four-step recurrence in subtraction form for `4 ≤ n`:
$h_n = h_{n-1} + h_{n-2} + h_{n-3} + h_{n-4}$. -/
theorem totalMDTilingCount_recurrence {n : ℕ} (hn : 4 ≤ n) :
    totalMDTilingCount n =
      totalMDTilingCount (n - 1) + totalMDTilingCount (n - 2) +
        totalMDTilingCount (n - 3) + totalMDTilingCount (n - 4) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  simpa using totalMDTilingCount_add_four m

/-- Total monomer-dimer tilings of $H_n$ equal the shifted tetranacci number $Q_{n+3}$. -/
theorem totalMDTilingCount_eq_tetranacci (n : ℕ) :
    totalMDTilingCount n = tetranacci (n + 3) := by
  induction n using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => exact totalMDTilingCount_zero
    | 1 => exact totalMDTilingCount_one
    | 2 => exact totalMDTilingCount_two
    | 3 => exact totalMDTilingCount_three
    | m + 4 =>
      rw [totalMDTilingCount_add_four, show m + 4 + 3 = (m + 3) + 4 by omega,
        tetranacci_add_four, ih (m + 3) (by omega), ih (m + 2) (by omega),
        ih (m + 1) (by omega), ih m (by omega)]

/-- Row sums of the array $c_{n,k}$ equal the shifted tetranacci numbers $Q_{n+3}$. -/
theorem sum_mdTilingCount_eq_tetranacci (n : ℕ) :
    ∑ k ∈ Finset.range (n / 2 + 1), mdTilingCount n k = tetranacci (n + 3) :=
  (sum_mdTilingCount_eq_total n).trans (totalMDTilingCount_eq_tetranacci n)

/-- Second column formula in shifted form: $c_{n+2, 1} = 2n + 1$. -/
theorem mdTilingCount_add_two_one (n : ℕ) : mdTilingCount (n + 2) 1 = 2 * n + 1 := by
  induction n using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => exact mdTilingCount_two_one
    | 1 => exact mdTilingCount_three_one
    | m + 2 =>
      have hr := mdTilingCountInt_recurrence (n := ((m + 4 : ℕ) : ℤ)) (by omega) ((1 : ℕ) : ℤ)
      rw [mdTilingCountInt_ofNat, show ((m + 4 : ℕ) : ℤ) - 1 = ((m + 3 : ℕ) : ℤ) by omega,
        show ((m + 4 : ℕ) : ℤ) - 2 = ((m + 2 : ℕ) : ℤ) by omega,
        show ((m + 4 : ℕ) : ℤ) - 3 = ((m + 1 : ℕ) : ℤ) by omega,
        show ((m + 4 : ℕ) : ℤ) - 4 = (m : ℤ) by omega,
        show ((1 : ℕ) : ℤ) - 1 = ((0 : ℕ) : ℤ) from rfl,
        mdTilingCountInt_ofNat, mdTilingCountInt_ofNat, mdTilingCountInt_ofNat,
        mdTilingCountInt_of_neg_right _ (by omega), mdTilingCount_zero_right,
        mdTilingCount_zero_right] at hr
      have hm1 := ih (m + 1) (by omega)
      change mdTilingCount (m + 4) 1 = 2 * (m + 2) + 1
      change mdTilingCount (m + 3) 1 = 2 * (m + 1) + 1 at hm1
      omega

/-- Second column formula for `2 ≤ n`: $c_{n,1} = 2n - 3$. -/
theorem mdTilingCount_one_right {n : ℕ} (hn : 2 ≤ n) : mdTilingCount n 1 = 2 * n - 3 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [mdTilingCount_add_two_one]; omega

/-- Concrete count $c_{4,1} = 5$. -/
theorem mdTilingCount_four_one : mdTilingCount 4 1 = 5 := mdTilingCount_add_two_one 2

/-- Concrete count $c_{5,1} = 7$. -/
theorem mdTilingCount_five_one : mdTilingCount 5 1 = 7 := mdTilingCount_add_two_one 3

/-- Concrete count $c_{5,2} = 7$. -/
theorem mdTilingCount_five_two : mdTilingCount 5 2 = 7 := by
  simpa [mdTilingCount_four_two, mdTilingCount_three_one, mdTilingCount_two_one] using
    mdTilingCount_add_four_add_two 1 0

/-- Concrete count $c_{6,1} = 9$. -/
theorem mdTilingCount_six_one : mdTilingCount 6 1 = 9 := mdTilingCount_add_two_one 4

/-- Concrete count $c_{6,2} = 16$. -/
theorem mdTilingCount_six_two : mdTilingCount 6 2 = 16 := by
  simpa [mdTilingCount_five_two, mdTilingCount_four_one, mdTilingCount_three_one] using
    mdTilingCount_add_four_add_two 2 0

/-- Concrete count $c_{6,3} = 3$. -/
theorem mdTilingCount_six_three : mdTilingCount 6 3 = 3 := by
  simpa [mdTilingCount_eq_zero_of_lt (n := 5) (k := 3) (by omega), mdTilingCount_four_two,
    mdTilingCount_eq_zero_of_lt (n := 3) (k := 2) (by omega), mdTilingCount_two_one] using
    mdTilingCount_add_four_add_two 2 1

/-- Concrete count $c_{7,1} = 11$. -/
theorem mdTilingCount_seven_one : mdTilingCount 7 1 = 11 := mdTilingCount_add_two_one 5

/-- Concrete count $c_{7,2} = 29$. -/
theorem mdTilingCount_seven_two : mdTilingCount 7 2 = 29 := by
  simpa [mdTilingCount_six_two, mdTilingCount_five_one, mdTilingCount_four_one] using
    mdTilingCount_add_four_add_two 3 0

/-- Concrete count $c_{7,3} = 15$. -/
theorem mdTilingCount_seven_three : mdTilingCount 7 3 = 15 := by
  simpa [mdTilingCount_six_three, mdTilingCount_five_two, mdTilingCount_four_two,
    mdTilingCount_three_one] using mdTilingCount_add_four_add_two 3 1

/-- Concrete count $c_{8,1} = 13$. -/
theorem mdTilingCount_eight_one : mdTilingCount 8 1 = 13 := mdTilingCount_add_two_one 6

/-- Concrete count $c_{8,2} = 46$. -/
theorem mdTilingCount_eight_two : mdTilingCount 8 2 = 46 := by
  simpa [mdTilingCount_seven_two, mdTilingCount_six_one, mdTilingCount_five_one] using
    mdTilingCount_add_four_add_two 4 0

/-- Concrete count $c_{8,3} = 43$. -/
theorem mdTilingCount_eight_three : mdTilingCount 8 3 = 43 := by
  simpa [mdTilingCount_seven_three, mdTilingCount_six_two, mdTilingCount_five_two,
    mdTilingCount_four_one] using mdTilingCount_add_four_add_two 4 1

/-- Concrete count $c_{8,4} = 5$. -/
theorem mdTilingCount_eight_four : mdTilingCount 8 4 = 5 := by
  simpa [mdTilingCount_eq_zero_of_lt (n := 7) (k := 4) (by omega), mdTilingCount_six_three,
    mdTilingCount_eq_zero_of_lt (n := 5) (k := 3) (by omega), mdTilingCount_four_two] using
    mdTilingCount_add_four_add_two 4 2

/-! ### 4. Parity Obstruction and Rightmost Diagonal $c_{2n,n} = F_{n+1}$ -/

/-- Parity obstruction on $H_{2n}$: in any monomer-dimer tiling `T` of `Finset.Icc 1 (2 * n)` with
`dimerCount T = n` (all dimers, corresponding to a perfect matching of the inner dual $P_{2n}^2$),
no descending diagonal dimer `{2 * j, 2 * j + 1}` can occur as a tile of `T`. -/
theorem not_mem_parts_descending_dimer_of_all_dimers {n j : ℕ}
    {T : Finpartition (Finset.Icc 1 (2 * n))} (hT : IsMDTiling T) (hd : dimerCount T = n) :
    ({2 * j, 2 * j + 1} : Finset ℕ) ∉ T.parts := by
  intro hmem
  have hj1 : 1 ≤ j := by
    have h2j := Finset.mem_Icc.mp (T.subset hmem (Finset.mem_insert_self (2 * j) _))
    omega
  have hj2n : 2 * j + 1 ≤ 2 * n :=
    (Finset.mem_Icc.mp (T.subset hmem
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self (2 * j + 1))))).2
  have hmon0 : monomerCount T = 0 := by
    have hrel := monomerCount_add_two_mul_dimerCount hT
    omega
  have hcard2 : ∀ I ∈ T.parts, #I = 2 := by
    intro I hI
    refine ((isMDTiling_iff.mp hT I hI).card_eq_one_or_two).resolve_left fun hc1 ↦ ?_
    rw [monomerCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at hmon0
    exact hmon0 I (Finset.mem_filter.mpr ⟨hI, hc1⟩)
  let S := T.parts.filter fun I ↦ ∀ x ∈ I, x ≤ 2 * j - 1
  have hbiUnion : S.biUnion id = Finset.Icc 1 (2 * j - 1) := by
    ext x
    simp only [S, Finset.mem_biUnion, Finset.mem_filter, id_eq, Finset.mem_Icc]
    refine ⟨fun ⟨I, ⟨hI, hle⟩, hx⟩ ↦ ⟨(Finset.mem_Icc.mp (T.subset hI hx)).1, hle x hx⟩,
      fun ⟨hx1, hxj⟩ ↦ ?_⟩
    rcases T.exists_mem (Finset.mem_Icc.mpr ⟨hx1, by omega⟩) with ⟨I, hI, hxI⟩
    refine ⟨I, ⟨hI, fun y hyI ↦ ?_⟩, hxI⟩
    have hne : I ≠ {2 * j, 2 * j + 1} := fun hEq ↦ by
      rw [hEq] at hxI
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxI
      omega
    have hdisj := Finset.disjoint_left.mp (T.supIndep.pairwiseDisjoint hI hmem hne)
    have hn2j : 2 * j ∉ I := fun h ↦ hdisj h (by simp)
    have hn2j1 : 2 * j + 1 ∉ I := fun h ↦ hdisj h (by simp)
    have htile := isMDTiling_iff.mp hT I hI
    rw [isMDTile_iff, isMonomer_iff, isDimer_iff, isSlantedDimer_iff, isHorizDimer_iff] at htile
    have hy_le : y ≤ x + 2 := by
      rcases htile with ⟨a, _, rfl⟩ | ⟨a, _, rfl⟩ | ⟨a, _, rfl⟩
      · simp only [Finset.mem_singleton] at hxI hyI; omega
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hxI hyI; omega
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hxI hyI; omega
    clear htile
    by_contra hgt
    by_cases hy0 : y = 2 * j
    · exact hn2j (hy0 ▸ hyI)
    · have hy1 : y = 2 * j + 1 := by omega
      exact hn2j1 (hy1 ▸ hyI)
  have hcardS : #(S.biUnion id) = 2 * #S := by
    rw [Finset.card_biUnion (T.supIndep.pairwiseDisjoint.subset (Finset.filter_subset _ _))]
    have hsum : ∑ u ∈ S, #(id u) = ∑ _ ∈ S, 2 :=
      Finset.sum_congr rfl fun I hI ↦ hcard2 I (Finset.mem_filter.mp hI).1
    rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hbiUnion, Nat.card_Icc] at hcardS
  omega

/-- Rightmost diagonal evaluation: $c_{2n,n} = F_{n+1}$. -/
theorem mdTilingCount_two_mul (n : ℕ) : mdTilingCount (2 * n) n = Nat.fib (n + 1) := by
  induction n using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => exact mdTilingCount_zero_zero
    | 1 => exact mdTilingCount_two_one
    | m + 2 =>
      rw [show 2 * (m + 2) = 2 * m + 4 by omega, mdTilingCount_add_four_add_two,
        mdTilingCount_eq_zero_of_lt (n := 2 * m + 3) (k := m + 2) (by omega),
        mdTilingCount_eq_zero_of_lt (n := 2 * m + 1) (k := m + 1) (by omega),
        show 2 * m + 2 = 2 * (m + 1) by omega, ih (m + 1) (by omega), ih m (by omega),
        show m + 2 + 1 = (m + 1) + 2 by omega, Nat.fib_add_two (n := m + 1)]
      omega

/-- Rightmost diagonal as a shallow-diagonal binomial sum:
$c_{2n,n} = \sum_{m=0}^{n} \binom{n - m}{m}$. -/
theorem mdTilingCount_two_mul_eq_sum_choose (n : ℕ) :
    mdTilingCount (2 * n) n = ∑ m ∈ Finset.range (n + 1), (n - m).choose m := by
  rw [mdTilingCount_two_mul, Nat.fib_succ_eq_sum_choose,
    ← Finset.Nat.sum_antidiagonal_swap, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Prod.swap_prod_mk]

/-! ### 5. First Descending Subdiagonal $c_{2n+1,n}$ and Line 570 Formula -/

private lemma mdTilingCount_two_mul_add_one_step (n : ℕ) :
    mdTilingCount (2 * (n + 2) + 1) (n + 2) =
      mdTilingCount (2 * (n + 1) + 1) (n + 1) + mdTilingCount (2 * n + 1) n +
        Nat.fib (n + 4) := by
  rw [show 2 * (n + 2) + 1 = (2 * n + 1) + 4 by omega, mdTilingCount_add_four_add_two,
    show 2 * n + 1 + 3 = 2 * (n + 2) by omega, mdTilingCount_two_mul (n + 2),
    show 2 * n + 1 + 2 = 2 * (n + 1) + 1 by omega,
    show 2 * n + 1 + 1 = 2 * (n + 1) by omega, mdTilingCount_two_mul (n + 1),
    show n + 4 = (n + 2) + 2 by omega, Nat.fib_add_two (n := n + 2),
    show n + 2 + 1 = n + 3 by omega, show n + 1 + 1 = n + 2 by omega]
  omega

/-- First descending subdiagonal as a Fibonacci convolution:
$c_{2n+1,n} = \sum_{k=0}^{n} F_{k+2} F_{n-k+1}$. -/
theorem mdTilingCount_two_mul_add_one_eq_conv (n : ℕ) :
    mdTilingCount (2 * n + 1) n =
      ∑ k ∈ Finset.range (n + 1), Nat.fib (k + 2) * Nat.fib (n - k + 1) := by
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 => simp
    | 1 =>
      rw [show 2 * 1 + 1 = 3 from rfl, mdTilingCount_three_one]
      decide
    | k + 2 =>
      rw [mdTilingCount_two_mul_add_one_step, ih (k + 1) (by omega), ih k (by omega)]
      symm
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [Nat.sub_self, Nat.zero_add, show k + 2 - (k + 1) = 1 by omega,
        show Nat.fib 1 = 1 from rfl, show Nat.fib 2 = 1 from rfl, mul_one]
      have hsplit : ∑ i ∈ Finset.range (k + 1), Nat.fib (i + 2) * Nat.fib (k + 2 - i + 1) =
          (∑ i ∈ Finset.range (k + 1), Nat.fib (i + 2) * Nat.fib (k + 1 - i + 1)) +
            ∑ i ∈ Finset.range (k + 1), Nat.fib (i + 2) * Nat.fib (k - i + 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        rw [show k + 2 - i + 1 = (k - i + 1) + 2 by omega, Nat.fib_add_two (n := k - i + 1),
          show k - i + 1 + 1 = k + 1 - i + 1 by omega, mul_add, add_comm]
      rw [hsplit]
      nth_rw 3 [Finset.sum_range_succ]
      simp only [Nat.sub_self, Nat.zero_add, show Nat.fib 1 = 1 from rfl, mul_one,
        show k + 2 + 2 = k + 4 by omega, show k + 1 + 2 = k + 3 by omega]
      omega

/-- Closed-form identity for the first descending subdiagonal (OEIS A023610), valid for all
`n : ℕ`: $5 c_{2n+1,n} = (n + 2) F_{n+4} + (n - 1) F_{n+2}$. -/
theorem five_mul_mdTilingCount_two_mul_add_one (n : ℕ) :
    5 * (mdTilingCount (2 * n + 1) n : ℤ) =
      ((n : ℤ) + 2) * Nat.fib (n + 4) + ((n : ℤ) - 1) * Nat.fib (n + 2) := by
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 =>
      rw [show 2 * 0 + 1 = 1 from rfl, mdTilingCount_one_zero]
      decide
    | 1 =>
      rw [show 2 * 1 + 1 = 3 from rfl, mdTilingCount_three_one]
      decide
    | k + 2 =>
      have hrec := congrArg (fun x : ℕ ↦ (5 : ℤ) * x) (mdTilingCount_two_mul_add_one_step k)
      rw [Nat.cast_add, Nat.cast_add, mul_add (5 : ℤ), mul_add (5 : ℤ),
        ih (k + 1) (by omega), ih k (by omega)] at hrec
      rw [hrec, show k + 1 + 4 = k + 5 by omega, show k + 1 + 2 = k + 3 by omega,
        show k + 2 + 4 = k + 6 by omega, show k + 2 + 2 = k + 4 by omega,
        Nat.fib_add_two (n := k + 4), Nat.fib_add_two (n := k + 3), Nat.fib_add_two (n := k + 2)]
      push_cast
      ring

/-- Refutation of the unshifted binomial sum printed on line 570 of `arXiv:2203.11761v1`:
at `n = 1`, `mdTilingCount 3 1 = 3`, whereas `∑ m ∈ Finset.range 1, ... = 1`. -/
theorem not_mdTilingCount_two_mul_add_one_eq_paper_sum :
    ¬ (∀ n : ℕ, 1 ≤ n →
        mdTilingCount (2 * n + 1) n =
          ∑ m ∈ Finset.range n, (n - m).choose m * (n - m).choose 1) := by
  intro h; have h1 := h 1 le_rfl
  rw [show 2 * 1 + 1 = 3 from rfl, mdTilingCount_three_one] at h1
  revert h1; decide

/-! ### 6. Closed Binomial Sum Formula and Shifted Tetranacci Double Sum -/

private def cBinom (z a : ℤ) : ℕ :=
  if 0 ≤ z ∧ 0 ≤ a then z.toNat.choose a.toNat else 0

private lemma cBinom_of_neg_left {z : ℤ} (hz : z < 0) (a : ℤ) : cBinom z a = 0 := by
  simp [cBinom, not_le.mpr hz]

private lemma cBinom_of_neg_right (z : ℤ) {a : ℤ} (ha : a < 0) : cBinom z a = 0 := by
  simp [cBinom, not_le.mpr ha]

private lemma cBinom_pascal {z a : ℤ} (hne : ¬ (z = 0 ∧ a = 0)) :
    cBinom z a = cBinom (z - 1) a + cBinom (z - 1) (a - 1) := by
  by_cases hz : z < 0
  · rw [cBinom_of_neg_left hz, cBinom_of_neg_left (by omega), cBinom_of_neg_left (by omega)]
  · obtain ⟨r, hr⟩ : ∃ r : ℕ, z = r := ⟨z.toNat, by omega⟩
    subst hr
    cases r with
    | zero =>
      rw [Nat.cast_zero, cBinom_of_neg_left (z := 0 - 1) (by omega),
        cBinom_of_neg_left (z := 0 - 1) (by omega), Nat.add_zero]
      by_cases ha : 0 ≤ a
      · have hne0 : a ≠ 0 := fun ha0 ↦ hne ⟨rfl, ha0⟩
        have hpos : 0 < a.toNat := by omega
        simp only [cBinom, le_refl, ha, and_self, ite_true]
        exact Nat.choose_eq_zero_of_lt hpos
      · exact cBinom_of_neg_right _ (not_le.mp ha)
    | succ r =>
      clear hne hz
      by_cases ha : a < 0
      · rw [cBinom_of_neg_right _ ha, cBinom_of_neg_right _ ha,
          cBinom_of_neg_right _ (a := a - 1) (by omega)]
      · obtain ⟨b, hb⟩ : ∃ b : ℕ, a = b := ⟨a.toNat, by omega⟩
        subst hb; clear ha
        have hr1 : ((r + 1 : ℕ) : ℤ) - 1 = (r : ℤ) := by omega
        cases b with
        | zero =>
          rw [hr1, Nat.cast_zero, cBinom_of_neg_right _ (a := 0 - 1) (by omega), Nat.add_zero]
          simp only [cBinom, Int.natCast_nonneg, le_refl, and_self, ite_true,
            Int.toNat_natCast, Int.toNat_zero, Nat.choose_zero_right]
        | succ b =>
          rw [hr1, show ((b + 1 : ℕ) : ℤ) - 1 = (b : ℤ) by omega]
          simp only [cBinom, Int.natCast_nonneg, and_self, ite_true, Int.toNat_natCast]
          rw [Nat.choose_succ_succ, Nat.add_comm]

private lemma cBinom_mul_step {z k m : ℤ} (hk : 1 ≤ k) :
    cBinom z m * cBinom z (k - m) =
      cBinom (z - 1) m * cBinom (z - 1) (k - m) +
        cBinom (z - 1) m * cBinom (z - 1) (k - m - 1) +
        cBinom (z - 1) (m - 1) * cBinom (z - 1) (k - m) +
        cBinom (z - 1) (m - 1) * cBinom (z - 1) (k - m - 1) := by
  by_cases hz : z = 0
  · subst hz
    simp only [cBinom_of_neg_left (z := 0 - 1) (by omega), mul_zero, add_zero]
    by_cases hm : m = 0
    · subst hm
      have hkm : cBinom 0 (k - 0) = 0 := by
        rw [sub_zero]
        simp only [cBinom, le_refl, show 0 ≤ k by omega, and_self, ite_true]
        exact Nat.choose_eq_zero_of_lt (by omega)
      rw [hkm, mul_zero]
    · rw [cBinom_pascal (z := 0) (a := m) (by tauto),
        cBinom_of_neg_left (z := 0 - 1) (by omega),
        cBinom_of_neg_left (z := 0 - 1) (by omega), Nat.add_zero, zero_mul]
  · rw [cBinom_pascal (z := z) (a := m) (by tauto),
      cBinom_pascal (z := z) (a := k - m) (by tauto)]
    ring

private def binomSumFormula (n k : ℕ) : ℕ :=
  ∑ m ∈ Finset.range (k + 1),
    cBinom ((n : ℤ) - k - m) m * cBinom ((n : ℤ) - k - m) ((k : ℤ) - m)

private lemma binomSumFormula_eq_nat_sum (n k : ℕ) :
    binomSumFormula n k =
      ∑ m ∈ Finset.range (k + 1), (n - k - m).choose m * (n - k - m).choose (k - m) := by
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_range] at hm
  by_cases hkm : k + m ≤ n
  · have hz : ((n : ℤ) - k - m) = ((n - k - m : ℕ) : ℤ) := by omega
    have ha : ((k : ℤ) - m) = ((k - m : ℕ) : ℤ) := by omega
    rw [hz, ha]
    simp [cBinom]
  · have hsub0 : n - k - m = 0 := by omega
    rw [cBinom_of_neg_left (z := (n : ℤ) - k - m) (by omega), zero_mul, hsub0]
    by_cases hm0 : m = 0
    · subst hm0
      have hkpos : 0 < k := by omega
      rw [Nat.sub_zero, Nat.choose_eq_zero_of_lt hkpos, mul_zero]
    · rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hm0), zero_mul]

private lemma binomSumFormula_recurrence {n k : ℕ} (hn : 4 ≤ n) (hk : 2 ≤ k) :
    binomSumFormula n k =
      binomSumFormula (n - 1) k + binomSumFormula (n - 2) (k - 1) +
        binomSumFormula (n - 3) (k - 1) + binomSumFormula (n - 4) (k - 2) := by
  unfold binomSumFormula
  have hterm : ∀ m ∈ Finset.range (k + 1),
      cBinom ((n : ℤ) - k - m) m * cBinom ((n : ℤ) - k - m) ((k : ℤ) - m) =
        cBinom ((n : ℤ) - k - m - 1) m * cBinom ((n : ℤ) - k - m - 1) ((k : ℤ) - m) +
          cBinom ((n : ℤ) - k - m - 1) m * cBinom ((n : ℤ) - k - m - 1) ((k : ℤ) - m - 1) +
          cBinom ((n : ℤ) - k - m - 1) ((m : ℤ) - 1) * cBinom ((n : ℤ) - k - m - 1) ((k : ℤ) - m) +
          cBinom ((n : ℤ) - k - m - 1) ((m : ℤ) - 1) *
            cBinom ((n : ℤ) - k - m - 1) ((k : ℤ) - m - 1) :=
    fun m _ ↦ cBinom_mul_step (k := k) (by omega)
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib]
  have hs1 : ∑ m ∈ Finset.range (k + 1),
      cBinom ((n : ℤ) - k - m - 1) m * cBinom ((n : ℤ) - k - m - 1) ((k : ℤ) - m) =
      ∑ m ∈ Finset.range (k + 1),
        cBinom (((n - 1 : ℕ) : ℤ) - k - m) m *
          cBinom (((n - 1 : ℕ) : ℤ) - k - m) ((k : ℤ) - m) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [show ((n - 1 : ℕ) : ℤ) - k - m = (n : ℤ) - k - m - 1 by omega]
  have hs2 : ∑ m ∈ Finset.range (k + 1),
      cBinom ((n : ℤ) - k - m - 1) m * cBinom ((n : ℤ) - k - m - 1) ((k : ℤ) - m - 1) =
      ∑ m ∈ Finset.range (k - 1 + 1),
        cBinom (((n - 2 : ℕ) : ℤ) - (k - 1 : ℕ) - m) m *
          cBinom (((n - 2 : ℕ) : ℤ) - (k - 1 : ℕ) - m) (((k - 1 : ℕ) : ℤ) - m) := by
    rw [Finset.sum_range_succ, cBinom_of_neg_right _ (a := (k : ℤ) - k - 1) (by omega),
      mul_zero, Nat.add_zero, show k - 1 + 1 = k by omega]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [show ((n - 2 : ℕ) : ℤ) - (k - 1 : ℕ) - m = (n : ℤ) - k - m - 1 by omega,
      show ((k - 1 : ℕ) : ℤ) - m = (k : ℤ) - m - 1 by omega]
  have hs3 : ∑ m ∈ Finset.range (k + 1),
      cBinom ((n : ℤ) - k - m - 1) ((m : ℤ) - 1) * cBinom ((n : ℤ) - k - m - 1) ((k : ℤ) - m) =
      ∑ j ∈ Finset.range (k - 1 + 1),
        cBinom (((n - 3 : ℕ) : ℤ) - (k - 1 : ℕ) - j) j *
          cBinom (((n - 3 : ℕ) : ℤ) - (k - 1 : ℕ) - j) (((k - 1 : ℕ) : ℤ) - j) := by
    rw [Finset.sum_range_succ', cBinom_of_neg_right _ (a := ((0 : ℕ) : ℤ) - 1) (by omega),
      zero_mul, Nat.add_zero, show k - 1 + 1 = k by omega]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show ((n - 3 : ℕ) : ℤ) - (k - 1 : ℕ) - j = (n : ℤ) - k - (j + 1 : ℕ) - 1 by omega,
      show ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) by omega,
      show ((k - 1 : ℕ) : ℤ) - j = (k : ℤ) - (j + 1 : ℕ) by omega]
  have hs4 : ∑ m ∈ Finset.range (k + 1),
      cBinom ((n : ℤ) - k - m - 1) ((m : ℤ) - 1) *
        cBinom ((n : ℤ) - k - m - 1) ((k : ℤ) - m - 1) =
      ∑ j ∈ Finset.range (k - 2 + 1),
        cBinom (((n - 4 : ℕ) : ℤ) - (k - 2 : ℕ) - j) j *
          cBinom (((n - 4 : ℕ) : ℤ) - (k - 2 : ℕ) - j) (((k - 2 : ℕ) : ℤ) - j) := by
    rw [Finset.sum_range_succ', cBinom_of_neg_right _ (a := ((0 : ℕ) : ℤ) - 1) (by omega),
      zero_mul, Nat.add_zero]
    have hk_eq : Finset.range k = Finset.range ((k - 2 + 1) + 1) := by
      congr 1; omega
    rw [hk_eq, Finset.sum_range_succ,
      cBinom_of_neg_right _ (a := (k : ℤ) - ((k - 2 + 1) + 1 : ℕ) - 1) (by omega),
      mul_zero, Nat.add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show ((n - 4 : ℕ) : ℤ) - (k - 2 : ℕ) - j = (n : ℤ) - k - (j + 1 : ℕ) - 1 by omega,
      show ((k - 2 : ℕ) : ℤ) - j = (k : ℤ) - (j + 1 : ℕ) - 1 by omega,
      show ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) by omega]
  rw [hs1, hs2, hs3, hs4]

/-- Closed binomial sum formula for `mdTilingCount n k`, valid unconditionally for all `n k : ℕ`:
$c_{n,k} = \sum_{m=0}^{k} \binom{n - k - m}{m} \binom{n - k - m}{k - m}$. -/
theorem mdTilingCount_eq_sum_choose_sub (n k : ℕ) :
    mdTilingCount n k =
      ∑ m ∈ Finset.range (k + 1), (n - k - m).choose m * (n - k - m).choose (k - m) := by
  rw [← binomSumFormula_eq_nat_sum]
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    by_cases hk0 : k = 0
    · subst hk0; rw [mdTilingCount_zero_right, binomSumFormula_eq_nat_sum]; simp
    · by_cases hk1 : k = 1
      · subst hk1
        rw [binomSumFormula_eq_nat_sum, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.range_zero, Finset.sum_empty]
        match n with
        | 0 => simp [mdTilingCount_eq_zero_of_lt (n := 0) (k := 1) (by omega)]
        | 1 => simp [mdTilingCount_eq_zero_of_lt (n := 1) (k := 1) (by omega)]
        | m + 2 =>
          rw [mdTilingCount_add_two_one]
          simp only [Nat.sub_zero, Nat.sub_self, Nat.choose_zero_right, Nat.choose_one_right]
          omega
      · have hk2 : 2 ≤ k := by omega
        by_cases hn4 : n < 4
        · rw [mdTilingCount_eq_zero_of_lt (by omega), binomSumFormula_eq_nat_sum]; symm
          refine Finset.sum_eq_zero fun m hm ↦ ?_
          rw [Finset.mem_range] at hm
          by_cases hkm : k + m ≤ n
          · rw [Nat.choose_eq_zero_of_lt (show n - k - m < k - m by omega), mul_zero]
          · rw [show n - k - m = 0 by omega]
            by_cases hm0 : m = 0
            · subst hm0
              rw [Nat.sub_zero, Nat.choose_eq_zero_of_lt (n := 0) (k := k) (by omega), mul_zero]
            · rw [Nat.choose_eq_zero_of_lt (n := 0) (k := m) (Nat.pos_of_ne_zero hm0), zero_mul]
        · push Not at hn4
          rw [mdTilingCount_recurrence hn4 hk2, binomSumFormula_recurrence hn4 hk2,
            ih (n - 1) (by omega), ih (n - 2) (by omega), ih (n - 3) (by omega),
            ih (n - 4) (by omega)]

/-- Closed binomial sum formula for `mdTilingCount n k` when `2 * k ≤ n`:
$c_{n,k} = \sum_{m=0}^{k} \binom{n - k - m}{m} \binom{n - k - m}{n - 2k}$. -/
theorem mdTilingCount_eq_sum_choose {n k : ℕ} (hk : 2 * k ≤ n) :
    mdTilingCount n k =
      ∑ m ∈ Finset.range (k + 1), (n - k - m).choose m * (n - k - m).choose (n - 2 * k) := by
  rw [mdTilingCount_eq_sum_choose_sub]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_range] at hm
  rw [← show (n - k - m) - (k - m) = n - 2 * k by omega, Nat.choose_symm (by omega)]

/-- Repaired binomial sum formula for the first descending subdiagonal $c_{2n+1,n}$:
$c_{2n+1,n} = \sum_{m=0}^{n} \binom{n + 1 - m}{m} \binom{n + 1 - m}{1}$. -/
theorem mdTilingCount_two_mul_add_one_eq_sum_choose (n : ℕ) :
    mdTilingCount (2 * n + 1) n =
      ∑ m ∈ Finset.range (n + 1), (n + 1 - m).choose m * (n + 1 - m).choose 1 := by
  rw [mdTilingCount_eq_sum_choose (by omega)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [show 2 * n + 1 - n - m = n + 1 - m by omega, show 2 * n + 1 - 2 * n = 1 by omega]

/-- Double binomial sum identity for the shifted tetranacci numbers $Q_{n+3}$:
$Q_{n+3} = \sum_{k=0}^{\lfloor n/2 \rfloor} \sum_{m=0}^{k}
\binom{n - k - m}{m} \binom{n - k - m}{n - 2k}$. -/
theorem tetranacci_add_three_eq_sum (n : ℕ) :
    tetranacci (n + 3) =
      ∑ k ∈ Finset.range (n / 2 + 1),
        ∑ m ∈ Finset.range (k + 1), (n - k - m).choose m * (n - k - m).choose (n - 2 * k) := by
  rw [← sum_mdTilingCount_eq_tetranacci]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk; exact mdTilingCount_eq_sum_choose (by omega)

end Papers.arxiv_2203_11761
