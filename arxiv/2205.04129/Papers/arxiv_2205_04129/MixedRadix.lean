module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Karpiński, Marek Piotrów, "Reusing
   Comparator Networks in Pseudo-Boolean Encodings", arXiv:2205.04129,
   https://arxiv.org/abs/2205.04129, DOI: https://doi.org/10.1109/ICTAI56018.2022.00117.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_04129.ComparatorNetworks
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Range

/-!
# Mixed Radix Base Technique and Sorter Reuse (Section 2.3 and Section 3 Example)

This module formalizes Subsection 2.3 (`\ref{ssec:mix}`, `main.tex:406-483`) and the motivating
comparator-network reuse example in Section 3 (`main.tex:490-520`) of Karpiński and Piotrów
(`arXiv:2205.04129`):

## Main definitions

* `Papers.arxiv_2205_04129.MixedRadixBase`: a finite mixed radix base `B = ⟨r_0, …, r_{m-1}⟩`
  of positive integers, together with positional weights `weight` (`w_0 = 1`, `w_{i+1} = w_i r_i`),
  value evaluation `evalDigits`, and canonical decomposition `decompose`.
* `Papers.arxiv_2205_04129.carrySubseq`: extraction of the carry digits `(b_r, b_{2r}, …)` from
  a sorted binary sequence (`main.tex:464-468`).
* `Papers.arxiv_2205_04129.mixedRadixChain`: interconnected comparator sorting networks encoding
  the unary digit sums and carries of a Pseudo-Boolean constraint in base `B`.

## Main results

* `MixedRadixBase.evalDigits_decompose`: canonical mixed-radix decomposition evaluates to the
  original natural number.
* `mixedRadix_example_164`: `⟨2, 4, 10⟩_{⟨3, 5⟩} = 164` (`main.tex:422-423`).
* `carrySubseq_spec`: for any sorted binary sequence `b` and `r ≥ 1`, `carrySubseq r b` is sorted
  and contains exactly `⌊|b|_1 / r⌋` ones (`main.tex:464-467`).
* `mixedRadixChain_lt_iff`: the interconnected sorter chain satisfies the normalized PB-constraint
  `< K * w_m` iff the top sorter has fewer than `K` ones (i.e., its `K`-th output wire is `false`,
  `main.tex:479-482`).
* `example_mixedRadix_psi` (`main.tex:434-482`) and `example_reuse_sorter` (`main.tex:490-520`):
  formalizations of the paper's worked PB-encoding and comparator-reuse examples.
-/

public section

namespace Papers.arxiv_2205_04129

/-! ### Mixed radix base system (`main.tex:414-423`) -/

/-- A mixed radix base `B = ⟨r_0, …, r_{m-1}⟩` consisting of positive integer radices
(`main.tex:418-419`). -/
@[ext]
structure MixedRadixBase where
  /-- The sequence of positive radices `⟨r_0, …, r_{m-1}⟩`. -/
  radices : List ℕ
  /-- Every radix is positive. -/
  pos : ∀ r ∈ radices, 0 < r

namespace MixedRadixBase

/-- The positional weight `w_i` defined recursively by `w_0 = 1` and `w_{i+1} = w_i * r_i`
(`main.tex:421`). -/
def weight (B : MixedRadixBase) : ℕ → ℕ
  | 0 => 1
  | i + 1 => weight B i * B.radices.getD i 1

@[simp]
theorem weight_zero (B : MixedRadixBase) : B.weight 0 = 1 := by rfl

@[simp]
theorem weight_succ (B : MixedRadixBase) (i : ℕ) :
    B.weight (i + 1) = B.weight i * B.radices.getD i 1 := by rfl

theorem radix_pos (B : MixedRadixBase) (i : ℕ) : 0 < B.radices.getD i 1 := by
  by_cases hi : i < B.radices.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact B.pos _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (le_of_not_gt hi)]
    exact Nat.one_pos

theorem weight_pos (B : MixedRadixBase) (i : ℕ) : 0 < B.weight i := by
  induction i with
  | zero => exact Nat.one_pos
  | succ i ih =>
    rw [weight_succ]
    exact Nat.mul_pos ih (B.radix_pos i)

/-- The integer value `∑ i, d_i * w_i` represented by digit sequence `digits` in base `B`
(`main.tex:420-421`). -/
def evalDigits (B : MixedRadixBase) (digits : List ℕ) : ℕ :=
  ∑ i ∈ Finset.range digits.length, digits.getD i 0 * B.weight i

private def decomposeAux : List ℕ → ℕ → List ℕ
  | [], a => [a]
  | r :: rs, a => (a % r) :: decomposeAux rs (a / r)

/-- Canonical digit representation of a natural number `a` in mixed radix base `B`, producing
`B.radices.length + 1` digits. -/
def decompose (B : MixedRadixBase) (a : ℕ) : List ℕ :=
  decomposeAux B.radices a

private theorem decomposeAux_length (rs : List ℕ) (a : ℕ) :
    (decomposeAux rs a).length = rs.length + 1 := by
  induction rs generalizing a with
  | nil => rfl
  | cons r rs ih => simp [decomposeAux, ih]

theorem decompose_length (B : MixedRadixBase) (a : ℕ) :
    (B.decompose a).length = B.radices.length + 1 :=
  decomposeAux_length B.radices a

private theorem eval_decomposeAux (rs : List ℕ) (hpos : ∀ r ∈ rs, 0 < r) (a : ℕ) :
    ∑ i ∈ Finset.range (decomposeAux rs a).length,
      (decomposeAux rs a).getD i 0 * (⟨rs, hpos⟩ : MixedRadixBase).weight i = a := by
  induction rs generalizing a with
  | nil =>
    simp [decomposeAux]
  | cons r rs ih =>
    have hr : 0 < r := hpos r List.mem_cons_self
    have hrs : ∀ x ∈ rs, 0 < x := fun x hx => hpos x (List.mem_cons_of_mem r hx)
    have hlen : (decomposeAux (r :: rs) a).length = (decomposeAux rs (a / r)).length + 1 := by
      simp [decomposeAux]
    rw [hlen, Finset.sum_range_succ']
    have h0 : (decomposeAux (r :: rs) a).getD 0 0 *
        (⟨r :: rs, hpos⟩ : MixedRadixBase).weight 0 = a % r := by
      simp [decomposeAux]
    rw [h0]
    have hweight : ∀ k, (⟨r :: rs, hpos⟩ : MixedRadixBase).weight (k + 1) =
        r * (⟨rs, hrs⟩ : MixedRadixBase).weight k := by
      intro k
      induction k with
      | zero => simp [weight]
      | succ k ihk =>
        rw [weight_succ, ihk, weight_succ]
        simp only [List.getD_cons_succ, Nat.mul_assoc]
    have htail :
        ∑ k ∈ Finset.range (decomposeAux rs (a / r)).length,
          (decomposeAux (r :: rs) a).getD (k + 1) 0 *
            (⟨r :: rs, hpos⟩ : MixedRadixBase).weight (k + 1) =
        r * ∑ k ∈ Finset.range (decomposeAux rs (a / r)).length,
          (decomposeAux rs (a / r)).getD k 0 * (⟨rs, hrs⟩ : MixedRadixBase).weight k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hweight k]
      simp only [decomposeAux, List.getD_cons_succ]
      rw [Nat.mul_left_comm]
    rw [htail, ih hrs (a / r)]
    have hdiv := Nat.div_add_mod a r
    omega

/-- Evaluating the canonical mixed-radix decomposition recovers `a`. -/
theorem evalDigits_decompose (B : MixedRadixBase) (a : ℕ) :
    B.evalDigits (B.decompose a) = a := by
  rcases B with ⟨rs, hpos⟩
  exact eval_decomposeAux rs hpos a

end MixedRadixBase

/-- Example (`main.tex:422-423`): in base `B = ⟨3, 5⟩`, weights are `⟨1, 3, 15⟩` and
`⟨2, 4, 10⟩_B = 2 * 1 + 4 * 3 + 10 * 15 = 164`. -/
theorem mixedRadix_example_164 :
    let B : MixedRadixBase := ⟨[3, 5], by simp⟩
    B.weight 0 = 1 ∧ B.weight 1 = 3 ∧ B.weight 2 = 15 ∧ B.evalDigits [2, 4, 10] = 164 := by
  decide

/-! ### Carry extraction from a sorted binary sequence (`main.tex:464-468`) -/

/-- Extract every `r`-th output wire `(b_r, b_{2r}, b_{3r}, …)` (1-indexed, i.e., 0-indexed
`(q + 1) * r - 1` for `0 ≤ q < |b| / r`) from a binary sequence `b` (`main.tex:466`). -/
def carrySubseq (r : ℕ) (b : BinSeq) : BinSeq :=
  if r = 0 then []
  else (List.range (b.length / r)).map fun q => b.getD ((q + 1) * r - 1) false

/-- Carry observation (`main.tex:464-467`): if a binary sequence `b` is sorted and contains `d`
ones, then for every `r ≥ 1`, the carry subsequence `(b_r, b_{2r}, b_{3r}, …)` is sorted and
contains exactly `⌊d / r⌋` ones. -/
theorem carrySubseq_spec {b : BinSeq} (hb : IsSorted b) {r : ℕ} (hr : 0 < r) :
    IsSorted (carrySubseq r b) ∧ (carrySubseq r b).count true = b.count true / r := by
  have hr0 : r ≠ 0 := Nat.ne_of_gt hr
  have hd_le : b.count true ≤ b.length := List.count_le_length
  have hdiv_le : b.count true / r ≤ b.length / r := Nat.div_le_div_right hd_le
  have hrep : carrySubseq r b =
      List.replicate (b.count true / r) true ++
        List.replicate (b.length / r - b.count true / r) false := by
    refine List.ext_getElem ?_ fun q hq1 hq2 => ?_
    · simp only [carrySubseq, hr0, ↓reduceIte, List.length_map, List.length_range,
        List.length_append, List.length_replicate]
      omega
    · have hq_lt : q < b.length / r := by
        simpa [carrySubseq, hr0] using hq1
      have hidx_lt : (q + 1) * r - 1 < b.length := by
        have hmul : (q + 1) * r ≤ (b.length / r) * r := Nat.mul_le_mul_right r hq_lt
        have hle : (b.length / r) * r ≤ b.length := Nat.div_mul_le_self b.length r
        have hpos : 0 < (q + 1) * r := Nat.mul_pos (Nat.succ_pos q) hr
        omega
      have hlhs : (carrySubseq r b)[q] = b[(q + 1) * r - 1]'hidx_lt := by
        simp only [carrySubseq, hr0, ↓reduceIte, List.getElem_map, List.getElem_range]
        exact List.getD_eq_getElem b false hidx_lt
      have htrue_iff : b[(q + 1) * r - 1]'hidx_lt = true ↔ q < b.count true / r := by
        rw [hb.getElem_eq_true_iff hidx_lt]
        have hpos : 0 < (q + 1) * r := Nat.mul_pos (Nat.succ_pos q) hr
        constructor
        · intro hlt
          have hle : (q + 1) * r ≤ b.count true := by omega
          have hdiv := Nat.le_div_iff_mul_le hr |>.mpr hle
          omega
        · intro hqdiv
          have hq1_le : q + 1 ≤ b.count true / r := hqdiv
          have hmul : (q + 1) * r ≤ b.count true := (Nat.le_div_iff_mul_le hr).mp hq1_le
          omega
      rw [hlhs]
      by_cases hlt : q < b.count true / r
      · rw [List.getElem_append_left (by simp [hlt]), List.getElem_replicate]
        exact htrue_iff.mpr hlt
      · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
        exact Bool.eq_false_iff.mpr fun ht => hlt (htrue_iff.mp ht)
  rw [hrep]
  refine ⟨isSorted_replicate_append _ _, ?_⟩
  rw [List.count_append, List.count_replicate_self, List.count_replicate]
  simp

/-! ### Interconnected sorting-network chain for mixed-radix PB encoding (`main.tex:456-482`) -/

/-- Run the interconnected sorting networks for levels `0, …, i` in mixed radix base `B` on unary
digit inputs `rawInputs : ℕ → BinSeq`, feeding `carrySubseq (r_j)` from level `j` into level
`j + 1` (`main.tex:460-469`). -/
def mixedRadixChain (B : MixedRadixBase) (rawInputs : ℕ → BinSeq) : ℕ → BinSeq
  | 0 =>
    let inp := rawInputs 0
    (selectTopKNet inp.length inp.length).evalList inp rfl
  | i + 1 =>
    let carry := carrySubseq (B.radices.getD i 1) (mixedRadixChain B rawInputs i)
    let inp := rawInputs (i + 1) ++ carry
    (selectTopKNet inp.length inp.length).evalList inp rfl

theorem mixedRadixChain_isSorted (B : MixedRadixBase) (rawInputs : ℕ → BinSeq) (i : ℕ) :
    IsSorted (mixedRadixChain B rawInputs i) := by
  cases i with
  | zero =>
    unfold mixedRadixChain
    exact (isTopKSorted_of_length_le (by simp)).mp
      (selectTopKNet_evalList_isTopKSorted _ _ _ rfl)
  | succ i =>
    unfold mixedRadixChain
    exact (isTopKSorted_of_length_le (by simp)).mp
      (selectTopKNet_evalList_isTopKSorted _ _ _ rfl)

theorem mixedRadixChain_count_zero (B : MixedRadixBase) (rawInputs : ℕ → BinSeq) :
    (mixedRadixChain B rawInputs 0).count true = (rawInputs 0).count true := by
  unfold mixedRadixChain
  exact ((selectTopKNet _ _).evalList_perm _ rfl).count_eq true

theorem mixedRadixChain_count_succ (B : MixedRadixBase) (rawInputs : ℕ → BinSeq) (i : ℕ) :
    (mixedRadixChain B rawInputs (i + 1)).count true =
      (rawInputs (i + 1)).count true +
        (mixedRadixChain B rawInputs i).count true / B.radices.getD i 1 := by
  change ((selectTopKNet _ _).evalList
      (rawInputs (i + 1) ++ carrySubseq (B.radices.getD i 1) (mixedRadixChain B rawInputs i))
      rfl).count true = _
  rw [((selectTopKNet _ _).evalList_perm _ rfl).count_eq true, List.count_append]
  have hcarry := (carrySubseq_spec (mixedRadixChain_isSorted B rawInputs i) (B.radix_pos i)).2
  rw [hcarry]

/-- Value-preservation identity for the mixed-radix sorter chain: reducing each level `i < m`
modulo `r_i` and propagating carries `⌊d_i / r_i⌋` preserves the exact weighted sum
`∑_{i=0}^m |rawInputs i|_1 * w_i`. -/
theorem mixedRadixChain_value (B : MixedRadixBase) (rawInputs : ℕ → BinSeq) (m : ℕ) :
    (∑ i ∈ Finset.range m,
        ((mixedRadixChain B rawInputs i).count true % B.radices.getD i 1) * B.weight i) +
      (mixedRadixChain B rawInputs m).count true * B.weight m =
    ∑ i ∈ Finset.range (m + 1), (rawInputs i).count true * B.weight i := by
  induction m with
  | zero =>
    simp [mixedRadixChain_count_zero]
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mixedRadixChain_count_succ,
      Nat.add_mul, B.weight_succ m]
    set d := (mixedRadixChain B rawInputs m).count true
    set r := B.radices.getD m 1
    have hdiv : (d % r) * B.weight m + (d / r) * (B.weight m * r) = d * B.weight m := by
      have hdm : d % r + r * (d / r) = d := Nat.mod_add_div d r
      calc
        (d % r) * B.weight m + (d / r) * (B.weight m * r)
          = (d % r + r * (d / r)) * B.weight m := by
            rw [Nat.add_mul]
            congr 1
            rw [Nat.mul_comm (d / r) (B.weight m * r), Nat.mul_assoc,
              Nat.mul_comm (B.weight m) (r * (d / r))]
        _ = d * B.weight m := by rw [hdm]
    omega

/-- The lower remainder sum across levels `0, …, m - 1` is strictly smaller than `w_m`. -/
theorem mixedRadixChain_rem_lt (B : MixedRadixBase) (rawInputs : ℕ → BinSeq) (m : ℕ) :
    (∑ i ∈ Finset.range m,
        ((mixedRadixChain B rawInputs i).count true % B.radices.getD i 1) * B.weight i) <
      B.weight m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, B.weight_succ m]
    have hr : 0 < B.radices.getD m 1 := B.radix_pos m
    have hmod : (mixedRadixChain B rawInputs m).count true % B.radices.getD m 1 + 1 ≤
        B.radices.getD m 1 := Nat.mod_lt _ hr
    have hmul :
        ((mixedRadixChain B rawInputs m).count true % B.radices.getD m 1 + 1) * B.weight m ≤
          B.radices.getD m 1 * B.weight m := Nat.mul_le_mul_right _ hmod
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (B.radices.getD m 1) (B.weight m)] at hmul
    omega

/-- Main correctness theorem for mixed-radix PB encoding (`main.tex:479-482`): enforcing the
normalized constraint `LHS < K * w_m` (whose RHS has a single nonzero digit `K` at position `m`)
is equivalent to `(mixedRadixChain B rawInputs m).count true < K`, i.e., forcing the `K`-th output
wire of the top sorting network to `false`. -/
theorem mixedRadixChain_lt_iff (B : MixedRadixBase) (rawInputs : ℕ → BinSeq) (m K : ℕ) :
    (∑ i ∈ Finset.range (m + 1), (rawInputs i).count true * B.weight i) < K * B.weight m ↔
      (mixedRadixChain B rawInputs m).count true < K := by
  rw [← mixedRadixChain_value B rawInputs m]
  have hrem := mixedRadixChain_rem_lt B rawInputs m
  have hw := B.weight_pos m
  constructor
  · intro hlt
    by_contra hge
    have hle : K ≤ (mixedRadixChain B rawInputs m).count true := Nat.le_of_not_lt hge
    have hmul : K * B.weight m ≤ (mixedRadixChain B rawInputs m).count true * B.weight m :=
      Nat.mul_le_mul_right _ hle
    omega
  · intro hlt
    have hle : (mixedRadixChain B rawInputs m).count true + 1 ≤ K := hlt
    have hmul : ((mixedRadixChain B rawInputs m).count true + 1) * B.weight m ≤ K * B.weight m :=
      Nat.mul_le_mul_right _ hle
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega

/-- Singleton-clause enforcement (`main.tex:481`): when `1 ≤ K ≤ |(mixedRadixChain B rawInputs m)|`,
the normalized PB-constraint holds iff wire `K - 1` (1-indexed `K`-th output) of the top sorter is
`false`. -/
theorem mixedRadixChain_wire_false_iff (B : MixedRadixBase) (rawInputs : ℕ → BinSeq)
    (m K : ℕ) (hK1 : 1 ≤ K) (hKlen : K ≤ (mixedRadixChain B rawInputs m).length) :
    (∑ i ∈ Finset.range (m + 1), (rawInputs i).count true * B.weight i) < K * B.weight m ↔
      (mixedRadixChain B rawInputs m)[K - 1]'(by omega) = false := by
  rw [mixedRadixChain_lt_iff]
  have hsort := mixedRadixChain_isSorted B rawInputs m
  have htrue := hsort.getElem_eq_true_iff (i := K - 1) (by omega)
  rw [Bool.eq_false_iff, ne_eq, htrue]
  omega

/-! ### Worked PB-encoding example (`main.tex:434-482`) and reuse example (`main.tex:490-520`) -/

/-- Worked example from Section 2.3 (`main.tex:434-482`): the PB-constraint
`2x₁ + 2x₂ + 2x₃ + 2x₄ + 5x₅ + 18x₆ ≤ 22` is normalized by adding `13` to `< 36 = 2 * 18` in
base `B = ⟨2, 3, 3⟩` (weights `⟨1, 2, 6, 18⟩`), and holds iff the 4th sorter has fewer than 2 ones.
-/
theorem example_mixedRadix_psi (x : Fin 6 → Bool) :
    let B : MixedRadixBase := ⟨[2, 3, 3], by simp⟩
    let raw : ℕ → BinSeq := fun i =>
      match i with
      | 0 => [true, x 4]
      | 1 => [x 0, x 1, x 2, x 3, x 4, x 4]
      | 2 => [true, true]
      | 3 => [x 5]
      | _ => []
    let b2n : Bool → ℕ := fun b => if b then 1 else 0
    (2 * b2n (x 0) + 2 * b2n (x 1) + 2 * b2n (x 2) + 2 * b2n (x 3) +
        5 * b2n (x 4) + 18 * b2n (x 5) ≤ 22) ↔
      (mixedRadixChain B raw 3).count true < 2 := by
  intro B raw b2n
  have hiff := mixedRadixChain_lt_iff B raw 3 2
  rw [← hiff]
  have hsum :
      (∑ i ∈ Finset.range 4, (raw i).count true * B.weight i) =
        2 * b2n (x 0) + 2 * b2n (x 1) + 2 * b2n (x 2) + 2 * b2n (x 3) +
          5 * b2n (x 4) + 18 * b2n (x 5) + 13 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.zero_add]
    have hw0 : B.weight 0 = 1 := rfl
    have hw1 : B.weight 1 = 2 := rfl
    have hw2 : B.weight 2 = 6 := rfl
    have hw3 : B.weight 3 = 18 := rfl
    have hcons (b : Bool) (l : BinSeq) : (b :: l).count true = b2n b + l.count true := by
      cases b
      · simp [b2n]
      · simp [b2n, Nat.add_comm]
    have hraw0 : (raw 0).count true = 1 + b2n (x 4) := by
      change ([true, x 4] : BinSeq).count true = _
      rw [hcons, hcons, List.count_nil]
      rfl
    have hraw1 : (raw 1).count true =
        b2n (x 0) + b2n (x 1) + b2n (x 2) + b2n (x 3) + 2 * b2n (x 4) := by
      change ([x 0, x 1, x 2, x 3, x 4, x 4] : BinSeq).count true = _
      rw [hcons, hcons, hcons, hcons, hcons, hcons, List.count_nil]
      omega
    have hraw2 : (raw 2).count true = 2 := rfl
    have hraw3 : (raw 3).count true = b2n (x 5) := by
      change ([x 5] : BinSeq).count true = _
      rw [hcons, List.count_nil, Nat.add_zero]
    rw [hw0, hw1, hw2, hw3, hraw0, hraw1, hraw2, hraw3]
    omega
  have hw3 : 2 * B.weight 3 = 36 := rfl
  rw [hsum, hw3]
  omega

/-- Motivating reuse example from Section 3 (`main.tex:490-520`): reusing the sorted output of
`⟨x₁, x₂, x₃, x₄, x₅⟩` (from `φ: x₁ + x₂ + x₃ + x₄ + x₅ < 4`) by merging it with the sorted output
of `⟨x₅, c⟩` via any `FourWayMergerFamily` produces the exact same sorted sequence as sorting
`⟨x₁, x₂, x₃, x₄, x₅, x₅, c⟩` directly; moreover, when `φ` holds, the 4th and 5th wires of the
reused sorter output are `false`. -/
theorem example_reuse_sorter (M : FourWayMergerFamily)
    (x₁ x₂ x₃ x₄ x₅ c : Bool) :
    let s₁ := (selectTopKNet 5 5).evalList [x₁, x₂, x₃, x₄, x₅] rfl
    let s₂ := (selectTopKNet 2 2).evalList [x₅, c] rfl
    let merged := multiWayMerge M 7 [s₁, s₂]
    let direct := (selectTopKNet 7 7).evalList [x₁, x₂, x₃, x₄, x₅, x₅, c] rfl
    merged = direct ∧
      ([x₁, x₂, x₃, x₄, x₅].count true < 4 →
        s₁[3]'(by simp [s₁]) = false ∧ s₁[4]'(by simp [s₁]) = false) := by
  intro s₁ s₂ merged direct
  have hs₁_sort : IsSorted s₁ :=
    (isTopKSorted_of_length_le (by simp [s₁])).mp (selectTopKNet_evalList_isTopKSorted 5 5 _ rfl)
  have hs₂_sort : IsSorted s₂ :=
    (isTopKSorted_of_length_le (by simp [s₂])).mp (selectTopKNet_evalList_isTopKSorted 2 2 _ rfl)
  have hdirect_sort : IsSorted direct :=
    (isTopKSorted_of_length_le (by simp [direct])).mp
      (selectTopKNet_evalList_isTopKSorted 7 7 _ rfl)
  have htop : ∀ y ∈ [s₁, s₂], IsTopKSorted 7 y := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hs₁_sort.isTopKSorted 7
    · rcases List.mem_singleton.mp hy with rfl
      exact hs₂_sort.isTopKSorted 7
  have hmerged_perm_inputs : merged.Perm [x₁, x₂, x₃, x₄, x₅, x₅, c] := by
    have hp1 := multiWayMerge_perm M 7 [s₁, s₂] htop
    have hp2 : ([s₁, s₂]).flatten.Perm [x₁, x₂, x₃, x₄, x₅, x₅, c] := by
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
      exact ((selectTopKNet 5 5).evalList_perm _ rfl).append
        ((selectTopKNet 2 2).evalList_perm _ rfl)
    exact hp1.trans hp2
  have hmerged_len : merged.length = 7 := by
    rw [hmerged_perm_inputs.length_eq]
    rfl
  have hmerged_sort : IsSorted merged :=
    (isTopKSorted_of_length_le (by omega)).mp (multiWayMerge_isTopKSorted M 7 [s₁, s₂] htop)
  have hmerged_perm_direct : merged.Perm direct :=
    hmerged_perm_inputs.trans ((selectTopKNet 7 7).evalList_perm _ rfl).symm
  refine ⟨?_, ?_⟩
  · rw [(isSorted_iff_eq_replicate merged).mp hmerged_sort,
      (isSorted_iff_eq_replicate direct).mp hdirect_sort,
      hmerged_perm_direct.count_eq true, hmerged_perm_direct.length_eq]
  · intro hlt
    have hs₁_cnt : s₁.count true = [x₁, x₂, x₃, x₄, x₅].count true :=
      ((selectTopKNet 5 5).evalList_perm _ rfl).count_eq true
    constructor
    · rw [Bool.eq_false_iff, ne_eq, hs₁_sort.getElem_eq_true_iff (i := 3) (by simp [s₁]), hs₁_cnt]
      omega
    · rw [Bool.eq_false_iff, ne_eq, hs₁_sort.getElem_eq_true_iff (i := 4) (by simp [s₁]), hs₁_cnt]
      omega

end Papers.arxiv_2205_04129
