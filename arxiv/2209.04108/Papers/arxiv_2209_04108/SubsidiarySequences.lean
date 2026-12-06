module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Michael De Vlieger, Thomas Scheuerle, Rémy Sigrist, N. J. A. Sloane, and Walter Trump,
"The Binary Two-Up Sequence", arXiv:2209.04108 (v1), https://arxiv.org/abs/2209.04108.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Papers.arxiv_2209_04108.MainTheorem

/-!
# Subsidiary Sequences and Generating Functions (`Section 7`)

This module formalizes Section 7 of De Vlieger, Scheuerle, Sigrist, Sloane,
and Trump, *The Binary Two-Up Sequence* (`arXiv:2209.04108v1`), covering:

* `BinaryTwoUp.tauSeq` (`A354798`): the 1-indexed increasing sequence of indices of weight-`2`
  terms in `binaryTwoUp`, its first `19` values (`5, 9, 13, 15, 19, 21, 25, ...`), and its block
  entry formula `τ(2^(k + 2) - 1) = 12 * μ(2 * k) + 1` (`k ≥ 1`).
* `BinaryTwoUp.sigmaSeq` (`A354767`): the 1-indexed increasing sequence of indices of weight-`1`
  terms in `binaryTwoUp`.
* `BinaryTwoUp.omegaSeq` (`A355150`): the Hamming weight `(binaryTwoUp n).popcount`.
* `BinaryTwoUp.wt2LowerExp` (`A354773`) and `BinaryTwoUp.wt2UpperExp` (`A354774`): the exponents
  `e(i) < f(i)` in `binaryTwoUp (τ(i)) = 2 ^ e(i) + 2 ^ f(i)`.
* `BinaryTwoUp.theorem_7_1_generating_function_real` and
  `BinaryTwoUp.theorem_7_1_generating_function_powerSeries`: **Theorem 7.1 (repaired)**
  lacunary generating function `P(x) = ∑_{n ≥ 1} x ^ τ(n)`, together with the
  counterexamples `erratum_theorem_7_1_counterexample` and
  `erratum_theorem_7_1_series_counterexample` to the unamended `x ^ (12 * 2 ^ (k - 1) - 1)`
  factor in `A354169_11.tex`.
* `BinaryTwoUp.corollary_7_2_weight_one_gf`: **Corollary 7.2**
  lacunary generating function `∑_{n ≥ 1} x ^ σ(n) = x / (1 - x) - P(x)`.
* `BinaryTwoUp.corollary_7_3_weights_gf`: **Corollary 7.3**
  ordinary generating function `∑_{n ≥ 1} ω(n) x ^ n = x / (1 - x) + P(x)`.

## Source correspondence

* Section 7 (Theorem 7.1, Corollary 7.2, Corollary 7.3) — `tauSeq`, `sigmaSeq`, `omegaSeq`,
  `wt2LowerExp`, `wt2UpperExp`, `theorem_7_1_generating_function_real`,
  `theorem_7_1_generating_function_powerSeries`, `corollary_7_2_weight_one_gf`,
  `corollary_7_3_weights_gf`
-/

public section

namespace Papers.arxiv_2209_04108.BinaryTwoUp

/-! ### Weight-`2` and weight-`1` index sequences
(`A354798`, `A354767`, `A355150`, `A354773`, `A354774`) -/

/-- Predicate holding at `m : ℕ` iff `1 ≤ m` and `binaryTwoUp m` has Hamming weight `2`. -/
@[expose] def IsWeightTwoIndex (m : ℕ) : Prop :=
  1 ≤ m ∧ (binaryTwoUp m).popcount = 2

/-- Predicate holding at `m : ℕ` iff `1 ≤ m` and `binaryTwoUp m` has Hamming weight `1`. -/
@[expose] def IsWeightOneIndex (m : ℕ) : Prop :=
  1 ≤ m ∧ (binaryTwoUp m).popcount = 1

/-- Boolean decision procedure for `IsWeightTwoIndex` via the computable exponent-list mirror. -/
def isWeightTwoIndexBool (m : ℕ) : Bool :=
  decide (1 ≤ m ∧ (binaryTwoUpExps m).length = 2)

@[simp]
theorem isWeightTwoIndexBool_eq_true_iff {m : ℕ} :
    isWeightTwoIndexBool m = true ↔ IsWeightTwoIndex m := by
  simp [isWeightTwoIndexBool, IsWeightTwoIndex, popcount_binaryTwoUp_eq_length_exps]

instance instDecidablePredIsWeightTwoIndex : DecidablePred IsWeightTwoIndex := fun m ↦
  decidable_of_iff (isWeightTwoIndexBool m = true) isWeightTwoIndexBool_eq_true_iff

/-- Boolean decision procedure for `IsWeightOneIndex` via the computable exponent-list mirror. -/
def isWeightOneIndexBool (m : ℕ) : Bool :=
  decide (1 ≤ m ∧ (binaryTwoUpExps m).length = 1)

@[simp]
theorem isWeightOneIndexBool_eq_true_iff {m : ℕ} :
    isWeightOneIndexBool m = true ↔ IsWeightOneIndex m := by
  simp [isWeightOneIndexBool, IsWeightOneIndex, popcount_binaryTwoUp_eq_length_exps]

instance instDecidablePredIsWeightOneIndex : DecidablePred IsWeightOneIndex := fun m ↦
  decidable_of_iff (isWeightOneIndexBool m = true) isWeightOneIndexBool_eq_true_iff

/-- **OEIS `A354798`**: 1-indexed increasing sequence `τ(n)` (`n ≥ 1`) of indices of weight-`2`
terms in `binaryTwoUp` (totalized at `0` to `τ(1) = 5`). -/
noncomputable def tauSeq (n : ℕ) : ℕ :=
  Nat.nth IsWeightTwoIndex (n - 1)

/-- **OEIS `A354767`**: 1-indexed increasing sequence `σ(n)` (`n ≥ 1`) of indices of weight-`1`
terms in `binaryTwoUp` (totalized at `0` to `σ(1) = 1`). -/
noncomputable def sigmaSeq (n : ℕ) : ℕ :=
  Nat.nth IsWeightOneIndex (n - 1)

/-- **OEIS `A355150`**: Hamming weight `ω(n) = wt(a(n))` of `binaryTwoUp n`. -/
noncomputable def omegaSeq (n : ℕ) : ℕ :=
  (binaryTwoUp n).popcount

/-- **OEIS `A354774`**: larger exponent `f(i)` in `binaryTwoUp (τ(i)) = 2 ^ e(i) + 2 ^ f(i)`
(`e(i) < f(i)`). -/
noncomputable def wt2UpperExp (i : ℕ) : ℕ :=
  (binaryTwoUp (tauSeq i)).log2

/-- **OEIS `A354773`**: smaller exponent `e(i)` in `binaryTwoUp (τ(i)) = 2 ^ e(i) + 2 ^ f(i)`
(`e(i) < f(i)`). -/
noncomputable def wt2LowerExp (i : ℕ) : ℕ :=
  (binaryTwoUp (tauSeq i) - 2 ^ wt2UpperExp i).log2

/-- Infinitely many indices in `binaryTwoUp` have Hamming weight `2`. -/
theorem infinite_isWeightTwoIndex : {m : ℕ | IsWeightTwoIndex m}.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun N ↦ ?_
  rcases cor1_at_most_three_consecutive_weight_one (n := N + 5) (by omega) with h0 | h1 | h2 | h3
  · exact ⟨N + 5, ⟨by omega, h0⟩, by omega⟩
  · exact ⟨N + 6, ⟨by omega, h1⟩, by omega⟩
  · exact ⟨N + 7, ⟨by omega, h2⟩, by omega⟩
  · exact ⟨N + 8, ⟨by omega, h3⟩, by omega⟩

/-- Infinitely many indices in `binaryTwoUp` have Hamming weight `1`. -/
theorem infinite_isWeightOneIndex : {m : ℕ | IsWeightOneIndex m}.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun N ↦ ?_
  refine ⟨2 * (N + 1), ⟨by omega, ?_⟩, by omega⟩
  rcases cor1_weight_one_or_two (n := 2 * (N + 1)) (by omega) with h1 | h2
  · exact h1
  · obtain ⟨k, hk⟩ := cor1_weight_two_odd h2
    omega

/-- Every value `tauSeq n` is a weight-`2` index. -/
theorem tauSeq_mem (n : ℕ) : IsWeightTwoIndex (tauSeq n) :=
  Nat.nth_mem_of_infinite infinite_isWeightTwoIndex (n - 1)

/-- Every value `sigmaSeq n` is a weight-`1` index. -/
theorem sigmaSeq_mem (n : ℕ) : IsWeightOneIndex (sigmaSeq n) :=
  Nat.nth_mem_of_infinite infinite_isWeightOneIndex (n - 1)

/-- `tauSeq` is strictly increasing on `{n | 1 ≤ n}`. -/
theorem strictMonoOn_tauSeq : StrictMonoOn tauSeq (Set.Ici 1) := by
  intro a ha b hb hab
  have ha1 : 1 ≤ a := Set.mem_Ici.mp ha
  have hb1 : 1 ≤ b := Set.mem_Ici.mp hb
  exact Nat.nth_strictMono infinite_isWeightTwoIndex (by omega : a - 1 < b - 1)

/-- `sigmaSeq` is strictly increasing on `{n | 1 ≤ n}`. -/
theorem strictMonoOn_sigmaSeq : StrictMonoOn sigmaSeq (Set.Ici 1) := by
  intro a ha b hb hab
  have ha1 : 1 ≤ a := Set.mem_Ici.mp ha
  have hb1 : 1 ≤ b := Set.mem_Ici.mp hb
  exact Nat.nth_strictMono infinite_isWeightOneIndex (by omega : a - 1 < b - 1)

/-- Linear lower bound `n ≤ tauSeq (n + 1)`. -/
theorem le_tauSeq_succ (n : ℕ) : n ≤ tauSeq (n + 1) := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have hlt : tauSeq (n + 1) < tauSeq (n + 2) :=
      strictMonoOn_tauSeq (by simp) (by simp) (by omega)
    rw [show n + 1 + 1 = n + 2 by omega]
    omega

/-- Linear lower bound `n ≤ sigmaSeq (n + 1)`. -/
theorem le_sigmaSeq_succ (n : ℕ) : n ≤ sigmaSeq (n + 1) := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have hlt : sigmaSeq (n + 1) < sigmaSeq (n + 2) :=
      strictMonoOn_sigmaSeq (by simp) (by simp) (by omega)
    rw [show n + 1 + 1 = n + 2 by omega]
    omega

/-- Every positive integer `m ≥ 1` has either weight `1` (`IsWeightOneIndex m`) or weight `2`
(`IsWeightTwoIndex m`), and not both. -/
theorem isWeightOneIndex_xor_isWeightTwoIndex {m : ℕ} (hm : 1 ≤ m) :
    (IsWeightOneIndex m ∧ ¬ IsWeightTwoIndex m) ∨
      (IsWeightTwoIndex m ∧ ¬ IsWeightOneIndex m) := by
  rcases cor1_weight_one_or_two hm with h1 | h2
  · left; exact ⟨⟨hm, h1⟩, fun h ↦ by have := h.2; omega⟩
  · right; exact ⟨⟨hm, h2⟩, fun h ↦ by have := h.2; omega⟩

/-- Every weight-`2` term `binaryTwoUp (τ(i))` decomposes uniquely as `2 ^ e(i) + 2 ^ f(i)` with
`e(i) = wt2LowerExp i < f(i) = wt2UpperExp i` (`A354773`, `A354774`). -/
theorem wt2_decomposition (i : ℕ) :
    wt2LowerExp i < wt2UpperExp i ∧
      binaryTwoUp (tauSeq i) = 2 ^ wt2LowerExp i + 2 ^ wt2UpperExp i := by
  have hpop : (binaryTwoUp (tauSeq i)).popcount = 2 := (tauSeq_mem i).2
  have hcard : (Finset.equivBitIndices (binaryTwoUp (tauSeq i))).card = 2 := by
    rw [← Nat.popcount_def, hpop]
  obtain ⟨e, f, hef, hbits⟩ := Finset.card_eq_two.mp hcard
  wlog hlt : e < f generalizing e f
  · exact this f e hef.symm (by rwa [Finset.pair_comm]) (by omega)
  have hval : binaryTwoUp (tauSeq i) = 2 ^ e + 2 ^ f := by
    have hsum : (∑ j ∈ Finset.equivBitIndices (binaryTwoUp (tauSeq i)), 2 ^ j) =
        binaryTwoUp (tauSeq i) :=
      Finset.equivBitIndices.symm_apply_apply (binaryTwoUp (tauSeq i))
    rw [← hsum, hbits, Finset.sum_pair hef]
  have hf_eq : wt2UpperExp i = f := by
    rw [wt2UpperExp, hval, Nat.log2_eq_iff (by positivity)]
    have hp0 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
    have hp1 : 2 ^ e < 2 ^ f := Nat.pow_lt_pow_right (by decide : 1 < 2) hlt
    have hp2 : 2 ^ f + 2 ^ f = 2 ^ (f + 1) := by ring
    omega
  have he_eq : wt2LowerExp i = e := by
    rw [wt2LowerExp, hf_eq, hval, Nat.add_sub_cancel, Nat.log2_two_pow]
  rw [he_eq, hf_eq]
  exact ⟨hlt, hval⟩

/-! ### Exact block decomposition of weight-`2` indices -/

/-- Explicit list of weight-`2` indices in the initial `S` prefix (`1 ≤ m < 25`). -/
def weightTwoPrefixS : List ℕ := [5, 9, 13, 15, 19, 21]

/-- Explicit sorted list of weight-`2` indices inside a half-block `(V W)^m X U` starting at `s`
(`m = 2 ^ (k - 1) - 1`, `k ≥ 1`). -/
def weightTwoHalfBlock (k s : ℕ) : List ℕ :=
  (List.range (2 ^ (k - 1) - 1)).flatMap
      (fun q ↦ [s + 12 * q, s + 12 * q + 4, s + 12 * q + 6, s + 12 * q + 10]) ++
    [s + 12 * (2 ^ (k - 1) - 1), s + 12 * (2 ^ (k - 1) - 1) + 4,
      s + 12 * (2 ^ (k - 1) - 1) + 6, s + 12 * (2 ^ (k - 1) - 1) + 8]

/-- Explicit sorted list of weight-`2` indices inside block `R(k)` (`k ≥ 1`). -/
noncomputable def weightTwoBlockR (k : ℕ) : List ℕ :=
  weightTwoHalfBlock k (blockRStart k) ++
    weightTwoHalfBlock k (blockRStart k + 12 * 2 ^ (k - 1))

/-- Concatenated list of all weight-`2` indices in `S R(1) ... R(K)`. -/
noncomputable def weightTwoThroughBlock : ℕ → List ℕ
  | 0 => weightTwoPrefixS
  | K + 1 => weightTwoThroughBlock K ++ weightTwoBlockR (K + 1)

private theorem length_weightTwoHalfBlock {k s : ℕ} (hk : 1 ≤ k) :
    (weightTwoHalfBlock k s).length = 2 ^ (k + 1) := by
  have hpow : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
  have hlen_flat :
      ((List.range (2 ^ (k - 1) - 1)).flatMap
        (fun q ↦ [s + 12 * q, s + 12 * q + 4, s + 12 * q + 6, s + 12 * q + 10])).length =
        4 * (2 ^ (k - 1) - 1) := by
    induction (2 ^ (k - 1) - 1) with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih]
      simp; omega
  rw [weightTwoHalfBlock, List.length_append, hlen_flat]
  have hk_eq : k + 1 = (k - 1) + 2 := by omega
  rw [hk_eq, pow_add]
  simp; omega

private theorem length_weightTwoBlockR {k : ℕ} (hk : 1 ≤ k) :
    (weightTwoBlockR k).length = 2 ^ (k + 2) := by
  rw [weightTwoBlockR, List.length_append, length_weightTwoHalfBlock hk,
    length_weightTwoHalfBlock hk, show k + 2 = (k + 1) + 1 by omega, pow_succ]
  omega

private theorem length_weightTwoThroughBlock :
    ∀ K : ℕ, (weightTwoThroughBlock K).length = 2 ^ (K + 3) - 2
  | 0 => by simp [weightTwoThroughBlock, weightTwoPrefixS]
  | K + 1 => by
    rw [weightTwoThroughBlock, List.length_append, length_weightTwoThroughBlock K,
      length_weightTwoBlockR (by omega : 1 ≤ K + 1), show K + 1 + 2 = K + 3 by omega]
    have hpow : 4 ≤ 2 ^ (K + 3) := by
      calc 4 = 2 ^ 2 := rfl
        _ ≤ 2 ^ (K + 3) := Nat.pow_le_pow_right (by decide) (by omega)
    have hpow2 : 2 ^ (K + 1 + 3) = 2 * 2 ^ (K + 3) := by
      rw [show K + 1 + 3 = (K + 3) + 1 by omega, pow_succ]; ring
    omega

private theorem pairwise_weightTwoHalfBlock {k s : ℕ} (_hk : 1 ≤ k) :
    (weightTwoHalfBlock k s).Pairwise (· < ·) ∧
      ∀ x ∈ weightTwoHalfBlock k s, s ≤ x ∧ x < s + 12 * 2 ^ (k - 1) := by
  have hpow : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
  have hflat : ∀ m : ℕ,
      ((List.range m).flatMap
        (fun q ↦ [s + 12 * q, s + 12 * q + 4, s + 12 * q + 6, s + 12 * q + 10])).Pairwise
        (· < ·) ∧
      ∀ x ∈ (List.range m).flatMap
        (fun q ↦ [s + 12 * q, s + 12 * q + 4, s + 12 * q + 6, s + 12 * q + 10]),
        s ≤ x ∧ x < s + 12 * m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.pairwise_append]
      refine ⟨⟨ih.1, by simp, fun a ha b hb ↦ ?_⟩, fun x hx ↦ ?_⟩
      · have ha' := (ih.2 a ha).2
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hb
        omega
      · rw [List.mem_append] at hx
        rcases hx with hx | hx
        · have := ih.2 x hx; omega
        · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hx
          omega
  obtain ⟨hp1, hb1⟩ := hflat (2 ^ (k - 1) - 1)
  rw [weightTwoHalfBlock, List.pairwise_append]
  refine ⟨⟨hp1, by simp, fun a ha b hb ↦ ?_⟩, fun x hx ↦ ?_⟩
  · have ha' := (hb1 a ha).2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    omega
  · rw [List.mem_append] at hx
    rcases hx with hx | hx
    · have := hb1 x hx; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      omega

private theorem pairwise_weightTwoBlockR {k : ℕ} (hk : 1 ≤ k) :
    (weightTwoBlockR k).Pairwise (· < ·) ∧
      ∀ x ∈ weightTwoBlockR k, blockRStart k ≤ x ∧ x < blockRStart (k + 1) := by
  have hpow : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
  have hstep : blockRStart (k + 1) = blockRStart k + 12 * 2 ^ (k - 1) + 12 * 2 ^ (k - 1) := by
    rw [blockRStart_def, blockRStart_def, muSeq_two_mul (by omega), muSeq_two_mul (by omega)]
    have hpow2 : 2 ^ (k + 1) = 4 * 2 ^ (k - 1) := by
      rw [show k + 1 = (k - 1) + 2 by omega, pow_add]; ring
    have hpow1 : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega]
      rw [pow_add]; ring
    omega
  obtain ⟨hpL, hbL⟩ := pairwise_weightTwoHalfBlock (s := blockRStart k) hk
  obtain ⟨hpR, hbR⟩ := pairwise_weightTwoHalfBlock (s := blockRStart k + 12 * 2 ^ (k - 1)) hk
  rw [weightTwoBlockR, List.pairwise_append]
  refine ⟨⟨hpL, hpR, fun a ha b hb ↦ ?_⟩, fun x hx ↦ ?_⟩
  · have := (hbL a ha).2; have := (hbR b hb).1; omega
  · rw [List.mem_append] at hx
    rcases hx with hx | hx
    · have := hbL x hx; omega
    · have := hbR x hx; omega

private theorem pairwise_weightTwoThroughBlock :
    ∀ K : ℕ, (weightTwoThroughBlock K).Pairwise (· < ·) ∧
      ∀ x ∈ weightTwoThroughBlock K, 1 ≤ x ∧ x < blockRStart (K + 1)
  | 0 => by
    rw [weightTwoThroughBlock, weightTwoPrefixS, blockRStart_one]
    decide
  | K + 1 => by
    obtain ⟨hpK, hbK⟩ := pairwise_weightTwoThroughBlock K
    obtain ⟨hpR, hbR⟩ := pairwise_weightTwoBlockR (by omega : 1 ≤ K + 1)
    rw [weightTwoThroughBlock, List.pairwise_append]
    refine ⟨⟨hpK, hpR, fun a ha b hb ↦ ?_⟩, fun x hx ↦ ?_⟩
    · have := (hbK a ha).2; have := (hbR b hb).1; omega
    · rw [List.mem_append] at hx
      rcases hx with hx | hx
      · have := hbK x hx
        have hlt : blockRStart (K + 1) < blockRStart (K + 2) := by
          have hmem0 : blockRStart (K + 1) ∈ weightTwoBlockR (K + 1) := by
            rw [weightTwoBlockR, List.mem_append]
            left
            rw [weightTwoHalfBlock, List.mem_append]
            have hpowK : 1 ≤ 2 ^ K := Nat.one_le_two_pow
            rw [show K + 1 - 1 = K by omega]
            rcases Nat.eq_zero_or_pos (2 ^ K - 1) with hz | hpos
            · simp [hz]
            · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
              simp only [List.mem_flatMap, List.mem_range, List.mem_cons, Nat.left_eq_add,
                mul_eq_zero, OfNat.ofNat_ne_zero, false_or, List.not_mem_nil, or_false]
              left; exact ⟨0, by omega, Or.inl rfl⟩
          have hpair := (pairwise_weightTwoBlockR (by omega : 1 ≤ K + 1)).2 _ hmem0
          have hk2 : blockRStart (K + 1 + 1) = blockRStart (K + 2) := rfl
          rw [hk2] at hpair
          omega
        have hk2 : blockRStart (K + 1 + 1) = blockRStart (K + 2) := rfl
        rw [hk2]
        omega
      · have hmemR := hbR x hx
        have hpos : 1 ≤ blockRStart (K + 1) := by rw [blockRStart_def]; omega
        have hk2 : blockRStart (K + 1 + 1) = blockRStart (K + 2) := rfl
        rw [hk2] at hmemR ⊢
        omega

private theorem mem_weightTwoHalfBlock_iff_of_matches {k s m : ℕ} (_hk : 1 ≤ k) (hs : 1 ≤ s)
    (hm_lo : s ≤ m) (hm_hi : m < s + 12 * 2 ^ (k - 1))
    (hmatch : MatchesAtomWordAt s
      ((List.replicate (2 ^ (k - 1) - 1) [.V, .W]).flatten ++ [.X, .U])) :
    IsWeightTwoIndex m ↔ m ∈ weightTwoHalfBlock k s := by
  have hpow : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
  have hpow2 : 2 ^ (k - 1) = (2 ^ (k - 1) - 1) + 1 := by omega
  have hmem_iff : m ∈ weightTwoHalfBlock k s ↔
      (∃ q < 2 ^ (k - 1) - 1,
        m = s + 12 * q ∨ m = s + 12 * q + 4 ∨ m = s + 12 * q + 6 ∨ m = s + 12 * q + 10) ∨
      (m = s + 12 * (2 ^ (k - 1) - 1) ∨ m = s + 12 * (2 ^ (k - 1) - 1) + 4 ∨
        m = s + 12 * (2 ^ (k - 1) - 1) + 6 ∨ m = s + 12 * (2 ^ (k - 1) - 1) + 8) := by
    simp only [weightTwoHalfBlock, List.mem_append, List.mem_flatMap, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false]
  rw [IsWeightTwoIndex, hmem_iff]
  simp only [show 1 ≤ m by omega, true_and]
  have hdecomp : ∀ (r t : ℕ),
      MatchesAtomWordAt t ((List.replicate r [.V, .W]).flatten ++ [.X, .U]) →
      (∀ q < r, IsAtomAt .V (t + 12 * q) ∧ IsAtomAt .W (t + 12 * q + 6)) ∧
        IsAtomAt .X (t + 12 * r) ∧ IsAtomAt .U (t + 12 * r + 8) := by
    intro r
    induction r with
    | zero =>
      intro t ht
      simp only [List.replicate_zero, List.flatten_nil, List.nil_append,
        matchesAtomWordAt_cons, matchesAtomWordAt_nil, and_true, Nat.mul_zero,
        Nat.add_zero] at ht ⊢
      exact ⟨fun q hq ↦ by omega, ht.1, by simpa using ht.2⟩
    | succ r ih =>
      intro t ht
      rw [List.replicate_succ, List.flatten_cons, List.append_assoc, matchesAtomWordAt_append] at ht
      have hlen : t + wordTermLength [AtomType.V, .W] = t + 12 := by simp
      rw [hlen] at ht
      have hvw0 : IsAtomAt .V t ∧ IsAtomAt .W (t + 6) := by
        have h1 := ht.1
        rw [matchesAtomWordAt_cons, matchesAtomWordAt_cons, matchesAtomWordAt_nil] at h1
        exact ⟨h1.1, by simpa using h1.2.1⟩
      obtain ⟨hmid, hx, hu⟩ := ih (t + 12) ht.2
      refine ⟨fun q hq ↦ ?_, ?_, ?_⟩
      · cases q with
        | zero => simpa using hvw0
        | succ q' =>
          simpa [show t + 12 + 12 * q' = t + 12 * (q' + 1) by omega,
            show t + 12 + 12 * q' + 6 = t + 12 * (q' + 1) + 6 by omega] using hmid q' (by omega)
      · simpa [show t + 12 + 12 * r = t + 12 * (r + 1) by omega] using hx
      · simpa [show t + 12 + 12 * r + 8 = t + 12 * (r + 1) + 8 by omega] using hu
  obtain ⟨hVW, hX, hU⟩ := hdecomp (2 ^ (k - 1) - 1) s hmatch
  let q := (m - s) / 12
  let d := (m - s) % 12
  have hm_hi' : m < s + 12 * ((2 ^ (k - 1) - 1) + 1) := by simpa [← hpow2] using hm_hi
  have hq_le : q ≤ 2 ^ (k - 1) - 1 := by omega
  have hm_eq : m = s + 12 * q + d := by omega
  by_cases hq_lt : q < 2 ^ (k - 1) - 1
  · obtain ⟨hVq, hWq⟩ := hVW q hq_lt
    have hV_pop := popcount_eq_of_isAtomAt hVq
    have hW_pop := popcount_eq_of_isAtomAt hWq
    have hV_len : AtomType.V.termLength = 6 := by simp
    have hV_wt : AtomType.V.weights = [2, 1, 1, 1, 2, 1] := by simp
    have hW_len : AtomType.W.termLength = 6 := by simp
    have hW_wt : AtomType.W.weights = [2, 1, 1, 1, 2, 1] := by simp
    rw [hV_len, hV_wt,
      listIcc_eq_cons (by omega : s + 12 * q ≤ s + 12 * q + 6 - 1),
      listIcc_eq_cons (by omega : s + 12 * q + 1 ≤ s + 12 * q + 6 - 1),
      listIcc_eq_cons (by omega : s + 12 * q + 2 ≤ s + 12 * q + 6 - 1),
      listIcc_eq_cons (by omega : s + 12 * q + 3 ≤ s + 12 * q + 6 - 1),
      listIcc_eq_cons (by omega : s + 12 * q + 4 ≤ s + 12 * q + 6 - 1),
      show s + 12 * q + 6 - 1 = s + 12 * q + 5 by omega, listIcc_self] at hV_pop
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hV_pop
    rw [hW_len, hW_wt,
      listIcc_eq_cons (by omega : s + 12 * q + 6 ≤ s + 12 * q + 6 + 6 - 1),
      listIcc_eq_cons (by omega : s + 12 * q + 6 + 1 ≤ s + 12 * q + 6 + 6 - 1),
      listIcc_eq_cons (by omega : s + 12 * q + 6 + 2 ≤ s + 12 * q + 6 + 6 - 1),
      listIcc_eq_cons (by omega : s + 12 * q + 6 + 3 ≤ s + 12 * q + 6 + 6 - 1),
      listIcc_eq_cons (by omega : s + 12 * q + 6 + 4 ≤ s + 12 * q + 6 + 6 - 1),
      show s + 12 * q + 6 + 6 - 1 = s + 12 * q + 6 + 5 by omega, listIcc_self] at hW_pop
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hW_pop
    rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨
      d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11) with
      hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd
    · rw [hm_eq, hd]; simp only [add_zero, hV_pop.1, true_iff]; exact Or.inl ⟨q, hq_lt, Or.inl rfl⟩
    · rw [hm_eq, hd, hV_pop.2.1, show (1 = 2) = False by decide, false_iff]
      rintro (⟨q', _, hq'⟩ | hq') <;> omega
    · rw [hm_eq, hd, hV_pop.2.2.1, show (1 = 2) = False by decide, false_iff]
      rintro (⟨q', _, hq'⟩ | hq') <;> omega
    · rw [hm_eq, hd, hV_pop.2.2.2.1, show (1 = 2) = False by decide, false_iff]
      rintro (⟨q', _, hq'⟩ | hq') <;> omega
    · rw [hm_eq, hd]; simp only [hV_pop.2.2.2.2.1, true_iff]
      exact Or.inl ⟨q, hq_lt, Or.inr (Or.inl rfl)⟩
    · rw [hm_eq, hd, hV_pop.2.2.2.2.2, show (1 = 2) = False by decide, false_iff]
      rintro (⟨q', _, hq'⟩ | hq') <;> omega
    · rw [hm_eq, hd]; simp only [hW_pop.1, true_iff]
      exact Or.inl ⟨q, hq_lt, Or.inr (Or.inr (Or.inl rfl))⟩
    · rw [hm_eq, hd, show s + 12 * q + 7 = s + 12 * q + 6 + 1 by omega, hW_pop.2.1,
        show (1 = 2) = False by decide, false_iff]
      rintro (⟨q', _, hq'⟩ | hq') <;> omega
    · rw [hm_eq, hd, show s + 12 * q + 8 = s + 12 * q + 6 + 2 by omega, hW_pop.2.2.1,
        show (1 = 2) = False by decide, false_iff]
      rintro (⟨q', _, hq'⟩ | hq') <;> omega
    · rw [hm_eq, hd, show s + 12 * q + 9 = s + 12 * q + 6 + 3 by omega, hW_pop.2.2.2.1,
        show (1 = 2) = False by decide, false_iff]
      rintro (⟨q', _, hq'⟩ | hq') <;> omega
    · rw [hm_eq, hd]
      simp only [show s + 12 * q + 10 = s + 12 * q + 6 + 4 by omega, hW_pop.2.2.2.2.1, true_iff]
      exact Or.inl ⟨q, hq_lt, Or.inr (Or.inr (Or.inr rfl))⟩
    · rw [hm_eq, hd, show s + 12 * q + 11 = s + 12 * q + 6 + 5 by omega, hW_pop.2.2.2.2.2,
        show (1 = 2) = False by decide, false_iff]
      rintro (⟨q', _, hq'⟩ | hq') <;> omega
  · have hq_eq : q = 2 ^ (k - 1) - 1 := by omega
    have hX_pop := popcount_eq_of_isAtomAt hX
    have hU_pop := popcount_eq_of_isAtomAt hU
    set p := s + 12 * (2 ^ (k - 1) - 1)
    have hX_len : AtomType.X.termLength = 8 := by simp
    have hX_wt : AtomType.X.weights = [2, 1, 1, 1, 2, 1, 2, 1] := by simp
    have hU_len : AtomType.U.termLength = 4 := by simp
    have hU_wt : AtomType.U.weights = [2, 1, 1, 1] := by simp
    rw [hX_len, hX_wt,
      listIcc_eq_cons (by omega : p ≤ p + 8 - 1),
      listIcc_eq_cons (by omega : p + 1 ≤ p + 8 - 1),
      listIcc_eq_cons (by omega : p + 2 ≤ p + 8 - 1),
      listIcc_eq_cons (by omega : p + 3 ≤ p + 8 - 1),
      listIcc_eq_cons (by omega : p + 4 ≤ p + 8 - 1),
      listIcc_eq_cons (by omega : p + 5 ≤ p + 8 - 1),
      listIcc_eq_cons (by omega : p + 6 ≤ p + 8 - 1),
      show p + 8 - 1 = p + 7 by omega, listIcc_self] at hX_pop
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hX_pop
    rw [hU_len, hU_wt,
      listIcc_eq_cons (by omega : p + 8 ≤ p + 8 + 4 - 1),
      listIcc_eq_cons (by omega : p + 8 + 1 ≤ p + 8 + 4 - 1),
      listIcc_eq_cons (by omega : p + 8 + 2 ≤ p + 8 + 4 - 1),
      show p + 8 + 4 - 1 = p + 8 + 3 by omega, listIcc_self] at hU_pop
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hU_pop
    rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨
      d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11) with
      hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd
    · rw [hm_eq, hq_eq, hd, add_zero, hX_pop.1]; simp only [true_iff]; exact Or.inr (Or.inl rfl)
    · rw [hm_eq, hq_eq, hd, hX_pop.2.1, show (1 = 2) = False by decide, false_iff]
      rintro (⟨q', _, hq'⟩ | hq') <;> omega
    · rw [hm_eq, hq_eq, hd, hX_pop.2.2.1, show (1 = 2) = False by decide, false_iff]
      rintro (⟨q', _, hq'⟩ | hq') <;> omega
    · rw [hm_eq, hq_eq, hd, hX_pop.2.2.2.1, show (1 = 2) = False by decide, false_iff]
      rintro (⟨q', _, hq'⟩ | hq') <;> omega
    · rw [hm_eq, hq_eq, hd, hX_pop.2.2.2.2.1, show (2 = 2) = True by decide, true_iff]
      exact Or.inr (Or.inr (Or.inl rfl))
    · rw [hm_eq, hq_eq, hd, hX_pop.2.2.2.2.2.1, show (1 = 2) = False by decide, false_iff]
      rintro (⟨q', _, hq'⟩ | hq') <;> omega
    · rw [hm_eq, hq_eq, hd, hX_pop.2.2.2.2.2.2.1, show (2 = 2) = True by decide, true_iff]
      exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · rw [hm_eq, hq_eq, hd, hX_pop.2.2.2.2.2.2.2, show (1 = 2) = False by decide, false_iff]
      rintro (⟨q', _, hq'⟩ | hq') <;> omega
    · rw [hm_eq, hq_eq, hd, hU_pop.1, show (2 = 2) = True by decide, true_iff]
      exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · rw [hm_eq, hq_eq, hd, show p + 9 = p + 8 + 1 by omega, hU_pop.2.1,
        show (1 = 2) = False by decide, false_iff]
      rintro (⟨q', _, hq'⟩ | hq') <;> omega
    · rw [hm_eq, hq_eq, hd, show p + 10 = p + 8 + 2 by omega, hU_pop.2.2.1,
        show (1 = 2) = False by decide, false_iff]
      rintro (⟨q', _, hq'⟩ | hq') <;> omega
    · rw [hm_eq, hq_eq, hd, show p + 11 = p + 8 + 3 by omega, hU_pop.2.2.2,
        show (1 = 2) = False by decide, false_iff]
      rintro (⟨q', _, hq'⟩ | hq') <;> omega

private theorem popcount_initial_1_to_24 :
    (binaryTwoUp 1).popcount = 1 ∧ (binaryTwoUp 2).popcount = 1 ∧
    (binaryTwoUp 3).popcount = 1 ∧ (binaryTwoUp 4).popcount = 1 ∧
    (binaryTwoUp 5).popcount = 2 ∧ (binaryTwoUp 6).popcount = 1 ∧
    (binaryTwoUp 7).popcount = 1 ∧ (binaryTwoUp 8).popcount = 1 ∧
    (binaryTwoUp 9).popcount = 2 ∧ (binaryTwoUp 10).popcount = 1 ∧
    (binaryTwoUp 11).popcount = 1 ∧ (binaryTwoUp 12).popcount = 1 ∧
    (binaryTwoUp 13).popcount = 2 ∧ (binaryTwoUp 14).popcount = 1 ∧
    (binaryTwoUp 15).popcount = 2 ∧ (binaryTwoUp 16).popcount = 1 ∧
    (binaryTwoUp 17).popcount = 1 ∧ (binaryTwoUp 18).popcount = 1 ∧
    (binaryTwoUp 19).popcount = 2 ∧ (binaryTwoUp 20).popcount = 1 ∧
    (binaryTwoUp 21).popcount = 2 ∧ (binaryTwoUp 22).popcount = 1 ∧
    (binaryTwoUp 23).popcount = 1 ∧ (binaryTwoUp 24).popcount = 1 := by
  have hT := popcount_eq_of_isAtomAt isAtomAt_T_1
  have hU5 := popcount_eq_of_isAtomAt isAtomAt_U_5
  have hV9 := popcount_eq_of_isAtomAt isAtomAt_V_9
  have hW15 := popcount_eq_of_isAtomAt isAtomAt_W_15
  have hU21 := popcount_eq_of_isAtomAt isAtomAt_U_21
  simp only [AtomType.termLength_T, AtomType.weights_T, AtomType.termLength_U, AtomType.weights_U,
    AtomType.termLength_V, AtomType.weights_V, AtomType.termLength_W, AtomType.weights_W]
    at hT hU5 hV9 hW15 hU21
  have hIcc1 : listIcc 1 (1 + 4 - 1) = [1, 2, 3, 4] := by
    rw [listIcc_eq_cons, listIcc_eq_cons, listIcc_eq_cons, listIcc_eq_cons,
      listIcc_eq_nil_of_lt] <;> omega
  have hIcc5 : listIcc 5 (5 + 4 - 1) = [5, 6, 7, 8] := by
    rw [listIcc_eq_cons, listIcc_eq_cons, listIcc_eq_cons, listIcc_eq_cons,
      listIcc_eq_nil_of_lt] <;> omega
  have hIcc9 : listIcc 9 (9 + 6 - 1) = [9, 10, 11, 12, 13, 14] := by
    rw [listIcc_eq_cons, listIcc_eq_cons, listIcc_eq_cons, listIcc_eq_cons,
      listIcc_eq_cons, listIcc_eq_cons, listIcc_eq_nil_of_lt] <;> omega
  have hIcc15 : listIcc 15 (15 + 6 - 1) = [15, 16, 17, 18, 19, 20] := by
    rw [listIcc_eq_cons, listIcc_eq_cons, listIcc_eq_cons, listIcc_eq_cons,
      listIcc_eq_cons, listIcc_eq_cons, listIcc_eq_nil_of_lt] <;> omega
  have hIcc21 : listIcc 21 (21 + 4 - 1) = [21, 22, 23, 24] := by
    rw [listIcc_eq_cons, listIcc_eq_cons, listIcc_eq_cons, listIcc_eq_cons,
      listIcc_eq_nil_of_lt] <;> omega
  rw [hIcc1] at hT
  rw [hIcc5] at hU5
  rw [hIcc9] at hV9
  rw [hIcc15] at hW15
  rw [hIcc21] at hU21
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hT hU5 hV9 hW15 hU21
  exact ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2,
    hU5.1, hU5.2.1, hU5.2.2.1, hU5.2.2.2,
    hV9.1, hV9.2.1, hV9.2.2.1, hV9.2.2.2.1, hV9.2.2.2.2.1, hV9.2.2.2.2.2,
    hW15.1, hW15.2.1, hW15.2.2.1, hW15.2.2.2.1, hW15.2.2.2.2.1, hW15.2.2.2.2.2,
    hU21.1, hU21.2.1, hU21.2.2.1, hU21.2.2.2⟩

private theorem mem_weightTwoThroughBlock_iff :
    ∀ {K m : ℕ}, m < blockRStart (K + 1) →
      (IsWeightTwoIndex m ↔ m ∈ weightTwoThroughBlock K)
  | 0, m, hm => by
    rw [blockRStart_one] at hm
    rw [weightTwoThroughBlock, weightTwoPrefixS, IsWeightTwoIndex]
    have hp := popcount_initial_1_to_24
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨
      m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 ∨ m = 16 ∨
      m = 17 ∨ m = 18 ∨ m = 19 ∨ m = 20 ∨ m = 21 ∨ m = 22 ∨ m = 23 ∨ m = 24) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [hp, binaryTwoUp_zero, Nat.popcount_zero, Nat.reduceEqDiff,
        List.mem_cons, List.not_mem_nil, or_false, or_true]; decide)
  | K + 1, m, hm => by
    rw [weightTwoThroughBlock, List.mem_append]
    by_cases hlt : m < blockRStart (K + 1)
    · rw [mem_weightTwoThroughBlock_iff hlt]
      refine ⟨Or.inl, fun h ↦ h.elim id fun hR ↦ ?_⟩
      have := ((pairwise_weightTwoBlockR (by omega : 1 ≤ K + 1)).2 m hR).1
      omega
    · have hmR : m ∈ weightTwoBlockR (K + 1) ↔ IsWeightTwoIndex m := by
        have hpow : 1 ≤ 2 ^ (K + 1 - 1) := Nat.one_le_two_pow
        have hpowK : 1 ≤ 2 ^ K := Nat.one_le_two_pow
        have hpowK2 : 2 ^ K = (2 ^ K - 1) + 1 := by omega
        have hstep : blockRStart (K + 1 + 1) =
            blockRStart (K + 1) + 12 * 2 ^ (K + 1 - 1) + 12 * 2 ^ (K + 1 - 1) := by
          rw [blockRStart_def, blockRStart_def, muSeq_two_mul (by omega), muSeq_two_mul (by omega)]
          have hpow2 : 2 ^ (K + 1 + 1) = 4 * 2 ^ (K + 1 - 1) := by
            rw [show K + 1 + 1 = (K + 1 - 1) + 2 by omega, pow_add]; ring
          have hpow1 : 2 ^ (K + 1) = 2 * 2 ^ (K + 1 - 1) := by
            conv_lhs => rw [show K + 1 = (K + 1 - 1) + 1 by omega]
            rw [pow_add]; ring
          omega
        have hmatchR : MatchesAtomWordAt (blockRStart (K + 1)) (wordR (K + 1)) := by
          rcases (by omega : K = 0 ∨ 1 ≤ K) with rfl | hK1
          · have hm1 := matchesAtomWord_wordPrefix_one
            rw [matchesAtomWord_def, wordPrefix_succ, wordPrefix_zero,
              matchesAtomWordAt_append] at hm1
            have hs1 : 1 + wordTermLength wordS = blockRStart 1 := by
              rw [blockRStart_one, wordTermLength_wordS]
            rw [hs1] at hm1
            exact hm1.2
          · exact matchesAtomWordAt_wordR (by omega)
        rw [wordR_def, wordRHalf_def, matchesAtomWordAt_append] at hmatchR
        have hlen : blockRStart (K + 1) +
            wordTermLength ((List.replicate (2 ^ (K + 1 - 1) - 1) [.V, .W]).flatten ++ [.X, .U]) =
            blockRStart (K + 1) + 12 * 2 ^ (K + 1 - 1) := by
          have hrep : ∀ r : ℕ,
              wordTermLength (List.replicate r [AtomType.V, .W]).flatten = 12 * r := by
            intro r
            induction r with
            | zero => simp
            | succ r ih => simp [List.replicate_succ, ih]; omega
          rw [wordTermLength_append, hrep]; simp; omega
        rw [hlen] at hmatchR
        rw [weightTwoBlockR, List.mem_append]
        have hs_pos : 1 ≤ blockRStart (K + 1) := by rw [blockRStart_def]; omega
        by_cases hhalf : m < blockRStart (K + 1) + 12 * 2 ^ (K + 1 - 1)
        · rw [← mem_weightTwoHalfBlock_iff_of_matches (by omega) hs_pos (by omega) hhalf hmatchR.1]
          refine ⟨fun h ↦ h.elim id fun hR2 ↦ ?_, Or.inl⟩
          have := ((pairwise_weightTwoHalfBlock (by omega : 1 ≤ K + 1)).2 m hR2).1
          exact absurd (lt_of_le_of_lt this hhalf) (lt_irrefl _)
        · rw [← mem_weightTwoHalfBlock_iff_of_matches (by omega) (by omega) (by omega)
            (hstep ▸ hm) hmatchR.2]
          refine ⟨fun h ↦ h.elim (fun hL2 ↦ ?_) id, Or.inr⟩
          have := ((pairwise_weightTwoHalfBlock (by omega : 1 ≤ K + 1)).2 m hL2).2
          exact absurd this hhalf
      rw [← hmR]
      refine ⟨Or.inr, fun h ↦ h.elim (fun hprev ↦ ?_) id⟩
      have := ((pairwise_weightTwoThroughBlock K).2 m hprev).2
      omega

private theorem card_ico_filter_eq_idx {p : ℕ → Prop} [DecidablePred p] :
    ∀ {L : List ℕ} (_hp : L.Pairwise (· < ·)) (_hall : ∀ x ∈ L, p x)
      {lo M : ℕ} (_hlo : ∀ x ∈ L, lo ≤ x) (_hM : ∀ x, lo ≤ x → x < M → p x → x ∈ L)
      {i : ℕ} (hi : i < L.length),
      L[i]'hi < M → ((Finset.Ico lo (L[i]'hi)).filter p).card = i
  | [], _, _, _, _, _, _, _, hi, _ => by simp at hi
  | a :: L, hp, hall, lo, M, hlo, hM, 0, _, haM => by
    simp only [List.getElem_cons_zero] at haM ⊢
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx hpx
    rw [Finset.mem_Ico] at hx
    have hxL := hM x hx.1 (by omega) hpx
    simp only [List.mem_cons] at hxL
    rcases hxL with rfl | hxL
    · omega
    · exact absurd ((List.pairwise_cons.mp hp).1 x hxL) (by omega)
  | a :: L, hp, hall, lo, M, hlo, hM, i + 1, hi, hiM => by
    simp only [List.getElem_cons_succ] at hiM ⊢
    obtain ⟨haL, hpL⟩ := List.pairwise_cons.mp hp
    have hi' : i < L.length := by simp at hi; omega
    have ha_le : lo ≤ a := hlo a (by simp)
    set ub := L[i]'hi'
    have ha_lt : a < ub := haL _ (List.getElem_mem hi')
    have hsplit : ((Finset.Ico lo ub).filter p).card =
        ((Finset.Ico lo (a + 1)).filter p).card +
          ((Finset.Ico (a + 1) ub).filter p).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_union]
        constructor
        · rintro ⟨⟨_, _⟩, _⟩
          by_cases hxa : x ≤ a <;> [left; right] <;> exact ⟨⟨by omega, by omega⟩, ‹_›⟩
        · rintro (⟨⟨_, _⟩, _⟩ | ⟨⟨_, _⟩, _⟩) <;> exact ⟨⟨by omega, by omega⟩, ‹_›⟩
      · rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_filter, Finset.mem_Ico] at hx1 hx2; omega
    have hfirst : ((Finset.Ico lo (a + 1)).filter p).card = 1 := by
      have heq : (Finset.Ico lo (a + 1)).filter p = {a} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hxlo, hxa⟩, hpx⟩
          by_contra hne
          have hxM : x < M := by have haM : a < M := lt_trans ha_lt hiM; omega
          have hxL := hM x hxlo hxM hpx
          simp only [List.mem_cons] at hxL
          rcases hxL with hxa' | hxL
          · exact hne hxa'
          · exact absurd (haL x hxL) (by omega)
        · rintro hxa; subst hxa; exact ⟨⟨ha_le, by omega⟩, hall _ (by simp)⟩
      rw [heq, Finset.card_singleton]
    have hrest : ((Finset.Ico (a + 1) (L[i]'hi')).filter p).card = i :=
      card_ico_filter_eq_idx hpL (fun x hx ↦ hall x (List.mem_cons_of_mem _ hx))
        (fun x hx ↦ by have := haL x hx; omega)
        (fun x hxlo hxM hpx ↦ by
          have hxL := hM x (by omega) hxM hpx
          simp only [List.mem_cons] at hxL
          rcases hxL with rfl | hxL
          · omega
          · exact hxL)
        hi' hiM
    dsimp only [ub] at hsplit ⊢
    omega

/-- Exact value of `tauSeq (i + 1)` as the `i`-th entry of `weightTwoThroughBlock K` for every
`i < 2 ^ (K + 3) - 2`. -/
theorem tauSeq_eq_weightTwoThroughBlock_getElem {K i : ℕ} (hi : i < 2 ^ (K + 3) - 2) :
    tauSeq (i + 1) =
      (weightTwoThroughBlock K)[i]'(by rw [length_weightTwoThroughBlock]; exact hi) := by
  have hi' : i < (weightTwoThroughBlock K).length := by rw [length_weightTwoThroughBlock]; exact hi
  set x := (weightTwoThroughBlock K)[i]'hi'
  have hx_mem : x ∈ weightTwoThroughBlock K := List.getElem_mem hi'
  obtain ⟨hpK, hbK⟩ := pairwise_weightTwoThroughBlock K
  have hx_lt : x < blockRStart (K + 1) := (hbK x hx_mem).2
  have hx_wt2 : IsWeightTwoIndex x := (mem_weightTwoThroughBlock_iff hx_lt).mpr hx_mem
  have hcount : Nat.count IsWeightTwoIndex x = i := by
    rw [Nat.count_eq_card_filter_range, ← Nat.Ico_zero_eq_range]
    exact card_ico_filter_eq_idx hpK
      (fun y hy ↦ (mem_weightTwoThroughBlock_iff (hbK y hy).2).mpr hy)
      (fun _ _ ↦ Nat.zero_le _)
      (fun y _ hyM hpy ↦ (mem_weightTwoThroughBlock_iff hyM).mp hpy)
      hi' hx_lt
  rw [tauSeq, Nat.add_sub_cancel, ← hcount, Nat.nth_count hx_wt2]

/-- Initial `19` values of `tauSeq` (`A354798`, Section 7):
`5, 9, 13, 15, 19, 21, 25, 29, 31, 33, 37, 41, 43, 45, 49, 53, 55, 59, 61`. -/
theorem tauSeq_initial_values :
    [tauSeq 1, tauSeq 2, tauSeq 3, tauSeq 4, tauSeq 5, tauSeq 6, tauSeq 7, tauSeq 8, tauSeq 9,
      tauSeq 10, tauSeq 11, tauSeq 12, tauSeq 13, tauSeq 14, tauSeq 15, tauSeq 16, tauSeq 17,
      tauSeq 18, tauSeq 19] =
    [5, 9, 13, 15, 19, 21, 25, 29, 31, 33, 37, 41, 43, 45, 49, 53, 55, 59, 61] := by
  have hwt2 : weightTwoThroughBlock 2 =
      [5, 9, 13, 15, 19, 21, 25, 29, 31, 33, 37, 41, 43, 45, 49, 53, 55, 59, 61,
        65, 67, 69, 73, 77, 79, 83, 85, 89, 91, 93] := by
    simp only [weightTwoThroughBlock, weightTwoBlockR, weightTwoHalfBlock, weightTwoPrefixS,
      Nat.zero_add, Nat.add_sub_cancel]
    rw [blockRStart_one, blockRStart_two]
    decide
  have h (i : ℕ) (hi : i < 19) :
      tauSeq (i + 1) = (weightTwoThroughBlock 2)[i]'(by
        rw [length_weightTwoThroughBlock]; omega) :=
    tauSeq_eq_weightTwoThroughBlock_getElem (K := 2) (by omega)
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (h 0 (by decide)).trans (by simp [hwt2])
  · exact (h 1 (by decide)).trans (by simp [hwt2])
  · exact (h 2 (by decide)).trans (by simp [hwt2])
  · exact (h 3 (by decide)).trans (by simp [hwt2])
  · exact (h 4 (by decide)).trans (by simp [hwt2])
  · exact (h 5 (by decide)).trans (by simp [hwt2])
  · exact (h 6 (by decide)).trans (by simp [hwt2])
  · exact (h 7 (by decide)).trans (by simp [hwt2])
  · exact (h 8 (by decide)).trans (by simp [hwt2])
  · exact (h 9 (by decide)).trans (by simp [hwt2])
  · exact (h 10 (by decide)).trans (by simp [hwt2])
  · exact (h 11 (by decide)).trans (by simp [hwt2])
  · exact (h 12 (by decide)).trans (by simp [hwt2])
  · exact (h 13 (by decide)).trans (by simp [hwt2])
  · exact (h 14 (by decide)).trans (by simp [hwt2])
  · exact (h 15 (by decide)).trans (by simp [hwt2])
  · exact (h 16 (by decide)).trans (by simp [hwt2])
  · exact (h 17 (by decide)).trans (by simp [hwt2])
  · exact (h 18 (by decide)).trans (by simp [hwt2])

/-- Block-start formula from Section 7 (line 1276): for every `k ≥ 1`,
`τ(2^(k + 2) - 1) = 12 * μ(2 * k) + 1`. -/
theorem tauSeq_blockR_start {k : ℕ} (hk : 1 ≤ k) :
    tauSeq (2 ^ (k + 2) - 1) = 12 * muSeq (2 * k) + 1 := by
  have hpow : 4 ≤ 2 ^ (k + 2) := by
    calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by decide) (by omega)
  have hpow3 : 2 ^ (k + 3) = 2 * 2 ^ (k + 2) := by rw [pow_succ]; ring
  have hidx : 2 ^ (k + 2) - 1 = (2 ^ (k + 2) - 2) + 1 := by omega
  rw [hidx, tauSeq_eq_weightTwoThroughBlock_getElem (K := k) (by omega)]
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp only [weightTwoThroughBlock]
  rw [List.getElem_append_right (by rw [length_weightTwoThroughBlock])]
  simp only [length_weightTwoThroughBlock, Nat.sub_self, Nat.add_sub_cancel,
    weightTwoBlockR, weightTwoHalfBlock]
  have h0 : 0 < ((List.range (2 ^ k' - 1)).flatMap
      (fun q ↦ [blockRStart (k' + 1) + 12 * q, blockRStart (k' + 1) + 12 * q + 4,
        blockRStart (k' + 1) + 12 * q + 6, blockRStart (k' + 1) + 12 * q + 10]) ++
      [blockRStart (k' + 1) + 12 * (2 ^ k' - 1),
        blockRStart (k' + 1) + 12 * (2 ^ k' - 1) + 4,
        blockRStart (k' + 1) + 12 * (2 ^ k' - 1) + 6,
        blockRStart (k' + 1) + 12 * (2 ^ k' - 1) + 8]).length := by
    have heq : ((List.range (2 ^ k' - 1)).flatMap
        (fun q ↦ [blockRStart (k' + 1) + 12 * q, blockRStart (k' + 1) + 12 * q + 4,
          blockRStart (k' + 1) + 12 * q + 6, blockRStart (k' + 1) + 12 * q + 10]) ++
        [blockRStart (k' + 1) + 12 * (2 ^ k' - 1),
          blockRStart (k' + 1) + 12 * (2 ^ k' - 1) + 4,
          blockRStart (k' + 1) + 12 * (2 ^ k' - 1) + 6,
          blockRStart (k' + 1) + 12 * (2 ^ k' - 1) + 8]) =
        weightTwoHalfBlock (k' + 1) (blockRStart (k' + 1)) := by
      simp [weightTwoHalfBlock]
    rw [heq, length_weightTwoHalfBlock (by omega)]
    exact Nat.two_pow_pos _
  rw [List.getElem_append_left h0]
  rcases Nat.eq_zero_or_pos (2 ^ k' - 1) with hz | hpos
  · simp [hz, blockRStart_def]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    simp [hm, List.range_succ_eq_map, List.flatMap_cons, blockRStart_def]

/-! ### Generating functions: Theorem 7.1, Corollary 7.2, and Corollary 7.3 -/

/-- Prefix polynomial `P_S(x) = x ^ 5 + x ^ 9 + x ^ 13 + x ^ 15 + x ^ 19 + x ^ 21`. -/
def polyS {R : Type*} [Semiring R] (x : R) : R :=
  x ^ 5 + x ^ 9 + x ^ 13 + x ^ 15 + x ^ 19 + x ^ 21

/-- `V W`-atom weight-`2` polynomial `P_{VW}(x) = 1 + x ^ 4 + x ^ 6 + x ^ 10`. -/
def polyVW {R : Type*} [Semiring R] (x : R) : R :=
  1 + x ^ 4 + x ^ 6 + x ^ 10

/-- `X U`-atom weight-`2` polynomial `P_{XU}(x) = 1 + x ^ 4 + x ^ 6 + x ^ 8`. -/
def polyXU {R : Type*} [Semiring R] (x : R) : R :=
  1 + x ^ 4 + x ^ 6 + x ^ 8

private theorem sum_map_pow_weightTwoHalfBlock {R : Type*} [CommSemiring R] (x : R)
    {k s : ℕ} (_hk : 1 ≤ k) :
    ((weightTwoHalfBlock k s).map (x ^ ·)).sum =
      x ^ s * ((∑ q ∈ Finset.range (2 ^ (k - 1) - 1), (x ^ 12) ^ q) * polyVW x +
        x ^ (12 * (2 ^ (k - 1) - 1)) * polyXU x) := by
  have hflat : ∀ m : ℕ,
      (((List.range m).flatMap
        (fun q ↦ [s + 12 * q, s + 12 * q + 4, s + 12 * q + 6, s + 12 * q + 10])).map
        (x ^ ·)).sum =
        x ^ s * ((∑ q ∈ Finset.range m, (x ^ 12) ^ q) * polyVW x) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append, ih,
        Finset.sum_range_succ]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, add_zero, polyVW, pow_add, pow_mul]
      ring
  rw [weightTwoHalfBlock, List.map_append, List.sum_append, hflat]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, polyXU, pow_add]
  ring

private theorem sum_map_pow_weightTwoBlockR {R : Type*} [CommSemiring R] (x : R)
    {k : ℕ} (hk : 1 ≤ k) :
    ((weightTwoBlockR k).map (x ^ ·)).sum =
      x ^ (12 * 2 ^ k + 1) *
        ((∑ q ∈ Finset.range (2 ^ (k - 1) - 1), (x ^ 12) ^ q) * polyVW x +
          x ^ (12 * (2 ^ (k - 1) - 1)) * polyXU x) *
        (1 + x ^ (12 * 2 ^ (k - 1))) := by
  have hs : blockRStart k = 12 * 2 ^ k + 1 := by
    rw [blockRStart_def, muSeq_two_mul hk]
  rw [weightTwoBlockR, List.map_append, List.sum_append,
    sum_map_pow_weightTwoHalfBlock x hk, sum_map_pow_weightTwoHalfBlock x hk, hs, pow_add]
  ring

private theorem sum_range_getD_eq {R : Type*} [AddCommMonoid R] (L : List ℕ) (f : ℕ → R) :
    (∑ i ∈ Finset.range L.length, f (L.getD i 0)) = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, add_comm]
    simp only [List.getD_eq_getElem?_getD] at ih ⊢
    simp [ih]

private theorem sum_range_succ_eq_sum_Icc {α : Type*} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    (∑ i ∈ Finset.range n, f (i + 1)) = ∑ m ∈ Finset.Icc 1 n, f m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]

private theorem partial_sum_tauSeq_pow {R : Type*} [CommSemiring R] (x : R) :
    ∀ K : ℕ, ∑ n ∈ Finset.range (2 ^ (K + 3) - 2), x ^ tauSeq (n + 1) =
      polyS x + ∑ k ∈ Finset.Icc 1 K, ((weightTwoBlockR k).map (x ^ ·)).sum
  | 0 => by
    have hlen : (weightTwoThroughBlock 0).length = 2 ^ (0 + 3) - 2 :=
      length_weightTwoThroughBlock 0
    have hcongr : ∑ n ∈ Finset.range (2 ^ (0 + 3) - 2), x ^ tauSeq (n + 1) =
        ∑ n ∈ Finset.range (weightTwoThroughBlock 0).length,
          x ^ ((weightTwoThroughBlock 0).getD n 0) := by
      refine Finset.sum_congr (congrArg Finset.range hlen.symm) fun n hn ↦ ?_
      have hn' : n < (weightTwoThroughBlock 0).length := Finset.mem_range.mp hn
      rw [tauSeq_eq_weightTwoThroughBlock_getElem (K := 0) (by omega), List.getElem_eq_getD]
    rw [hcongr, sum_range_getD_eq]
    simp [weightTwoThroughBlock, weightTwoPrefixS, polyS, add_assoc]
  | K + 1 => by
    have hpow : 4 ≤ 2 ^ (K + 3) := by
      calc 4 = 2 ^ 2 := rfl
        _ ≤ 2 ^ (K + 3) := Nat.pow_le_pow_right (by decide) (by omega)
    have hlenK : (weightTwoThroughBlock K).length = 2 ^ (K + 3) - 2 :=
      length_weightTwoThroughBlock K
    have hlenK1 : (weightTwoThroughBlock (K + 1)).length = 2 ^ (K + 1 + 3) - 2 :=
      length_weightTwoThroughBlock (K + 1)
    have hcongr : ∑ n ∈ Finset.range (2 ^ (K + 1 + 3) - 2), x ^ tauSeq (n + 1) =
        ∑ n ∈ Finset.range (weightTwoThroughBlock (K + 1)).length,
          x ^ ((weightTwoThroughBlock (K + 1)).getD n 0) := by
      refine Finset.sum_congr (congrArg Finset.range hlenK1.symm) fun n hn ↦ ?_
      have hn' : n < (weightTwoThroughBlock (K + 1)).length := Finset.mem_range.mp hn
      rw [tauSeq_eq_weightTwoThroughBlock_getElem (K := K + 1) (by omega), List.getElem_eq_getD]
    rw [hcongr, sum_range_getD_eq, weightTwoThroughBlock, List.map_append, List.sum_append,
      ← sum_range_getD_eq]
    have hprev : ∑ n ∈ Finset.range (weightTwoThroughBlock K).length,
        x ^ ((weightTwoThroughBlock K).getD n 0) =
        ∑ n ∈ Finset.range (2 ^ (K + 3) - 2), x ^ tauSeq (n + 1) := by
      refine Finset.sum_congr (congrArg Finset.range hlenK) fun n hn ↦ ?_
      have hn' : n < 2 ^ (K + 3) - 2 := Finset.mem_range.mp hn
      rw [tauSeq_eq_weightTwoThroughBlock_getElem (K := K) (by omega), List.getElem_eq_getD]
    rw [hprev, partial_sum_tauSeq_pow x K, Finset.sum_Icc_succ_top (by omega : 1 ≤ K + 1)]
    ring

/-- **Theorem 7.1 (repaired, analytic identity over `ℝ`)**: for every `x : ℝ`
with `x ∈ (-1, 1)`, the lacunary generating function `P(x) = ∑_{n=1}^{∞} x^{τ(n)}` converges and
satisfies `P(x) - P_S(x) = ∑_{k=1}^{∞} x^{12·2^k + 1} ((1 - x^{12(2^{k-1}-1)})/(1 - x^{12})`
`P_{VW}(x) + x^{12(2^{k-1}-1)} P_{XU}(x))(1 + x^{12·2^{k-1}})`. -/
theorem theorem_7_1_generating_function_real {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ ↦ x ^ tauSeq (n + 1)) ∧
      HasSum
        (fun k : ℕ ↦
          x ^ (12 * 2 ^ (k + 1) + 1) *
            ((1 - x ^ (12 * (2 ^ k - 1))) / (1 - x ^ 12) * polyVW x +
              x ^ (12 * (2 ^ k - 1)) * polyXU x) *
            (1 + x ^ (12 * 2 ^ k)))
        ((∑' n : ℕ, x ^ tauSeq (n + 1)) - polyS x) := by
  have hsum_tau : Summable (fun n : ℕ ↦ x ^ tauSeq (n + 1)) := by
    have hgeom_abs : Summable (fun n : ℕ ↦ |x| ^ n) :=
      summable_geometric_of_abs_lt_one (by rwa [abs_abs] : |(|x|)| < 1)
    refine Summable.of_norm_bounded hgeom_abs fun n ↦ ?_
    simp only [Real.norm_eq_abs, abs_pow]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_tauSeq_succ n)
    rw [hd, pow_add]
    exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg x) _) (pow_le_one₀ (abs_nonneg x) hx.le)
  have hx12_ne : x ^ 12 ≠ 1 := by
    intro hEq
    have habs := congrArg abs hEq
    rw [abs_pow, abs_one] at habs
    have hlt : |x| ^ 12 < 1 := pow_lt_one₀ (abs_nonneg x) hx (by decide)
    linarith
  have hterm_eq : ∀ k : ℕ,
      x ^ (12 * 2 ^ (k + 1) + 1) *
        ((1 - x ^ (12 * (2 ^ k - 1))) / (1 - x ^ 12) * polyVW x +
          x ^ (12 * (2 ^ k - 1)) * polyXU x) *
        (1 + x ^ (12 * 2 ^ k)) =
      ((weightTwoBlockR (k + 1)).map (x ^ ·)).sum := by
    intro k
    rw [sum_map_pow_weightTwoBlockR x (by omega : 1 ≤ k + 1),
      show k + 1 - 1 = k by omega, geom_sum_eq hx12_ne, ← pow_mul]
    have hneg : (x ^ (12 * (2 ^ k - 1)) - 1) / (x ^ 12 - 1) =
        (1 - x ^ (12 * (2 ^ k - 1))) / (1 - x ^ 12) := by
      have h1 : x ^ 12 - 1 ≠ 0 := sub_ne_zero.mpr hx12_ne
      have h2 : 1 - x ^ 12 ≠ 0 := sub_ne_zero.mpr hx12_ne.symm
      field_simp
      ring
    rw [hneg]
  have htend_full := hsum_tau.hasSum.tendsto_sum_nat
  have hmono_idx : StrictMono (fun K : ℕ ↦ 2 ^ (K + 3) - 2) := by
    refine strictMono_nat_of_lt_succ fun K ↦ ?_
    have hpow : 4 ≤ 2 ^ (K + 3) := by
      calc 4 = 2 ^ 2 := rfl
        _ ≤ 2 ^ (K + 3) := Nat.pow_le_pow_right (by decide) (by omega)
    have hpow2 : 2 ^ (K + 1 + 3) = 2 * 2 ^ (K + 3) := by
      rw [show K + 1 + 3 = (K + 3) + 1 by omega, pow_succ]; ring
    omega
  have htend_sub := htend_full.comp hmono_idx.tendsto_atTop
  have htend_rhs :
      Filter.Tendsto
        (fun K : ℕ ↦
          ∑ k ∈ Finset.range K,
            x ^ (12 * 2 ^ (k + 1) + 1) *
              ((1 - x ^ (12 * (2 ^ k - 1))) / (1 - x ^ 12) * polyVW x +
                x ^ (12 * (2 ^ k - 1)) * polyXU x) *
              (1 + x ^ (12 * 2 ^ k)))
        Filter.atTop (nhds ((∑' n : ℕ, x ^ tauSeq (n + 1)) - polyS x)) := by
    have hsub : Filter.Tendsto
        (fun K : ℕ ↦ (∑ n ∈ Finset.range (2 ^ (K + 3) - 2), x ^ tauSeq (n + 1)) - polyS x)
        Filter.atTop (nhds ((∑' n : ℕ, x ^ tauSeq (n + 1)) - polyS x)) :=
      htend_sub.sub tendsto_const_nhds
    refine hsub.congr fun K ↦ ?_
    rw [partial_sum_tauSeq_pow x K, add_sub_cancel_left]
    simp only [hterm_eq]
    exact (sum_range_succ_eq_sum_Icc (fun k ↦ ((weightTwoBlockR k).map (x ^ ·)).sum) K).symm
  have hnorm_sum : Summable (fun k : ℕ ↦ ‖((weightTwoBlockR (k + 1)).map (x ^ ·)).sum‖) := by
    refine summable_of_sum_range_le
      (c := ∑' n : ℕ, ‖x ^ tauSeq (n + 1)‖) (fun _ ↦ norm_nonneg _) fun N ↦ ?_
    have hterm_le : ∀ k : ℕ,
        ‖((weightTwoBlockR (k + 1)).map (x ^ ·)).sum‖ ≤
          ∑ n ∈ Finset.Ico (2 ^ (k + 3) - 2) (2 ^ (k + 4) - 2), ‖x ^ tauSeq (n + 1)‖ := by
      intro k
      have hdiff : ((weightTwoBlockR (k + 1)).map (x ^ ·)).sum =
          ∑ n ∈ Finset.Ico (2 ^ (k + 3) - 2) (2 ^ (k + 4) - 2), x ^ tauSeq (n + 1) := by
        have hp1 := partial_sum_tauSeq_pow x (k + 1)
        have hp0 := partial_sum_tauSeq_pow x k
        have hpow : 4 ≤ 2 ^ (k + 3) := by
          calc 4 = 2 ^ 2 := rfl
            _ ≤ 2 ^ (k + 3) := Nat.pow_le_pow_right (by decide) (by omega)
        have hle : 2 ^ (k + 3) - 2 ≤ 2 ^ (k + 4) - 2 := by
          have hpow2 : 2 ^ (k + 4) = 2 * 2 ^ (k + 3) := by
            rw [show k + 4 = (k + 3) + 1 by omega, pow_succ]; ring
          omega
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ← add_assoc, ← hp0] at hp1
        have hrange := Finset.sum_range_add_sum_Ico (fun n ↦ x ^ tauSeq (n + 1)) hle
        linarith
      rw [hdiff]
      exact norm_sum_le _ _
    calc ∑ k ∈ Finset.range N, ‖((weightTwoBlockR (k + 1)).map (x ^ ·)).sum‖
        ≤ ∑ k ∈ Finset.range N,
            ∑ n ∈ Finset.Ico (2 ^ (k + 3) - 2) (2 ^ (k + 4) - 2), ‖x ^ tauSeq (n + 1)‖ :=
          Finset.sum_le_sum fun k _ ↦ hterm_le k
      _ = ∑ n ∈ Finset.Ico (2 ^ (0 + 3) - 2) (2 ^ (N + 3) - 2), ‖x ^ tauSeq (n + 1)‖ := by
          induction N with
          | zero => simp
          | succ N ih =>
            rw [Finset.sum_range_succ, ih]
            have hpow0 : 4 ≤ 2 ^ (0 + 3) := by decide
            have hpowN : 4 ≤ 2 ^ (N + 3) := by
              calc 4 = 2 ^ 2 := rfl
                _ ≤ 2 ^ (N + 3) := Nat.pow_le_pow_right (by decide) (by omega)
            have hle1 : 2 ^ (0 + 3) - 2 ≤ 2 ^ (N + 3) - 2 := by
              have : 2 ^ (0 + 3) ≤ 2 ^ (N + 3) := Nat.pow_le_pow_right (by decide) (by omega)
              omega
            have hle2 : 2 ^ (N + 3) - 2 ≤ 2 ^ (N + 1 + 3) - 2 := by
              have hpow2 : 2 ^ (N + 1 + 3) = 2 * 2 ^ (N + 3) := by
                rw [show N + 1 + 3 = (N + 3) + 1 by omega, pow_succ]; ring
              omega
            exact Finset.sum_Ico_consecutive (fun n ↦ ‖x ^ tauSeq (n + 1)‖) hle1 hle2
      _ ≤ ∑ n ∈ Finset.range (2 ^ (N + 3) - 2), ‖x ^ tauSeq (n + 1)‖ := by
          rw [Finset.range_eq_Ico]
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left (Nat.zero_le _))
            (fun _ _ _ ↦ norm_nonneg _)
      _ ≤ ∑' n : ℕ, ‖x ^ tauSeq (n + 1)‖ := by
          have hsum_tau_norm : Summable (fun n : ℕ ↦ ‖x ^ tauSeq (n + 1)‖) := by
            have hgeom_abs : Summable (fun n : ℕ ↦ |x| ^ n) :=
              summable_geometric_of_abs_lt_one (by rwa [abs_abs] : |(|x|)| < 1)
            refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hgeom_abs
            simp only [Real.norm_eq_abs, abs_pow]
            obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_tauSeq_succ n)
            rw [hd, pow_add]
            exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg x) _)
              (pow_le_one₀ (abs_nonneg x) hx.le)
          exact Summable.sum_le_tsum _ (fun _ _ ↦ norm_nonneg _) hsum_tau_norm
  have hnorm_lhs :
      Summable (fun k : ℕ ↦
        ‖x ^ (12 * 2 ^ (k + 1) + 1) *
          ((1 - x ^ (12 * (2 ^ k - 1))) / (1 - x ^ 12) * polyVW x +
            x ^ (12 * (2 ^ k - 1)) * polyXU x) *
          (1 + x ^ (12 * 2 ^ k))‖) := by
    simpa only [hterm_eq] using hnorm_sum
  exact ⟨hsum_tau, (hasSum_iff_tendsto_nat_of_summable_norm hnorm_lhs).mpr htend_rhs⟩

private theorem coeff_list_map_X_pow {L : List ℕ} (hnodup : L.Nodup) (m : ℕ) :
    PowerSeries.coeff m ((L.map (fun e ↦ (PowerSeries.X : PowerSeries ℤ) ^ e)).sum) =
      if m ∈ L then 1 else 0 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.nodup_cons] at hnodup
    rw [List.map_cons, List.sum_cons, map_add, PowerSeries.coeff_X_pow, ih hnodup.2]
    by_cases hma : m = a
    · subst hma
      simp [hnodup.1]
    · simp [hma]

/-- **Theorem 7.1 (repaired, formal power series over `ℤ[[X]]`)**: for every
truncation level `K : ℕ` and every degree `m < 12 * 2 ^ (K + 1) + 1`, the `X ^ m` coefficient of
`P_S(X) + ∑_{k=1}^{K} X^{12·2^k + 1} ((∑_{q=0}^{2^{k-1}-2} X^{12q}) P_{VW}(X) +`
`X^{12(2^{k-1}-1)} P_{XU}(X))(1 + X^{12·2^{k-1}})` equals `1` if `m` is a weight-`2` index of
`binaryTwoUp` and `0` otherwise. -/
theorem theorem_7_1_generating_function_powerSeries (K m : ℕ) (hm : m < 12 * 2 ^ (K + 1) + 1) :
    PowerSeries.coeff m
      (polyS (PowerSeries.X : PowerSeries ℤ) +
        ∑ k ∈ Finset.Icc 1 K,
          (PowerSeries.X : PowerSeries ℤ) ^ (12 * 2 ^ k + 1) *
            ((∑ q ∈ Finset.range (2 ^ (k - 1) - 1),
                ((PowerSeries.X : PowerSeries ℤ) ^ 12) ^ q) *
              polyVW (PowerSeries.X : PowerSeries ℤ) +
              (PowerSeries.X : PowerSeries ℤ) ^ (12 * (2 ^ (k - 1) - 1)) *
                polyXU (PowerSeries.X : PowerSeries ℤ)) *
            (1 + (PowerSeries.X : PowerSeries ℤ) ^ (12 * 2 ^ (k - 1)))) =
      PowerSeries.coeff m
        (PowerSeries.mk (fun n ↦ if IsWeightTwoIndex n then (1 : ℤ) else 0)) := by
  have hsum_eq :
      polyS (PowerSeries.X : PowerSeries ℤ) +
        ∑ k ∈ Finset.Icc 1 K,
          (PowerSeries.X : PowerSeries ℤ) ^ (12 * 2 ^ k + 1) *
            ((∑ q ∈ Finset.range (2 ^ (k - 1) - 1),
                ((PowerSeries.X : PowerSeries ℤ) ^ 12) ^ q) *
              polyVW (PowerSeries.X : PowerSeries ℤ) +
              (PowerSeries.X : PowerSeries ℤ) ^ (12 * (2 ^ (k - 1) - 1)) *
                polyXU (PowerSeries.X : PowerSeries ℤ)) *
            (1 + (PowerSeries.X : PowerSeries ℤ) ^ (12 * 2 ^ (k - 1))) =
      ((weightTwoThroughBlock K).map (fun e ↦ (PowerSeries.X : PowerSeries ℤ) ^ e)).sum := by
    have hcongr :
        ∑ k ∈ Finset.Icc 1 K,
          (PowerSeries.X : PowerSeries ℤ) ^ (12 * 2 ^ k + 1) *
            ((∑ q ∈ Finset.range (2 ^ (k - 1) - 1),
                ((PowerSeries.X : PowerSeries ℤ) ^ 12) ^ q) *
              polyVW (PowerSeries.X : PowerSeries ℤ) +
              (PowerSeries.X : PowerSeries ℤ) ^ (12 * (2 ^ (k - 1) - 1)) *
                polyXU (PowerSeries.X : PowerSeries ℤ)) *
            (1 + (PowerSeries.X : PowerSeries ℤ) ^ (12 * 2 ^ (k - 1))) =
        ∑ k ∈ Finset.Icc 1 K,
          ((weightTwoBlockR k).map (fun e ↦ (PowerSeries.X : PowerSeries ℤ) ^ e)).sum := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      exact (sum_map_pow_weightTwoBlockR (PowerSeries.X : PowerSeries ℤ) hk.1).symm
    rw [hcongr, ← partial_sum_tauSeq_pow (PowerSeries.X : PowerSeries ℤ) K]
    have hlen := length_weightTwoThroughBlock K
    have hcongr2 :
        ∑ n ∈ Finset.range (2 ^ (K + 3) - 2),
          (PowerSeries.X : PowerSeries ℤ) ^ tauSeq (n + 1) =
        ∑ n ∈ Finset.range (weightTwoThroughBlock K).length,
          (PowerSeries.X : PowerSeries ℤ) ^ ((weightTwoThroughBlock K).getD n 0) := by
      refine Finset.sum_congr (congrArg Finset.range hlen.symm) fun n hn ↦ ?_
      have hn' : n < (weightTwoThroughBlock K).length := Finset.mem_range.mp hn
      rw [tauSeq_eq_weightTwoThroughBlock_getElem (K := K) (by omega), List.getElem_eq_getD]
    rw [hcongr2, sum_range_getD_eq]
  have hm_lt : m < blockRStart (K + 1) := by
    rw [blockRStart_def, muSeq_two_mul (by omega)]
    exact hm
  rw [hsum_eq, coeff_list_map_X_pow (pairwise_weightTwoThroughBlock K).1.nodup,
    PowerSeries.coeff_mk]
  by_cases hw2 : IsWeightTwoIndex m
  · have hmem : m ∈ weightTwoThroughBlock K := (mem_weightTwoThroughBlock_iff hm_lt).mp hw2
    simp [hw2, hmem]
  · have hmem : m ∉ weightTwoThroughBlock K :=
      fun h ↦ hw2 ((mem_weightTwoThroughBlock_iff hm_lt).mpr h)
    simp [hw2, hmem]

/-- **Source Erratum Counterexample (Theorem 7.1, Eq. (5))**: in `A354169_11.tex` line
1253, Eq. (5) writes `x^{12 \cdot 2^{k-1} - 1} P_{XU}` instead of
`x^{12(2^{k-1} - 1)} P_{XU}`. At `x = 1/2` (`|x| < 1`), the unamended `k = 1` summand
`(1/2)^25 * (0 + (1/2)^11 * P_{XU}(1/2)) * (1 + (1/2)^12)` differs from the true `k = 1` block
sum `((weightTwoBlockR 1).map ((1/2 : ℝ) ^ ·)).sum`, so the unamended series does not converge to
`P(1/2) - P_S(1/2)`. -/
theorem erratum_theorem_7_1_counterexample :
    let x : ℝ := 1 / 2
    |x| < 1 ∧
      x ^ (12 * 2 ^ 1 + 1) *
        ((1 - x ^ (12 * (2 ^ (1 - 1) - 1))) / (1 - x ^ 12) * polyVW x +
          x ^ (12 * 2 ^ (1 - 1) - 1) * polyXU x) *
        (1 + x ^ (12 * 2 ^ (1 - 1))) ≠
      ((weightTwoBlockR 1).map (x ^ ·)).sum := by
  dsimp only
  refine ⟨by norm_num, ?_⟩
  rw [sum_map_pow_weightTwoBlockR (1 / 2 : ℝ) le_rfl]
  simp [polyVW, polyXU]
  norm_num

/-- **Source Erratum Series Counterexample (Theorem 7.1, Eq. (5))**: at `x = 1/2`, the full
unamended infinite series from `A354169_11.tex` line 1253 is strictly less than `P(1/2)`. -/
theorem erratum_theorem_7_1_series_counterexample :
    let x : ℝ := 1 / 2
    let fBad : ℕ → ℝ := fun k ↦
      x ^ (12 * 2 ^ (k + 1) + 1) *
        ((1 - x ^ (12 * (2 ^ k - 1))) / (1 - x ^ 12) * polyVW x +
          x ^ (12 * 2 ^ k - 1) * polyXU x) * (1 + x ^ (12 * 2 ^ k))
    |x| < 1 ∧ Summable fBad ∧ polyS x + ∑' k : ℕ, fBad k ≠ ∑' n : ℕ, x ^ tauSeq (n + 1) := by
  dsimp only
  obtain ⟨_, hhas⟩ := theorem_7_1_generating_function_real (x := (1 / 2 : ℝ)) (by norm_num)
  have hvw : 0 < polyVW (1 / 2 : ℝ) := by norm_num [polyVW]
  have hxu : 0 < polyXU (1 / 2 : ℝ) := by norm_num [polyXU]
  have hden : (0 : ℝ) < 1 - (1 / 2 : ℝ) ^ 12 := by norm_num
  have hlt : ∀ k : ℕ,
      (1 / 2 : ℝ) ^ (12 * 2 ^ (k + 1) + 1) *
        ((1 - (1 / 2 : ℝ) ^ (12 * (2 ^ k - 1))) / (1 - (1 / 2 : ℝ) ^ 12) * polyVW (1 / 2) +
          (1 / 2 : ℝ) ^ (12 * 2 ^ k - 1) * polyXU (1 / 2)) * (1 + (1 / 2 : ℝ) ^ (12 * 2 ^ k)) <
      (1 / 2 : ℝ) ^ (12 * 2 ^ (k + 1) + 1) *
        ((1 - (1 / 2 : ℝ) ^ (12 * (2 ^ k - 1))) / (1 - (1 / 2 : ℝ) ^ 12) * polyVW (1 / 2) +
          (1 / 2 : ℝ) ^ (12 * (2 ^ k - 1)) * polyXU (1 / 2)) * (1 + (1 / 2 : ℝ) ^ (12 * 2 ^ k)) :=
    fun k ↦ by
      have hexp : 12 * (2 ^ k - 1) < 12 * 2 ^ k - 1 := by
        have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega
      have hpow := pow_lt_pow_right_of_lt_one₀ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hexp
      gcongr
  have hsum_bad : Summable _ := Summable.of_nonneg_of_le (fun k ↦ by
    have hle : (1 / 2 : ℝ) ^ (12 * (2 ^ k - 1)) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    positivity) (fun k ↦ (hlt k).le) hhas.summable
  have htsum := hsum_bad.tsum_lt_tsum (fun k ↦ (hlt k).le) (hlt 0) hhas.summable
  rw [hhas.tsum_eq] at htsum
  exact ⟨by norm_num, hsum_bad, by linarith⟩

private theorem weightOne_count_iff_le {M n : ℕ} :
    sigmaSeq (n + 1) ≤ M ↔ n < ((Finset.Icc 1 M).filter IsWeightOneIndex).card := by
  set S := (Finset.Icc 1 M).filter IsWeightOneIndex
  have himg_eq : ∀ N : ℕ,
      (Finset.range N).image (fun i ↦ sigmaSeq (i + 1)) =
        (Finset.Icc 1 (sigmaSeq (N + 1) - 1)).filter IsWeightOneIndex := by
    intro N
    ext m
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have hmem := sigmaSeq_mem (i + 1)
      have hlt : sigmaSeq (i + 1) < sigmaSeq (N + 1) :=
        strictMonoOn_sigmaSeq (by simp) (by simp) (by omega)
      exact ⟨⟨hmem.1, by omega⟩, hmem⟩
    · rintro ⟨⟨hm1, hm2⟩, hmem⟩
      have hnth : sigmaSeq (Nat.count IsWeightOneIndex m + 1) = m := by
        rw [sigmaSeq, Nat.add_sub_cancel]
        exact Nat.nth_count hmem
      refine ⟨Nat.count IsWeightOneIndex m, ?_, hnth⟩
      by_contra hge
      have hle : sigmaSeq (N + 1) ≤ sigmaSeq (Nat.count IsWeightOneIndex m + 1) := by
        rcases (by omega : N = Nat.count IsWeightOneIndex m ∨ N < Nat.count IsWeightOneIndex m) with
          rfl | hlt
        · exact le_rfl
        · exact (strictMonoOn_sigmaSeq (by simp) (by simp) (by omega)).le
      have hpos : 1 ≤ sigmaSeq (N + 1) := (sigmaSeq_mem (N + 1)).1
      omega
  have hcard_img : ∀ N : ℕ, ((Finset.range N).image (fun i ↦ sigmaSeq (i + 1))).card = N := by
    intro N
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a _ b _ hab
    by_contra hne
    rcases (by omega : a < b ∨ b < a) with hlt | hlt
    · exact absurd hab (strictMonoOn_sigmaSeq (by simp) (by simp) (by omega)).ne
    · exact absurd hab.symm (strictMonoOn_sigmaSeq (by simp) (by simp) (by omega)).ne
  constructor
  · intro hle
    have hsub : (Finset.range (n + 1)).image (fun i ↦ sigmaSeq (i + 1)) ⊆ S := by
      intro m hm
      simp only [Finset.mem_image, Finset.mem_range] at hm
      rcases hm with ⟨i, hi, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_Icc, S]
      have hmem := sigmaSeq_mem (i + 1)
      have hle_i : sigmaSeq (i + 1) ≤ sigmaSeq (n + 1) :=
        strictMonoOn_sigmaSeq.monotoneOn (by simp) (by simp) (by omega)
      exact ⟨⟨hmem.1, le_trans hle_i hle⟩, hmem⟩
    have hle_card := Finset.card_le_card hsub
    rw [hcard_img] at hle_card
    omega
  · intro hlt
    by_contra hgt
    have hsub : S ⊆ (Finset.range n).image (fun i ↦ sigmaSeq (i + 1)) := by
      rw [himg_eq]
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc, S] at hm ⊢
      exact ⟨⟨hm.1.1, by omega⟩, hm.2⟩
    have hle_card := Finset.card_le_card hsub
    rw [hcard_img] at hle_card
    omega

/-- **Corollary 7.2 (Eq. (6))**: for every `x : ℝ` with `|x| < 1`, the
lacunary generating function of `σ(n)` (`A354767`, indices of weight-`1` terms) satisfies
`∑_{n=1}^{∞} x^{σ(n)} = x / (1 - x) - P(x)`. -/
theorem corollary_7_2_weight_one_gf {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ ↦ x ^ sigmaSeq (n + 1)) ∧
      HasSum (fun n : ℕ ↦ x ^ sigmaSeq (n + 1))
        (x / (1 - x) - ∑' n : ℕ, x ^ tauSeq (n + 1)) := by
  have hsum_sig : Summable (fun n : ℕ ↦ x ^ sigmaSeq (n + 1)) := by
    have hgeom_abs : Summable (fun n : ℕ ↦ |x| ^ n) :=
      summable_geometric_of_abs_lt_one (by rwa [abs_abs] : |(|x|)| < 1)
    refine Summable.of_norm_bounded hgeom_abs fun n ↦ ?_
    simp only [Real.norm_eq_abs, abs_pow]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_sigmaSeq_succ n)
    rw [hd, pow_add]
    exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg x) _) (pow_le_one₀ (abs_nonneg x) hx.le)
  have hsum_tau : Summable (fun n : ℕ ↦ x ^ tauSeq (n + 1)) :=
    (theorem_7_1_generating_function_real hx).1
  have hsum_geom : Summable (fun n : ℕ ↦ x ^ (n + 1)) :=
    (hasSum_geometric_of_abs_lt_one hx).summable.comp_injective (fun a b h ↦ by omega)
  have hgeom_val : (∑' n : ℕ, x ^ (n + 1)) = x / (1 - x) := by
    have hmul : (fun n : ℕ ↦ x ^ (n + 1)) = fun n : ℕ ↦ x * x ^ n := by
      ext n; rw [pow_succ']
    rw [hmul, tsum_mul_left, (hasSum_geometric_of_abs_lt_one hx).tsum_eq, div_eq_mul_inv]
  let M : ℕ → ℕ := fun K ↦ blockRStart (K + 1) - 1
  let C : ℕ → ℕ := fun K ↦ ((Finset.Icc 1 (M K)).filter IsWeightOneIndex).card
  have hsplit : ∀ K : ℕ,
      (∑ n ∈ Finset.range (M K), x ^ (n + 1)) =
        (∑ n ∈ Finset.range (C K), x ^ sigmaSeq (n + 1)) +
          (∑ n ∈ Finset.range (2 ^ (K + 3) - 2), x ^ tauSeq (n + 1)) := by
    intro K
    have hMK_pos : 1 ≤ M K := by
      dsimp [M]; rw [blockRStart_def, muSeq_two_mul (by omega)]
      have : 2 ≤ 2 ^ (K + 1) := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hL_eq : (∑ n ∈ Finset.range (M K), x ^ (n + 1)) = ∑ m ∈ Finset.Icc 1 (M K), x ^ m :=
      sum_range_succ_eq_sum_Icc (fun m ↦ x ^ m) (M K)
    have hpart : (∑ m ∈ Finset.Icc 1 (M K), x ^ m) =
        (∑ m ∈ (Finset.Icc 1 (M K)).filter IsWeightOneIndex, x ^ m) +
          (∑ m ∈ (Finset.Icc 1 (M K)).filter IsWeightTwoIndex, x ^ m) := by
      rw [← Finset.sum_union]
      · congr 1; ext m
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · intro hm
          rcases isWeightOneIndex_xor_isWeightTwoIndex hm.1 with h1 | h2
          · exact Or.inl ⟨hm, h1.1⟩
          · exact Or.inr ⟨hm, h2.1⟩
        · rintro (⟨hm, _⟩ | ⟨hm, _⟩) <;> exact hm
      · rw [Finset.disjoint_filter]
        intro m hm h1 h2
        rw [Finset.mem_Icc] at hm
        rcases isWeightOneIndex_xor_isWeightTwoIndex hm.1 with ⟨_, hn2⟩ | ⟨_, hn1⟩
        · exact hn2 h2
        · exact hn1 h1
    have h1_eq : (∑ m ∈ (Finset.Icc 1 (M K)).filter IsWeightOneIndex, x ^ m) =
        ∑ n ∈ Finset.range (C K), x ^ sigmaSeq (n + 1) := by
      have himg : (Finset.Icc 1 (M K)).filter IsWeightOneIndex =
          (Finset.range (C K)).image (fun n ↦ sigmaSeq (n + 1)) := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range, C]
        constructor
        · rintro ⟨⟨hm1, hm2⟩, hmem⟩
          have hnth : sigmaSeq (Nat.count IsWeightOneIndex m + 1) = m := by
            rw [sigmaSeq, Nat.add_sub_cancel]; exact Nat.nth_count hmem
          refine ⟨Nat.count IsWeightOneIndex m, weightOne_count_iff_le.mp (by omega), hnth⟩
        · rintro ⟨n, hn, rfl⟩
          exact ⟨⟨(sigmaSeq_mem (n + 1)).1, weightOne_count_iff_le.mpr hn⟩, sigmaSeq_mem (n + 1)⟩
      rw [himg, Finset.sum_image]
      intro a _ b _ hab
      by_contra hne
      rcases (by omega : a < b ∨ b < a) with hlt | hlt
      · exact absurd hab (strictMonoOn_sigmaSeq (by simp) (by simp) (by omega)).ne
      · exact absurd hab.symm (strictMonoOn_sigmaSeq (by simp) (by simp) (by omega)).ne
    have h2_eq : (∑ m ∈ (Finset.Icc 1 (M K)).filter IsWeightTwoIndex, x ^ m) =
        ∑ n ∈ Finset.range (2 ^ (K + 3) - 2), x ^ tauSeq (n + 1) := by
      have hset : (Finset.Icc 1 (M K)).filter IsWeightTwoIndex =
          (weightTwoThroughBlock K).toFinset := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_Icc, List.mem_toFinset, M]
        constructor
        · rintro ⟨⟨_, hm2⟩, hmem⟩
          exact (mem_weightTwoThroughBlock_iff (by omega)).mp hmem
        · intro hmem
          have hb := (pairwise_weightTwoThroughBlock K).2 m hmem
          exact ⟨⟨hb.1, by omega⟩, (mem_weightTwoThroughBlock_iff hb.2).mpr hmem⟩
      rw [hset, List.sum_toFinset _ (pairwise_weightTwoThroughBlock K).1.nodup]
      have hlen := length_weightTwoThroughBlock K
      have hcongr : ∑ n ∈ Finset.range (2 ^ (K + 3) - 2), x ^ tauSeq (n + 1) =
          ∑ n ∈ Finset.range (weightTwoThroughBlock K).length,
            x ^ ((weightTwoThroughBlock K).getD n 0) := by
        refine Finset.sum_congr (congrArg Finset.range hlen.symm) fun n hn ↦ ?_
        have hn' : n < (weightTwoThroughBlock K).length := Finset.mem_range.mp hn
        rw [tauSeq_eq_weightTwoThroughBlock_getElem (K := K) (by omega), List.getElem_eq_getD]
      rw [hcongr, sum_range_getD_eq]
    rw [hL_eq, hpart, h1_eq, h2_eq]
  have hM_tendsto : Filter.Tendsto M Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun K hK ↦ ?_⟩
    dsimp [M]; rw [blockRStart_def, muSeq_two_mul (by omega)]
    have hb : K + 1 ≤ 2 ^ (K + 1) := (Nat.lt_two_pow_self (n := K + 1)).le
    omega
  have htau_idx_tendsto :
      Filter.Tendsto (fun K : ℕ ↦ 2 ^ (K + 3) - 2) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun K hK ↦ ?_⟩
    have hb : K + 3 ≤ 2 ^ (K + 3) := (Nat.lt_two_pow_self (n := K + 3)).le
    omega
  have hC_tendsto : Filter.Tendsto C Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun b ↦ ?_
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
      (hM_tendsto.eventually_ge_atTop (sigmaSeq (b + 1)))
    refine ⟨K, fun K' hK' ↦ ?_⟩
    exact (weightOne_count_iff_le.mp (hK K' hK')).le
  have hlim_geom : Filter.Tendsto (fun K ↦ ∑ n ∈ Finset.range (M K), x ^ (n + 1))
      Filter.atTop (nhds (x / (1 - x))) := by
    rw [← hgeom_val]
    exact hsum_geom.hasSum.tendsto_sum_nat.comp hM_tendsto
  have hlim_rhs : Filter.Tendsto
      (fun K ↦ (∑ n ∈ Finset.range (C K), x ^ sigmaSeq (n + 1)) +
        (∑ n ∈ Finset.range (2 ^ (K + 3) - 2), x ^ tauSeq (n + 1)))
      Filter.atTop
      (nhds ((∑' n : ℕ, x ^ sigmaSeq (n + 1)) + (∑' n : ℕ, x ^ tauSeq (n + 1)))) :=
    (hsum_sig.hasSum.tendsto_sum_nat.comp hC_tendsto).add
      (hsum_tau.hasSum.tendsto_sum_nat.comp htau_idx_tendsto)
  have hlim_lhs : Filter.Tendsto
      (fun K ↦ (∑ n ∈ Finset.range (C K), x ^ sigmaSeq (n + 1)) +
        (∑ n ∈ Finset.range (2 ^ (K + 3) - 2), x ^ tauSeq (n + 1)))
      Filter.atTop (nhds (x / (1 - x))) :=
    hlim_geom.congr hsplit
  have hsum_eq := tendsto_nhds_unique hlim_lhs hlim_rhs
  have hval : (∑' n : ℕ, x ^ sigmaSeq (n + 1)) = x / (1 - x) - ∑' n : ℕ, x ^ tauSeq (n + 1) := by
    linarith
  exact ⟨hsum_sig, hval ▸ hsum_sig.hasSum⟩

/-- **Corollary 7.3 (Eq. (7))**: for every `x : ℝ` with `|x| < 1`,
the ordinary generating function of `ω(n)` (`A355150`, Hamming weight of `a(n)`) satisfies
`∑_{n=1}^{∞} ω(n) x^n = x / (1 - x) + P(x)`. -/
theorem corollary_7_3_weights_gf {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ ↦ (omegaSeq (n + 1) : ℝ) * x ^ (n + 1)) ∧
      HasSum (fun n : ℕ ↦ (omegaSeq (n + 1) : ℝ) * x ^ (n + 1))
        (x / (1 - x) + ∑' n : ℕ, x ^ tauSeq (n + 1)) := by
  have hsum_om : Summable (fun n : ℕ ↦ (omegaSeq (n + 1) : ℝ) * x ^ (n + 1)) := by
    have hgeom_abs : Summable (fun n : ℕ ↦ |x| ^ n) :=
      summable_geometric_of_abs_lt_one (by rwa [abs_abs] : |(|x|)| < 1)
    have hdom1 : Summable (fun n : ℕ ↦ |x| ^ (n + 1)) :=
      hgeom_abs.comp_injective (fun a b h ↦ by omega)
    let g_dom : ℕ → ℝ := fun n ↦ (2 : ℝ) * |x| ^ (n + 1)
    have hdom : Summable g_dom := hdom1.mul_left (2 : ℝ)
    refine Summable.of_norm_bounded hdom ?_
    change ∀ n, ‖(omegaSeq (n + 1) : ℝ) * x ^ (n + 1)‖ ≤ g_dom n
    intro n
    dsimp only [g_dom]
    rw [Real.norm_eq_abs, abs_mul, Nat.abs_cast, abs_pow]
    have hw : omegaSeq (n + 1) ≤ 2 := by
      rcases cor1_weight_one_or_two (n := n + 1) (by omega) with h1 | h2
      · simp only [omegaSeq, h1]; omega
      · simp only [omegaSeq, h2]; omega
    have hw_real : (omegaSeq (n + 1) : ℝ) ≤ 2 := by exact_mod_cast hw
    exact mul_le_mul_of_nonneg_right hw_real (pow_nonneg (abs_nonneg x) _)
  have hsum_tau : Summable (fun n : ℕ ↦ x ^ tauSeq (n + 1)) :=
    (theorem_7_1_generating_function_real hx).1
  have hsum_geom : Summable (fun n : ℕ ↦ x ^ (n + 1)) :=
    (hasSum_geometric_of_abs_lt_one hx).summable.comp_injective (fun a b h ↦ by omega)
  have hgeom_val : (∑' n : ℕ, x ^ (n + 1)) = x / (1 - x) := by
    have hmul : (fun n : ℕ ↦ x ^ (n + 1)) = fun n : ℕ ↦ x * x ^ n := by
      ext n; rw [pow_succ']
    rw [hmul, tsum_mul_left, (hasSum_geometric_of_abs_lt_one hx).tsum_eq, div_eq_mul_inv]
  let M : ℕ → ℕ := fun K ↦ blockRStart (K + 1) - 1
  have hsplit : ∀ K : ℕ,
      (∑ n ∈ Finset.range (M K), (omegaSeq (n + 1) : ℝ) * x ^ (n + 1)) =
        (∑ n ∈ Finset.range (M K), x ^ (n + 1)) +
          (∑ n ∈ Finset.range (2 ^ (K + 3) - 2), x ^ tauSeq (n + 1)) := by
    intro K
    have hL_eq : (∑ n ∈ Finset.range (M K), (omegaSeq (n + 1) : ℝ) * x ^ (n + 1)) =
        ∑ m ∈ Finset.Icc 1 (M K), (omegaSeq m : ℝ) * x ^ m :=
      sum_range_succ_eq_sum_Icc (fun m ↦ (omegaSeq m : ℝ) * x ^ m) (M K)
    have hG_eq : (∑ n ∈ Finset.range (M K), x ^ (n + 1)) = ∑ m ∈ Finset.Icc 1 (M K), x ^ m :=
      sum_range_succ_eq_sum_Icc (fun m ↦ x ^ m) (M K)
    have hterm : ∀ m ∈ Finset.Icc 1 (M K),
        (omegaSeq m : ℝ) * x ^ m = x ^ m + (if IsWeightTwoIndex m then x ^ m else 0) := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      rcases isWeightOneIndex_xor_isWeightTwoIndex hm.1 with ⟨h1, hn2⟩ | ⟨h2, _⟩
      · have hw1 : (omegaSeq m : ℝ) = 1 := by exact_mod_cast h1.2
        simp only [hw1, hn2, ↓reduceIte, one_mul, add_zero]
      · have hw2 : (omegaSeq m : ℝ) = 2 := by exact_mod_cast h2.2
        simp only [hw2, h2, ↓reduceIte]
        ring
    have h2_eq : (∑ m ∈ Finset.Icc 1 (M K), (if IsWeightTwoIndex m then x ^ m else 0)) =
        ∑ n ∈ Finset.range (2 ^ (K + 3) - 2), x ^ tauSeq (n + 1) := by
      rw [← Finset.sum_filter]
      have hset : (Finset.Icc 1 (M K)).filter IsWeightTwoIndex =
          (weightTwoThroughBlock K).toFinset := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_Icc, List.mem_toFinset, M]
        constructor
        · rintro ⟨⟨_, hm2⟩, hmem⟩
          exact (mem_weightTwoThroughBlock_iff (by omega)).mp hmem
        · intro hmem
          have hb := (pairwise_weightTwoThroughBlock K).2 m hmem
          exact ⟨⟨hb.1, by omega⟩, (mem_weightTwoThroughBlock_iff hb.2).mpr hmem⟩
      rw [hset, List.sum_toFinset _ (pairwise_weightTwoThroughBlock K).1.nodup]
      have hlen := length_weightTwoThroughBlock K
      have hcongr : ∑ n ∈ Finset.range (2 ^ (K + 3) - 2), x ^ tauSeq (n + 1) =
          ∑ n ∈ Finset.range (weightTwoThroughBlock K).length,
            x ^ ((weightTwoThroughBlock K).getD n 0) := by
        refine Finset.sum_congr (congrArg Finset.range hlen.symm) fun n hn ↦ ?_
        have hn' : n < (weightTwoThroughBlock K).length := Finset.mem_range.mp hn
        rw [tauSeq_eq_weightTwoThroughBlock_getElem (K := K) (by omega), List.getElem_eq_getD]
      rw [hcongr, sum_range_getD_eq]
    rw [hL_eq, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, hG_eq, h2_eq]
  have hM_tendsto : Filter.Tendsto M Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun K hK ↦ ?_⟩
    dsimp [M]; rw [blockRStart_def, muSeq_two_mul (by omega)]
    have hb : K + 1 ≤ 2 ^ (K + 1) := (Nat.lt_two_pow_self (n := K + 1)).le
    omega
  have htau_idx_tendsto :
      Filter.Tendsto (fun K : ℕ ↦ 2 ^ (K + 3) - 2) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun K hK ↦ ?_⟩
    have hb : K + 3 ≤ 2 ^ (K + 3) := (Nat.lt_two_pow_self (n := K + 3)).le
    omega
  have hlim_om : Filter.Tendsto
      (fun K ↦ ∑ n ∈ Finset.range (M K), (omegaSeq (n + 1) : ℝ) * x ^ (n + 1))
      Filter.atTop (nhds (∑' n : ℕ, (omegaSeq (n + 1) : ℝ) * x ^ (n + 1))) :=
    hsum_om.hasSum.tendsto_sum_nat.comp hM_tendsto
  have hlim_rhs : Filter.Tendsto
      (fun K ↦ (∑ n ∈ Finset.range (M K), x ^ (n + 1)) +
        (∑ n ∈ Finset.range (2 ^ (K + 3) - 2), x ^ tauSeq (n + 1)))
      Filter.atTop
      (nhds (x / (1 - x) + ∑' n : ℕ, x ^ tauSeq (n + 1))) := by
    rw [← hgeom_val]
    exact (hsum_geom.hasSum.tendsto_sum_nat.comp hM_tendsto).add
      (hsum_tau.hasSum.tendsto_sum_nat.comp htau_idx_tendsto)
  have hlim_lhs : Filter.Tendsto
      (fun K ↦ (∑ n ∈ Finset.range (M K), x ^ (n + 1)) +
        (∑ n ∈ Finset.range (2 ^ (K + 3) - 2), x ^ tauSeq (n + 1)))
      Filter.atTop (nhds (∑' n : ℕ, (omegaSeq (n + 1) : ℝ) * x ^ (n + 1))) :=
    hlim_om.congr hsplit
  have hval := tendsto_nhds_unique hlim_lhs hlim_rhs
  exact ⟨hsum_om, hval ▸ hsum_om.hasSum⟩

end Papers.arxiv_2209_04108.BinaryTwoUp
