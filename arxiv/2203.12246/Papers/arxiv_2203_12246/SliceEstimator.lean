module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhihuai Chen, Siyao Guo, Qian Li, Chengyu
   Lin, Xiaoming Sun, "New Distinguishers for Negation-Limited Weak Pseudorandom Functions",
   arXiv:2203.12246, https://arxiv.org/abs/2203.12246. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Cslib.Computability.Circuit.Boolean.Basic
public import Cslib.Computability.Circuit.Synthesis
public import Cslib.Probability.PMF
public import CslibFrontier.Computability.Circuit.Boolean.Word
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2203_12246.BasicInequalities
public import Papers.arxiv_2203_12246.CircuitArith
public import Papers.arxiv_2203_12246.SliceBasis
public import Papers.arxiv_2203_12246.SliceFourier

import CslibFrontier.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Combinatorics.Hoeffding
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.UniformBridge
import CslibFrontier.Probability.Product
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.BitVec
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Slice Fourier Estimators, Soundness Tails, and Algorithm 1 Circuit Synthesis

Shared fixed-point slice Fourier estimation primitives, De Morgan circuit synthesis bounds for
Algorithm 1 (`alg:distinguisher`), and uniform random-function Hoeffding soundness bounds for
Chen, Guo, Li, Lin, and Sun, *New Distinguishers for Negation-Limited Weak Pseudorandom Functions*
(`arXiv:2203.12246`, `paper.tex:422-478`).

## Main definitions

* `Papers.arxiv_2203_12246.estPosWord`, `estNegWord`, `estAbsWord`: unsigned `BitVec w`
  accumulators for empirical slice inner products `⟨f|_r, χ_B⟩`.
* `Papers.arxiv_2203_12246.sliceScoreWord`, `sliceDistinguisherFn`: fixed-point integer
  implementation of Algorithm 1 (`alg:distinguisher`).

## Main results

* `Papers.arxiv_2203_12246.exists_circuit_sliceDistinguisher`: explicit De Morgan circuit gate
  bound for Algorithm 1.
* `Papers.arxiv_2203_12246.sliceScoreWord_approx`: deterministic `1 / 32` fixed-point accuracy.
* `Papers.arxiv_2203_12246.random_low_weight_all_slices`: uniform random-function soundness.
* `Papers.arxiv_2203_12246.sample_good_event_prob`: Hoeffding sample estimation union bound.
-/

public section

namespace Papers.arxiv_2203_12246

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Probability Finset Real
open scoped BigOperators

/-- For any `d ≤ min r (n - r)`, `sliceLevelWeight f d` equals
`∑_{B ∈ ℬ_{n, d}} ⟨f, χ_B⟩² / ‖χ_B‖₂²` uniformly for both `r ≤ n / 2` and `r > n / 2`. -/
theorem sliceLevelWeight_eq_sum_inner_sq_div {n r d : ℕ} (hr : r ≤ n)
    (hd1 : d ≤ r) (hd2 : d ≤ n - r) (f : Slice n r → ℝ) :
    sliceLevelWeight f d =
      ∑ B : TopSet n d,
        (sliceInner f (fun x : Slice n r => chiBasis B x.1)) ^ 2 /
          sliceNormSq (fun x : Slice n r => chiBasis B x.1) := by
  rw [sliceLevelWeight_eq_sum]
  refine Finset.sum_congr rfl fun B _ => ?_
  have hpos : 0 < sliceNormSq (fun x : Slice n r => chiBasis B x.1) :=
    sliceNormSq_chiBasis_pos hr hd1 hd2 B
  by_cases hhalf : 2 * r ≤ n
  · rw [youngFourierCoeff_of_le_half hhalf]
    field_simp [ne_of_gt hpos]
  · have hgt : n < 2 * r := not_le.mp hhalf
    rw [youngFourierCoeff_of_gt_half hgt, sliceNormSq_chiBasisDual]
    have hdual : sliceInner f (fun x : Slice n r => chiBasisDual B x.1) =
        (-1 : ℝ) ^ d * sliceInner f (fun x : Slice n r => chiBasis B x.1) := by
      simp_rw [chiBasisDual_eq_neg_one_pow_mul]
      rw [sliceInner_comm, sliceInner_smul_left, sliceInner_comm]
    rw [hdual, div_pow, mul_pow, ← pow_mul, mul_comm d 2, pow_mul]
    norm_num
    field_simp [ne_of_gt hpos]

/-- Pointwise bound `|χ_B(x)| ≤ n^d` for every bitstring `x : BitString n`. -/
theorem abs_chiBasis_le_pow {n d : ℕ} (B : TopSet n d) (x : BitString n) :
    |chiBasis B x| ≤ (n : ℝ) ^ d := by
  rw [chiBasis_eq_sum]
  calc |∑ A ∈ Finset.univ.filter (fun A : Fin d ↪ Fin n => SeqLt A B.1), chiPair A B.1 x|
      ≤ ∑ A ∈ Finset.univ.filter (fun A : Fin d ↪ Fin n => SeqLt A B.1), |chiPair A B.1 x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _A ∈ Finset.univ.filter (fun A : Fin d ↪ Fin n => SeqLt A B.1), (1 : ℝ) :=
        Finset.sum_le_sum fun A _ => abs_chiPair_le_one A B.1 x
    _ = ((Finset.univ.filter (fun A : Fin d ↪ Fin n => SeqLt A B.1)).card : ℝ) := by simp
    _ ≤ (n : ℝ) ^ d := by
        have hle : (Finset.univ.filter (fun A : Fin d ↪ Fin n => SeqLt A B.1)).card ≤
            Fintype.card (Fin d → Fin n) :=
          (Finset.card_le_univ _).trans
            (Fintype.card_le_of_injective (fun f : Fin d ↪ Fin n => (f : Fin d → Fin n))
              fun _ _ h => DFunLike.ext' h)
        simpa [Fintype.card_fun, Fintype.card_fin] using (Nat.cast_le (α := ℝ)).mpr hle

/-- Pointwise bound `|⟨f, χ_B⟩| ≤ n^d` for any `{±1}`-valued function `f` on `Slice n r`. -/
theorem abs_sliceInner_chiBasis_le {n r d : ℕ} (hr : r ≤ n)
    (f : Slice n r → ℝ) (hf : ∀ x, |f x| ≤ 1) (B : TopSet n d) :
    |sliceInner f (fun x : Slice n r => chiBasis B x.1)| ≤ (n : ℝ) ^ d := by
  rw [sliceInner_eq_sum_div]
  have hch_pos : (0 : ℝ) < (n.choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hr)
  rw [abs_div, abs_of_pos hch_pos, div_le_iff₀ hch_pos]
  calc |∑ x : Slice n r, f x * chiBasis B x.1|
      ≤ ∑ x : Slice n r, |f x * chiBasis B x.1| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x : Slice n r, (n : ℝ) ^ d := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [abs_mul]
        calc |f x| * |chiBasis B x.1| ≤ 1 * (n : ℝ) ^ d :=
              mul_le_mul (hf x) (abs_chiBasis_le_pow B x.1) (abs_nonneg _) (by norm_num)
          _ = (n : ℝ) ^ d := one_mul _
    _ = (n : ℝ) ^ d * (n.choose r : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, card_slice, nsmul_eq_mul, mul_comm]

/-- For `{±1}`-valued `f` on `Slice n r`, `W^{≤ d}(f) + W^{> d}(f) = 1`. -/
theorem sliceWeightLe_add_sliceWeightGt_eq_one {n r d : ℕ} (hr : r ≤ n)
    (f : Slice n r → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1) :
    sliceWeightLe f d + sliceWeightGt f d = 1 := by
  rw [sliceWeightLe_add_sliceWeightGt, slice_parseval hr, sliceNormSq_eq_inner,
    sliceInner_eq_sum_div]
  have hsq : ∀ x : Slice n r, f x * f x = 1 := fun x => by
    rcases hf x with h | h <;> rw [h] <;> norm_num
  simp_rw [hsq]
  rw [Finset.sum_const, Finset.card_univ, card_slice, nsmul_eq_mul, mul_one,
    div_self (ne_of_gt (Nat.cast_pos.mpr (Nat.choose_pos hr)))]

/-- Uniform expectation of `1_{|x| = r} * signVal(h x) * χ_B(x)` over `{0, 1}ⁿ` equals
`(C(n, r) / 2ⁿ) * ⟨(signVal ∘ h)|_r, χ_B⟩`. -/
theorem expect_indicator_signVal_chiBasis {n r d : ℕ} (hr : r ≤ n)
    (h : BooleanFunction n) (B : TopSet n d) :
    ∑ x : BitString n,
        ((PMF.uniformOfFintype (BitString n)) x).toReal *
          ((if weight x = r then (1 : ℝ) else 0) * signVal (h x) * chiBasis B x) =
      ((n.choose r : ℝ) / (2 : ℝ) ^ n) *
        sliceInner (sliceRestrict (fun x => signVal (h x)) r)
          (fun x : Slice n r => chiBasis B x.1) := by
  have hcard : Fintype.card (BitString n) = 2 ^ n := by rw [Fintype.card_pi]; simp
  have hunif : ∀ x : BitString n,
      ((PMF.uniformOfFintype (BitString n)) x).toReal = (1 : ℝ) / (2 : ℝ) ^ n := fun x => by
    simp [PMF.uniformOfFintype_apply, hcard]
  simp_rw [hunif, ← Finset.mul_sum]
  rw [sliceInner_eq_sum_div]
  have hsum : ∑ x : BitString n,
        (if weight x = r then (1 : ℝ) else 0) * signVal (h x) * chiBasis B x =
      ∑ x : Slice n r, sliceRestrict (fun z => signVal (h z)) r x * chiBasis B x.1 := by
    have hfilt : ∑ x : BitString n,
          (if weight x = r then (1 : ℝ) else 0) * signVal (h x) * chiBasis B x =
        ∑ x ∈ Finset.univ.filter (fun x : BitString n => weight x = r),
          signVal (h x) * chiBasis B x := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> ring
    rw [hfilt]
    refine Finset.sum_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ hEq => congrArg Subtype.val hEq)
      (fun y _ => ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, rfl⟩)
      (fun _ _ => by simp [sliceRestrict_apply])
  rw [hsum]
  have hch_ne : (n.choose r : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (Nat.choose_pos hr))
  field_simp [hch_ne]

/-! ### Algorithm 1: Fixed-point De Morgan circuit construction (`alg:distinguisher`) -/

/-- Canonical list of all `(d', B)` pairs with `d' ≤ d` and `B ∈ ℬ_{n, d'}`. -/
noncomputable def topSetPairs (n d : ℕ) : List (Σ d' : Fin (d + 1), TopSet n d'.1) :=
  (Finset.univ : Finset (Σ d' : Fin (d + 1), TopSet n d'.1)).toList

/-- Defining equation of `topSetPairs`. -/
theorem topSetPairs_eq (n d : ℕ) :
    topSetPairs n d = (Finset.univ : Finset (Σ d' : Fin (d + 1), TopSet n d'.1)).toList := by rfl

/-- Upper bound on the length of `topSetPairs n d`. -/
theorem length_topSetPairs_le (n d : ℕ) :
    (topSetPairs n d).length ≤ (n + 1) ^ d := by
  unfold topSetPairs
  rw [Finset.length_toList, Finset.card_univ, Fintype.card_sigma,
    Fin.sum_univ_eq_sum_range (fun d' => Fintype.card (TopSet n d'))]
  exact sum_card_topSet_le_pow n d

private theorem card_sigma_topSet_le_real (n d : ℕ) :
    (Fintype.card (Σ d' : Fin (d + 1), TopSet n d'.1) : ℝ) ≤ (n + 1 : ℝ) ^ d := by
  have hnat : Fintype.card (Σ d' : Fin (d + 1), TopSet n d'.1) ≤ (n + 1) ^ d := by
    rw [Fintype.card_sigma, Fin.sum_univ_eq_sum_range (fun d' => Fintype.card (TopSet n d'))]
    exact sum_card_topSet_le_pow n d
  exact_mod_cast hnat

/-- Canonical list of all `A : Fin d ↪ Fin n` strictly below `B` in `SeqLt`. -/
noncomputable def seqLtList {n d : ℕ} (B : TopSet n d) : List (Fin d ↪ Fin n) :=
  (Finset.univ.filter (fun A : Fin d ↪ Fin n => SeqLt A B.1)).toList

/-- Formula characterization of `seqLtList`. -/
theorem seqLtList_eq {n d : ℕ} (B : TopSet n d) :
    seqLtList B = (Finset.univ.filter (fun A : Fin d ↪ Fin n => SeqLt A B.1)).toList := by rfl

/-- Upper bound on the length of `seqLtList B`. -/
theorem length_seqLtList_le {n d : ℕ} (B : TopSet n d) :
    (seqLtList B).length ≤ n ^ d := by
  unfold seqLtList
  rw [Finset.length_toList]
  calc (Finset.univ.filter (fun A : Fin d ↪ Fin n => SeqLt A B.1)).card
      ≤ Fintype.card (Fin d ↪ Fin n) := Finset.card_le_univ _
    _ ≤ Fintype.card (Fin d → Fin n) :=
        Fintype.card_le_of_injective (fun f : Fin d ↪ Fin n => (f : Fin d → Fin n))
          fun _ _ h => DFunLike.ext' h
    _ = n ^ d := by simp

/-- Positive indicator bit for `1_{|x_j| = r} * signVal(y_j) * χ_{A, B}(x_j) = +1`. -/
def sampleTermPos {m n d : ℕ} (r : ℕ) (A : Fin d ↪ Fin n) (B : TopSet n d)
    (z : BitString (m * (n + 1))) (j : Fin m) : Bool :=
  let x := unpackSampleX z j
  let y := unpackSampleY z j
  decide (weight x = r) && ((!y && chiPairPos A B.1 x) || (y && chiPairNeg A B.1 x))

/-- Negative indicator bit for `1_{|x_j| = r} * signVal(y_j) * χ_{A, B}(x_j) = -1`. -/
def sampleTermNeg {m n d : ℕ} (r : ℕ) (A : Fin d ↪ Fin n) (B : TopSet n d)
    (z : BitString (m * (n + 1))) (j : Fin m) : Bool :=
  let x := unpackSampleX z j
  let y := unpackSampleY z j
  decide (weight x = r) && ((!y && chiPairNeg A B.1 x) || (y && chiPairPos A B.1 x))

/-- Exact real-valued identity for `sampleTermPos - sampleTermNeg`. -/
theorem sampleTermPos_sub_neg {m n d : ℕ} (r : ℕ) (A : Fin d ↪ Fin n) (B : TopSet n d)
    (z : BitString (m * (n + 1))) (j : Fin m) :
    ((sampleTermPos r A B z j).toNat : ℝ) - ((sampleTermNeg r A B z j).toNat : ℝ) =
      (if weight (unpackSampleX z j) = r then (1 : ℝ) else 0) *
        signVal (unpackSampleY z j) * chiPair A B.1 (unpackSampleX z j) := by
  unfold sampleTermPos sampleTermNeg
  dsimp only
  rw [chiPair_eq_pos_sub_neg]
  by_cases hwt : weight (unpackSampleX z j) = r
  · simp only [hwt, decide_true, Bool.true_and, ↓reduceIte, one_mul]
    cases unpackSampleY z j <;>
      cases chiPairPos A B.1 (unpackSampleX z j) <;>
      cases chiPairNeg A B.1 (unpackSampleX z j) <;>
      simp [signVal_false, signVal_true]
  · simp [hwt]

/-- Pairs `(j, A)` over `j : Fin m` and `A < B`. -/
noncomputable def samplePairList (m : ℕ) {n d : ℕ} (B : TopSet n d) :
    List (Fin m × (Fin d ↪ Fin n)) :=
  (List.finRange m).flatMap fun j => (seqLtList B).map fun A => (j, A)

/-- Uniform pointwise bound on the sum of a mapped natural-number list. -/
theorem list_sum_map_le_mul {α : Type*} (l : List α) (f : α → ℕ) (c : ℕ)
    (hf : ∀ a ∈ l, f a ≤ c) : (l.map f).sum ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := hf a (List.mem_cons_self ..)
    have h2 := ih (fun b hb => hf b (List.mem_cons_of_mem a hb))
    nlinarith

/-- Sum of a `Finset.toList` equals the `Finset.sum`. -/
theorem finset_sum_toList_real {α : Type*} (s : Finset α) (f : α → ℝ) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

/-- Sum of a mapped `flatMap` over reals. -/
private theorem list_sum_flatMap_real {α β : Type*} (l : List α) (f : α → List β) (g : β → ℝ) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

theorem length_samplePairList_le (m : ℕ) {n d : ℕ} (B : TopSet n d) :
    (samplePairList m B).length ≤ m * n ^ d := by
  unfold samplePairList
  rw [List.length_flatMap]
  have hle := list_sum_map_le_mul (List.finRange m)
    (fun _ => ((seqLtList B).map fun A : Fin d ↪ Fin n => A).length) (n ^ d) (fun _ _ => by
      simpa [List.length_map] using length_seqLtList_le B)
  have hEq :
      ((List.finRange m).map fun j => ((seqLtList B).map fun A => (j, A)).length).sum =
      ((List.finRange m).map fun _ =>
        ((seqLtList B).map fun A : Fin d ↪ Fin n => A).length).sum := by
    congr 1
    refine List.map_congr_left fun _ _ => by simp
  rw [hEq]
  simpa [List.length_finRange] using hle

/-- Accumulated positive count in `BitVec w` for `(r, B)`. -/
noncomputable def estPosWord (w m : ℕ) {n d : ℕ} (r : ℕ) (B : TopSet n d)
    (z : BitString (m * (n + 1))) : BitVec w :=
  bitVecSum ((samplePairList m B).map fun p => BitVec.ofNat w (sampleTermPos r p.2 B z p.1).toNat)

/-- Accumulated negative count in `BitVec w` for `(r, B)`. -/
noncomputable def estNegWord (w m : ℕ) {n d : ℕ} (r : ℕ) (B : TopSet n d)
    (z : BitString (m * (n + 1))) : BitVec w :=
  bitVecSum ((samplePairList m B).map fun p => BitVec.ofNat w (sampleTermNeg r p.2 B z p.1).toNat)

/-- Unsigned absolute inner-product accumulator `|pos - neg|` in `BitVec w`. -/
noncomputable def estAbsWord (w m : ℕ) {n d : ℕ} (r : ℕ) (B : TopSet n d)
    (z : BitString (m * (n + 1))) : BitVec w :=
  wordAbsSub (estPosWord w m r B z) (estNegWord w m r B z)

/-- Exact signed representation and magnitude bounds for `estPosWord` and `estNegWord` when
`0 < w` and `m * n ^ d < 2 ^ w`. -/
theorem toNat_estPosNeg_spec {w m n d : ℕ} (r : ℕ) (B : TopSet n d)
    (hw_pos : 0 < w) (hw : m * n ^ d < 2 ^ w) (z : BitString (m * (n + 1))) :
    (estPosWord w m r B z).toNat ≤ m * n ^ d ∧
    (estNegWord w m r B z).toNat ≤ m * n ^ d ∧
    ((estPosWord w m r B z).toNat : ℝ) - ((estNegWord w m r B z).toNat : ℝ) =
      ∑ j : Fin m,
        (if weight (unpackSampleX z j) = r then (1 : ℝ) else 0) *
          signVal (unpackSampleY z j) * chiBasis B (unpackSampleX z j) := by
  have h1lt : 1 < 2 ^ w := by
    calc 1 < 2 ^ 1 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw_pos
  have hbit : ∀ b : Bool, (BitVec.ofNat w b.toNat).toNat = b.toNat := fun b => by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (lt_of_le_of_lt (by cases b <;> simp) h1lt)
  have hsum_pos_le : (((samplePairList m B).map fun p =>
      BitVec.ofNat w (sampleTermPos r p.2 B z p.1).toNat).map BitVec.toNat).sum ≤ m * n ^ d := by
    rw [List.map_map]
    have hle := list_sum_map_le_mul (samplePairList m B)
      (fun p => (BitVec.ofNat w (sampleTermPos r p.2 B z p.1).toNat).toNat) 1 fun p _ => by
        rw [hbit]; cases sampleTermPos r p.2 B z p.1 <;> simp
    rw [mul_one] at hle
    exact hle.trans (length_samplePairList_le m B)
  have hsum_neg_le : (((samplePairList m B).map fun p =>
      BitVec.ofNat w (sampleTermNeg r p.2 B z p.1).toNat).map BitVec.toNat).sum ≤ m * n ^ d := by
    rw [List.map_map]
    have hle := list_sum_map_le_mul (samplePairList m B)
      (fun p => (BitVec.ofNat w (sampleTermNeg r p.2 B z p.1).toNat).toNat) 1 fun p _ => by
        rw [hbit]; cases sampleTermNeg r p.2 B z p.1 <;> simp
    rw [mul_one] at hle
    exact hle.trans (length_samplePairList_le m B)
  have hpos_eq : (estPosWord w m r B z).toNat =
      (((samplePairList m B).map fun p =>
        BitVec.ofNat w (sampleTermPos r p.2 B z p.1).toNat).map BitVec.toNat).sum :=
    toNat_bitVecSum_of_lt _ (lt_of_le_of_lt hsum_pos_le hw)
  have hneg_eq : (estNegWord w m r B z).toNat =
      (((samplePairList m B).map fun p =>
        BitVec.ofNat w (sampleTermNeg r p.2 B z p.1).toNat).map BitVec.toNat).sum :=
    toNat_bitVecSum_of_lt _ (lt_of_le_of_lt hsum_neg_le hw)
  refine ⟨hpos_eq.le.trans hsum_pos_le, hneg_eq.le.trans hsum_neg_le, ?_⟩
  rw [hpos_eq, hneg_eq]
  simp only [List.map_map, Function.comp_def, hbit]
  have hflat : ∀ (g : Fin m → (Fin d ↪ Fin n) → ℝ),
      (((samplePairList m B).map fun p => g p.1 p.2).sum) =
        ∑ j : Fin m, ∑ A ∈ Finset.univ.filter (fun A : Fin d ↪ Fin n => SeqLt A B.1), g j A := by
    intro g
    unfold samplePairList
    rw [list_sum_flatMap_real]
    have hmap : ∀ (f : Fin m → ℝ), ((List.finRange m).map f).sum = ∑ j : Fin m, f j := by
      intro f
      have hof : (List.finRange m).map f = List.ofFn f := by
        apply List.ext_getElem <;> simp
      rw [hof, List.sum_ofFn]
    rw [hmap]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [List.map_map]
    unfold seqLtList
    exact finset_sum_toList_real _ _
  have hcast_sum : ∀ (l : List (Fin m × (Fin d ↪ Fin n))) (g : Fin m × (Fin d ↪ Fin n) → ℕ),
      ((l.map g).sum : ℝ) = (l.map fun p => (g p : ℝ)).sum := by
    intro l g
    induction l with
    | nil => simp
    | cons a l ih => simp [ih]
  rw [hcast_sum, hcast_sum, hflat (fun j A => ((sampleTermPos r A B z j).toNat : ℝ)),
    hflat (fun j A => ((sampleTermNeg r A B z j).toNat : ℝ)), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_sub_distrib]
  simp_rw [sampleTermPos_sub_neg, chiBasis_eq_sum, Finset.mul_sum]

/-- Exact real value of `estAbsWord` when `0 < w` and `m * n ^ d < 2 ^ w`. -/
theorem toNat_estAbsWord_real {w m n d : ℕ} (r : ℕ) (B : TopSet n d)
    (hw_pos : 0 < w) (hw : m * n ^ d < 2 ^ w) (z : BitString (m * (n + 1))) :
    ((estAbsWord w m r B z).toNat : ℝ) =
      |∑ j : Fin m,
        (if weight (unpackSampleX z j) = r then (1 : ℝ) else 0) *
          signVal (unpackSampleY z j) * chiBasis B (unpackSampleX z j)| := by
  unfold estAbsWord
  rw [toNat_wordAbsSub_real, (toNat_estPosNeg_spec r B hw_pos hw z).2.2]

/-- Integer weight `⌊M_scale / (m² · p_r² · ‖χ_B‖₂²)⌋` for fixed-point accumulation. -/
noncomputable def scaledWeight (M_scale m n r d : ℕ) (B : TopSet n d) : ℕ :=
  let pr : ℝ := (n.choose r : ℝ) / (2 : ℝ) ^ n
  ⌊(M_scale : ℝ) / ((m : ℝ) ^ 2 * pr ^ 2 * sliceNormSq (fun x : Slice n r => chiBasis B x.1))⌋₊

/-- Accumulated fixed-point score `S_int(r)` for slice `r` in `BitVec w`. -/
noncomputable def sliceScoreWord (w M_scale m n d r : ℕ)
    (z : BitString (m * (n + 1))) : BitVec w :=
  bitVecSum ((topSetPairs n d).map fun p =>
    (estAbsWord w m r p.2 z * estAbsWord w m r p.2 z) *
      BitVec.ofNat w (scaledWeight M_scale m n r p.1.1 p.2))

/-- **Algorithm 1** (`alg:distinguisher`, `paper.tex:430-452`): accepts iff some slice
`r ∈ [L, U]` has scaled low-degree weight estimate `S_int(r) ≥ ⌊(3 / 8) M_scale⌋`. -/
noncomputable def sliceDistinguisherFn (w M_scale m n d L U : ℕ) :
    BooleanFunction (m * (n + 1)) :=
  fun z => decide (∃ r ∈ Finset.Icc L U,
    BitVec.ofNat w (3 * M_scale / 8) ≤ sliceScoreWord w M_scale m n d r z)

/-! ### Circuit synthesis for Algorithm 1 -/

/-- Synthesizing both `estPosWord` and `estNegWord` from any ambient wire set `s` containing
the unpacked input and label bits of `z_fn z`. -/
theorem synthesis_estPosNeg_general {N w m n d : ℕ} {s : Set (BooleanFunction N)}
    (z_fn : BitString N → BitString (m * (n + 1)))
    (hx_in : ∀ (j : Fin m) (i : Fin n), (fun z => unpackSampleX (z_fn z) j i) ∈ s)
    (hy_in : ∀ j : Fin m, (fun z => unpackSampleY (z_fn z) j) ∈ s)
    (r : ℕ) (B : TopSet n d) (hn : n < 2 ^ w) (hr : r < 2 ^ w) :
    Synthesis interpretation s
      (wordWires (fun z => estPosWord w m r B (z_fn z)) ∪
        wordWires (fun z => estNegWord w m r B (z_fn z)))
      (2 * (w + m * n ^ d * (n * (12 * w + 2) + 15 * w + 11 * d + 17))) := by
  have hterm_pos : ∀ p ∈ samplePairList m B,
      Synthesis interpretation s
        (wordWires fun z => BitVec.ofNat w (sampleTermPos r p.2 B (z_fn z) p.1).toNat)
        (n * (12 * w + 2) + 3 * w + 11 * d + 15) := by
    intro p _
    let j := p.1
    let A := p.2
    have hwt := synthesis_weight_eq (w := w) (r := r)
      (fun i z => unpackSampleX (z_fn z) j i) (hx_in j) hn hr
    have hchi := synthesis_chiPairFlags (s := s)
      (fun z => unpackSampleX (z_fn z) j) (hx_in j) A B.1
    have hbase := hwt.union hchi
    let s1 := s ∪ ({fun z : BitString N => decide (weight (unpackSampleX (z_fn z) j) = r)} ∪
      {fun z : BitString N => chiPairPos A B.1 (unpackSampleX (z_fn z) j),
       fun z : BitString N => chiPairNeg A B.1 (unpackSampleX (z_fn z) j)})
    have h1 : (fun z : BitString N => decide (weight (unpackSampleX (z_fn z) j) = r)) ∈ s1 :=
      Or.inr (Or.inl rfl)
    have h2 : (fun z : BitString N => unpackSampleY (z_fn z) j) ∈ s1 := Or.inl (hy_in j)
    have h3 : (fun z : BitString N => chiPairPos A B.1 (unpackSampleX (z_fn z) j)) ∈ s1 :=
      Or.inr (Or.inr (Or.inl rfl))
    have h4 : (fun z : BitString N => chiPairNeg A B.1 (unpackSampleX (z_fn z) j)) ∈ s1 :=
      Or.inr (Or.inr (Or.inr rfl))
    have hcomb :
        Synthesis interpretation s1 {fun z : BitString N => sampleTermPos r A B (z_fn z) j} 6 := by
      have ha : Synthesis interpretation s1
          {fun z => !unpackSampleY (z_fn z) j && chiPairPos A B.1 (unpackSampleX (z_fn z) j)} 2 :=
        (Synthesis.of_mem h2).not.and (Synthesis.of_mem h3)
      have hb : Synthesis interpretation s1
          {fun z => unpackSampleY (z_fn z) j && chiPairNeg A B.1 (unpackSampleX (z_fn z) j)} 1 :=
        (Synthesis.of_mem h2).and (Synthesis.of_mem h4)
      exact ((Synthesis.of_mem h1).and (ha.or hb)).mono Set.Subset.rfl Set.Subset.rfl (by omega)
    have hword :
        Synthesis interpretation (s ∪ {fun z : BitString N => sampleTermPos r A B (z_fn z) j})
          (wordWires fun z => BitVec.ofNat w (sampleTermPos r A B (z_fn z) j).toNat) 1 :=
      synthesis_word_ofBool (Or.inr rfl)
    exact ((hbase.trans hcomb).trans hword).mono Set.Subset.rfl Set.Subset.rfl (by omega)
  have hterm_neg : ∀ p ∈ samplePairList m B,
      Synthesis interpretation s
        (wordWires fun z => BitVec.ofNat w (sampleTermNeg r p.2 B (z_fn z) p.1).toNat)
        (n * (12 * w + 2) + 3 * w + 11 * d + 15) := by
    intro p _
    let j := p.1
    let A := p.2
    have hwt := synthesis_weight_eq (w := w) (r := r)
      (fun i z => unpackSampleX (z_fn z) j i) (hx_in j) hn hr
    have hchi := synthesis_chiPairFlags (s := s)
      (fun z => unpackSampleX (z_fn z) j) (hx_in j) A B.1
    have hbase := hwt.union hchi
    let s1 := s ∪ ({fun z : BitString N => decide (weight (unpackSampleX (z_fn z) j) = r)} ∪
      {fun z : BitString N => chiPairPos A B.1 (unpackSampleX (z_fn z) j),
       fun z : BitString N => chiPairNeg A B.1 (unpackSampleX (z_fn z) j)})
    have h1 : (fun z : BitString N => decide (weight (unpackSampleX (z_fn z) j) = r)) ∈ s1 :=
      Or.inr (Or.inl rfl)
    have h2 : (fun z : BitString N => unpackSampleY (z_fn z) j) ∈ s1 := Or.inl (hy_in j)
    have h3 : (fun z : BitString N => chiPairPos A B.1 (unpackSampleX (z_fn z) j)) ∈ s1 :=
      Or.inr (Or.inr (Or.inl rfl))
    have h4 : (fun z : BitString N => chiPairNeg A B.1 (unpackSampleX (z_fn z) j)) ∈ s1 :=
      Or.inr (Or.inr (Or.inr rfl))
    have hcomb :
        Synthesis interpretation s1 {fun z : BitString N => sampleTermNeg r A B (z_fn z) j} 6 := by
      have ha : Synthesis interpretation s1
          {fun z => !unpackSampleY (z_fn z) j && chiPairNeg A B.1 (unpackSampleX (z_fn z) j)} 2 :=
        (Synthesis.of_mem h2).not.and (Synthesis.of_mem h4)
      have hb : Synthesis interpretation s1
          {fun z => unpackSampleY (z_fn z) j && chiPairPos A B.1 (unpackSampleX (z_fn z) j)} 1 :=
        (Synthesis.of_mem h2).and (Synthesis.of_mem h3)
      exact ((Synthesis.of_mem h1).and (ha.or hb)).mono Set.Subset.rfl Set.Subset.rfl (by omega)
    have hword :
        Synthesis interpretation (s ∪ {fun z : BitString N => sampleTermNeg r A B (z_fn z) j})
          (wordWires fun z => BitVec.ofNat w (sampleTermNeg r A B (z_fn z) j).toNat) 1 :=
      synthesis_word_ofBool (Or.inr rfl)
    exact ((hbase.trans hcomb).trans hword).mono Set.Subset.rfl Set.Subset.rfl (by omega)
  have hpos := synthesis_word_sum_list (samplePairList m B)
    (fun p z => BitVec.ofNat w (sampleTermPos r p.2 B (z_fn z) p.1).toNat) hterm_pos
  have hneg := synthesis_word_sum_list (samplePairList m B)
    (fun p z => BitVec.ofNat w (sampleTermNeg r p.2 B (z_fn z) p.1).toNat) hterm_neg
  have hlen := length_samplePairList_le m B
  have hbound : w + (samplePairList m B).length *
      (n * (12 * w + 2) + 3 * w + 11 * d + 15 + 12 * w + 1) ≤
      w + m * n ^ d * (n * (12 * w + 2) + 15 * w + 11 * d + 17) := by
    have hmul := Nat.mul_le_mul_right (n * (12 * w + 2) + 3 * w + 11 * d + 15 + 12 * w + 1) hlen
    have hcoeff : n * (12 * w + 2) + 3 * w + 11 * d + 15 + 12 * w + 1 ≤
        n * (12 * w + 2) + 15 * w + 11 * d + 17 := by omega
    exact Nat.add_le_add_left (hmul.trans (Nat.mul_le_mul_left _ hcoeff)) w
  exact ((hpos.mono Set.Subset.rfl Set.Subset.rfl hbound).union
    (hneg.mono Set.Subset.rfl Set.Subset.rfl hbound)).mono Set.Subset.rfl Set.Subset.rfl (by omega)

/-- Synthesizing `estAbsWord` from the packed sample inputs. -/
theorem synthesis_estAbsWord {w m n d : ℕ} (r : ℕ) (B : TopSet n d)
    (hn : n < 2 ^ w) (hr : r < 2 ^ w) :
    Synthesis interpretation (inputs (m * (n + 1))) (wordWires (estAbsWord w m r B))
      (2 * (w + m * n ^ d * (n * (12 * w + 2) + 15 * w + 11 * d + 17)) + (35 * w + 4)) := by
  let N := m * (n + 1)
  have hboth := synthesis_estPosNeg_general (s := inputs N) (w := w) (m := m) (n := n)
    (fun z => z)
    (fun j i => ⟨sampleXIdx j i, funext fun z => (unpackSampleX_apply z j i).symm⟩)
    (fun j => ⟨sampleYIdx j, funext fun z => (unpackSampleY_apply z j).symm⟩)
    r B hn hr
  have habs := synthesis_word_absSub
    (s := inputs N ∪ (wordWires (estPosWord w m r B) ∪ wordWires (estNegWord w m r B)))
    (a := estPosWord w m r B) (b := estNegWord w m r B)
    (Set.Subset.trans Set.subset_union_left Set.subset_union_right)
    (Set.Subset.trans Set.subset_union_right Set.subset_union_right)
  exact (hboth.trans habs).mono Set.Subset.rfl Set.Subset.rfl (by omega)

/-- De Morgan circuit synthesis bound for `sliceDistinguisherFn`. -/
theorem exists_circuit_sliceDistinguisher {w M_scale m n d L U : ℕ}
    (hn : 1 ≤ n) (hnw : n < 2 ^ w) (hUn : U ≤ n) :
    ∃ D : Circuit Boolean.signature (m * (n + 1)) 1,
      D.Computes interpretation (single (sliceDistinguisherFn w M_scale m n d L U)) ∧
      D.size ≤ (n + 1) * (w + (n + 1) ^ d *
        (2 * (w + m * n ^ d * (n * (12 * w + 2) + 15 * w + 11 * d + 17)) +
          26 * w ^ 2 + 52 * w + 7) + 6 * w + 4) + 1 := by
  let N := m * (n + 1)
  let cPair : ℕ :=
    2 * (w + m * n ^ d * (n * (12 * w + 2) + 15 * w + 11 * d + 17)) + 26 * w ^ 2 + 40 * w + 6
  have hslice : ∀ r ∈ Finset.Icc L U,
      Synthesis interpretation (inputs N)
        {fun z => decide (BitVec.ofNat w (3 * M_scale / 8) ≤ sliceScoreWord w M_scale m n d r z)}
        (w + (n + 1) ^ d * (cPair + 12 * w + 1) + 6 * w + 3) := by
    intro r hr
    have hrn : r ≤ n := (Finset.mem_Icc.mp hr).2.trans hUn
    have hrw : r < 2 ^ w := lt_of_le_of_lt hrn hnw
    have hterm : ∀ p ∈ topSetPairs n d,
        Synthesis interpretation (inputs N)
          (wordWires fun z =>
            (estAbsWord w m r p.2 z * estAbsWord w m r p.2 z) *
              BitVec.ofNat w (scaledWeight M_scale m n r p.1.1 p.2)) cPair := by
      intro p _
      have hd'_le : p.1.1 ≤ d := Nat.lt_succ_iff.mp p.1.2
      have habs := synthesis_estAbsWord (w := w) (m := m) r p.2 hnw hrw
      have hsq := synthesis_word_mul (s := inputs N ∪ wordWires (estAbsWord w m r p.2))
        (a := estAbsWord w m r p.2) (b := estAbsWord w m r p.2)
        Set.subset_union_right Set.subset_union_right
      have hmulc := synthesis_word_mul_const
        (s := inputs N ∪ wordWires (estAbsWord w m r p.2) ∪
          wordWires fun z => estAbsWord w m r p.2 z * estAbsWord w m r p.2 z)
        (a := fun z => estAbsWord w m r p.2 z * estAbsWord w m r p.2 z)
        Set.subset_union_right (BitVec.ofNat w (scaledWeight M_scale m n r p.1.1 p.2))
      have hcomb := (habs.comp hsq).trans (hmulc.mono
        (fun _ hg => hg.elim (fun h => h.elim Or.inl (fun h => Or.inr (Or.inl h)))
          (fun h => Or.inr (Or.inr h)))
        Set.Subset.rfl le_rfl)
      refine hcomb.mono Set.Subset.rfl Set.Subset.rfl ?_
      have hpow_le : n ^ p.1.1 ≤ n ^ d := Nat.pow_le_pow_right hn hd'_le
      have hstep : m * n ^ p.1.1 * (n * (12 * w + 2) + 15 * w + 11 * p.1.1 + 17) ≤
          m * n ^ d * (n * (12 * w + 2) + 15 * w + 11 * d + 17) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left m hpow_le) (by omega)
      dsimp only [cPair]
      omega
    have hsum := synthesis_word_sum_list (topSetPairs n d)
      (fun p z => (estAbsWord w m r p.2 z * estAbsWord w m r p.2 z) *
        BitVec.ofNat w (scaledWeight M_scale m n r p.1.1 p.2)) hterm
    have hsum' : Synthesis interpretation (inputs N) (wordWires (sliceScoreWord w M_scale m n d r))
        (w + (n + 1) ^ d * (cPair + 12 * w + 1)) :=
      hsum.mono Set.Subset.rfl Set.Subset.rfl
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (length_topSetPairs_le n d)) w)
    have hthr := Synthesis.word_const (s := inputs N ∪ wordWires (sliceScoreWord w M_scale m n d r))
      (BitVec.ofNat w (3 * M_scale / 8))
    have hcmp := synthesis_word_ule
      (s := (inputs N ∪ wordWires (sliceScoreWord w M_scale m n d r)) ∪
        wordWires (fun _ : BitString N => BitVec.ofNat w (3 * M_scale / 8)))
      (a := fun _ : BitString N => BitVec.ofNat w (3 * M_scale / 8))
      (b := sliceScoreWord w M_scale m n d r)
      Set.subset_union_right
      (Set.Subset.trans Set.subset_union_right Set.subset_union_left)
    exact ((hsum'.comp hthr).trans (hcmp.mono
      (fun _ hg => hg.elim (fun h => h.elim Or.inl (fun h => Or.inr (Or.inl h)))
        (fun h => Or.inr (Or.inr h)))
      Set.Subset.rfl le_rfl)).mono Set.Subset.rfl Set.Subset.rfl (by omega)
  have hcard_Icc : (Finset.Icc L U).card ≤ n + 1 := by
    have hsub : Finset.Icc L U ⊆ Finset.range (n + 1) := by
      intro r hr
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.mem_Icc.mp hr).2.trans hUn))
    exact (Finset.card_le_card hsub).trans (by simp)
  obtain ⟨g, hg_iff, hsyn⟩ := Synthesis.exists_exists_mem (Finset.Icc L U)
    (fun r z => decide (BitVec.ofNat w (3 * M_scale / 8) ≤ sliceScoreWord w M_scale m n d r z))
    hcard_Icc hslice
  have hsyn' : Synthesis interpretation (inputs N) {sliceDistinguisherFn w M_scale m n d L U}
      ((n + 1) * (w + (n + 1) ^ d *
        (2 * (w + m * n ^ d * (n * (12 * w + 2) + 15 * w + 11 * d + 17)) +
          26 * w ^ 2 + 52 * w + 7) + 6 * w + 4) + 1) := by
    refine (Synthesis.congr_iff hsyn fun z => ?_).mono Set.Subset.rfl Set.Subset.rfl ?_
    · rw [hg_iff z]
      simp [sliceDistinguisherFn]
    · dsimp only [cPair]
      have h1 : (w + (n + 1) ^ d *
          (2 * (w + m * n ^ d * (n * (12 * w + 2) + 15 * w + 11 * d + 17)) +
            26 * w ^ 2 + 40 * w + 6 + 12 * w + 1) + 6 * w + 3 + 1) =
          (w + (n + 1) ^ d *
          (2 * (w + m * n ^ d * (n * (12 * w + 2) + 15 * w + 11 * d + 17)) +
            26 * w ^ 2 + 52 * w + 7) + 6 * w + 4) := by ring
      rw [h1]
  exact hsyn'.exists_circuit

/-! ### Fixed-point accuracy and Hoeffding estimation for Algorithm 1 -/

/-- Under the no-overflow condition and sample accuracy `γ`, the scaled score `S_int(r) / M_scale`
approximates `W^{≤ d}[(signVal ∘ h)|_r]` within `1 / 32`. -/
theorem sliceScoreWord_approx {w M_scale m n d r : ℕ}
    (hn : 1 ≤ n) (hr1 : n ≤ 4 * r) (hr2 : 4 * r ≤ 3 * n) (hd : 8 * d ≤ n)
    (hm : 0 < m)
    (hM : 64 * (n + 1) ^ d * m ^ 2 * n ^ (2 * d) + 1 ≤ M_scale)
    (hno_ovf : ∀ z : BitString (m * (n + 1)),
      (((topSetPairs n d).map fun p =>
        ((estAbsWord w m r p.2 z * estAbsWord w m r p.2 z) *
          BitVec.ofNat w (scaledWeight M_scale m n r p.1.1 p.2)).toNat).sum) < 2 ^ w ∧
      ∀ p ∈ topSetPairs n d,
        m * n ^ p.1.1 < 2 ^ w ∧
        (estAbsWord w m r p.2 z).toNat * (estAbsWord w m r p.2 z).toNat < 2 ^ w ∧
        ((estAbsWord w m r p.2 z).toNat * (estAbsWord w m r p.2 z).toNat) *
          scaledWeight M_scale m n r p.1.1 p.2 < 2 ^ w ∧
        scaledWeight M_scale m n r p.1.1 p.2 < 2 ^ w)
    (h : BooleanFunction n) (x : Fin m → BitString n)
    (hgood : ∀ (d' : Fin (d + 1)) (B : TopSet n d'.1),
      |(∑ j : Fin m, (if weight (x j) = r then (1 : ℝ) else 0) *
          signVal (h (x j)) * chiBasis B (x j)) / (m : ℝ) -
        ((n.choose r : ℝ) / (2 : ℝ) ^ n) *
          sliceInner (sliceRestrict (fun u => signVal (h u)) r)
            (fun u : Slice n r => chiBasis B u.1)| ≤
      ((n.choose r : ℝ) / (2 : ℝ) ^ n) * ((1 : ℝ) / 32) ^ d /
        (128 * ((n + 1 : ℝ) ^ d) * ((n : ℝ) ^ d + 1))) :
    let z := packSamples fun j => (x j, h (x j))
    |((sliceScoreWord w M_scale m n d r z).toNat : ℝ) / (M_scale : ℝ) -
      sliceWeightLe (sliceRestrict (fun u => signVal (h u)) r) d| ≤ 1 / 32 := by
  intro z
  have hr : r ≤ n := by omega
  have hmin_ge : d ≤ min r (n - r) := by omega
  have hpr_pos : (0 : ℝ) < (n.choose r : ℝ) / (2 : ℝ) ^ n :=
    div_pos (Nat.cast_pos.mpr (Nat.choose_pos hr)) (by positivity)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hM_pos : (0 : ℝ) < (M_scale : ℝ) := by
    have : 0 < M_scale := by omega
    exact Nat.cast_pos.mpr this
  let pr : ℝ := (n.choose r : ℝ) / (2 : ℝ) ^ n
  let f : Slice n r → ℝ := sliceRestrict (fun u => signVal (h u)) r
  have hov := hno_ovf z
  -- Exact natural value of `sliceScoreWord`.
  have hscore_val : ((sliceScoreWord w M_scale m n d r z).toNat : ℝ) =
      ∑ p : Σ d' : Fin (d + 1), TopSet n d'.1,
        (scaledWeight M_scale m n r p.1.1 p.2 : ℝ) *
          (∑ j : Fin m, (if weight (x j) = r then (1 : ℝ) else 0) *
            signVal (h (x j)) * chiBasis p.2 (x j)) ^ 2 := by
    unfold sliceScoreWord
    have hlt : (((topSetPairs n d).map fun p =>
        (estAbsWord w m r p.2 z * estAbsWord w m r p.2 z) *
          BitVec.ofNat w (scaledWeight M_scale m n r p.1.1 p.2)).map BitVec.toNat).sum < 2 ^ w := by
      simpa only [List.map_map, Function.comp_def] using hov.1
    rw [toNat_bitVecSum_of_lt _ hlt, List.map_map]
    have hcast : ∀ (l : List (Σ d' : Fin (d + 1), TopSet n d'.1))
        (g : (Σ d' : Fin (d + 1), TopSet n d'.1) → ℕ),
        ((l.map g).sum : ℝ) = (l.map fun p => (g p : ℝ)).sum := by
      intro l g
      induction l with
      | nil => simp
      | cons a l ih => simp [ih]
    rw [hcast]
    unfold topSetPairs
    rw [finset_sum_toList_real]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hp_ov := hov.2 p (by simp [topSetPairs])
    have hw_pos : 0 < w := by
      have hpos : 0 < m * n ^ p.1.1 := Nat.mul_pos hm (Nat.pow_pos hn)
      have h1 : 1 < 2 ^ w := lt_of_le_of_lt hpos hp_ov.1
      by_contra h0
      have hw0 : w = 0 := by omega
      subst hw0
      norm_num at h1
    have hmul1 : (estAbsWord w m r p.2 z * estAbsWord w m r p.2 z).toNat =
        (estAbsWord w m r p.2 z).toNat * (estAbsWord w m r p.2 z).toNat := by
      rw [BitVec.toNat_mul, Nat.mod_eq_of_lt hp_ov.2.1]
    have hmul2 : ((estAbsWord w m r p.2 z * estAbsWord w m r p.2 z) *
        BitVec.ofNat w (scaledWeight M_scale m n r p.1.1 p.2)).toNat =
        ((estAbsWord w m r p.2 z).toNat * (estAbsWord w m r p.2 z).toNat) *
          scaledWeight M_scale m n r p.1.1 p.2 := by
      rw [BitVec.toNat_mul, hmul1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp_ov.2.2.2,
        Nat.mod_eq_of_lt hp_ov.2.2.1]
    change (((estAbsWord w m r p.2 z * estAbsWord w m r p.2 z) *
        BitVec.ofNat w (scaledWeight M_scale m n r p.1.1 p.2)).toNat : ℝ) = _
    rw [hmul2]
    push_cast
    have habs_val := toNat_estAbsWord_real r p.2 hw_pos hp_ov.1 z
    have hunpack : ∀ j : Fin m, unpackSampleX z j = x j ∧ unpackSampleY z j = h (x j) := fun j =>
      ⟨unpackSampleX_packSamples _ j, unpackSampleY_packSamples _ j⟩
    simp_rw [fun j => (hunpack j).1, fun j => (hunpack j).2] at habs_val
    rw [habs_val, ← sq, sq_abs, mul_comm]
  -- Exact value of `sliceWeightLe f d`.
  have hwt_val : sliceWeightLe f d =
      ∑ p : Σ d' : Fin (d + 1), TopSet n d'.1,
        (sliceInner f (fun u : Slice n r => chiBasis p.2 u.1)) ^ 2 /
          sliceNormSq (fun u : Slice n r => chiBasis p.2 u.1) := by
    rw [sliceWeightLe_eq_sum]
    have hfilt : (Finset.range (min r (n - r) + 1)).filter (fun d' => d' ≤ d) =
        Finset.range (d + 1) := by
      ext d'
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hfilt, ← Fin.sum_univ_eq_sum_range, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun d' _ => ?_
    have hd'_le : d'.1 ≤ d := Nat.lt_succ_iff.mp d'.2
    exact sliceLevelWeight_eq_sum_inner_sq_div hr (by omega) (by omega) f
  -- Compare via the unquantized real score `S_exact`.
  let S_exact : ℝ := ∑ p : Σ d' : Fin (d + 1), TopSet n d'.1,
    ((∑ j : Fin m, (if weight (x j) = r then (1 : ℝ) else 0) *
      signVal (h (x j)) * chiBasis p.2 (x j)) / ((m : ℝ) * pr)) ^ 2 /
      sliceNormSq (fun u : Slice n r => chiBasis p.2 u.1)
  have hquant : |((sliceScoreWord w M_scale m n d r z).toNat : ℝ) / (M_scale : ℝ) - S_exact| ≤
      1 / 64 := by
    rw [hscore_val, Finset.sum_div]
    dsimp only [S_exact]
    rw [← Finset.sum_sub_distrib]
    calc |∑ p : Σ d' : Fin (d + 1), TopSet n d'.1, _|
        ≤ ∑ p : Σ d' : Fin (d + 1), TopSet n d'.1, |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p : Σ d' : Fin (d + 1), TopSet n d'.1,
            ((m : ℝ) ^ 2 * (n : ℝ) ^ (2 * d)) / (M_scale : ℝ) := by
          refine Finset.sum_le_sum fun p _ => ?_
          have hd'_le : p.1.1 ≤ d := Nat.lt_succ_iff.mp p.1.2
          have hnorm_pos : 0 < sliceNormSq (fun u : Slice n r => chiBasis p.2 u.1) :=
            sliceNormSq_chiBasis_pos hr (by omega) (by omega) p.2
          let num : ℝ := ∑ j : Fin m, (if weight (x j) = r then (1 : ℝ) else 0) *
            signVal (h (x j)) * chiBasis p.2 (x j)
          let ideal : ℝ := (M_scale : ℝ) /
            ((m : ℝ) ^ 2 * pr ^ 2 * sliceNormSq (fun u : Slice n r => chiBasis p.2 u.1))
          have hideal_nn : 0 ≤ ideal := by positivity
          have hfloor1 : (scaledWeight M_scale m n r p.1.1 p.2 : ℝ) ≤ ideal :=
            Nat.floor_le hideal_nn
          have hfloor2 : ideal - 1 < (scaledWeight M_scale m n r p.1.1 p.2 : ℝ) := by
            have := Nat.lt_floor_add_one ideal
            change ideal < (scaledWeight M_scale m n r p.1.1 p.2 : ℝ) + 1 at this
            linarith
          have hdiff_eq : (scaledWeight M_scale m n r p.1.1 p.2 : ℝ) * num ^ 2 / (M_scale : ℝ) -
              (num / ((m : ℝ) * pr)) ^ 2 / sliceNormSq (fun u : Slice n r => chiBasis p.2 u.1) =
              ((scaledWeight M_scale m n r p.1.1 p.2 : ℝ) - ideal) * (num ^ 2 / (M_scale : ℝ)) := by
            dsimp only [ideal]
            field_simp [ne_of_gt hM_pos, ne_of_gt hm_pos, ne_of_gt hpr_pos, ne_of_gt hnorm_pos]
          rw [show (scaledWeight M_scale m n r p.1.1 p.2 : ℝ) * num ^ 2 / (M_scale : ℝ) -
              (num / ((m : ℝ) * pr)) ^ 2 / sliceNormSq (fun u : Slice n r => chiBasis p.2 u.1) =
              ((scaledWeight M_scale m n r p.1.1 p.2 : ℝ) - ideal) * (num ^ 2 / (M_scale : ℝ)) from
              hdiff_eq]
          rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ num ^ 2 / (M_scale : ℝ))]
          have hfl_abs : |(scaledWeight M_scale m n r p.1.1 p.2 : ℝ) - ideal| ≤ 1 := by
            rw [abs_le]
            constructor <;> linarith
          have hnum_le : |num| ≤ (m : ℝ) * (n : ℝ) ^ d := by
            calc |num| ≤ ∑ j : Fin m,
                  |(if weight (x j) = r then (1 : ℝ) else 0) *
                    signVal (h (x j)) * chiBasis p.2 (x j)| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _j : Fin m, (n : ℝ) ^ d := by
                  refine Finset.sum_le_sum fun j _ => ?_
                  rw [abs_mul, abs_mul, abs_signVal, mul_one]
                  have hind : |(if weight (x j) = r then (1 : ℝ) else 0)| ≤ 1 := by
                    split_ifs <;> norm_num
                  have hchi := abs_chiBasis_le_pow p.2 (x j)
                  have hnpow : (n : ℝ) ^ p.1.1 ≤ (n : ℝ) ^ d :=
                    pow_le_pow_right₀ (by exact_mod_cast hn) hd'_le
                  calc _ ≤ 1 * (n : ℝ) ^ d :=
                        mul_le_mul hind (hchi.trans hnpow) (abs_nonneg _) (by norm_num)
                    _ = (n : ℝ) ^ d := one_mul _
              _ = (m : ℝ) * (n : ℝ) ^ d := by simp
          have hnum_sq : num ^ 2 ≤ (m : ℝ) ^ 2 * (n : ℝ) ^ (2 * d) := by
            calc num ^ 2 = |num| ^ 2 := (sq_abs num).symm
              _ ≤ ((m : ℝ) * (n : ℝ) ^ d) ^ 2 :=
                  pow_le_pow_left₀ (abs_nonneg _) hnum_le 2
              _ = (m : ℝ) ^ 2 * (n : ℝ) ^ (2 * d) := by rw [mul_pow, ← pow_mul, mul_comm d 2]
          calc _ ≤ 1 * (num ^ 2 / (M_scale : ℝ)) :=
                mul_le_mul_of_nonneg_right hfl_abs (by positivity)
            _ = num ^ 2 / (M_scale : ℝ) := one_mul _
            _ ≤ ((m : ℝ) ^ 2 * (n : ℝ) ^ (2 * d)) / (M_scale : ℝ) :=
                div_le_div_of_nonneg_right hnum_sq (le_of_lt hM_pos)
      _ ≤ 1 / 64 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hcard_le : (Fintype.card (Σ d' : Fin (d + 1), TopSet n d'.1) : ℝ) ≤
              ((n + 1 : ℝ) ^ d) := card_sigma_topSet_le_real n d
          have hM_cast : (64 : ℝ) * ((n + 1 : ℝ) ^ d) * (m : ℝ) ^ 2 * (n : ℝ) ^ (2 * d) ≤
              (M_scale : ℝ) := by
            have hnat : 64 * (n + 1) ^ d * m ^ 2 * n ^ (2 * d) ≤ M_scale := by omega
            have hcast : ((64 * (n + 1) ^ d * m ^ 2 * n ^ (2 * d) : ℕ) : ℝ) ≤ (M_scale : ℝ) :=
              Nat.cast_le.mpr hnat
            push_cast at hcast
            exact hcast
          rw [mul_div_assoc', div_le_div_iff₀ hM_pos (by norm_num)]
          nlinarith [mul_le_mul_of_nonneg_right hcard_le
            (by positivity : 0 ≤ (m : ℝ) ^ 2 * (n : ℝ) ^ (2 * d))]
  have hest : |S_exact - sliceWeightLe f d| ≤ 1 / 64 := by
    rw [hwt_val]
    dsimp only [S_exact]
    rw [← Finset.sum_sub_distrib]
    calc |∑ p : Σ d' : Fin (d + 1), TopSet n d'.1, _|
        ≤ ∑ p : Σ d' : Fin (d + 1), TopSet n d'.1, |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p : Σ d' : Fin (d + 1), TopSet n d'.1, 1 / (64 * ((n + 1 : ℝ) ^ d)) := by
          refine Finset.sum_le_sum fun p _ => ?_
          have hd'_le : p.1.1 ≤ d := Nat.lt_succ_iff.mp p.1.2
          have hnorm_ge : ((1 : ℝ) / 32) ^ d ≤
              sliceNormSq (fun u : Slice n r => chiBasis p.2 u.1) := by
            calc ((1 : ℝ) / 32) ^ d
                ≤ ((1 : ℝ) / 32) ^ p.1.1 :=
                  pow_le_pow_of_le_one (by norm_num) (by norm_num) hd'_le
              _ ≤ sliceNormSq (fun u : Slice n r => chiBasis p.2 u.1) :=
                  filmus_normSq_ge hn hr1 hr2 (by omega) p.2
          have hnorm_pos : 0 < sliceNormSq (fun u : Slice n r => chiBasis p.2 u.1) :=
            lt_of_lt_of_le (by positivity) hnorm_ge
          let a : ℝ := (∑ j : Fin m, (if weight (x j) = r then (1 : ℝ) else 0) *
            signVal (h (x j)) * chiBasis p.2 (x j)) / ((m : ℝ) * pr)
          let b : ℝ := sliceInner f (fun u : Slice n r => chiBasis p.2 u.1)
          have hab : |a - b| ≤
            ((1 : ℝ) / 32) ^ d / (128 * ((n + 1 : ℝ) ^ d) * ((n : ℝ) ^ d + 1)) := by
            have hg := hgood p.1 p.2
            have heq : a - b = ((∑ j : Fin m, (if weight (x j) = r then (1 : ℝ) else 0) *
                signVal (h (x j)) * chiBasis p.2 (x j)) / (m : ℝ) - pr * b) / pr := by
              dsimp only [a, b, f]
              rw [sub_div, div_div, mul_div_cancel_left₀ _ (ne_of_gt hpr_pos)]
            rw [heq, abs_div, abs_of_pos hpr_pos, div_le_iff₀ hpr_pos]
            calc _ ≤ pr * ((1 : ℝ) / 32) ^ d / (128 * ((n + 1 : ℝ) ^ d) * ((n : ℝ) ^ d + 1)) := hg
              _ = ((1 : ℝ) / 32) ^ d / (128 * ((n + 1 : ℝ) ^ d) * ((n : ℝ) ^ d + 1)) * pr := by
                  ring
          have hab1 : |a - b| ≤ 1 := by
            refine hab.trans ?_
            have h1 : ((1 : ℝ) / 32) ^ d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
            have h2 : (1 : ℝ) ≤ (n + 1 : ℝ) ^ d := one_le_pow₀ (by linarith)
            have h3 : (1 : ℝ) ≤ (n : ℝ) ^ d + 1 := by
              linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) n) d]
            rw [div_le_one (by positivity)]
            nlinarith
          have hb_le : |b| ≤ (n : ℝ) ^ d := by
            have h1 := abs_sliceInner_chiBasis_le hr f (fun u => by
              simp only [f, sliceRestrict_apply, abs_signVal, le_refl]) p.2
            exact h1.trans (pow_le_pow_right₀ (by exact_mod_cast hn) hd'_le)
          have hsum_ab : |a + b| ≤ 2 * ((n : ℝ) ^ d + 1) := by
            have htri : |a + b| = |(a - b) + 2 * b| := by ring_nf
            rw [htri]
            have h2b : |2 * b| = 2 * |b| := by rw [abs_mul, abs_of_pos (by norm_num)]
            calc |(a - b) + 2 * b| ≤ |a - b| + |2 * b| := abs_add_le _ _
              _ = |a - b| + 2 * |b| := by rw [h2b]
              _ ≤ 1 + 2 * (n : ℝ) ^ d := by linarith
              _ ≤ 2 * ((n : ℝ) ^ d + 1) := by linarith
          rw [← sub_div, abs_div, abs_of_pos hnorm_pos, show a ^ 2 - b ^ 2 =
            (a - b) * (a + b) by ring,
            abs_mul]
          calc |a - b| * |a + b| / sliceNormSq (fun u : Slice n r => chiBasis p.2 u.1)
              ≤ ((((1 : ℝ) / 32) ^ d / (128 * ((n + 1 : ℝ) ^ d) * ((n : ℝ) ^ d + 1))) *
                  (2 * ((n : ℝ) ^ d + 1))) / ((1 : ℝ) / 32) ^ d := by
                refine div_le_div₀ (by positivity)
                  (mul_le_mul hab hsum_ab (abs_nonneg _) (by positivity))
                  (by positivity) hnorm_ge
            _ = 1 / (64 * ((n + 1 : ℝ) ^ d)) := by
                have h32 : ((1 : ℝ) / 32) ^ d ≠ 0 := by positivity
                have hn1 : ((n + 1 : ℝ) ^ d) ≠ 0 := by positivity
                have hnd : (n : ℝ) ^ d + 1 ≠ 0 := by positivity
                field_simp [h32, hn1, hnd]
                ring
      _ ≤ 1 / 64 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hcard_le : (Fintype.card (Σ d' : Fin (d + 1), TopSet n d'.1) : ℝ) ≤
              ((n + 1 : ℝ) ^ d) := card_sigma_topSet_le_real n d
          have hn1 : (0 : ℝ) < (n + 1 : ℝ) ^ d := by positivity
          calc _ ≤ ((n + 1 : ℝ) ^ d) * (1 / (64 * ((n + 1 : ℝ) ^ d))) :=
                mul_le_mul_of_nonneg_right hcard_le (by positivity)
            _ = 1 / 64 := by field_simp [ne_of_gt hn1]
  have htri := abs_sub_le
    (((sliceScoreWord w M_scale m n d r z).toNat : ℝ) / (M_scale : ℝ))
    S_exact (sliceWeightLe f d)
  linarith

/-! ### Random-function soundness bound (Hoeffding on slices) -/

/-- For a uniformly random Boolean function `R : {0, 1}ⁿ → {0, 1}`, the probability that
`|⟨(signVal ∘ R)|_r, χ_B⟩| ≥ θ` is at most `2 exp(-θ² C(n, r) / (2 ‖χ_B‖₂²))`. -/
theorem random_sliceInner_tail {n r d : ℕ} (hr : r ≤ n) (B : TopSet n d)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    ((PMF.uniformOfFintype (BooleanFunction n)).toOuterMeasure
      {R | θ ≤ |sliceInner (sliceRestrict (fun x => signVal (R x)) r)
        (fun x : Slice n r => chiBasis B x.1)|}).toReal ≤
    2 * Real.exp (-(θ ^ 2 * (n.choose r : ℝ) /
      (2 * sliceNormSq (fun x : Slice n r => chiBasis B x.1)))) := by
  classical
  let Rest := {x : BitString n // weight x ≠ r}
  let eDom : BitString n ≃ Slice n r ⊕ Rest :=
    { toFun := fun x => if h : weight x = r then Sum.inl ⟨x, h⟩ else Sum.inr ⟨x, h⟩
      invFun := fun s => match s with | Sum.inl y => y.1 | Sum.inr y => y.1
      left_inv := fun x => by dsimp only; split_ifs <;> rfl
      right_inv := fun s => by
        cases s with
        | inl y => simp [y.2]
        | inr y => simp [y.2] }
  let eFun : BooleanFunction n ≃ (Slice n r → Bool) × (Rest → Bool) :=
    (Equiv.arrowCongr eDom (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  let a : Slice n r → ℝ := fun x => chiBasis B x.1 / (n.choose r : ℝ)
  have hhoeff := Cslib.BitString.card_filter_le_abs_sum_mul_signVal_le a hθ
  have hsum_a : ∑ x : Slice n r, a x ^ 2 =
      sliceNormSq (fun x : Slice n r => chiBasis B x.1) / (n.choose r : ℝ) := by
    rw [sliceNormSq_eq_inner, sliceInner_eq_sum_div]
    dsimp only [a]
    simp_rw [div_pow, ← Finset.sum_div, sq]
    have hch : (n.choose r : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (Nat.choose_pos hr))
    field_simp [hch]
  have hinner_eq : ∀ g : Slice n r → Bool,
      ∑ x : Slice n r, a x * signVal (g x) =
        sliceInner (fun x : Slice n r => signVal (g x)) (fun x : Slice n r => chiBasis B x.1) := by
    intro g
    rw [sliceInner_eq_sum_div]
    dsimp only [a]
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, mul_comm]
  have hcard_eq : ((Finset.univ.filter fun R : BooleanFunction n =>
        θ ≤ |sliceInner (sliceRestrict (fun x => signVal (R x)) r)
          (fun x : Slice n r => chiBasis B x.1)|).card : ℝ) =
      ((Finset.univ.filter fun g : Slice n r → Bool =>
        θ ≤ |∑ x : Slice n r, a x * signVal (g x)|).card : ℝ) *
      (Fintype.card (Rest → Bool) : ℝ) := by
    rw [← Nat.cast_mul]
    congr 1
    rw [← Finset.card_univ (α := Rest → Bool), ← Finset.card_product]
    refine Finset.card_bij (fun R _ => eFun R)
      (fun R hR => by
        rw [Finset.mem_product]
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
        rw [hinner_eq]
        have hsub : (fun x : Slice n r => signVal ((eFun R).1 x)) =
            sliceRestrict (fun x => signVal (R x)) r := by
          funext x
          simp [eFun, eDom, Equiv.arrowCongr, Equiv.sumArrowEquivProdArrow, sliceRestrict_apply]
        rw [hsub]
        exact (Finset.mem_filter.mp hR).2)
      (fun _ _ _ _ hEq => eFun.injective hEq)
      (fun p hp => by
        refine ⟨eFun.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eFun.apply_symm_apply p⟩
        have hp1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
        rw [hinner_eq] at hp1
        have hsub : sliceRestrict (fun x => signVal (eFun.symm p x)) r =
            fun x : Slice n r => signVal (p.1 x) := by
          funext x
          have := eFun.apply_symm_apply p
          have h1 : (eFun (eFun.symm p)).1 x = p.1 x := congrFun (congrArg Prod.fst this) x
          simp only [sliceRestrict_apply]
          have h2 : eFun.symm p x.1 = (eFun (eFun.symm p)).1 x := by
            simp [eFun, eDom, Equiv.arrowCongr, Equiv.sumArrowEquivProdArrow]
          rw [h2, h1]
        rw [hsub]
        exact hp1)
  have htot : (Fintype.card (BooleanFunction n) : ℝ) =
      (2 : ℝ) ^ Fintype.card (Slice n r) * (Fintype.card (Rest → Bool) : ℝ) := by
    have hnat : Fintype.card (BooleanFunction n) =
        Fintype.card (Slice n r → Bool) * Fintype.card (Rest → Bool) := by
      rw [← Fintype.card_prod]
      exact Fintype.card_congr eFun
    rw [hnat, Fintype.card_fun, Fintype.card_bool]
    push_cast
    rfl
  have hprob := PMF.card_filter_univ_eq_card_mul_toOuterMeasure_uniformOfFintype
    (α := BooleanFunction n)
    (fun R => θ ≤ |sliceInner (sliceRestrict (fun x => signVal (R x)) r)
      (fun x : Slice n r => chiBasis B x.1)|)
  have htot_pos : (0 : ℝ) < (Fintype.card (BooleanFunction n) : ℝ) := by positivity
  have hrest_pos : (0 : ℝ) < (Fintype.card (Rest → Bool) : ℝ) := by positivity
  have hprob_eq : ((PMF.uniformOfFintype (BooleanFunction n)).toOuterMeasure
      {R | θ ≤ |sliceInner (sliceRestrict (fun x => signVal (R x)) r)
        (fun x : Slice n r => chiBasis B x.1)|}).toReal =
      ((Finset.univ.filter fun g : Slice n r → Bool =>
        θ ≤ |∑ x : Slice n r, a x * signVal (g x)|).card : ℝ) /
      (2 : ℝ) ^ Fintype.card (Slice n r) := by
    have h1 : ((Finset.univ.filter fun R : BooleanFunction n =>
        θ ≤ |sliceInner (sliceRestrict (fun x => signVal (R x)) r)
          (fun x : Slice n r => chiBasis B x.1)|).card : ℝ) /
        (Fintype.card (BooleanFunction n) : ℝ) =
        ((PMF.uniformOfFintype (BooleanFunction n)).toOuterMeasure
          {R | θ ≤ |sliceInner (sliceRestrict (fun x => signVal (R x)) r)
            (fun x : Slice n r => chiBasis B x.1)|}).toReal := by
      rw [hprob, mul_div_cancel_left₀ _ (ne_of_gt htot_pos)]
    rw [← h1, hcard_eq, htot]
    field_simp [ne_of_gt hrest_pos]
  rw [hprob_eq]
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ Fintype.card (Slice n r))]
  rw [hsum_a] at hhoeff
  have hexp_eq : -(θ ^ 2 / (2 * (sliceNormSq (fun x : Slice n r => chiBasis B x.1) /
      (n.choose r : ℝ)))) =
      -(θ ^ 2 * (n.choose r : ℝ) / (2 * sliceNormSq (fun x : Slice n r => chiBasis B x.1))) := by
    have hch : (n.choose r : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (Nat.choose_pos hr))
    field_simp [hch]
  rw [hexp_eq] at hhoeff
  linarith

/-! ### Elementary analytic inequalities for explicit complexity bounds -/

theorem exp_five_eighths_lt_two : Real.exp (5 / 8 : ℝ) < 2 := by
  have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have h5 : Real.exp 5 < 256 := by
    have hpow : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hpow]
    calc Real.exp 1 ^ 5 < 3 ^ 5 := by gcongr
      _ < 256 := by norm_num
  have h8 : Real.exp (5 / 8 : ℝ) ^ 8 = Real.exp 5 := by
    rw [← Real.exp_nat_mul]
    norm_num
  by_contra hge
  push Not at hge
  have hge8 : (2 : ℝ) ^ 8 ≤ Real.exp (5 / 8 : ℝ) ^ 8 := pow_le_pow_left₀ (by norm_num) hge 8
  rw [h8] at hge8
  norm_num at hge8
  linarith

theorem middle_choose_lower_exp {n r : ℕ} (hn : 1 ≤ n)
    (hr1 : n ≤ 4 * r) (hr2 : 4 * r ≤ 3 * n) (hmid : |(r : ℝ) - (n : ℝ) / 2| ≤ (n : ℝ) / 8) :
    Real.exp ((n : ℝ) / 2) / (2 * Real.sqrt (n : ℝ)) ≤ (n.choose r : ℝ) := by
  have hbin := binomial_middle_slice_lower (t := (n : ℝ) / 4) hn hr1 hr2 (by linarith)
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hmul := (le_div_iff₀ h2n).mp hbin
  have hbase : Real.exp (1 / 2 : ℝ) ≤ 2 * Real.exp (-1 / 8 : ℝ) := by
    have h58 := le_of_lt exp_five_eighths_lt_two
    have hrew : Real.exp (5 / 8 : ℝ) = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 8 : ℝ) := by
      rw [← Real.exp_add]; norm_num
    rw [hrew] at h58
    have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 * (Real.exp (1 / 8 : ℝ))⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
      exact h58
    simpa [Real.exp_neg, show (-1 : ℝ) / 8 = -(1 / 8 : ℝ) by ring] using h1
  have hpow : Real.exp ((n : ℝ) / 2) ≤
      (2 : ℝ) ^ n * Real.exp (-2 * ((n : ℝ) / 4) ^ 2 / (n : ℝ)) := by
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hn)
    have h1 : Real.exp ((n : ℝ) / 2) = Real.exp (1 / 2 : ℝ) ^ n := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have h2 : (2 : ℝ) ^ n * Real.exp (-2 * ((n : ℝ) / 4) ^ 2 / (n : ℝ)) =
        (2 * Real.exp (-1 / 8 : ℝ)) ^ n := by
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2
      field_simp [hn_ne]
      ring
    rw [h1, h2]
    exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hbase n
  calc Real.exp ((n : ℝ) / 2) / (2 * Real.sqrt (n : ℝ))
      = 1 / (2 * Real.sqrt (n : ℝ)) * Real.exp ((n : ℝ) / 2) := by ring
    _ ≤ 1 / (2 * Real.sqrt (n : ℝ)) *
          ((2 : ℝ) ^ n * Real.exp (-2 * ((n : ℝ) / 4) ^ 2 / (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = 1 / (2 * Real.sqrt (n : ℝ)) *
          Real.exp (-2 * ((n : ℝ) / 4) ^ 2 / (n : ℝ)) * (2 : ℝ) ^ n := by ring
    _ ≤ (n.choose r : ℝ) := hmul

/-- Finite union bound for an `OuterMeasure`. -/
theorem outerMeasure_biUnion_finset_le {α ι : Type*} (μ : MeasureTheory.OuterMeasure α)
    (s : Finset ι) (f : ι → Set α) :
    μ (⋃ i ∈ s, f i) ≤ ∑ i ∈ s, μ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (MeasureTheory.measure_union_le (μ := μ) _ _).trans (add_le_add le_rfl ih)

theorem log_le_logb_two {x : ℝ} (hx : 1 ≤ x) : Real.log x ≤ Real.logb 2 x := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  rw [Real.logb, le_div_iff₀ hlog2_pos]
  nlinarith [Real.log_nonneg hx]

theorem logb_two_ge_ten {n : ℕ} (hn : 1024 ≤ n) : (10 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
  have h1 : (2 : ℝ) ^ (10 : ℕ) ≤ (n : ℝ) := by
    have : 2 ^ 10 ≤ n := by norm_num; omega
    exact_mod_cast this
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h1
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog

/-- For a uniformly random function `R : {0, 1}ⁿ → {0, 1}`, all middle slices in `[L, U]` have
low-degree weight `W^{≤ d}[R|_r] ≤ 1 / 8` except with probability at most `1 / 100`. -/
theorem random_low_weight_all_slices {n d L U : ℕ}
    (hn : 1024 ≤ n) (hL : n ≤ 4 * L) (hU : 4 * U ≤ 3 * n)
    (hmid : ∀ r ∈ Finset.Icc L U, |(r : ℝ) - (n : ℝ) / 2| ≤ (n : ℝ) / 8)
    (hd : (d : ℝ) * Real.logb 2 (n : ℝ) ≤ (n : ℝ) / 32) :
    ((PMF.uniformOfFintype (BooleanFunction n)).toOuterMeasure
      {R | ∃ r ∈ Finset.Icc L U,
        1 / 8 < sliceWeightLe (sliceRestrict (fun x => signVal (R x)) r) d}).toReal ≤
    1 / 100 := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hn_r : (1024 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_ge : (10 : ℝ) ≤ Real.logb 2 (n : ℝ) := logb_two_ge_ten hn
  have h8d : 8 * d ≤ n := by
    have : (d : ℝ) * 10 ≤ (n : ℝ) / 32 :=
      (mul_le_mul_of_nonneg_left hlog_ge (Nat.cast_nonneg d)).trans hd
    have : (8 * d : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast this
  let θ : ℝ := Real.sqrt (1 / (8 * ((n + 1 : ℝ) ^ d) * (32 : ℝ) ^ d))
  have hθ_nn : 0 ≤ θ := Real.sqrt_nonneg _
  have hθ_sq : θ ^ 2 = 1 / (8 * ((n + 1 : ℝ) ^ d) * (32 : ℝ) ^ d) :=
    Real.sq_sqrt (by positivity)
  let Bad := ⋃ r ∈ Finset.Icc L U, ⋃ p : Σ d' : Fin (d + 1), TopSet n d'.1,
    {R : BooleanFunction n | θ ≤ |sliceInner (sliceRestrict (fun x => signVal (R x)) r)
      (fun x : Slice n r => chiBasis p.2 x.1)|}
  have hsub : {R : BooleanFunction n | ∃ r ∈ Finset.Icc L U,
      1 / 8 < sliceWeightLe (sliceRestrict (fun x => signVal (R x)) r) d} ⊆ Bad := by
    intro R hR
    obtain ⟨r, hrIcc, hgt⟩ := hR
    have hr1 : n ≤ 4 * r := hL.trans (Nat.mul_le_mul_left 4 (Finset.mem_Icc.mp hrIcc).1)
    have hr2 : 4 * r ≤ 3 * n := (Nat.mul_le_mul_left 4 (Finset.mem_Icc.mp hrIcc).2).trans hU
    have hr : r ≤ n := by omega
    by_contra hnot
    simp only [Bad, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnot
    have hle : sliceWeightLe (sliceRestrict (fun x => signVal (R x)) r) d ≤ 1 / 8 := by
      rw [sliceWeightLe_eq_sum]
      have hfilt : (Finset.range (min r (n - r) + 1)).filter (fun d' => d' ≤ d) =
          Finset.range (d + 1) := by
        ext d'; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hfilt, ← Fin.sum_univ_eq_sum_range]
      calc ∑ d' : Fin (d + 1), sliceLevelWeight (sliceRestrict (fun x => signVal (R x)) r) d'.1
          = ∑ p : Σ d' : Fin (d + 1), TopSet n d'.1,
              (sliceInner (sliceRestrict (fun x => signVal (R x)) r)
                (fun x : Slice n r => chiBasis p.2 x.1)) ^ 2 /
                sliceNormSq (fun x : Slice n r => chiBasis p.2 x.1) := by
            rw [Fintype.sum_sigma]
            refine Finset.sum_congr rfl fun d' _ => ?_
            have hd'_le : d'.1 ≤ d := Nat.lt_succ_iff.mp d'.2
            exact sliceLevelWeight_eq_sum_inner_sq_div hr (by omega) (by omega) _
        _ ≤ ∑ _p : Σ d' : Fin (d + 1), TopSet n d'.1, θ ^ 2 / ((1 : ℝ) / 32) ^ d := by
            refine Finset.sum_le_sum fun p _ => ?_
            have hd'_le : p.1.1 ≤ d := Nat.lt_succ_iff.mp p.1.2
            have hnorm_ge : ((1 : ℝ) / 32) ^ d ≤
                sliceNormSq (fun x : Slice n r => chiBasis p.2 x.1) :=
              (pow_le_pow_of_le_one (by norm_num) (by norm_num) hd'_le).trans
                (filmus_normSq_ge hn1 hr1 hr2 (by omega) p.2)
            have hlt_θ := hnot r hrIcc p
            have hsq_le : (sliceInner (sliceRestrict (fun x => signVal (R x)) r)
                (fun x : Slice n r => chiBasis p.2 x.1)) ^ 2 ≤ θ ^ 2 := by
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (le_of_lt hlt_θ) 2
            exact div_le_div₀ (by positivity) hsq_le (by positivity) hnorm_ge
        _ ≤ 1 / 8 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hθ_sq]
            have hcard : (Fintype.card (Σ d' : Fin (d + 1), TopSet n d'.1) : ℝ) ≤
                (n + 1 : ℝ) ^ d := card_sigma_topSet_le_real n d
            have hsimp : 1 / (8 * (n + 1 : ℝ) ^ d * (32 : ℝ) ^ d) / ((1 : ℝ) / 32) ^ d =
                1 / (8 * (n + 1 : ℝ) ^ d) := by
              rw [one_div_pow]
              field_simp
            rw [hsimp]
            calc _ ≤ (n + 1 : ℝ) ^ d * (1 / (8 * (n + 1 : ℝ) ^ d)) :=
                  mul_le_mul_of_nonneg_right hcard (by positivity)
              _ = 1 / 8 := by field_simp
    linarith
  -- Union bound over `r ∈ [L, U]` and `p : Σ d' ≤ d, TopSet n d'`.
  let μ := (PMF.uniformOfFintype (BooleanFunction n)).toOuterMeasure
  have hsingle : ∀ r ∈ Finset.Icc L U, ∀ p : Σ d' : Fin (d + 1), TopSet n d'.1,
      (μ {R | θ ≤ |sliceInner (sliceRestrict (fun x => signVal (R x)) r)
        (fun x : Slice n r => chiBasis p.2 x.1)|}).toReal ≤
      2 * Real.exp (-(5 * (n : ℝ))) := by
    intro r hrIcc p
    have hr1 : n ≤ 4 * r := hL.trans (Nat.mul_le_mul_left 4 (Finset.mem_Icc.mp hrIcc).1)
    have hr2 : 4 * r ≤ 3 * n := (Nat.mul_le_mul_left 4 (Finset.mem_Icc.mp hrIcc).2).trans hU
    have hr : r ≤ n := by omega
    have htail := random_sliceInner_tail hr p.2 hθ_nn
    refine htail.trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    rw [neg_le_neg_iff]
    have hch := middle_choose_lower_exp hn1 hr1 hr2 (hmid r hrIcc)
    have hnorm_le : sliceNormSq (fun x : Slice n r => chiBasis p.2 x.1) ≤ (n : ℝ) ^ (2 * d) := by
      have hd'_le : p.1.1 ≤ d := Nat.lt_succ_iff.mp p.1.2
      exact (filmus_normSq_le hr p.2).trans
        (pow_le_pow_right₀ (by linarith) (by omega : 2 * p.1.1 ≤ 2 * d))
    have hnorm_pos : 0 < sliceNormSq (fun x : Slice n r => chiBasis p.2 x.1) :=
      sliceNormSq_chiBasis_pos hr (by have := p.1.2; omega) (by have := p.1.2; omega) p.2
    -- Denominator: `16 * (n + 1)^d * 32^d * n^(2d) ≤ 16 * n^(4d) ≤ 16 * exp(n / 4)`.
    have hden_le : 16 * ((n + 1 : ℝ) ^ d * (32 : ℝ) ^ d) * (n : ℝ) ^ (2 * d) ≤
        16 * Real.exp ((n : ℝ) / 4) := by
      have hbase : (n + 1 : ℝ) * 32 * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 := by
        have h1 : (n + 1 : ℝ) * 32 ≤ (n : ℝ) ^ 2 := by nlinarith
        calc (n + 1 : ℝ) * 32 * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
          _ = (n : ℝ) ^ 4 := by ring
      have hpow : ((n + 1 : ℝ) ^ d * (32 : ℝ) ^ d) * (n : ℝ) ^ (2 * d) ≤ (n : ℝ) ^ (4 * d) := by
        calc ((n + 1 : ℝ) ^ d * (32 : ℝ) ^ d) * (n : ℝ) ^ (2 * d)
            = ((n + 1 : ℝ) * 32 * (n : ℝ) ^ 2) ^ d := by
              rw [mul_pow, mul_pow, ← pow_mul, mul_comm 2 d]
          _ ≤ ((n : ℝ) ^ 4) ^ d := pow_le_pow_left₀ (by positivity) hbase d
          _ = (n : ℝ) ^ (4 * d) := by rw [← pow_mul]
      have hexp4 : (n : ℝ) ^ (4 * d) ≤ Real.exp ((n : ℝ) / 4) := by
        have hlogn : Real.log (n : ℝ) ≤ Real.logb 2 (n : ℝ) := log_le_logb_two (by linarith)
        calc (n : ℝ) ^ (4 * d) = Real.exp ((4 * d : ℕ) * Real.log (n : ℝ)) := by
              rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
          _ ≤ Real.exp ((n : ℝ) / 4) := by
              refine Real.exp_le_exp.mpr ?_
              push_cast
              nlinarith [mul_le_mul_of_nonneg_left hlogn (Nat.cast_nonneg d)]
      nlinarith
    have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      rw [Real.sqrt_le_iff]
      exact ⟨by linarith, by nlinarith⟩
    have hexp_n4 : (n : ℝ) ^ 4 / 6144 ≤ Real.exp ((n : ℝ) / 4) := by
      have h := Real.pow_div_factorial_le_exp ((n : ℝ) / 4) (by positivity) 4
      have hfact : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
      rw [hfact] at h
      linarith [show ((n : ℝ) / 4) ^ 4 / 24 = (n : ℝ) ^ 4 / 6144 by ring]
    have hratio : 5 * (n : ℝ) ≤ Real.exp ((n : ℝ) / 4) / (32 * (n : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 : (n : ℝ) ^ 2 ≥ 1024 * 1024 := by nlinarith
      nlinarith
    have h5n_le : 5 * (n : ℝ) ≤
        (Real.exp ((n : ℝ) / 2) / (2 * Real.sqrt (n : ℝ))) / (16 * Real.exp ((n : ℝ) / 4)) := by
      have hrew : (Real.exp ((n : ℝ) / 2) / (2 * Real.sqrt (n : ℝ))) /
          (16 * Real.exp ((n : ℝ) / 4)) =
          Real.exp ((n : ℝ) / 4) / (32 * Real.sqrt (n : ℝ)) := by
        have hsplit : Real.exp ((n : ℝ) / 2) = Real.exp ((n : ℝ) / 4) * Real.exp ((n : ℝ) / 4) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hsplit]
        field_simp [ne_of_gt (Real.exp_pos ((n : ℝ) / 4)),
          ne_of_gt (Real.sqrt_pos.mpr (show (0 : ℝ) < (n : ℝ) by linarith))]
        ring
      rw [hrew]
      exact hratio.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))
    have hmain :
        (Real.exp ((n : ℝ) / 2) / (2 * Real.sqrt (n : ℝ))) / (16 * Real.exp ((n : ℝ) / 4)) ≤
        θ ^ 2 * (n.choose r : ℝ) / (2 * sliceNormSq (fun x : Slice n r => chiBasis p.2 x.1)) := by
      rw [hθ_sq]
      have hrew : 1 / (8 * (n + 1 : ℝ) ^ d * (32 : ℝ) ^ d) * (n.choose r : ℝ) /
          (2 * sliceNormSq (fun x : Slice n r => chiBasis p.2 x.1)) =
          (n.choose r : ℝ) / (16 * ((n + 1 : ℝ) ^ d * (32 : ℝ) ^ d) *
            sliceNormSq (fun x : Slice n r => chiBasis p.2 x.1)) := by ring
      rw [hrew]
      refine div_le_div₀ (by positivity) hch (by positivity) ?_
      exact (mul_le_mul_of_nonneg_left hnorm_le (by positivity)).trans hden_le
    exact h5n_le.trans hmain
  -- Combine via finite union bound.
  have hμ_le : μ {R | ∃ r ∈ Finset.Icc L U,
      1 / 8 < sliceWeightLe (sliceRestrict (fun x => signVal (R x)) r) d} ≤
      ∑ r ∈ Finset.Icc L U, ∑ p : Σ d' : Fin (d + 1), TopSet n d'.1,
        μ {R | θ ≤ |sliceInner (sliceRestrict (fun x => signVal (R x)) r)
          (fun x : Slice n r => chiBasis p.2 x.1)|} := by
    refine (μ.mono hsub).trans ((outerMeasure_biUnion_finset_le μ _ _).trans ?_)
    refine Finset.sum_le_sum fun r _ => ?_
    simpa only [Finset.mem_univ, Set.iUnion_true] using
      outerMeasure_biUnion_finset_le μ
        (Finset.univ : Finset (Σ d' : Fin (d + 1), TopSet n d'.1))
        (fun p => {R : BooleanFunction n | θ ≤ |sliceInner
          (sliceRestrict (fun x => signVal (R x)) r) (fun x : Slice n r => chiBasis p.2 x.1)|})
  have hfin : ∀ s : Set (BooleanFunction n), μ s ≠ ⊤ := fun s => PMF.toOuterMeasure_ne_top _ s
  have htoReal : (μ {R | ∃ r ∈ Finset.Icc L U,
      1 / 8 < sliceWeightLe (sliceRestrict (fun x => signVal (R x)) r) d}).toReal ≤
      ∑ r ∈ Finset.Icc L U, ∑ p : Σ d' : Fin (d + 1), TopSet n d'.1,
        (μ {R | θ ≤ |sliceInner (sliceRestrict (fun x => signVal (R x)) r)
          (fun x : Slice n r => chiBasis p.2 x.1)|}).toReal := by
    have hsum_ne : ∑ r ∈ Finset.Icc L U, ∑ p : Σ d' : Fin (d + 1), TopSet n d'.1,
        μ {R | θ ≤ |sliceInner (sliceRestrict (fun x => signVal (R x)) r)
          (fun x : Slice n r => chiBasis p.2 x.1)|} ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.sum_ne_top.mpr fun _ _ => hfin _
    have h1 := ENNReal.toReal_mono hsum_ne hμ_le
    rw [ENNReal.toReal_sum (fun _ _ => ENNReal.sum_ne_top.mpr fun _ _ => hfin _)] at h1
    refine h1.trans_eq (Finset.sum_congr rfl fun r _ => ?_)
    exact ENNReal.toReal_sum fun _ _ => hfin _
  refine htoReal.trans ?_
  calc ∑ r ∈ Finset.Icc L U, ∑ p : Σ d' : Fin (d + 1), TopSet n d'.1,
          (μ {R | θ ≤ |sliceInner (sliceRestrict (fun x => signVal (R x)) r)
            (fun x : Slice n r => chiBasis p.2 x.1)|}).toReal
      ≤ ∑ _r ∈ Finset.Icc L U, ∑ _p : Σ d' : Fin (d + 1), TopSet n d'.1,
          2 * Real.exp (-(5 * (n : ℝ))) :=
        Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun p _ => hsingle r hr p
    _ = ((Finset.Icc L U).card : ℝ) *
          (Fintype.card (Σ d' : Fin (d + 1), TopSet n d'.1) : ℝ) *
          (2 * Real.exp (-(5 * (n : ℝ)))) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ (n + 1 : ℝ) * ((n + 1 : ℝ) ^ d) * (2 * Real.exp (-(5 * (n : ℝ)))) := by
        have h1 : ((Finset.Icc L U).card : ℝ) ≤ (n + 1 : ℝ) := by
          have hsub : Finset.Icc L U ⊆ Finset.range (n + 1) := fun r hr =>
            Finset.mem_range.mpr (Nat.lt_succ_of_le (by
              have := (Finset.mem_Icc.mp hr).2; omega))
          exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
        have h2 : (Fintype.card (Σ d' : Fin (d + 1), TopSet n d'.1) : ℝ) ≤ (n + 1 : ℝ) ^ d :=
          card_sigma_topSet_le_real n d
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul h1 h2 (by positivity) (by positivity)) (by positivity)
    _ ≤ 1 / 100 := by
        have hlogn : Real.log (n : ℝ) ≤ Real.logb 2 (n : ℝ) := log_le_logb_two (by linarith)
        have hpow_d : (n + 1 : ℝ) ^ d ≤ Real.exp ((n : ℝ)) := by
          calc (n + 1 : ℝ) ^ d ≤ ((n : ℝ) ^ 2) ^ d :=
                pow_le_pow_left₀ (by positivity) (by nlinarith) d
            _ = (n : ℝ) ^ (2 * d) := by rw [← pow_mul]
            _ = Real.exp ((2 * d : ℕ) * Real.log (n : ℝ)) := by
                rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
            _ ≤ Real.exp (n : ℝ) := Real.exp_le_exp.mpr (by
                push_cast
                nlinarith [mul_le_mul_of_nonneg_left hlogn (Nat.cast_nonneg d)])
        have h200 : 200 * (n + 1 : ℝ) ≤ Real.exp (n : ℝ) := by
          have hsq := Real.pow_div_factorial_le_exp (n : ℝ) (by positivity) 2
          have hfact : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial]
          rw [hfact] at hsq
          nlinarith
        have hmul_le : 200 * (n + 1 : ℝ) * (n + 1 : ℝ) ^ d ≤ Real.exp (5 * (n : ℝ)) := by
          calc 200 * (n + 1 : ℝ) * (n + 1 : ℝ) ^ d
              ≤ Real.exp (n : ℝ) * Real.exp (n : ℝ) :=
                mul_le_mul h200 hpow_d (by positivity) (by positivity)
            _ = Real.exp (2 * (n : ℝ)) := by rw [← Real.exp_add]; ring_nf
            _ ≤ Real.exp (5 * (n : ℝ)) := Real.exp_le_exp.mpr (by linarith)
        rw [Real.exp_neg]
        have hexp_pos : 0 < Real.exp (5 * (n : ℝ)) := Real.exp_pos _
        have hdiv : (n + 1 : ℝ) * (n + 1 : ℝ) ^ d * (2 * (Real.exp (5 * (n : ℝ)))⁻¹) =
            (2 * (n + 1 : ℝ) * (n + 1 : ℝ) ^ d) / Real.exp (5 * (n : ℝ)) := by ring
        rw [hdiv, div_le_div_iff₀ hexp_pos (by norm_num)]
        linarith

/-! ### Proposition 4.1 (`paper.tex:415-418`) and Theorem 1.3 (`thm:distinguisher`) -/

/-- For a fixed function `h`, sample failure probability across all `(r, d', B)` is at most
`1 / 100` once `m` satisfies the Hoeffding sample threshold. -/
theorem sample_good_event_prob {n d L U m : ℕ} {p_min : ℝ}
    (hn : 1 ≤ n) (hUn : U ≤ n) (hm_pos : 0 < m)
    (hp_pos : 0 < p_min)
    (hp_le : ∀ r ∈ Finset.Icc L U, p_min ≤ (n.choose r : ℝ) / (2 : ℝ) ^ n)
    (hm_ge :
      let γ := p_min * ((1 : ℝ) / 32) ^ d / (128 * ((n + 1 : ℝ) ^ d) * ((n : ℝ) ^ d + 1))
      (2 * (n : ℝ) ^ d) ^ 2 * Real.log (200 * ((n + 1 : ℝ) ^ (d + 1))) / (2 * γ ^ 2) ≤ (m : ℝ))
    (h : BooleanFunction n) :
    ((PMF.uniformOfFintype (Fin m → BitString n)).toOuterMeasure
      {x | ∃ r ∈ Finset.Icc L U, ∃ p : Σ d' : Fin (d + 1), TopSet n d'.1,
        ((n.choose r : ℝ) / (2 : ℝ) ^ n) * ((1 : ℝ) / 32) ^ d /
          (128 * ((n + 1 : ℝ) ^ d) * ((n : ℝ) ^ d + 1)) <
        |(∑ j : Fin m, (if weight (x j) = r then (1 : ℝ) else 0) *
            signVal (h (x j)) * chiBasis p.2 (x j)) / (m : ℝ) -
          ((n.choose r : ℝ) / (2 : ℝ) ^ n) *
            sliceInner (sliceRestrict (fun u => signVal (h u)) r)
              (fun u : Slice n r => chiBasis p.2 u.1)|}).toReal ≤
    1 / 100 := by
  classical
  let γ : ℝ := p_min * ((1 : ℝ) / 32) ^ d / (128 * ((n + 1 : ℝ) ^ d) * ((n : ℝ) ^ d + 1))
  have hγ_pos : 0 < γ := by positivity
  let δ : ℝ := 1 / (100 * ((n + 1 : ℝ) ^ (d + 1)))
  have hδ_pos : 0 < δ := by positivity
  let μ := (PMF.uniformOfFintype (Fin m → BitString n)).toOuterMeasure
  have hpi : PMF.pi (fun _ : Fin m => PMF.uniformOfFintype (BitString n)) =
      PMF.uniformOfFintype (Fin m → BitString n) := PMF.pi_uniformOfFintype
  have hsingle : ∀ r ∈ Finset.Icc L U, ∀ p : Σ d' : Fin (d + 1), TopSet n d'.1,
      (μ {x | γ ≤ |(∑ j : Fin m, (if weight (x j) = r then (1 : ℝ) else 0) *
          signVal (h (x j)) * chiBasis p.2 (x j)) / (m : ℝ) -
        ((n.choose r : ℝ) / (2 : ℝ) ^ n) *
          sliceInner (sliceRestrict (fun u => signVal (h u)) r)
            (fun u : Slice n r => chiBasis p.2 u.1)|}).toReal ≤ δ := by
    intro r hrIcc p
    have hr : r ≤ n := (Finset.mem_Icc.mp hrIcc).2.trans hUn
    let X : BitString n → ℝ := fun u =>
      (if weight u = r then (1 : ℝ) else 0) * signVal (h u) * chiBasis p.2 u
    have hX : ∀ u : BitString n, X u ∈ Set.Icc (-(n : ℝ) ^ d) ((n : ℝ) ^ d) := fun u => by
      rw [Set.mem_Icc, ← abs_le]
      dsimp only [X]
      rw [abs_mul, abs_mul, abs_signVal, mul_one]
      have hind : |(if weight u = r then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
      have hd'_le : p.1.1 ≤ d := Nat.lt_succ_iff.mp p.1.2
      have hchi := (abs_chiBasis_le_pow p.2 u).trans
        (pow_le_pow_right₀ (by exact_mod_cast hn) hd'_le)
      calc _ ≤ 1 * (n : ℝ) ^ d := mul_le_mul hind hchi (abs_nonneg _) (by norm_num)
        _ = (n : ℝ) ^ d := one_mul _
    have hmean := expect_indicator_signVal_chiBasis hr h p.2
    have hhoeff := hoeffding_iid_samples (PMF.uniformOfFintype (BitString n)) X
      (l := -(n : ℝ) ^ d) (u := (n : ℝ) ^ d)
      (by linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) n) d]) hX hγ_pos hδ_pos hm_pos (by
        have hrew1 : (n : ℝ) ^ d - -(n : ℝ) ^ d = 2 * (n : ℝ) ^ d := by ring
        have hrew2 : 2 / δ = 200 * ((n + 1 : ℝ) ^ (d + 1)) := by
          dsimp only [δ]
          field_simp
          ring
        rw [hrew1, hrew2]
        exact hm_ge)
    rw [hpi, hmean] at hhoeff
    exact hhoeff
  let Ev : ℕ → (Σ d' : Fin (d + 1), TopSet n d'.1) → Set (Fin m → BitString n) := fun r p =>
    {x | γ ≤ |(∑ j : Fin m, (if weight (x j) = r then (1 : ℝ) else 0) *
        signVal (h (x j)) * chiBasis p.2 (x j)) / (m : ℝ) -
      ((n.choose r : ℝ) / (2 : ℝ) ^ n) *
        sliceInner (sliceRestrict (fun u => signVal (h u)) r)
          (fun u : Slice n r => chiBasis p.2 u.1)|}
  let BadX : Set (Fin m → BitString n) := {x |
    ∃ r ∈ Finset.Icc L U, ∃ p : Σ d' : Fin (d + 1), TopSet n d'.1,
      ((n.choose r : ℝ) / (2 : ℝ) ^ n) * ((1 : ℝ) / 32) ^ d /
        (128 * ((n + 1 : ℝ) ^ d) * ((n : ℝ) ^ d + 1)) <
      |(∑ j : Fin m, (if weight (x j) = r then (1 : ℝ) else 0) *
          signVal (h (x j)) * chiBasis p.2 (x j)) / (m : ℝ) -
        ((n.choose r : ℝ) / (2 : ℝ) ^ n) *
          sliceInner (sliceRestrict (fun u => signVal (h u)) r)
            (fun u : Slice n r => chiBasis p.2 u.1)|}
  have hsub : BadX ⊆ ⋃ r ∈ Finset.Icc L U, ⋃ p : Σ d' : Fin (d + 1), TopSet n d'.1, Ev r p := by
    intro x hx
    obtain ⟨r, hrIcc, p, hlt⟩ := hx
    refine Set.mem_iUnion₂.mpr ⟨r, hrIcc, Set.mem_iUnion.mpr ⟨p, ?_⟩⟩
    have hγ_le : γ ≤ ((n.choose r : ℝ) / (2 : ℝ) ^ n) * ((1 : ℝ) / 32) ^ d /
        (128 * ((n + 1 : ℝ) ^ d) * ((n : ℝ) ^ d + 1)) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hp_le r hrIcc) (by positivity)) (by positivity)
    exact le_of_lt (lt_of_le_of_lt hγ_le hlt)
  have hμ_le : μ BadX ≤
      ∑ r ∈ Finset.Icc L U, ∑ p : Σ d' : Fin (d + 1), TopSet n d'.1, μ (Ev r p) := by
    refine (μ.mono hsub).trans ((outerMeasure_biUnion_finset_le μ _ _).trans ?_)
    refine Finset.sum_le_sum fun r _ => ?_
    simpa only [Finset.mem_univ, Set.iUnion_true] using
      outerMeasure_biUnion_finset_le μ
        (Finset.univ : Finset (Σ d' : Fin (d + 1), TopSet n d'.1)) _
  have hfin : ∀ s : Set (Fin m → BitString n), μ s ≠ ⊤ := fun s => PMF.toOuterMeasure_ne_top _ s
  have htoReal : (μ BadX).toReal ≤
      ∑ r ∈ Finset.Icc L U, ∑ p : Σ d' : Fin (d + 1), TopSet n d'.1, (μ (Ev r p)).toReal := by
    have hsum_ne : ∑ r ∈ Finset.Icc L U, ∑ p : Σ d' : Fin (d + 1), TopSet n d'.1,
        μ (Ev r p) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.sum_ne_top.mpr fun _ _ => hfin _
    have h1 := ENNReal.toReal_mono hsum_ne hμ_le
    rw [ENNReal.toReal_sum (fun _ _ => ENNReal.sum_ne_top.mpr fun _ _ => hfin _)] at h1
    exact h1.trans_eq (Finset.sum_congr rfl fun r _ => ENNReal.toReal_sum fun _ _ => hfin _)
  change (μ BadX).toReal ≤ 1 / 100
  refine htoReal.trans ?_
  calc _ ≤ ∑ _r ∈ Finset.Icc L U, ∑ _p : Σ d' : Fin (d + 1), TopSet n d'.1, δ :=
        Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun p _ => hsingle r hr p
    _ = ((Finset.Icc L U).card : ℝ) *
          (Fintype.card (Σ d' : Fin (d + 1), TopSet n d'.1) : ℝ) * δ := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ (n + 1 : ℝ) * ((n + 1 : ℝ) ^ d) * δ := by
        have h1 : ((Finset.Icc L U).card : ℝ) ≤ (n + 1 : ℝ) := by
          have hsub' : Finset.Icc L U ⊆ Finset.range (n + 1) := fun r hr =>
            Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.mem_Icc.mp hr).2.trans hUn))
          exact_mod_cast (Finset.card_le_card hsub').trans (by simp)
        have h2 : (Fintype.card (Σ d' : Fin (d + 1), TopSet n d'.1) : ℝ) ≤ (n + 1 : ℝ) ^ d :=
          card_sigma_topSet_le_real n d
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul h1 h2 (by positivity) (by positivity)) (le_of_lt hδ_pos)
    _ = 1 / 100 := by
        dsimp only [δ]
        rw [pow_succ']
        have hne : (n + 1 : ℝ) * (n + 1 : ℝ) ^ d ≠ 0 := by positivity
        field_simp [hne]

/-- Formula characterization of `scaledWeight`. -/
theorem scaledWeight_eq_floor (M_scale m n r d : ℕ) (B : TopSet n d) :
    scaledWeight M_scale m n r d B =
      ⌊(M_scale : ℝ) / ((m : ℝ) ^ 2 * ((n.choose r : ℝ) / (2 : ℝ) ^ n) ^ 2 *
        sliceNormSq (fun x : Slice n r => chiBasis B x.1))⌋₊ := by rfl

/-- Evaluation characterization of `sliceDistinguisherFn`. -/
theorem sliceDistinguisherFn_eq_decide (w M_scale m n d L U : ℕ) (z : BitString (m * (n + 1))) :
    sliceDistinguisherFn w M_scale m n d L U z =
      decide (∃ r ∈ Finset.Icc L U,
        BitVec.ofNat w (3 * M_scale / 8) ≤ sliceScoreWord w M_scale m n d r z) := by rfl

end Papers.arxiv_2203_12246
