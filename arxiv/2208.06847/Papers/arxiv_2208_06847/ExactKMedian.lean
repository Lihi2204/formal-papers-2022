module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor V. Fomin, Petr A. Golovach, Tanmay
   Inamdar, Nidhi Purohit, Saket Saurabh, "Exact Exponential Algorithms for Clustering
   Problems", arXiv:2208.06847, https://arxiv.org/abs/2208.06847. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06847.Defs
public import Papers.arxiv_2208_06847.ExactKMedianAux
public import CslibFrontier.Computability.Complexity.FineGrained
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Papers.arxiv_2208_06847.WeightedMatchingDualPolyTime
import Papers.arxiv_2208_06847.WeightedMatchingPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 1: Exact `(1.89)^n · poly(n)` Algorithm for `k`-Median and `k`-Means (Section 3)

Certifies the Multi-Tape TM running time of `exactKMedianDecide` (`ExactKMedianAux.lean`)
and proves **Theorem 1 (`thm:kmed-exp`, `main.tex:480-482`)** together with the `k`-means remark
(`main.tex:796-798`) of Fomin, Golovach, Inamdar, Purohit, and Saurabh, *Exact Exponential
Algorithms for Clustering Problems* (`arXiv:2208.06847`):

* Polynomial-time certificates for Pascal-table unranking (`totalGuesses`, `unrankSmallSubset`),
  auxiliary-graph construction (`buildAuxWeightedGraph`), and per-guess matching evaluation
  (`evalSubsetCost`, `exactKMedianStep`) via Edmonds' polynomial-time MWPM (`edmondsMWPM`).
* `computableInO_exactKMedianDecide`: `exactKMedianDecide` runs on a Multi-Tape Turing Machine in
  time `O((totalGuesses n + 1) · (|encKMedian x| + 1)^e)` and polynomial workspace.
* **Theorem 1 (`thm:kmed-exp`, `main.tex:480-482`)**:
  - `kMedian_decidableInTimeO_189` and `metricKMedian_decidableInTimeO_189`:
    `KMedian` and `MetricKMedian` are decidable in time `O((1.89)^n · (|encKMedian x| + 1)^e)`.
  - `kMeans_decidableInTimeO_189` and `metricKMeans_decidableInTimeO_189`:
    `KMeans` and `MetricKMeans` are decidable in time `O((1.89)^n · (|encKMedian x| + 1)^e)`.
  - `kMedian_decidableInExpTime_logb_189` (and metric / `k`-means companions):
    `DecidableInExpTime` at exponent `δ = log₂(1.89) < 1`.
* `witness_exactKMedian_nondegenerate`: concrete non-degenerate 4-point metric witness (`k = 2`)
  certifying `KMedian`, `MetricKMedian`, `KMeans`, `MetricKMeans`, `exactKMedianOpt`, and
  `exactKMedianDecide`.

## Main results

* `Papers.arxiv_2208_06847.computableInO_exactKMedianDecide`
* `Papers.arxiv_2208_06847.kMedian_decidableInTimeO_189`
* `Papers.arxiv_2208_06847.metricKMedian_decidableInTimeO_189`
* `Papers.arxiv_2208_06847.kMeans_decidableInTimeO_189`
* `Papers.arxiv_2208_06847.metricKMeans_decidableInTimeO_189`
* `Papers.arxiv_2208_06847.kMedian_decidableInExpTime_logb_189`
* `Papers.arxiv_2208_06847.metricKMedian_decidableInExpTime_logb_189`
* `Papers.arxiv_2208_06847.kMeans_decidableInExpTime_logb_189`
* `Papers.arxiv_2208_06847.metricKMeans_decidableInExpTime_logb_189`
* `Papers.arxiv_2208_06847.witness_exactKMedian_nondegenerate`

## References

* F. V. Fomin, P. A. Golovach, T. Inamdar, N. Purohit, S. Saurabh, *Exact Exponential Algorithms
  for Clustering Problems*, arXiv:2208.06847, Section 3 (Theorem 1).
-/

public section

namespace Papers.arxiv_2208_06847

open Cslib.Complexity Finset Turing.MultiTapeTM ComputableInPolyTime

/-! ### Polynomial-Time Certificates for Unranking & Per-Guess Evaluation -/

private theorem computableInPolyTime_pascalNextRow :
    ComputableInPolyTime pascalNextRow (encList encNat) (encList encNat) := by
  have hrng : ComputableInPolyTime (fun row : List ℕ ↦ List.range row.length)
      (encList encNat) (encList encNat) :=
    computableInPolyTime_rangeNat' (length_list encNat)
  have hmap : ComputableInPolyTime
      (fun row : List ℕ ↦ (List.range row.length).map fun j ↦ row.getD j 0 + row.getD (j + 1) 0)
      (encList encNat) (encList encNat) := by
    refine mapWithInput hrng ?_
    let encP := encPair (encList encNat) encNat
    have hg1 : ComputableInPolyTime (fun p : List ℕ × ℕ ↦ p.1.getD p.2 0) encP encNat :=
      listGetD_binary (encA := encNat) 0 (fst (encList encNat) encNat) (snd (encList encNat) encNat)
    have hg2 : ComputableInPolyTime (fun p : List ℕ × ℕ ↦ p.1.getD (p.2 + 1) 0) encP encNat :=
      listGetD_binary (encA := encNat) 0 (fst (encList encNat) encNat)
        (binary_add' (snd (encList encNat) encNat) (const 1))
    exact binary_add' hg1 hg2
  exact (computableInPolyTime_cons' (const 1) hmap).of_enc_eq fun _ ↦ congrArg _ rfl

private theorem choose_le_two_pow (m k : ℕ) : m.choose k ≤ 2 ^ m := by
  by_cases hk : k ≤ m
  · calc m.choose k ≤ ∑ i ∈ Finset.range (m + 1), m.choose i :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      _ = 2 ^ m := Nat.sum_range_choose m
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _

private theorem computableInPolyTime_pascalRevTable :
    ComputableInPolyTime pascalRevTable encUnary (encList (encList encNat)) := by
  have hstep : ComputableInPolyTime
      (fun p : ℕ × List (List ℕ) ↦ pascalNextRow (p.2.headD [1]) :: p.2)
      (encPair encUnary (encList (encList encNat))) (encList (encList encNat)) := by
    let encP := encPair encUnary (encList (encList encNat))
    have hhd : ComputableInPolyTime (fun p : ℕ × List (List ℕ) ↦ p.2.headD [1])
        encP (encList encNat) :=
      ((headD (encA := encList encNat) [1]).comp
        (snd encUnary (encList (encList encNat)))).of_enc_eq fun _ ↦
        congrArg _ (by dsimp only [Function.comp_apply])
    have hnext : ComputableInPolyTime
        (fun p : ℕ × List (List ℕ) ↦ pascalNextRow (p.2.headD [1])) encP (encList encNat) :=
      (computableInPolyTime_pascalNextRow.comp hhd).of_enc_eq fun _ ↦
        congrArg _ (by dsimp only [Function.comp_apply])
    exact computableInPolyTime_cons' hnext (snd encUnary (encList (encList encNat)))
  let inv (n i : ℕ) (rows : List (List ℕ)) : Prop := rows = pascalRevTable i
  let sizeFn (n : ℕ) : ℕ := 10 * (n + 1) ^ 3
  have hsz : PolyBounded (fun n : ℕ ↦ (encUnary n).length) sizeFn :=
    PolyBounded.of_forall_le 10 3 fun n ↦ by simp [sizeFn, encUnary_apply]
  exact (iterateWith_spec (step := fun (_ : ℕ) rows ↦ pascalNextRow (rows.headD [1]) :: rows)
    id' id' (const [[1]]) hstep inv (fun _ ↦ rfl)
    (fun _ i _ _ hI ↦ by
      dsimp only [inv] at hI ⊢
      rw [hI, pascalRevTable_succ])
    hsz fun n i rows hi hI ↦ by
      subst hI
      obtain ⟨hlen, hspec⟩ := pascalRevTable_spec i
      have hrow_len : ∀ row ∈ pascalRevTable i,
          (encList encNat row).length ≤ 3 * (n + 1) ^ 2 := by
        intro row hrow
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hrow
        have hget_eq : (pascalRevTable i)[j] = (pascalRevTable i).getD j [] :=
          (List.getD_eq_getElem _ [] hj).symm
        obtain ⟨hrl, hrg⟩ := hspec j (by omega)
        have hval_le : ∀ v ∈ (pascalRevTable i)[j], (encNat v).length ≤ n + 1 := by
          intro v hv
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
          have hv_eq : (pascalRevTable i)[j][k] = ((pascalRevTable i).getD j []).getD k 0 := by
            rw [← hget_eq, List.getD_eq_getElem _ 0 hk]
          rw [hv_eq, hrg k, length_encNat_eq_size]
          have hlt : (i - j).choose k < 2 ^ (n + 1) := by
            have h1 := choose_le_two_pow (i - j) k
            have h2 : 2 ^ (i - j) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
            have h3 : 2 ^ n < 2 ^ (n + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n)
            omega
          exact Nat.size_le.mpr hlt
        have h1 := length_encList_le encNat (pascalRevTable i)[j] hval_le
        have h2 : ((pascalRevTable i)[j]).length ≤ n + 1 := by rw [hget_eq, hrl]; omega
        calc (encList encNat (pascalRevTable i)[j]).length
            ≤ (n + 1) * (2 * (n + 1) + 1) := h1.trans (Nat.mul_le_mul_right _ h2)
          _ ≤ 3 * (n + 1) ^ 2 := by nlinarith
      have htot := length_encList_le (encList encNat) (pascalRevTable i) hrow_len
      have hle : (pascalRevTable i).length ≤ n + 1 := by omega
      have h1 : (encList (encList encNat) (pascalRevTable i)).length ≤
          (n + 1) * (2 * (3 * (n + 1) ^ 2) + 1) :=
        htot.trans (Nat.mul_le_mul_right _ hle)
      dsimp only [sizeFn]
      nlinarith).1.of_enc_eq fun _ ↦ congrArg _ rfl

private theorem computableInPolyTime_smallSizes :
    ComputableInPolyTime smallSizes encUnary (encList encNat) := by
  have hrng : ComputableInPolyTime (fun n : ℕ ↦ List.range (n + 1)) encUnary (encList encNat) :=
    computableInPolyTime_rangeNat' (unary_add' id' (const 1))
  have hres : ComputableInPolyTime
      (fun n : ℕ ↦ (List.range (n + 1)).filter fun t ↦ decide (3 * t ≤ n))
      encUnary (encList encNat) :=
    filterWithInput hrng
      (binary_le' (binary_mul' (const 3) (snd encUnary encNat))
        (unary_to_binary.comp (fst encUnary encNat)))
  exact hres.of_enc_eq fun _ ↦ congrArg _ rfl

private theorem computableInPolyTime_totalGuesses :
    ComputableInPolyTime totalGuesses encUnary encNat := by
  have htop : ComputableInPolyTime (fun n : ℕ ↦ (pascalRevTable n).headD [1])
      encUnary (encList encNat) :=
    ((headD (encA := encList encNat) [1]).comp computableInPolyTime_pascalRevTable).of_enc_eq
      fun _ ↦ congrArg _ (by dsimp only [Function.comp_apply])
  have hmap : ComputableInPolyTime
      (fun n : ℕ ↦ (smallSizes n).map fun t ↦ ((pascalRevTable n).headD [1]).getD t 0)
      encUnary (encList encNat) :=
    mapWithInput computableInPolyTime_smallSizes
      (listGetD_binary (encA := encNat) 0 (htop.comp (fst encUnary encNat)) (snd encUnary encNat))
  exact (binary_sum.comp hmap).of_enc_eq fun _ ↦ congrArg _ rfl

private theorem computableInPolyTime_findSizeAndRem :
    ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ ↦ findSizeAndRem p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encNat) encUnary) encNat) (encPair encNat encNat) := by
  let encIn := encPair (encPair (encList encNat) encUnary) encNat
  let encSt := encPair encBool (encPair encNat encNat)
  have htop : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ ↦ p.1.1) encIn (encList encNat) :=
    (fst _ _).comp (fst _ _)
  have hn : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ ↦ p.1.2) encIn encUnary :=
    (snd _ _).comp (fst _ _)
  have hr : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ ↦ p.2) encIn encNat := snd _ _
  have hlist : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ ↦ smallSizes p.1.2)
      encIn (encList encNat) :=
    (computableInPolyTime_smallSizes.comp hn).of_enc_eq fun _ ↦
      congrArg _ (by dsimp only [Function.comp_apply])
  have hinit : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ ↦ (false, 0, p.2)) encIn encSt :=
    (const false).prod ((const 0).prod hr)
  let step : List ℕ → (Bool × ℕ × ℕ) → ℕ → Bool × ℕ × ℕ := fun top st t ↦
    if st.1 then st
    else
      let c := top.getD t 0
      if decide (st.2.2 < c) then (true, t, st.2.2)
      else (false, t + 1, st.2.2 - c)
  have hstep : ComputableInPolyTime
      (fun q : (List ℕ × (Bool × ℕ × ℕ)) × ℕ ↦ step q.1.1 q.1.2 q.2)
      (encPair (encPair (encList encNat) encSt) encNat) encSt := by
    let encQ := encPair (encPair (encList encNat) encSt) encNat
    have htopQ : ComputableInPolyTime (fun q : (List ℕ × (Bool × ℕ × ℕ)) × ℕ ↦ q.1.1)
        encQ (encList encNat) := (fst _ _).comp (fst _ _)
    have hstQ : ComputableInPolyTime (fun q : (List ℕ × (Bool × ℕ × ℕ)) × ℕ ↦ q.1.2)
        encQ encSt := (snd _ _).comp (fst _ _)
    have htQ : ComputableInPolyTime (fun q : (List ℕ × (Bool × ℕ × ℕ)) × ℕ ↦ q.2)
        encQ encNat := snd _ _
    have hbQ : ComputableInPolyTime (fun q : (List ℕ × (Bool × ℕ × ℕ)) × ℕ ↦ q.1.2.1)
        encQ encBool := (fst _ _).comp hstQ
    have hremQ : ComputableInPolyTime (fun q : (List ℕ × (Bool × ℕ × ℕ)) × ℕ ↦ q.1.2.2.2)
        encQ encNat := (snd _ _).comp ((snd _ _).comp hstQ)
    have hcQ : ComputableInPolyTime (fun q : (List ℕ × (Bool × ℕ × ℕ)) × ℕ ↦ q.1.1.getD q.2 0)
        encQ encNat := listGetD_binary (encA := encNat) 0 htopQ htQ
    have hlt := binary_lt' hremQ hcQ
    have hbrT : ComputableInPolyTime
        (fun q : (List ℕ × (Bool × ℕ × ℕ)) × ℕ ↦ (true, q.2, q.1.2.2.2))
        encQ encSt := (const true).prod (htQ.prod hremQ)
    have hbrF : ComputableInPolyTime
        (fun q : (List ℕ × (Bool × ℕ × ℕ)) × ℕ ↦ (false, q.2 + 1, q.1.2.2.2 - q.1.1.getD q.2 0))
        encQ encSt :=
      (const false).prod ((binary_add' htQ (const 1)).prod (binary_sub' hremQ hcQ))
    exact (hbQ.ite hstQ (hlt.ite hbrT hbrF)).of_enc_eq fun _ ↦ congrArg _ rfl
  let inv (p : (List ℕ × ℕ) × ℕ) (_ : List ℕ) (st : Bool × ℕ × ℕ) : Prop :=
    st.2.1 ≤ p.1.2 + 1 ∧ st.2.2 ≤ p.2
  have hsz : PolyBounded (fun p : (List ℕ × ℕ) × ℕ ↦ (encIn p).length)
      (fun p ↦ 8 * ((encIn p).length + 1)) :=
    PolyBounded.of_forall_le 8 1 fun _ ↦ by simp
  have hfold := (foldlWith_spec htop hlist hinit hstep inv (fun _ ↦ ⟨Nat.zero_le _, le_rfl⟩)
    (fun p consumed st t hpref hI ↦ by
      have ht_mem : t ∈ smallSizes p.1.2 :=
        hpref.subset (List.mem_append.mpr (Or.inr List.mem_cons_self))
      have ht_le : t ≤ p.1.2 := by
        rw [smallSizes_eq_range] at ht_mem
        have := List.mem_range.mp ht_mem; omega
      dsimp only [inv, step]
      split_ifs
      · exact hI
      · exact ⟨by dsimp only; omega, by dsimp only; omega⟩
      · exact ⟨by dsimp only; omega, by dsimp only; omega⟩)
    hsz fun p _ st _ hI ↦ by
      have hn_le : p.1.2 ≤ (encIn p).length := by
        simp only [encIn, length_encPair, encUnary_apply, List.length_replicate]; omega
      have hr_le : (encNat p.2).length ≤ (encIn p).length := by
        simp only [encIn, length_encPair]; omega
      have h1 : (encNat st.2.1).length ≤ p.1.2 + 1 :=
        (length_encNat_le_self st.2.1).trans hI.1
      have h2 : (encNat st.2.2).length ≤ (encNat p.2).length := by
        rw [length_encNat_eq_size, length_encNat_eq_size]; exact Nat.size_le_size hI.2
      simp only [encSt, length_encPair, encBool_apply, List.length_singleton]
      omega).1
  exact ((snd encBool (encPair encNat encNat)).comp hfold).of_enc_eq fun _ ↦ congrArg _ rfl

private theorem computableInPolyTime_unrankKSubsetExec :
    ComputableInPolyTime
      (fun p : (List (List ℕ) × ℕ) × (ℕ × ℕ) ↦ unrankKSubsetExec p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair (encList (encList encNat)) encUnary) (encPair encNat encNat))
      (encList encNat) := by
  let encPar := encPair (encList (encList encNat)) encUnary
  let encIn := encPair encPar (encPair encNat encNat)
  let encSt := encPair encNat (encPair encNat (encList encNat))
  have hpar : ComputableInPolyTime (fun p : (List (List ℕ) × ℕ) × (ℕ × ℕ) ↦ p.1) encIn encPar :=
    fst _ _
  have hn : ComputableInPolyTime (fun p : (List (List ℕ) × ℕ) × (ℕ × ℕ) ↦ p.1.2) encIn encUnary :=
    (snd _ _).comp hpar
  have ht : ComputableInPolyTime (fun p : (List (List ℕ) × ℕ) × (ℕ × ℕ) ↦ p.2.1) encIn encNat :=
    (fst _ _).comp (snd _ _)
  have hr : ComputableInPolyTime (fun p : (List (List ℕ) × ℕ) × (ℕ × ℕ) ↦ p.2.2) encIn encNat :=
    (snd _ _).comp (snd _ _)
  have hlist : ComputableInPolyTime (fun p : (List (List ℕ) × ℕ) × (ℕ × ℕ) ↦ List.range p.1.2)
      encIn (encList encNat) := computableInPolyTime_rangeNat' hn
  have hinit : ComputableInPolyTime
      (fun p : (List (List ℕ) × ℕ) × (ℕ × ℕ) ↦ (p.2.1, p.2.2, ([] : List ℕ))) encIn encSt :=
    ht.prod (hr.prod (const []))
  let step : (List (List ℕ) × ℕ) → (ℕ × ℕ × List ℕ) → ℕ → ℕ × ℕ × List ℕ := fun par st i ↦
    if decide (st.1 = 0) then st
    else
      let c := (par.1.getD (i + 1) []).getD st.1 0
      if decide (st.2.1 < c) then st
      else (st.1 - 1, st.2.1 - c, (par.2 - 1 - i) :: st.2.2)
  have hstep : ComputableInPolyTime
      (fun q : ((List (List ℕ) × ℕ) × (ℕ × ℕ × List ℕ)) × ℕ ↦ step q.1.1 q.1.2 q.2)
      (encPair (encPair encPar encSt) encNat) encSt := by
    let encQ := encPair (encPair encPar encSt) encNat
    have hrowsQ : ComputableInPolyTime
        (fun q : ((List (List ℕ) × ℕ) × (ℕ × ℕ × List ℕ)) × ℕ ↦ q.1.1.1)
        encQ (encList (encList encNat)) := (fst _ _).comp ((fst _ _).comp (fst _ _))
    have hnQ : ComputableInPolyTime
        (fun q : ((List (List ℕ) × ℕ) × (ℕ × ℕ × List ℕ)) × ℕ ↦ q.1.1.2)
        encQ encUnary := (snd _ _).comp ((fst _ _).comp (fst _ _))
    have hstQ : ComputableInPolyTime
        (fun q : ((List (List ℕ) × ℕ) × (ℕ × ℕ × List ℕ)) × ℕ ↦ q.1.2)
        encQ encSt := (snd _ _).comp (fst _ _)
    have hiQ : ComputableInPolyTime
        (fun q : ((List (List ℕ) × ℕ) × (ℕ × ℕ × List ℕ)) × ℕ ↦ q.2)
        encQ encNat := snd _ _
    have htQ : ComputableInPolyTime
        (fun q : ((List (List ℕ) × ℕ) × (ℕ × ℕ × List ℕ)) × ℕ ↦ q.1.2.1)
        encQ encNat := (fst _ _).comp hstQ
    have hrQ : ComputableInPolyTime
        (fun q : ((List (List ℕ) × ℕ) × (ℕ × ℕ × List ℕ)) × ℕ ↦ q.1.2.2.1)
        encQ encNat := (fst _ _).comp ((snd _ _).comp hstQ)
    have haccQ : ComputableInPolyTime
        (fun q : ((List (List ℕ) × ℕ) × (ℕ × ℕ × List ℕ)) × ℕ ↦ q.1.2.2.2)
        encQ (encList encNat) := (snd _ _).comp ((snd _ _).comp hstQ)
    have hrowQ : ComputableInPolyTime
        (fun q : ((List (List ℕ) × ℕ) × (ℕ × ℕ × List ℕ)) × ℕ ↦ q.1.1.1.getD (q.2 + 1) [])
        encQ (encList encNat) :=
      listGetD_binary (encA := encList encNat) [] hrowsQ (binary_add' hiQ (const 1))
    have hcQ : ComputableInPolyTime
        (fun q : ((List (List ℕ) × ℕ) × (ℕ × ℕ × List ℕ)) × ℕ ↦
          (q.1.1.1.getD (q.2 + 1) []).getD q.1.2.1 0)
        encQ encNat := listGetD_binary (encA := encNat) 0 hrowQ htQ
    have hvalQ : ComputableInPolyTime
        (fun q : ((List (List ℕ) × ℕ) × (ℕ × ℕ × List ℕ)) × ℕ ↦ q.1.1.2 - 1 - q.2)
        encQ encNat :=
      binary_sub' (binary_sub' (unary_to_binary.comp hnQ) (const 1)) hiQ
    have hbr : ComputableInPolyTime
        (fun q : ((List (List ℕ) × ℕ) × (ℕ × ℕ × List ℕ)) × ℕ ↦
          (q.1.2.1 - 1, q.1.2.2.1 - (q.1.1.1.getD (q.2 + 1) []).getD q.1.2.1 0,
            (q.1.1.2 - 1 - q.2) :: q.1.2.2.2))
        encQ encSt :=
      (binary_sub' htQ (const 1)).prod
        ((binary_sub' hrQ hcQ).prod (computableInPolyTime_cons' hvalQ haccQ))
    exact ((computableInPolyTime_beq htQ (const 0)).ite hstQ
      ((binary_lt' hrQ hcQ).ite hstQ hbr)).of_enc_eq fun _ ↦ congrArg _ rfl
  let inv (p : (List (List ℕ) × ℕ) × (ℕ × ℕ)) (consumed : List ℕ) (st : ℕ × ℕ × List ℕ) : Prop :=
    st.1 ≤ p.2.1 ∧ st.2.1 ≤ p.2.2 ∧ st.2.2.length ≤ consumed.length ∧ ∀ v ∈ st.2.2, v ≤ p.1.2
  have hsz : PolyBounded (fun p : (List (List ℕ) × ℕ) × (ℕ × ℕ) ↦ (encIn p).length)
      (fun p ↦ 12 * ((encIn p).length + 1) ^ 2) :=
    PolyBounded.of_forall_le 12 2 fun _ ↦ le_rfl
  have hfold := (foldlWith_spec hpar hlist hinit hstep inv
    (fun _ ↦ ⟨le_rfl, le_rfl, le_rfl, fun _ h ↦ by cases h⟩)
    (fun p consumed st i _ hI ↦ by
      dsimp only [step]
      split_ifs
      · exact ⟨hI.1, hI.2.1, hI.2.2.1.trans (by simp), hI.2.2.2⟩
      · exact ⟨hI.1, hI.2.1, hI.2.2.1.trans (by simp), hI.2.2.2⟩
      · refine ⟨by dsimp only; omega, by dsimp only; omega, by simp; omega, fun v hv ↦ ?_⟩
        rcases List.mem_cons.mp hv with rfl | hv'
        · omega
        · exact hI.2.2.2 v hv')
    hsz fun p consumed st hpref hI ↦ by
      set L := (encIn p).length
      have hn_le : p.1.2 ≤ L := by
        simp only [L, encIn, encPar, length_encPair, encUnary_apply, List.length_replicate]; omega
      have ht_le : (encNat p.2.1).length ≤ L := by
        simp only [L, encIn, length_encPair]; omega
      have hr_le : (encNat p.2.2).length ≤ L := by
        simp only [L, encIn, length_encPair]; omega
      have hclen : consumed.length ≤ p.1.2 := by
        have := hpref.length_le; simpa using this
      have h1 : (encNat st.1).length ≤ L := by
        rw [length_encNat_eq_size]
        exact (Nat.size_le_size hI.1).trans (by rw [← length_encNat_eq_size]; exact ht_le)
      have h2 : (encNat st.2.1).length ≤ L := by
        rw [length_encNat_eq_size]
        exact (Nat.size_le_size hI.2.1).trans (by rw [← length_encNat_eq_size]; exact hr_le)
      have h3 : (encList encNat st.2.2).length ≤ L * (2 * L + 1) :=
        (length_encList_le encNat st.2.2 (b := L) fun v hv ↦
          (length_encNat_le_self v).trans ((hI.2.2.2 v hv).trans hn_le)).trans
          (Nat.mul_le_mul_right _ (hI.2.2.1.trans (hclen.trans hn_le)))
      simp only [encSt, length_encPair]
      nlinarith).1
  exact (((snd encNat (encList encNat)).comp (snd encNat (encPair encNat (encList encNat)))).comp
    hfold).of_enc_eq fun _ ↦ congrArg _ rfl

private theorem computableInPolyTime_unrankSmallSubset :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ unrankSmallSubset p.1 p.2)
      (encPair encUnary encNat) (encList encNat) := by
  let encIn := encPair encUnary encNat
  have hn : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.1) encIn encUnary := fst _ _
  have hr : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.2) encIn encNat := snd _ _
  have hrows : ComputableInPolyTime (fun p : ℕ × ℕ ↦ pascalRevTable p.1)
      encIn (encList (encList encNat)) :=
    (computableInPolyTime_pascalRevTable.comp hn).of_enc_eq fun _ ↦
      congrArg _ (by dsimp only [Function.comp_apply])
  have htop : ComputableInPolyTime (fun p : ℕ × ℕ ↦ (pascalRevTable p.1).headD [1])
      encIn (encList encNat) :=
    ((headD (encA := encList encNat) [1]).comp hrows).of_enc_eq fun _ ↦
      congrArg _ (by dsimp only [Function.comp_apply])
  have hsr : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦ findSizeAndRem ((pascalRevTable p.1).headD [1]) p.1 p.2)
      encIn (encPair encNat encNat) :=
    (computableInPolyTime_findSizeAndRem.comp ((htop.prod hn).prod hr)).of_enc_eq fun _ ↦
      congrArg _ (by dsimp only [Function.comp_apply])
  exact (computableInPolyTime_unrankKSubsetExec.comp ((hrows.prod hn).prod hsr)).of_enc_eq fun _ ↦
    congrArg _ rfl

private theorem computableInPolyTime_auxNodes :
    ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × List ℕ ↦ auxNodes p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) (encList encNat))
      (encList (encPair encNat encNat)) := by
  let encIn := encPair (encPair (encPair encUnary encUnary) encUnary) (encList encNat)
  have hn : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × List ℕ ↦ p.1.1.1) encIn encUnary :=
    ((fst _ _).comp (fst _ _)).comp (fst _ _)
  have hk1 : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × List ℕ ↦ p.1.1.2) encIn encUnary :=
    ((snd _ _).comp (fst _ _)).comp (fst _ _)
  have hk2 : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × List ℕ ↦ p.1.2) encIn encUnary :=
    (snd _ _).comp (fst _ _)
  have hC : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × List ℕ ↦ p.2) encIn (encList encNat) :=
    snd _ _
  have hk3 : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × List ℕ ↦ p.2.length) encIn encUnary :=
    (length_list encNat).comp hC
  have hs : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × List ℕ ↦ p.1.1.1 - p.2.length - 2 * p.1.2 - p.1.1.2)
      encIn encUnary :=
    unary_sub' (unary_sub' (unary_sub' hn hk3) (unary_mul' (const 2) hk2)) hk1
  have hY : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × List ℕ ↦ (List.range p.1.1.1).filter fun i ↦ !p.2.contains i)
      encIn (encList encNat) :=
    filterWithInput (computableInPolyTime_rangeNat' hn)
      (bool_not.comp (contains (hC.comp (fst encIn encNat)) (snd encIn encNat)))
  have hW : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × List ℕ ↦
        p.2.flatMap fun c ↦
          List.replicate (p.1.1.1 - p.2.length - 2 * p.1.2 - p.1.1.2) (0, c))
      encIn (encList (encPair encNat encNat)) :=
    flatMapWithInput hC
      (replicate (hs.comp (fst encIn encNat)) ((const 0).prod (snd encIn encNat)))
  have hYmap : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × List ℕ ↦
        ((List.range p.1.1.1).filter fun i ↦ !p.2.contains i).map fun y ↦ (1, y))
      encIn (encList (encPair encNat encNat)) :=
    mapWithInput hY ((const 1).prod (snd encIn encNat))
  have hIso : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × List ℕ ↦ List.replicate p.1.1.2 (2, 0))
      encIn (encList (encPair encNat encNat)) :=
    replicate hk1 (const (2, 0))
  have hFill : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × List ℕ ↦
        List.replicate ((p.1.1.1 - p.2.length - 2 * p.1.2 - p.1.1.2) * (p.2.length - 1)) (3, 0))
      encIn (encList (encPair encNat encNat)) :=
    replicate (unary_mul' hs (unary_sub' hk3 (const 1))) (const (3, 0))
  let app := listAppend (encPair encNat encNat)
  exact (app.comp ((app.comp ((app.comp (hW.prod hYmap)).prod hIso)).prod hFill)).of_enc_eq
    fun _ ↦ congrArg _ rfl

private theorem computableInPolyTime_auxPairWeight :
    ComputableInPolyTime
      (fun p : (List (List ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) ↦
        auxPairWeight p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
      (encPair (encPair (encList (encList encNat)) (encPair encNat (encPair encNat encNat)))
        (encPair encNat (encPair encNat encNat)))
      (encOption encNat) := by
  let encNode := encPair encNat (encPair encNat encNat)
  let encIn := encPair (encPair (encList (encList encNat)) encNode) encNode
  have hD : ComputableInPolyTime
      (fun p : (List (List ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) ↦ p.1.1)
      encIn (encList (encList encNat)) := (fst _ _).comp (fst _ _)
  have hi : ComputableInPolyTime
      (fun p : (List (List ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) ↦ p.1.2.1) encIn encNat :=
    (fst _ _).comp ((snd _ _).comp (fst _ _))
  have hp1 : ComputableInPolyTime
      (fun p : (List (List ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) ↦ p.1.2.2.1) encIn encNat :=
    (fst _ _).comp ((snd _ _).comp ((snd _ _).comp (fst _ _)))
  have hp2 : ComputableInPolyTime
      (fun p : (List (List ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) ↦ p.1.2.2.2) encIn encNat :=
    (snd _ _).comp ((snd _ _).comp ((snd _ _).comp (fst _ _)))
  have hj : ComputableInPolyTime
      (fun p : (List (List ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) ↦ p.2.1) encIn encNat :=
    (fst _ _).comp (snd _ _)
  have hq1 : ComputableInPolyTime
      (fun p : (List (List ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) ↦ p.2.2.1) encIn encNat :=
    (fst _ _).comp ((snd _ _).comp (snd _ _))
  have hq2 : ComputableInPolyTime
      (fun p : (List (List ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) ↦ p.2.2.2) encIn encNat :=
    (snd _ _).comp ((snd _ _).comp (snd _ _))
  have hd : ComputableInPolyTime
      (fun p : (List (List ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) ↦ some (matDist p.1.1 p.1.2.2.2 p.2.2.2))
      encIn (encOption encNat) := by
    have hrow : ComputableInPolyTime
        (fun p : (List (List ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) ↦ p.1.1.getD p.1.2.2.2 [])
        encIn (encList encNat) :=
      listGetD_binary (encA := encList encNat) [] hD hp2
    have hcell : ComputableInPolyTime
        (fun p : (List (List ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) ↦ matDist p.1.1 p.1.2.2.2 p.2.2.2)
        encIn encNat := listGetD_binary (encA := encNat) 0 hrow hq2
    exact (optionSome encNat).comp hcell
  have h11 := bool_and.comp
    ((computableInPolyTime_beq hp1 (const 1)).prod (computableInPolyTime_beq hq1 (const 1)))
  have h10 := bool_or'
    (bool_and.comp
      ((computableInPolyTime_beq hp1 (const 1)).prod (computableInPolyTime_beq hq1 (const 0))))
    (bool_and.comp
      ((computableInPolyTime_beq hp1 (const 0)).prod (computableInPolyTime_beq hq1 (const 1))))
  have h12 := bool_or'
    (bool_and.comp
      ((computableInPolyTime_beq hp1 (const 1)).prod (computableInPolyTime_beq hq1 (const 2))))
    (bool_and.comp
      ((computableInPolyTime_beq hp1 (const 2)).prod (computableInPolyTime_beq hq1 (const 1))))
  have h03 := bool_or'
    (bool_and.comp
      ((computableInPolyTime_beq hp1 (const 0)).prod (computableInPolyTime_beq hq1 (const 3))))
    (bool_and.comp
      ((computableInPolyTime_beq hp1 (const 3)).prod (computableInPolyTime_beq hq1 (const 0))))
  exact (h11.ite ((computableInPolyTime_bne hi hj).ite hd (const none))
    (h10.ite hd (h12.ite (const (some 0)) (h03.ite (const (some 0)) (const none))))).of_enc_eq
    fun _ ↦ congrArg _ rfl

private theorem computableInPolyTime_buildAuxWeightedGraph :
    ComputableInPolyTime
      (fun p : (List (List ℕ) × ((ℕ × ℕ) × ℕ)) × List ℕ ↦
        buildAuxWeightedGraph p.1.1 p.1.2.1.1 p.1.2.1.2 p.1.2.2 p.2)
      (encPair (encPair (encList (encList encNat))
        (encPair (encPair encUnary encUnary) encUnary)) (encList encNat))
      encWeightedGraph := by
  let encIn := encPair (encPair (encList (encList encNat))
    (encPair (encPair encUnary encUnary) encUnary)) (encList encNat)
  let encNode := encPair encNat (encPair encNat encNat)
  have hD : ComputableInPolyTime
      (fun p : (List (List ℕ) × ((ℕ × ℕ) × ℕ)) × List ℕ ↦ p.1.1)
      encIn (encList (encList encNat)) := (fst _ _).comp (fst _ _)
  have hnodes : ComputableInPolyTime
      (fun p : (List (List ℕ) × ((ℕ × ℕ) × ℕ)) × List ℕ ↦
        auxNodes p.1.2.1.1 p.1.2.1.2 p.1.2.2 p.2)
      encIn (encList (encPair encNat encNat)) :=
    (computableInPolyTime_auxNodes.comp
      (((snd _ _).comp (fst _ _)).prod (snd _ _))).of_enc_eq fun _ ↦
      congrArg _ (by dsimp only [Function.comp_apply])
  have hN : ComputableInPolyTime
      (fun p : (List (List ℕ) × ((ℕ × ℕ) × ℕ)) × List ℕ ↦
        (auxNodes p.1.2.1.1 p.1.2.1.2 p.1.2.2 p.2).length)
      encIn encUnary := (length_list (encPair encNat encNat)).comp hnodes
  have hidx : ComputableInPolyTime
      (fun p : (List (List ℕ) × ((ℕ × ℕ) × ℕ)) × List ℕ ↦
        (List.range (auxNodes p.1.2.1.1 p.1.2.1.2 p.1.2.2 p.2).length).map fun i ↦
          (i, (auxNodes p.1.2.1.1 p.1.2.1.2 p.1.2.2 p.2).getD i (0, 0)))
      encIn (encList encNode) :=
    mapWithInput (computableInPolyTime_rangeNat' hN)
      ((snd encIn encNat).prod
        (listGetD_binary (encA := encPair encNat encNat) (0, 0)
          (hnodes.comp (fst encIn encNat)) (snd encIn encNat)))
  have hmat : ComputableInPolyTime
      (fun p : (List (List ℕ) × ((ℕ × ℕ) × ℕ)) × List ℕ ↦
        let nodes := auxNodes p.1.2.1.1 p.1.2.1.2 p.1.2.2 p.2
        let indexed := (List.range nodes.length).map fun i ↦ (i, nodes.getD i (0, 0))
        indexed.map fun a ↦ indexed.map fun b ↦ auxPairWeight p.1.1 a.1 a.2 b.1 b.2)
      encIn (encList (encList (encOption encNat))) := by
    refine mapWithInput hidx ?_
    let encA := encPair encIn encNode
    refine mapWithInput (hidx.comp (fst encIn encNode)) ?_
    exact (computableInPolyTime_auxPairWeight.comp
      ((((hD.comp (fst encIn encNode)).comp (fst encA encNode)).prod
        ((snd encIn encNode).comp (fst encA encNode))).prod (snd encA encNode))).of_enc_eq fun _ ↦
      congrArg _ (by dsimp only [Function.comp_apply])
  exact (encWeightedGraph_mk_polyTime hN hmat).of_enc_eq fun _ ↦ congrArg _ rfl

private theorem computableInPolyTime_minOptNat :
    ComputableInPolyTime (fun p : Option ℕ × Option ℕ ↦ minOptNat p.1 p.2)
      (encPair (encOption encNat) (encOption encNat)) (encOption encNat) := by
  let encIn := encPair (encOption encNat) (encOption encNat)
  have h1 : ComputableInPolyTime
      (fun p : Option ℕ × Option ℕ ↦
        p.1.elim p.2 fun x ↦ p.2.elim (some x) fun y ↦ some (if decide (x ≤ y) then x else y))
      encIn (encOption encNat) := by
    refine optionElimWithInput (fst _ _) (snd _ _) ?_
    let encX := encPair encIn encNat
    refine optionElimWithInput ((snd _ _).comp (fst encIn encNat))
      ((optionSome encNat).comp (snd encIn encNat)) ?_
    let encXY := encPair encX encNat
    have hx : ComputableInPolyTime (fun r : ((Option ℕ × Option ℕ) × ℕ) × ℕ ↦ r.1.2) encXY encNat :=
      (snd encIn encNat).comp (fst encX encNat)
    have hy : ComputableInPolyTime (fun r : ((Option ℕ × Option ℕ) × ℕ) × ℕ ↦ r.2) encXY encNat :=
      snd encX encNat
    exact (optionSome encNat).comp ((binary_le' hx hy).ite hx hy)
  exact h1.of_enc_eq fun ⟨a, b⟩ ↦ congrArg _ (by cases a <;> cases b <;> rfl)

private theorem computableInPolyTime_minNatOptList :
    ComputableInPolyTime minNatOptList (encList encNat) (encOption encNat) := by
  let encQ := encPair (encPair (encList encNat) (encOption encNat)) encNat
  have hstep : ComputableInPolyTime
      (fun q : (List ℕ × Option ℕ) × ℕ ↦ minOptNat q.1.2 (some q.2))
      encQ (encOption encNat) :=
    (computableInPolyTime_minOptNat.comp
      (((snd _ _).comp (fst _ _)).prod ((optionSome encNat).comp (snd _ _)))).of_enc_eq fun _ ↦
      congrArg _ (by dsimp only [Function.comp_apply])
  exact (foldlWith_of_bounded_growth (encA := encNat) (encL := encList encNat)
    (encB := encOption encNat) (par := id) (list := id)
    (step := fun _ acc x ↦ minOptNat acc (some x))
    id' id' (const none) hstep (growth := fun l ↦ (encList encNat l).length + 1)
    (.add .self (.const 1)) fun l acc x hx ↦ by
      have hm : (encNat x).length ≤ (encList encNat l).length :=
        length_le_encList_of_mem encNat hx
      cases acc with
      | none => simp only [minOptNat_none_left, encOption_some, List.length_cons]; omega
      | some a =>
        simp only [minOptNat_some_some]
        split_ifs <;> simp only [encOption_some, List.length_cons] at * <;> omega).of_enc_eq
    fun _ ↦ congrArg _ rfl

private theorem computableInPolyTime_evalSubsetCost :
    ComputableInPolyTime (fun p : (List (List ℕ) × ℕ) × List ℕ ↦ evalSubsetCost p.1.1 p.1.2 p.2)
      (encPair (encPair (encList (encList encNat)) encNat) (encList encNat))
      (encOption encNat) := by
  let encIn := encPair (encPair (encList (encList encNat)) encNat) (encList encNat)
  have hD : ComputableInPolyTime (fun p : (List (List ℕ) × ℕ) × List ℕ ↦ p.1.1)
      encIn (encList (encList encNat)) := (fst _ _).comp (fst _ _)
  have hk : ComputableInPolyTime (fun p : (List (List ℕ) × ℕ) × List ℕ ↦ p.1.2)
      encIn encNat := (snd _ _).comp (fst _ _)
  have hC : ComputableInPolyTime (fun p : (List (List ℕ) × ℕ) × List ℕ ↦ p.2)
      encIn (encList encNat) := snd _ _
  have hn : ComputableInPolyTime (fun p : (List (List ℕ) × ℕ) × List ℕ ↦ p.1.1.length)
      encIn encUnary := (length_list (encList encNat)).comp hD
  have hkU : ComputableInPolyTime (fun p : (List (List ℕ) × ℕ) × List ℕ ↦ min p.1.1.length p.1.2)
      encIn encUnary := binary_min_unary' hn hk
  have hk3 : ComputableInPolyTime (fun p : (List (List ℕ) × ℕ) × List ℕ ↦ p.2.length)
      encIn encUnary := (length_list encNat).comp hC
  have hguard : ComputableInPolyTime
      (fun p : (List (List ℕ) × ℕ) × List ℕ ↦ decide (p.2.length ≤ min p.1.1.length p.1.2))
      encIn encBool := unary_le.comp (hk3.prod hkU)
  have hrngK1 : ComputableInPolyTime
      (fun p : (List (List ℕ) × ℕ) × List ℕ ↦ List.range (min p.1.1.length p.1.2 - p.2.length + 1))
      encIn (encList encUnary) :=
    range.comp (unary_add' (unary_sub' hkU hk3) (const 1))
  have hcands : ComputableInPolyTime
      (fun p : (List (List ℕ) × ℕ) × List ℕ ↦
        (List.range (min p.1.1.length p.1.2 - p.2.length + 1)).flatMap fun k₁ ↦
          let k₂ := min p.1.1.length p.1.2 - p.2.length - k₁
          if decide (k₁ + 2 * k₂ + p.2.length ≤ p.1.1.length) &&
              (decide (p.2.length ≠ 0) || decide (k₁ + 2 * k₂ = p.1.1.length)) then
            let G := buildAuxWeightedGraph p.1.1 p.1.1.length k₁ k₂ p.2
            match edmondsMWPM G with
            | none => []
            | some edges => [matchingWeight G edges]
          else [])
      encIn (encList encNat) := by
    refine flatMapWithInput hrngK1 ?_
    let encQ := encPair encIn encUnary
    have hDQ : ComputableInPolyTime (fun q : ((List (List ℕ) × ℕ) × List ℕ) × ℕ ↦ q.1.1.1)
        encQ (encList (encList encNat)) := hD.comp (fst encIn encUnary)
    have hnQ : ComputableInPolyTime (fun q : ((List (List ℕ) × ℕ) × List ℕ) × ℕ ↦ q.1.1.1.length)
        encQ encUnary := hn.comp (fst encIn encUnary)
    have hkUQ : ComputableInPolyTime
        (fun q : ((List (List ℕ) × ℕ) × List ℕ) × ℕ ↦ min q.1.1.1.length q.1.1.2)
        encQ encUnary := hkU.comp (fst encIn encUnary)
    have hk3Q : ComputableInPolyTime (fun q : ((List (List ℕ) × ℕ) × List ℕ) × ℕ ↦ q.1.2.length)
        encQ encUnary := hk3.comp (fst encIn encUnary)
    have hCQ : ComputableInPolyTime (fun q : ((List (List ℕ) × ℕ) × List ℕ) × ℕ ↦ q.1.2)
        encQ (encList encNat) := hC.comp (fst encIn encUnary)
    have hk1Q : ComputableInPolyTime (fun q : ((List (List ℕ) × ℕ) × List ℕ) × ℕ ↦ q.2)
        encQ encUnary := snd encIn encUnary
    have hk2Q : ComputableInPolyTime
        (fun q : ((List (List ℕ) × ℕ) × List ℕ) × ℕ ↦
          min q.1.1.1.length q.1.1.2 - q.1.2.length - q.2)
        encQ encUnary := unary_sub' (unary_sub' hkUQ hk3Q) hk1Q
    have hsum12 := unary_add' hk1Q (unary_mul' (const 2) hk2Q)
    have hcond : ComputableInPolyTime
        (fun q : ((List (List ℕ) × ℕ) × List ℕ) × ℕ ↦
          let k₂ := min q.1.1.1.length q.1.1.2 - q.1.2.length - q.2
          decide (q.2 + 2 * k₂ + q.1.2.length ≤ q.1.1.1.length) &&
            (decide (q.1.2.length ≠ 0) || decide (q.2 + 2 * k₂ = q.1.1.1.length)))
        encQ encBool :=
      (bool_and.comp
        ((unary_le.comp ((unary_add' hsum12 hk3Q).prod hnQ)).prod
          (bool_or' (computableInPolyTime_bne hk3Q (const 0))
            (computableInPolyTime_beq hsum12 hnQ)))).of_enc_eq fun _ ↦
        congrArg _ (by dsimp only [Function.comp_apply])
    have hG : ComputableInPolyTime
        (fun q : ((List (List ℕ) × ℕ) × List ℕ) × ℕ ↦
          buildAuxWeightedGraph q.1.1.1 q.1.1.1.length q.2
            (min q.1.1.1.length q.1.1.2 - q.1.2.length - q.2) q.1.2)
        encQ encWeightedGraph :=
      (computableInPolyTime_buildAuxWeightedGraph.comp
        ((hDQ.prod ((hnQ.prod hk1Q).prod hk2Q)).prod hCQ)).of_enc_eq fun _ ↦
        congrArg _ (by dsimp only [Function.comp_apply])
    have hpm : ComputableInPolyTime
        (fun q : ((List (List ℕ) × ℕ) × List ℕ) × ℕ ↦
          edmondsMWPM (buildAuxWeightedGraph q.1.1.1 q.1.1.1.length q.2
            (min q.1.1.1.length q.1.1.2 - q.1.2.length - q.2) q.1.2))
        encQ (encOption (encList (encPair encNat encNat))) :=
      (computableInPolyTime_edmondsMWPM.comp hG).of_enc_eq fun _ ↦
        congrArg _ (by dsimp only [Function.comp_apply])
    have hbr : ComputableInPolyTime
        (fun q : ((List (List ℕ) × ℕ) × List ℕ) × ℕ ↦
          let G := buildAuxWeightedGraph q.1.1.1 q.1.1.1.length q.2
            (min q.1.1.1.length q.1.1.2 - q.1.2.length - q.2) q.1.2
          (edmondsMWPM G).elim [] fun edges ↦ [matchingWeight G edges])
        encQ (encList encNat) := by
      refine optionElimWithInput hpm (const []) ?_
      let encE := encList (encPair encNat encNat)
      have hwt : ComputableInPolyTime
          (fun r : (((List (List ℕ) × ℕ) × List ℕ) × ℕ) × List (ℕ × ℕ) ↦
            matchingWeight (buildAuxWeightedGraph r.1.1.1.1 r.1.1.1.1.length r.1.2
              (min r.1.1.1.1.length r.1.1.1.2 - r.1.1.2.length - r.1.2) r.1.1.2) r.2)
          (encPair encQ encE) encNat :=
        (computableInPolyTime_matchingWeight.comp
          ((hG.comp (fst encQ encE)).prod (snd encQ encE))).of_enc_eq fun _ ↦
          congrArg _ (by dsimp only [Function.comp_apply])
      exact computableInPolyTime_cons' hwt (const [])
    have hbr' : ComputableInPolyTime
        (fun q : ((List (List ℕ) × ℕ) × List ℕ) × ℕ ↦
          let G := buildAuxWeightedGraph q.1.1.1 q.1.1.1.length q.2
            (min q.1.1.1.length q.1.1.2 - q.1.2.length - q.2) q.1.2
          match edmondsMWPM G with
          | none => []
          | some edges => [matchingWeight G edges])
        encQ (encList encNat) :=
      hbr.of_enc_eq fun q ↦ congrArg _ (by
        dsimp only
        cases edmondsMWPM (buildAuxWeightedGraph q.1.1.1 q.1.1.1.length q.2
          (min q.1.1.1.length q.1.1.2 - q.1.2.length - q.2) q.1.2) <;> rfl)
    exact hcond.ite hbr' (const [])
  exact (hguard.ite (computableInPolyTime_minNatOptList.comp hcands) (const none)).of_enc_eq
    fun _ ↦ congrArg _ rfl

private theorem computableInPolyTime_exactKMedianStep :
    ComputableInPolyTime
      (fun p : KMedianInstance × (ℕ × Option ℕ) ↦ (p.1, exactKMedianStep p.1 p.2))
      (encPair encKMedian (encPair encNat (encOption encNat)))
      (encPair encKMedian (encPair encNat (encOption encNat))) := by
  let encSt := encPair encNat (encOption encNat)
  let encIn := encPair encKMedian encSt
  have hx : ComputableInPolyTime (fun p : KMedianInstance × (ℕ × Option ℕ) ↦ p.1)
      encIn encKMedian := fst _ _
  have hD : ComputableInPolyTime (fun p : KMedianInstance × (ℕ × Option ℕ) ↦ p.1.dist)
      encIn (encList (encList encNat)) := encKMedian_dist_polyTime hx
  have hk : ComputableInPolyTime (fun p : KMedianInstance × (ℕ × Option ℕ) ↦ p.1.k)
      encIn encNat := encKMedian_k_polyTime hx
  have hn : ComputableInPolyTime (fun p : KMedianInstance × (ℕ × Option ℕ) ↦ p.1.dist.length)
      encIn encUnary := (length_list (encList encNat)).comp hD
  have hr : ComputableInPolyTime (fun p : KMedianInstance × (ℕ × Option ℕ) ↦ p.2.1)
      encIn encNat := (fst _ _).comp (snd _ _)
  have hbest : ComputableInPolyTime (fun p : KMedianInstance × (ℕ × Option ℕ) ↦ p.2.2)
      encIn (encOption encNat) := (snd _ _).comp (snd _ _)
  have hC : ComputableInPolyTime
      (fun p : KMedianInstance × (ℕ × Option ℕ) ↦ unrankSmallSubset p.1.dist.length p.2.1)
      encIn (encList encNat) :=
    (computableInPolyTime_unrankSmallSubset.comp (hn.prod hr)).of_enc_eq fun _ ↦
      congrArg _ (by dsimp only [Function.comp_apply])
  have hc : ComputableInPolyTime
      (fun p : KMedianInstance × (ℕ × Option ℕ) ↦
        evalSubsetCost p.1.dist p.1.k (unrankSmallSubset p.1.dist.length p.2.1))
      encIn (encOption encNat) :=
    (computableInPolyTime_evalSubsetCost.comp ((hD.prod hk).prod hC)).of_enc_eq fun _ ↦
      congrArg _ (by dsimp only [Function.comp_apply])
  have hnextSt : ComputableInPolyTime
      (fun p : KMedianInstance × (ℕ × Option ℕ) ↦ exactKMedianStep p.1 p.2)
      encIn encSt :=
    ((binary_add' hr (const 1)).prod
      (computableInPolyTime_minOptNat.comp (hbest.prod hc))).of_enc_eq fun _ ↦ congrArg _ rfl
  exact hx.prod hnextSt

/-! ### State-Size Invariant & Multi-Tape TM Complexity (`ComputableInO`) -/

private theorem maxMatDist_size_le_encKMedian (x : KMedianInstance) :
    (maxMatDist x.dist).size ≤ (encKMedian x).length := by
  rcases maxMatDist_eq_zero_or_mem x.dist with h0 | ⟨row, hrow, hv⟩
  · simp [h0]
  · have h1 := length_le_encList_of_mem encNat hv
    have h2 := h1.trans (length_le_encList_of_mem (encList encNat) hrow)
    have h3 : (encList (encList encNat) x.dist).length ≤ (encKMedian x).length := by
      rw [encKMedian_apply, length_encPair]; dsimp only; omega
    rw [← length_encNat_eq_size]
    exact h2.trans h3

private theorem totalGuesses_le_two_pow (n : ℕ) : totalGuesses n ≤ 2 ^ n := by
  rw [totalGuesses_eq]
  calc ∑ i ∈ Finset.range (n / 3 + 1), n.choose i
      ≤ ∑ i ∈ Finset.range (n + 1), n.choose i :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    _ = 2 ^ n := Nat.sum_range_choose n

/-- **Multi-Tape Turing-machine complexity of `exactKMedianDecide`**: runs in time
`O((totalGuesses x.numPoints + 1) · (|encKMedian x| + 1)^e)` and polynomial space
`O((|encKMedian x| + 1)^e)`. -/
theorem computableInO_exactKMedianDecide :
    ∃ e : ℕ, ComputableInO exactKMedianDecide encKMedian encBool
      (fun x ↦ (totalGuesses x.numPoints + 1) * ((encKMedian x).length + 1) ^ e)
      (fun x ↦ ((encKMedian x).length + 1) ^ e) := by
  let encSt := encPair encNat (encOption encNat)
  let encLoop := encPair encKMedian encSt
  have hD_p : ComputableInPolyTime KMedianInstance.dist encKMedian (encList (encList encNat)) :=
    encKMedian_dist_polyTime id'
  have hk_p : ComputableInPolyTime KMedianInstance.k encKMedian encNat :=
    encKMedian_k_polyTime id'
  have hb_p : ComputableInPolyTime KMedianInstance.bound encKMedian encNat :=
    encKMedian_bound_polyTime id'
  have hn_p : ComputableInPolyTime (fun x : KMedianInstance ↦ x.dist.length)
      encKMedian encUnary := (length_list (encList encNat)).comp hD_p
  have htot_p : ComputableInPolyTime (fun x : KMedianInstance ↦ totalGuesses x.dist.length)
      encKMedian encNat := computableInPolyTime_totalGuesses.comp hn_p
  have hinit_p : ComputableInPolyTime
      (fun x : KMedianInstance ↦ (x, (0, (none : Option ℕ)))) encKMedian encLoop :=
    id'.prod ((const 0).prod (const none))
  have hvalid_p : ComputableInPolyTime
      (fun x : KMedianInstance ↦
        isValidDistBool x.dist && decide (1 ≤ x.k) && decide (x.k ≤ x.dist.length))
      encKMedian encBool :=
    bool_and.comp ((bool_and.comp ((computableInPolyTime_isValidDistBool.comp hD_p).prod
      (binary_le' (const 1) hk_p))).prod (binary_le' hk_p (unary_to_binary.comp hn_p)))
  have hcmp_p : ComputableInPolyTime
      (fun p : (KMedianInstance × (ℕ × Option ℕ)) ↦
        match p.2.2 with | none => false | some c => decide (c ≤ p.1.bound))
      encLoop encBool := by
    have h1 : ComputableInPolyTime
        (fun p : KMedianInstance × (ℕ × Option ℕ) ↦
          p.2.2.elim false fun c ↦ decide (c ≤ p.1.bound))
        encLoop encBool :=
      optionElimWithInput ((snd _ _).comp (snd _ _)) (const false)
        (binary_le' (snd encLoop encNat)
          (hb_p.comp ((fst encKMedian encSt).comp (fst encLoop encNat))))
    exact h1.of_enc_eq fun ⟨_, _, o⟩ ↦ congrArg _ (by cases o <;> rfl)
  obtain ⟨Tn, Sn, hTn, hSn, hn_inO⟩ := htot_p.exists_computableInO
  obtain ⟨Ti, Si, hTi, hSi, hi_inO⟩ := hinit_p.exists_computableInO
  obtain ⟨Ts, Ss, hTs, hSs, hs_inO⟩ := computableInPolyTime_exactKMedianStep.exists_computableInO
  obtain ⟨Tv, Sv, hTv, hSv, hv_inO⟩ := hvalid_p.exists_computableInO
  obtain ⟨Tc, Sc, hTc, hSc, hc_inO⟩ := hcmp_p.exists_computableInO
  obtain ⟨cs, ds, hcsds⟩ := (hTs.add hSs).exists_le
  -- Bound the loop state along all `k ≤ totalGuesses x.dist.length` steps.
  have hstate_inv : ∀ (x : KMedianInstance) (k : ℕ), k ≤ totalGuesses x.dist.length →
      let loopSt := (fun p : KMedianInstance × (ℕ × Option ℕ) ↦
        (p.1, exactKMedianStep p.1 p.2))^[k] (x, (0, none))
      loopSt.1 = x ∧ loopSt.2.1 = k ∧
        (∀ w, loopSt.2.2 = some w →
          w ≤ (2 * x.dist.length ^ 2 + 2 * x.dist.length) * maxMatDist x.dist) := by
    intro x k
    induction k with
    | zero => intro _; exact ⟨rfl, rfl, fun _ h ↦ by cases h⟩
    | succ k ih =>
      intro hk
      obtain ⟨h1, h2, h3⟩ := ih (by omega)
      rw [Function.iterate_succ_apply']
      set st := (fun p : KMedianInstance × (ℕ × Option ℕ) ↦
        (p.1, exactKMedianStep p.1 p.2))^[k] (x, (0, none))
      dsimp only
      rw [h1, exactKMedianStep_eq, h2]
      refine ⟨rfl, rfl, fun w hw ↦ ?_⟩
      rcases minOptNat_mem hw with hst | hc
      · exact h3 w hst
      · have hspec := unrankSmallSubset_spec (n := x.dist.length) (r := k) (by omega)
        exact evalSubsetCost_bound x.dist x.k (hspec.2.1.trans (Nat.div_le_self _ _)) hc
  have hlen_st : ∀ (x : KMedianInstance) (k : ℕ), k ≤ totalGuesses x.dist.length →
      (encLoop ((fun p : KMedianInstance × (ℕ × Option ℕ) ↦
        (p.1, exactKMedianStep p.1 p.2))^[k] (x, (0, none)))).length ≤
        16 * ((encKMedian x).length + 1) := by
    intro x k hk
    obtain ⟨h1, h2, h3⟩ := hstate_inv x k hk
    set L := (encKMedian x).length
    have hn_le : x.dist.length ≤ L := by
      have hdist : (encList (encList encNat) x.dist).length ≤ L := by
        dsimp only [L]; rw [encKMedian_apply, length_encPair]; dsimp only; omega
      exact (length_le_length_encList (encList encNat) x.dist).trans hdist
    have hk_sz : (encNat k).length ≤ L + 1 := by
      rw [length_encNat_eq_size]
      have hlt : k < 2 ^ (L + 1) := by
        have hle1 : totalGuesses x.dist.length ≤ 2 ^ x.dist.length := totalGuesses_le_two_pow _
        have hle2 : 2 ^ x.dist.length ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hn_le
        have hlt3 : 2 ^ L < 2 ^ (L + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self L)
        omega
      exact Nat.size_le.mpr hlt
    have ho_sz : (encOption encNat
        ((fun p : KMedianInstance × (ℕ × Option ℕ) ↦
          (p.1, exactKMedianStep p.1 p.2))^[k] (x, (0, none))).2.2).length ≤ 4 * L + 6 := by
      cases ho : ((fun p : KMedianInstance × (ℕ × Option ℕ) ↦
          (p.1, exactKMedianStep p.1 p.2))^[k] (x, (0, none))).2.2 with
      | none => simp [encOption_none]
      | some w =>
        simp only [encOption_some, List.length_cons, length_encNat_eq_size]
        have hw := h3 w ho
        have hsz1 := (Nat.size_le_size hw).trans
          (Nat.size_mul_le (2 * x.dist.length ^ 2 + 2 * x.dist.length) (maxMatDist x.dist))
        have hszW : (maxMatDist x.dist).size ≤ L := maxMatDist_size_le_encKMedian x
        have hszN : (2 * x.dist.length ^ 2 + 2 * x.dist.length).size ≤ 2 * L + 4 := by
          have hlt : 2 * x.dist.length ^ 2 + 2 * x.dist.length < 2 ^ (2 * L + 4) := by
            have hpow : ∀ m : ℕ, m + 1 < 2 ^ (m + 1) := fun m ↦ by
              induction m with
              | zero => decide
              | succ m ihm => rw [pow_succ]; omega
            have hLlt := hpow L
            have hsq : (L + 1) ^ 2 < 2 ^ (2 * L + 2) := by
              have hmul := Nat.mul_lt_mul'' hLlt hLlt
              rw [← sq, ← pow_add] at hmul
              have : L + 1 + (L + 1) = 2 * L + 2 := by ring
              rwa [this] at hmul
            have h4 : 2 ^ (2 * L + 4) = 4 * 2 ^ (2 * L + 2) := by
              rw [show 2 * L + 4 = 2 * L + 2 + 2 by ring, pow_add]; ring
            nlinarith
          exact Nat.size_le.mpr hlt
        omega
    simp only [encLoop, encSt, length_encPair, h1, h2]
    omega
  let B (x : KMedianInstance) : ℕ := 16 * ((encKMedian x).length + 1)
  let R (x : KMedianInstance) : ℕ := cs * (17 * ((encKMedian x).length + 1)) ^ ds
  have hloop_inO := ComputableInO.iterate hn_inO hi_inO hs_inO (R := R) (Q := R) (B := B)
    (fun x k hk ↦ by
      have hl := hlen_st x k hk
      have h1 := hcsds ((fun p ↦ (p.1, exactKMedianStep p.1 p.2))^[k] (x, (0, none)))
      have hbase : (encLoop ((fun p ↦ (p.1, exactKMedianStep p.1 p.2))^[k] (x, (0, none)))).length +
          1 ≤ 17 * ((encKMedian x).length + 1) := by omega
      exact (Nat.le_add_right _ _).trans (h1.trans (Nat.mul_le_mul_left cs
        (Nat.pow_le_pow_left hbase ds))))
    (fun x k hk ↦ by
      have hl := hlen_st x k hk
      have h1 := hcsds ((fun p ↦ (p.1, exactKMedianStep p.1 p.2))^[k] (x, (0, none)))
      have hbase : (encLoop ((fun p ↦ (p.1, exactKMedianStep p.1 p.2))^[k] (x, (0, none)))).length +
          1 ≤ 17 * ((encKMedian x).length + 1) := by omega
      exact (Nat.le_add_left _ _).trans (h1.trans (Nat.mul_le_mul_left cs
        (Nat.pow_le_pow_left hbase ds))))
    (fun x k hk ↦ hlen_st x k hk)
  have hdec_inO := hv_inO.ite (hc_inO.comp hloop_inO) (ComputableInO.const false)
  have hdec_eq : ∀ x : KMedianInstance,
      (if isValidDistBool x.dist && decide (1 ≤ x.k) && decide (x.k ≤ x.dist.length) then
        match ((fun p : KMedianInstance × (ℕ × Option ℕ) ↦
            (p.1, exactKMedianStep p.1 p.2))^[totalGuesses x.dist.length] (x, (0, none))).2.2 with
        | none => false
        | some c => decide (c ≤
            ((fun p : KMedianInstance × (ℕ × Option ℕ) ↦
              (p.1, exactKMedianStep p.1 p.2))^[totalGuesses x.dist.length] (x, (0, none))).1.bound)
      else false) = exactKMedianDecide x := fun x ↦ by
    have hiter : ∀ k,
        ((fun p : KMedianInstance × (ℕ × Option ℕ) ↦
          (p.1, exactKMedianStep p.1 p.2))^[k] (x, (0, none))) =
        (x, (exactKMedianStep x)^[k] (0, none)) := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    rw [hiter]
    rfl
  obtain ⟨cc, dc, hcdc⟩ := (hTc.add hSc).exists_le
  have hpoly_aux : PolyBounded (fun x : KMedianInstance ↦ (encKMedian x).length)
      (fun x ↦ Tv x + Sv x + Tn x + Sn x + Ti x + Si x) := by growth_poly
  obtain ⟨cp, dp, hcdp⟩ := hpoly_aux.exists_le
  let e := max (max dp (max ds dc)) 2
  let C := cp + cs * 17 ^ ds + cc * 17 ^ dc + 32
  refine ⟨e, (hdec_inO.mono C (fun x ↦ ?_) (fun x ↦ ?_)).of_enc_eq
    fun x ↦ congrArg encBool (hdec_eq x).symm⟩
  · set L := (encKMedian x).length
    set M := L + 1
    set G := totalGuesses x.numPoints + 1
    have hM1 : 1 ≤ M := Nat.succ_pos L
    have hG1 : 1 ≤ G := Nat.succ_pos _
    have hM_e : ∀ d ≤ e, M ^ d ≤ M ^ e := fun d hd ↦ Nat.pow_le_pow_right hM1 hd
    have haux : Tv x + Sv x + Tn x + Sn x + Ti x + Si x ≤ cp * M ^ e :=
      (hcdp x).trans (Nat.mul_le_mul_left cp (hM_e dp (by dsimp [e]; omega)))
    have hR : R x ≤ cs * 17 ^ ds * M ^ e := by
      dsimp only [R]; rw [mul_pow, ← mul_assoc]
      exact Nat.mul_le_mul_left _ (hM_e ds (by dsimp [e]; omega))
    have hB : B x ≤ 16 * M ^ e := by
      dsimp only [B]
      exact Nat.mul_le_mul_left 16 (Nat.le_self_pow (by dsimp [e]; omega) M)
    have hcnt : ((encNat (totalGuesses x.dist.length)).length + 1) ^ 2 ≤ 4 * M ^ e := by
      have hn_le : x.dist.length ≤ L := by
        have hdist : (encList (encList encNat) x.dist).length ≤ L := by
          dsimp only [L]; rw [encKMedian_apply, length_encPair]; dsimp only; omega
        exact (length_le_length_encList (encList encNat) x.dist).trans hdist
      have hsz_t : (encNat (totalGuesses x.dist.length)).length ≤ L + 1 := by
        rw [length_encNat_eq_size]
        have hlt : totalGuesses x.dist.length < 2 ^ (L + 1) := by
          have h1 := totalGuesses_le_two_pow x.dist.length
          have h2 : 2 ^ x.dist.length ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hn_le
          have h3 : 2 ^ L < 2 ^ (L + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self L)
          omega
        exact Nat.size_le.mpr hlt
      have hsq : ((encNat (totalGuesses x.dist.length)).length + 1) ^ 2 ≤ 4 * M ^ 2 := by
        calc _ ≤ (2 * M) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ = 4 * M ^ 2 := by ring
      exact hsq.trans (Nat.mul_le_mul_left 4 (hM_e 2 (by dsimp [e]; omega)))
    set finSt := (fun p ↦ (p.1, exactKMedianStep p.1 p.2))^[totalGuesses x.dist.length]
      (x, (0, none))
    have hc_le : Tc finSt ≤ cc * 17 ^ dc * M ^ e := by
      have h1 := hcdc finSt
      have hl : (encLoop finSt).length ≤ 16 * M := hlen_st x (totalGuesses x.dist.length) le_rfl
      have hbase : (encLoop finSt).length + 1 ≤ 17 * M := by omega
      calc Tc finSt ≤ Tc finSt + Sc finSt := Nat.le_add_right _ _
        _ ≤ cc * ((encLoop finSt).length + 1) ^ dc := h1
        _ ≤ cc * (17 * M) ^ dc := Nat.mul_le_mul_left cc (Nat.pow_le_pow_left hbase dc)
        _ = cc * 17 ^ dc * M ^ dc := by rw [mul_pow, mul_assoc]
        _ ≤ cc * 17 ^ dc * M ^ e := Nat.mul_le_mul_left _ (hM_e dc (by dsimp [e]; omega))
    have hL_le : L ≤ M ^ e := (show L ≤ M by omega).trans (Nat.le_self_pow (by dsimp [e]; omega) M)
    have hstep_sum : R x + B x + ((encNat (totalGuesses x.dist.length)).length + 1) ^ 2 ≤
        (cs * 17 ^ ds + 20) * M ^ e := by
      have : (cs * 17 ^ ds + 20) * M ^ e = cs * 17 ^ ds * M ^ e + 16 * M ^ e + 4 * M ^ e := by ring
      omega
    have hG_mul : (totalGuesses x.dist.length + 1) *
        (R x + B x + ((encNat (totalGuesses x.dist.length)).length + 1) ^ 2) ≤
        (cs * 17 ^ ds + 20) * (G * M ^ e) := by
      have : G = totalGuesses x.dist.length + 1 := rfl
      rw [← this]
      calc G * _ ≤ G * ((cs * 17 ^ ds + 20) * M ^ e) := Nat.mul_le_mul_left G hstep_sum
        _ = (cs * 17 ^ ds + 20) * (G * M ^ e) := by ring
    have hM_le_GM : M ^ e ≤ G * M ^ e := Nat.le_mul_of_pos_left _ hG1
    have hC_expand : C * (G * M ^ e + 1) = cp * (G * M ^ e) + (cs * 17 ^ ds + 20) * (G * M ^ e) +
        cc * 17 ^ dc * (G * M ^ e) + 12 * (G * M ^ e) + C := by dsimp [C]; ring
    split_ifs
    · rw [hC_expand]
      have h1 : cp * M ^ e ≤ cp * (G * M ^ e) := Nat.mul_le_mul_left cp hM_le_GM
      have h2 : cc * 17 ^ dc * M ^ e ≤ cc * 17 ^ dc * (G * M ^ e) :=
        Nat.mul_le_mul_left _ hM_le_GM
      omega
    · rw [hC_expand]
      have h1 : cp * M ^ e ≤ cp * (G * M ^ e) := Nat.mul_le_mul_left cp hM_le_GM
      omega
  · set L := (encKMedian x).length
    set M := L + 1
    have hM1 : 1 ≤ M := Nat.succ_pos L
    have hM_e : ∀ d ≤ e, M ^ d ≤ M ^ e := fun d hd ↦ Nat.pow_le_pow_right hM1 hd
    have haux : Tv x + Sv x + Tn x + Sn x + Ti x + Si x ≤ cp * M ^ e :=
      (hcdp x).trans (Nat.mul_le_mul_left cp (hM_e dp (by dsimp [e]; omega)))
    have hR : R x ≤ cs * 17 ^ ds * M ^ e := by
      dsimp only [R]; rw [mul_pow, ← mul_assoc]
      exact Nat.mul_le_mul_left _ (hM_e ds (by dsimp [e]; omega))
    have hB : B x ≤ 16 * M ^ e := by
      dsimp only [B]
      exact Nat.mul_le_mul_left 16 (Nat.le_self_pow (by dsimp [e]; omega) M)
    have hcnt : (encNat (totalGuesses x.dist.length)).length ≤ M ^ e := by
      have hn_le : x.dist.length ≤ L := by
        have hdist : (encList (encList encNat) x.dist).length ≤ L := by
          dsimp only [L]; rw [encKMedian_apply, length_encPair]; dsimp only; omega
        exact (length_le_length_encList (encList encNat) x.dist).trans hdist
      have hsz_t : (encNat (totalGuesses x.dist.length)).length ≤ M := by
        rw [length_encNat_eq_size]
        have hlt : totalGuesses x.dist.length < 2 ^ (L + 1) := by
          have h1 := totalGuesses_le_two_pow x.dist.length
          have h2 : 2 ^ x.dist.length ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hn_le
          have h3 : 2 ^ L < 2 ^ (L + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self L)
          omega
        exact Nat.size_le.mpr hlt
      exact hsz_t.trans (Nat.le_self_pow (by dsimp [e]; omega) M)
    set finSt := (fun p ↦ (p.1, exactKMedianStep p.1 p.2))^[totalGuesses x.dist.length]
      (x, (0, none))
    have hc_le : Sc finSt ≤ cc * 17 ^ dc * M ^ e := by
      have h1 := hcdc finSt
      have hl : (encLoop finSt).length ≤ 16 * M := hlen_st x (totalGuesses x.dist.length) le_rfl
      have hbase : (encLoop finSt).length + 1 ≤ 17 * M := by omega
      calc Sc finSt ≤ Tc finSt + Sc finSt := Nat.le_add_left _ _
        _ ≤ cc * ((encLoop finSt).length + 1) ^ dc := h1
        _ ≤ cc * (17 * M) ^ dc := Nat.mul_le_mul_left cc (Nat.pow_le_pow_left hbase dc)
        _ = cc * 17 ^ dc * M ^ dc := by rw [mul_pow, mul_assoc]
        _ ≤ cc * 17 ^ dc * M ^ e := Nat.mul_le_mul_left _ (hM_e dc (by dsimp [e]; omega))
    have hL_le : L ≤ M ^ e := (show L ≤ M by omega).trans (Nat.le_self_pow (by dsimp [e]; omega) M)
    have hC_expand : C * (M ^ e + 1) = cp * M ^ e + cs * 17 ^ ds * M ^ e +
        cc * 17 ^ dc * M ^ e + 32 * M ^ e + C := by dsimp [C]; ring
    rw [hC_expand]
    split_ifs <;> omega

/-! ### Theorem 1 (`thm:kmed-exp`, `main.tex:480-482`) & `k`-Means Companion -/

/-- **Theorem 1 (`thm:kmed-exp`, `main.tex:480-482`) — General `$k$-median`**:
`KMedian` is decidable on a Multi-Tape Turing Machine in time
`O((1.89)^n · (|encKMedian x| + 1)^e)`, where `n = x.numPoints`. -/
theorem kMedian_decidableInTimeO_189 :
    ∃ e : ℕ, DecidableInTimeO KMedian encKMedian fun x ↦
      (1.89 : ℝ) ^ x.numPoints * (((encKMedian x).length + 1 : ℕ) : ℝ) ^ e := by
  obtain ⟨e, h⟩ := computableInO_exactKMedianDecide
  refine ⟨e, (DecidableInTimeO.of_computableInO h (fun x ↦ (exactKMedianDecide_eq_true_iff x).symm)
    (T := fun x ↦ 2 * ((1.89 : ℝ) ^ x.numPoints * (((encKMedian x).length + 1 : ℕ) : ℝ) ^ e))
    fun x ↦ ?_).mono 2 (fun x ↦ le_add_of_nonneg_right (by norm_num)) (fun _ ↦ by positivity)⟩
  have h189 : (totalGuesses x.numPoints : ℝ) ≤ (1.89 : ℝ) ^ x.numPoints := by
    rw [totalGuesses_eq]
    simpa only [Nat.cast_sum] using sum_choose_le_189_pow x.numPoints
  have h1 : (1 : ℝ) ≤ (1.89 : ℝ) ^ x.numPoints := one_le_pow₀ (by norm_num)
  have hG : ((totalGuesses x.numPoints + 1 : ℕ) : ℝ) ≤ 2 * (1.89 : ℝ) ^ x.numPoints := by
    push_cast; linarith
  push_cast
  calc ((totalGuesses x.numPoints : ℝ) + 1) * (((encKMedian x).length : ℝ) + 1) ^ e
      ≤ (2 * (1.89 : ℝ) ^ x.numPoints) * (((encKMedian x).length : ℝ) + 1) ^ e :=
        mul_le_mul_of_nonneg_right (by push_cast at hG; exact hG) (by positivity)
    _ = 2 * ((1.89 : ℝ) ^ x.numPoints * (((encKMedian x).length : ℝ) + 1) ^ e) := by ring

/-- **Theorem 1 (`thm:kmed-exp`, `main.tex:480-482`) — Metric `$k$-median`**:
`MetricKMedian` is decidable on a Multi-Tape Turing Machine in time
`O((1.89)^n · (|encKMedian x| + 1)^e)`. -/
theorem metricKMedian_decidableInTimeO_189 :
    ∃ e : ℕ, DecidableInTimeO MetricKMedian encKMedian fun x ↦
      (1.89 : ℝ) ^ x.numPoints * (((encKMedian x).length + 1 : ℕ) : ℝ) ^ e := by
  obtain ⟨e₀, hK⟩ := kMedian_decidableInTimeO_189
  have hmet : ComputableInPolyTime (fun x : KMedianInstance ↦ isMetricDistBool x.dist)
      encKMedian encBool :=
    computableInPolyTime_isMetricDistBool.comp (encKMedian_dist_polyTime id')
  rw [metricKMedian_eq_inter]
  obtain ⟨e₁, hinter⟩ := hK.inter hmet (fun _ ↦ by positivity)
  refine ⟨max e₀ e₁, hinter.mono 2 (fun x ↦ ?_) (fun _ ↦ by positivity)⟩
  have hL1 : (1 : ℝ) ≤ ((encKMedian x).length + 1 : ℝ) := by exact_mod_cast Nat.succ_pos _
  have h189pos : (1 : ℝ) ≤ (1.89 : ℝ) ^ x.numPoints := one_le_pow₀ (by norm_num)
  have h1 : (1.89 : ℝ) ^ x.numPoints * (((encKMedian x).length + 1 : ℝ)) ^ e₀ ≤
      (1.89 : ℝ) ^ x.numPoints * (((encKMedian x).length + 1 : ℝ)) ^ max e₀ e₁ :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (le_max_left _ _)) (by positivity)
  have h2 : (((encKMedian x).length + 1 : ℝ)) ^ e₁ ≤
      (1.89 : ℝ) ^ x.numPoints * (((encKMedian x).length + 1 : ℝ)) ^ max e₀ e₁ :=
    (pow_le_pow_right₀ hL1 (le_max_right _ _)).trans (le_mul_of_one_le_left (by positivity) h189pos)
  have hnonneg : (0 : ℝ) ≤ (1.89 : ℝ) ^ x.numPoints *
      (((encKMedian x).length + 1 : ℝ)) ^ max e₀ e₁ := by positivity
  push_cast
  split_ifs <;> linarith

/-- Entrywise squaring of a `KMedianInstance` distance matrix for `$k$-means` (`main.tex:796`). -/
@[expose] def squareKMedianInstance (x : KMedianInstance) : KMedianInstance :=
  ⟨x.dist.map fun row ↦ row.map fun v ↦ v * v, x.k, x.bound⟩

private theorem computableInPolyTime_squareKMedianInstance :
    ComputableInPolyTime squareKMedianInstance encKMedian encKMedian := by
  unfold squareKMedianInstance
  have hD : ComputableInPolyTime KMedianInstance.dist encKMedian (encList (encList encNat)) :=
    encKMedian_dist_polyTime id'
  have hsq : ComputableInPolyTime (fun v : ℕ ↦ v * v) encNat encNat :=
    binary_mul.comp (id'.prod id')
  have hDsq : ComputableInPolyTime
      (fun x : KMedianInstance ↦ x.dist.map fun row ↦ row.map fun v ↦ v * v)
      encKMedian (encList (encList encNat)) :=
    ((map (map hsq)).comp hD).of_enc_eq fun _ ↦
      congrArg _ (by dsimp only [Function.comp_apply])
  exact encKMedian_mk_polyTime hDsq (encKMedian_k_polyTime id') (encKMedian_bound_polyTime id')

private theorem matDist_squareKMedian (D : List (List ℕ)) (i j : ℕ) :
    matDist (D.map fun row ↦ row.map fun v ↦ v * v) i j = sqDist D i j := by
  rw [matDist_eq_getD, sqDist_eq_mul, matDist_eq_getD]
  by_cases hi : i < D.length
  · rw [List.getD_eq_getElem (D.map _) [] (by simp [hi]), List.getElem_map,
      List.getD_eq_getElem D [] hi]
    by_cases hj : j < D[i].length
    · rw [List.getD_eq_getElem (D[i].map _) 0 (by simp [hj]), List.getElem_map,
        List.getD_eq_getElem D[i] 0 hj]
    · rw [List.getD_eq_default (D[i].map _) 0 (by simp; omega),
        List.getD_eq_default D[i] 0 (by omega)]
  · rw [List.getD_eq_default (D.map _) [] (by simp; omega),
      List.getD_eq_default D [] (by omega)]
    simp

private theorem isValidDist_squareKMedian {D : List (List ℕ)} (hD : IsValidDist D) :
    IsValidDist (D.map fun row ↦ row.map fun v ↦ v * v) := by
  obtain ⟨hlen, hdiag, hsym⟩ := isValidDist_iff.mp hD
  refine isValidDist_iff.mpr ⟨fun row hrow ↦ ?_, fun i hi ↦ ?_, fun i hi j hj ↦ ?_⟩
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hrow
    simp [hlen r hr]
  · rw [List.length_map] at hi
    rw [matDist_squareKMedian, sqDist_eq_mul, hdiag i hi, Nat.zero_mul]
  · rw [List.length_map] at hi hj
    rw [matDist_squareKMedian, matDist_squareKMedian, sqDist_eq_mul, sqDist_eq_mul, hsym i hi j hj]

/-- **Theorem 1 (`thm:kmed-exp`, `main.tex:480-482, 796-798`) — General `$k$-means`**:
by squaring distances (`squareKMedianInstance`), `KMeans` is decidable on a Multi-Tape Turing
Machine in time `O((1.89)^n · (|encKMedian x| + 1)^e)`. -/
theorem kMeans_decidableInTimeO_189 :
    ∃ e : ℕ, DecidableInTimeO KMeans encKMedian fun x ↦
      (1.89 : ℝ) ^ x.numPoints * (((encKMedian x).length + 1 : ℕ) : ℝ) ^ e := by
  obtain ⟨e₀, hK⟩ := kMedian_decidableInTimeO_189
  obtain ⟨g, t, c₀, hg, hmem_g, ht_le⟩ := hK.exists_computableInO
  have hval_p : ComputableInPolyTime (fun x : KMedianInstance ↦ isValidDistBool x.dist)
      encKMedian encBool := computableInPolyTime_isValidDistBool.comp (encKMedian_dist_polyTime id')
  have hdec_fn : ∀ x : KMedianInstance,
      x ∈ KMeans ↔ (isValidDistBool x.dist && g (squareKMedianInstance x)) = true := by
    intro x
    simp only [mem_kMeans_iff, Bool.and_eq_true, isValidDistBool_eq_true_iff, ← hmem_g,
      mem_kMedian_iff]
    have hlen_sq : (squareKMedianInstance x).dist.length = x.dist.length := List.length_map ..
    have hcl_iff : (∃ cl : KClustering (Fin x.dist.length) x.k,
        cl.cost (fun i j ↦ sqDist x.dist i.1 j.1) ≤ x.bound) ↔
      (∃ cl : KClustering (Fin (squareKMedianInstance x).dist.length) (squareKMedianInstance x).k,
        cl.cost (fun i j ↦ matDist (squareKMedianInstance x).dist i.1 j.1) ≤
          (squareKMedianInstance x).bound) := by
      have hfn : ∀ i j : ℕ, matDist (squareKMedianInstance x).dist i j = sqDist x.dist i j :=
        matDist_squareKMedian x.dist
      simp only [hfn]
      change (∃ cl : KClustering (Fin x.dist.length) x.k, _) ↔
        (∃ cl : KClustering (Fin (squareKMedianInstance x).dist.length) x.k, _)
      generalize (squareKMedianInstance x).dist.length = m at hlen_sq ⊢
      subst hlen_sq
      rfl
    constructor
    · rintro ⟨hD, hk1, hkn, hcl⟩
      exact ⟨hD, isValidDist_squareKMedian hD, hk1, hlen_sq.symm ▸ hkn, hcl_iff.mp hcl⟩
    · rintro ⟨hD, _, hk1, hkn, hcl⟩
      exact ⟨hD, hk1, hlen_sq ▸ hkn, hcl_iff.mpr hcl⟩
  obtain ⟨Ts, Ss, hTs, hSs, hsq_inO⟩ :=
    computableInPolyTime_squareKMedianInstance.exists_computableInO
  have hg_sq := hg.comp hsq_inO
  obtain ⟨Tv, Sv, hTv, hSv, hv_inO⟩ := hval_p.exists_computableInO
  obtain ⟨Ta, Sa, hTa, hSa, hand_inO⟩ := ComputableInPolyTime.bool_and.exists_computableInO
  have hdec_inO := hand_inO.comp (hv_inO.prod hg_sq)
  have hpoly : PolyBounded (fun x : KMedianInstance ↦ (encKMedian x).length)
      (fun x ↦ Tv x + Sv x + Ts x + Ss x +
        ((encKMedian (squareKMedianInstance x)).length + 1) ^ e₀ +
        Ta (isValidDistBool x.dist, g (squareKMedianInstance x)) +
        Sa (isValidDistBool x.dist, g (squareKMedianInstance x))) := by
    growth_poly [computableInPolyTime_squareKMedianInstance]
  obtain ⟨cp, dp, hcdp⟩ := hpoly.exists_le
  refine ⟨dp, (DecidableInTimeO.of_computableInO hdec_inO hdec_fn
    (T := fun x ↦ ((c₀ * cp + cp + c₀ + 4 : ℕ) : ℝ) *
      ((1.89 : ℝ) ^ x.numPoints * (((encKMedian x).length + 1 : ℕ) : ℝ) ^ dp))
    fun x ↦ ?_).mono (c₀ * cp + cp + c₀ + 4) (fun _ ↦ le_add_of_nonneg_right (by positivity))
    (fun _ ↦ by positivity)⟩
  have hp := hcdp x
  have htx := ht_le (squareKMedianInstance x)
  have hnp : (squareKMedianInstance x).numPoints = x.numPoints := List.length_map ..
  rw [hnp] at htx
  have h189pos : (1 : ℝ) ≤ (1.89 : ℝ) ^ x.numPoints := one_le_pow₀ (by norm_num)
  have hP1 : (1 : ℝ) ≤ (((encKMedian x).length + 1 : ℝ)) ^ dp :=
    one_le_pow₀ (by exact_mod_cast Nat.succ_pos _)
  set b_arg : Bool × Bool := (isValidDistBool x.dist, g (squareKMedianInstance x))
  have hcast_p : ((Tv x + Ts x + Ta b_arg : ℕ) : ℝ) ≤
      (cp : ℝ) * (((encKMedian x).length + 1 : ℝ)) ^ dp := by
    have : Tv x + Ts x + Ta b_arg ≤ cp * ((encKMedian x).length + 1) ^ dp := by omega
    exact_mod_cast this
  have hcast_sq : (((encKMedian (squareKMedianInstance x)).length + 1 : ℕ) : ℝ) ^ e₀ ≤
      (cp : ℝ) * (((encKMedian x).length + 1 : ℝ)) ^ dp := by
    have : ((encKMedian (squareKMedianInstance x)).length + 1) ^ e₀ ≤
        cp * ((encKMedian x).length + 1) ^ dp := by omega
    exact_mod_cast this
  set Q : ℝ := (1.89 : ℝ) ^ x.numPoints * (((encKMedian x).length + 1 : ℝ)) ^ dp
  have hQ1 : 1 ≤ Q := one_le_mul_of_one_le_of_one_le h189pos hP1
  have htx' : (t (squareKMedianInstance x) : ℝ) ≤ (c₀ : ℝ) * (cp : ℝ) * Q + (c₀ : ℝ) := by
    calc (t (squareKMedianInstance x) : ℝ)
        ≤ (c₀ : ℝ) * ((1.89 : ℝ) ^ x.numPoints *
            (((encKMedian (squareKMedianInstance x)).length + 1 : ℕ) : ℝ) ^ e₀) + (c₀ : ℝ) := htx
      _ ≤ (c₀ : ℝ) * ((1.89 : ℝ) ^ x.numPoints *
            ((cp : ℝ) * (((encKMedian x).length + 1 : ℝ)) ^ dp)) + (c₀ : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hcast_sq (by positivity)) (Nat.cast_nonneg c₀)) le_rfl
      _ = (c₀ : ℝ) * (cp : ℝ) * Q + (c₀ : ℝ) := by dsimp [Q]; ring
  have hcp_le : (cp : ℝ) * (((encKMedian x).length + 1 : ℝ)) ^ dp ≤ (cp : ℝ) * Q :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) h189pos) (Nat.cast_nonneg cp)
  have hc0_le : (c₀ : ℝ) ≤ (c₀ : ℝ) * Q := le_mul_of_one_le_right (Nat.cast_nonneg c₀) hQ1
  dsimp only [Function.comp_apply]
  have hgoal_sum : ((Tv x + (Ts x + t (squareKMedianInstance x)) + Ta b_arg : ℕ) : ℝ) =
      ((Tv x + Ts x + Ta b_arg : ℕ) : ℝ) + (t (squareKMedianInstance x) : ℝ) := by
    push_cast; ring
  change ((Tv x + (Ts x + t (squareKMedianInstance x)) + Ta b_arg : ℕ) : ℝ) ≤ _
  rw [hgoal_sum]
  push_cast at hcast_p ⊢
  change _ ≤ ((c₀ : ℝ) * (cp : ℝ) + (cp : ℝ) + (c₀ : ℝ) + 4) * Q
  linarith [hcast_p, hcp_le, hc0_le, htx', hQ1]

/-- **Theorem 1 (`thm:kmed-exp`, `main.tex:480-482, 796-798`) — Metric `$k$-means`**:
`MetricKMeans` is decidable on a Multi-Tape Turing Machine in time
`O((1.89)^n · (|encKMedian x| + 1)^e)`. -/
theorem metricKMeans_decidableInTimeO_189 :
    ∃ e : ℕ, DecidableInTimeO MetricKMeans encKMedian fun x ↦
      (1.89 : ℝ) ^ x.numPoints * (((encKMedian x).length + 1 : ℕ) : ℝ) ^ e := by
  obtain ⟨e₀, hK⟩ := kMeans_decidableInTimeO_189
  have hmet : ComputableInPolyTime (fun x : KMedianInstance ↦ isMetricDistBool x.dist)
      encKMedian encBool :=
    computableInPolyTime_isMetricDistBool.comp (encKMedian_dist_polyTime id')
  rw [metricKMeans_eq_inter]
  obtain ⟨e₁, hinter⟩ := hK.inter hmet (fun _ ↦ by positivity)
  refine ⟨max e₀ e₁, hinter.mono 2 (fun x ↦ ?_) (fun _ ↦ by positivity)⟩
  have hL1 : (1 : ℝ) ≤ ((encKMedian x).length + 1 : ℝ) := by exact_mod_cast Nat.succ_pos _
  have h189pos : (1 : ℝ) ≤ (1.89 : ℝ) ^ x.numPoints := one_le_pow₀ (by norm_num)
  have h1 : (1.89 : ℝ) ^ x.numPoints * (((encKMedian x).length + 1 : ℝ)) ^ e₀ ≤
      (1.89 : ℝ) ^ x.numPoints * (((encKMedian x).length + 1 : ℝ)) ^ max e₀ e₁ :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (le_max_left _ _)) (by positivity)
  have h2 : (((encKMedian x).length + 1 : ℝ)) ^ e₁ ≤
      (1.89 : ℝ) ^ x.numPoints * (((encKMedian x).length + 1 : ℝ)) ^ max e₀ e₁ :=
    (pow_le_pow_right₀ hL1 (le_max_right _ _)).trans (le_mul_of_one_le_left (by positivity) h189pos)
  have hnonneg : (0 : ℝ) ≤ (1.89 : ℝ) ^ x.numPoints *
      (((encKMedian x).length + 1 : ℝ)) ^ max e₀ e₁ := by positivity
  push_cast
  split_ifs <;> linarith

private theorem two_rpow_logb_189 (n : ℕ) :
    (2 : ℝ) ^ (Real.logb 2 1.89 * (n : ℝ)) = (1.89 : ℝ) ^ n := by
  rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by norm_num),
    Real.rpow_natCast]

/-- Exponential-time class corollary of Theorem 1: `KMedian` is in `DecidableInExpTime` at
exponent `log₂(1.89) < 1`. -/
theorem kMedian_decidableInExpTime_logb_189 :
    DecidableInExpTime KMedian encKMedian KMedianInstance.numPoints (Real.logb 2 1.89) := by
  obtain ⟨e, h⟩ := kMedian_decidableInTimeO_189
  exact ⟨e, h.mono 1 (fun x ↦ by rw [two_rpow_logb_189]; push_cast; linarith)
    (fun _ ↦ by positivity)⟩

/-- Exponential-time class corollary of Theorem 1: `MetricKMedian` is in `DecidableInExpTime` at
exponent `log₂(1.89) < 1`. -/
theorem metricKMedian_decidableInExpTime_logb_189 :
    DecidableInExpTime MetricKMedian encKMedian KMedianInstance.numPoints (Real.logb 2 1.89) := by
  obtain ⟨e, h⟩ := metricKMedian_decidableInTimeO_189
  exact ⟨e, h.mono 1 (fun x ↦ by rw [two_rpow_logb_189]; push_cast; linarith)
    (fun _ ↦ by positivity)⟩

/-- Exponential-time class corollary of Theorem 1: `KMeans` is in `DecidableInExpTime` at
exponent `log₂(1.89) < 1`. -/
theorem kMeans_decidableInExpTime_logb_189 :
    DecidableInExpTime KMeans encKMedian KMedianInstance.numPoints (Real.logb 2 1.89) := by
  obtain ⟨e, h⟩ := kMeans_decidableInTimeO_189
  exact ⟨e, h.mono 1 (fun x ↦ by rw [two_rpow_logb_189]; push_cast; linarith)
    (fun _ ↦ by positivity)⟩

/-- Exponential-time class corollary of Theorem 1: `MetricKMeans` is in `DecidableInExpTime` at
exponent `log₂(1.89) < 1`. -/
theorem metricKMeans_decidableInExpTime_logb_189 :
    DecidableInExpTime MetricKMeans encKMedian KMedianInstance.numPoints (Real.logb 2 1.89) := by
  obtain ⟨e, h⟩ := metricKMeans_decidableInTimeO_189
  exact ⟨e, h.mono 1 (fun x ↦ by rw [two_rpow_logb_189]; push_cast; linarith)
    (fun _ ↦ by positivity)⟩

/-! ### Non-Degenerate Witness -/

/-- Non-degenerate 4-point finite metric witness (`k = 2`) certifying `MetricKMedian`, `KMedian`,
`MetricKMeans`, `KMeans`, `exactKMedianOpt`, and `exactKMedianDecide`. -/
theorem witness_exactKMedian_nondegenerate :
    ∃ x : KMedianInstance,
      x.numPoints = 4 ∧ x.k = 2 ∧
      IsMetricDist x.dist ∧ x ∈ MetricKMedian ∧ x ∈ MetricKMeans ∧
      exactKMedianDecide x = true ∧
      exactKMedianOpt x = some 2 := by
  let D : List (List ℕ) :=
    [[0, 1, 3, 4],
     [1, 0, 2, 3],
     [3, 2, 0, 1],
     [4, 3, 1, 0]]
  let x : KMedianInstance := ⟨D, 2, 2⟩
  have hmet : IsMetricDist D := (isMetricDistBool_eq_true_iff D).mp (by decide)
  have hval : IsValidDist D := hmet.isValidDist
  let cl : KClustering (Fin 4) 2 :=
    ⟨{0, 2}, by decide, fun i ↦ if i.1 < 2 then 0 else 2,
      fun i ↦ by fin_cases i <;> decide,
      fun c hc ↦ by fin_cases c <;> simp at hc ⊢⟩
  have hcl_cost : cl.cost (fun i j ↦ matDist D i.1 j.1) = 2 := by decide
  have hcl_sq : cl.cost (fun i j ↦ sqDist D i.1 j.1) = 2 := by decide
  have hopt_ge : 2 ≤ optKMedianNat (fun i j : Fin 4 ↦ matDist D i.1 j.1) 2 := by
    obtain ⟨cl₀, hcl₀⟩ := exists_kClustering_optKMedianNat (k := 2)
      (fun i j : Fin 4 ↦ matDist D i.1 j.1) (by decide) (by decide)
    rw [← hcl₀]
    have hrem : (Finset.univ \ cl₀.centers).card = 2 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        cl₀.card_centers]
    have hpos : ∀ i ∈ Finset.univ \ cl₀.centers, 1 ≤ matDist D (cl₀.assign i).1 i.1 := fun i hi ↦ by
      have hnot : i ∉ cl₀.centers := (Finset.mem_sdiff.mp hi).2
      have hne : (cl₀.assign i).1 ≠ i.1 := fun h ↦ hnot (Fin.ext h ▸ cl₀.assign_mem i)
      exact (isMetricDist_iff.mp hmet).2.1 _ (cl₀.assign i).isLt _ i.isLt hne
    calc 2 = ∑ _i ∈ Finset.univ \ cl₀.centers, 1 := by simp [hrem]
      _ ≤ ∑ i ∈ Finset.univ \ cl₀.centers, matDist D (cl₀.assign i).1 i.1 :=
          Finset.sum_le_sum hpos
      _ ≤ ∑ i : Fin 4, matDist D (cl₀.assign i).1 i.1 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have hopt_eq : optKMedianNat (fun i j : Fin 4 ↦ matDist D i.1 j.1) 2 = 2 :=
    le_antisymm (hcl_cost ▸ optKMedianNat_le _ cl) hopt_ge
  have hmem1 : x ∈ MetricKMedian := by
    rw [mem_metricKMedian_iff]; exact ⟨hmet, by decide, by decide, cl, hcl_cost.le⟩
  have hmem2 : x ∈ MetricKMeans := by
    rw [mem_metricKMeans_iff]; exact ⟨hmet, by decide, by decide, cl, hcl_sq.le⟩
  have hdec : exactKMedianDecide x = true :=
    (exactKMedianDecide_eq_true_iff x).mpr (by
      rw [mem_metricKMedian_iff] at hmem1; rw [mem_kMedian_iff]; exact ⟨hval, hmem1.2⟩)
  have hopt_exec : exactKMedianOpt x = some 2 := by
    rw [exactKMedianOpt_eq_some_optKMedianNat hval (by decide) (by decide)]
    exact congrArg some hopt_eq
  exact ⟨x, rfl, rfl, hmet, hmem1, hmem2, hdec, hopt_exec⟩

end Papers.arxiv_2208_06847
