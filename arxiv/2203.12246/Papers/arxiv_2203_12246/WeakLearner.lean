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
public import Cslib.MachineLearning.PACLearning.Defs
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.MachineLearning.UniformLearning.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.MetricSpace.Basic
public import Papers.arxiv_2203_12246.AlternatingNegation
public import Papers.arxiv_2203_12246.BasicInequalities
public import Papers.arxiv_2203_12246.LookupLearner
public import Papers.arxiv_2203_12246.SliceRounding

import Cslib.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.BitVec
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2203_12246.CircuitArith
import Papers.arxiv_2203_12246.SliceBasis
import Papers.arxiv_2203_12246.SliceEstimator
import Papers.arxiv_2203_12246.WeakLearnerAux

/-!
# Weak Learners for `k`-Monotone Functions and Section 6 Open Conjectures

This module formalizes Definition 1.2 (`def:learner`, `paper.tex:155-159`), Proposition 5.1
(`prop:learner`, `paper.tex:487-489`), Theorem 1.4 (`thm:learner`, `paper.tex:180-182`), and
Section 6 Open Conjectures 6.1 and 6.2 (`conj:fourier_spectrum`, `conj:fourier_spectrum2`,
`paper.tex:579-585`) of Chen, Guo, Li, Lin, and Sun, *New Distinguishers for Negation-Limited
Weak Pseudorandom Functions* (`arXiv:2203.12246`).

## Main definitions

* `Papers.arxiv_2203_12246.HasLearnerCircuitSize`, `WeaklyLearns`: Definition 1.2
  (`def:learner`), combining `Cslib.MachineLearning.UniformLearning.Learns` with explicit De Morgan
  circuit size bounds on packed `(labeled samples, query)` inputs.
* `Papers.arxiv_2203_12246.FourierSpectrumConjecture`: Conjecture 6.1 (`conj:fourier_spectrum`).
* `Papers.arxiv_2203_12246.TwoMonotoneFourierConjecture`: Conjecture 6.2
  (`conj:fourier_spectrum2`).

## Main results

* `Papers.arxiv_2203_12246.weakLearner_concentrated`: Proposition 5.1 (`prop:learner`) for
  `(t, d, 1/2)`-concentrated functions.
* `Papers.arxiv_2203_12246.weakLearner_kMonotone`: Theorem 1.4 (`thm:learner`) for all `n ≥ 2`
  and `k ≥ 1`.
* `Papers.arxiv_2203_12246.fourierSpectrumConjecture_implies_twoMonotone`: Conjecture 6.1 implies
  Conjecture 6.2 (`paper.tex:582`).
* `Papers.arxiv_2203_12246.witness_weakLearner_twoMonotone_large`,
  `witness_weakLearner_twoMonotone_small`: non-degenerate joint non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2203_12246

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.MachineLearning.UniformLearning Cslib.MachineLearning.PACLearning Cslib.Probability
open Filter Finset Real Topology
open scoped BigOperators

/-! ### Definition 1.2 (`def:learner`, `paper.tex:155-159`) -/

/-- Explicit De Morgan circuit complexity bound `S` for a deterministic learner `A` taking `M`
uniform labeled examples and a query bitstring packed via `packSamplesAndQuery`. -/
def HasLearnerCircuitSize {n M : ℕ} (A : Learner (BitString n) Bool M) (S : ℕ) : Prop :=
  ∃ D : Circuit Boolean.signature (M * (n + 1) + n) 1,
    (∀ samp x, D.eval interpretation (packSamplesAndQuery samp x) 0 = A samp x) ∧ D.size ≤ S

/-- **Definition 1.2** (`def:learner`, `paper.tex:155-159`): a concept class `C` on `{0, 1}ⁿ` is
weakly learnable in sample and De Morgan circuit complexity `T` with advantage `adv` and failure
probability at most `δ` if there is a learner `A` using `M ≤ T` uniform random examples and circuit
size `≤ T` satisfying `UniformLearning.Learns A C (1 / 2 - adv) δ`. -/
def WeaklyLearns {n : ℕ} (C : ConceptClass (BitString n) Bool) (T : ℕ) (adv δ : ℝ) : Prop :=
  ∃ (M : ℕ) (A : Learner (BitString n) Bool M),
    M ≤ T ∧ HasLearnerCircuitSize A T ∧ Learns A C (1 / 2 - adv) δ

/-! ### Proposition 5.1 (`prop:learner`, `paper.tex:487-489`) -/

/-- Auxiliary bound `log₂ n ≤ n / 16` for all `n ≥ 1024`. -/
private theorem logb_two_le_div_sixteen {n : ℕ} (hn : 1024 ≤ n) :
    Real.logb 2 (n : ℝ) ≤ (n : ℝ) / 16 := by
  have hn_r : (1024 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog2_gt : (1 : ℝ) / 2 < Real.log 2 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hlogn : Real.log (n : ℝ) ≤ (n : ℝ) / 32 := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (n : ℝ) / 64 by linarith)
    have h2 : Real.log (n : ℝ) = Real.log ((n : ℝ) / 64) + ((6 : ℕ) : ℝ) * Real.log 2 := by
      rw [← Real.log_pow, ← Real.log_mul (by linarith) (by positivity)]
      congr 1; ring
    have h3 : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      linarith [Real.add_one_le_exp (1 : ℝ)]
    push_cast at h2
    linarith
  rw [Real.logb, div_le_iff₀ (by linarith)]
  have hmul : (n : ℝ) / 16 * (1 / 2) ≤ (n : ℝ) / 16 * Real.log 2 :=
    mul_le_mul_of_nonneg_left (le_of_lt hlog2_gt) (by linarith)
  linarith

/-- Deterministic post-good-event error bound for Algorithm 2 (`sliceWeakLearner`): when the
training sample estimates every low-degree inner product on slice `r₀ ∈ [L, U]` accurately and the
validation sample estimates every candidate's error within `p_min / 80`, the returned hypothesis
achieves uniform error at most `1 / 2 - 1 / n^6`. -/
private theorem sliceWeakLearner_good_sample_err {w M_scale m₁ m₂ n d L U r₀ : ℕ} {p_min : ℝ}
    (hn1 : 1 ≤ n) (hr₀_Icc : r₀ ∈ Finset.Icc L U) (hr₀_1 : n ≤ 4 * r₀) (hr₀_2 : 4 * r₀ ≤ 3 * n)
    (h8d : 8 * d ≤ n) (hm1_pos : 0 < m₁) (hw_pos1 : 1 ≤ w)
    (hM_ge : 64 * (n + 1) ^ d * m₁ * n ^ (2 * d) + 1 ≤ M_scale)
    (hpr_ge : p_min ≤ (n.choose r₀ : ℝ) / (2 : ℝ) ^ n)
    (hpmin_adv : 1 / (n : ℝ) ^ 6 ≤ p_min / 40)
    (hm2_ovf : m₂ + 1 < 2 ^ w)
    (f : BooleanFunction n)
    (hwt_gt : sliceWeightGt (sliceRestrict (fun u => signVal (f u)) r₀) d < 1 / 2)
    (X : Fin (m₁ + m₂) → BitString n)
    (hov : ∀ u : BitString n,
      let z₁ := packSamples (fun j : Fin m₁ => (X ⟨j.1, by omega⟩, f (X ⟨j.1, by omega⟩)))
      (gPosWord w M_scale m₁ n d r₀ z₁ u).toNat * 100 + 100 * M_scale < 2 ^ w ∧
      (gNegWord w M_scale m₁ n d r₀ z₁ u).toNat * 100 + 200 * M_scale < 2 ^ w ∧
      (((gPosWord w M_scale m₁ n d r₀ z₁ u).toNat : ℝ) -
        ((gNegWord w M_scale m₁ n d r₀ z₁ u).toNat : ℝ)) =
        ∑ p : Σ d' : Fin (d + 1), TopSet n d'.1,
          (evalScaledWeight M_scale m₁ n r₀ p.1.1 p.2 : ℝ) *
            (∑ j : Fin m₁, (if weight (unpackSampleX z₁ j) = r₀ then (1 : ℝ) else 0) *
              signVal (unpackSampleY z₁ j) * chiBasis p.2 (unpackSampleX z₁ j)) *
            chiBasis p.2 u)
    (hgood1 : ∀ (d' : Fin (d + 1)) (B : TopSet n d'.1),
      |(∑ j : Fin m₁, (if weight (X ⟨j.1, by omega⟩) = r₀ then (1 : ℝ) else 0) *
          signVal (f (X ⟨j.1, by omega⟩)) * chiBasis B (X ⟨j.1, by omega⟩)) / (m₁ : ℝ) -
        ((n.choose r₀ : ℝ) / (2 : ℝ) ^ n) *
          sliceInner (sliceRestrict (fun u => signVal (f u)) r₀)
            (fun u : Slice n r₀ => chiBasis B u.1)| ≤
      ((n.choose r₀ : ℝ) / (2 : ℝ) ^ n) * ((1 : ℝ) / 32) ^ d /
        (128 * ((n + 1 : ℝ) ^ d) * ((n : ℝ) ^ d + 1)))
    (hgood2 : ∀ c ∈ sliceCandList L U,
      let z₁ := packSamples (fun j : Fin m₁ => (X ⟨j.1, by omega⟩, f (X ⟨j.1, by omega⟩)))
      |(∑ k : Fin m₂,
          if candEval w M_scale m₁ n d c z₁ (X ⟨m₁ + k.1, by omega⟩) ≠
              f (X ⟨m₁ + k.1, by omega⟩) then (1 : ℝ) else 0) / (m₂ : ℝ) -
        uniformError f (fun u => candEval w M_scale m₁ n d c z₁ u)| < p_min / 80) :
    uniformError f (sliceWeakLearner w M_scale m₁ m₂ n d L U (examples f X)) ≤
      1 / 2 - 1 / (n : ℝ) ^ 6 := by
  let x₁ : Fin m₁ → BitString n := fun j => X ⟨j.1, by omega⟩
  let x₂ : Fin m₂ → BitString n := fun k => X ⟨m₁ + k.1, by omega⟩
  let samp := examples f X
  let mkZ₁ : BitString (m₁ * (n + 1)) := packSamples fun j => (x₁ j, f (x₁ j))
  let z₁_pack : BitString (m₁ * (n + 1)) :=
    unpackTrainBits (m₁ := m₁) (m₂ := m₂) (packSamplesAndQuery samp (fun _ => false))
  have hz₁_eq : z₁_pack = mkZ₁ := by
    have hpart : ∀ j : Fin m₁,
        unpackSampleX z₁_pack j = unpackSampleX mkZ₁ j ∧
        unpackSampleY z₁_pack j = unpackSampleY mkZ₁ j := fun j => by
      rw [unpackSampleX_unpackTrainBits_packSamplesAndQuery,
        unpackSampleY_unpackTrainBits_packSamplesAndQuery,
        unpackSampleX_packSamples, unpackSampleY_packSamples]
      simp [samp, x₁]
    funext idx
    let q := idx.1 / (n + 1)
    let rem := idx.1 % (n + 1)
    have hq_lt : q < m₁ := Nat.div_lt_of_lt_mul (Nat.mul_comm m₁ (n + 1) ▸ idx.2)
    by_cases hrem : rem < n
    · have hidx : idx = sampleXIdx ⟨q, hq_lt⟩ ⟨rem, hrem⟩ := by
        apply Fin.ext
        rw [sampleXIdx_val]
        have hdiv : (n + 1) * q + rem = idx.1 := Nat.div_add_mod idx.1 (n + 1)
        rw [Nat.mul_comm] at hdiv
        exact hdiv.symm
      rw [hidx, ← unpackSampleX_apply z₁_pack, ← unpackSampleX_apply mkZ₁]
      exact congrFun (hpart ⟨q, hq_lt⟩).1 ⟨rem, hrem⟩
    · have hrem_eq : rem = n := by
        have : rem < n + 1 := Nat.mod_lt _ (Nat.succ_pos n)
        omega
      have hidx : idx = sampleYIdx (n := n) ⟨q, hq_lt⟩ := by
        apply Fin.ext
        rw [sampleYIdx_val n]
        have hdiv : (n + 1) * q + rem = idx.1 := Nat.div_add_mod idx.1 (n + 1)
        rw [Nat.mul_comm, hrem_eq] at hdiv
        exact hdiv.symm
      rw [hidx, ← unpackSampleY_apply z₁_pack, ← unpackSampleY_apply mkZ₁]
      exact (hpart ⟨q, hq_lt⟩).2
  obtain ⟨j₀, b₀, hcstar_err⟩ := gWord_approx_exists_cand hn1 hr₀_1 hr₀_2 h8d hm1_pos hM_ge
    hpr_ge f x₁ mkZ₁
    (fun j => unpackSampleX_packSamples _ j) (fun j => unpackSampleY_packSamples _ j) hwt_gt
    hov hgood1
  let cstar : ℕ × Fin 100 × Bool := (r₀, j₀, b₀)
  have hcstar_mem : cstar ∈ sliceCandList L U := (mem_sliceCandList_iff cstar).mpr hr₀_Icc
  let valKey : (ℕ × Fin 100 × Bool) → BitVec w := fun c =>
    valErrWord w M_scale m₁ m₂ n d c (packSamplesAndQuery samp (fun _ => false))
  have hvalKey_indep : ∀ c x,
      valErrWord w M_scale m₁ m₂ n d c (packSamplesAndQuery samp x) = valKey c := by
    intro c x
    dsimp only [valKey]
    rw [valErrWord_eq, valErrWord_eq]
    congr 1
    refine List.map_congr_left fun k _ => ?_
    rw [unpackTrainBits_packSamplesAndQuery_indep samp x (fun _ => false),
      unpackValX_packSamplesAndQuery, unpackValX_packSamplesAndQuery,
      unpackValY_packSamplesAndQuery, unpackValY_packSamplesAndQuery]
  have hvalKey_toNat : ∀ c, ((valKey c).toNat : ℝ) =
      ∑ k : Fin m₂,
        if candEval w M_scale m₁ n d c mkZ₁ (x₂ k) ≠ f (x₂ k) then (1 : ℝ) else 0 := by
    intro c
    dsimp only [valKey]
    rw [valErrWord_eq]
    have h1lt : 1 < 2 ^ w := by
      calc 1 < 2 ^ 1 := by norm_num
        _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw_pos1
    have hbit : ∀ b : Bool, (BitVec.ofNat w b.toNat).toNat = b.toNat := fun b => by
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (lt_of_le_of_lt (by cases b <;> simp) h1lt)
    have hsum_le : (((List.finRange m₂).map fun k => BitVec.ofNat w
        (candEval w M_scale m₁ n d c z₁_pack (unpackValX (m₁ := m₁) (m₂ := m₂)
            (packSamplesAndQuery samp (fun _ => false)) k) ^^
          unpackValY (m₁ := m₁) (m₂ := m₂)
            (packSamplesAndQuery samp (fun _ => false)) k).toNat).map BitVec.toNat).sum ≤ m₂ := by
      rw [List.map_map]
      have hle1 : ∀ b : Bool, b.toNat ≤ 1 := fun b => by cases b <;> decide
      refine (list_sum_map_le_mul (List.finRange m₂) _ 1 fun k _ => ?_).trans ?_
      · exact (hbit _).le.trans (hle1 _)
      · simp [List.length_finRange]
    have htoNat : (bitVecSum ((List.finRange m₂).map fun k => BitVec.ofNat w
        (candEval w M_scale m₁ n d c z₁_pack (unpackValX (m₁ := m₁) (m₂ := m₂)
            (packSamplesAndQuery samp (fun _ => false)) k) ^^
          unpackValY (m₁ := m₁) (m₂ := m₂)
            (packSamplesAndQuery samp (fun _ => false)) k).toNat)).toNat =
        ((List.finRange m₂).map fun k =>
          (candEval w M_scale m₁ n d c mkZ₁ (x₂ k) ^^ f (x₂ k)).toNat).sum := by
      have hlt_w := lt_of_le_of_lt hsum_le (lt_trans (Nat.lt_succ_self m₂) hm2_ovf)
      rw [toNat_bitVecSum_of_lt _ hlt_w, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun k _ => ?_)
      simp only [Function.comp_def, hbit, hz₁_eq, unpackValX_packSamplesAndQuery,
        unpackValY_packSamplesAndQuery, samp, x₂, examples_apply]
    rw [htoNat]
    have hof : (List.finRange m₂).map (fun k =>
        (candEval w M_scale m₁ n d c mkZ₁ (x₂ k) ^^ f (x₂ k)).toNat) =
        List.ofFn (fun k =>
          (candEval w M_scale m₁ n d c mkZ₁ (x₂ k) ^^ f (x₂ k)).toNat) := by
      apply List.ext_getElem <;> simp
    rw [hof, List.sum_ofFn, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    cases candEval w M_scale m₁ n d c mkZ₁ (x₂ k) <;> cases f (x₂ k) <;> simp
  have hvalKey_le_m2 : ∀ c, (valKey c).toNat ≤ m₂ := fun c => by
    have h1 : ((valKey c).toNat : ℝ) ≤ (m₂ : ℝ) := by
      rw [hvalKey_toNat c]
      calc _ ≤ ∑ _k : Fin m₂, (1 : ℝ) :=
            Finset.sum_le_sum fun k _ => by split_ifs <;> norm_num
        _ = (m₂ : ℝ) := by simp
    exact_mod_cast h1
  have hpick := pickMinKey_spec valKey (sliceCandList L U) (BitVec.ofNat w (m₂ + 1), none)
  have hsent : (BitVec.ofNat w (m₂ + 1)).toNat = m₂ + 1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm2_ovf]
  have hlt_sent :
      (pickMinKey valKey (sliceCandList L U) (BitVec.ofNat w (m₂ + 1), none)).1.toNat <
      m₂ + 1 := lt_of_le_of_lt ((hpick.2.2 cstar hcstar_mem).trans (hvalKey_le_m2 cstar))
    (Nat.lt_succ_self m₂)
  obtain ⟨c_win, hcwin_mem, hwin_eq⟩ :
      ∃ c_win ∈ sliceCandList L U,
        pickMinKey valKey (sliceCandList L U) (BitVec.ofNat w (m₂ + 1), none) =
          (valKey c_win, some c_win) := by
    rcases hpick.1 with hEq | ⟨c, hc, hEq⟩
    · rw [hEq, hsent] at hlt_sent
      omega
    · exact ⟨c, hc, hEq⟩
  have hlearner_eq : sliceWeakLearner w M_scale m₁ m₂ n d L U samp =
      fun u => candEval w M_scale m₁ n d c_win mkZ₁ u := by
    funext u
    rw [sliceWeakLearner_eq, sliceWeakLearnerFn_eq]
    have hmap_eq : ((sliceCandList L U).map fun c =>
        (valErrWord w M_scale m₁ m₂ n d c (packSamplesAndQuery samp u),
          candEval w M_scale m₁ n d c
            (unpackTrainBits (m₁ := m₁) (m₂ := m₂) (packSamplesAndQuery samp u))
            (unpackQuery (packSamplesAndQuery samp u)))) =
        (sliceCandList L U).map fun c =>
          (valKey c, candEval w M_scale m₁ n d c mkZ₁ u) := by
      refine List.map_congr_left fun c _ => ?_
      have hz₁_eq' : unpackTrainBits (m₁ := m₁) (m₂ := m₂)
          (packSamplesAndQuery samp (fun _ => false)) = mkZ₁ := hz₁_eq
      rw [hvalKey_indep c u, unpackTrainBits_packSamplesAndQuery_indep samp u (fun _ => false),
        hz₁_eq', unpackQuery_packSamplesAndQuery]
    rw [hmap_eq]
    have hf_eq := foldl_keyedMinWord_eq_pickMinKey valKey
      (fun c => candEval w M_scale m₁ n d c mkZ₁ u) false
      (sliceCandList L U) (BitVec.ofNat w (m₂ + 1), none)
    have hsnd := congrArg Prod.snd hf_eq
    dsimp only at hsnd
    rw [hsnd, hwin_eq]
  have hwin_le_star : ((valKey c_win).toNat : ℝ) / (m₂ : ℝ) ≤
      ((valKey cstar).toNat : ℝ) / (m₂ : ℝ) := by
    have hnat : (valKey c_win).toNat ≤ (valKey cstar).toNat := by
      have := hpick.2.2 cstar hcstar_mem
      rw [hwin_eq] at this
      exact this
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hnat) (by positivity)
  have hval_good : ∀ c ∈ sliceCandList L U,
      |((valKey c).toNat : ℝ) / (m₂ : ℝ) -
        uniformError f (fun u => candEval w M_scale m₁ n d c mkZ₁ u)| < p_min / 80 := by
    intro c hc
    rw [hvalKey_toNat c]
    exact hgood2 c hc
  have herr_win := abs_lt.mp (hval_good c_win hcwin_mem)
  have herr_star := abs_lt.mp (hval_good cstar hcstar_mem)
  rw [hlearner_eq]
  linarith only [hcstar_err, hpmin_adv, hwin_le_star, herr_win.1, herr_win.2,
    herr_star.1, herr_star.2]

/-- **Proposition 5.1** (`prop:learner`, `paper.tex:487-489`): for `n ≥ 1024`,
`1 < t ≤ √(n log₂ n)`, and `d log₂ n ≤ n / 32`, Algorithm 2 (`sliceWeakLearner`) weakly learns the
class of `(t, d, 1/2)`-concentrated Boolean functions with advantage `1 / n^6`, failure probability
at most `1 / 10`, and sample and De Morgan circuit complexity at most
`⌊exp(50 * ((d + 1) * log₂ n + t² / n))⌋₊`. -/
theorem weakLearner_concentrated {n d : ℕ} {t : ℝ}
    (hn : 1024 ≤ n) (ht1 : 1 < t)
    (ht_le : t ≤ Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ)))
    (hd : (d : ℝ) * Real.logb 2 (n : ℝ) ≤ (n : ℝ) / 32) :
    WeaklyLearns
      {f : BooleanFunction n | IsConcentrated t d (1 / 2) (fun x => signVal (f x))}
      ⌊Real.exp (50 * (((d : ℝ) + 1) * Real.logb 2 (n : ℝ) + t ^ 2 / (n : ℝ)))⌋₊
      (1 / (n : ℝ) ^ 6) (1 / 10) := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hn_r : (1024 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_ge : (10 : ℝ) ≤ Real.logb 2 (n : ℝ) := logb_two_ge_ten hn
  have hlogn_le : Real.log (n : ℝ) ≤ Real.logb 2 (n : ℝ) := log_le_logb_two (by linarith)
  have hlog_le_n16 : Real.logb 2 (n : ℝ) ≤ (n : ℝ) / 16 := logb_two_le_div_sixteen hn
  have ht4 : t ≤ (n : ℝ) / 4 := by
    refine ht_le.trans ?_
    rw [Real.sqrt_le_iff]
    exact ⟨by linarith, by nlinarith⟩
  have h8d : 8 * d ≤ n := by
    have : (d : ℝ) * 10 ≤ (n : ℝ) / 32 :=
      (mul_le_mul_of_nonneg_left hlog_ge (Nat.cast_nonneg d)).trans hd
    have : (8 * d : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast this
  -- Exponent scale `E = (d + 1) log₂ n + t² / n ≥ 10`.
  let E : ℝ := ((d : ℝ) + 1) * Real.logb 2 (n : ℝ) + t ^ 2 / (n : ℝ)
  have hE_ge : (10 : ℝ) ≤ E := by
    have h1 : (10 : ℝ) ≤ ((d : ℝ) + 1) * Real.logb 2 (n : ℝ) := by nlinarith
    have h2 : 0 ≤ t ^ 2 / (n : ℝ) := by positivity
    linarith
  have ht2n_le : t ^ 2 / (n : ℝ) ≤ E := by
    have : 0 ≤ ((d : ℝ) + 1) * Real.logb 2 (n : ℝ) := by positivity
    linarith
  have hdlog_le : (d : ℝ) * Real.logb 2 (n : ℝ) ≤ E := by
    have : 0 ≤ Real.logb 2 (n : ℝ) + t ^ 2 / (n : ℝ) := by positivity
    nlinarith
  have hlog_le_E : Real.logb 2 (n : ℝ) ≤ E := by
    have : 0 ≤ (d : ℝ) * Real.logb 2 (n : ℝ) + t ^ 2 / (n : ℝ) := by positivity
    nlinarith
  have hn_le_expE : (n : ℝ) ≤ Real.exp E := by
    calc (n : ℝ) = Real.exp (Real.log (n : ℝ)) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp E := Real.exp_le_exp.mpr (hlogn_le.trans hlog_le_E)
  have hnd_le_expE : (n : ℝ) ^ d ≤ Real.exp E := by
    calc (n : ℝ) ^ d = Real.exp ((d : ℕ) * Real.log (n : ℝ)) := by
          rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
      _ ≤ Real.exp E := Real.exp_le_exp.mpr
          ((mul_le_mul_of_nonneg_left hlogn_le (Nat.cast_nonneg d)).trans hdlog_le)
  have hn1d_le_exp2E : (n + 1 : ℝ) ^ d ≤ Real.exp (2 * E) := by
    calc (n + 1 : ℝ) ^ d ≤ ((n : ℝ) ^ 2) ^ d :=
          pow_le_pow_left₀ (by positivity) (by nlinarith) d
      _ = ((n : ℝ) ^ d) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
      _ ≤ (Real.exp E) ^ 2 := pow_le_pow_left₀ (by positivity) hnd_le_expE 2
      _ = Real.exp (2 * E) := by rw [← Real.exp_nat_mul]; norm_cast
  have h32d_le_expE : (32 : ℝ) ^ d ≤ Real.exp E :=
    (pow_le_pow_left₀ (by norm_num) (by linarith : (32 : ℝ) ≤ (n : ℝ)) d).trans hnd_le_expE
  -- Slice window `[L, U]` and lower bound `p_min`.
  let L : ℕ := ⌈(n : ℝ) / 2 - t / 2⌉₊
  let U : ℕ := ⌊(n : ℝ) / 2 + t / 2⌋₊
  have hL_ge : (n : ℝ) / 2 - t / 2 ≤ (L : ℝ) := Nat.le_ceil _
  have hU_le : (U : ℝ) ≤ (n : ℝ) / 2 + t / 2 := Nat.floor_le (by linarith)
  have h4L : n ≤ 4 * L := by
    have : (n : ℝ) ≤ 4 * (L : ℝ) := by linarith
    exact_mod_cast this
  have h4U : 4 * U ≤ 3 * n := by
    have : (4 * U : ℝ) ≤ 3 * (n : ℝ) := by linarith
    exact_mod_cast this
  have hUn : U ≤ n := by omega
  have hmid : ∀ r ∈ Finset.Icc L U, |(r : ℝ) - (n : ℝ) / 2| ≤ t / 2 := by
    intro r hr
    have h1 : (L : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).1
    have h2 : (r : ℝ) ≤ (U : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).2
    rw [abs_le]
    constructor <;> linarith
  let p_min : ℝ := (1 / (2 * Real.sqrt (n : ℝ))) * Real.exp (-2 * t ^ 2 / (n : ℝ))
  have hp_pos : 0 < p_min := by positivity
  have hp_le : ∀ r ∈ Finset.Icc L U, p_min ≤ (n.choose r : ℝ) / (2 : ℝ) ^ n := by
    intro r hr
    have hr1 : n ≤ 4 * r := h4L.trans (Nat.mul_le_mul_left 4 (Finset.mem_Icc.mp hr).1)
    have hr2 : 4 * r ≤ 3 * n := (Nat.mul_le_mul_left 4 (Finset.mem_Icc.mp hr).2).trans h4U
    exact binomial_middle_slice_lower hn1 hr1 hr2 (hmid r hr)
  have hpinv_le : 1 / p_min ≤ Real.exp (3 * E) := by
    dsimp only [p_min]
    have hrew : 1 / ((1 / (2 * Real.sqrt (n : ℝ))) * Real.exp (-2 * t ^ 2 / (n : ℝ))) =
        2 * Real.sqrt (n : ℝ) * Real.exp (2 * (t ^ 2 / (n : ℝ))) := by
      rw [show -2 * t ^ 2 / (n : ℝ) = -(2 * (t ^ 2 / (n : ℝ))) by ring, Real.exp_neg]
      field_simp [ne_of_gt (Real.exp_pos _),
        ne_of_gt (Real.sqrt_pos.mpr (show (0 : ℝ) < (n : ℝ) by linarith))]
    rw [hrew]
    have h2s : 2 * Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      have : Real.sqrt (n : ℝ) ≤ (n : ℝ) / 2 := by
        rw [Real.sqrt_le_iff]; exact ⟨by linarith, by nlinarith⟩
      linarith
    calc 2 * Real.sqrt (n : ℝ) * Real.exp (2 * (t ^ 2 / (n : ℝ)))
        ≤ Real.exp E * Real.exp (2 * E) :=
          mul_le_mul (h2s.trans hn_le_expE) (Real.exp_le_exp.mpr (by linarith))
            (by positivity) (by positivity)
      _ = Real.exp (3 * E) := by rw [← Real.exp_add]; ring_nf
  -- Show `1 / n^6 ≤ p_min / 40` using `t² / n ≤ log₂ n` and `log 2 > 2 / 3`.
  have hpmin_adv : 1 / (n : ℝ) ^ 6 ≤ p_min / 40 := by
    have hlog2_gt : (2 : ℝ) / 3 < Real.log 2 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have he : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
      have hcube : Real.exp (2 / 3 : ℝ) ^ 3 = Real.exp 2 := by
        rw [← Real.exp_nat_mul]; norm_num
      have hexp2 : Real.exp 2 < 8 := by
        have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h2]
        nlinarith [Real.exp_pos 1]
      by_contra hge
      push Not at hge
      have h3 : (8 : ℝ) ≤ Real.exp (2 / 3 : ℝ) ^ 3 := by
        calc (8 : ℝ) = 2 ^ 3 := by norm_num
          _ ≤ Real.exp (2 / 3 : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hge 3
      linarith
    have ht2n_log : 2 * t ^ 2 / (n : ℝ) ≤ 3 * Real.log (n : ℝ) := by
      have htsq : t ^ 2 ≤ (n : ℝ) * Real.logb 2 (n : ℝ) := by
        calc t ^ 2 ≤ (Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ))) ^ 2 :=
              pow_le_pow_left₀ (by linarith) ht_le 2
          _ = (n : ℝ) * Real.logb 2 (n : ℝ) := Real.sq_sqrt (by positivity)
      have h1 : t ^ 2 / (n : ℝ) ≤ Real.logb 2 (n : ℝ) :=
        (div_le_iff₀ (by linarith)).mpr (by linarith)
      have h2 : 2 * Real.logb 2 (n : ℝ) ≤ 3 * Real.log (n : ℝ) := by
        rw [Real.logb]
        have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
        rw [show 2 * (Real.log (n : ℝ) / Real.log 2) =
            (2 * Real.log (n : ℝ)) / Real.log 2 by ring,
          div_le_iff₀ (by linarith)]
        nlinarith
      linarith [show 2 * t ^ 2 / (n : ℝ) = 2 * (t ^ 2 / (n : ℝ)) by ring]
    have hexp_ge : 1 / (n : ℝ) ^ 3 ≤ Real.exp (-2 * t ^ 2 / (n : ℝ)) := by
      rw [show -2 * t ^ 2 / (n : ℝ) = -(2 * t ^ 2 / (n : ℝ)) by ring, Real.exp_neg,
        inv_eq_one_div]
      refine one_div_le_one_div_of_le (Real.exp_pos _) ?_
      calc Real.exp (2 * t ^ 2 / (n : ℝ)) ≤ Real.exp (3 * Real.log (n : ℝ)) :=
            Real.exp_le_exp.mpr ht2n_log
        _ = (n : ℝ) ^ 3 := by
            rw [show (3 : ℝ) * Real.log (n : ℝ) = (3 : ℕ) * Real.log (n : ℝ) by norm_num,
              Real.exp_nat_mul, Real.exp_log (by linarith)]
    have h2s : 2 * Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      have : Real.sqrt (n : ℝ) ≤ (n : ℝ) / 2 := by
        rw [Real.sqrt_le_iff]; exact ⟨by linarith, by nlinarith⟩
      linarith
    have h1_2s : 1 / (n : ℝ) ≤ 1 / (2 * Real.sqrt (n : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) h2s
    have hp_ge_n4 : 1 / (n : ℝ) ^ 4 ≤ p_min := by
      dsimp only [p_min]
      calc 1 / (n : ℝ) ^ 4 = (1 / (n : ℝ)) * (1 / (n : ℝ) ^ 3) := by ring
        _ ≤ (1 / (2 * Real.sqrt (n : ℝ))) * Real.exp (-2 * t ^ 2 / (n : ℝ)) :=
            mul_le_mul h1_2s hexp_ge (by positivity) (by positivity)
    have h40_n2 : (40 : ℝ) * (n : ℝ) ^ 4 ≤ (n : ℝ) ^ 6 := by
      have h40 : (40 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      have hrew : (n : ℝ) ^ 6 = (n : ℝ) ^ 2 * (n : ℝ) ^ 4 := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_right h40 (by positivity)
    calc 1 / (n : ℝ) ^ 6 ≤ 1 / (40 * (n : ℝ) ^ 4) :=
          one_div_le_one_div_of_le (by positivity) h40_n2
      _ = (1 / (n : ℝ) ^ 4) / 40 := by ring
      _ ≤ p_min / 40 := div_le_div_of_nonneg_right hp_ge_n4 (by norm_num)
  -- Obtain parameters `m₁, m₂, M_scale, P_inv, S_max, w`.
  obtain ⟨m₁, m₂, M_scale, P_inv, S_max, w, hm1_pos, hm2_pos, hM_pos1, hP_pos1, hw_pos1,
      hS_def, hS_lt_2w, hM_ge, hP_inv_ge, hm1_ge, hm2_ge, hm1_le, hm2_le, hw_le⟩ :=
    learner_param_bounds hn hE_ge hp_pos hn_le_expE hnd_le_expE hn1d_le_exp2E h32d_le_expE hpinv_le
  have hnw : n < 2 ^ w := lt_of_le_of_lt (by omega) hS_lt_2w
  -- Obtain De Morgan circuit for Algorithm 2.
  obtain ⟨D, hD_comp, hD_size⟩ := exists_circuit_sliceWeakLearner (w := w) (M_scale := M_scale)
    (m₁ := m₁) (m₂ := m₂) (d := d) (L := L) (U := U) hn1 hnw hUn
  -- Complexity bounds `m₁ + m₂ ≤ B` and `D.size ≤ B`.
  let B : ℕ := ⌊Real.exp (50 * E)⌋₊
  have hM_le_B : m₁ + m₂ ≤ B := by
    refine Nat.le_floor ?_
    rw [Nat.cast_add]
    have h10_22 : Real.exp (10 * E) ≤ Real.exp (22 * E) :=
      Real.exp_le_exp.mpr (by linarith only [hE_ge])
    have h2 : (m₁ : ℝ) + (m₂ : ℝ) ≤ 2 * Real.exp (22 * E) := by
      have hadd := add_le_add hm1_le (hm2_le.trans h10_22)
      linarith only [hadd]
    have h3 : 2 * Real.exp (22 * E) ≤ Real.exp (50 * E) := by
      have h2e : (2 : ℝ) ≤ Real.exp (28 * E) := by
        linarith only [hE_ge, Real.add_one_le_exp (28 * E)]
      calc 2 * Real.exp (22 * E) ≤ Real.exp (28 * E) * Real.exp (22 * E) :=
            mul_le_mul_of_nonneg_right h2e (by positivity)
        _ = Real.exp (50 * E) := by rw [← Real.exp_add]; congr 1; ring
    exact h2.trans h3
  have hD_le_B : D.size ≤ B := by
    refine Nat.le_floor ?_
    exact (Nat.cast_le.mpr hD_size).trans
      (learner_gate_bound hn (by omega : d ≤ n) hw_pos1 hE_ge
        hn_le_expE hnd_le_expE hn1d_le_exp2E hm1_le hm2_le hw_le)
  -- No-overflow invariants.
  have hno_ovf := learner_no_overflow hn1 h4L h4U h8d hm1_pos hM_pos1 hP_pos1 hw_pos1
    hp_pos hp_le hP_inv_ge hS_def hS_lt_2w
  -- Witness `WeaklyLearns` via `sliceWeakLearner`.
  refine ⟨m₁ + m₂, sliceWeakLearner w M_scale m₁ m₂ n d L U, hM_le_B,
    ⟨D, fun samp x => by rw [sliceWeakLearner_eq]; exact congrFun (hD_comp _) 0, hD_le_B⟩, ?_⟩
  rw [learns_iff]
  intro f hf_conc
  obtain ⟨r₀, hr₀_le, hr₀_lo, hr₀_hi, hwt_gt⟩ := (isConcentrated_iff ..).mp hf_conc
  have hr₀_Icc : r₀ ∈ Finset.Icc L U := by
    rw [Finset.mem_Icc]
    exact ⟨Nat.ceil_le.mpr hr₀_lo, Nat.le_floor hr₀_hi⟩
  have hr₀_1 : n ≤ 4 * r₀ := h4L.trans (Nat.mul_le_mul_left 4 (Finset.mem_Icc.mp hr₀_Icc).1)
  have hr₀_2 : 4 * r₀ ≤ 3 * n := (Nat.mul_le_mul_left 4 (Finset.mem_Icc.mp hr₀_Icc).2).trans h4U
  -- Define first-block failure event `Bad₁` and conditional validation failure event `Bad₂ x₁`.
  let Bad₁ : Set (Fin m₁ → BitString n) := {x₁ |
    ∃ r ∈ Finset.Icc L U, ∃ p : Σ d' : Fin (d + 1), TopSet n d'.1,
      ((n.choose r : ℝ) / (2 : ℝ) ^ n) * ((1 : ℝ) / 32) ^ d /
        (128 * ((n + 1 : ℝ) ^ d) * ((n : ℝ) ^ d + 1)) <
      |(∑ j : Fin m₁, (if weight (x₁ j) = r then (1 : ℝ) else 0) *
          signVal (f (x₁ j)) * chiBasis p.2 (x₁ j)) / (m₁ : ℝ) -
        ((n.choose r : ℝ) / (2 : ℝ) ^ n) *
          sliceInner (sliceRestrict (fun u => signVal (f u)) r)
            (fun u : Slice n r => chiBasis p.2 u.1)|}
  let mkZ₁ : (Fin m₁ → BitString n) → BitString (m₁ * (n + 1)) := fun x₁ =>
    packSamples fun j => (x₁ j, f (x₁ j))
  let Bad₂ : (Fin m₁ → BitString n) → Set (Fin m₂ → BitString n) := fun x₁ => {x₂ |
    ∃ c ∈ sliceCandList L U,
      p_min / 80 ≤
        |(∑ k : Fin m₂,
            if candEval w M_scale m₁ n d c (mkZ₁ x₁) (x₂ k) ≠ f (x₂ k) then (1 : ℝ) else 0) /
            (m₂ : ℝ) -
          uniformError f (fun u => candEval w M_scale m₁ n d c (mkZ₁ x₁) u)|}
  have hp₁ : ((PMF.uniformOfFintype (Fin m₁ → BitString n)).toOuterMeasure Bad₁).toReal ≤ 1 / 100 :=
    sample_good_event_prob hn1 hUn hm1_pos hp_pos hp_le hm1_ge f
  have hp₂ : ∀ x₁,
      ((PMF.uniformOfFintype (Fin m₂ → BitString n)).toOuterMeasure (Bad₂ x₁)).toReal ≤ 1 / 20 :=
    fun x₁ => validation_good_event_prob hUn hm2_pos hp_pos hm2_ge f
      (fun c u => candEval w M_scale m₁ n d c (mkZ₁ x₁) u)
  have hbad_tot := split_sample_union_bound Bad₁ Bad₂ hp₁ hp₂
  -- Show that whenever `X ∉ Bad₁ ∪ Bad₂`, the selected hypothesis has error `≤ 1 / 2 - 1 / n^6`.
  let μ := (PMF.uniformOfFintype (Fin (m₁ + m₂) → BitString n)).toOuterMeasure
  have hsub : {X : Fin (m₁ + m₂) → BitString n |
      1 / 2 - 1 / (n : ℝ) ^ 6 <
        uniformError f (sliceWeakLearner w M_scale m₁ m₂ n d L U (examples f X))} ⊆
      {X | (fun j : Fin m₁ => X ⟨j.1, by omega⟩) ∈ Bad₁ ∨
           (fun k : Fin m₂ => X ⟨m₁ + k.1, by omega⟩) ∈
             Bad₂ (fun j : Fin m₁ => X ⟨j.1, by omega⟩)} := by
    intro X hX
    by_contra hgood
    simp only [Set.mem_ofPred_eq, not_or] at hgood
    rcases hgood with ⟨hgood1, hgood2⟩
    have hfin_err := sliceWeakLearner_good_sample_err hn1 hr₀_Icc hr₀_1 hr₀_2 h8d hm1_pos hw_pos1
      hM_ge (hp_le r₀ hr₀_Icc) hpmin_adv hno_ovf.1 f hwt_gt X
      (fun u =>
        let h := hno_ovf.2 r₀ hr₀_Icc (mkZ₁ (fun j => X ⟨j.1, by omega⟩)) u
        ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩)
      (fun d' B => by
        by_contra hlt
        push Not at hlt
        exact hgood1 ⟨r₀, hr₀_Icc, ⟨d', B⟩, hlt⟩)
      (fun c hc => by
        by_contra hge
        exact hgood2 ⟨c, hc, not_lt.mp hge⟩)
    exact absurd hX (not_lt.mpr hfin_err)
  have hprob : (μ {X | 1 / 2 - 1 / (n : ℝ) ^ 6 <
      uniformError f (sliceWeakLearner w M_scale m₁ m₂ n d L U (examples f X))}).toReal ≤
      1 / 10 :=
    (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) (μ.mono hsub)).trans
      (hbad_tot.trans (by norm_num))
  change (PMF.uniformOfFintype (Fin (m₁ + m₂) → BitString n)).toOuterMeasure
      {X | 1 / 2 - 1 / (n : ℝ) ^ 6 <
        uniformError f (sliceWeakLearner w M_scale m₁ m₂ n d L U (examples f X))} ≤
    ENNReal.ofReal (1 / 10)
  rw [← ENNReal.ofReal_toReal (PMF.toOuterMeasure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal hprob

/-! ### Theorem 1.4 (`thm:learner`, `paper.tex:180-182`) -/

/-- **Theorem 1.4** (`thm:learner`, `paper.tex:180-182`): for every `n ≥ 2` and `k ≥ 1`, the class
of `k`-monotone Boolean functions on `{0, 1}ⁿ` is weakly learnable with advantage `1 / n^6`,
failure probability at most `1 / 10`, and sample and De Morgan circuit complexity at most
`⌊exp(520 * k * √(n * log₂ n))⌋₊`. -/
theorem weakLearner_kMonotone {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    WeaklyLearns
      {f : BooleanFunction n | IsKMonotone k f}
      ⌊Real.exp (520 * (k : ℝ) * Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ)))⌋₊
      (1 / (n : ℝ) ^ 6) (1 / 10) := by
  have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hn_r
  have hlog_pos : 0 < Real.logb 2 (n : ℝ) := by linarith
  let L : ℝ := Real.logb 2 (n : ℝ)
  have hL_pos : 0 < L := hlog_pos
  let B_thm : ℕ := ⌊Real.exp (520 * (k : ℝ) * Real.sqrt ((n : ℝ) * L))⌋₊
  -- Helper: fallback via `lookupLearner` whenever `4 * n ≤ 520 * k * √(n * L)`.
  have hlookup_of : 4 * (n : ℝ) ≤ 520 * (k : ℝ) * Real.sqrt ((n : ℝ) * L) →
      WeaklyLearns {f : BooleanFunction n | IsKMonotone k f} B_thm (1 / (n : ℝ) ^ 6) (1 / 10) := by
    intro h4n_le
    obtain ⟨D, hD_comp, hD_size⟩ := exists_circuit_lookupLearner n
    have h4_exp : ((4 * 2 ^ n) * (6 * n + 4) + 1 : ℝ) ≤ Real.exp (4 * (n : ℝ)) := by
      have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h2n_le : (2 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
        calc (2 : ℝ) ^ n ≤ (Real.exp 1) ^ n := pow_le_pow_left₀ (by norm_num) h2_le_e n
          _ = Real.exp (n : ℝ) := by rw [← Real.exp_nat_mul]; simp
      have hlin : (4 : ℝ) * (6 * (n : ℝ) + 4) + 1 ≤ Real.exp (3 * (n : ℝ)) := by
        have h19_le_e3 : (19 : ℝ) ≤ Real.exp 3 := by
          have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have hpow : (Real.exp 1) ^ 3 = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
          have h3 : (19 : ℝ) ≤ (2.7 : ℝ) ^ 3 := by norm_num
          have hle : (2.7 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) he 3
          linarith
        have h19n_le : (19 : ℝ) ^ n ≤ Real.exp (3 * (n : ℝ)) := by
          calc (19 : ℝ) ^ n ≤ (Real.exp 3) ^ n := pow_le_pow_left₀ (by norm_num) h19_le_e3 n
            _ = Real.exp (3 * (n : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
        have hnat_lin : ∀ m : ℕ, 2 ≤ m → 4 * (6 * m + 4) + 1 ≤ 19 ^ m := by
          intro m hm
          induction m, hm using Nat.le_induction with
          | base => norm_num
          | succ m hm ih =>
            have h19m : 24 ≤ 19 ^ m :=
              (by norm_num : 24 ≤ 19 ^ 2).trans (Nat.pow_le_pow_right (by norm_num) hm)
            rw [pow_succ]
            omega
        have hlin_r : (4 : ℝ) * (6 * (n : ℝ) + 4) + 1 ≤ (19 : ℝ) ^ n := by
          exact_mod_cast hnat_lin n hn
        exact hlin_r.trans h19n_le
      have h2n_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      calc ((4 * 2 ^ n) * (6 * n + 4) + 1 : ℝ)
          ≤ (2 : ℝ) ^ n * ((4 : ℝ) * (6 * (n : ℝ) + 4) + 1) := by nlinarith
        _ ≤ Real.exp (n : ℝ) * Real.exp (3 * (n : ℝ)) :=
            mul_le_mul h2n_le hlin (by positivity) (by positivity)
        _ = Real.exp (4 * (n : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    have hbound_le : (4 * 2 ^ n) * (6 * n + 4) + 1 ≤ B_thm := by
      refine Nat.le_floor ?_
      have hcast : (((4 * 2 ^ n) * (6 * n + 4) + 1 : ℕ) : ℝ) ≤ Real.exp (4 * (n : ℝ)) := by
        push_cast; exact h4_exp
      exact hcast.trans (Real.exp_le_exp.mpr h4n_le)
    have hM_le : 4 * 2 ^ n ≤ B_thm := by
      have : 4 * 2 ^ n ≤ (4 * 2 ^ n) * (6 * n + 4) + 1 := by
        have h1 : 1 ≤ 6 * n + 4 := by omega
        calc 4 * 2 ^ n = (4 * 2 ^ n) * 1 := (mul_one _).symm
          _ ≤ (4 * 2 ^ n) * (6 * n + 4) := Nat.mul_le_mul_left _ h1
          _ ≤ (4 * 2 ^ n) * (6 * n + 4) + 1 := Nat.le_succ _
      exact this.trans hbound_le
    refine ⟨4 * 2 ^ n, lookupLearner n, hM_le,
      ⟨D, fun samp x => by rw [lookupLearner_eq]; exact congrFun (hD_comp _) 0,
        hD_size.trans hbound_le⟩,
      lookupLearner_learns hn _⟩
  by_cases hregime : 1024 ≤ n ∧ 4 * (k : ℝ) * Real.sqrt ((n : ℝ) / L) ≤ (n : ℝ) / (32 * L)
  · -- Main regime: apply Proposition 5.1 (`weakLearner_concentrated`) via Lemma 3.2.
    rcases hregime with ⟨hn1024, hkd⟩
    have hn1024_r : (1024 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1024
    have hL10 : (10 : ℝ) ≤ L := logb_two_ge_ten hn1024
    let t : ℝ := Real.sqrt ((n : ℝ) * L)
    let d_real : ℝ := 4 * (k : ℝ) * Real.sqrt ((n : ℝ) / L)
    let d : ℕ := ⌊d_real⌋₊
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
    have ht_sq : t ^ 2 = (n : ℝ) * L := Real.sq_sqrt (by positivity)
    have ht1 : 1 < t := by
      rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
      exact Real.sqrt_lt_sqrt (by norm_num) (by nlinarith)
    have hL_le_n16 : L ≤ (n : ℝ) / 16 := logb_two_le_div_sixteen hn1024
    have ht_half : t ≤ (n : ℝ) / 2 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by linarith, by nlinarith⟩
    have hd_nn : 0 ≤ d_real := by positivity
    have hde : 2 * (k : ℝ) * (n : ℝ) / t ≤ d_real * (1 / 2) := by
      have hprod : Real.sqrt ((n : ℝ) / L) * t = (n : ℝ) := by
        dsimp only [t]
        rw [← Real.sqrt_mul (by positivity),
          show (n : ℝ) / L * ((n : ℝ) * L) = (n : ℝ) ^ 2 by field_simp [ne_of_gt hL_pos],
          Real.sqrt_sq (le_of_lt hn_pos)]
      rw [div_le_iff₀ ht_pos]
      dsimp only [d_real]
      rw [show 4 * (k : ℝ) * Real.sqrt ((n : ℝ) / L) * (1 / 2) * t =
          2 * (k : ℝ) * (Real.sqrt ((n : ℝ) / L) * t) by ring, hprod]
    have hd_L : (d : ℝ) * L ≤ (n : ℝ) / 32 := by
      have h1 : (d : ℝ) * L ≤ d_real * L :=
        mul_le_mul_of_nonneg_right (Nat.floor_le hd_nn) (le_of_lt hL_pos)
      have h2 : d_real * L ≤ (n : ℝ) / 32 := by
        have hmul := mul_le_mul_of_nonneg_right hkd (le_of_lt hL_pos)
        have hrew : (n : ℝ) / (32 * L) * L = (n : ℝ) / 32 := by field_simp [ne_of_gt hL_pos]
        linarith
      exact h1.trans h2
    obtain ⟨M, A, hM_le, hA_circ, hA_learns⟩ :=
      weakLearner_concentrated hn1024 ht1 le_rfl hd_L
    have hB_le : ⌊Real.exp (50 * (((d : ℝ) + 1) * L + t ^ 2 / (n : ℝ)))⌋₊ ≤ B_thm := by
      refine Nat.floor_mono (Real.exp_le_exp.mpr ?_)
      have ht2n : t ^ 2 / (n : ℝ) = L := by rw [ht_sq]; field_simp [ne_of_gt hn_pos]
      have hd_real_L : d_real * L = 4 * (k : ℝ) * t := by
        dsimp only [d_real, t]
        have hsq : Real.sqrt ((n : ℝ) / L) * L = Real.sqrt ((n : ℝ) * L) := by
          calc Real.sqrt ((n : ℝ) / L) * L
              = Real.sqrt ((n : ℝ) / L) * Real.sqrt (L ^ 2) := by
                rw [Real.sqrt_sq (le_of_lt hL_pos)]
            _ = Real.sqrt ((n : ℝ) / L * L ^ 2) := (Real.sqrt_mul (by positivity) _).symm
            _ = Real.sqrt ((n : ℝ) * L) := by congr 1; field_simp [ne_of_gt hL_pos]
        rw [show 4 * (k : ℝ) * Real.sqrt ((n : ℝ) / L) * L =
            4 * (k : ℝ) * (Real.sqrt ((n : ℝ) / L) * L) by ring, hsq]
      have hd_le_4kt : (d : ℝ) * L ≤ 4 * (k : ℝ) * t :=
        (mul_le_mul_of_nonneg_right (Nat.floor_le hd_nn) (le_of_lt hL_pos)).trans
          (le_of_eq hd_real_L)
      have hL_le_t : L ≤ t := by
        calc L = Real.sqrt (L ^ 2) := (Real.sqrt_sq (le_of_lt hL_pos)).symm
          _ ≤ Real.sqrt ((n : ℝ) * L) := Real.sqrt_le_sqrt (by nlinarith)
      have hL_le_kt : L ≤ (k : ℝ) * t := hL_le_t.trans (by nlinarith)
      rw [ht2n]
      linarith
    have hC_sub : {f : BooleanFunction n | IsKMonotone k f} ⊆
        {f : BooleanFunction n | IsConcentrated t d (1 / 2) (fun x => signVal (f x))} := by
      intro f hf
      exact kMonotone_isConcentrated hf.toSign ht1 (by linarith) hd_nn (by norm_num) hde
    refine ⟨M, A, hM_le.trans hB_le, ?_, hA_learns.mono hC_sub le_rfl le_rfl⟩
    obtain ⟨D, hD_eval, hD_size⟩ := hA_circ
    exact ⟨D, hD_eval, hD_size.trans hB_le⟩
  · -- Small-`n` or high-`k` regime: apply `lookupLearner` via `hlookup_of`.
    apply hlookup_of
    by_cases hn_lt : n < 1024
    · have hn_lt_r : (n : ℝ) ≤ 1024 := by exact_mod_cast (le_of_lt hn_lt)
      have hsqrt_le : Real.sqrt (n : ℝ) ≤ 32 := by
        rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by linarith⟩
      have hsqrt_n_le : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n : ℝ) * L) :=
        Real.sqrt_le_sqrt (by nlinarith)
      have hn_eq : (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
        (Real.mul_self_sqrt (le_of_lt hn_pos)).symm
      have h1 : 4 * (n : ℝ) ≤ 128 * Real.sqrt (n : ℝ) := by
        have := mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg (n : ℝ))
        linarith
      have h2 : 128 * Real.sqrt (n : ℝ) ≤ 520 * (k : ℝ) * Real.sqrt ((n : ℝ) * L) := by
        have : 128 * Real.sqrt ((n : ℝ) * L) ≤ 520 * (k : ℝ) * Real.sqrt ((n : ℝ) * L) := by
          nlinarith [Real.sqrt_nonneg ((n : ℝ) * L)]
        linarith
      exact h1.trans h2
    · have hn_ge : 1024 ≤ n := not_lt.mp hn_lt
      have hgt : (n : ℝ) / (32 * L) < 4 * (k : ℝ) * Real.sqrt ((n : ℝ) / L) := by
        by_contra hle
        exact hregime ⟨hn_ge, not_lt.mp hle⟩
      have hmul := mul_lt_mul_of_pos_right hgt (show 0 < 32 * L by positivity)
      have hrew1 : (n : ℝ) / (32 * L) * (32 * L) = (n : ℝ) := by field_simp [ne_of_gt hL_pos]
      have hsq : Real.sqrt ((n : ℝ) / L) * L = Real.sqrt ((n : ℝ) * L) := by
        calc Real.sqrt ((n : ℝ) / L) * L
            = Real.sqrt ((n : ℝ) / L) * Real.sqrt (L ^ 2) := by
              rw [Real.sqrt_sq (le_of_lt hL_pos)]
          _ = Real.sqrt ((n : ℝ) / L * L ^ 2) := (Real.sqrt_mul (by positivity) _).symm
          _ = Real.sqrt ((n : ℝ) * L) := by congr 1; field_simp [ne_of_gt hL_pos]
      have hrew2 : 4 * (k : ℝ) * Real.sqrt ((n : ℝ) / L) * (32 * L) =
          128 * (k : ℝ) * Real.sqrt ((n : ℝ) * L) := by
        calc _ = 128 * (k : ℝ) * (Real.sqrt ((n : ℝ) / L) * L) := by ring
          _ = 128 * (k : ℝ) * Real.sqrt ((n : ℝ) * L) := by rw [hsq]
      rw [hrew1, hrew2] at hmul
      linarith [Real.sqrt_nonneg ((n : ℝ) * L)]

/-! ### Section 6 Open Conjectures (`paper.tex:579-585`) -/

/-- **Conjecture 6.1** (`conj:fourier_spectrum`, `paper.tex:579-581`): for every `k ≥ 1`, there
exist constants `c > 0` and `d : ℕ` (depending on `k`) such that every `k`-monotone Boolean
function `f : {0, 1}ⁿ → {0, 1}` (`n ≥ 1`) has a Fourier coefficient `|f̂(S)| ≥ c / n^d` at degree
`|S| ≤ k`. -/
def FourierSpectrumConjecture : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ (c : ℝ) (d : ℕ), 0 < c ∧
    ∀ {n : ℕ}, 1 ≤ n → ∀ f : BooleanFunction n, IsKMonotone k f →
      ∃ S : Finset (Fin n), S.card ≤ k ∧
        c / (n : ℝ) ^ d ≤ |fourierCoeff (fun x => signVal (f x)) S|

/-- **Conjecture 6.2** (`conj:fourier_spectrum2`, `paper.tex:583-585`): there exists a degree bound
`d : ℕ → ℕ` with `d(n) / √n → 0` as `n → ∞` such that every `2`-monotone Boolean function
`f : {0, 1}ⁿ → {0, 1}` has a nonzero Fourier coefficient `|f̂(S)| > 0` at degree `|S| ≤ d(n)`. -/
def TwoMonotoneFourierConjecture : Prop :=
  ∃ d : ℕ → ℕ,
    Tendsto (fun n : ℕ => (d n : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) ∧
    ∀ {n : ℕ} (f : BooleanFunction n), IsKMonotone 2 f →
      ∃ S : Finset (Fin n), S.card ≤ d n ∧
        0 < |fourierCoeff (fun x => signVal (f x)) S|

/-- Conjecture 6.1 implies Conjecture 6.2 (`paper.tex:582`). -/
theorem fourierSpectrumConjecture_implies_twoMonotone :
    FourierSpectrumConjecture → TwoMonotoneFourierConjecture := by
  intro hconj
  obtain ⟨c, deg, hc_pos, h2⟩ := hconj 2 (by omega)
  refine ⟨fun _ => 2, ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨⌈(2 / ε) ^ 2⌉₊ + 1, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    change (2 : ℝ) / Real.sqrt (n : ℝ) < ε
    have hn_gt : (2 / ε) ^ 2 < (n : ℝ) := by
      have h1 : (⌈(2 / ε) ^ 2⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
      have h2 := Nat.le_ceil ((2 / ε) ^ 2)
      linarith
    have hsqrt_gt : 2 / ε < Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 / ε)]
      exact Real.sqrt_lt_sqrt (by positivity) hn_gt
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) :=
      Real.sqrt_pos.mpr (lt_of_le_of_lt (sq_nonneg _) hn_gt)
    rw [div_lt_iff₀ hsqrt_pos]
    have := (div_lt_iff₀ hε).mp hsqrt_gt
    linarith
  · intro n f hf
    by_cases hn0 : n = 0
    · subst hn0
      refine ⟨∅, by simp, ?_⟩
      rw [fourierCoeff_empty]
      have huniv : (Finset.univ : Finset (BitString 0)) = {default} := by
        ext x
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        funext i
        exact i.elim0
      rw [huniv, Finset.expect_singleton, abs_signVal]
      norm_num
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      obtain ⟨S, hScard, hcoeff⟩ := h2 hn1 f hf
      exact ⟨S, hScard, lt_of_lt_of_le (by positivity) hcoeff⟩

/-! ### Non-degenerate joint non-vacuity witnesses for Proposition 5.1 and Theorem 1.4 -/

/-- Non-degenerate joint non-vacuity witness for Theorem 1.4 and Proposition 5.1 in the main
slice-concentration regime (`n = 65536`, `k = 2`). -/
theorem witness_weakLearner_twoMonotone_large :
    let n := 65536
    let f : BooleanFunction n := fun x => xor (x ⟨0, by omega⟩) (x ⟨1, by omega⟩)
    IsKMonotone 2 f ∧
    WeaklyLearns
      {g : BooleanFunction n | IsKMonotone 2 g}
      ⌊Real.exp (520 * (2 : ℝ) * Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ)))⌋₊
      (1 / (n : ℝ) ^ 6) (1 / 10) := by
  intro n f
  refine ⟨?_, weakLearner_kMonotone (n := n) (k := 2) (by omega) (by omega)⟩
  rw [isKMonotone_iff]
  refine ⟨fun i x => if i.1 = 0 then x ⟨0, by omega⟩ else x ⟨1, by omega⟩, fun i => ?_, fun x => ?_⟩
  · fin_cases i
    · exact fun a b hab => hab ⟨0, by omega⟩
    · exact fun a b hab => hab ⟨1, by omega⟩
  · have hsign_inj : ∀ a b : Bool, (signVal a : ℝ) = (signVal b : ℝ) → a = b := by
      intro a b h
      cases a <;> cases b
      · rfl
      · norm_num [signVal_false, signVal_true] at h
      · norm_num [signVal_false, signVal_true] at h
      · rfl
    apply hsign_inj
    rw [signVal_boolParity, Fin.prod_univ_two]
    simp only [f, Fin.zero_eta, Fin.val_zero, ↓reduceIte, Fin.mk_one, Fin.val_one, one_ne_zero]
    cases x ⟨0, by omega⟩ <;> cases x ⟨1, by omega⟩ <;> simp

/-- Non-degenerate joint non-vacuity witness for Theorem 1.4 in the small-`n` regime
(`n = 4`, `k = 2`). -/
theorem witness_weakLearner_twoMonotone_small :
    let n := 4
    let f : BooleanFunction n := fun x => xor (x ⟨0, by omega⟩) (x ⟨1, by omega⟩)
    IsKMonotone 2 f ∧
    WeaklyLearns
      {g : BooleanFunction n | IsKMonotone 2 g}
      ⌊Real.exp (520 * (2 : ℝ) * Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ)))⌋₊
      (1 / (n : ℝ) ^ 6) (1 / 10) := by
  intro n f
  refine ⟨?_, weakLearner_kMonotone (n := n) (k := 2) (by omega) (by omega)⟩
  rw [isKMonotone_iff]
  refine ⟨fun i x => if i.1 = 0 then x ⟨0, by omega⟩ else x ⟨1, by omega⟩, fun i => ?_, fun x => ?_⟩
  · fin_cases i
    · exact fun a b hab => hab ⟨0, by omega⟩
    · exact fun a b hab => hab ⟨1, by omega⟩
  · have hsign_inj : ∀ a b : Bool, (signVal a : ℝ) = (signVal b : ℝ) → a = b := by
      intro a b h
      cases a <;> cases b
      · rfl
      · norm_num [signVal_false, signVal_true] at h
      · norm_num [signVal_false, signVal_true] at h
      · rfl
    apply hsign_inj
    rw [signVal_boolParity, Fin.prod_univ_two]
    simp only [f, Fin.zero_eta, Fin.val_zero, ↓reduceIte, Fin.mk_one, Fin.val_one, one_ne_zero]
    cases x ⟨0, by omega⟩ <;> cases x ⟨1, by omega⟩ <;> simp

end Papers.arxiv_2203_12246
