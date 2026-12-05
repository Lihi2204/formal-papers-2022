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
public import Cslib.MachineLearning.PACLearning.Defs
public import CslibFrontier.MachineLearning.UniformLearning.Basic
public import Papers.arxiv_2203_12246.CircuitArith
public import Papers.arxiv_2203_12246.SliceRounding

import Cslib.Probability.PMF
import CslibFrontier.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.UniformBridge
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Empirical Lookup Learner (Small-`n` / High-`k` Regime)

This module provides the exact empirical lookup learner on `4 * 2^n` uniform labeled examples,
its explicit De Morgan circuit gate bound `(4 * 2^n) * (6 * n + 4) + 1`, and its uniform learning
guarantee for every `n ≥ 2` and every concept class `C`. It handles the small-`n` and high-`k`
regimes of Theorem 1.4 (`thm:learner`) in `arXiv:2203.12246`.

## Main definitions

* `Papers.arxiv_2203_12246.lookupLearnerFn`, `lookupLearner`: exact empirical lookup learner.

## Main results

* `Papers.arxiv_2203_12246.exists_circuit_lookupLearner`: De Morgan circuit gate bound.
* `Papers.arxiv_2203_12246.lookupLearner_learns`: learning guarantee with error
  `1 / 2 - 1 / n^6` and failure probability at most `1 / 10` for all `n ≥ 2`.
-/

public section

namespace Papers.arxiv_2203_12246

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.MachineLearning.UniformLearning Cslib.MachineLearning.PACLearning
open Cslib.Probability Finset Real
open scoped BigOperators

/-- Boolean-function form of the empirical lookup learner on `4 * 2^n` labeled examples and a
query point: outputs `true` iff `(x, true)` appears in the sample. -/
def lookupLearnerFn (n : ℕ) (z : BitString ((4 * 2 ^ n) * (n + 1) + n)) : Bool :=
  decide (∃ j : Fin (4 * 2 ^ n),
    (∀ i : Fin n, unpackSampleX (unpackAllSamplesBits z) j i = unpackQuery z i) ∧
    unpackSampleY (unpackAllSamplesBits z) j = true)

/-- The empirical lookup learner packaged as a `Cslib.PACLearning.Learner`. -/
def lookupLearner (n : ℕ) : Learner (BitString n) Bool (4 * 2 ^ n) :=
  fun S x => lookupLearnerFn n (packSamplesAndQuery S x)

/-- Defining equation of `lookupLearner`. -/
theorem lookupLearner_eq (n : ℕ) (S : LabeledSample (BitString n) Bool (4 * 2 ^ n))
    (x : BitString n) :
    lookupLearner n S x = lookupLearnerFn n (packSamplesAndQuery S x) := by rfl

/-- Evaluation characterization of `lookupLearner`. -/
theorem lookupLearner_apply (n : ℕ) (S : LabeledSample (BitString n) Bool (4 * 2 ^ n))
    (x : BitString n) :
    lookupLearner n S x = decide (∃ j : Fin (4 * 2 ^ n), (S j).1 = x ∧ (S j).2 = true) := by
  unfold lookupLearner lookupLearnerFn
  rw [unpackAllSamplesBits_packSamplesAndQuery, unpackQuery_packSamplesAndQuery]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  refine exists_congr fun j => ?_
  rw [unpackSampleY_packSamples]
  refine and_congr_left fun _ => ?_
  constructor
  · intro h
    funext i
    simpa [unpackSampleX_packSamples] using h i
  · intro h i
    rw [unpackSampleX_packSamples, h]

/-- Explicit De Morgan circuit gate bound `(4 * 2^n) * (6 * n + 4) + 1` for `lookupLearnerFn`. -/
theorem exists_circuit_lookupLearner (n : ℕ) :
    let M := 4 * 2 ^ n
    let N := M * (n + 1) + n
    ∃ D : Circuit Boolean.signature N 1,
      D.Computes interpretation (single (lookupLearnerFn n)) ∧
      D.size ≤ (4 * 2 ^ n) * (6 * n + 4) + 1 := by
  intro M N
  have hx_in : ∀ (j : Fin M) (i : Fin n),
      (fun z : BitString N => unpackSampleX (unpackAllSamplesBits z) j i) ∈ inputs N := by
    intro j i
    have hlt : j.1 * (n + 1) + i.1 < N := by
      have h1 := (sampleXIdx j i).2
      rw [sampleXIdx_val] at h1
      omega
    refine ⟨⟨j.1 * (n + 1) + i.1, hlt⟩, funext fun z => ?_⟩
    rw [unpackSampleX_apply, unpackAllSamplesBits_apply]
    change z ⟨j.1 * (n + 1) + i.1, hlt⟩ = z ⟨(sampleXIdx j i).1, _⟩
    congr 1
    exact Fin.ext (sampleXIdx_val j i).symm
  have hy_in : ∀ (j : Fin M),
      (fun z : BitString N => unpackSampleY (unpackAllSamplesBits z) j) ∈ inputs N := by
    intro j
    have hlt : j.1 * (n + 1) + n < N := by
      have h1 := (sampleYIdx (n := n) j).2
      rw [sampleYIdx_val n] at h1
      omega
    refine ⟨⟨j.1 * (n + 1) + n, hlt⟩, funext fun z => ?_⟩
    rw [unpackSampleY_apply, unpackAllSamplesBits_apply]
    change z ⟨j.1 * (n + 1) + n, hlt⟩ = z ⟨(sampleYIdx (n := n) j).1, _⟩
    congr 1
    exact Fin.ext (sampleYIdx_val n j).symm
  have hq_in : ∀ (i : Fin n),
      (fun z : BitString N => unpackQuery (M := M) z i) ∈ inputs N := by
    intro i
    exact ⟨⟨M * (n + 1) + i.1, by omega⟩, funext fun z => (unpackQuery_apply z i).symm⟩
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin M)),
      Synthesis interpretation (inputs N)
        {(fun z : BitString N =>
          decide ((∀ i : Fin n, unpackSampleX (unpackAllSamplesBits z) j i = unpackQuery z i) ∧
            unpackSampleY (unpackAllSamplesBits z) j = true))}
        (6 * n + 3) := by
    intro j _
    have heq_all := Synthesis.forall_mem (s := inputs N) (Finset.univ : Finset (Fin n))
      (fun i z => !(unpackSampleX (unpackAllSamplesBits z) j i ^^ unpackQuery z i))
      (fun _ => 5)
      (fun i _ => ((Synthesis.of_mem (hx_in j i)).xor (Synthesis.of_mem (hq_in i))).not)
    have hbit_eq : Synthesis interpretation (inputs N)
        {(fun z : BitString N =>
          decide (∀ i : Fin n, unpackSampleX (unpackAllSamplesBits z) j i = unpackQuery z i))}
        (6 * n + 1) := by
      refine (Synthesis.congr_iff heq_all fun z => ?_).mono Set.Subset.rfl Set.Subset.rfl ?_
      · simp only [Finset.mem_univ, forall_true_left, decide_eq_true_eq]
        refine forall_congr' fun i => ?_
        cases unpackSampleX (unpackAllSamplesBits z) j i <;> cases unpackQuery z i <;> simp
      · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        omega
    have hand := hbit_eq.and (Synthesis.of_mem (hy_in j))
    refine (Synthesis.congr_iff hand fun z => ?_).mono Set.Subset.rfl Set.Subset.rfl (by omega)
    simp only [Bool.and_eq_true, decide_eq_true_eq]
  have hor := Synthesis.exists_mem (s := inputs N) (Finset.univ : Finset (Fin M))
    (fun j z => decide
      ((∀ i : Fin n, unpackSampleX (unpackAllSamplesBits z) j i = unpackQuery z i) ∧
        unpackSampleY (unpackAllSamplesBits z) j = true))
    (fun _ => 6 * n + 3) hterm
  have hfin : Synthesis interpretation (inputs N) {lookupLearnerFn n}
      ((4 * 2 ^ n) * (6 * n + 4) + 1) := by
    refine (Synthesis.congr_iff hor fun z => ?_).mono Set.Subset.rfl Set.Subset.rfl ?_
    · simp only [lookupLearnerFn, Finset.mem_univ, true_and, decide_eq_true_eq]
      rfl
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, M]
      have h6 : 6 * n + 3 + 1 = 6 * n + 4 := by omega
      rw [h6]
  obtain ⟨D, hD_comp, hD_size⟩ := hfin.exists_circuit
  exact ⟨D, hD_comp, hD_size⟩

/-- For every `n ≥ 2` and every concept class `C`, `lookupLearner n` achieves uniform error at
most `1 / 2 - 1 / n^6` with failure probability at most `1 / 10`. -/
theorem lookupLearner_learns {n : ℕ} (hn : 2 ≤ n) (C : ConceptClass (BitString n) Bool) :
    Learns (lookupLearner n) C (1 / 2 - 1 / (n : ℝ) ^ 6) (1 / 10) := by
  rw [learns_iff]
  intro f _
  let M : ℕ := 4 * 2 ^ n
  let μ := (PMF.uniformOfFintype (Fin M → BitString n)).toOuterMeasure
  have h14_le : (1 / 4 : ℝ) ≤ 1 / 2 - 1 / (n : ℝ) ^ 6 := by
    have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h6 : (64 : ℝ) ≤ (n : ℝ) ^ 6 := by
      calc (64 : ℝ) = 2 ^ 6 := by norm_num
        _ ≤ (n : ℝ) ^ 6 := pow_le_pow_left₀ (by norm_num) hn_r 6
    have hdiv : 1 / (n : ℝ) ^ 6 ≤ 1 / 64 := one_div_le_one_div_of_le (by norm_num) h6
    linarith
  have hsub : {X : Fin M → BitString n |
      1 / 2 - 1 / (n : ℝ) ^ 6 < uniformError f (lookupLearner n (examples f X))} ⊆
      {X : Fin M → BitString n |
        1 / 4 < uniformError f (lookupLearner n (examples f X))} :=
    fun _ hX => lt_of_le_of_lt h14_le hX
  refine (μ.mono hsub).trans ?_
  -- Bound `uniformError` by the fraction of points `x : BitString n` missed by `X`.
  have herr_le : ∀ X : Fin M → BitString n,
      uniformError f (lookupLearner n (examples f X)) ≤
        ((Finset.univ.filter fun x : BitString n => ∀ j : Fin M, X j ≠ x).card : ℝ) /
          (2 : ℝ) ^ n := by
    intro X
    unfold uniformError
    rw [show Fintype.card (Fin n) = n from Fintype.card_fin n]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast (Finset.card_le_card (show
        (Finset.univ.filter fun x : BitString n => lookupLearner n (examples f X) x ≠ f x) ⊆
          (Finset.univ.filter fun x : BitString n => ∀ j : Fin M, X j ≠ x) by
      intro x hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => ?_⟩
      have hne := (Finset.mem_filter.mp hx).2
      rw [lookupLearner_apply] at hne
      have heq : decide (∃ j' : Fin M, (examples f X j').1 = x ∧ (examples f X j').2 = true) =
          f x := by
        apply Bool.eq_iff_iff.mpr
        rw [decide_eq_true_eq]
        simp only [examples_apply]
        constructor
        · rintro ⟨j', hj', hfj'⟩
          rwa [← hj']
        · intro hfx
          exact ⟨j, hj, by rwa [hj]⟩
      exact hne heq))
  -- Exact sum of missed-point counts over all `X : Fin M → BitString n`.
  have hsum_miss : ∑ X : Fin M → BitString n,
        ((Finset.univ.filter fun x : BitString n => ∀ j : Fin M, X j ≠ x).card : ℝ) =
      (2 : ℝ) ^ n * ((2 ^ n - 1 : ℕ) : ℝ) ^ M := by
    have hnat : ∑ X : Fin M → BitString n,
          (Finset.univ.filter fun x : BitString n => ∀ j : Fin M, X j ≠ x).card =
        2 ^ n * (2 ^ n - 1) ^ M := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      have hinner : ∀ x : BitString n,
          ∑ X : Fin M → BitString n, (if ∀ j : Fin M, X j ≠ x then 1 else 0) =
            (2 ^ n - 1) ^ M := by
        intro x
        rw [← Finset.card_filter]
        have hbij : (Finset.univ.filter fun X : Fin M → BitString n => ∀ j : Fin M, X j ≠ x).card =
            Fintype.card (Fin M → {y : BitString n // y ≠ x}) := by
          refine Finset.card_bij
            (fun X hX => fun j => ⟨X j, (Finset.mem_filter.mp hX).2 j⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun X₁ _ X₂ _ hEq => funext fun j => congrArg Subtype.val (congrFun hEq j))
            (fun Y _ => ⟨fun j => (Y j).1,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => (Y j).2⟩, by
              funext j; rfl⟩)
        have hcard_bs : Fintype.card (BitString n) = 2 ^ n := by rw [Fintype.card_pi]; simp
        rw [hbij, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl,
          Fintype.card_subtype_eq, hcard_bs]
      simp_rw [hinner]
      have hcard_bs : Fintype.card (BitString n) = 2 ^ n := by rw [Fintype.card_pi]; simp
      rw [Finset.sum_const, Finset.card_univ, hcard_bs, smul_eq_mul]
    exact_mod_cast hnat
  -- Markov's inequality on `Bad := {X | 1 / 4 < uniformError ...}`.
  let Bad := Finset.univ.filter fun X : Fin M → BitString n =>
    1 / 4 < uniformError f (lookupLearner n (examples f X))
  have hmarkov : (1 / 4 : ℝ) * (Bad.card : ℝ) ≤
      ∑ X : Fin M → BitString n, uniformError f (lookupLearner n (examples f X)) := by
    calc (1 / 4 : ℝ) * (Bad.card : ℝ)
        = ∑ _X ∈ Bad, (1 / 4 : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ X ∈ Bad, uniformError f (lookupLearner n (examples f X)) :=
          Finset.sum_le_sum fun X hX => le_of_lt (Finset.mem_filter.mp hX).2
      _ ≤ ∑ X : Fin M → BitString n, uniformError f (lookupLearner n (examples f X)) :=
          Finset.sum_le_univ_sum_of_nonneg fun X => uniformError_nonneg _ _
  have hsum_err : ∑ X : Fin M → BitString n, uniformError f (lookupLearner n (examples f X)) ≤
      ((2 ^ n - 1 : ℕ) : ℝ) ^ M := by
    calc _ ≤ ∑ X : Fin M → BitString n,
            ((Finset.univ.filter fun x : BitString n => ∀ j : Fin M, X j ≠ x).card : ℝ) /
              (2 : ℝ) ^ n := Finset.sum_le_sum fun X _ => herr_le X
      _ = (∑ X : Fin M → BitString n,
            ((Finset.univ.filter fun x : BitString n => ∀ j : Fin M, X j ≠ x).card : ℝ)) /
              (2 : ℝ) ^ n := (Finset.sum_div _ _ _).symm
      _ = ((2 ^ n - 1 : ℕ) : ℝ) ^ M := by
          rw [hsum_miss]
          field_simp
  have hcard_tot : (Fintype.card (Fin M → BitString n) : ℝ) = ((2 : ℝ) ^ n) ^ M := by
    have hcard_bs : Fintype.card (BitString n) = 2 ^ n := by rw [Fintype.card_pi]; simp
    rw [Fintype.card_fun, Fintype.card_fin, hcard_bs]
    push_cast
    rfl
  have hratio : (((2 ^ n - 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) ^ M ≤ 1 / 50 := by
    have h1 : ((2 ^ n - 1 : ℕ) : ℝ) / (2 : ℝ) ^ n = 1 - 1 / (2 : ℝ) ^ n := by
      have hge1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
      rw [Nat.cast_sub hge1]
      push_cast
      field_simp
    rw [h1]
    have hsub_nn : 0 ≤ 1 - 1 / (2 : ℝ) ^ n := by
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      have : 1 / (2 : ℝ) ^ n ≤ 1 := div_le_one_of_le₀ hge1 (by positivity)
      linarith
    have hexp := Real.add_one_le_exp (-1 / (2 : ℝ) ^ n)
    have hstep : (1 - 1 / (2 : ℝ) ^ n) ^ M ≤ (Real.exp (-1 / (2 : ℝ) ^ n)) ^ M := by
      refine pow_le_pow_left₀ hsub_nn ?_ M
      have hrew : 1 - 1 / (2 : ℝ) ^ n = -1 / (2 : ℝ) ^ n + 1 := by ring
      rw [hrew]
      exact hexp
    have hM_exp : (Real.exp (-1 / (2 : ℝ) ^ n)) ^ M = Real.exp (-4) := by
      rw [← Real.exp_nat_mul]
      congr 1
      dsimp only [M]
      push_cast
      field_simp
    refine hstep.trans ?_
    rw [hM_exp, Real.exp_neg]
    have he1 : (2.71 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he4 : (50 : ℝ) ≤ Real.exp 4 := by
      have hpow : (Real.exp 1) ^ 4 = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
      have hnum : (50 : ℝ) ≤ (2.71 : ℝ) ^ 4 := by norm_num
      have hle4 : (2.71 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) he1 4
      linarith
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) he4
  have hprob_real : (μ {X | 1 / 4 < uniformError f (lookupLearner n (examples f X))}).toReal ≤
      1 / 10 := by
    have hcard := PMF.card_filter_univ_eq_card_mul_toOuterMeasure_uniformOfFintype
      (α := Fin M → BitString n)
      (fun X => 1 / 4 < uniformError f (lookupLearner n (examples f X)))
    have htot_pos : (0 : ℝ) < ((2 : ℝ) ^ n) ^ M := by positivity
    have hbad_le : (Bad.card : ℝ) ≤ 4 * ((2 ^ n - 1 : ℕ) : ℝ) ^ M := by linarith
    have hEq : (Bad.card : ℝ) = ((2 : ℝ) ^ n) ^ M *
        (μ {X | 1 / 4 < uniformError f (lookupLearner n (examples f X))}).toReal := by
      simpa [Bad, μ, hcard_tot] using hcard
    have hdiv : (μ {X | 1 / 4 < uniformError f (lookupLearner n (examples f X))}).toReal ≤
        4 * (((2 ^ n - 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) ^ M := by
      rw [div_pow]
      have hle_mul : (μ {X | 1 / 4 < uniformError f (lookupLearner n (examples f X))}).toReal *
          ((2 : ℝ) ^ n) ^ M ≤ 4 * ((2 ^ n - 1 : ℕ) : ℝ) ^ M := by linarith
      have := (le_div_iff₀ htot_pos).mpr hle_mul
      linarith [show 4 * ((2 ^ n - 1 : ℕ) : ℝ) ^ M / ((2 : ℝ) ^ n) ^ M =
        4 * (((2 ^ n - 1 : ℕ) : ℝ) ^ M / ((2 : ℝ) ^ n) ^ M) by ring]
    linarith
  change (PMF.uniformOfFintype (Fin M → BitString n)).toOuterMeasure
      {X | 1 / 4 < uniformError f (lookupLearner n (examples f X))} ≤ ENNReal.ofReal (1 / 10)
  rw [← ENNReal.ofReal_toReal (PMF.toOuterMeasure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal hprob_real

end Papers.arxiv_2203_12246
