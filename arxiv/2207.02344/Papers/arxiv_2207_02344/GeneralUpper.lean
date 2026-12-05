module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ron Kupfer, Noam Nisan, "Finding a Hidden
   Edge", arXiv:2207.02344, https://arxiv.org/abs/2207.02344. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Sym.Sym2
public import Papers.arxiv_2207_02344.Combinators
public import Papers.arxiv_2207_02344.Defs
public import Papers.arxiv_2207_02344.Singleton

import Cslib.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Union
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Sym
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finding a Hidden Edge: Randomized General Graphs & Theorem 1 (Section 4)

Formalization of Section 4.2 (`main.tex:455-498`), Section 4.3 (`main.tex:499-518`), and Theorem 1
(`main.tex:170-172`) of Ron Kupfer and Noam Nisan, *"Finding a Hidden Edge"* (`arXiv:2207.02344`).

## Main definitions

* `randPairAlg`, `randStarSampleAlg`, `randSparseSampleAlg`: the three building-block random query
  samplers of Section 4.2.
* `randGeneralAlg`: randomized non-adaptive IS algorithm (`ℱ₁ ∪ ℱ₂ ∪ ℱ₃`, Section 4.2).
* `starLowerBoundDist`: Yao hard distribution `𝒟` over Star graphs (Section 4.3).

## Main results

* `lemma_rand_general_upper`: Lemma `\label{thm:URgeneral}` (`main.tex:469-498`), randomized
  non-adaptive upper bound `c · 500 · n · (log₂ n)³` with zero false positives and failure
  probability `≤ n^(-c)` for all `n ≥ 2` and `c ≥ 1 / ln n`.
* `counterexample_rand_general_small_c`: refutation of the unconstrained `∀ c > 0` literal
  statement of Lemma `\label{thm:URgeneral}` when `c · 500 · n · (log₂ n)³ < 1`.
* `det_star_lower_bound_quantitative`: explicit distributional success-probability upper bound
  against `starLowerBoundDist`.
* `lemma_rand_general_lower`, `lemma_rand_general_lower_univ`: Lemma `\label{thm:LRgeneral}`
  (`main.tex:502-517`), `Ω(n / log₂² n)` randomized lower bound holding on Star graphs.
* `theorem_general`: Theorem 1 (`\label{thm:General}`, `main.tex:170-172`).
-/

public section

namespace Papers.arxiv_2207_02344

open scoped NNReal ENNReal

section GeneralRandomizedUpper

/-- Helper: single uniform random pair query (for `ℱ₁` in Section 4.2). -/
noncomputable def randPairAlg (V : Type*) [Fintype V] (hn : 2 ≤ Fintype.card V) :
    RandNonAdaptiveAlg V (Option (Sym2 V)) := by
  classical
  let U := {e : Sym2 V // ¬ e.IsDiag}
  have : Nonempty U := Fintype.card_pos_iff.mp (by
    rw [card_offDiag_sym2]; exact Nat.choose_pos hn)
  exact (Cslib.Probability.PMF.uniformOfFintype U).map fun e =>
    { numQueries := 1
      queries := fun _ => e.1.toFinset
      decode := fun ans => if ans 0 = true then some e.1 else none }

lemma randPairAlg_queryBound (V : Type*) [Fintype V] (hn : 2 ≤ Fintype.card V) :
    RandQueryBound (randPairAlg V hn) 1 := by
  intro alg halg
  unfold randPairAlg at halg
  rw [PMF.mem_support_map_iff] at halg
  rcases halg with ⟨_, _, rfl⟩
  exact le_rfl

lemma randPairAlg_zeroFalsePositive (V : Type*) [Fintype V] (hn : 2 ≤ Fintype.card V) :
    ZeroFalsePositive (randPairAlg V hn) := by
  classical
  intro alg halg G e he
  unfold randPairAlg at halg
  rw [PMF.mem_support_map_iff] at halg
  rcases halg with ⟨⟨e₀, _⟩, _, rfl⟩
  rw [DetNonAdaptiveAlg.eval_mk] at he
  split_ifs at he with hq
  injection he with hee
  subst hee
  induction e₀ using Sym2.ind with
  | _ a b =>
    simpa [Sym2.toFinset_mk_eq, isQuery_pair] using hq

lemma randPairAlg_succ_prob (V : Type*) [Fintype V] (hn : 2 ≤ Fintype.card V)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((G.edgeFinset.card : ℝ) / (Nat.choose (Fintype.card V) 2 : ℝ)) ≤
      ((randPairAlg V hn).toOuterMeasure {alg | FindsEdge G (alg.eval G)}).toReal := by
  classical
  let U := {e : Sym2 V // ¬ e.IsDiag}
  have hneU : Nonempty U :=
    Fintype.card_pos_iff.mp (by rw [card_offDiag_sym2]; exact Nat.choose_pos hn)
  unfold randPairAlg
  rw [PMF.toOuterMeasure_map_apply]
  let hit : Finset U := Finset.univ.filter fun e : U => e.1 ∈ G.edgeSet
  have hsub : (hit : Set U) ⊆
      (fun e : U => ({ numQueries := 1
                       queries := fun _ => e.1.toFinset
                       decode := fun ans => if ans 0 = true then some e.1 else none } :
        DetNonAdaptiveAlg V (Option (Sym2 V)))) ⁻¹' {alg | FindsEdge G (alg.eval G)} := by
    intro ⟨e, _⟩ he
    have heG : e ∈ G.edgeSet := (Finset.mem_filter.mp he).2
    change FindsEdge G (if isQuery G e.toFinset = true then some e else none)
    have hq : isQuery G e.toFinset = true := by
      induction e using Sym2.ind with
      | _ a b => simpa [Sym2.toFinset_mk_eq, isQuery_pair] using heG
    simp [hq, findsEdge_some_iff, heG]
  have hcard_hit : hit.card = G.edgeFinset.card := by
    refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
    · intro e he; exact SimpleGraph.mem_edgeFinset.mpr (Finset.mem_filter.mp he).2
    · intro e₁ _ e₂ _ hEq; exact Subtype.ext hEq
    · intro e he
      have heG : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp he
      exact ⟨⟨e, G.not_isDiag_of_mem_edgeSet heG⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, heG⟩, rfl⟩
  have hmeas_hit :
      ((Cslib.Probability.PMF.uniformOfFintype U).toOuterMeasure (hit : Set U)).toReal =
      (hit.card : ℝ) / (Fintype.card U : ℝ) := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    trans ∑ a : U, if a ∈ hit then ((Fintype.card U : ℝ)⁻¹) else 0
    · refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Finset.mem_coe]
      split_ifs
      · rw [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
          ENNReal.toReal_natCast]
      · rfl
    · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  calc (G.edgeFinset.card : ℝ) / (Nat.choose (Fintype.card V) 2 : ℝ)
      = (hit.card : ℝ) / (Fintype.card U : ℝ) := by rw [hcard_hit, card_offDiag_sym2]
    _ = ((Cslib.Probability.PMF.uniformOfFintype U).toOuterMeasure (hit : Set U)).toReal :=
        hmeas_hit.symm
    _ ≤ _ := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        ((Cslib.Probability.PMF.uniformOfFintype U).toOuterMeasure.mono hsub)

/-- Single random star-sampling trial for `(v, d')` in `ℱ₂` (Section 4.2): samples
`S ~ 𝓤_{1/d'}(V \ {v})` and runs `singleEdgeKnownCenterOn v S`. -/
noncomputable def randStarSampleAlg (V : Type*) [Fintype V] (v : V) (p : ℝ≥0) (hp : p ≤ 1) :
    RandNonAdaptiveAlg V (Option (Sym2 V)) := by
  classical
  exact (subsetPMF p hp (Finset.univ.erase v)).map fun S =>
    if hvS : v ∈ S then ⟨0, Fin.elim0, fun _ => none⟩
    else singleEdgeToFinder (singleEdgeKnownCenterOn v S hvS)

lemma randStarSampleAlg_queryBound (V : Type*) [Fintype V]
    (v : V) (p : ℝ≥0) (hp : p ≤ 1) :
    RandQueryBound (randStarSampleAlg V v p hp)
      (Nat.ceil (2 * Real.logb 2 (Fintype.card V : ℝ)) + 1) := by
  classical
  intro alg halg
  unfold randStarSampleAlg at halg
  rw [PMF.mem_support_map_iff] at halg
  rcases halg with ⟨S, hS_supp, rfl⟩
  split_ifs with hvS
  · exact Nat.zero_le _
  · rw [singleEdgeToFinder_numQueries, singleEdgeKnownCenterOn_numQueries]
    split_ifs with hS0
    · exact Nat.zero_le _
    · have hS_sub : S ⊆ Finset.univ.erase v := by
        by_contra hnot
        exact hS_supp (subsetPMF_apply_of_not_subset p hp _ S hnot)
      have hcard_le : S.card + 1 ≤ Fintype.card V := by
        have h1 : S.card ≤ (Finset.univ.erase v).card := Finset.card_le_card hS_sub
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ] at h1
        omega
      apply Nat.add_le_add_right
      apply Nat.ceil_mono
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hcard_le)

lemma randStarSampleAlg_zeroFalsePositive (V : Type*) [Fintype V]
    (v : V) (p : ℝ≥0) (hp : p ≤ 1) :
    ZeroFalsePositive (randStarSampleAlg V v p hp) := by
  classical
  intro alg halg G e he
  unfold randStarSampleAlg at halg
  rw [PMF.mem_support_map_iff] at halg
  rcases halg with ⟨S, _, rfl⟩
  split_ifs at he with hvS
  · rw [DetNonAdaptiveAlg.eval_mk] at he; cases he
  · rw [singleEdgeToFinder_eval_eq_some_iff] at he
    exact singleEdgeKnownCenterOn_sound G v S hvS e he

/-- Single random sparse-sampling trial for `ℱ₃` (Section 4.2): samples `S ~ 𝓤_{1/√n}(V)` and
runs `singleEdgeAlgOn S`. -/
noncomputable def randSparseSampleAlg (V : Type*) [Fintype V] (p : ℝ≥0) (hp : p ≤ 1) :
    RandNonAdaptiveAlg V (Option (Sym2 V)) :=
  (subsetPMF p hp (Finset.univ : Finset V)).map fun S => singleEdgeToFinder (singleEdgeAlgOn S)

lemma randSparseSampleAlg_queryBound (V : Type*) [Fintype V] (p : ℝ≥0) (hp : p ≤ 1) :
    RandQueryBound (randSparseSampleAlg V p hp) (singleEdgeQueryCount (Fintype.card V)) := by
  intro alg halg
  unfold randSparseSampleAlg at halg
  rw [PMF.mem_support_map_iff] at halg
  rcases halg with ⟨S, _, rfl⟩
  rw [singleEdgeToFinder_numQueries, singleEdgeAlgOn_numQueries]
  exact singleEdgeQueryCount_mono (by simpa using Finset.card_le_univ S)

lemma randSparseSampleAlg_zeroFalsePositive (V : Type*) [Fintype V] (p : ℝ≥0) (hp : p ≤ 1) :
    ZeroFalsePositive (randSparseSampleAlg V p hp) := by
  intro alg halg G e he
  unfold randSparseSampleAlg at halg
  rw [PMF.mem_support_map_iff] at halg
  rcases halg with ⟨S, _, rfl⟩
  rw [singleEdgeToFinder_eval_eq_some_iff] at he
  exact singleEdgeAlgOn_sound G S e he

/-- Number of degree-guess levels in `D = {2^i √n | i = 1, ..., ⌈½ log₂ n⌉}` (Section 4.2). -/
noncomputable def degreeLevelCount (n : ℕ) : ℕ :=
  Nat.ceil (Real.logb 2 (n : ℝ) / 2)

/-- `i`-th degree guess `d_i = 2^(i+1) · √n` for `i : Fin (degreeLevelCount n)`. -/
noncomputable def degreeGuess (n : ℕ) (i : ℕ) : ℝ :=
  (2 : ℝ) ^ (i + 1) * Real.sqrt (n : ℝ)

lemma degreeGuess_ge_one {n : ℕ} (hn : 2 ≤ n) (i : ℕ) : 1 ≤ degreeGuess n i := by
  unfold degreeGuess
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (i + 1) := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ (i + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hsq : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    norm_num
    exact_mod_cast (show 1 ≤ n by omega)
  nlinarith

/-- For every `d` with `√n ≤ d ≤ n`, there exists `i < degreeLevelCount n` such that
`d ≤ degreeGuess n i ≤ 2 * d`. -/
lemma exists_degreeGuess_sandwich {n : ℕ} (hn : 2 ≤ n) {d : ℝ}
    (hlo : Real.sqrt (n : ℝ) ≤ d) (hhi : d ≤ (n : ℝ)) :
    ∃ i : Fin (degreeLevelCount n), d ≤ degreeGuess n i.1 ∧ degreeGuess n i.1 ≤ 2 * d := by
  let L := degreeLevelCount n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hL_pos : 0 < L := by
    have hlog : (0 : ℝ) < Real.logb 2 (n : ℝ) / 2 := by
      have : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
        rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
        exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
      linarith
    exact Nat.ceil_pos.mpr hlog
  have htop : (n : ℝ) ≤ degreeGuess n (L - 1) := by
    unfold degreeGuess
    have hpow : Real.sqrt (n : ℝ) ≤ (2 : ℝ) ^ L := by
      have h1 : Real.logb 2 (n : ℝ) / 2 ≤ (L : ℝ) := Nat.le_ceil _
      have h2pow : (2 : ℝ) ^ (Real.logb 2 (n : ℝ) / 2) = Real.sqrt (n : ℝ) := by
        rw [div_eq_mul_inv, Real.rpow_mul (by norm_num),
          Real.rpow_logb (by norm_num) (by norm_num) hn_pos, Real.sqrt_eq_rpow]
        congr 1; norm_num
      calc Real.sqrt (n : ℝ)
          = (2 : ℝ) ^ (Real.logb 2 (n : ℝ) / 2) := h2pow.symm
        _ ≤ (2 : ℝ) ^ (L : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
        _ = (2 : ℝ) ^ L := Real.rpow_natCast 2 L
    have hsub : L - 1 + 1 = L := Nat.sub_add_cancel hL_pos
    rw [hsub]
    calc (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := (Real.mul_self_sqrt hn_pos.le).symm
      _ ≤ (2 : ℝ) ^ L * Real.sqrt (n : ℝ) := mul_le_mul_of_nonneg_right hpow hsq_pos.le
  have hex : ∃ i : Fin L, d ≤ degreeGuess n i.1 :=
    ⟨⟨L - 1, Nat.sub_lt hL_pos (by omega)⟩, hhi.trans htop⟩
  let S : Finset (Fin L) := Finset.univ.filter fun i => d ≤ degreeGuess n i.1
  have hS_ne : S.Nonempty := by
    rcases hex with ⟨i, hi⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let i₀ := S.min' hS_ne
  have hi₀_ge : d ≤ degreeGuess n i₀.1 := (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2
  refine ⟨i₀, hi₀_ge, ?_⟩
  rcases eq_or_ne i₀.1 0 with h0 | hpos
  · unfold degreeGuess
    rw [h0]
    norm_num
    linarith
  · have hlt_prev : i₀.1 - 1 < L := by omega
    let prev : Fin L := ⟨i₀.1 - 1, hlt_prev⟩
    have hprev_lt : prev < i₀ := by change i₀.1 - 1 < i₀.1; omega
    have hprev_not : prev ∉ S := fun hm => not_le.mpr hprev_lt (Finset.min'_le S prev hm)
    have hprev_d : degreeGuess n prev.1 < d := by simpa [S] using hprev_not
    have hdouble : degreeGuess n i₀.1 = 2 * degreeGuess n prev.1 := by
      unfold degreeGuess
      have hpv : prev.1 = i₀.1 - 1 := rfl
      rw [show i₀.1 + 1 = (prev.1 + 1) + 1 by omega, pow_succ]
      ring
    linarith

private noncomputable def randGeneralAlg1 (V : Type*) [Fintype V] (hn : 2 ≤ Fintype.card V)
    (c : ℝ) : RandNonAdaptiveAlg V (Option (Sym2 V)) :=
  let n := Fintype.card V
  repeatRandAlg (randPairAlg V hn) (Nat.ceil (c * ((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ)))

private noncomputable def randGeneralAlg2 (V : Type*) [Fintype V] (hn : 2 ≤ Fintype.card V)
    (c : ℝ) : RandNonAdaptiveAlg V (Option (Sym2 V)) :=
  let n := Fintype.card V
  let t₂ : ℕ := Nat.ceil (c * 4 * (Real.exp 1) ^ 2 * Real.log (n : ℝ))
  combineRandAlgs fun p : V × Fin (degreeLevelCount n) =>
    let d' := degreeGuess n p.2.1
    let prob : ℝ≥0 := ⟨(1 : ℝ) / d', by have := degreeGuess_ge_one hn p.2.1; positivity⟩
    have hprob : prob ≤ 1 := by
      change (1 : ℝ) / d' ≤ 1
      rw [div_le_one (by linarith [degreeGuess_ge_one hn p.2.1])]
      exact degreeGuess_ge_one hn p.2.1
    repeatRandAlg (randStarSampleAlg V p.1 prob hprob) t₂

private noncomputable def randGeneralAlg3 (V : Type*) [Fintype V] (hn : 2 ≤ Fintype.card V)
    (c : ℝ) : RandNonAdaptiveAlg V (Option (Sym2 V)) :=
  let n := Fintype.card V
  let t₃ : ℕ := Nat.ceil (c * 2 * (Real.exp 1) ^ 2 * (n : ℝ) * Real.log (n : ℝ))
  let p₃ : ℝ≥0 := ⟨(1 : ℝ) / Real.sqrt (n : ℝ), by positivity⟩
  have hp₃ : p₃ ≤ 1 := by
    change (1 : ℝ) / Real.sqrt (n : ℝ) ≤ 1
    have hsq1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      norm_num; exact_mod_cast (show 1 ≤ n by omega)
    rw [div_le_one (by linarith)]
    exact hsq1
  repeatRandAlg (randSparseSampleAlg V p₃ hp₃) t₃

private lemma randGeneralAlg_parts_zfp (V : Type*) [Fintype V] (hn : 2 ≤ Fintype.card V) (c : ℝ) :
    ∀ i : Fin 3, ZeroFalsePositive
      ((![randGeneralAlg1 V hn c, randGeneralAlg2 V hn c, randGeneralAlg3 V hn c] :
        Fin 3 → RandNonAdaptiveAlg V (Option (Sym2 V))) i) := by
  intro i
  fin_cases i
  · exact repeatRandAlg_zeroFalsePositive _ (randPairAlg_zeroFalsePositive V hn) _
  · exact combineRandAlgs_zeroFalsePositive _ fun _ =>
      repeatRandAlg_zeroFalsePositive _ (randStarSampleAlg_zeroFalsePositive V _ _ _) _
  · exact repeatRandAlg_zeroFalsePositive _ (randSparseSampleAlg_zeroFalsePositive V _ _) _

/-- Randomized non-adaptive algorithm `ℱ₁ ∪ ℱ₂ ∪ ℱ₃` for general graphs (Section 4.2,
`main.tex:459-467`). -/
noncomputable def randGeneralAlg (V : Type*) [Fintype V] (hn : 2 ≤ Fintype.card V) (c : ℝ) :
    RandNonAdaptiveAlg V (Option (Sym2 V)) :=
  combineRandAlgsFin ![randGeneralAlg1 V hn c, randGeneralAlg2 V hn c, randGeneralAlg3 V hn c]

lemma randGeneralAlg_zeroFalsePositive (V : Type*) [Fintype V] (hn : 2 ≤ Fintype.card V) (c : ℝ) :
    ZeroFalsePositive (randGeneralAlg V hn c) :=
  combineRandAlgsFin_zeroFalsePositive _ (randGeneralAlg_parts_zfp V hn c)

/-- Case 2 single-trial success probability (`main.tex:481-484`): if `m ≤ n/2` and `v` has maximum
degree `d ≥ √n` with `d ≤ d' ≤ 2d`, then `S ~ 𝓤_{1/d'}(V \ {v})` yields a unique edge in
`insert v S` (and no edges in `S`) with probability at least `1 / (4 e²)`. -/
private lemma case2_single_trial_succ {V : Type*} [Fintype V] (hn : 2 ≤ Fintype.card V)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hm : (G.edgeFinset.card : ℝ) ≤ (Fintype.card V : ℝ) / 2)
    (v : V) (hmax : ∀ u : V, G.degree u ≤ G.degree v)
    (hd_sq : Real.sqrt (Fintype.card V : ℝ) ≤ (G.degree v : ℝ))
    {d' : ℝ} (hd'_lo : (G.degree v : ℝ) ≤ d') (hd'_hi : d' ≤ 2 * (G.degree v : ℝ))
    (p : ℝ≥0) (hp : p ≤ 1) (hp_eq : (p : ℝ) = 1 / d') :
    1 / (4 * (Real.exp 1) ^ 2) ≤
      ((randStarSampleAlg V v p hp).toOuterMeasure {alg | FindsEdge G (alg.eval G)}).toReal := by
  classical
  let d := G.degree v
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by positivity
  have hd_pos_real : (0 : ℝ) < (d : ℝ) := lt_of_lt_of_le (Real.sqrt_pos.mpr hn_pos) hd_sq
  have hd_ge1 : 1 ≤ d := by
    have h0 : 0 < d := by exact_mod_cast hd_pos_real
    omega
  have hd'_pos : 0 < d' := lt_of_lt_of_le hd_pos_real hd'_lo
  let A : Finset V := Finset.univ.erase v
  let Nv : Finset V := G.neighborFinset v
  have hNv_card : Nv.card = d := G.card_neighborFinset_eq_degree v
  let badPairs (u : V) : Finset (Sym2 V) :=
    G.edgeFinset.filter fun e => v ∉ e ∧ u ∉ e
  let Oset (u : V) : Finset V :=
    (Nv.erase u) ∪ ((G.neighborFinset u).erase v)
  let Ev (u : V) : Set (Finset V) :=
    {S | ({u} : Finset V) ⊆ S ∧ Disjoint (Oset u) S ∧
      ∀ e ∈ badPairs u, ∃ w ∈ e, w ∉ S}
  have hdisj_Ev : (Nv : Set V).PairwiseDisjoint Ev := by
    intro u₁ hu₁ u₂ hu₂ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro S h1 h2
    have hu₂_O : u₂ ∈ Oset u₁ :=
      Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne.symm, hu₂⟩)
    have hu₂_S : u₂ ∈ S := h2.1 (Finset.mem_singleton_self u₂)
    exact Finset.disjoint_left.mp h1.2.1 hu₂_O hu₂_S
  have hEv_bound : ∀ u ∈ Nv,
      1 / (4 * (Real.exp 1) ^ 2 * (d : ℝ)) ≤
        ((subsetPMF p hp A).toOuterMeasure (Ev u)).toReal := by
    intro u hu
    have huv : G.Adj v u := (G.mem_neighborFinset v u).mp hu
    have hu_ne_v : u ≠ v := huv.ne.symm
    have hIA : ({u} : Finset V) ⊆ A := by
      intro x hx; rw [Finset.mem_singleton] at hx; subst hx
      exact Finset.mem_erase.mpr ⟨hu_ne_v, Finset.mem_univ _⟩
    have hOA : Oset u ⊆ A := by
      intro x hx
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      rcases Finset.mem_union.mp hx with h1 | h2
      · exact ((G.mem_neighborFinset v x).mp (Finset.mem_of_mem_erase h1)).ne.symm
      · exact Finset.ne_of_mem_erase h2
    have hdisj_IO : Disjoint ({u} : Finset V) (Oset u) := by
      rw [Finset.disjoint_singleton_left]
      intro hmem
      rcases Finset.mem_union.mp hmem with h1 | h2
      · exact Finset.notMem_erase u Nv h1
      · exact G.loopless.irrefl u ((G.mem_neighborFinset u u).mp (Finset.mem_of_mem_erase h2))
    have hbad : ∀ e ∈ badPairs u, ¬ e.IsDiag ∧ ∀ w ∈ e, w ∈ A ∧ w ∉ ({u} : Finset V) := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨heG, hv_not, hu_not⟩
      refine ⟨G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp heG), fun w hw => ?_⟩
      refine ⟨Finset.mem_erase.mpr ⟨fun h => hv_not (h ▸ hw), Finset.mem_univ _⟩, ?_⟩
      simp only [Finset.mem_singleton]
      exact fun h => hu_not (h ▸ hw)
    have hIE := subsetPMF_include_exclude_no_bad_edges p hp hIA hOA hdisj_IO (badPairs u) hbad
    have hO_card : (Oset u).card ≤ 2 * (d - 1) := by
      have h1 : (Nv.erase u).card = d - 1 := by
        rw [Finset.card_erase_of_mem hu, hNv_card]
      have h2 : ((G.neighborFinset u).erase v).card ≤ d - 1 := by
        have hv_Nu : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr huv.symm
        rw [Finset.card_erase_of_mem hv_Nu, G.card_neighborFinset_eq_degree u]
        have hmu : G.degree u ≤ d := hmax u
        omega
      calc (Oset u).card ≤ (Nv.erase u).card + ((G.neighborFinset u).erase v).card :=
            Finset.card_union_le _ _
        _ ≤ (d - 1) + (d - 1) := Nat.add_le_add h1.le h2
        _ = 2 * (d - 1) := by omega
    have hpow_O : (Real.exp (-1)) ^ 2 ≤ (1 - (p : ℝ)) ^ (Oset u).card := by
      have hp_le_inv : (p : ℝ) ≤ 1 / (d : ℝ) := by
        rw [hp_eq]
        exact one_div_le_one_div_of_le hd_pos_real hd'_lo
      have hbase_nn : 0 ≤ 1 - 1 / (d : ℝ) := by
        have : (1 : ℝ) / (d : ℝ) ≤ 1 := by
          rw [div_le_one hd_pos_real]; exact_mod_cast hd_ge1
        linarith
      have hbase_le1 : 1 - (p : ℝ) ≤ 1 := by linarith [p.coe_nonneg]
      calc (Real.exp (-1)) ^ 2
          ≤ ((1 - 1 / (d : ℝ)) ^ (d - 1)) ^ 2 := by
            gcongr; exact one_sub_inv_pow_pred_ge_exp_neg_one hd_ge1
        _ = (1 - 1 / (d : ℝ)) ^ (2 * (d - 1)) := by rw [← pow_mul, mul_comm]
        _ ≤ (1 - (p : ℝ)) ^ (2 * (d - 1)) := by gcongr
        _ ≤ (1 - (p : ℝ)) ^ (Oset u).card :=
            pow_le_pow_of_le_one (by linarith) hbase_le1 hO_card
    have hbad_le : (1 : ℝ) / 2 ≤ 1 - ((badPairs u).card : ℝ) * (p : ℝ) ^ 2 := by
      have hcard_bad : ((badPairs u).card : ℝ) ≤ (Fintype.card V : ℝ) / 2 := by
        have hsub : (badPairs u).card ≤ G.edgeFinset.card := Finset.card_filter_le _ _
        exact le_trans (by exact_mod_cast hsub) hm
      have hp2_le : (p : ℝ) ^ 2 ≤ 1 / (Fintype.card V : ℝ) := by
        rw [hp_eq, one_div_pow]
        have hsq_le : (Fintype.card V : ℝ) ≤ d' ^ 2 := by
          have h1 : Real.sqrt (Fintype.card V : ℝ) ≤ d' := hd_sq.trans hd'_lo
          calc (Fintype.card V : ℝ) = (Real.sqrt (Fintype.card V : ℝ)) ^ 2 :=
                (Real.sq_sqrt hn_pos.le).symm
            _ ≤ d' ^ 2 := by gcongr
        exact one_div_le_one_div_of_le hn_pos hsq_le
      have hprod : ((badPairs u).card : ℝ) * (p : ℝ) ^ 2 ≤ 1 / 2 := by
        calc ((badPairs u).card : ℝ) * (p : ℝ) ^ 2
            ≤ ((Fintype.card V : ℝ) / 2) * (1 / (Fintype.card V : ℝ)) := by gcongr
          _ = 1 / 2 := by field_simp
      linarith
    have hp_ge : 1 / (2 * (d : ℝ)) ≤ (p : ℝ) := by
      rw [hp_eq]
      exact one_div_le_one_div_of_le hd'_pos hd'_hi
    have h1mp_nn : 0 ≤ 1 - (p : ℝ) := by linarith [show (p : ℝ) ≤ 1 from hp]
    have hcomb : 1 / (4 * (Real.exp 1) ^ 2 * (d : ℝ)) ≤
        (p : ℝ) ^ ({u} : Finset V).card * (1 - (p : ℝ)) ^ (Oset u).card *
          (1 - ((badPairs u).card : ℝ) * (p : ℝ) ^ 2) := by
      rw [Finset.card_singleton, pow_one]
      have hexp_eq : (Real.exp (-1)) ^ 2 = 1 / (Real.exp 1) ^ 2 := by
        rw [Real.exp_neg, inv_pow, one_div]
      calc 1 / (4 * (Real.exp 1) ^ 2 * (d : ℝ))
          = (1 / (2 * (d : ℝ))) * (Real.exp (-1)) ^ 2 * (1 / 2) := by
            rw [hexp_eq]; ring
        _ ≤ (p : ℝ) * (1 - (p : ℝ)) ^ (Oset u).card *
              (1 - ((badPairs u).card : ℝ) * (p : ℝ) ^ 2) := by
            have h12 : (1 / (2 * (d : ℝ))) * (Real.exp (-1)) ^ 2 ≤
                (p : ℝ) * (1 - (p : ℝ)) ^ (Oset u).card := by gcongr
            exact mul_le_mul h12 hbad_le (by norm_num) (by positivity)
    exact hcomb.trans hIE
  unfold randStarSampleAlg
  rw [PMF.toOuterMeasure_map_apply]
  have hsub_union : (subsetPMF p hp A).toOuterMeasure (⋃ u ∈ Nv, Ev u) ≤
      (subsetPMF p hp A).toOuterMeasure
        ((fun S : Finset V => if hvS : v ∈ S then ⟨0, Fin.elim0, fun _ => none⟩
        else singleEdgeToFinder (singleEdgeKnownCenterOn v S hvS)) ⁻¹'
          {alg | FindsEdge G (alg.eval G)}) := by
    refine toOuterMeasure_mono_on_support _ fun S hS_supp hS_mem => ?_
    have hSA : S ⊆ A := by
      by_contra hnot
      exact hS_supp (subsetPMF_apply_of_not_subset p hp A S hnot)
    have hvS : v ∉ S := fun hv => (Finset.mem_erase.mp (hSA hv)).1 rfl
    rcases Set.mem_iUnion₂.mp hS_mem with ⟨u, huNv, hIu, hOu, hNoBad⟩
    have huv : G.Adj v u := (G.mem_neighborFinset v u).mp huNv
    have huS : u ∈ S := hIu (Finset.mem_singleton_self u)
    have hno_internal : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y := by
      intro x hx y hy hxy
      have hxv : x ≠ v := fun h => hvS (h ▸ hx)
      have hyv : y ≠ v := fun h => hvS (h ▸ hy)
      by_cases hxu : x = u
      · subst hxu
        have hyO : y ∈ Oset x :=
          Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hyv, (G.mem_neighborFinset x y).mpr hxy⟩)
        exact Finset.disjoint_left.mp hOu hyO hy
      · by_cases hyu : y = u
        · subst hyu
          have hxO : x ∈ Oset y :=
            Finset.mem_union_right _
              (Finset.mem_erase.mpr ⟨hxv, (G.mem_neighborFinset y x).mpr hxy.symm⟩)
          exact Finset.disjoint_left.mp hOu hxO hx
        · have he_bad : s(x, y) ∈ badPairs u := by
            refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hxy, ?_, ?_⟩
            · simp [hxv.symm, hyv.symm]
            · simp [Ne.symm hxu, Ne.symm hyu]
          rcases hNoBad s(x, y) he_bad with ⟨w, hw, hwS⟩
          rcases Sym2.mem_iff.mp hw with rfl | rfl
          · exact hwS hx
          · exact hwS hy
    have huniq : {e' ∈ G.edgeSet | ∀ w ∈ e', w ∈ insert v S} = {s(v, u)} := by
      ext e'
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      induction e' using Sym2.ind with
      | _ x y =>
        constructor
        · rintro ⟨hxy, hsub⟩
          have hxT := Finset.mem_insert.mp (hsub x (Sym2.mem_mk_left x y))
          have hyT := Finset.mem_insert.mp (hsub y (Sym2.mem_mk_right x y))
          rcases hxT with hxv | hxS
          · rcases hyT with hyv | hyS
            · rw [hxv, hyv] at hxy; exact (G.loopless.irrefl v hxy).elim
            · by_cases hyu : y = u
              · rw [hxv, hyu]
              · have hyO : y ∈ Oset u := Finset.mem_union_left _
                  (Finset.mem_erase.mpr ⟨hyu, (G.mem_neighborFinset v y).mpr (hxv ▸ hxy)⟩)
                exact (Finset.disjoint_left.mp hOu hyO hyS).elim
          · rcases hyT with hyv | hyS
            · by_cases hxu : x = u
              · rw [hxu, hyv, Sym2.eq_swap]
              · have hxO : x ∈ Oset u := Finset.mem_union_left _
                  (Finset.mem_erase.mpr ⟨hxu, (G.mem_neighborFinset v x).mpr (hyv ▸ hxy.symm)⟩)
                exact (Finset.disjoint_left.mp hOu hxO hxS).elim
            · exact (hno_internal x hxS y hyS hxy).elim
        · intro hEq
          rw [hEq]
          refine ⟨huv, fun w hw => ?_⟩
          rcases Sym2.mem_iff.mp hw with hwv | hwu
          · rw [hwv]; exact Finset.mem_insert_self v S
          · rw [hwu]; exact Finset.mem_insert_of_mem huS
    change FindsEdge G ((if hvS' : v ∈ S then ⟨0, Fin.elim0, fun _ => none⟩
      else singleEdgeToFinder (singleEdgeKnownCenterOn v S hvS')).eval G)
    simp only [hvS, ↓reduceDIte]
    have heval : (singleEdgeToFinder (singleEdgeKnownCenterOn v S hvS)).eval G = some s(v, u) := by
      rw [singleEdgeToFinder_eval_eq_some_iff, singleEdgeKnownCenterOn_eq_edge_iff]
      exact ⟨huniq, hno_internal⟩
    rw [heval, findsEdge_some_iff]
    exact huv
  have hsum_real : ((subsetPMF p hp A).toOuterMeasure (⋃ u ∈ Nv, Ev u)).toReal =
      ∑ u ∈ Nv, ((subsetPMF p hp A).toOuterMeasure (Ev u)).toReal := by
    rw [Cslib.Probability.PMF.toOuterMeasure_biUnion_finset _ Nv hdisj_Ev,
      ENNReal.toReal_sum (fun u _ => Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
  calc 1 / (4 * (Real.exp 1) ^ 2)
      = ∑ _u ∈ Nv, 1 / (4 * (Real.exp 1) ^ 2 * (d : ℝ)) := by
        rw [Finset.sum_const, hNv_card, nsmul_eq_mul]
        field_simp
    _ ≤ ∑ u ∈ Nv, ((subsetPMF p hp A).toOuterMeasure (Ev u)).toReal :=
        Finset.sum_le_sum hEv_bound
    _ = ((subsetPMF p hp A).toOuterMeasure (⋃ u ∈ Nv, Ev u)).toReal := hsum_real.symm
    _ ≤ _ := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hsub_union

/-- Case 3 single-trial success probability (`main.tex:488-494`): if `G` is nonempty with
`m ≤ n/2` and max degree `d < √n`, then `S ~ 𝓤_{1/√n}(V)` contains a unique edge of `G` with
probability at least `1 / (2 e² n)`. -/
private lemma case3_single_trial_succ {V : Type*} [Fintype V] (hn : 2 ≤ Fintype.card V)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG_ne : G.edgeSet.Nonempty)
    (hm : (G.edgeFinset.card : ℝ) ≤ (Fintype.card V : ℝ) / 2)
    (hdeg_lt : ∀ w : V, (G.degree w : ℝ) < Real.sqrt (Fintype.card V : ℝ))
    (p : ℝ≥0) (hp : p ≤ 1) (hp_eq : (p : ℝ) = 1 / Real.sqrt (Fintype.card V : ℝ)) :
    1 / (2 * (Real.exp 1) ^ 2 * (Fintype.card V : ℝ)) ≤
      ((randSparseSampleAlg V p hp).toOuterMeasure {alg | FindsEdge G (alg.eval G)}).toReal := by
  classical
  rcases hG_ne with ⟨e₀, he₀⟩
  induction e₀ using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := he₀
    have huv_ne : u ≠ v := huv.ne
    let d := max (G.degree u) (G.degree v)
    have hdu_ge1 : 1 ≤ G.degree u := by
      rw [← G.card_neighborFinset_eq_degree u]
      exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr huv⟩
    have hd_ge1 : 1 ≤ d := le_trans hdu_ge1 (le_max_left _ _)
    have hd_lt_sq : (d : ℝ) < Real.sqrt (Fintype.card V : ℝ) := by
      simp only [d, Nat.cast_max, max_lt_iff]
      exact ⟨hdeg_lt u, hdeg_lt v⟩
    have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by positivity
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    let I : Finset V := {u, v}
    let O : Finset V := ((G.neighborFinset u).erase v) ∪ ((G.neighborFinset v).erase u)
    let badPairs : Finset (Sym2 V) := G.edgeFinset.filter fun e => u ∉ e ∧ v ∉ e
    have hIA : I ⊆ Finset.univ := Finset.subset_univ _
    have hOA : O ⊆ Finset.univ := Finset.subset_univ _
    have hdisj_IO : Disjoint I O := by
      rw [Finset.disjoint_left]
      intro x hxI hxO
      simp only [I, Finset.mem_insert, Finset.mem_singleton] at hxI
      rcases Finset.mem_union.mp hxO with h1 | h2
      · rcases hxI with hxu | hxv
        · rw [hxu] at h1
          exact G.loopless.irrefl u ((G.mem_neighborFinset u u).mp (Finset.mem_of_mem_erase h1))
        · rw [hxv] at h1; exact Finset.notMem_erase v _ h1
      · rcases hxI with hxu | hxv
        · rw [hxu] at h2; exact Finset.notMem_erase u _ h2
        · rw [hxv] at h2
          exact G.loopless.irrefl v ((G.mem_neighborFinset v v).mp (Finset.mem_of_mem_erase h2))
    have hbad : ∀ e ∈ badPairs, ¬ e.IsDiag ∧ ∀ w ∈ e, w ∈ (Finset.univ : Finset V) ∧ w ∉ I := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨heG, hu_not, hv_not⟩
      refine ⟨G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp heG), fun w hw => ?_⟩
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [I, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hu_not (h ▸ hw), fun h => hv_not (h ▸ hw)⟩
    have hIE := subsetPMF_include_exclude_no_bad_edges p hp hIA hOA hdisj_IO badPairs hbad
    have hO_card : O.card ≤ 2 * (d - 1) := by
      have h1 : ((G.neighborFinset u).erase v).card ≤ d - 1 := by
        rw [Finset.card_erase_of_mem ((G.mem_neighborFinset u v).mpr huv),
          G.card_neighborFinset_eq_degree u]
        have : G.degree u ≤ d := le_max_left _ _
        omega
      have h2 : ((G.neighborFinset v).erase u).card ≤ d - 1 := by
        rw [Finset.card_erase_of_mem ((G.mem_neighborFinset v u).mpr huv.symm),
          G.card_neighborFinset_eq_degree v]
        have : G.degree v ≤ d := le_max_right _ _
        omega
      calc O.card ≤ ((G.neighborFinset u).erase v).card + ((G.neighborFinset v).erase u).card :=
            Finset.card_union_le _ _
        _ ≤ (d - 1) + (d - 1) := Nat.add_le_add h1 h2
        _ = 2 * (d - 1) := by omega
    have hpow_O : (Real.exp (-1)) ^ 2 ≤ (1 - (p : ℝ)) ^ O.card := by
      have hp_le : (p : ℝ) ≤ 1 / (d : ℝ) := by
        rw [hp_eq]
        exact one_div_le_one_div_of_le hd_pos hd_lt_sq.le
      have hbase_nn : 0 ≤ 1 - 1 / (d : ℝ) := by
        have : (1 : ℝ) / (d : ℝ) ≤ 1 := by rw [div_le_one hd_pos]; exact_mod_cast hd_ge1
        linarith
      calc (Real.exp (-1)) ^ 2
          ≤ ((1 - 1 / (d : ℝ)) ^ (d - 1)) ^ 2 := by
            gcongr; exact one_sub_inv_pow_pred_ge_exp_neg_one hd_ge1
        _ = (1 - 1 / (d : ℝ)) ^ (2 * (d - 1)) := by rw [← pow_mul, mul_comm]
        _ ≤ (1 - (p : ℝ)) ^ (2 * (d - 1)) := by gcongr
        _ ≤ (1 - (p : ℝ)) ^ O.card :=
            pow_le_pow_of_le_one (by linarith) (by linarith [p.coe_nonneg]) hO_card
    have hp2_eq : (p : ℝ) ^ 2 = 1 / (Fintype.card V : ℝ) := by
      rw [hp_eq, one_div_pow, Real.sq_sqrt hn_pos.le]
    have hbad_le : (1 : ℝ) / 2 ≤ 1 - (badPairs.card : ℝ) * (p : ℝ) ^ 2 := by
      have hcard_bad : (badPairs.card : ℝ) ≤ (Fintype.card V : ℝ) / 2 :=
        le_trans (by exact_mod_cast Finset.card_filter_le _ _) hm
      rw [hp2_eq]
      have : (badPairs.card : ℝ) * (1 / (Fintype.card V : ℝ)) ≤ 1 / 2 := by
        calc (badPairs.card : ℝ) * (1 / (Fintype.card V : ℝ))
            ≤ ((Fintype.card V : ℝ) / 2) * (1 / (Fintype.card V : ℝ)) := by gcongr
          _ = 1 / 2 := by field_simp
      linarith
    have hI_card : I.card = 2 := Finset.card_pair huv_ne
    have h1mp_nn : 0 ≤ 1 - (p : ℝ) := by linarith [show (p : ℝ) ≤ 1 from hp]
    have hcomb : 1 / (2 * (Real.exp 1) ^ 2 * (Fintype.card V : ℝ)) ≤
        (p : ℝ) ^ I.card * (1 - (p : ℝ)) ^ O.card * (1 - (badPairs.card : ℝ) * (p : ℝ) ^ 2) := by
      rw [hI_card, hp2_eq]
      have hexp_eq : (Real.exp (-1)) ^ 2 = 1 / (Real.exp 1) ^ 2 := by
        rw [Real.exp_neg, inv_pow, one_div]
      calc 1 / (2 * (Real.exp 1) ^ 2 * (Fintype.card V : ℝ))
          = (1 / (Fintype.card V : ℝ)) * (Real.exp (-1)) ^ 2 * (1 / 2) := by
            rw [hexp_eq]; ring
        _ ≤ (1 / (Fintype.card V : ℝ)) * (1 - (p : ℝ)) ^ O.card *
              (1 - (badPairs.card : ℝ) * (1 / (Fintype.card V : ℝ))) := by
            have h12 : (1 / (Fintype.card V : ℝ)) * (Real.exp (-1)) ^ 2 ≤
                (1 / (Fintype.card V : ℝ)) * (1 - (p : ℝ)) ^ O.card := by gcongr
            exact mul_le_mul h12 (by rwa [← hp2_eq]) (by norm_num) (by positivity)
    unfold randSparseSampleAlg
    rw [PMF.toOuterMeasure_map_apply]
    have hsub : {S | I ⊆ S ∧ Disjoint O S ∧ ∀ e ∈ badPairs, ∃ w ∈ e, w ∉ S} ⊆
        (fun S : Finset V => singleEdgeToFinder (singleEdgeAlgOn S)) ⁻¹'
          {alg | FindsEdge G (alg.eval G)} := by
      intro S ⟨hIS, hOS, hNoBad⟩
      have huS : u ∈ S := hIS (Finset.mem_insert_self u {v})
      have hvS : v ∈ S := hIS (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
      have huniq : {e' ∈ G.edgeSet | ∀ w ∈ e', w ∈ S} = {s(u, v)} := by
        ext e'
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        induction e' using Sym2.ind with
        | _ x y =>
          constructor
          · rintro ⟨hxy, hsubS⟩
            have hxS : x ∈ S := hsubS x (Sym2.mem_mk_left x y)
            have hyS : y ∈ S := hsubS y (Sym2.mem_mk_right x y)
            by_cases hxu : x = u
            · by_cases hyv : y = v
              · rw [hxu, hyv]
              · have hyO : y ∈ O := Finset.mem_union_left _
                  (Finset.mem_erase.mpr ⟨hyv, (G.mem_neighborFinset u y).mpr (hxu ▸ hxy)⟩)
                exact (Finset.disjoint_left.mp hOS hyO hyS).elim
            · by_cases hxv : x = v
              · by_cases hyu : y = u
                · rw [hxv, hyu, Sym2.eq_swap]
                · have hyO : y ∈ O := Finset.mem_union_right _
                    (Finset.mem_erase.mpr ⟨hyu, (G.mem_neighborFinset v y).mpr (hxv ▸ hxy)⟩)
                  exact (Finset.disjoint_left.mp hOS hyO hyS).elim
              · by_cases hyu : y = u
                · have hxO : x ∈ O := Finset.mem_union_left _
                    (Finset.mem_erase.mpr ⟨hxv, (G.mem_neighborFinset u x).mpr (hyu ▸ hxy.symm)⟩)
                  exact (Finset.disjoint_left.mp hOS hxO hxS).elim
                · by_cases hyv : y = v
                  · have hxO : x ∈ O := Finset.mem_union_right _
                      (Finset.mem_erase.mpr ⟨hxu, (G.mem_neighborFinset v x).mpr (hyv ▸ hxy.symm)⟩)
                    exact (Finset.disjoint_left.mp hOS hxO hxS).elim
                  · have he_bad : s(x, y) ∈ badPairs := by
                      refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hxy, ?_, ?_⟩
                      · simp [Ne.symm hxu, Ne.symm hyu]
                      · simp [Ne.symm hxv, Ne.symm hyv]
                    rcases hNoBad s(x, y) he_bad with ⟨w, hw, hwS⟩
                    rcases Sym2.mem_iff.mp hw with rfl | rfl
                    · exact (hwS hxS).elim
                    · exact (hwS hyS).elim
          · intro hEq
            rw [hEq]
            refine ⟨huv, fun w hw => ?_⟩
            rcases Sym2.mem_iff.mp hw with rfl | rfl
            · exact huS
            · exact hvS
      change FindsEdge G ((singleEdgeToFinder (singleEdgeAlgOn S)).eval G)
      have heval : (singleEdgeToFinder (singleEdgeAlgOn S)).eval G = some s(u, v) := by
        rw [singleEdgeToFinder_eval_eq_some_iff, singleEdgeAlgOn_eq_edge_iff]
        exact huniq
      rw [heval, findsEdge_some_iff]
      exact huv
    exact (hcomb.trans hIE).trans
      (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        ((subsetPMF p hp Finset.univ).toOuterMeasure.mono hsub))

/-- **Lemma `\label{thm:URgeneral}`** (`main.tex:469-498`):
For every finite vertex set `V` of size `n ≥ 2` and every `c ≥ 1 / ln n`, `randGeneralAlg V hn c`
uses at most `c · 500 · n · (log₂ n)³` queries, never produces false positives, and fails to find
an edge on any hidden graph `G` with probability at most `n^(-c)`. -/
theorem lemma_rand_general_upper (V : Type*) [Fintype V] (hn : 2 ≤ Fintype.card V)
    {c : ℝ} (hc : 1 / Real.log (Fintype.card V : ℝ) ≤ c) :
    (∀ alg ∈ (randGeneralAlg V hn c).support,
      (alg.numQueries : ℝ) ≤
        c * 500 * (Fintype.card V : ℝ) * (Real.logb 2 (Fintype.card V : ℝ)) ^ 3) ∧
    ZeroFalsePositive (randGeneralAlg V hn c) ∧
    RandFindsEdge (randGeneralAlg V hn c) Set.univ ((Fintype.card V : ℝ) ^ (-c)) := by
  classical
  set n := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hL_ge1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hcl_ge1 : 1 ≤ c * Real.log (n : ℝ) := (div_le_iff₀ hlogn_pos).mp hc
  have hc_pos : 0 < c := by nlinarith
  have hlog_eq : Real.log (n : ℝ) = Real.logb 2 (n : ℝ) * Real.log 2 := by
    rw [Real.logb, div_mul_cancel₀ _ hlog2_pos.ne']
  have hlog2_lt : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlogn_le : Real.log (n : ℝ) ≤ 0.7 * Real.logb 2 (n : ℝ) := by
    rw [hlog_eq]; nlinarith
  have hexp_lt : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp2_lt : (Real.exp 1) ^ 2 < 7.4 := by nlinarith [Real.exp_pos 1]
  refine ⟨?_, randGeneralAlg_zeroFalsePositive V hn c, ?_⟩
  · let t₁ : ℕ := Nat.ceil (c * ((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ))
    let t₂ : ℕ := Nat.ceil (c * 4 * (Real.exp 1) ^ 2 * Real.log (n : ℝ))
    let t₃ : ℕ := Nat.ceil (c * 2 * (Real.exp 1) ^ 2 * (n : ℝ) * Real.log (n : ℝ))
    let q₂ : ℕ := Nat.ceil (2 * Real.logb 2 (n : ℝ)) + 1
    let q₃ : ℕ := singleEdgeQueryCount n
    have hqb : RandQueryBound (randGeneralAlg V hn c)
        (t₁ * 1 + n * degreeLevelCount n * (t₂ * q₂) + t₃ * q₃) := by
      unfold randGeneralAlg
      have h := combineRandAlgsFin_queryBound
        (μs := ![randGeneralAlg1 V hn c, randGeneralAlg2 V hn c, randGeneralAlg3 V hn c])
        (qs := ![t₁ * 1, ∑ _p : V × Fin (degreeLevelCount n), t₂ * q₂, t₃ * q₃]) (fun i => by
          fin_cases i
          · exact repeatRandAlg_queryBound _ (randPairAlg_queryBound V hn) t₁
          · exact combineRandAlgs_queryBound _ _ fun p : V × Fin (degreeLevelCount n) =>
              repeatRandAlg_queryBound _ (randStarSampleAlg_queryBound V p.1 _ _) t₂
          · exact repeatRandAlg_queryBound _ (randSparseSampleAlg_queryBound V _ _) t₃)
      have hsum : (∑ i : Fin 3,
          (![t₁ * 1, ∑ _p : V × Fin (degreeLevelCount n), t₂ * q₂, t₃ * q₃] : Fin 3 → ℕ) i) =
          t₁ * 1 + n * degreeLevelCount n * (t₂ * q₂) + t₃ * q₃ := by
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin, smul_eq_mul]
        rfl
      rwa [hsum] at h
    intro alg halg
    have hnum_le : (alg.numQueries : ℝ) ≤
        (t₁ : ℝ) + (n : ℝ) * (degreeLevelCount n : ℝ) * (t₂ : ℝ) * (q₂ : ℝ) +
          (t₃ : ℝ) * (q₃ : ℝ) := by
      have hle : (alg.numQueries : ℝ) ≤
          ((t₁ * 1 + n * degreeLevelCount n * (t₂ * q₂) + t₃ * q₃ : ℕ) : ℝ) := by
        exact_mod_cast hqb alg halg
      push_cast at hle
      linarith
    set L := Real.logb 2 (n : ℝ)
    have hL2_ge : L ≤ L ^ 2 := by
      calc L = L * 1 := (mul_one L).symm
        _ ≤ L * L := mul_le_mul_of_nonneg_left hL_ge1 (by linarith)
        _ = L ^ 2 := (sq L).symm
    have hL3_ge : L ^ 2 ≤ L ^ 3 := by
      calc L ^ 2 = L ^ 2 * 1 := (mul_one _).symm
        _ ≤ L ^ 2 * L := mul_le_mul_of_nonneg_left hL_ge1 (by positivity)
        _ = L ^ 3 := by ring
    have hL3_ge1 : L ≤ L ^ 3 := hL2_ge.trans hL3_ge
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have ht1_le : (t₁ : ℝ) ≤ 2 * c * (n : ℝ) * L := by
      have hc1 : (t₁ : ℝ) < c * ((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      push_cast at hc1
      have hnp1 :
          c * ((n : ℝ) + 1) * Real.log (n : ℝ) + 1 ≤ 2 * c * (n : ℝ) * Real.log (n : ℝ) := by
        have h1 : 1 ≤ c * Real.log (n : ℝ) := hcl_ge1
        have h2 : c * ((n : ℝ) + 1) * Real.log (n : ℝ) + c * Real.log (n : ℝ) =
            c * ((n : ℝ) + 2) * Real.log (n : ℝ) := by ring
        have h3 : c * ((n : ℝ) + 2) * Real.log (n : ℝ) ≤ c * (2 * (n : ℝ)) * Real.log (n : ℝ) := by
          gcongr; linarith
        linarith
      have h4 : 2 * c * (n : ℝ) * Real.log (n : ℝ) ≤ 2 * c * (n : ℝ) * L := by
        have : Real.log (n : ℝ) ≤ L := by linarith
        gcongr
      linarith
    have hd_le : (degreeLevelCount n : ℝ) ≤ 1.5 * L := by
      have hc1 : (degreeLevelCount n : ℝ) < L / 2 + 1 := Nat.ceil_lt_add_one (by positivity)
      linarith
    have ht2_le : (t₂ : ℝ) ≤ 22 * c * L := by
      have hc1 : (t₂ : ℝ) < c * 4 * (Real.exp 1) ^ 2 * Real.log (n : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h1 : c * 4 * (Real.exp 1) ^ 2 * Real.log (n : ℝ) ≤
          c * 30 * Real.log (n : ℝ) := by
        have : 4 * (Real.exp 1) ^ 2 ≤ 30 := by linarith
        have := mul_le_mul_of_nonneg_left this hc_pos.le
        have := mul_le_mul_of_nonneg_right this hlogn_pos.le
        linarith
      have h2 : c * 31 * Real.log (n : ℝ) ≤ 22 * c * L := by
        have := mul_le_mul_of_nonneg_left hlogn_le (show 0 ≤ 31 * c by positivity)
        linarith
      linarith
    have hq2_le : (q₂ : ℝ) ≤ 4 * L := by
      have hc1 : (Nat.ceil (2 * L) : ℝ) < 2 * L + 1 := Nat.ceil_lt_add_one (by positivity)
      have hq2_eq : (q₂ : ℝ) = (Nat.ceil (2 * L) : ℝ) + 1 := by
        simp only [q₂, L, Nat.cast_add, Nat.cast_one]
      linarith
    have ht3_le : (t₃ : ℝ) ≤ 12 * c * (n : ℝ) * L := by
      have hc1 : (t₃ : ℝ) < c * 2 * (Real.exp 1) ^ 2 * (n : ℝ) * Real.log (n : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h1 : c * 2 * (Real.exp 1) ^ 2 * (n : ℝ) * Real.log (n : ℝ) ≤
          c * 15 * (n : ℝ) * Real.log (n : ℝ) := by
        have : 2 * (Real.exp 1) ^ 2 ≤ 15 := by linarith
        have := mul_le_mul_of_nonneg_left this hc_pos.le
        have := mul_le_mul_of_nonneg_right this (show 0 ≤ (n : ℝ) * Real.log (n : ℝ) by positivity)
        linarith
      have h2 : 1 ≤ c * (n : ℝ) * Real.log (n : ℝ) := by
        calc (1 : ℝ) ≤ c * Real.log (n : ℝ) := hcl_ge1
          _ = c * 1 * Real.log (n : ℝ) := by ring
          _ ≤ c * (n : ℝ) * Real.log (n : ℝ) := by gcongr; linarith
      have h3 : c * 16 * (n : ℝ) * Real.log (n : ℝ) ≤ 12 * c * (n : ℝ) * L := by
        have := mul_le_mul_of_nonneg_left hlogn_le (show 0 ≤ 16 * c * (n : ℝ) by positivity)
        linarith
      linarith
    have hq3_le : (q₃ : ℝ) ≤ 19 * L := singleEdgeQueryCount_le_19_logb hn
    have hterm1 : (t₁ : ℝ) ≤ 2 * c * (n : ℝ) * L ^ 3 := by
      calc (t₁ : ℝ) ≤ 2 * c * (n : ℝ) * L := ht1_le
        _ ≤ 2 * c * (n : ℝ) * L ^ 3 := by gcongr
    have hterm2 : (n : ℝ) * (degreeLevelCount n : ℝ) * (t₂ : ℝ) * (q₂ : ℝ) ≤
        132 * c * (n : ℝ) * L ^ 3 := by
      have h1 : (degreeLevelCount n : ℝ) * (t₂ : ℝ) ≤ (1.5 * L) * (22 * c * L) := by gcongr
      have h2 : (degreeLevelCount n : ℝ) * (t₂ : ℝ) * (q₂ : ℝ) ≤
          (1.5 * L) * (22 * c * L) * (4 * L) := by gcongr
      calc (n : ℝ) * (degreeLevelCount n : ℝ) * (t₂ : ℝ) * (q₂ : ℝ)
          = (n : ℝ) * ((degreeLevelCount n : ℝ) * (t₂ : ℝ) * (q₂ : ℝ)) := by ring
        _ ≤ (n : ℝ) * ((1.5 * L) * (22 * c * L) * (4 * L)) :=
            mul_le_mul_of_nonneg_left h2 hn_pos.le
        _ = 132 * c * (n : ℝ) * L ^ 3 := by ring
    have hterm3 : (t₃ : ℝ) * (q₃ : ℝ) ≤ 228 * c * (n : ℝ) * L ^ 3 := by
      calc (t₃ : ℝ) * (q₃ : ℝ)
          ≤ (12 * c * (n : ℝ) * L) * (19 * L) := by gcongr
        _ = 228 * c * (n : ℝ) * L ^ 2 := by ring
        _ ≤ 228 * c * (n : ℝ) * L ^ 3 := by gcongr
    have hsum_coeff : 2 * c * (n : ℝ) * L ^ 3 + 132 * c * (n : ℝ) * L ^ 3 +
        228 * c * (n : ℝ) * L ^ 3 ≤ c * 500 * (n : ℝ) * L ^ 3 := by
      have : 0 ≤ c * (n : ℝ) * L ^ 3 := by positivity
      linarith
    linarith
  · rw [randFindsEdge_iff]
    intro G _
    by_cases hG_empty : G.edgeSet = ∅
    · have h0 : ((randGeneralAlg V hn c).toOuterMeasure
          {alg | ¬ FindsEdge G (alg.eval G)}).toReal = 0 :=
        combineRandAlgsFin_fail_zero_of_empty _ (randGeneralAlg_parts_zfp V hn c) hG_empty
      rw [h0]
      positivity
    · have hG_ne : G.edgeSet.Nonempty := Set.nonempty_iff_ne_empty.mpr hG_empty
      by_cases hm : (n : ℝ) / 2 < (G.edgeFinset.card : ℝ)
      · have hfail_le : ((randGeneralAlg V hn c).toOuterMeasure
            {alg | ¬ FindsEdge G (alg.eval G)}).toReal ≤
            ((randGeneralAlg1 V hn c).toOuterMeasure
              {alg | ¬ FindsEdge G (alg.eval G)}).toReal :=
          combineRandAlgsFin_fail_le _ (randGeneralAlg_parts_zfp V hn c) G 0
        refine hfail_le.trans ?_
        have hch_eq : (Nat.choose n 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
          rw [Nat.choose_two_right]
          have hdiv : 2 ∣ n * (n - 1) := by
            rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
            · rw [hk]; exact ⟨k * (k + k - 1), by ring⟩
            · rw [hk]; exact ⟨(2 * k + 1) * k, by rw [Nat.add_sub_cancel]; ring⟩
          rw [Nat.cast_div hdiv (by norm_num), Nat.cast_mul, Nat.cast_sub (by omega),
            Nat.cast_one, Nat.cast_ofNat]
        have hp1_le : 1 / ((n + 1 : ℕ) : ℝ) ≤
            (G.edgeFinset.card : ℝ) / (Nat.choose n 2 : ℝ) := by
          rw [hch_eq]
          have hnm1 : (0 : ℝ) < (n : ℝ) - 1 := by
            have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            linarith
          have hden_pos : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) / 2 := by positivity
          rw [div_le_div_iff₀ (by positivity) hden_pos]
          push_cast
          nlinarith
        refine repeatRandAlg_fail_le_rpow (randPairAlg_zeroFalsePositive V hn) hn
          (p := 1 / ((n + 1 : ℕ) : ℝ)) (by positivity)
          (by rw [div_le_one (by positivity)]; push_cast; linarith)
          (hp1_le.trans (randPairAlg_succ_prob V hn G)) ?_
        calc c * Real.log (n : ℝ) / (1 / ((n + 1 : ℕ) : ℝ))
            = c * ((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ) := by field_simp
          _ ≤ (Nat.ceil (c * ((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) : ℝ) := Nat.le_ceil _
      · push Not at hm
        by_cases hdeg : ∃ v : V, Real.sqrt (n : ℝ) ≤ (G.degree v : ℝ)
        · have hV_ne : (Finset.univ : Finset V).Nonempty :=
            Finset.univ_nonempty_iff.mpr
              (Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega))
          obtain ⟨v, _, hv_max⟩ := Finset.exists_max_image Finset.univ (fun u => G.degree u) hV_ne
          have hmax : ∀ u : V, G.degree u ≤ G.degree v := fun u => hv_max u (Finset.mem_univ u)
          have hd_sq : Real.sqrt (n : ℝ) ≤ (G.degree v : ℝ) := by
            rcases hdeg with ⟨w, hw⟩
            exact hw.trans (by exact_mod_cast hmax w)
          have hd_le_n : (G.degree v : ℝ) ≤ (n : ℝ) := by
            have : G.degree v ≤ n := (G.degree_lt_card_verts v).le
            exact_mod_cast this
          obtain ⟨i₀, hd'_lo, hd'_hi⟩ := exists_degreeGuess_sandwich hn hd_sq hd_le_n
          have hfail_le1 : ((randGeneralAlg V hn c).toOuterMeasure
              {alg | ¬ FindsEdge G (alg.eval G)}).toReal ≤
              ((randGeneralAlg2 V hn c).toOuterMeasure
                {alg | ¬ FindsEdge G (alg.eval G)}).toReal :=
            combineRandAlgsFin_fail_le _ (randGeneralAlg_parts_zfp V hn c) G 1
          refine hfail_le1.trans ?_
          unfold randGeneralAlg2
          refine (combineRandAlgs_fail_le _ (fun _ =>
            repeatRandAlg_zeroFalsePositive _ (randStarSampleAlg_zeroFalsePositive V _ _ _) _)
            G (v, i₀)).trans ?_
          have hp2_lt1 : 1 / (4 * (Real.exp 1) ^ 2) ≤ 1 := by
            rw [div_le_one (by positivity)]
            have : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
            nlinarith
          refine repeatRandAlg_fail_le_rpow (randStarSampleAlg_zeroFalsePositive V v _ _) hn
            (p := 1 / (4 * (Real.exp 1) ^ 2)) (by positivity) hp2_lt1
            (case2_single_trial_succ hn G hm v hmax hd_sq hd'_lo hd'_hi _ _ rfl) ?_
          calc c * Real.log (n : ℝ) / (1 / (4 * (Real.exp 1) ^ 2))
              = c * 4 * (Real.exp 1) ^ 2 * Real.log (n : ℝ) := by field_simp
            _ ≤ (Nat.ceil (c * 4 * (Real.exp 1) ^ 2 * Real.log (n : ℝ)) : ℝ) := Nat.le_ceil _
        · push Not at hdeg
          have hfail_le : ((randGeneralAlg V hn c).toOuterMeasure
              {alg | ¬ FindsEdge G (alg.eval G)}).toReal ≤
              ((randGeneralAlg3 V hn c).toOuterMeasure
                {alg | ¬ FindsEdge G (alg.eval G)}).toReal :=
            combineRandAlgsFin_fail_le _ (randGeneralAlg_parts_zfp V hn c) G 2
          refine hfail_le.trans ?_
          have hp3_le1 : 1 / (2 * (Real.exp 1) ^ 2 * (n : ℝ)) ≤ 1 := by
            rw [div_le_one (by positivity)]
            have : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
            have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            nlinarith
          refine repeatRandAlg_fail_le_rpow (randSparseSampleAlg_zeroFalsePositive V _ _) hn
            (p := 1 / (2 * (Real.exp 1) ^ 2 * (n : ℝ))) (by positivity) hp3_le1
            (case3_single_trial_succ hn G hG_ne hm hdeg _ _ rfl) ?_
          calc c * Real.log (n : ℝ) / (1 / (2 * (Real.exp 1) ^ 2 * (n : ℝ)))
              = c * 2 * (Real.exp 1) ^ 2 * (n : ℝ) * Real.log (n : ℝ) := by field_simp
            _ ≤ (Nat.ceil (c * 2 * (Real.exp 1) ^ 2 * (n : ℝ) * Real.log (n : ℝ)) : ℝ) :=
                Nat.le_ceil _

private lemma counterexample_rand_general_small_c_aux (n : ℕ) (hn_eq : n = 2 ^ 23) :
    2 ≤ n ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (μ : RandNonAdaptiveAlg (Fin n) (Option (Sym2 (Fin n)))),
        (∀ alg ∈ μ.support,
          (alg.numQueries : ℝ) ≤ c * 500 * (n : ℝ) * (Real.logb 2 (n : ℝ)) ^ 3) →
        ¬ RandFindsEdge μ Set.univ ((n : ℝ) ^ (-c)) := by
  have hn_val : n = 8388608 := by rw [hn_eq]; norm_num
  have hn_ge2 : 2 ≤ n := by omega
  let c : ℝ := 1 / (1000 * (n : ℝ) * (23 : ℝ) ^ 3)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  refine ⟨hn_ge2, c, by positivity, fun μ hq hsolve => ?_⟩
  have hn_real : (n : ℝ) = (2 : ℝ) ^ (23 : ℕ) := by rw [hn_eq]; norm_num
  have hlog : Real.logb 2 (n : ℝ) = 23 := by
    rw [hn_real, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
    norm_cast
  have hq0 : RandQueryBound μ 0 := by
    intro alg halg
    have hle := hq alg halg
    rw [hlog] at hle
    have hlt1 : (alg.numQueries : ℝ) < 1 := by
      have hc_mul : c * 500 * (n : ℝ) * (23 : ℝ) ^ 3 = 1 / 2 := by
        dsimp only [c]; field_simp [hn_pos.ne']; norm_num
      linarith
    have : alg.numQueries < 1 := by exact_mod_cast hlt1
    omega
  have herr := zero_query_rand_max_error_ge (V := Fin n) (Family := Set.univ)
    trivial (fun _ _ => trivial) μ hq0 hsolve
  rw [Fintype.card_fin] at herr
  have hlog_n : Real.log (n : ℝ) = 23 * Real.log 2 := by
    rw [hn_real, Real.log_pow]; norm_num
  have hlog2_gt : (0.693 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hln_gt : (15 : ℝ) < Real.log (n : ℝ) := by rw [hlog_n]; linarith
  set x : ℝ := c * Real.log (n : ℝ)
  have hx_gt : 15 / (13000000 * (n : ℝ)) < x := by
    have hc_gt : 1 / (13000000 * (n : ℝ)) < c := by
      dsimp only [c]
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have : (1000 : ℝ) * (23 : ℝ) ^ 3 < 13000000 := by norm_num
      nlinarith
    calc 15 / (13000000 * (n : ℝ))
        = (1 / (13000000 * (n : ℝ))) * 15 := by ring
      _ < c * Real.log (n : ℝ) := by gcongr
  have hx_pos : 0 < x := lt_trans (by positivity) hx_gt
  have hx_lt1 : x < 1 := by
    have hlog2_lt : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have hln_lt : Real.log (n : ℝ) < 23 := by rw [hlog_n]; linarith
    have hc_lt : c < 1 / 23 := by
      dsimp only [c]
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      nlinarith
    calc x = c * Real.log (n : ℝ) := rfl
      _ < (1 / 23) * 23 := by gcongr
      _ = 1 := by norm_num
  have hexp_bound : (n : ℝ) ^ (-c) ≤ 1 / (1 + x) := by
    rw [Real.rpow_def_of_pos hn_pos, show Real.log (n : ℝ) * -c = -x by ring,
      Real.exp_neg, one_div]
    exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp x])
  have hch_ge : (n : ℝ) ^ 2 / 4 ≤ ((Nat.choose n 2 + 1 : ℕ) : ℝ) := by
    have hch_nat : Nat.choose n 2 = n * (n - 1) / 2 := Nat.choose_two_right n
    have h4 : n * n ≤ 4 * (Nat.choose n 2 + 1) := by
      rw [hch_nat]
      have : n * (n - 1) = n * n - n := by rw [Nat.mul_sub, mul_one]
      have hdiv : n * n ≤ 2 * (n * (n - 1) / 2) + n + 1 := by omega
      have hnn : 2 * n ≤ n * n := by
        calc 2 * n ≤ 2 * n := le_rfl
          _ ≤ n * n := Nat.mul_le_mul_right n hn_ge2
      omega
    have h4R : (n : ℝ) ^ 2 ≤ 4 * ((Nat.choose n 2 + 1 : ℕ) : ℝ) := by
      have h4' : n ^ 2 ≤ 4 * (Nat.choose n 2 + 1) := by rwa [sq]
      exact_mod_cast h4'
    linarith
  have hy_le : 1 / ((Nat.choose n 2 + 1 : ℕ) : ℝ) ≤ 4 / (n : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hkey : 4 / (n : ℝ) ^ 2 * (1 + x) < x := by
    have h1 : 4 / (n : ℝ) ^ 2 * (1 + x) < 8 / (n : ℝ) ^ 2 := by
      calc 4 / (n : ℝ) ^ 2 * (1 + x)
          < 4 / (n : ℝ) ^ 2 * 2 := by
            exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
        _ = 8 / (n : ℝ) ^ 2 := by ring
    have h2 : 8 / (n : ℝ) ^ 2 < 15 / (13000000 * (n : ℝ)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hn_big : (8000000 : ℝ) < (n : ℝ) := by rw [hn_val]; norm_num
      nlinarith
    linarith
  have hinv_lt : 1 / (1 + x) < 1 - 1 / ((Nat.choose n 2 + 1 : ℕ) : ℝ) := by
    have hsub : 1 - 4 / (n : ℝ) ^ 2 ≤ 1 - 1 / ((Nat.choose n 2 + 1 : ℕ) : ℝ) := by linarith
    have h1 : 1 / (1 + x) < 1 - 4 / (n : ℝ) ^ 2 := by
      rw [div_lt_iff₀ (by linarith)]
      linarith
    linarith
  linarith

/-- Counterexample (see `## Formalization Notes`): the literal statement of Lemma
`\label{thm:URgeneral}` (`main.tex:469-471`) quantifying over all `c > 0` without `c ≥ 1 / ln n`
fails for `V = Fin (2 ^ 23)` and `c = 1 / (1000 * 2^23 * 23^3)`, where the query budget is
`1/2 < 1` (forcing `0` queries), yet `n^(-c) < 1 - 1 / (C(n, 2) + 1)`. -/
theorem counterexample_rand_general_small_c :
    ∃ (n : ℕ) (_ : 2 ≤ n) (c : ℝ), 0 < c ∧
      ∀ (μ : RandNonAdaptiveAlg (Fin n) (Option (Sym2 (Fin n)))),
        (∀ alg ∈ μ.support, (alg.numQueries : ℝ) ≤ c * 500 * (n : ℝ) * (Real.logb 2 (n : ℝ)) ^ 3) →
        ¬ RandFindsEdge μ Set.univ ((n : ℝ) ^ (-c)) := by
  obtain ⟨hn2, c, hc, h⟩ := counterexample_rand_general_small_c_aux (2 ^ 23) rfl
  exact ⟨2 ^ 23, hn2, c, hc, h⟩

end GeneralRandomizedUpper

end Papers.arxiv_2207_02344
