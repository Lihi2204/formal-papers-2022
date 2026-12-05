/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. -R. Chazottes, P. Collet, S. Méléard,
   "Large population limit of the spectrum of killed birth-and-death processes",
   arXiv:2204.10748, https://arxiv.org/abs/2204.10748, DOI:
   https://doi.org/10.1016/j.jfa.2023.110092. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.MinimalTransition
public import Papers.arxiv_2204_10748.KilledSemigroup

import PaperLib.Probability.MarkovProcess.KolmogorovForward
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Killed Birth-and-Death CTMC Sample-Path Semigroup and $L^2(\nu^{(K)})$ Extension

This module formalizes Proposition 1 of Chazottes–Collet–Méléard (`arXiv:2204.10748v1`,
Section 1.3, lines 309–335) via the continuous-time birth-and-death Markov chain sample-path law on
`ProbabilityTheory.CTMCPath ℕ+`:

* The killed birth-and-death $Q$-matrix `BirthDeathRates.killedBDQMatrix` on $\mathbb{Z}_{>0}$,
  with cemetery rate, $\pi^{(K)}$-detailed balance, and finite column support;
* Feller non-explosion `BirthDeathRates.ae_jumpSeqExplosionTime_eq_top` using
  $\sum_{n \ge 1} (\lambda_n^{(K)} \pi_n^{(K)})^{-1} = \infty$;
* Detailed balance `BirthDeathRates.transProb_detailedBalance` for minimal transition
  probabilities $P_t^{(K)}(x, y)$;
* The sample-path contraction semigroup `BirthDeathRates.killedSemigroupLinfty` on
  $\ell^\infty(\mathbb{Z}_{>0}; \mathbb{C})$ and its series representation;
* Canonical dense embeddings `BirthDeathRates.linftyToPi` and `BirthDeathRates.linftyToQsd`,
  identification with `BirthDeathRates.killedSemigroupOp`, and Proposition 1
  (`BirthDeathRates.proposition_one`).

## Main declarations

* `Papers.«arxiv-2204.10748».BirthDeathRates.killedBDQMatrix`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.ae_jumpSeqExplosionTime_eq_top`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.transProb_detailedBalance`
* `Papers.«arxiv-2204.10748».BirthDeathRates.killedSemigroupLinfty`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.linftyToPi`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.linftyToQsd`
* `Papers.«arxiv-2204.10748».BirthDeathRates.killedSemigroupOp_linftyToPi`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.norm_linftyToQsd_killedSemigroupLinfty_le`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.killedSemigroupQsd_linftyToQsd`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.proposition_one`

## Source correspondence

* Section 1.3 (lines 309–335): `BirthDeathRates.killedBDQMatrix`,
  `BirthDeathRates.ae_jumpSeqExplosionTime_eq_top`, `BirthDeathRates.killedSemigroupLinfty`,
  `BirthDeathRates.linftyToQsd`, `BirthDeathRates.killedSemigroupOp_linftyToPi`,
  `BirthDeathRates.killedSemigroupQsd_linftyToQsd`, `BirthDeathRates.proposition_one`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped ENNReal InnerProductSpace NNReal
open scoped Papers.arxiv_2204_10748

namespace Papers.arxiv_2204_10748

section LocalHelpers

private lemma one_lt_add_oneC (n : ℕ+) : (1 : ℕ+) < n + 1 :=
  Subtype.coe_lt_coe.mp (Nat.lt_succ_of_le n.pos)

private lemma pnat_add_one_sub_oneC (n : ℕ+) : (n + 1) - 1 = n := PNat.eq <| by
  simp only [PNat.sub_coe, one_lt_add_oneC n, ↓reduceIte, PNat.add_coe, PNat.val_ofNat]; omega

private lemma pnat_sub_one_add_oneC {n : ℕ+} (hn : 1 < n) : (n - 1) + 1 = n := PNat.eq <| by
  have : 1 < (n : ℕ) := hn
  simp only [PNat.add_coe, PNat.sub_coe, hn, ↓reduceIte, PNat.val_ofNat]; omega

private lemma pnat_add_one_ne_self (n : ℕ+) : n + 1 ≠ n :=
  (Subtype.coe_lt_coe.mp (Nat.lt_succ_self (n : ℕ)) : n < n + 1).ne'

private lemma pnat_sub_one_ne_self {n : ℕ+} (hn : 1 < n) : n - 1 ≠ n := fun h ↦ by
  have hlt : (n - 1 : ℕ+) < n := Subtype.coe_lt_coe.mp <| by
    change ((n - 1 : ℕ+) : ℕ) < (n : ℕ)
    simp only [PNat.sub_coe, hn, ↓reduceIte, PNat.val_ofNat]; have : 1 < (n : ℕ) := hn; omega
  exact hlt.ne h

private lemma pnat_sub_one_ne_add_one {n : ℕ+} (hn : 1 < n) : n - 1 ≠ n + 1 := fun h ↦ by
  have h1 := congrArg (· + 1) h; rw [pnat_sub_one_add_oneC hn] at h1
  have h2 := congrArg PNat.val h1; change (n : ℕ) = (n : ℕ) + 1 + 1 at h2; omega

private lemma memℓp_two_iff_summable_norm_sqC {f : ℕ+ → ℂ} :
    Memℓp f 2 ↔ Summable (fun n : ℕ+ ↦ ‖f n‖ ^ 2) := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]

private def pnatOfNatC (k : ℕ) : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩

private def natEquivPNatC : ℕ ≃ ℕ+ where
  toFun := pnatOfNatC
  invFun n := (n : ℕ) - 1
  left_inv k := by simp [pnatOfNatC]
  right_inv n := PNat.eq (Nat.sub_add_cancel n.pos)

private lemma summable_pnat_iff_natC {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {f : ℕ+ → E} : Summable f ↔ Summable (fun k : ℕ ↦ f (pnatOfNatC k)) :=
  (natEquivPNatC.summable_iff (f := f)).symm

private lemma mem_pnatPrefixFinset_iff (N : ℕ) (n : ℕ+) :
    n ∈ (Finset.range N).image pnatOfNatC ↔ (n : ℕ) ≤ N := by
  simp only [Finset.mem_image, Finset.mem_range]
  exact ⟨fun ⟨k, _, h⟩ ↦ h ▸ by change k + 1 ≤ N; omega,
    fun hn ↦ ⟨(n : ℕ) - 1, by have := n.pos; omega, PNat.eq (Nat.sub_add_cancel n.pos)⟩⟩

end LocalHelpers

namespace BirthDeathRates

local instance instMeasurableSingletonOptionPNat : MeasurableSingletonClass (Option ℕ+) :=
  ⟨fun y ↦ by
    cases y with
    | none => exact Option.measurableSet_none
    | some m =>
      simpa using Option.measurableEmbedding_some.measurableSet_image.mpr
        (measurableSet_singleton m)⟩

variable (R : BirthDeathRates)

/-! ### 1. Killed Birth-and-Death Q-Matrix -/

section KilledQMatrix

private lemma indicator_killedBD_raw (K n : ℕ+) :
    Set.indicator {n}ᶜ (fun m ↦ if m = n then -(R.lambdaRate K n + R.muRate K n)
        else if m = n + 1 then R.lambdaRate K n
        else if 1 < n ∧ m = n - 1 then R.muRate K n else 0) = fun m : ℕ+ ↦
      (if m = n + 1 then R.lambdaRate K n else 0) +
        (if 1 < n ∧ m = n - 1 then R.muRate K n else 0) := by
  ext m; by_cases hmn : m = n
  · subst hmn
    have h2 : ¬ (1 < m ∧ m = m - 1) := fun ⟨hm1, h⟩ ↦ pnat_sub_one_ne_self hm1 h.symm
    simp [(pnat_add_one_ne_self m).symm, h2]
  · simp only [Set.indicator_apply, Set.mem_compl_iff, Set.mem_singleton_iff, hmn,
      not_false_eq_true, ↓reduceIte]
    by_cases h1 : m = n + 1
    · subst h1
      have h2 : ¬ (1 < n ∧ n + 1 = n - 1) := fun ⟨hn1, h⟩ ↦ pnat_sub_one_ne_add_one hn1 h.symm
      simp [h2]
    · simp [h1]

/-- The killed continuous-time birth-and-death $Q$-matrix on $\mathbb{Z}_{>0}$ with birth rates
$\lambda_n^{(K)}$, death rates $\mu_n^{(K)}$, and killing rate $\mu_1^{(K)}$ at state $1$. -/
def killedBDQMatrix (K : ℕ+) : QMatrix ℕ+ where
  rate n m :=
    if m = n then -(R.lambdaRate K n + R.muRate K n)
    else if m = n + 1 then R.lambdaRate K n
    else if 1 < n ∧ m = n - 1 then R.muRate K n else 0
  nonneg_offDiag n m hnm := by
    rw [ite_eq_right hnm.symm]; split_ifs
    exacts [(R.lambdaRate_pos K n).le, (R.muRate_pos K n).le, le_rfl]
  diag_nonpos n := by
    rw [ite_eq_left rfl]; linarith [R.lambdaRate_pos K n, R.muRate_pos K n]
  summable_offDiag n := by
    refine summable_of_ne_finset_zero (s := ({n + 1, n - 1} : Finset ℕ+)) fun m hm ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    by_cases hmn : m = n <;> simp [hmn, hm.1, hm.2]
  subconservative n := by
    have hs1 := (hasSum_ite_eq (n + 1) (R.lambdaRate K n)).summable
    have hs2 : Summable (fun m : ℕ+ ↦ if 1 < n ∧ m = n - 1 then R.muRate K n else 0) := by
      by_cases hn1 : 1 < n
      · simpa only [hn1, true_and] using (hasSum_ite_eq (n - 1) (R.muRate K n)).summable
      · simp [hn1]
    rw [R.indicator_killedBD_raw K n, hs1.tsum_add hs2, tsum_ite_eq, ite_eq_left rfl]
    by_cases hn1 : 1 < n
    · simp only [hn1, true_and, tsum_ite_eq]; linarith
    · simp only [hn1, false_and, ↓reduceIte, tsum_zero, add_zero, neg_neg]
      linarith [R.muRate_pos K n]

lemma killedBDQMatrix_apply (K n m : ℕ+) :
    (R.killedBDQMatrix K) n m =
      if m = n then -(R.lambdaRate K n + R.muRate K n)
      else if m = n + 1 then R.lambdaRate K n
      else if 1 < n ∧ m = n - 1 then R.muRate K n else 0 := by rfl

private lemma indicator_killedBDQMatrix (K n : ℕ+) :
    Set.indicator {n}ᶜ (fun m ↦ (R.killedBDQMatrix K).rate n m) = fun m : ℕ+ ↦
      (if m = n + 1 then R.lambdaRate K n else 0) +
        (if 1 < n ∧ m = n - 1 then R.muRate K n else 0) := by
  have h : (fun m ↦ (R.killedBDQMatrix K).rate n m) = fun m ↦
      if m = n then -(R.lambdaRate K n + R.muRate K n)
      else if m = n + 1 then R.lambdaRate K n
      else if 1 < n ∧ m = n - 1 then R.muRate K n else 0 := rfl
  rw [h, R.indicator_killedBD_raw K n]

@[grind =]
lemma killedBDQMatrix_totalRate (K n : ℕ+) :
    (R.killedBDQMatrix K).totalRate n = R.lambdaRate K n + R.muRate K n := by
  simp [QMatrix.totalRate_apply, killedBDQMatrix_apply]

lemma killedBDQMatrix_totalRate_pos (K n : ℕ+) : 0 < (R.killedBDQMatrix K).totalRate n := by
  rw [R.killedBDQMatrix_totalRate]; exact add_pos (R.lambdaRate_pos K n) (R.muRate_pos K n)

@[grind =]
lemma killedBDQMatrix_cemeteryRate_one (K : ℕ+) :
    (R.killedBDQMatrix K).cemeteryRate 1 = R.muRate K 1 := by
  rw [QMatrix.cemeteryRate_apply, R.killedBDQMatrix_totalRate,
    show Set.indicator {(1 : ℕ+)}ᶜ (fun m ↦ (R.killedBDQMatrix K).rate 1 m) =
      fun m ↦ if m = 2 then R.lambdaRate K 1 else 0 from by
      rw [R.indicator_killedBDQMatrix K 1]; ext m
      rw [show (1 + 1 : ℕ+) = 2 from rfl]; simp,
    tsum_ite_eq]
  ring

@[grind =]
lemma killedBDQMatrix_cemeteryRate_of_one_lt (K : ℕ+) {n : ℕ+} (hn : 1 < n) :
    (R.killedBDQMatrix K).cemeteryRate n = 0 := by
  rw [QMatrix.cemeteryRate_apply, R.killedBDQMatrix_totalRate,
    show Set.indicator {n}ᶜ (fun m ↦ (R.killedBDQMatrix K).rate n m) = fun m ↦
      (if m = n + 1 then R.lambdaRate K n else 0) +
        (if m = n - 1 then R.muRate K n else 0) from by
      rw [R.indicator_killedBDQMatrix K n]; ext m; simp [hn],
    (hasSum_ite_eq (n + 1) _).summable.tsum_add (hasSum_ite_eq (n - 1) _).summable,
    tsum_ite_eq, tsum_ite_eq]
  ring

private lemma pnat_pred_eq_iff (n m : ℕ+) : (1 < n ∧ m = n - 1) ↔ n = m + 1 :=
  ⟨fun ⟨hn1, hm⟩ ↦ hm ▸ (pnat_sub_one_add_oneC hn1).symm,
   fun h ↦ h ▸ ⟨one_lt_add_oneC m, (pnat_add_one_sub_oneC m).symm⟩⟩

/-- Detailed balance of `R.killedBDQMatrix K` with respect to `R.piWeight K`. -/
theorem killedBDQMatrix_detailedBalance (K n m : ℕ+) :
    R.piWeight K n * (R.killedBDQMatrix K) n m = R.piWeight K m * (R.killedBDQMatrix K) m n := by
  simp only [killedBDQMatrix_apply, pnat_pred_eq_iff]
  by_cases hmn : m = n
  · subst hmn; simp
  · by_cases h1 : m = n + 1
    · subst h1
      have hne : n ≠ n + 1 + 1 := fun h ↦ by
        have := congrArg PNat.val h; change (n : ℕ) = (n : ℕ) + 1 + 1 at this; omega
      simp [hmn, Ne.symm hmn, hne, mul_comm (R.piWeight K n), mul_comm (R.piWeight K (n + 1)),
        R.lambdaRate_mul_piWeight K n]
    · by_cases h2 : n = m + 1
      · subst h2; simp [hmn, Ne.symm hmn, h1, mul_comm (R.piWeight K m),
          mul_comm (R.piWeight K (m + 1)), R.lambdaRate_mul_piWeight K m]
      · simp [hmn, Ne.symm hmn, h1, h2]

/-- Each column `w ↦ (R.killedBDQMatrix K) w m` has finite support (at most `{m, m + 1, m - 1}`).
-/
theorem killedBDQMatrix_finite_col_support (K m : ℕ+) :
    {w : ℕ+ | (R.killedBDQMatrix K) w m ≠ 0}.Finite := by
  refine (({m, m + 1, m - 1} : Finset ℕ+).finite_toSet).subset fun w hw ↦ ?_
  simp only [Set.mem_ofPred_eq, killedBDQMatrix_apply, pnat_pred_eq_iff] at hw
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
  by_cases hmw : m = w
  · exact Or.inl hmw.symm
  · by_cases h1 : m = w + 1
    · exact Or.inr (Or.inr (by rw [h1, pnat_add_one_sub_oneC]))
    · by_cases h2 : w = m + 1
      · exact Or.inr (Or.inl h2)
      · simp [hmw, h1, h2] at hw

end KilledQMatrix

/-! ### 2. Non-Explosion of the Jump Chain (Feller Criterion) -/

section NonExplosion

private def eNeg (x : ℝ≥0∞) : ℝ≥0∞ :=
  if x = ⊤ then 0 else ENNReal.ofReal (Real.exp (-x.toReal))

private lemma eNeg_top : eNeg ⊤ = 0 := ite_eq_left rfl

private lemma eNeg_of_ne_top {x : ℝ≥0∞} (hx : x ≠ ⊤) :
    eNeg x = ENNReal.ofReal (Real.exp (-x.toReal)) := ite_eq_right hx

private lemma eNeg_le_one (x : ℝ≥0∞) : eNeg x ≤ 1 := by
  by_cases hx : x = ⊤
  · simp [hx, eNeg_top]
  · rw [eNeg_of_ne_top hx, ENNReal.ofReal_le_one, Real.exp_le_one_iff]
    exact neg_nonpos.mpr ENNReal.toReal_nonneg

private lemma eNeg_eq_zero_iff (x : ℝ≥0∞) : eNeg x = 0 ↔ x = ⊤ := by
  by_cases hx : x = ⊤ <;> simp [hx, eNeg_top, eNeg_of_ne_top, Real.exp_pos]

private lemma eNeg_antitone : Antitone eNeg := fun x y hxy ↦ by
  by_cases hy : y = ⊤
  · subst hy; simp [eNeg_top]
  · rw [eNeg_of_ne_top (ne_top_of_le_ne_top hy hxy), eNeg_of_ne_top hy]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg (ENNReal.toReal_mono hy hxy)))

private lemma eNeg_add (a b : ℝ≥0∞) : eNeg (a + b) = eNeg a * eNeg b := by
  by_cases ha : a = ⊤
  · subst ha; simp [eNeg_top]
  · by_cases hb : b = ⊤
    · subst hb; simp [eNeg_top]
    · rw [eNeg_of_ne_top (ENNReal.add_ne_top.mpr ⟨ha, hb⟩), eNeg_of_ne_top ha, eNeg_of_ne_top hb,
        ENNReal.toReal_add ha hb, neg_add_rev, add_comm (-b.toReal), Real.exp_add,
        ENNReal.ofReal_mul (Real.exp_nonneg _)]

private lemma measurable_eNeg : Measurable eNeg :=
  Measurable.ite (measurableSet_singleton ⊤) measurable_const <|
    ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp (measurable_neg.comp ENNReal.measurable_toReal))

private lemma lintegral_eNeg_holdMeasure (Q : QMatrix ℕ+) {n : ℕ+} (hq : 0 < Q.totalRate n) :
    ∫⁻ t, eNeg t ∂(Q.holdMeasure (some n)) =
      ENNReal.ofReal (Q.totalRate n / (1 + Q.totalRate n)) := by
  rw [Q.holdMeasure_of_totalRate_pos hq, lintegral_map measurable_eNeg ENNReal.measurable_ofReal]
  have hae : (fun r : ℝ ↦ eNeg (ENNReal.ofReal r)) =ᵐ[expMeasure (Q.totalRate n)]
      fun r : ℝ ↦ ENNReal.ofReal (Real.exp (-r)) := by
    filter_upwards [ae_pos_expMeasure (Q.totalRate n)] with r hr
    rw [eNeg_of_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr.le]
  have hint : Integrable (fun r : ℝ ↦ Real.exp (-r)) (expMeasure (Q.totalRate n)) := by
    simpa only [neg_one_mul] using
      (integrable_exp_mul_expMeasure_iff hq (t := -1)).mpr (by linarith)
  have hmgf : ∫ r : ℝ, Real.exp (-r) ∂(expMeasure (Q.totalRate n)) =
      Q.totalRate n / (1 + Q.totalRate n) := by
    simpa [mgf, neg_one_mul, sub_neg_eq_add, add_comm] using
      mgf_id_expMeasure hq (t := -1) (by linarith)
  rw [lintegral_congr_ae hae,
    ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ (Real.exp_pos _).le), hmgf]

private def uENN (Q : QMatrix ℕ+) (N : ℕ) (x : Option ℕ+) : ℝ≥0∞ :=
  ∫⁻ h, eNeg (jumpSeqJumpTime h N) ∂(Q.jumpSeqLaw x)

private lemma measurable_jumpSeqJumpTimeC (N : ℕ) :
    Measurable (fun h : ℕ → ℝ≥0∞ × Option ℕ+ ↦ jumpSeqJumpTime h N) := by
  induction N with
  | zero => simp_rw [jumpSeqJumpTime_zero]; exact measurable_const
  | succ N ih =>
    simp_rw [jumpSeqJumpTime_succ]; exact ih.add (measurable_fst.comp (measurable_pi_apply _))

private lemma jumpSeqJumpTime_eq_sum (N : ℕ) (h : ℕ → ℝ≥0∞ × Option ℕ+) :
    jumpSeqJumpTime h N = ∑ k ∈ Finset.range N, (h (k + 1)).1 := by
  induction N with
  | zero => simp [jumpSeqJumpTime_zero]
  | succ N ih => rw [jumpSeqJumpTime_succ, ih, Finset.sum_range_succ]

private lemma jumpSeqJumpTime_succ_shift (N : ℕ) (h : ℕ → ℝ≥0∞ × Option ℕ+) :
    jumpSeqJumpTime h (N + 1) = (h 1).1 + jumpSeqJumpTime (TauCeti.Probability.shift _ h) N := by
  induction N with
  | zero => simp [jumpSeqJumpTime_zero, jumpSeqJumpTime_succ]
  | succ N ih => rw [jumpSeqJumpTime_succ, ih, jumpSeqJumpTime_succ, add_assoc]; rfl

private lemma uENN_le_one (Q : QMatrix ℕ+) (N : ℕ) (x : Option ℕ+) : uENN Q N x ≤ 1 :=
  (lintegral_mono fun _ ↦ eNeg_le_one _).trans_eq (by simp)

private lemma uENN_none_of_pos (Q : QMatrix ℕ+) {N : ℕ} (hN : 0 < N) : uENN Q N none = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have hae1 : ∀ᵐ h ∂(Q.jumpSeqLaw none), (h 1).1 = ⊤ := by
    have hm1 : Measurable (fun h : ℕ → ℝ≥0∞ × Option ℕ+ ↦ h 1) := measurable_pi_apply 1
    have hset : MeasurableSet (({⊤}ᶜ : Set ℝ≥0∞) ×ˢ (Set.univ : Set (Option ℕ+))) :=
      (measurableSet_singleton (⊤ : ℝ≥0∞)).compl.prod MeasurableSet.univ
    rw [ae_iff, show {h : ℕ → ℝ≥0∞ × Option ℕ+ | ¬ (h 1).1 = ⊤} =
        (fun h ↦ h 1) ⁻¹' (({⊤}ᶜ : Set ℝ≥0∞) ×ˢ Set.univ) from by ext h; simp,
      ← Measure.map_apply hm1 hset, QMatrix.jumpSeqLaw_def,
      Measure.markovChainLaw_map_eval (Measure.dirac (0, none)) Q.jumpHoldKernel 1, pow_one,
      Measure.dirac_bind (Kernel.measurable _), Q.jumpHoldKernel_apply, Measure.prod_prod,
      Q.holdMeasure_none, Measure.dirac_apply' _ (measurableSet_singleton ⊤).compl]
    simp
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [hae1] with h h1
  have htop : jumpSeqJumpTime h (m + 1) = ⊤ := top_le_iff.mp <| by
    have := jumpSeqJumpTime_mono h (Nat.succ_le_succ (Nat.zero_le m))
    rwa [jumpSeqJumpTime_succ, jumpSeqJumpTime_zero, zero_add, h1] at this
  change eNeg (jumpSeqJumpTime h (m + 1)) = 0; rw [htop, eNeg_top]

private lemma uENN_markovChainKernel (Q : QMatrix ℕ+) (N : ℕ) (p : ℝ≥0∞ × Option ℕ+) :
    ∫⁻ g, eNeg (jumpSeqJumpTime g N) ∂(Q.jumpHoldKernel.markovChainKernel p) = uENN Q N p.2 := by
  let τ := TauCeti.Probability.shift (ℝ≥0∞ × Option ℕ+)
  let φ : (ℕ → ℝ≥0∞ × Option ℕ+) → ℝ≥0∞ := fun g ↦ eNeg (∑ k ∈ Finset.range N, (g k).1)
  have hτ : Measurable τ := measurable_shift_iterate 1
  have hφ : Measurable φ := measurable_eNeg.comp
    (Finset.measurable_sum _ fun k _ ↦ measurable_fst.comp (measurable_pi_apply k))
  have hcomp : (fun g ↦ eNeg (jumpSeqJumpTime g N)) = φ ∘ τ := by
    funext g; simp [φ, τ, jumpSeqJumpTime_eq_sum, TauCeti.Probability.shift_apply]
  have hshift : ∀ q : ℝ≥0∞ × Option ℕ+,
      (markovChainLaw (Measure.dirac q) Q.jumpHoldKernel).map τ =
        markovChainLaw (Q.jumpHoldKernel q) Q.jumpHoldKernel := fun q ↦ by
    have h := Measure.markovChainLaw_map_shift_iterate (Measure.dirac q) Q.jumpHoldKernel 1
    rwa [pow_one, Measure.dirac_bind (Kernel.measurable _)] at h
  change ∫⁻ g, (fun g ↦ eNeg (jumpSeqJumpTime g N)) g ∂(Q.jumpHoldKernel.markovChainKernel p) = _
  rw [hcomp]; change ∫⁻ g, φ (τ g) ∂(Q.jumpHoldKernel.markovChainKernel p) = _
  rw [← lintegral_map hφ hτ, Kernel.markovChainKernel_apply, hshift p,
    show Q.jumpHoldKernel p = Q.jumpHoldKernel (0, p.2) by simp [Q.jumpHoldKernel_apply],
    ← hshift (0, p.2), lintegral_map hφ hτ, ← QMatrix.jumpSeqLaw_def]
  change ∫⁻ g, (φ ∘ τ) g ∂(Q.jumpSeqLaw p.2) = _; rw [← hcomp]; rfl

private lemma uENN_succ_eq (Q : QMatrix ℕ+) (N : ℕ) (n : ℕ+) :
    uENN Q (N + 1) (some n) = (∫⁻ t, eNeg t ∂(Q.holdMeasure (some n))) *
      ∫⁻ y, uENN Q N y ∂(Q.jumpStateMeasure (some n)) := by
  let τ := TauCeti.Probability.shift (ℝ≥0∞ × Option ℕ+)
  have hpref : Measurable (fun h : ℕ → ℝ≥0∞ × Option ℕ+ ↦ fun i : Fin 2 ↦ h i.1) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  have hjoint : Measurable (fun h : ℕ → ℝ≥0∞ × Option ℕ+ ↦ (fun i : Fin 2 ↦ h i.1, τ h)) :=
    hpref.prodMk (measurable_shift_iterate 1)
  let F : (Fin 2 → ℝ≥0∞ × Option ℕ+) × (ℕ → ℝ≥0∞ × Option ℕ+) → ℝ≥0∞ :=
    fun q ↦ eNeg (q.1 (Fin.last 1)).1 * eNeg (jumpSeqJumpTime q.2 N)
  have hF : Measurable F :=
    (measurable_eNeg.comp (measurable_fst.comp
      ((measurable_pi_apply (Fin.last 1)).comp measurable_fst))).mul
      ((measurable_eNeg.comp (measurable_jumpSeqJumpTimeC N)).comp measurable_snd)
  have heq_fn : (fun h : ℕ → ℝ≥0∞ × Option ℕ+ ↦ eNeg (jumpSeqJumpTime h (N + 1))) =
      fun h ↦ F (fun i : Fin 2 ↦ h i.1, τ h) := funext fun h ↦ by
    simp only [F, Fin.last, τ]; rw [jumpSeqJumpTime_succ_shift, eNeg_add]
  have hmap' : (Q.jumpSeqLaw (some n)).map (fun h ↦ (fun i : Fin 2 ↦ h i.1, τ h)) =
      ((Q.jumpSeqLaw (some n)).map fun h (i : Fin 2) ↦ h i.1) ⊗ₘ
        Q.jumpHoldKernel.markovChainKernel.comap (fun w : Fin 2 → _ ↦ w (Fin.last 1))
          (measurable_pi_apply (Fin.last 1)) := by
    simpa [QMatrix.jumpSeqLaw_def, τ] using
      Measure.markovChainLaw_map_prefix_shift_iterate_eq_compProd
        (Measure.dirac (0, some n)) Q.jumpHoldKernel 1
  rw [uENN, heq_fn, ← lintegral_map hF hjoint, hmap', Measure.lintegral_compProd hF]
  have hinner : ∀ w : Fin 2 → ℝ≥0∞ × Option ℕ+,
      (∫⁻ g, F (w, g) ∂(Q.jumpHoldKernel.markovChainKernel.comap
        (fun w : Fin 2 → _ ↦ w (Fin.last 1)) (measurable_pi_apply (Fin.last 1)) w)) =
        eNeg (w (Fin.last 1)).1 * uENN Q N (w (Fin.last 1)).2 := fun w ↦ by
    dsimp only [F]
    rw [Kernel.comap_apply,
      lintegral_const_mul' _ _ (ne_of_lt ((eNeg_le_one _).trans_lt ENNReal.one_lt_top)),
      uENN_markovChainKernel]
  simp_rw [hinner]
  have hlast_map : ((Q.jumpSeqLaw (some n)).map fun h (i : Fin 2) ↦ h i.1).map
      (fun w : Fin 2 → ℝ≥0∞ × Option ℕ+ ↦ w (Fin.last 1)) =
      (Q.holdMeasure (some n)).prod (Q.jumpStateMeasure (some n)) := by
    rw [Measure.map_map (measurable_pi_apply (Fin.last 1)) hpref]
    change (Q.jumpSeqLaw (some n)).map (fun h ↦ h 1) = _
    rw [QMatrix.jumpSeqLaw_def, Measure.markovChainLaw_map_eval (Measure.dirac (0, some n))
      Q.jumpHoldKernel 1, pow_one, Measure.dirac_bind (Kernel.measurable _), Q.jumpHoldKernel_apply]
  have hu_meas : Measurable (uENN Q N) := measurable_of_countable (uENN Q N)
  have hG : Measurable (fun p : ℝ≥0∞ × Option ℕ+ ↦ eNeg p.1 * uENN Q N p.2) :=
    (measurable_eNeg.comp measurable_fst).mul (hu_meas.comp measurable_snd)
  rw [← lintegral_map hG (measurable_pi_apply (Fin.last 1)), hlast_map,
    lintegral_prod_mul measurable_eNeg.aemeasurable hu_meas.aemeasurable]

private lemma uENN_killedBD_succ_eq (K : ℕ+) {N : ℕ} (hN : 0 < N) (n : ℕ+) :
    let Q := R.killedBDQMatrix K
    (1 + R.lambdaRate K n + R.muRate K n) * (uENN Q (N + 1) (some n)).toReal =
      R.lambdaRate K n * (uENN Q N (some (n + 1))).toReal +
        R.muRate K n * (if 1 < n then (uENN Q N (some (n - 1))).toReal else 0) := by
  intro Q
  have hq : 0 < Q.totalRate n := R.killedBDQMatrix_totalRate_pos K n
  have htot : Q.totalRate n = R.lambdaRate K n + R.muRate K n := R.killedBDQMatrix_totalRate K n
  have hind : Set.indicator {n}ᶜ (Q n) = fun z : ℕ+ ↦
      (if z = n + 1 then R.lambdaRate K n else 0) +
        (if 1 < n ∧ z = n - 1 then R.muRate K n else 0) := R.indicator_killedBD_raw K n
  have hjump : ∫⁻ y, uENN Q N y ∂(Q.jumpStateMeasure (some n)) =
      ENNReal.ofReal (R.lambdaRate K n / Q.totalRate n) * uENN Q N (some (n + 1)) +
        (if 1 < n then ENNReal.ofReal (R.muRate K n / Q.totalRate n) * uENN Q N (some (n - 1))
          else 0) := by
    rw [Q.jumpStateMeasure_of_totalRate_pos hq, lintegral_add_measure, lintegral_smul_measure,
      lintegral_dirac' _ (measurable_of_countable _), uENN_none_of_pos Q hN, smul_zero, zero_add,
      lintegral_sum_measure]
    simp_rw [lintegral_smul_measure, lintegral_dirac' _ (measurable_of_countable _), smul_eq_mul,
      hind]
    have hsplit : (fun z : ℕ+ ↦ ENNReal.ofReal (((if z = n + 1 then R.lambdaRate K n else 0) +
          (if 1 < n ∧ z = n - 1 then R.muRate K n else 0)) / Q.totalRate n) * uENN Q N (some z)) =
        fun z : ℕ+ ↦ (if z = n + 1 then ENNReal.ofReal (R.lambdaRate K n / Q.totalRate n) *
            uENN Q N (some (n + 1)) else 0) +
          (if 1 < n ∧ z = n - 1 then ENNReal.ofReal (R.muRate K n / Q.totalRate n) *
            uENN Q N (some (n - 1)) else 0) := funext fun z ↦ by
      rw [add_div, ENNReal.ofReal_add (div_nonneg (by split_ifs; exacts [(R.lambdaRate_pos K n).le,
          le_rfl]) hq.le) (div_nonneg (by split_ifs; exacts [(R.muRate_pos K n).le, le_rfl]) hq.le),
        add_mul]
      congr 1
      · by_cases h1 : z = n + 1 <;> simp [h1]
      · by_cases h2 : 1 < n ∧ z = n - 1 <;> simp [h2]
    rw [hsplit, tsum_add, tsum_ite_eq]
    by_cases hn1 : 1 < n <;> simp [hn1, tsum_ite_eq]
  have hu := uENN_succ_eq Q N n
  rw [lintegral_eNeg_holdMeasure Q hq, hjump] at hu
  have hcongr := congrArg ENNReal.toReal hu
  have h1q : 0 < 1 + Q.totalRate n := by linarith
  have hu_top : ∀ x, uENN Q N x ≠ ⊤ :=
    fun x ↦ ne_of_lt ((uENN_le_one Q N x).trans_lt ENNReal.one_lt_top)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_pos hq h1q).le,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hu_top _))
      (by split_ifs; exacts [ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hu_top _),
        ENNReal.zero_ne_top]),
    ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (div_nonneg (R.lambdaRate_pos K n).le hq.le)] at hcongr
  have hterm2 : (if 1 < n then ENNReal.ofReal (R.muRate K n / Q.totalRate n) *
      uENN Q N (some (n - 1)) else 0).toReal =
      if 1 < n then R.muRate K n / Q.totalRate n * (uENN Q N (some (n - 1))).toReal else 0 := by
    split_ifs with hn1
    · rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg (R.muRate_pos K n).le hq.le)]
    · simp
  rw [hterm2] at hcongr
  have hcongr' := congrArg (fun x ↦ (1 + Q.totalRate n) * x) hcongr
  have hq_ne : Q.totalRate n ≠ 0 := hq.ne'
  have h1q_ne : 1 + Q.totalRate n ≠ 0 := h1q.ne'
  rw [htot] at hcongr' hq_ne h1q_ne
  calc (1 + R.lambdaRate K n + R.muRate K n) * (uENN Q (N + 1) (some n)).toReal
      = (1 + (R.lambdaRate K n + R.muRate K n)) * (uENN Q (N + 1) (some n)).toReal := by ring
    _ = _ := hcongr'
    _ = R.lambdaRate K n * (uENN Q N (some (n + 1))).toReal +
          R.muRate K n * (if 1 < n then (uENN Q N (some (n - 1))).toReal else 0) := by
        split_ifs with hn1
        · field_simp [hq_ne, h1q_ne]
        · simp only [mul_zero, add_zero]; field_simp [hq_ne, h1q_ne]

/-- **Feller non-explosion** of the embedded jump chain of `R.killedBDQMatrix K`:
for every starting state `n : ℕ+`, the explosion time is almost surely `⊤`. -/
theorem ae_jumpSeqExplosionTime_eq_top (K n : ℕ+) :
    ∀ᵐ h ∂((R.killedBDQMatrix K).jumpSeqLaw (some n)), jumpSeqExplosionTime h = ⊤ := by
  let Q := R.killedBDQMatrix K
  let u : ℕ → ℕ+ → ℝ := fun N m ↦ (uENN Q N (some m)).toReal
  have hu_nn : ∀ N m, 0 ≤ u N m := fun _ _ ↦ ENNReal.toReal_nonneg
  have hu_le1 : ∀ N m, u N m ≤ 1 := fun N m ↦
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using uENN_le_one Q N (some m))
  have hu_anti : ∀ m : ℕ+, Antitone (fun N ↦ u N m) := fun m N₁ N₂ hN ↦
    ENNReal.toReal_mono (ne_of_lt ((uENN_le_one Q N₁ (some m)).trans_lt ENNReal.one_lt_top))
      (lintegral_mono fun h ↦ eNeg_antitone (jumpSeqJumpTime_mono h hN))
  let uInf : ℕ+ → ℝ := fun m ↦ ⨅ k : ℕ, u (k + 1) m
  have hu_tend : ∀ m : ℕ+, Tendsto (fun k : ℕ ↦ u (k + 1) m) atTop (𝓝 (uInf m)) := fun m ↦
    tendsto_atTop_ciInf (fun k₁ k₂ hk ↦ hu_anti m (Nat.add_le_add_right hk 1))
      ⟨0, by rintro _ ⟨k, rfl⟩; exact hu_nn _ _⟩
  have huInf_nn : ∀ m : ℕ+, 0 ≤ uInf m := fun m ↦ le_ciInf fun k ↦ hu_nn (k + 1) m
  have huInf_le1 : ∀ m : ℕ+, uInf m ≤ 1 := fun m ↦
    (ciInf_le ⟨0, by rintro _ ⟨k, rfl⟩; exact hu_nn _ _⟩ 0).trans (hu_le1 1 m)
  have huInf_rec : ∀ m : ℕ+, (1 + R.lambdaRate K m + R.muRate K m) * uInf m =
      R.lambdaRate K m * uInf (m + 1) + R.muRate K m * (if 1 < m then uInf (m - 1) else 0) := by
    intro m
    have hL := ((hu_tend m).comp (tendsto_add_atTop_nat 1)).const_mul
      (1 + R.lambdaRate K m + R.muRate K m)
    have hR : Tendsto (fun k : ℕ ↦ R.lambdaRate K m * u (k + 1) (m + 1) +
        R.muRate K m * (if 1 < m then u (k + 1) (m - 1) else 0)) atTop
        (𝓝 (R.lambdaRate K m * uInf (m + 1) +
          R.muRate K m * (if 1 < m then uInf (m - 1) else 0))) := by
      refine ((hu_tend (m + 1)).const_mul _).add ?_
      by_cases hm1 : 1 < m
      · simp only [hm1, ↓reduceIte]; exact ((hu_tend (m - 1)).const_mul _).congr fun _ ↦ rfl
      · simp [hm1]
    have heq : (fun k : ℕ ↦ (1 + R.lambdaRate K m + R.muRate K m) * u (k + 2) m) =
        fun k : ℕ ↦ R.lambdaRate K m * u (k + 1) (m + 1) +
          R.muRate K m * (if 1 < m then u (k + 1) (m - 1) else 0) :=
      funext fun k ↦ R.uENN_killedBD_succ_eq K (Nat.succ_pos k) m
    exact tendsto_nhds_unique (heq ▸ hL) hR
  have huInf1_zero : uInf 1 = 0 := by
    by_contra hne
    have h1_pos : 0 < uInf 1 := lt_of_le_of_ne (huInf_nn 1) (Ne.symm hne)
    let v : ℕ+ → ℝ := fun m ↦ R.lambdaRate K m * R.piWeight K m * (uInf (m + 1) - uInf m)
    have hv1 : v 1 = (R.piWeight K 1 + 1) * uInf 1 := by
      have h := congrArg (fun x ↦ R.piWeight K 1 * x) (huInf_rec 1)
      simp only [lt_irrefl, ↓reduceIte, mul_zero, add_zero] at h
      have hmp := R.muRate_one_mul_piWeight_one K
      dsimp only [v]; linear_combination -h + uInf 1 * hmp
    have hv_succ : ∀ m : ℕ+, v (m + 1) = v m + R.piWeight K (m + 1) * uInf (m + 1) := fun m ↦ by
      have h := congrArg (fun x ↦ R.piWeight K (m + 1) * x) (huInf_rec (m + 1))
      simp only [one_lt_add_oneC m, ↓reduceIte, pnat_add_one_sub_oneC] at h
      have hbal := R.lambdaRate_mul_piWeight K m
      dsimp only [v]; linear_combination -h + (uInf m - uInf (m + 1)) * hbal
    have hind : ∀ k : ℕ, uInf 1 ≤ uInf (pnatOfNatC k) ∧ uInf 1 ≤ v (pnatOfNatC k) := fun k ↦ by
      induction k with
      | zero =>
        change uInf 1 ≤ uInf 1 ∧ uInf 1 ≤ v 1; rw [hv1]
        exact ⟨le_rfl, by nlinarith [R.piWeight_pos K 1]⟩
      | succ k ih =>
        have hp : pnatOfNatC (k + 1) = pnatOfNatC k + 1 := rfl; rw [hp]
        have hc := mul_pos (R.lambdaRate_pos K (pnatOfNatC k)) (R.piWeight_pos K (pnatOfNatC k))
        have hvpos : 0 < v (pnatOfNatC k) := h1_pos.trans_le ih.2
        have hdiff : 0 < uInf (pnatOfNatC k + 1) - uInf (pnatOfNatC k) := by
          dsimp only [v] at hvpos; nlinarith
        have hge : uInf 1 ≤ uInf (pnatOfNatC k + 1) := by linarith [ih.1]
        rw [hv_succ]
        exact ⟨hge, by nlinarith [ih.2, hge, h1_pos, R.piWeight_pos K (pnatOfNatC k + 1)]⟩
    have hsum_nat : Summable (fun k : ℕ ↦
        (R.lambdaRate K (pnatOfNatC k) * R.piWeight K (pnatOfNatC k))⁻¹) := by
      refine summable_of_sum_range_le (fun k ↦ inv_nonneg.mpr
        (mul_pos (R.lambdaRate_pos K _) (R.piWeight_pos K _)).le) (c := 1 / uInf 1) fun M ↦ ?_
      have hstep : ∀ k : ℕ,
          uInf 1 * (R.lambdaRate K (pnatOfNatC k) * R.piWeight K (pnatOfNatC k))⁻¹ ≤
            uInf (pnatOfNatC (k + 1)) - uInf (pnatOfNatC k) := fun k ↦ by
        have hc := mul_pos (R.lambdaRate_pos K (pnatOfNatC k)) (R.piWeight_pos K (pnatOfNatC k))
        calc uInf 1 * (R.lambdaRate K (pnatOfNatC k) * R.piWeight K (pnatOfNatC k))⁻¹
            ≤ v (pnatOfNatC k) * (R.lambdaRate K (pnatOfNatC k) * R.piWeight K (pnatOfNatC k))⁻¹ :=
              mul_le_mul_of_nonneg_right (hind k).2 (inv_nonneg.mpr hc.le)
          _ = uInf (pnatOfNatC (k + 1)) - uInf (pnatOfNatC k) := by
              dsimp only [v]; rw [mul_right_comm _ (_ - _), mul_inv_cancel₀ hc.ne', one_mul]; rfl
      have htele := Finset.sum_range_sub (fun k ↦ uInf (pnatOfNatC k)) M
      have hsum_le : uInf 1 * ∑ k ∈ Finset.range M,
          (R.lambdaRate K (pnatOfNatC k) * R.piWeight K (pnatOfNatC k))⁻¹ ≤ 1 := by
        rw [Finset.mul_sum]; exact (Finset.sum_le_sum fun k _ ↦ hstep k).trans
          (htele ▸ by linarith [huInf_le1 (pnatOfNatC M), huInf_nn (pnatOfNatC 0)])
      exact (le_div_iff₀ h1_pos).mpr (by linarith)
    exact R.not_summable_inv_lambda_mul_piWeight K (summable_pnat_iff_natC.mpr hsum_nat)
  have huInf_zero : ∀ m : ℕ+, uInf m = 0 := by
    have hind : ∀ k : ℕ, uInf (pnatOfNatC k) = 0 ∧ uInf (pnatOfNatC (k + 1)) = 0 := fun k ↦ by
      induction k with
      | zero =>
        have hrec := huInf_rec 1; rw [huInf1_zero] at hrec
        simp only [mul_zero, lt_irrefl, ↓reduceIte, add_zero] at hrec
        exact ⟨huInf1_zero, (mul_eq_zero.mp hrec.symm).resolve_left (R.lambdaRate_pos K 1).ne'⟩
      | succ k ih =>
        have hrec := huInf_rec (pnatOfNatC (k + 1))
        have hp1 : 1 < pnatOfNatC (k + 1) := one_lt_add_oneC (pnatOfNatC k)
        have hsub : pnatOfNatC (k + 1) - 1 = pnatOfNatC k := pnat_add_one_sub_oneC (pnatOfNatC k)
        rw [ih.2, mul_zero, ite_eq_left hp1, hsub, ih.1, mul_zero, add_zero] at hrec
        exact ⟨ih.2, (mul_eq_zero.mp hrec.symm).resolve_left (R.lambdaRate_pos K _).ne'⟩
    intro m
    exact (PNat.eq (Nat.sub_add_cancel m.pos) : pnatOfNatC ((m : ℕ) - 1) =
      m) ▸ (hind ((m : ℕ) - 1)).1
  have hlint_zero : ∫⁻ h, eNeg (jumpSeqExplosionTime h) ∂(Q.jumpSeqLaw (some n)) = 0 := by
    refine le_antisymm ?_ zero_le
    have ht_enn : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (u (k + 1) n)) atTop (𝓝 0) :=
      ENNReal.ofReal_zero ▸ ((ENNReal.continuous_ofReal.tendsto 0).comp (huInf_zero n ▸ hu_tend n))
    refine le_of_tendsto_of_tendsto tendsto_const_nhds ht_enn (Eventually.of_forall fun k ↦ ?_)
    have hle_exp : ∫⁻ h, eNeg (jumpSeqExplosionTime h) ∂(Q.jumpSeqLaw (some n)) ≤
        uENN Q (k + 1) (some n) :=
      lintegral_mono fun h ↦ eNeg_antitone (jumpSeqExplosionTime_def h ▸
        le_iSup (fun m ↦ jumpSeqJumpTime h m) (k + 1))
    rwa [← ENNReal.ofReal_toReal
      (ne_of_lt ((uENN_le_one Q (k + 1) (some n)).trans_lt ENNReal.one_lt_top))] at hle_exp
  have hm_exp : Measurable (fun h : ℕ → ℝ≥0∞ × Option ℕ+ ↦ eNeg (jumpSeqExplosionTime h)) := by
    simp_rw [jumpSeqExplosionTime_def]
    exact measurable_eNeg.comp (Measurable.iSup measurable_jumpSeqJumpTimeC)
  rw [lintegral_eq_zero_iff hm_exp] at hlint_zero
  filter_upwards [hlint_zero] with h hh; exact (eNeg_eq_zero_iff _).mp hh

end NonExplosion

/-! ### 3. Detailed Balance of Minimal Transition Probabilities -/

section DetailedBalance

private lemma transProbStep_detailedBalance (K : ℕ+) (k : ℕ) (t : ℝ≥0) (x y : ℕ+) :
    ENNReal.ofReal (R.piWeight K x) * (R.killedBDQMatrix K).transProbStep k t x y =
      ENNReal.ofReal (R.piWeight K y) * (R.killedBDQMatrix K).transProbStep k t y x := by
  let Q := R.killedBDQMatrix K
  induction k generalizing t x y with
  | zero =>
    rw [Q.transProbStep_zero, Q.transProbStep_zero]; by_cases hxy : x = y <;> simp [hxy, eq_comm]
  | succ k ih =>
    rw [← Q.transProbForwardStep_eq_transProbStep, Q.transProbForwardStep_succ, mul_add,
      Q.transProbStep_succ, mul_add]
    congr 1
    · by_cases hxy : x = y <;> simp [hxy, eq_comm]
    · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hswap : ∫⁻ u in Set.Ioo (0 : ℝ) t, ENNReal.ofReal (R.piWeight K x) *
            ((∑' w : ℕ+, @ite _ (w = y) (Classical.propDecidable _) 0
              (Q.transProbForwardStep k u.toNNReal x w * ENNReal.ofReal (Q w y))) *
              ENNReal.ofReal (Real.exp (-Q.totalRate y * ((t : ℝ) - u)))) =
          ENNReal.ofReal (R.piWeight K y) * ∫⁻ u in Set.Ioo (0 : ℝ) t,
            ENNReal.ofReal (Real.exp (-Q.totalRate y * ((t : ℝ) - u))) *
              ∑' w : ℕ+, @ite _ (w = y) (Classical.propDecidable _) 0
                (ENNReal.ofReal (Q y w) * Q.transProbStep k u.toNNReal w x) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
        rw [mul_left_comm (ENNReal.ofReal (R.piWeight K x)),
          mul_comm (∑' w : ℕ+, @ite _ (w = y) (Classical.propDecidable _) 0
            (Q.transProbForwardStep k u.toNNReal x w * ENNReal.ofReal (Q w y))),
          mul_assoc]
        simp_rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun w ↦ ?_
        by_cases hwy : w = y
        · simp [hwy]
        · rw [mul_left_comm (ENNReal.ofReal (R.piWeight K x)),
            mul_left_comm (ENNReal.ofReal (R.piWeight K y))]
          congr 1; simp only [hwy, ↓reduceIte, Q.transProbForwardStep_eq_transProbStep]
          rw [← mul_assoc, ih u.toNNReal x w, mul_assoc,
            mul_left_comm (ENNReal.ofReal (R.piWeight K w)),
            ← ENNReal.ofReal_mul (R.piWeight_pos K w).le,
            R.killedBDQMatrix_detailedBalance K w y, ENNReal.ofReal_mul (R.piWeight_pos K y).le,
            mul_left_comm _ (ENNReal.ofReal (R.piWeight K y))]
          congr 1; exact mul_comm _ _
      refine hswap.trans ?_
      congr 1
      let g : ℝ → ℝ≥0∞ := fun v ↦ ENNReal.ofReal (Real.exp (-Q.totalRate y * v)) *
        ∑' w : ℕ+, @ite _ (w = y) (Classical.propDecidable _) 0
          (ENNReal.ofReal (Q y w) * Q.transProbStep k (t - v.toNNReal) w x)
      have hpre : (fun u : ℝ ↦ (t : ℝ) - u) ⁻¹' Set.Ioo (0 : ℝ) t = Set.Ioo (0 : ℝ) t := by
        ext u; simp [and_comm]
      have he := (Measure.measurePreserving_sub_left volume (t : ℝ)).setLIntegral_comp_preimage_emb
        (Homeomorph.subLeft _).measurableEmbedding g (Set.Ioo (0 : ℝ) t)
      rw [hpre] at he
      refine (setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_).trans he
      have hsub_nn : t - ((t : ℝ) - u).toNNReal = u.toNNReal := by
        ext; rw [NNReal.coe_sub (NNReal.coe_le_coe.mp (by
          rw [Real.coe_toNNReal _ (sub_nonneg.mpr hu.2.le)]; exact sub_le_self _ hu.1.le)),
          Real.coe_toNNReal _ (sub_nonneg.mpr hu.2.le), Real.coe_toNNReal _ hu.1.le]; ring
      dsimp only [g]; rw [hsub_nn]

/-- Detailed balance of minimal transition probabilities with respect to $\pi^{(K)}$:
$\pi_x^{(K)} P_t^{(K)}(x, y) = \pi_y^{(K)} P_t^{(K)}(y, x)$. -/
theorem transProb_detailedBalance (K : ℕ+) (t : ℝ≥0) (x y : ℕ+) :
    R.piWeight K x * (R.killedBDQMatrix K).transProb t x y =
      R.piWeight K y * (R.killedBDQMatrix K).transProb t y x := by
  let Q := R.killedBDQMatrix K
  have henn : ENNReal.ofReal (R.piWeight K x) * Q.transProbENN t x y =
      ENNReal.ofReal (R.piWeight K y) * Q.transProbENN t y x := by
    rw [Q.transProbENN_eq_iSup_transProbStep, Q.transProbENN_eq_iSup_transProbStep,
      ENNReal.mul_iSup, ENNReal.mul_iSup]
    exact iSup_congr fun k ↦ R.transProbStep_detailedBalance K k t x y
  rw [← Q.ofReal_transProb t x y, ← Q.ofReal_transProb t y x,
    ← ENNReal.ofReal_mul (R.piWeight_pos K x).le,
    ← ENNReal.ofReal_mul (R.piWeight_pos K y).le] at henn
  exact (ENNReal.ofReal_eq_ofReal_iff
    (mul_nonneg (R.piWeight_pos K x).le (Q.transProb_nonneg t x y))
    (mul_nonneg (R.piWeight_pos K y).le (Q.transProb_nonneg t y x))).mp henn

end DetailedBalance

/-! ### 4. Sample-Path Killed Semigroup on $\ell^\infty(\mathbb{Z}_{>0}; \mathbb{C})$ -/

section SamplePathSemigroup

/-- Sample-path integrand $f(\omega_t)\mathbf{1}_{\{\zeta(\omega) > t\}}$ on `CTMCPath ℕ+`. -/
def killedPathIntegrand (f : lp (fun _ : ℕ+ ↦ ℂ) ⊤) (t : ℝ≥0) (ω : CTMCPath ℕ+) : ℂ :=
  if (t : WithTop ℝ≥0) < ω.lifetime then Option.elim (ω t) 0 (fun m ↦ f m) else 0

lemma killedPathIntegrand_eq_option_elim (f : lp (fun _ : ℕ+ ↦ ℂ) ⊤) (t : ℝ≥0)
    (ω : CTMCPath ℕ+) : killedPathIntegrand f t ω = Option.elim (ω t) 0 (fun m ↦ f m) := by
  unfold killedPathIntegrand
  cases h : ω t with
  | none => rw [ite_eq_right (by rw [← ω.isSome_iff_lt_lifetime t, h]; simp)]; simp
  | some _ => rw [ite_eq_left (by rw [← ω.isSome_iff_lt_lifetime t, h]; simp)]

private lemma norm_killedPathIntegrand_le (f : lp (fun _ : ℕ+ ↦ ℂ) ⊤) (t : ℝ≥0)
    (ω : CTMCPath ℕ+) : ‖killedPathIntegrand f t ω‖ ≤ ‖f‖ := by
  rw [killedPathIntegrand_eq_option_elim]
  cases ω t with
  | none => simp
  | some m => exact lp.norm_apply_le_norm ENNReal.top_ne_zero f m

private lemma measurable_killedPathIntegrand (f : lp (fun _ : ℕ+ ↦ ℂ) ⊤) (t : ℝ≥0) :
    Measurable (killedPathIntegrand f t) := by
  have heq : killedPathIntegrand f t =
      (fun y : Option ℕ+ ↦ Option.elim y 0 (fun m ↦ f m)) ∘ fun ω ↦ ω t :=
    funext (killedPathIntegrand_eq_option_elim f t)
  exact heq ▸
    (Option.measurable_elim 0 (measurable_of_countable _)).comp (CTMCPath.measurable_eval t)

/-- Sample-path killed expectation $(S_t^{(K)} f)(n) =
\mathbb{E}_n[f(\omega_t) \mathbf{1}_{\{\zeta(\omega) > t\}}]$ for $f \in \ell^\infty$. -/
def killedPathExpectation (K : ℕ+) (t : ℝ≥0) (f : lp (fun _ : ℕ+ ↦ ℂ) ⊤) (n : ℕ+) : ℂ :=
  ∫ ω, killedPathIntegrand f t ω ∂((R.killedBDQMatrix K).ctmcLaw (some n))

private lemma integrable_killedPathIntegrand (K : ℕ+) (t : ℝ≥0)
    (f : lp (fun _ : ℕ+ ↦ ℂ) ⊤) (n : ℕ+) :
    Integrable (killedPathIntegrand f t) ((R.killedBDQMatrix K).ctmcLaw (some n)) :=
  Integrable.of_bound (measurable_killedPathIntegrand f t).aestronglyMeasurable ‖f‖
    (.of_forall fun ω ↦ norm_killedPathIntegrand_le f t ω)

private lemma map_eval_ctmcLaw_eq (Q : QMatrix ℕ+) (t : ℝ≥0) (n : ℕ+) :
    (Q.ctmcLaw (some n)).map (fun ω : CTMCPath ℕ+ ↦ ω t) =
      (Q.ctmcLaw (some n)) {ω | ω t = none} • Measure.dirac none +
        Measure.sum fun m : ℕ+ ↦ Q.transProbENN t n m • Measure.dirac (some m) := by
  classical
  let ν := (Q.ctmcLaw (some n)).map (fun ω : CTMCPath ℕ+ ↦ ω t)
  ext s hs
  have htsum_ν : ν s = ∑' y : Option ℕ+, if y ∈ s then ν {y} else 0 := by
    have hbi := measure_biUnion (μ := ν) (Set.to_countable s)
      (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy) (fun y _ ↦ measurableSet_singleton y)
    rw [Set.biUnion_of_singleton s] at hbi; rw [hbi, tsum_subtype s (fun y ↦ ν {y})]
    exact tsum_congr fun y ↦ by by_cases hy : y ∈ s <;> simp [hy]
  have hν_none : ν {none} = (Q.ctmcLaw (some n)) {ω | ω t = none} :=
    Measure.map_apply (CTMCPath.measurable_eval t) Option.measurableSet_none
  have hν_some : ∀ m : ℕ+, ν {some m} = Q.transProbENN t n m := fun m ↦ by
    change ((Q.ctmcLaw (some n)).map (fun ω : CTMCPath ℕ+ ↦ ω t)) {some m} = _
    rw [Measure.map_apply (CTMCPath.measurable_eval t) (measurableSet_singleton _),
      Q.transProbENN_def]
    rfl
  have hsplit_opt : ∀ g : Option ℕ+ → ℝ≥0∞,
      ∑' y : Option ℕ+, g y = g none + ∑' m : ℕ+, g (some m) := fun g ↦ by
    rw [← (Equiv.optionEquivSumPUnit.{0} ℕ+).symm.tsum_eq g,
      Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable, add_comm]
    congr 1; exact tsum_eq_single (PUnit.unit : PUnit) fun u h ↦ absurd (Subsingleton.elim u _) h
  rw [htsum_ν, hsplit_opt, add_apply, smul_apply, Measure.dirac_apply' _ hs,
    Measure.sum_apply _ hs, smul_eq_mul, hν_none]
  congr 1
  · by_cases h0 : none ∈ s <;> simp [h0]
  · refine tsum_congr fun m ↦ ?_
    rw [smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul, hν_some m]
    by_cases hm : some m ∈ s <;> simp [hm]

private lemma integral_option_elim_ctmcLaw (Q : QMatrix ℕ+) (t : ℝ≥0) (n : ℕ+)
    (φ : ℕ+ → ℂ) {C : ℝ} (hφ : ∀ m : ℕ+, ‖φ m‖ ≤ C) :
    ∫ ω, Option.elim (ω t) 0 φ ∂(Q.ctmcLaw (some n)) =
      ∑' m : ℕ+, (Q.transProb t n m : ℂ) * φ m := by
  let g : Option ℕ+ → ℂ := fun y ↦ Option.elim y 0 φ
  have hg_meas : AEStronglyMeasurable g ((Q.ctmcLaw (some n)).map (fun ω ↦ ω t)) :=
    (Option.measurable_elim 0 (measurable_of_countable φ)).aestronglyMeasurable
  change ∫ ω, g (ω t) ∂(Q.ctmcLaw (some n)) = _
  rw [← integral_map (CTMCPath.measurable_eval t).aemeasurable hg_meas, map_eval_ctmcLaw_eq Q t n]
  have hint_none : Integrable g ((Q.ctmcLaw (some n)) {ω | ω t = none} • Measure.dirac none) :=
    Integrable.smul_measure (integrable_dirac (by simp)) (measure_ne_top _ _)
  have hint_sum :
      Integrable g (Measure.sum fun m : ℕ+ ↦ Q.transProbENN t n m • Measure.dirac (some m)) := by
    refine integrable_sum_measure (fun m ↦ Integrable.smul_measure (integrable_dirac (by simp))
      (Q.transProbENN_ne_top t n m)) ?_
    have hnorm : (fun m : ℕ+ ↦ ∫ y, ‖g y‖ ∂(Q.transProbENN t n m • Measure.dirac (some m))) =
        fun m : ℕ+ ↦ Q.transProb t n m * ‖φ m‖ := funext fun m ↦ by
      rw [integral_smul_measure, integral_dirac, smul_eq_mul, Q.transProb_def]; rfl
    rw [hnorm]
    exact ((Q.summable_transProb t n).mul_right C).of_nonneg_of_le
      (fun m ↦ mul_nonneg (Q.transProb_nonneg t n m) (norm_nonneg _))
      fun m ↦ mul_le_mul_of_nonneg_left (hφ m) (Q.transProb_nonneg t n m)
  rw [integral_add_measure hint_none hint_sum, integral_smul_measure, integral_dirac,
    show g none = 0 from rfl, smul_zero, zero_add, integral_sum_measure hint_sum]
  refine tsum_congr fun m ↦ ?_
  rw [integral_smul_measure, integral_dirac, Q.transProb_def, Complex.real_smul]; rfl

/-- Exact series expansion of the sample-path killed expectation in terms of minimal transition
probabilities: $(S_t^{(K)} f)(n) = \sum_{m \ge 1} P_t^{(K)}(n, m) f(m)$. -/
theorem killedPathExpectation_eq_tsum (K : ℕ+) (t : ℝ≥0) (f : lp (fun _ : ℕ+ ↦ ℂ) ⊤) (n : ℕ+) :
    R.killedPathExpectation K t f n =
      ∑' m : ℕ+, ((R.killedBDQMatrix K).transProb t n m : ℂ) * f m := by
  have heq : (fun ω : CTMCPath ℕ+ ↦ killedPathIntegrand f t ω) =
      fun ω ↦ Option.elim (ω t) 0 (fun m ↦ f m) := funext (killedPathIntegrand_eq_option_elim f t)
  rw [killedPathExpectation, heq]
  exact integral_option_elim_ctmcLaw (R.killedBDQMatrix K) t n (fun m ↦ f m)
    (fun m ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero f m)

private lemma norm_killedPathExpectation_le (K : ℕ+) (t : ℝ≥0) (f : lp (fun _ : ℕ+ ↦ ℂ) ⊤)
    (n : ℕ+) : ‖R.killedPathExpectation K t f n‖ ≤ ‖f‖ := by
  have hle := norm_integral_le_of_norm_le_const (μ := (R.killedBDQMatrix K).ctmcLaw (some n))
    (.of_forall fun ω ↦ norm_killedPathIntegrand_le f t ω)
  simpa [killedPathExpectation, probReal_univ] using hle

/-- Sample-path killed Markov semigroup $(S_t^{(K)})_{t \ge 0}$ acting as bounded contractions on
$\ell^\infty(\mathbb{Z}_{>0}; \mathbb{C})$. -/
def killedSemigroupLinfty (K : ℕ+) (t : ℝ≥0) :
    lp (fun _ : ℕ+ ↦ ℂ) ⊤ →L[ℂ] lp (fun _ : ℕ+ ↦ ℂ) ⊤ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨R.killedPathExpectation K t f,
        memℓp_infty ⟨‖f‖, by rintro _ ⟨n, rfl⟩; exact R.norm_killedPathExpectation_le K t f n⟩⟩
      map_add' := fun f g ↦ by
        ext n; change R.killedPathExpectation K t (f + g) n = _
        have hadd : killedPathIntegrand (f + g) t =
            fun ω ↦ killedPathIntegrand f t ω + killedPathIntegrand g t ω := by
          ext ω; simp only [killedPathIntegrand_eq_option_elim]; cases ω t <;> simp
        rw [killedPathExpectation, hadd, integral_add (R.integrable_killedPathIntegrand K t f n)
          (R.integrable_killedPathIntegrand K t g n)]; rfl
      map_smul' := fun c f ↦ by
        ext n; change R.killedPathExpectation K t (c • f) n = _
        have hsmul : killedPathIntegrand (c • f) t = fun ω ↦ c * killedPathIntegrand f t ω := by
          ext ω; simp only [killedPathIntegrand_eq_option_elim]; cases ω t <;> simp
        rw [killedPathExpectation, hsmul, integral_const_mul]; rfl }
    1 fun f ↦ by
      rw [one_mul]
      exact lp.norm_le_of_forall_le (norm_nonneg f) (R.norm_killedPathExpectation_le K t f)

lemma killedSemigroupLinfty_apply (K : ℕ+) (t : ℝ≥0) (f : lp (fun _ : ℕ+ ↦ ℂ) ⊤) (n : ℕ+) :
    R.killedSemigroupLinfty K t f n = R.killedPathExpectation K t f n := by rfl

/-- Contraction bound $\|S_t^{(K)}\|_{\ell^\infty \to \ell^\infty} \le 1$. -/
theorem norm_killedSemigroupLinfty_le (K : ℕ+) (t : ℝ≥0) : ‖R.killedSemigroupLinfty K t‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

@[simp, grind =]
theorem killedSemigroupLinfty_zero (K : ℕ+) :
    R.killedSemigroupLinfty K 0 = ContinuousLinearMap.id ℂ (lp (fun _ : ℕ+ ↦ ℂ) ⊤) := by
  ext f n; rw [R.killedSemigroupLinfty_apply, R.killedPathExpectation_eq_tsum]
  have hite : (fun m : ℕ+ ↦ ((R.killedBDQMatrix K).transProb 0 n m : ℂ) * f m) =
      fun m : ℕ+ ↦ if m = n then f n else 0 := funext fun m ↦ by
    by_cases hmn : m = n
    · subst hmn; simp [(R.killedBDQMatrix K).transProb_zero_self]
    · simp [hmn, (R.killedBDQMatrix K).transProb_zero_of_ne (Ne.symm hmn)]
  rw [hite, tsum_ite_eq]; rfl

private lemma summable_transProb_dbl (Q : QMatrix ℕ+) (s t : ℝ≥0) (n : ℕ+)
    (f : lp (fun _ : ℕ+ ↦ ℂ) ⊤) : Summable (fun p : ℕ+ × ℕ+ ↦
      (Q.transProb s n p.1 : ℂ) * ((Q.transProb t p.1 p.2 : ℂ) * f p.2)) := by
  have hrow : ∀ z : ℕ+, Summable (fun m : ℕ+ ↦ Q.transProb s n z * (Q.transProb t z m * ‖f‖)) :=
    fun z ↦ ((Q.summable_transProb t z).mul_right ‖f‖).mul_left _
  have hcol : Summable (fun z : ℕ+ ↦ ∑' m : ℕ+, Q.transProb s n z * (Q.transProb t z m * ‖f‖)) :=
    ((Q.summable_transProb s n).mul_right ‖f‖).of_nonneg_of_le
      (fun z ↦ tsum_nonneg fun m ↦ mul_nonneg (Q.transProb_nonneg s n z)
        (mul_nonneg (Q.transProb_nonneg t z m) (norm_nonneg f))) fun z ↦ by
      rw [tsum_mul_left, tsum_mul_right]
      exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (Q.tsum_transProb_le_one t z)
        (norm_nonneg f)).trans_eq (one_mul _)) (Q.transProb_nonneg s n z)
  refine ((summable_prod_of_nonneg (fun p ↦ mul_nonneg (Q.transProb_nonneg s n p.1)
    (mul_nonneg (Q.transProb_nonneg t p.1 p.2) (norm_nonneg f)))).mpr
    ⟨hrow, hcol⟩).of_norm_bounded fun p ↦ ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Q.transProb_nonneg s n p.1),
    Real.norm_of_nonneg (Q.transProb_nonneg t p.1 p.2)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (lp.norm_apply_le_norm ENNReal.top_ne_zero f p.2) (Q.transProb_nonneg t p.1 p.2))
    (Q.transProb_nonneg s n p.1)

theorem killedSemigroupLinfty_add (K : ℕ+) (s t : ℝ≥0) :
    R.killedSemigroupLinfty K (s + t) =
      (R.killedSemigroupLinfty K s).comp (R.killedSemigroupLinfty K t) := by
  let Q := R.killedBDQMatrix K; ext f n
  rw [ContinuousLinearMap.comp_apply, R.killedSemigroupLinfty_apply, R.killedSemigroupLinfty_apply,
    R.killedPathExpectation_eq_tsum, R.killedPathExpectation_eq_tsum]
  calc ∑' m : ℕ+, (Q.transProb (s + t) n m : ℂ) * f m
      = ∑' m : ℕ+, ∑' z : ℕ+, (Q.transProb s n z : ℂ) * ((Q.transProb t z m : ℂ) * f m) := by
        refine tsum_congr fun m ↦ ?_
        rw [Q.transProb_add s t n m, Complex.ofReal_tsum, ← tsum_mul_right]
        exact tsum_congr fun z ↦ by rw [Complex.ofReal_mul, mul_assoc]
    _ = ∑' z : ℕ+, ∑' m : ℕ+, (Q.transProb s n z : ℂ) * ((Q.transProb t z m : ℂ) * f m) :=
        Summable.tsum_comm (summable_transProb_dbl Q s t n f)
    _ = ∑' z : ℕ+, (Q.transProb s n z : ℂ) * R.killedSemigroupLinfty K t f z :=
        tsum_congr fun z ↦ by
          rw [tsum_mul_left, R.killedSemigroupLinfty_apply, R.killedPathExpectation_eq_tsum]

end SamplePathSemigroup

/-! ### 5. Embeddings $\ell^\infty \hookrightarrow L^2(\nu^{(K)})$ and Semigroup Identification -/

section ExtensionTheorem

private lemma memℓp_sqrt_piWeight_mul_of_linfty (K : ℕ+) (f : lp (fun _ : ℕ+ ↦ ℂ) ⊤) :
    Memℓp (fun n : ℕ+ ↦ (Real.sqrt (R.piWeight K n) : ℂ) * f n) 2 := by
  rw [memℓp_two_iff_summable_norm_sqC]
  refine ((R.summable_piWeight K).mul_right (‖f‖ ^ 2)).of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    fun n ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (R.piWeight_pos K n).le]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (lp.norm_apply_le_norm ENNReal.top_ne_zero f n) 2) (R.piWeight_pos K n).le

private lemma toFunPi_piSqrtEquiv_sqrt_mul (K : ℕ+) (g : ℕ+ → ℂ)
    (hg : Memℓp (fun n ↦ (Real.sqrt (R.piWeight K n) : ℂ) * g n) 2) (n : ℕ+) :
    R.toFunPi K (R.piSqrtEquiv K ⟨_, hg⟩) n = g n := by
  rw [R.toFunPi_piSqrtEquiv]
  change ((Real.sqrt (R.piWeight K n))⁻¹ : ℂ) * ((Real.sqrt (R.piWeight K n) : ℂ) * g n) = g n
  rw [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
    (R.piWeight_pos K n)).ne'), one_mul]

private lemma norm_piSqrtEquiv_linfty_le (K : ℕ+) (f : lp (fun _ : ℕ+ ↦ ℂ) ⊤) :
    ‖R.piSqrtEquiv K ⟨fun n ↦ (Real.sqrt (R.piWeight K n) : ℂ) * f n,
      R.memℓp_sqrt_piWeight_mul_of_linfty K f⟩‖ ≤
      Real.sqrt (∑' n : ℕ+, R.piWeight K n) * ‖f‖ := by
  let v := R.piSqrtEquiv K ⟨fun n ↦ (Real.sqrt (R.piWeight K n) : ℂ) * f n,
    R.memℓp_sqrt_piWeight_mul_of_linfty K f⟩
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (tsum_nonneg fun n ↦ (R.piWeight_pos K n).le),
    (R.norm_sq_piMeasure_eq_tsum K v).2, ← tsum_mul_right]
  refine (R.norm_sq_piMeasure_eq_tsum K v).1.tsum_le_tsum (fun n ↦ ?_)
    ((R.summable_piWeight K).mul_right (‖f‖ ^ 2))
  rw [R.toFunPi_piSqrtEquiv_sqrt_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (lp.norm_apply_le_norm ENNReal.top_ne_zero f n) 2) (R.piWeight_pos K n).le

/-- Canonical bounded embedding $\ell^\infty(\mathbb{Z}_{>0}; \mathbb{C}) \hookrightarrow
L^2(\pi^{(K)}; \mathbb{C})$. -/
def linftyToPi (K : ℕ+) : lp (fun _ : ℕ+ ↦ ℂ) ⊤ →L[ℂ] Lp ℂ 2 (R.piMeasure K) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ R.piSqrtEquiv K ⟨fun n ↦ (Real.sqrt (R.piWeight K n) : ℂ) * f n,
        R.memℓp_sqrt_piWeight_mul_of_linfty K f⟩
      map_add' := fun f g ↦ R.toFunPi_ext K fun n ↦ by
        rw [R.toFunPi_add, R.toFunPi_piSqrtEquiv_sqrt_mul, R.toFunPi_piSqrtEquiv_sqrt_mul,
          R.toFunPi_piSqrtEquiv_sqrt_mul]; rfl
      map_smul' := fun c f ↦ R.toFunPi_ext K fun n ↦ by
        rw [R.toFunPi_smul, R.toFunPi_piSqrtEquiv_sqrt_mul, R.toFunPi_piSqrtEquiv_sqrt_mul]; rfl }
    (Real.sqrt (∑' n : ℕ+, R.piWeight K n)) (R.norm_piSqrtEquiv_linfty_le K)

@[simp, grind =]
lemma toFunPi_linftyToPi (K : ℕ+) (f : lp (fun _ : ℕ+ ↦ ℂ) ⊤) (n : ℕ+) :
    R.toFunPi K (R.linftyToPi K f) n = f n :=
  R.toFunPi_piSqrtEquiv_sqrt_mul K _ _ n

/-- Canonical bounded embedding $\ell^\infty(\mathbb{Z}_{>0}; \mathbb{C}) \hookrightarrow
L^2(\nu^{(K)}; \mathbb{C})$. -/
def linftyToQsd (K : ℕ+) : lp (fun _ : ℕ+ ↦ ℂ) ⊤ →L[ℂ] Lp ℂ 2 (R.qsdMeasure K) :=
  (R.qsdEquivPi K).symm.toContinuousLinearMap.comp (R.linftyToPi K)

@[simp, grind =]
lemma toFunPiQsd_linftyToQsd (K : ℕ+) (f : lp (fun _ : ℕ+ ↦ ℂ) ⊤) (n : ℕ+) :
    R.toFunPiQsd K (R.linftyToQsd K f) n = f n := by
  change R.toFunPiQsd K ((R.qsdEquivPi K).symm (R.linftyToPi K f)) n = f n
  rw [R.toFunPiQsd_qsdEquivPi_symm, R.toFunPi_linftyToPi]

/-- The canonical embedding `R.linftyToQsd K` is injective. -/
theorem linftyToQsd_injective (K : ℕ+) : Function.Injective (R.linftyToQsd K) := fun _ _ h ↦ by
  ext n; simpa only [R.toFunPiQsd_linftyToQsd] using congrArg (fun u ↦ R.toFunPiQsd K u n) h

/-- The image of `R.linftyToPi K` is dense in $L^2(\pi^{(K)}; \mathbb{C})$. -/
theorem denseRange_linftyToPi (K : ℕ+) : DenseRange (R.linftyToPi K) := by
  let e := (R.piSqrtEquiv K).toHomeomorph
  have hpre_sub : e.symm ⁻¹' (c00Submodule : Set l2Seq) ⊆ Set.range (R.linftyToPi K) := by
    intro u hu; obtain ⟨N, hN⟩ := exists_eq_zero_of_gt_of_mem_c00Submodule hu
    let g : ℕ+ → ℂ := fun n ↦ ((Real.sqrt (R.piWeight K n))⁻¹ : ℂ) * e.symm u n
    let S : Finset ℕ+ := (Finset.range N).image pnatOfNatC
    have hg_bd : Memℓp g ⊤ := memℓp_infty ⟨∑ m ∈ S, ‖g m‖, by
      rintro _ ⟨n, rfl⟩; by_cases hn : (n : ℕ) ≤ N
      · exact Finset.single_le_sum (f := fun m ↦ ‖g m‖) (fun _ _ ↦ norm_nonneg _)
          ((mem_pnatPrefixFinset_iff N n).mpr hn)
      · push Not at hn; dsimp only
        have hg0 : g n = 0 := by simp [g, hN n hn]
        rw [hg0, norm_zero]; exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _⟩
    refine ⟨⟨g, hg_bd⟩, R.toFunPi_ext K fun n ↦ ?_⟩
    rw [R.toFunPi_linftyToPi]
    change ((Real.sqrt (R.piWeight K n))⁻¹ : ℂ) * (R.piSqrtEquiv K).symm u n = R.toFunPi K u n
    rw [R.piSqrtEquiv_symm_apply_eq_toFunPi, ← mul_assoc, inv_mul_cancel₀
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (R.piWeight_pos K n)).ne'), one_mul]
  have hdense_pre : Dense (e.symm ⁻¹' (c00Submodule : Set l2Seq)) := by
    rw [dense_iff_closure_eq, ← e.symm.preimage_closure, dense_c00Submodule.closure_eq,
      Set.preimage_univ]
  exact hdense_pre.mono hpre_sub

/-- The image of `R.linftyToQsd K` is dense in $L^2(\nu^{(K)}; \mathbb{C})$. -/
theorem denseRange_linftyToQsd (K : ℕ+) : DenseRange (R.linftyToQsd K) :=
  (R.qsdEquivPi K).symm.toHomeomorph.surjective.denseRange.comp
    (R.denseRange_linftyToPi K) (R.qsdEquivPi K).symm.continuous

private lemma transProb_sq_le (Q : QMatrix ℕ+) (t : ℝ≥0) (x y : ℕ+) :
    Q.transProb t x y ^ 2 ≤ Q.transProb t x y := by
  rw [sq]; exact mul_le_of_le_one_right (Q.transProb_nonneg t x y) (Q.transProb_le_one t x y)

private lemma memℓp_sqrt_piWeight_mul_transProb (K : ℕ+) (t : ℝ≥0) (n : ℕ+) :
    Memℓp (fun m : ℕ+ ↦ (Real.sqrt (R.piWeight K m) : ℂ) *
      ((R.killedBDQMatrix K).transProb t m n : ℂ)) 2 := by
  let Q := R.killedBDQMatrix K; rw [memℓp_two_iff_summable_norm_sqC]
  refine ((Q.summable_transProb t n).mul_left (R.piWeight K n)).of_nonneg_of_le
    (fun _ ↦ sq_nonneg _) fun m ↦ ?_
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (Q.transProb_nonneg t m n), mul_pow, Real.sq_sqrt (R.piWeight_pos K m).le]
  calc R.piWeight K m * Q.transProb t m n ^ 2
      ≤ R.piWeight K m * Q.transProb t m n :=
        mul_le_mul_of_nonneg_left (transProb_sq_le Q t m n) (R.piWeight_pos K m).le
    _ = R.piWeight K n * Q.transProb t n m := R.transProb_detailedBalance K t m n

/-- Column transition kernel vector $m \mapsto P_t^{(K)}(m, n)$ inside
$L^2(\pi^{(K)}; \mathbb{C})$. -/
def transProbPiVec (K : ℕ+) (t : ℝ≥0) (n : ℕ+) : Lp ℂ 2 (R.piMeasure K) :=
  R.piSqrtEquiv K ⟨fun m ↦ (Real.sqrt (R.piWeight K m) : ℂ) *
    ((R.killedBDQMatrix K).transProb t m n : ℂ), R.memℓp_sqrt_piWeight_mul_transProb K t n⟩

@[simp, grind =]
lemma toFunPi_transProbPiVec (K : ℕ+) (t : ℝ≥0) (n m : ℕ+) :
    R.toFunPi K (R.transProbPiVec K t n) m = ((R.killedBDQMatrix K).transProb t m n : ℂ) :=
  R.toFunPi_piSqrtEquiv_sqrt_mul K _ _ m

lemma norm_transProbPiVec_le (K : ℕ+) (t : ℝ≥0) (n : ℕ+) :
    ‖R.transProbPiVec K t n‖ ≤ Real.sqrt (R.piWeight K n) := by
  let Q := R.killedBDQMatrix K
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (R.piWeight_pos K n).le, (R.norm_sq_piMeasure_eq_tsum K _).2]
  have hterm : (fun m : ℕ+ ↦ R.piWeight K m * ‖R.toFunPi K (R.transProbPiVec K t n) m‖ ^ 2) =
      fun m ↦ R.piWeight K m * Q.transProb t m n ^ 2 := funext fun m ↦ by
    rw [R.toFunPi_transProbPiVec, Complex.norm_real, Real.norm_of_nonneg (Q.transProb_nonneg t m n)]
  have hsum := (R.norm_sq_piMeasure_eq_tsum K (R.transProbPiVec K t n)).1
  rw [hterm] at hsum ⊢
  calc ∑' m : ℕ+, R.piWeight K m * Q.transProb t m n ^ 2
      ≤ ∑' m : ℕ+, R.piWeight K n * Q.transProb t n m := hsum.tsum_le_tsum (fun m ↦
        (mul_le_mul_of_nonneg_left (transProb_sq_le Q t m n) (R.piWeight_pos K m).le).trans_eq
          (R.transProb_detailedBalance K t m n)) ((Q.summable_transProb t n).mul_left _)
    _ = R.piWeight K n * ∑' m : ℕ+, Q.transProb t n m := tsum_mul_left
    _ ≤ R.piWeight K n := by
        simpa using mul_le_mul_of_nonneg_left (Q.tsum_transProb_le_one t n) (R.piWeight_pos K n).le

private lemma continuous_inner_transProbPiVec (K : ℕ+) (n : ℕ+) (u : Lp ℂ 2 (R.piMeasure K)) :
    Continuous (fun s : ℝ ↦ ⟪R.transProbPiVec K s.toNNReal n, u⟫_ℂ) := by
  let Q := R.killedBDQMatrix K
  have heq : (fun s : ℝ ↦ ⟪R.transProbPiVec K s.toNNReal n, u⟫_ℂ) =
      fun s : ℝ ↦ ∑' m : ℕ+, (R.piWeight K m : ℂ) * (Q.transProb s.toNNReal m n : ℂ) *
        R.toFunPi K u m := funext fun s ↦ by
    rw [R.inner_piMeasure_eq_tsum K]
    exact tsum_congr fun m ↦ by rw [R.toFunPi_transProbPiVec, Complex.conj_ofReal]
  rw [heq]
  have hsum_u : Summable (fun m : ℕ+ ↦ R.piWeight K m * ‖R.toFunPi K u m‖) :=
    (((R.norm_sq_piMeasure_eq_tsum K u).1.add (R.summable_piWeight K)).div_const 2).of_nonneg_of_le
      (fun m ↦ mul_nonneg (R.piWeight_pos K m).le (norm_nonneg _)) fun m ↦ by
        have hw := (R.piWeight_pos K m).le; nlinarith [sq_nonneg (‖R.toFunPi K u m‖ - 1)]
  refine continuous_tsum (fun m ↦ (continuous_const.mul
    (Complex.continuous_ofReal.comp (Q.continuous_transProb_real m n))).mul continuous_const)
    hsum_u fun m s ↦ ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (R.piWeight_pos K m).le,
    Real.norm_of_nonneg (Q.transProb_nonneg s.toNNReal m n)]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Q.transProb_le_one s.toNNReal m n)
    (R.piWeight_pos K m).le) (norm_nonneg _)).trans_eq (by rw [mul_one])

private lemma tsum_killedBDQMatrix_mul_eq_formalLKB (K : ℕ+) (w : ℕ+ → ℂ) (z : ℕ+) :
    (∑' m : ℕ+, ((R.killedBDQMatrix K) z m : ℂ) * w m) = R.formalLKB K w z := by
  let Q := R.killedBDQMatrix K
  have hs : ∀ m ∉ ({z, z + 1, z - 1} : Finset ℕ+), (Q z m : ℂ) * w m = 0 := fun m hm ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    change (R.killedBDQMatrix K z m : ℂ) * w m = 0
    rw [killedBDQMatrix_apply, ite_eq_right hm.1, ite_eq_right hm.2.1,
      ite_eq_right (fun ⟨_, h⟩ ↦ hm.2.2 h), Complex.ofReal_zero, zero_mul]
  have h1 : z ≠ z + 1 := (pnat_add_one_ne_self z).symm
  by_cases hz1 : 1 < z
  · have h2 : z ≠ z - 1 := (pnat_sub_one_ne_self hz1).symm
    have h3 : z + 1 ≠ z - 1 := (pnat_sub_one_ne_add_one hz1).symm
    rw [tsum_eq_sum hs, Finset.sum_insert (by simp [h1, h2]), Finset.sum_insert (by simp [h3]),
      Finset.sum_singleton]
    change (R.killedBDQMatrix K z z : ℂ) * w z +
      ((R.killedBDQMatrix K z (z + 1) : ℂ) * w (z + 1) +
        (R.killedBDQMatrix K z (z - 1) : ℂ) * w (z - 1)) = _
    simp only [killedBDQMatrix_apply, ite_eq_right h1.symm, ite_eq_right h2.symm,
      ite_eq_right h3.symm, hz1, and_self, ↓reduceIte, R.formalLKB_of_one_lt K w hz1]
    push_cast; ring
  · have hzeq : z = 1 := le_antisymm (not_lt.mp hz1) z.pos; subst hzeq
    have hfin : ({1, 1 + 1, (1 : ℕ+) - 1} : Finset ℕ+) = ({1, 2} : Finset ℕ+) := by decide
    rw [tsum_eq_sum hs, hfin, Finset.sum_insert (by decide), Finset.sum_singleton]
    change (R.killedBDQMatrix K 1 1 : ℂ) * w 1 + (R.killedBDQMatrix K 1 2 : ℂ) * w 2 = _
    have h12 : (1 + 1 : ℕ+) = 2 := rfl
    simp only [killedBDQMatrix_apply, R.formalLKB_one, h12]; norm_num; ring

private lemma hasDerivWithinAt_inner_transProbPiVec_c00 (K : ℕ+) (n : ℕ+)
    {w : Lp ℂ 2 (R.piMeasure K)} (hw : (R.piSqrtEquiv K).symm w ∈ c00Submodule)
    {s : ℝ} (hs : 0 ≤ s) :
    let hw_dom : w ∈ (R.opLK K).domain := by
      rw [R.opLK_def K]; exact LinearPMap.mem_unitaryConj_domain_iff.mpr
        ((R.calLKCore_le_calLK K).1 (R.calLKCore_domain K ▸ hw))
    HasDerivWithinAt (fun u : ℝ ↦ ⟪R.transProbPiVec K u.toNNReal n, w⟫_ℂ)
      ⟪R.transProbPiVec K s.toNNReal n, R.opLK K ⟨w, hw_dom⟩⟫_ℂ (Set.Ici 0) s := by
  intro hw_dom; let Q := R.killedBDQMatrix K
  obtain ⟨N, hN⟩ := exists_eq_zero_of_gt_of_mem_c00Submodule hw
  let S : Finset ℕ+ := (Finset.range N).image pnatOfNatC
  have hw_zero : ∀ m ∉ S, R.toFunPi K w m = 0 := fun m hm ↦ by
    have hgt : N < (m : ℕ) := by rw [mem_pnatPrefixFinset_iff] at hm; omega
    have hv0 := hN m hgt; rw [R.piSqrtEquiv_symm_apply] at hv0; rw [R.toFunPi_eq_coeFn]
    exact (mul_eq_zero.mp hv0).resolve_left
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (R.piWeight_pos K m)).ne')
  have hinner_fin : ∀ u : ℝ, ⟪R.transProbPiVec K u.toNNReal n, w⟫_ℂ =
      ∑ m ∈ S, ((R.piWeight K n : ℂ) * R.toFunPi K w m) * (Q.transProb u.toNNReal n m : ℂ) :=
    fun u ↦ by
      rw [R.inner_piMeasure_eq_tsum K, tsum_eq_sum (s := S) (fun m hm ↦ by simp [hw_zero m hm])]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [R.toFunPi_transProbPiVec, Complex.conj_ofReal, ← Complex.ofReal_mul,
        R.transProb_detailedBalance K u.toNNReal m n, Complex.ofReal_mul]; ring
  have hd_sum := (HasDerivWithinAt.sum (u := S) fun m _ ↦
    HasDerivWithinAt.const_mul ((R.piWeight K n : ℂ) * R.toFunPi K w m)
      (Complex.ofRealCLM.hasDerivAt.scomp_hasDerivWithinAt s
        (Q.hasDerivWithinAt_transProb_forward_of_finite_support (x := n)
          (R.killedBDQMatrix_finite_col_support K m) hs))).congr
    (fun u _ ↦ by
      simp only [Finset.sum_apply, Function.comp_apply, Complex.ofRealCLM_apply]
      exact hinner_fin u)
    (by
      simp only [Finset.sum_apply, Function.comp_apply, Complex.ofRealCLM_apply]
      exact hinner_fin s)
  refine hd_sum.congr_deriv ?_
  let Z : Finset ℕ+ := (Finset.range (N + 1)).image pnatOfNatC
  have hLKB_zero : ∀ z ∉ Z, R.formalLKB K (R.toFunPi K w) z = 0 := fun z hz ↦ by
    have hzn : N + 1 < (z : ℕ) := by rw [mem_pnatPrefixFinset_iff] at hz; omega
    have hm3 : 1 < z := by change 1 < (z : ℕ); omega
    have hwz : ∀ y ∉ S, R.toFunPi K w y = 0 := hw_zero
    have hm1 : z ∉ S := fun h ↦ by rw [mem_pnatPrefixFinset_iff] at h; omega
    have hm2 : z + 1 ∉ S := fun h ↦ by
      rw [mem_pnatPrefixFinset_iff] at h; change (z : ℕ) + 1 ≤ N at h; omega
    have hm4 : z - 1 ∉ S := fun h ↦ by
      rw [mem_pnatPrefixFinset_iff] at h
      simp only [PNat.sub_coe, hm3, ↓reduceIte, PNat.val_ofNat] at h; omega
    simp [R.formalLKB_of_one_lt K _ hm3, hwz z hm1, hwz (z + 1) hm2, hwz (z - 1) hm4]
  have hQ_supp : ∀ m ∈ S, ∀ z ∉ Z, (Q.transProb s.toNNReal n z : ℂ) * (Q z m : ℂ) = 0 := by
    intro m hm z hz
    have hmn : (m : ℕ) ≤ N := (mem_pnatPrefixFinset_iff N m).mp hm
    have hzn : N + 1 < (z : ℕ) := by rw [mem_pnatPrefixFinset_iff] at hz; omega
    have hqm : (R.killedBDQMatrix K z m : ℂ) = 0 := by
      rw [killedBDQMatrix_apply]; split_ifs with h1 h2 h3
      · subst h1; omega
      · have := congrArg PNat.val h2; change (m : ℕ) = (z : ℕ) + 1 at this; omega
      · have := congrArg PNat.val h3.2
        simp only [PNat.sub_coe, h3.1, ↓reduceIte, PNat.val_ofNat] at this; omega
      · rfl
    simp [Q, hqm]
  calc ∑ m ∈ S, ((R.piWeight K n : ℂ) * R.toFunPi K w m) *
          ((∑' z : ℕ+, Q.transProb s.toNNReal n z * Q z m) • Complex.ofRealCLM 1)
      = ∑ m ∈ S, ∑ z ∈ Z, (R.piWeight K n : ℂ) * (Q.transProb s.toNNReal n z : ℂ) *
          ((Q z m : ℂ) * R.toFunPi K w m) := Finset.sum_congr rfl fun m hm ↦ by
        simp_rw [Complex.real_smul, Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one,
          Complex.ofReal_tsum, Complex.ofReal_mul]
        rw [tsum_eq_sum (hQ_supp m hm), Finset.mul_sum]
        exact Finset.sum_congr rfl fun z _ ↦ by ring
    _ = ∑ z ∈ Z, (R.piWeight K z : ℂ) * (Q.transProb s.toNNReal z n : ℂ) *
          R.formalLKB K (R.toFunPi K w) z := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [← Finset.mul_sum, ← Complex.ofReal_mul,
          ← R.transProb_detailedBalance K s.toNNReal z n, Complex.ofReal_mul,
          ← R.tsum_killedBDQMatrix_mul_eq_formalLKB K (R.toFunPi K w) z,
          tsum_eq_sum (s := S) (fun m hm ↦ by rw [hw_zero m hm, mul_zero])]
    _ = ⟪R.transProbPiVec K s.toNNReal n, R.opLK K ⟨w, hw_dom⟩⟫_ℂ := by
        rw [R.inner_piMeasure_eq_tsum K,
          tsum_eq_sum (s := Z) (fun z hz ↦ by rw [R.toFunPi_opLK, hLKB_zero z hz, mul_zero])]
        exact Finset.sum_congr rfl fun z _ ↦ by
          rw [R.toFunPi_transProbPiVec, Complex.conj_ofReal, R.toFunPi_opLK]

private lemma inner_transProbPiVec_psiVec_integral (K : ℕ+) (t : ℝ≥0) (n : ℕ+) (j : ℕ) :
    ⟪R.transProbPiVec K t n, R.psiVec K j⟫_ℂ - ⟪R.transProbPiVec K 0 n, R.psiVec K j⟫_ℂ =
      (-(R.rhoSeq K j : ℂ)) *
        ∫ s in (0 : ℝ)..(t : ℝ), ⟪R.transProbPiVec K s.toNNReal n, R.psiVec K j⟫_ℂ := by
  have hcl : (R.calLKCore K).IsClosable := (R.calLKCore_isEssentiallySelfAdjoint K).isClosable
  have hφ_mem : (R.phiVec K j, R.calLK K ⟨R.phiVec K j, R.phiVec_mem_calLK_domain K j⟩) ∈
      _root_.closure ((R.calLKCore K).graph : Set (l2Seq × l2Seq)) := by
    rw [← Submodule.topologicalClosure_coe, hcl.graph_closure_eq_closure_graph, ← R.calLK_def K]
    exact (R.calLK K).mem_graph ⟨R.phiVec K j, R.phiVec_mem_calLK_domain K j⟩
  obtain ⟨p, hp_mem, hp_tend⟩ := mem_closure_iff_seq_limit.mp hφ_mem
  choose u hu1 hu2 using fun m : ℕ ↦ (R.calLKCore K).mem_graph_iff.mp (hp_mem m)
  let w : ℕ → Lp ℂ 2 (R.piMeasure K) := fun m ↦ R.piSqrtEquiv K (u m : l2Seq)
  have hw_c00 : ∀ m : ℕ, (R.piSqrtEquiv K).symm (w m) ∈ c00Submodule := fun m ↦ by
    rw [LinearIsometryEquiv.symm_apply_apply]; exact R.calLKCore_domain K ▸ (u m).2
  have hw_tend : Tendsto w atTop (𝓝 (R.psiVec K j)) := by
    have hu_t : Tendsto (fun m : ℕ ↦ (u m : l2Seq)) atTop (𝓝 (R.phiVec K j)) :=
      (continuous_fst.continuousAt.tendsto.comp hp_tend).congr fun m ↦ (hu1 m).symm
    change Tendsto (fun m ↦ R.piSqrtEquiv K (u m : l2Seq)) atTop _
    rw [R.psiVec_def]; exact (R.piSqrtEquiv K).continuous.continuousAt.tendsto.comp hu_t
  let hm_dom : ∀ m : ℕ, w m ∈ (R.opLK K).domain := fun m ↦ by
    rw [R.opLK_def K]; exact LinearPMap.mem_unitaryConj_domain_iff.mpr
      ((R.calLKCore_le_calLK K).1 (R.calLKCore_domain K ▸ hw_c00 m))
  have hLw_tend : Tendsto (fun m : ℕ ↦ R.opLK K ⟨w m, hm_dom m⟩) atTop
      (𝓝 ((-(R.rhoSeq K j) : ℂ) • R.psiVec K j)) := by
    have hLu_t : Tendsto (fun m : ℕ ↦ R.calLKCore K (u m)) atTop
        (𝓝 ((-(R.rhoSeq K j) : ℂ) • R.phiVec K j)) := by
      have h := (continuous_snd.continuousAt.tendsto.comp hp_tend).congr fun m ↦ (hu2 m).symm
      rwa [R.calLK_phiVec K j] at h
    have hmap : Tendsto (fun m ↦ R.piSqrtEquiv K (R.calLKCore K (u m))) atTop
        (𝓝 ((-(R.rhoSeq K j) : ℂ) • R.psiVec K j)) := by
      rw [R.psiVec_def, ← map_smul]
      exact (R.piSqrtEquiv K).continuous.continuousAt.tendsto.comp hLu_t
    refine hmap.congr fun m ↦ R.toFunPi_ext K fun z ↦ ?_
    let u' : (R.calLK K).domain := ⟨(u m : l2Seq), (R.calLKCore_le_calLK K).1 (u m).2⟩
    have hle : R.calLKCore K (u m) = R.calLK K u' := (R.calLKCore_le_calLK K).2 rfl
    have hu_eq : (fun y : ℕ+ ↦ (u' : l2Seq) y) =
        fun y ↦ (Real.sqrt (R.piWeight K y) : ℂ) * R.toFunPi K (w m) y := funext fun y ↦ by
      have := R.piSqrtEquiv_symm_apply_eq_toFunPi K (w m) y
      dsimp only [w] at this; rwa [LinearIsometryEquiv.symm_apply_apply] at this
    rw [hle, R.toFunPi_piSqrtEquiv, R.calLK_apply, R.toFunPi_opLK, hu_eq,
      R.formalLK_sqrt_piWeight_mul, ← mul_assoc,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (R.piWeight_pos K z)).ne'),
      one_mul]
  have hseq : ∀ m : ℕ, ⟪R.transProbPiVec K t n, w m⟫_ℂ - ⟪R.transProbPiVec K 0 n, w m⟫_ℂ =
      ∫ s in (0 : ℝ)..(t : ℝ), ⟪R.transProbPiVec K s.toNNReal n, R.opLK K ⟨w m, hm_dom m⟩⟫_ℂ :=
    fun m ↦ by
      have hint_val := intervalIntegral.integral_eq_sub_of_hasDeriv_right
        (f := fun s : ℝ ↦ ⟪R.transProbPiVec K s.toNNReal n, w m⟫_ℂ)
        (f' := fun s : ℝ ↦ ⟪R.transProbPiVec K s.toNNReal n, R.opLK K ⟨w m, hm_dom m⟩⟫_ℂ)
        (a := 0) (b := (t : ℝ)) (R.continuous_inner_transProbPiVec K n (w m)).continuousOn
        (fun s hs ↦ by
          rw [min_eq_left t.coe_nonneg, max_eq_right t.coe_nonneg] at hs
          exact (R.hasDerivWithinAt_inner_transProbPiVec_c00 K n (hw_c00 m) hs.1.le).mono
            fun x hx ↦ hs.1.le.trans hx.le)
        ((R.continuous_inner_transProbPiVec K n (R.opLK K ⟨w m, hm_dom m⟩)).intervalIntegrable 0 t)
      simpa only [Real.toNNReal_zero, Real.toNNReal_coe] using hint_val.symm
  have hL : Tendsto (fun m : ℕ ↦ ⟪R.transProbPiVec K t n, w m⟫_ℂ - ⟪R.transProbPiVec K 0 n, w m⟫_ℂ)
      atTop (𝓝 (⟪R.transProbPiVec K t n, R.psiVec K j⟫_ℂ -
        ⟪R.transProbPiVec K 0 n, R.psiVec K j⟫_ℂ)) :=
    (tendsto_const_nhds.inner hw_tend).sub (tendsto_const_nhds.inner hw_tend)
  have hR_int : Tendsto (fun m : ℕ ↦
      ∫ s in (0 : ℝ)..(t : ℝ), ⟪R.transProbPiVec K s.toNNReal n, R.opLK K ⟨w m, hm_dom m⟩⟫_ℂ)
      atTop (𝓝 (∫ s in (0 : ℝ)..(t : ℝ),
        ⟪R.transProbPiVec K s.toNNReal n, (-(R.rhoSeq K j) : ℂ) • R.psiVec K j⟫_ℂ)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (by simpa only [mul_zero] using ((tendsto_iff_norm_sub_tendsto_zero.mp hLw_tend).const_mul
        (Real.sqrt (R.piWeight K n))).const_mul (t : ℝ)))
    rw [← intervalIntegral.integral_sub
      ((R.continuous_inner_transProbPiVec K n _).intervalIntegrable 0 t)
      ((R.continuous_inner_transProbPiVec K n _).intervalIntegrable 0 t)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦ ?_).trans_eq
      (by rw [sub_zero, abs_of_nonneg t.coe_nonneg, mul_comm])
    rw [← inner_sub_right]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (R.norm_transProbPiVec_le K s.toNNReal n) (norm_nonneg _))
  have huniq := tendsto_nhds_unique (by simpa only [hseq] using hL) hR_int
  simp_rw [inner_smul_right] at huniq
  rw [intervalIntegral.integral_const_mul] at huniq
  exact huniq

private lemma transProbPiVec_eq_killedSemigroupOp (K : ℕ+) (t : ℝ≥0) (n : ℕ+) :
    R.transProbPiVec K t n = R.killedSemigroupOp K (t : ℝ) (R.transProbPiVec K 0 n) := by
  apply (R.psiBasis K).repr.injective; ext j
  rw [R.repr_killedSemigroupOp K t.coe_nonneg, HilbertBasis.repr_apply_apply,
    HilbertBasis.repr_apply_apply, R.psiBasis_apply]
  let g : ℝ → ℂ := fun s ↦ ⟪R.transProbPiVec K s.toNNReal n, R.psiVec K j⟫_ℂ
  have hg_cont : Continuous g := R.continuous_inner_transProbPiVec K n (R.psiVec K j)
  have hode_real : ∀ s ≥ (0 : ℝ), g s = g 0 + (-(R.rhoSeq K j) : ℂ) * ∫ u in (0 : ℝ)..s, g u :=
    fun s hs ↦ by
      have h := R.inner_transProbPiVec_psiVec_integral K s.toNNReal n j
      dsimp only [g]; rw [← Real.toNNReal_zero, Real.coe_toNNReal s hs] at h; linear_combination h
  have hg_deriv : ∀ s ≥ (0 : ℝ), HasDerivWithinAt g ((-(R.rhoSeq K j) : ℂ) * g s) (Set.Ici 0) s :=
    fun s hs ↦
      ((intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 s)
        (hg_cont.stronglyMeasurableAtFilter volume (nhds s)) hg_cont.continuousAt).const_mul
        (-(R.rhoSeq K j) : ℂ)).const_add (g 0) |>.hasDerivWithinAt.congr
        (fun x hx ↦ hode_real x hx) (hode_real s hs)
  let h : ℝ → ℂ := fun s ↦ Complex.exp ((R.rhoSeq K j : ℂ) * (s : ℂ)) * g s
  have hh_deriv : ∀ s ∈ Set.Ico (0 : ℝ) t, HasDerivWithinAt h 0 (Set.Ici s) s := fun s hs ↦ by
    have hexp_d : HasDerivAt (fun x : ℝ ↦ Complex.exp ((R.rhoSeq K j : ℂ) * (x : ℂ)))
        (Complex.exp ((R.rhoSeq K j : ℂ) * (s : ℂ)) * (R.rhoSeq K j : ℂ)) s :=
      (Complex.hasDerivAt_exp _).comp s
        (by simpa using (Complex.ofRealCLM.hasDerivAt.const_mul (R.rhoSeq K j : ℂ)))
    have hprod := (hexp_d.hasDerivWithinAt (s := Set.Ici 0)).mul (hg_deriv s hs.1)
    have h0 : Complex.exp ((R.rhoSeq K j : ℂ) * (s : ℂ)) * (R.rhoSeq K j : ℂ) * g s +
        Complex.exp ((R.rhoSeq K j : ℂ) * (s : ℂ)) * ((-(R.rhoSeq K j) : ℂ) * g s) = 0 := by ring
    rw [h0] at hprod; exact hprod.mono (Set.Ici_subset_Ici.mpr hs.1)
  have hconst := constant_of_has_deriv_right_zero
    ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      hg_cont).continuousOn hh_deriv (t : ℝ) ⟨t.coe_nonneg, le_rfl⟩
  have hg_sol : g (t : ℝ) = Complex.exp (-((t : ℂ) * (R.rhoSeq K j : ℂ))) * g 0 := by
    simp only [Function.comp_apply, Pi.mul_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      one_mul] at hconst
    rw [← hconst, ← mul_assoc, ← Complex.exp_add, show -((t : ℂ) * (R.rhoSeq K j : ℂ)) +
      (R.rhoSeq K j : ℂ) * (t : ℂ) = 0 by ring, Complex.exp_zero, one_mul]
  have h1 := congrArg (starRingEnd ℂ) hg_sol
  have hexp_c : Complex.exp (-((t : ℂ) * (R.rhoSeq K j : ℂ))) =
      (Real.exp (-(t : ℝ) * R.rhoSeq K j) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_neg, Complex.ofReal_exp]; ring_nf
  simpa only [g, Real.toNNReal_coe, Real.toNNReal_zero, inner_conj_symm, map_mul, hexp_c,
    Complex.conj_ofReal] using h1

/-- Compatibility of the spectral semigroup `R.killedSemigroupOp K` on $L^2(\pi^{(K)})$ with the
sample-path semigroup `R.killedSemigroupLinfty K` via `R.linftyToPi K`. -/
theorem killedSemigroupOp_linftyToPi (K : ℕ+) (t : ℝ≥0) (f : lp (fun _ : ℕ+ ↦ ℂ) ⊤) :
    R.killedSemigroupOp K (t : ℝ) (R.linftyToPi K f) =
      R.linftyToPi K (R.killedSemigroupLinfty K t f) := by
  apply R.toFunPi_ext K; intro n
  refine mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (R.piWeight_pos K n).ne') ?_
  have hLHS :
      (R.piWeight K n : ℂ) * R.toFunPi K (R.killedSemigroupOp K (t : ℝ) (R.linftyToPi K f)) n =
      ⟪R.transProbPiVec K 0 n, R.killedSemigroupOp K (t : ℝ) (R.linftyToPi K f)⟫_ℂ := by
    rw [R.inner_piMeasure_eq_tsum K, tsum_eq_single n fun m hm ↦ by
      simp [R.toFunPi_transProbPiVec, (R.killedBDQMatrix K).transProb_zero_of_ne hm]]
    simp [R.toFunPi_transProbPiVec, (R.killedBDQMatrix K).transProb_zero_self]
  have hRHS :
      (R.piWeight K n : ℂ) * R.toFunPi K (R.linftyToPi K (R.killedSemigroupLinfty K t f)) n =
      ⟪R.transProbPiVec K t n, R.linftyToPi K f⟫_ℂ := by
    rw [R.toFunPi_linftyToPi, R.killedSemigroupLinfty_apply, R.killedPathExpectation_eq_tsum,
      R.inner_piMeasure_eq_tsum K, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [R.toFunPi_transProbPiVec, R.toFunPi_linftyToPi, Complex.conj_ofReal, ← mul_assoc,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, R.transProb_detailedBalance K t m n]
  rw [hLHS, hRHS, ← ContinuousLinearMap.adjoint_inner_left,
    (R.killedSemigroupOp_isSelfAdjoint K (t : ℝ)).adjoint_eq,
    ← R.transProbPiVec_eq_killedSemigroupOp K t n]

/-- Exponential $L^2(\nu^{(K)})$ decay bound directly on the sample-path semigroup acting on
bounded sequences $f \in \ell^\infty(\mathbb{Z}_{>0}; \mathbb{C})$ (lines 318–325). -/
theorem norm_linftyToQsd_killedSemigroupLinfty_le (K : ℕ+) (t : ℝ≥0)
    (f : lp (fun _ : ℕ+ ↦ ℂ) ⊤) :
    ‖R.linftyToQsd K (R.killedSemigroupLinfty K t f)‖ ≤
      Real.exp (-(R.rhoSeq K 0 * (t : ℝ)) / 2) * ‖R.linftyToQsd K f‖ := by
  let r : ℕ+ → ℝ := fun m ↦ ‖f m‖ ^ 2
  let fSq : lp (fun _ : ℕ+ ↦ ℂ) ⊤ := ⟨fun m ↦ (r m : ℂ), memℓp_infty ⟨‖f‖ ^ 2, by
    rintro _ ⟨m, rfl⟩; dsimp only; rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (lp.norm_apply_le_norm ENNReal.top_ne_zero f m) 2⟩⟩
  have hfSq : ∀ m : ℕ+, (fSq : ℕ+ → ℂ) m = (r m : ℂ) := fun _ ↦ rfl
  have hpt : ∀ n : ℕ+,
      ‖R.toFunPiQsd K (R.linftyToQsd K (R.killedSemigroupLinfty K t f)) n‖ ^ 2 ≤
      (R.toFunPi K (R.killedSemigroupOp K (t : ℝ) (R.linftyToPi K fSq)) n).re := fun n ↦ by
    rw [R.toFunPiQsd_linftyToQsd, ← R.toFunPi_linftyToPi K (R.killedSemigroupLinfty K t f) n,
      ← R.killedSemigroupOp_linftyToPi K t f]
    refine R.killedSemigroupOp_jensen K t.coe_nonneg (R.linftyToPi K f) (R.linftyToPi K fSq)
      (fun m ↦ ?_) n
    rw [R.toFunPi_linftyToPi, R.toFunPi_linftyToPi, hfSq]; dsimp only [r]; push_cast; rfl
  let c : ℝ := (⟪R.psiVec K 0, R.constOnePi K⟫_ℂ).re
  have hconj : ∀ n : ℕ+, starRingEnd ℂ (R.toFunPi K (R.psiVec K 0) n) =
      ((R.toFunPi K (R.psiVec K 0) n).re : ℂ) := fun n ↦
    Complex.ext (by simp) (by simp [R.toFunPi_psiVec_im_eq_zero K 0 n])
  have hsum_lhs : Summable (fun n : ℕ+ ↦ R.qsdWeight K n *
      ‖R.toFunPiQsd K (R.linftyToQsd K (R.killedSemigroupLinfty K t f)) n‖ ^ 2) :=
    ((R.summable_qsdWeight K).mul_right (‖R.killedSemigroupLinfty K t f‖ ^ 2)).of_nonneg_of_le
      (fun _ ↦ mul_nonneg (R.qsdWeight_pos K _).le (sq_nonneg _)) fun n ↦ by
        rw [R.toFunPiQsd_linftyToQsd]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
          (lp.norm_apply_le_norm ENNReal.top_ne_zero _ n) 2) (R.qsdWeight_pos K n).le
  have hsum_rhs : Summable (fun n : ℕ+ ↦ R.qsdWeight K n *
      (R.toFunPi K (R.killedSemigroupOp K (t : ℝ) (R.linftyToPi K fSq)) n).re) :=
    ((Complex.reCLM.summable (R.summable_piWeight_mul_conj_mul K (R.psiVec K 0)
      (R.killedSemigroupOp K (t : ℝ) (R.linftyToPi K fSq)))).div_const c).congr fun n ↦ by
      change (R.piWeight K n * starRingEnd ℂ (R.toFunPi K (R.psiVec K 0) n) *
        R.toFunPi K (R.killedSemigroupOp K (t : ℝ) (R.linftyToPi K fSq)) n).re / c = _
      rw [R.qsdWeight_def, div_eq_mul_inv, div_eq_mul_inv, hconj, ← Complex.ofReal_mul,
        Complex.re_ofReal_mul]; ring
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, ← Real.exp_nat_mul, show (2 : ℕ) * (-(R.rhoSeq K 0 * (t : ℝ)) / 2) =
      -(R.rhoSeq K 0 * t) by push_cast; ring, R.norm_sq_qsdMeasure_eq_tsum]
  calc ∑' n : ℕ+,
        R.qsdWeight K n * ‖R.toFunPiQsd K (R.linftyToQsd K (R.killedSemigroupLinfty K t f)) n‖ ^ 2
      ≤ ∑' n : ℕ+, R.qsdWeight K n *
          (R.toFunPi K (R.killedSemigroupOp K (t : ℝ) (R.linftyToPi K fSq)) n).re :=
        hsum_lhs.tsum_le_tsum
          (fun n ↦ mul_le_mul_of_nonneg_left (hpt n) (R.qsdWeight_pos K n).le) hsum_rhs
    _ = (⟪R.psiVec K 0, R.killedSemigroupOp K (t : ℝ) (R.linftyToPi K fSq)⟫_ℂ).re * c⁻¹ := by
        rw [R.inner_piMeasure_eq_tsum K,
          Complex.re_tsum (R.summable_piWeight_mul_conj_mul K (R.psiVec K 0) _), ← tsum_mul_right]
        exact tsum_congr fun n ↦ by
          rw [R.qsdWeight_def, div_eq_mul_inv, hconj, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
          ring
    _ = Real.exp (-(R.rhoSeq K 0 * (t : ℝ))) * ‖R.linftyToQsd K f‖ ^ 2 := by
        rw [← ContinuousLinearMap.adjoint_inner_left,
          (R.killedSemigroupOp_isSelfAdjoint K (t : ℝ)).adjoint_eq,
          R.killedSemigroupOp_psiVec K t.coe_nonneg 0, inner_smul_left, Complex.conj_ofReal,
          Complex.re_ofReal_mul, R.inner_piMeasure_eq_tsum K,
          Complex.re_tsum (R.summable_piWeight_mul_conj_mul K (R.psiVec K 0) _),
          R.norm_sq_qsdMeasure_eq_tsum K (R.linftyToQsd K f), mul_assoc,
          show -(t : ℝ) * R.rhoSeq K 0 = -(R.rhoSeq K 0 * t) by ring]
        congr 1; rw [← tsum_mul_right]
        exact tsum_congr fun n ↦ by
          rw [R.qsdWeight_def, div_eq_mul_inv, R.toFunPiQsd_linftyToQsd, R.toFunPi_linftyToPi,
            hconj, hfSq, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
          dsimp only [r, c]; ring

/-- Compatibility of the $C_0$-contraction semigroup `R.killedSemigroupQsd K` on
$L^2(\nu^{(K)}; \mathbb{C})$ with the sample-path semigroup `R.killedSemigroupLinfty K` via
`R.linftyToQsd K`. -/
theorem killedSemigroupQsd_linftyToQsd (K : ℕ+) (t : ℝ≥0) (f : lp (fun _ : ℕ+ ↦ ℂ) ⊤) :
    R.killedSemigroupQsd K t (R.linftyToQsd K f) =
      R.linftyToQsd K (R.killedSemigroupLinfty K t f) := by
  rw [R.killedSemigroupQsd_apply]
  change (R.qsdEquivPi K).symm (R.killedSemigroupOp K (t : ℝ)
    (R.qsdEquivPi K ((R.qsdEquivPi K).symm (R.linftyToPi K f)))) =
    (R.qsdEquivPi K).symm (R.linftyToPi K (R.killedSemigroupLinfty K t f))
  rw [(R.qsdEquivPi K).apply_symm_apply, R.killedSemigroupOp_linftyToPi]

/-- **Proposition 1 (Section 1.3, lines 311–313)**: the sample-path killed birth-and-death
semigroup $(S_t^{(K)})_{t \ge 0}$ on $\ell^\infty(\mathbb{Z}_{>0}; \mathbb{C})$ extends uniquely
to a strongly continuous contraction semigroup on $L^2(\nu^{(K)}; \mathbb{C})$, realized by
`R.killedSemigroupQsd K` with decay bound `R.norm_killedSemigroupQsd_le`. -/
theorem proposition_one (K : ℕ+) :
    ∃! S : TauCeti.Semigroups.ContractionSemigroup (Lp ℂ 2 (R.qsdMeasure K)),
      ∀ (t : ℝ≥0) (f : lp (fun _ : ℕ+ ↦ ℂ) ⊤),
        S t (R.linftyToQsd K f) = R.linftyToQsd K (R.killedSemigroupLinfty K t f) := by
  refine ⟨R.killedSemigroupQsd K, R.killedSemigroupQsd_linftyToQsd K, fun S hS ↦ ?_⟩
  refine TauCeti.Semigroups.ContractionSemigroup.ext fun t ↦ ContinuousLinearMap.ext fun g ↦ ?_
  have heq := (R.denseRange_linftyToQsd K).equalizer (S t).continuous
    (R.killedSemigroupQsd K t).continuous (funext fun f ↦ by
      simp only [Function.comp_apply, hS t f]
      exact (R.killedSemigroupQsd_linftyToQsd K t f).symm)
  exact congrFun heq g

end ExtensionTheorem

end BirthDeathRates

end Papers.arxiv_2204_10748

end
