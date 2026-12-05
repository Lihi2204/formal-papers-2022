module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: José M. Zapata, "On the representation of
weakly maxitive monetary risk measures and their rate functions", arXiv:2207.05982 (v1),
https://arxiv.org/abs/2207.05982. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.LargeDeviations.Basic
public import Papers.arxiv_2207_05982.LaplaceMeasure
public import Papers.arxiv_2207_05982.LinearExamples

import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp

/-!
# Large Deviation Principles for Sequences of Sublinear Expectations and Classical Applications

This module formalizes Section 5 (*Large deviation principle for sequences of sublinear
expectations*), Section 1 (`Theorem 1.1`), and Remark 4.6 of José M. Zapata, *"On the
representation of weakly maxitive monetary risk measures and their rate functions"*
(`arXiv:2207.05982v1`):

1. **Lower and upper asymptotic entropies (`lowerAsymptoticEntropy`, `upperAsymptoticEntropy`)**:
   $\underline{\psi}(f) = \liminf_{n \to \infty} \frac{1}{n} \log \mathcal{E}_n(e^{n f})$ and
   $\overline{\psi}(f) = \limsup_{n \to \infty} \frac{1}{n} \log \mathcal{E}_n(e^{n f})$,
   their monetary risk measure properties, and **Lemma 5.3**:
   `SatisfiesJointMaxitivity (lowerAsymptoticEntropy ℰ) (upperAsymptoticEntropy ℰ)`.
2. **Sublinear LDP, Laplace principle, and Theorem 5.4**: exponential
   tightness (`IsSublinearExpTight`), `HasSublinearLDP`, `HasSublinearLP`, exposed locus
   `sublinearExposedLocus`, closed-set upper bound `(i)`, exposed open-set lower bound `(ii)`, and
   full LDP and LP with rate function $\overline{\psi}_{\mathcal{H}}^*$ under richness of
   $\mathcal{H}$-exposed points `(iii)`.
3. **Random-variable specialization (`Remark 4.6`, `Theorem 1.1`)**:
   application to sequences $(X_n)_{n \in \mathbb{N}}$ of measurable random variables on a
   probability space $(\Omega, \mathcal{F}, \mathbb{P})$ and bridge to
   `TauCeti.Probability.HasLDP` and `TauCeti.Probability.IsExponentiallyTight`.
4. **Classical Laplace($1/n$) example (`Example 5.5`)**: verification of
   exponential tightness, demonstration that the linear dual $\mathcal{H}_1 = \mathbb{R}^*$ has
   exposed locus $\{0\}$ (yielding a trivial lower bound on open sets $O$ avoiding $0$), full LDP
   and LP with rate function $I(x) = |x|$ via the inverted-V exposing family
   $f_a(x) = |a| - 2|x - a|$ ($a \in \mathbb{R}$), and formal witnesses for the two source
   discrepancies
   in Example 5.5 (`a ≥ 0` vs `a ∈ ℝ` at line 1069, and `sup` vs `inf` at line 1101).

## Main declarations

- `Papers.arxiv_2207_05982.lowerAsymptoticEntropy`,
  `Papers.arxiv_2207_05982.upperAsymptoticEntropy`,
  `Papers.arxiv_2207_05982.isBorelMonetaryRiskMeasure_lowerAsymptoticEntropy`,
  `Papers.arxiv_2207_05982.isBorelMonetaryRiskMeasure_upperAsymptoticEntropy`,
  `Papers.arxiv_2207_05982.satisfiesJointMaxitivity_asymptoticEntropy`.
- `Papers.arxiv_2207_05982.IsSublinearExpTight`, `Papers.arxiv_2207_05982.HasSublinearLDP`,
  `Papers.arxiv_2207_05982.HasSublinearLP`, `Papers.arxiv_2207_05982.sublinearExposedLocus`,
  `Papers.arxiv_2207_05982.theorem_5_4`.
- `Papers.arxiv_2207_05982.probAsymptoticLowerEntropy`,
  `Papers.arxiv_2207_05982.probAsymptoticUpperEntropy`,
  `Papers.arxiv_2207_05982.IsRandomVarExpTight`, `Papers.arxiv_2207_05982.theorem_1_1`,
  `Papers.arxiv_2207_05982.theorem_1_1_tauCeti_hasLDP`.
- `Papers.arxiv_2207_05982.isSublinearExpTight_laplaceSublinearSeq`,
  `Papers.arxiv_2207_05982.exposedLocus_laplaceSublinearSeq_dualContinuousSet`,
  `Papers.arxiv_2207_05982.isExposingFamily_laplaceSublinearSeq_invertedVFun`,
  `Papers.arxiv_2207_05982.laplaceSublinearSeq_hasSublinearLDP_and_LP`,
  `Papers.arxiv_2207_05982.laplaceScaleMeasure_hasLDP_and_isGoodRateFunction`,
  `Papers.arxiv_2207_05982.example55_nonneg_index_erratum_witness`,
  `Papers.arxiv_2207_05982.example55_sup_vs_inf_upper_bound_erratum_witness`.

## Source correspondence

- Section 5 (`\label{sec:LDsublinearExp}`, lines 949–987 of `submissionJMAA.tex`), Lemma
  `\label{lem:joinMax}`: `lowerAsymptoticEntropy`, `upperAsymptoticEntropy`,
  `isBorelMonetaryRiskMeasure_lowerAsymptoticEntropy`,
  `isBorelMonetaryRiskMeasure_upperAsymptoticEntropy`,
  `satisfiesJointMaxitivity_asymptoticEntropy`.
- Section 5, Theorem `\label{thm:sublinear}` (`\eqref{eq:LP2}`, `\eqref{eq:richExpPoints}`, lines
  988–1037): `IsSublinearExpTight`, `HasSublinearLDP`, `HasSublinearLP`, `sublinearExposedLocus`,
  `theorem_5_4`.
- Section 1 (`Theorem \ref{thm:linear}`, lines 252–275) and Remark 4.6 (lines 650–674):
  `probAsymptoticLowerEntropy`, `probAsymptoticUpperEntropy`, `IsRandomVarExpTight`,
  `theorem_1_1`, `theorem_1_1_tauCeti_hasLDP`.
- Section 5, Example `\label{ex:classical}` (lines 1042–1109):
  `isSublinearExpTight_laplaceSublinearSeq`,
  `exposedLocus_laplaceSublinearSeq_dualContinuousSet`,
  `isExposingFamily_laplaceSublinearSeq_invertedVFun`,
  `laplaceSublinearSeq_hasSublinearLDP_and_LP`,
  `laplaceScaleMeasure_hasLDP_and_isGoodRateFunction`,
  `example55_nonneg_index_erratum_witness`,
  `example55_sup_vs_inf_upper_bound_erratum_witness`.

## Formalization Notes

In Section 5, Example `\label{ex:classical}` of `arXiv:2207.05982v1`:
- Line 1069 defines $\mathcal{H}_2 := \{f_a : a \ge 0\}$, whereas lines 1074 and 1088 index $f_a$
  over all $a \in \mathbb{R}$; restricting to $a \ge 0$ gives $\sup_{a \ge 0} f_a(-1) = -2 \ne
  |-1| = 1$ (`example55_nonneg_index_erratum_witness`).
- Line 1101 writes the LDP upper bound as $-\sup_{y \in \mathrm{cl}(A)} |y|$ instead of
  $-\inf_{y \in \mathrm{cl}(A)} |y|$; on $A = [0, 1]$, $\limsup_{n \to \infty} \frac{1}{n}
  \log \mathbb{P}(X_n \in [0, 1]) = 0 = -\inf_{y \in [0, 1]} |y| \ne -1 = -\sup_{y \in [0, 1]} |y|$
  (`example55_sup_vs_inf_upper_bound_erratum_witness`).
-/

public section

namespace Papers.arxiv_2207_05982

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

/-! ### 1. Lower and Upper Asymptotic Entropies and Joint Maxitivity (`Lemma 5.3`) -/

section AsymptoticEntropy

private lemma coe_nat_mul_ne_top {E : Type*} [MeasurableSpace E] (n : ℕ)
    (f : BorelBotFun E) (x : E) :
    ((n : ℝ) : EReal) * f x ≠ ⊤ := by
  cases hfx : f x with
  | bot =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
      rw [EReal.coe_mul_bot_of_pos hpos]
      simp
  | coe r =>
    rw [← EReal.coe_mul]
    exact EReal.coe_ne_top _
  | top => exact (f.apply_ne_top x hfx).elim

/-- Exponential scaling $x \mapsto e^{n f(x)}$ in `BorelNNRealFun E` for $f \in B(E)$. -/
noncomputable def expScaleFun {E : Type*} [MeasurableSpace E] (n : ℕ)
    (f : BorelBotFun E) : BorelNNRealFun E :=
  BorelNNRealFun.ofERealExp E (fun x ↦ ((n : ℝ) : EReal) * f x)
    (measurable_const.mul f.measurable) (coe_nat_mul_ne_top n f)

private lemma expScaleFun_zero {E : Type*} [MeasurableSpace E] (n : ℕ) :
    expScaleFun n (0 : BorelBotFun E) = BorelNNRealFun.const E 1 := by
  ext x
  simp [expScaleFun]

private lemma expScaleFun_mono {E : Type*} [MeasurableSpace E] (n : ℕ) {f g : BorelBotFun E}
    (hfg : f ≤ g) : expScaleFun n f ≤ expScaleFun n g := fun x ↦ by
  simp only [expScaleFun, BorelNNRealFun.ofERealExp_apply]
  have hmul : ((n : ℝ) : EReal) * f x ≤ ((n : ℝ) : EReal) * g x :=
    mul_le_mul_of_nonneg_left (hfg x) (EReal.coe_nonneg.2 (Nat.cast_nonneg n))
  have hexp : EReal.exp (((n : ℝ) : EReal) * f x) ≤ EReal.exp (((n : ℝ) : EReal) * g x) :=
    EReal.exp_monotone hmul
  have htop : EReal.exp (((n : ℝ) : EReal) * g x) ≠ ⊤ :=
    EReal.exp_eq_top_iff.not.mpr (coe_nat_mul_ne_top n g x)
  exact ENNReal.toNNReal_mono htop hexp

private lemma toNNReal_ofReal_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    (ENNReal.ofReal x).toNNReal = Real.toNNReal x := by
  apply NNReal.eq
  rw [Real.coe_toNNReal _ hx]
  exact ENNReal.toReal_ofReal hx

private lemma expScaleFun_addConst {E : Type*} [MeasurableSpace E] {n : ℕ} (hn : 1 ≤ n)
    (f : BorelBotFun E) (c : ℝ) :
    expScaleFun n (f.addConst c) =
      Real.toNNReal (Real.exp ((n : ℝ) * c)) • expScaleFun n f := by
  ext x
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  rw [BorelNNRealFun.smul_apply]
  simp only [expScaleFun, BorelNNRealFun.ofERealExp_apply, BorelBotFun.addConst_apply]
  cases hfx : f x with
  | bot =>
    rw [EReal.bot_add, EReal.coe_mul_bot_of_pos hn_pos, EReal.exp_bot, ENNReal.toNNReal_zero]
    simp
  | coe r =>
    rw [← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_mul, EReal.exp_coe, EReal.exp_coe,
      mul_add, Real.exp_add, toNNReal_ofReal_of_nonneg (by positivity),
      toNNReal_ofReal_of_nonneg (Real.exp_nonneg _), Real.toNNReal_mul (Real.exp_nonneg _),
      mul_comm]
  | top => exact (f.apply_ne_top x hfx).elim

private lemma expScaleFun_indicatorBot {E : Type*} [MeasurableSpace E] {n : ℕ} (hn : 1 ≤ n)
    (A : Set E) (hA : MeasurableSet A) :
    expScaleFun n (BorelBotFun.complIndicatorBot E A hA) =
      BorelNNRealFun.indicatorOne E A hA := by
  ext x
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  simp only [expScaleFun, BorelNNRealFun.ofERealExp_apply]
  by_cases hx : x ∈ A
  · rw [BorelBotFun.complIndicatorBot_apply_of_mem hA hx,
      BorelNNRealFun.indicatorOne_apply_of_mem hA hx]
    simp
  · rw [BorelBotFun.complIndicatorBot_apply_of_notMem hA hx,
      BorelNNRealFun.indicatorOne_apply_of_notMem hA hx]
    rw [EReal.coe_mul_bot_of_pos hn_pos]
    simp

private lemma expScaleFun_finset_sup {E : Type*} [MeasurableSpace E] (n : ℕ)
    {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (g : ι → BorelBotFun E) :
    expScaleFun n (s.sup g) = s.sup (fun i ↦ expScaleFun n (g i)) := by
  ext x
  simp only [expScaleFun, BorelNNRealFun.ofERealExp_apply]
  congr 1
  rw [BorelBotFun.finset_sup_apply]
  have hle_of_ne_top : ∀ {a b : EReal}, b ≠ ⊤ → a ≤ b →
      (EReal.exp (((n : ℝ) : EReal) * a)).toNNReal ≤
        (EReal.exp (((n : ℝ) : EReal) * b)).toNNReal := by
    intro a b hb_ne hab
    cases hb : b with
    | top => exact (hb_ne hb).elim
    | bot =>
      have ha : a = ⊥ := le_bot_iff.1 (hb ▸ hab)
      simp [ha]
    | coe r =>
      have hmul : ((n : ℝ) : EReal) * a ≤ ((n : ℝ) : EReal) * (r : EReal) :=
        mul_le_mul_of_nonneg_left (hb ▸ hab) (EReal.coe_nonneg.2 (Nat.cast_nonneg n))
      have hexp : EReal.exp (((n : ℝ) : EReal) * a) ≤ EReal.exp (((n : ℝ) : EReal) * (r : EReal)) :=
        EReal.exp_monotone hmul
      have hne : EReal.exp (((n : ℝ) : EReal) * (r : EReal)) ≠ ⊤ := by
        rw [← EReal.coe_mul, EReal.exp_coe]
        exact ENNReal.ofReal_ne_top
      exact ENNReal.toNNReal_mono hne hexp
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simp [BorelNNRealFun.ofERealExp_apply]
  | cons a t hat ht ih =>
    have ht_ne_top : t.sup (fun i ↦ g i x) ≠ ⊤ := by
      rw [ne_eq, Finset.sup_eq_top_iff]
      rintro ⟨i, -, hi⟩
      exact (g i).apply_ne_top x hi
    have hsup_ne_top : g a x ⊔ t.sup (fun i ↦ g i x) ≠ ⊤ := by
      intro h
      cases h₁ : g a x <;> cases h₂ : t.sup (fun i ↦ g i x) <;>
        simp_all [(g a).apply_ne_top x]
    rw [Finset.sup_cons, Finset.sup_cons, BorelNNRealFun.sup_apply]
    simp only [BorelNNRealFun.ofERealExp_apply]
    refine le_antisymm ?_ ?_
    · rcases le_total (g a x) (t.sup fun i ↦ g i x) with hle | hle
      · rw [sup_of_le_right hle]
        exact (hle_of_ne_top ht_ne_top le_rfl).trans (le_sup_of_le_right ih.le)
      · rw [sup_of_le_left hle]
        exact (hle_of_ne_top ((g a).apply_ne_top x) le_rfl).trans le_sup_left
    · refine sup_le (hle_of_ne_top hsup_ne_top le_sup_left) ?_
      rw [← ih]
      exact hle_of_ne_top hsup_ne_top le_sup_right

private lemma expScaleFun_bot {E : Type*} [MeasurableSpace E] {n : ℕ} (hn : 1 ≤ n) :
    expScaleFun n (⊥ : BorelBotFun E) = 0 := by
  ext x
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  rw [expScaleFun, BorelNNRealFun.ofERealExp_apply, BorelBotFun.bot_apply,
    EReal.coe_mul_bot_of_pos hn_pos]
  simp

/-- **Section 5**: lower asymptotic entropy
$\underline{\psi}(f) = \liminf_{n \to \infty} \frac{1}{n} \log \mathcal{E}_n(e^{n f})$
associated with a sequence `(ℰ n)_{n ∈ ℕ}` of functionals on $B_+(E)$. -/
@[expose] noncomputable def lowerAsymptoticEntropy {E : Type*} [MeasurableSpace E]
    (ℰ : ℕ → BorelNNRealFun E → ℝ≥0∞) (f : BorelBotFun E) : EReal :=
  liminf (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (ℰ n (expScaleFun n f))) atTop

/-- Definitional unfolding of `lowerAsymptoticEntropy`. -/
theorem lowerAsymptoticEntropy_def {E : Type*} [MeasurableSpace E]
    (ℰ : ℕ → BorelNNRealFun E → ℝ≥0∞) (f : BorelBotFun E) :
    lowerAsymptoticEntropy ℰ f =
      liminf
        (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (ℰ n (expScaleFun n f))) atTop := by
  rfl

/-- **Section 5**: upper asymptotic entropy
$\overline{\psi}(f) = \limsup_{n \to \infty} \frac{1}{n} \log \mathcal{E}_n(e^{n f})$
associated with a sequence `(ℰ n)_{n ∈ ℕ}` of functionals on $B_+(E)$. -/
@[expose] noncomputable def upperAsymptoticEntropy {E : Type*} [MeasurableSpace E]
    (ℰ : ℕ → BorelNNRealFun E → ℝ≥0∞) (f : BorelBotFun E) : EReal :=
  limsup (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (ℰ n (expScaleFun n f))) atTop

/-- Definitional unfolding of `upperAsymptoticEntropy`. -/
theorem upperAsymptoticEntropy_def {E : Type*} [MeasurableSpace E]
    (ℰ : ℕ → BorelNNRealFun E → ℝ≥0∞) (f : BorelBotFun E) :
    upperAsymptoticEntropy ℰ f =
      limsup
        (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (ℰ n (expScaleFun n f))) atTop := by
  rfl

/-- Pointwise inequality $\underline{\psi}(f) \le \overline{\psi}(f)$ for every $f \in B(E)$. -/
theorem lowerAsymptoticEntropy_le_upperAsymptoticEntropy {E : Type*} [MeasurableSpace E]
    (ℰ : ℕ → BorelNNRealFun E → ℝ≥0∞) (f : BorelBotFun E) :
    lowerAsymptoticEntropy ℰ f ≤ upperAsymptoticEntropy ℰ f :=
  liminf_le_limsup

private lemma ereal_neg_coe_add_coe_add (c : ℝ) (z : EReal) :
    ((-c : ℝ) : EReal) + ((c : EReal) + z) = z := by
  cases z with
  | bot => simp
  | top => simp
  | coe r =>
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff]
    ring

private lemma ereal_coe_add_neg_coe_add (c : ℝ) (z : EReal) :
    (c : EReal) + (((-c : ℝ) : EReal) + z) = z := by
  cases z with
  | bot => simp
  | top => simp
  | coe r =>
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff]
    ring

private noncomputable def erealAddConstOrderIso (c : ℝ) : EReal ≃o EReal where
  toFun z := (c : EReal) + z
  invFun z := ((-c : ℝ) : EReal) + z
  left_inv := ereal_neg_coe_add_coe_add c
  right_inv := ereal_coe_add_neg_coe_add c
  map_rel_iff' {a b} := by
    refine ⟨fun h ↦ ?_, fun h ↦ add_le_add_right h (c : EReal)⟩
    calc
      a = ((-c : ℝ) : EReal) + ((c : EReal) + a) := (ereal_neg_coe_add_coe_add c a).symm
      _ ≤ ((-c : ℝ) : EReal) + ((c : EReal) + b) := add_le_add_right h ((-c : ℝ) : EReal)
      _ = b := ereal_neg_coe_add_coe_add c b

private lemma liminf_coe_add_ereal (c : ℝ) (u : ℕ → EReal) :
    liminf (fun n : ℕ ↦ (c : EReal) + u n) atTop = liminf u atTop + (c : EReal) := by
  rw [add_comm, liminf_eq, liminf_eq]
  change sSup {a | ∀ᶠ (n : ℕ) in atTop, a ≤ (c : EReal) + u n} =
    (erealAddConstOrderIso c) (sSup {a | ∀ᶠ (n : ℕ) in atTop, a ≤ u n})
  refine le_antisymm (sSup_le fun a ha ↦ ?_) ?_
  · rw [← ereal_coe_add_neg_coe_add c a]
    refine (erealAddConstOrderIso c).le_iff_le.2 (le_sSup (ha.mono fun n hn ↦ ?_))
    calc
      ((-c : ℝ) : EReal) + a ≤ ((-c : ℝ) : EReal) + ((c : EReal) + u n) :=
        add_le_add_right hn ((-c : ℝ) : EReal)
      _ = u n := ereal_neg_coe_add_coe_add c (u n)
  · rw [(erealAddConstOrderIso c).map_sSup]
    refine iSup₂_le fun b hb ↦ le_sSup (hb.mono fun n hn ↦ ?_)
    exact add_le_add_right hn (c : EReal)

private lemma limsup_coe_add_ereal (c : ℝ) (u : ℕ → EReal) :
    limsup (fun n : ℕ ↦ (c : EReal) + u n) atTop = limsup u atTop + (c : EReal) := by
  rw [add_comm, limsup_eq, limsup_eq]
  change sInf {a | ∀ᶠ (n : ℕ) in atTop, (c : EReal) + u n ≤ a} =
    (erealAddConstOrderIso c) (sInf {a | ∀ᶠ (n : ℕ) in atTop, u n ≤ a})
  refine le_antisymm ?_ (le_sInf fun a ha ↦ ?_)
  · rw [(erealAddConstOrderIso c).map_sInf]
    refine le_iInf₂ fun b hb ↦ sInf_le (hb.mono fun n hn ↦ ?_)
    exact add_le_add_right hn (c : EReal)
  · rw [← ereal_coe_add_neg_coe_add c a]
    refine (erealAddConstOrderIso c).le_iff_le.2 (sInf_le (ha.mono fun n hn ↦ ?_))
    calc
      u n = ((-c : ℝ) : EReal) + ((c : EReal) + u n) :=
        (ereal_neg_coe_add_coe_add c (u n)).symm
      _ ≤ ((-c : ℝ) : EReal) + a := add_le_add_right hn ((-c : ℝ) : EReal)

private lemma asymptotic_term_addConst {E : Type*} [MeasurableSpace E]
    {ℰ : ℕ → BorelNNRealFun E → ℝ≥0∞} (hℰ : ∀ n : ℕ, IsBorelSublinearExpectation (ℰ n))
    {n : ℕ} (hn : 1 ≤ n) (f : BorelBotFun E) (c : ℝ) :
    (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (ℰ n (expScaleFun n (f.addConst c))) =
      (c : EReal) + (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (ℰ n (expScaleFun n f)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hcoe_exp :
      ((Real.toNNReal (Real.exp ((n : ℝ) * c)) : ℝ≥0) : ℝ≥0∞) =
        ENNReal.ofReal (Real.exp ((n : ℝ) * c)) := by
    rw [ENNReal.ofReal_eq_coe_nnreal (Real.exp_nonneg _)]
    congr 1
    apply NNReal.eq
    simp [Real.coe_toNNReal _ (Real.exp_nonneg _)]
  rw [expScaleFun_addConst hn f c, (hℰ n).map_smul, hcoe_exp,
    ENNReal.log_mul_add, ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp]
  cases hy : ENNReal.log (ℰ n (expScaleFun n f)) with
  | bot =>
    have hinv_pos : (0 : EReal) < (((n : ℝ)⁻¹ : ℝ) : EReal) :=
      EReal.coe_pos.2 (inv_pos.2 hn_pos)
    simp [EReal.mul_bot_of_pos hinv_pos]
  | top =>
    have hinv_pos : (0 : EReal) < (((n : ℝ)⁻¹ : ℝ) : EReal) :=
      EReal.coe_pos.2 (inv_pos.2 hn_pos)
    rw [EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), EReal.mul_top_of_pos hinv_pos,
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
  | coe r =>
    rw [← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_eq_coe_iff]
    field_simp [hn_ne]

/-- **Section 5 (line 956)**: for any sequence `(ℰ n)` of Borel sublinear expectations, the lower
asymptotic entropy $\underline{\psi}$ is a monetary risk measure on `BorelBotFun E`. -/
theorem isBorelMonetaryRiskMeasure_lowerAsymptoticEntropy {E : Type*} [MeasurableSpace E]
    {ℰ : ℕ → BorelNNRealFun E → ℝ≥0∞} (hℰ : ∀ n : ℕ, IsBorelSublinearExpectation (ℰ n)) :
    IsBorelMonetaryRiskMeasure (lowerAsymptoticEntropy ℰ) where
  map_zero := by
    rw [lowerAsymptoticEntropy_def]
    have hEq : (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (ℰ n (expScaleFun n 0))) =
        fun _ ↦ (0 : EReal) := by
      ext n
      rw [expScaleFun_zero, (hℰ n).map_const 1, ENNReal.coe_one, ENNReal.log_one, mul_zero]
    rw [hEq, liminf_const]
  mono f g hfg := by
    refine liminf_le_liminf (Eventually.of_forall fun n ↦ ?_)
    exact mul_le_mul_of_nonneg_left
      (ENNReal.log_monotone ((hℰ n).mono (expScaleFun_mono n hfg)))
      (EReal.coe_nonneg.2 (inv_nonneg.2 (Nat.cast_nonneg n)))
  map_addConst f c := by
    rw [lowerAsymptoticEntropy_def, lowerAsymptoticEntropy_def]
    have hev :
        (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (ℰ n (expScaleFun n (f.addConst c))))
          =ᶠ[atTop]
        fun n : ℕ ↦
          (c : EReal) + (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (ℰ n (expScaleFun n f)) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact asymptotic_term_addConst hℰ hn f c
    rw [liminf_congr hev, liminf_coe_add_ereal]

/-- **Section 5 (line 956)**: for any sequence `(ℰ n)` of Borel sublinear expectations, the upper
asymptotic entropy $\overline{\psi}$ is a monetary risk measure on `BorelBotFun E`. -/
theorem isBorelMonetaryRiskMeasure_upperAsymptoticEntropy {E : Type*} [MeasurableSpace E]
    {ℰ : ℕ → BorelNNRealFun E → ℝ≥0∞} (hℰ : ∀ n : ℕ, IsBorelSublinearExpectation (ℰ n)) :
    IsBorelMonetaryRiskMeasure (upperAsymptoticEntropy ℰ) where
  map_zero := by
    rw [upperAsymptoticEntropy_def]
    have hEq : (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (ℰ n (expScaleFun n 0))) =
        fun _ ↦ (0 : EReal) := by
      ext n
      rw [expScaleFun_zero, (hℰ n).map_const 1, ENNReal.coe_one, ENNReal.log_one, mul_zero]
    rw [hEq, limsup_const]
  mono f g hfg := by
    refine limsup_le_limsup (Eventually.of_forall fun n ↦ ?_)
    exact mul_le_mul_of_nonneg_left
      (ENNReal.log_monotone ((hℰ n).mono (expScaleFun_mono n hfg)))
      (EReal.coe_nonneg.2 (inv_nonneg.2 (Nat.cast_nonneg n)))
  map_addConst f c := by
    rw [upperAsymptoticEntropy_def, upperAsymptoticEntropy_def]
    have hev :
        (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (ℰ n (expScaleFun n (f.addConst c))))
          =ᶠ[atTop]
        fun n : ℕ ↦
          (c : EReal) + (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (ℰ n (expScaleFun n f)) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact asymptotic_term_addConst hℰ hn f c
    rw [limsup_congr hev, limsup_coe_add_ereal]

/-- **Lemma 5.3**: for any sequence `(ℰ n)` of Borel sublinear
expectations, the pair `(lowerAsymptoticEntropy ℰ, upperAsymptoticEntropy ℰ)` satisfies
`SatisfiesJointMaxitivity` (`Assumption 4.1`). -/
theorem satisfiesJointMaxitivity_asymptoticEntropy {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] {ℰ : ℕ → BorelNNRealFun E → ℝ≥0∞}
    (hℰ : ∀ n : ℕ, IsBorelSublinearExpectation (ℰ n)) :
    SatisfiesJointMaxitivity (lowerAsymptoticEntropy ℰ) (upperAsymptoticEntropy ℰ) where
  isBorelMonetaryRiskMeasure_low := isBorelMonetaryRiskMeasure_lowerAsymptoticEntropy hℰ
  isWeaklyMaxitiveRiskMeasure_up := by
    refine ⟨isBorelMonetaryRiskMeasure_upperAsymptoticEntropy hℰ, fun f _ N g _ hfg ↦ ?_⟩
    rcases eq_or_ne N 0 with rfl | hN
    · have hf_bot : f = ⊥ := le_bot_iff.1 (by simpa using hfg)
      rw [hf_bot, upperAsymptoticEntropy_def]
      have hev :
          (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (ℰ n (expScaleFun n ⊥))) =ᶠ[atTop]
            fun _ ↦ (⊥ : EReal) := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hpos : (0 : EReal) < (((n : ℝ)⁻¹ : ℝ) : EReal) :=
          EReal.coe_pos.2 (inv_pos.2 (Nat.cast_pos.2 hn))
        rw [expScaleFun_bot hn, (hℰ n).map_zero, ENNReal.log_zero, EReal.mul_bot_of_pos hpos]
      rw [limsup_congr hev, limsup_const]
      exact bot_le
    · have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
        Finset.univ_nonempty_iff.2 ⟨⟨0, Nat.pos_of_ne_zero hN⟩⟩
      have hev :
          (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (ℰ n (expScaleFun n f))) ≤ᶠ[atTop]
            fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) *
              ENNReal.log (∑ i : Fin N, ℰ n (expScaleFun n (g i))) := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have h1 : ℰ n (expScaleFun n f) ≤ ∑ i : Fin N, ℰ n (expScaleFun n (g i)) := by
          calc
            ℰ n (expScaleFun n f)
              ≤ ℰ n (expScaleFun n (Finset.univ.sup g)) :=
                (hℰ n).mono (expScaleFun_mono n hfg)
            _ = ℰ n (Finset.univ.sup (fun i : Fin N ↦ expScaleFun n (g i))) := by
                rw [expScaleFun_finset_sup n Finset.univ hne g]
            _ ≤ ∑ i : Fin N, ℰ n (expScaleFun n (g i)) :=
                (hℰ n).map_finset_sup_le Finset.univ _
        exact mul_le_mul_of_nonneg_left (ENNReal.log_monotone h1)
          (EReal.coe_nonneg.2 (inv_nonneg.2 (Nat.cast_nonneg n)))
      rw [upperAsymptoticEntropy_def]
      simp_rw [upperAsymptoticEntropy_def]
      exact (limsup_le_limsup hev).trans
        (limsup_inv_nat_mul_log_fin_sum_le N (fun i n ↦ ℰ n (expScaleFun n (g i))))
  map_low_le_up := lowerAsymptoticEntropy_le_upperAsymptoticEntropy ℰ
  map_usc_le_low_sup_up f _ N g _ hfg := by
    have hne : (Finset.univ : Finset (Fin (N + 1))).Nonempty := Finset.univ_nonempty
    have hev :
        (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (ℰ n (expScaleFun n f))) ≤ᶠ[atTop]
          fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) *
            ENNReal.log (∑ i : Fin (N + 1), ℰ n (expScaleFun n (g i))) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have h1 : ℰ n (expScaleFun n f) ≤ ∑ i : Fin (N + 1), ℰ n (expScaleFun n (g i)) := by
        calc
          ℰ n (expScaleFun n f)
            ≤ ℰ n (expScaleFun n (Finset.univ.sup g)) :=
              (hℰ n).mono (expScaleFun_mono n hfg)
          _ = ℰ n (Finset.univ.sup (fun i : Fin (N + 1) ↦ expScaleFun n (g i))) := by
              rw [expScaleFun_finset_sup n Finset.univ hne g]
          _ ≤ ∑ i : Fin (N + 1), ℰ n (expScaleFun n (g i)) :=
              (hℰ n).map_finset_sup_le Finset.univ _
      exact mul_le_mul_of_nonneg_left (ENNReal.log_monotone h1)
        (EReal.coe_nonneg.2 (inv_nonneg.2 (Nat.cast_nonneg n)))
    rw [lowerAsymptoticEntropy_def, lowerAsymptoticEntropy_def]
    simp_rw [upperAsymptoticEntropy_def]
    exact (liminf_le_liminf hev).trans
      (liminf_inv_nat_mul_log_fin_sum_le N (fun i n ↦ ℰ n (expScaleFun n (g i))))

/-- On any measurable set `A`, the concentration induced by `lowerAsymptoticEntropy ℰ` equals
$\liminf_{n \to \infty} \frac{1}{n} \log \mu_n(A)$ where $\mu_n = \text{sublinearCapacity }
\mathcal{E}_n$. -/
theorem riskConcentration_lowerAsymptoticEntropy {E : Type*} [MeasurableSpace E]
    (ℰ : ℕ → BorelNNRealFun E → ℝ≥0∞) {A : Set E} (hA : MeasurableSet A) :
    riskConcentration (lowerAsymptoticEntropy ℰ) A =
      liminf (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (sublinearCapacity (ℰ n) A))
        atTop := by
  rw [riskConcentration_of_measurableSet _ hA, lowerAsymptoticEntropy_def]
  refine liminf_congr ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [expScaleFun_indicatorBot hn A hA, sublinearCapacity_of_measurableSet (ℰ n) hA]

/-- On any measurable set `A`, the concentration induced by `upperAsymptoticEntropy ℰ` equals
$\limsup_{n \to \infty} \frac{1}{n} \log \mu_n(A)$ where $\mu_n = \text{sublinearCapacity }
\mathcal{E}_n$. -/
theorem riskConcentration_upperAsymptoticEntropy {E : Type*} [MeasurableSpace E]
    (ℰ : ℕ → BorelNNRealFun E → ℝ≥0∞) {A : Set E} (hA : MeasurableSet A) :
    riskConcentration (upperAsymptoticEntropy ℰ) A =
      limsup (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (sublinearCapacity (ℰ n) A))
        atTop := by
  rw [riskConcentration_of_measurableSet _ hA, upperAsymptoticEntropy_def]
  refine limsup_congr ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [expScaleFun_indicatorBot hn A hA, sublinearCapacity_of_measurableSet (ℰ n) hA]

end AsymptoticEntropy

/-! ### 2. Sublinear Exponential Tightness, LDP, LP, and `Theorem 5.4` -/

section SublinearLDPAndLP

/-- **Section 5 (lines 990–994)**: a sequence `(ℰ n)_{n ∈ ℕ}` of functionals on $B_+(E)$ is
*exponentially tight* if for every $M \in \mathbb{N}$ there exists a compact set $K \subseteq E$
such that $\limsup_{n \to \infty} \frac{1}{n} \log \mu_n(K^c) < -M$ where
$\mu_n(A) = \mathcal{E}_n(1_A)$. -/
def IsSublinearExpTight {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (ℰ : ℕ → BorelNNRealFun E → ℝ≥0∞) : Prop :=
  ∀ M : ℕ, ∃ K : Set E, IsCompact K ∧
    limsup (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (sublinearCapacity (ℰ n) Kᶜ))
      atTop < -((M : ℝ) : EReal)

/-- Definitional unfolding of `IsSublinearExpTight`. -/
theorem isSublinearExpTight_def {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (ℰ : ℕ → BorelNNRealFun E → ℝ≥0∞) :
    IsSublinearExpTight ℰ ↔ ∀ M : ℕ, ∃ K : Set E, IsCompact K ∧
      limsup (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (sublinearCapacity (ℰ n) Kᶜ))
        atTop < -((M : ℝ) : EReal) :=
  Iff.rfl

/-- **Section 5 (line 1009)**: on a Hausdorff measurable space (`[T2Space E] [OpensMeasurableSpace
E]`), exponential tightness of `(ℰ n)` is equivalent to tightness of the upper concentration
`riskConcentration (upperAsymptoticEntropy ℰ)`. -/
theorem isSublinearExpTight_iff_isTightConcentration {E : Type*} [TopologicalSpace E] [T2Space E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (ℰ : ℕ → BorelNNRealFun E → ℝ≥0∞) :
    IsSublinearExpTight ℰ ↔
      IsTightConcentration (riskConcentration (upperAsymptoticEntropy ℰ)) := by
  rw [isSublinearExpTight_def, isTightConcentration_iff_real]
  constructor
  · intro h r
    obtain ⟨M, hM⟩ := exists_nat_gt r
    obtain ⟨K, hK, hlt⟩ := h M
    refine ⟨K, hK, ?_⟩
    rw [riskConcentration_upperAsymptoticEntropy ℰ hK.isClosed.isOpen_compl.measurableSet]
    exact hlt.trans (EReal.neg_lt_neg_iff.2 (EReal.coe_lt_coe_iff.2 hM))
  · intro h M
    obtain ⟨K, hK, hlt⟩ := h (M : ℝ)
    refine ⟨K, hK, ?_⟩
    rw [riskConcentration_upperAsymptoticEntropy ℰ hK.isClosed.isOpen_compl.measurableSet] at hlt
    exact hlt

/-- **Section 5 (lines 995–1000)**: `(ℰ n)` satisfies the *large deviation principle* (LDP) with
rate function `I : E → ℝ≥0∞` if for every Borel measurable set `A`,
$-\inf_{x \in \mathrm{int}(A)} I(x) \le \liminf_{n \to \infty} \frac{1}{n} \log \mu_n(A) \le
\limsup_{n \to \infty} \frac{1}{n} \log \mu_n(A) \le -\inf_{x \in \mathrm{cl}(A)} I(x)$. -/
def HasSublinearLDP {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (ℰ : ℕ → BorelNNRealFun E → ℝ≥0∞) (I : E → ℝ≥0∞) : Prop :=
  ∀ A : Set E, MeasurableSet A →
    -((⨅ x ∈ interior A, I x : ℝ≥0∞) : EReal) ≤
        liminf (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (sublinearCapacity (ℰ n) A))
          atTop ∧
      limsup (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (sublinearCapacity (ℰ n) A))
          atTop ≤
        -((⨅ x ∈ closure A, I x : ℝ≥0∞) : EReal)

/-- Definitional unfolding of `HasSublinearLDP`. -/
theorem hasSublinearLDP_def {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (ℰ : ℕ → BorelNNRealFun E → ℝ≥0∞) (I : E → ℝ≥0∞) :
    HasSublinearLDP ℰ I ↔
      ∀ A : Set E, MeasurableSet A →
        -((⨅ x ∈ interior A, I x : ℝ≥0∞) : EReal) ≤
            liminf
              (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (sublinearCapacity (ℰ n) A))
              atTop ∧
          limsup
              (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (sublinearCapacity (ℰ n) A))
              atTop ≤
            -((⨅ x ∈ closure A, I x : ℝ≥0∞) : EReal) :=
  Iff.rfl

/-- Equivalence between `HasSublinearLDP ℰ I` and `HasRiskPairLDP` for the asymptotic entropy
pair `(lowerAsymptoticEntropy ℰ, upperAsymptoticEntropy ℰ)`. -/
theorem hasSublinearLDP_iff_hasRiskPairLDP {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (ℰ : ℕ → BorelNNRealFun E → ℝ≥0∞) (I : E → ℝ≥0∞) :
    HasSublinearLDP ℰ I ↔
      HasRiskPairLDP (lowerAsymptoticEntropy ℰ) (upperAsymptoticEntropy ℰ) I := by
  rw [hasSublinearLDP_def, hasRiskPairLDP_def]
  refine forall₂_congr fun A hA ↦ ?_
  rw [riskConcentration_lowerAsymptoticEntropy ℰ hA, riskConcentration_upperAsymptoticEntropy ℰ hA]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, liminf_le_limsup, h₂⟩, fun ⟨h₁, _, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- **Section 5 (`\eqref{eq:LP2}`, lines 1001–1006)**: `(ℰ n)` satisfies the *Laplace principle*
(LP) with rate function `I : E → ℝ≥0∞` if for all $f \in C_{\overline{\psi}}(E)$,
$\lim_{n \to \infty} \frac{1}{n} \log \mathcal{E}_n(e^{n f}) = \sup_{x \in E} \{f(x) - I(x)\}$
(stated as equality of `lowerAsymptoticEntropy ℰ f` and `upperAsymptoticEntropy ℰ f` with the
variational supremum). -/
def HasSublinearLP {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (ℰ : ℕ → BorelNNRealFun E → ℝ≥0∞) (I : E → ℝ≥0∞) : Prop :=
  ∀ f : BorelBotFun E, InContExpDomain (upperAsymptoticEntropy ℰ) f →
    lowerAsymptoticEntropy ℰ f = (⨆ x : E, (f x - (I x : EReal))) ∧
      upperAsymptoticEntropy ℰ f = (⨆ x : E, (f x - (I x : EReal)))

/-- Definitional unfolding of `HasSublinearLP`. -/
theorem hasSublinearLP_def {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (ℰ : ℕ → BorelNNRealFun E → ℝ≥0∞) (I : E → ℝ≥0∞) :
    HasSublinearLP ℰ I ↔
      ∀ f : BorelBotFun E, InContExpDomain (upperAsymptoticEntropy ℰ) f →
        lowerAsymptoticEntropy ℰ f = (⨆ x : E, (f x - (I x : EReal))) ∧
          upperAsymptoticEntropy ℰ f = (⨆ x : E, (f x - (I x : EReal))) :=
  Iff.rfl

/-- Equivalence between `HasSublinearLP ℰ I` and `HasRiskPairLP` for the asymptotic entropies. -/
theorem hasSublinearLP_iff_hasRiskPairLP {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (ℰ : ℕ → BorelNNRealFun E → ℝ≥0∞) (I : E → ℝ≥0∞) :
    HasSublinearLP ℰ I ↔
      HasRiskPairLP (lowerAsymptoticEntropy ℰ) (upperAsymptoticEntropy ℰ) I := by
  rw [hasSublinearLP_def, hasRiskPairLP_def]

/-- **Section 5 (lines 1013–1016)**: the set $\mathscr{E}$ of $\mathcal{H}$-exposed points of
$\overline{\psi}_{\mathcal{H}}^*$ admitting an exposing function $f \in \mathcal{H}$ with
$\underline{\psi}(f) = \overline{\psi}(f)$ and $f \in B_{\overline{\psi}}(E)$. -/
@[expose] noncomputable def sublinearExposedLocus {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (ℰ : ℕ → BorelNNRealFun E → ℝ≥0∞)
    (H : Set C(E, ℝ)) : Set E :=
  exposedLocus (lowerAsymptoticEntropy ℰ) (upperAsymptoticEntropy ℰ) H

/-- Definitional unfolding of `sublinearExposedLocus`. -/
theorem sublinearExposedLocus_def {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (ℰ : ℕ → BorelNNRealFun E → ℝ≥0∞) (H : Set C(E, ℝ)) :
    sublinearExposedLocus ℰ H =
      exposedLocus (lowerAsymptoticEntropy ℰ) (upperAsymptoticEntropy ℰ) H :=
  rfl

/-- **Theorem 5.4**: on a regular Hausdorff space `E`, if `(ℰ n)` is
an exponentially tight sequence of Borel sublinear expectations and `H : Set C(E, ℝ)`, then:
- `(i)` for every closed set `C ⊆ E`,
  $\limsup_{n \to \infty} \frac{1}{n} \log \mu_n(C) \le -\inf_{y \in C}
  \overline{\psi}_{\mathcal{H}}^*(y)$;
- `(ii)` for every open set `O ⊆ E`,
  $-\inf_{y \in O \cap \mathscr{E}} \overline{\psi}_{\mathcal{H}}^*(y) \le
  \liminf_{n \to \infty} \frac{1}{n} \log \mu_n(O)$;
- `(iii)` if $\inf_{x \in O} \overline{\psi}_{\mathcal{H}}^*(x) = \inf_{x \in O \cap \mathscr{E}}
  \overline{\psi}_{\mathcal{H}}^*(x)$ for every open set `O ⊆ E`, then `(ℰ n)` satisfies both
  `HasSublinearLDP` and `HasSublinearLP` with rate function
  `fun x ↦ (conjugateOn (upperAsymptoticEntropy ℰ) H x).toENNReal`. -/
theorem theorem_5_4 {E : Type*} [TopologicalSpace E] [RegularSpace E] [T2Space E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {ℰ : ℕ → BorelNNRealFun E → ℝ≥0∞}
    (hℰ : ∀ n : ℕ, IsBorelSublinearExpectation (ℰ n)) (htight : IsSublinearExpTight ℰ)
    (H : Set C(E, ℝ)) :
    (∀ C : Set E, IsClosed C →
      limsup (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (sublinearCapacity (ℰ n) C))
          atTop ≤
        -(⨅ y ∈ C, conjugateOn (upperAsymptoticEntropy ℰ) H y)) ∧
    (∀ O : Set E, IsOpen O →
      -(⨅ y ∈ O ∩ sublinearExposedLocus ℰ H, conjugateOn (upperAsymptoticEntropy ℰ) H y) ≤
        liminf (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (sublinearCapacity (ℰ n) O))
          atTop) ∧
    (HasRichExposedPoints (lowerAsymptoticEntropy ℰ) (upperAsymptoticEntropy ℰ) H →
      HasSublinearLDP ℰ (fun x ↦ (conjugateOn (upperAsymptoticEntropy ℰ) H x).toENNReal) ∧
        HasSublinearLP ℰ (fun x ↦ (conjugateOn (upperAsymptoticEntropy ℰ) H x).toENNReal)) := by
  have hJM := satisfiesJointMaxitivity_asymptoticEntropy hℰ
  have htight' := (isSublinearExpTight_iff_isTightConcentration ℰ).1 htight
  refine ⟨fun C hC ↦ ?_, fun O hO ↦ ?_, fun hrich ↦ ?_⟩
  · rw [← riskConcentration_upperAsymptoticEntropy ℰ hC.measurableSet]
    exact hJM.riskConcentration_closed_le_neg_iInf_conjugateOn H htight' hC
  · rw [← riskConcentration_lowerAsymptoticEntropy ℰ hO.measurableSet, sublinearExposedLocus_def]
    exact hJM.neg_iInf_exposedLocus_le_riskConcentration_open H htight' hO
  · obtain ⟨-, hLDP, hLP⟩ := hJM.hasRiskPairLDP_and_LP_of_hasRichExposedPoints htight' hrich
    exact ⟨(hasSublinearLDP_iff_hasRiskPairLDP ℰ _).2 hLDP,
      (hasSublinearLP_iff_hasRiskPairLP ℰ _).2 hLP⟩

end SublinearLDPAndLP

/-! ### 3. Random-Variable Specialization (`Remark 4.6`, `Theorem 1.1`, and `TauCeti` Bridge) -/

section RandomVariables

/-- Lower asymptotic entropy $\underline{\psi}(f) = \liminf_{n \to \infty} \frac{1}{n}
\log \mathbb{E}_P[e^{n f(X_n)}]$ for a sequence of `E`-valued random variables `X n`. -/
@[expose] noncomputable def probAsymptoticLowerEntropy {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] (P : Measure Ω) (X : ℕ → Ω → E) : BorelBotFun E → EReal :=
  lowerAsymptoticEntropy (fun n ↦ probBorelExpectation P (X n))

/-- Upper asymptotic entropy $\overline{\psi}(f) = \limsup_{n \to \infty} \frac{1}{n}
\log \mathbb{E}_P[e^{n f(X_n)}]$ for a sequence of `E`-valued random variables `X n`. -/
@[expose] noncomputable def probAsymptoticUpperEntropy {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] (P : Measure Ω) (X : ℕ → Ω → E) : BorelBotFun E → EReal :=
  upperAsymptoticEntropy (fun n ↦ probBorelExpectation P (X n))

/-- Exponential tightness of a sequence `(X n)_{n ∈ ℕ}` of random variables under `P`. -/
def IsRandomVarExpTight {Ω E : Type*} [TopologicalSpace E] [MeasurableSpace Ω]
    [MeasurableSpace E] (P : Measure Ω) (X : ℕ → Ω → E) : Prop :=
  IsSublinearExpTight (fun n ↦ probBorelExpectation P (X n))

/-- **Theorem 1.1 & Remark 4.6**: for a sequence `(X n)_{n ∈ ℕ}` of
measurable random variables on a probability space `(Ω, P)` taking values in a regular Hausdorff
space `E`, if `(X n)` is exponentially tight, then for any `H : Set C(E, ℝ)`:
- `(i)` closed-set upper bound $\limsup_{n \to \infty} \frac{1}{n} \log P(X_n \in C) \le
  -\inf_{y \in C} \overline{\psi}_{\mathcal{H}}^*(y)$;
- `(ii)` exposed open-set lower bound $-\inf_{y \in O \cap \mathscr{E}}
  \overline{\psi}_{\mathcal{H}}^*(y) \le \liminf_{n \to \infty} \frac{1}{n} \log P(X_n \in O)$;
- `(iii)` under `HasRichExposedPoints`, `(X n)` satisfies both the LDP and the LP with rate
  function `fun x ↦ (conjugateOn (probAsymptoticUpperEntropy P X) H x).toENNReal`. -/
theorem theorem_1_1 {Ω E : Type*} [TopologicalSpace E] [RegularSpace E] [T2Space E]
    [MeasurableSpace Ω] [MeasurableSpace E] [OpensMeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : ∀ n : ℕ, Measurable (X n)) (htight : IsRandomVarExpTight P X) (H : Set C(E, ℝ)) :
    (∀ C : Set E, IsClosed C →
      limsup (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (P (X n ⁻¹' C))) atTop ≤
        -(⨅ y ∈ C, conjugateOn (probAsymptoticUpperEntropy P X) H y)) ∧
    (∀ O : Set E, IsOpen O →
      -(⨅ y ∈ O ∩ exposedLocus (probAsymptoticLowerEntropy P X)
          (probAsymptoticUpperEntropy P X) H,
          conjugateOn (probAsymptoticUpperEntropy P X) H y) ≤
        liminf (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (P (X n ⁻¹' O))) atTop) ∧
    (HasRichExposedPoints (probAsymptoticLowerEntropy P X) (probAsymptoticUpperEntropy P X) H →
      HasSublinearLDP (fun n ↦ probBorelExpectation P (X n))
          (fun x ↦ (conjugateOn (probAsymptoticUpperEntropy P X) H x).toENNReal) ∧
        HasSublinearLP (fun n ↦ probBorelExpectation P (X n))
          (fun x ↦ (conjugateOn (probAsymptoticUpperEntropy P X) H x).toENNReal)) := by
  have hℰ : ∀ n : ℕ, IsBorelSublinearExpectation (probBorelExpectation P (X n)) :=
    fun n ↦ isBorelSublinearExpectation_probBorelExpectation P (hX n)
  obtain ⟨h1, h2, h3⟩ := theorem_5_4 hℰ htight H
  refine ⟨fun C hC ↦ ?_, fun O hO ↦ ?_, h3⟩
  · have hEq : (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (P (X n ⁻¹' C))) =
        fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log (sublinearCapacity (probBorelExpectation P (X n)) C) := by
      ext n; rw [sublinearCapacity_probBorelExpectation P (hX n) hC.measurableSet]
    rw [hEq]
    exact h1 C hC
  · have hEq : (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (P (X n ⁻¹' O))) =
        fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log (sublinearCapacity (probBorelExpectation P (X n)) O) := by
      ext n; rw [sublinearCapacity_probBorelExpectation P (hX n) hO.measurableSet]
    rw [hEq]
    change -(⨅ y ∈ O ∩ sublinearExposedLocus (fun n ↦ probBorelExpectation P (X n)) H,
        conjugateOn (upperAsymptoticEntropy (fun n ↦ probBorelExpectation P (X n))) H y) ≤
      liminf (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (sublinearCapacity (probBorelExpectation P (X n)) O)) atTop
    exact h2 O hO

/-- **Interoperability bridge with `TauCeti.Probability`**: under the hypotheses of Theorem 1.1
with `H : Set C(E, ℝ)`, the pushforward probability measures `μ n := Measure.map (X n) P` are
exponentially tight in the sense of `TauCeti.Probability.IsExponentiallyTight` at speed
`ε n = (n : ℝ≥0)⁻¹`, and whenever `HasRichExposedPoints` holds, `μ` satisfies
`TauCeti.Probability.HasLDP` with rate function
`I x = (conjugateOn (probAsymptoticUpperEntropy P X) H x).toENNReal` (which is automatically
lower semicontinuous as a pointwise supremum of continuous functions). -/
theorem theorem_1_1_tauCeti_hasLDP {Ω E : Type*} [TopologicalSpace E] [RegularSpace E] [T2Space E]
    [MeasurableSpace Ω] [MeasurableSpace E] [OpensMeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : ℕ → Ω → E}
    (hX : ∀ n : ℕ, Measurable (X n)) (htight : IsRandomVarExpTight P X) (H : Set C(E, ℝ)) :
    TauCeti.Probability.IsExponentiallyTight atTop (fun n : ℕ ↦ (n : ℝ≥0)⁻¹)
        (fun n ↦ Measure.map (X n) P) ∧
      (HasRichExposedPoints (probAsymptoticLowerEntropy P X)
          (probAsymptoticUpperEntropy P X) H →
        TauCeti.Probability.HasLDP atTop (fun n : ℕ ↦ (n : ℝ≥0)⁻¹)
          (fun n ↦ Measure.map (X n) P)
          (fun x ↦ (conjugateOn (probAsymptoticUpperEntropy P X) H x).toENNReal)) := by
  have hℰ : ∀ n : ℕ, IsBorelSublinearExpectation (probBorelExpectation P (X n)) :=
    fun n ↦ isBorelSublinearExpectation_probBorelExpectation P (hX n)
  have hJM := satisfiesJointMaxitivity_asymptoticEntropy hℰ
  have htight' := (isSublinearExpTight_iff_isTightConcentration _).1 htight
  rw [TauCeti.Probability.isExponentiallyTight_def]
  refine ⟨fun M ↦ ?_, fun hrich ↦ ?_⟩
  · obtain ⟨K, hK, hlt⟩ := htight ⌈(M : ℝ)⌉₊
    refine ⟨K, hK, ?_⟩
    have hEq :
        (fun n : ℕ ↦ (((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ENNReal.log (Measure.map (X n) P Kᶜ)) =
          fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) *
            ENNReal.log (sublinearCapacity (probBorelExpectation P (X n)) Kᶜ) := by
      ext n
      rw [Measure.map_apply (hX n) hK.isClosed.isOpen_compl.measurableSet,
        sublinearCapacity_probBorelExpectation P (hX n) hK.isClosed.isOpen_compl.measurableSet]
      simp
    have hlim_eq := congrArg (fun f ↦ limsup f atTop) hEq
    rw [hlim_eq]
    refine hlt.trans_le (EReal.neg_le_neg_iff.2 (EReal.coe_le_coe_iff.2 ?_))
    exact Nat.le_ceil (M : ℝ)
  · obtain ⟨hcoe, hLDP, -⟩ := hJM.hasRiskPairLDP_and_LP_of_hasRichExposedPoints htight' hrich
    obtain ⟨hOpen, -, hClosed⟩ :=
      (hasRiskPairLDP_iff_open_closed hJM.isBorelMonetaryRiskMeasure_low
        hJM.isWeaklyMaxitiveRiskMeasure_up.toIsBorelMonetaryRiskMeasure _).1 hLDP
    have hLSC_conj :
        LowerSemicontinuous (conjugateOn (probAsymptoticUpperEntropy P X) H) := by
      rw [lowerSemicontinuous_iff_isOpen_preimage]
      intro y
      have hpre :
          conjugateOn (probAsymptoticUpperEntropy P X) H ⁻¹' Set.Ioi y =
            ⋃ (f ∈ H), {x : E | y < ((f x : ℝ) : EReal) - probAsymptoticUpperEntropy P X
              (BorelBotFun.ofContinuousMap f)} := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Ioi, conjugateOn_def, lt_iSup_iff, Set.mem_iUnion,
          Set.mem_ofPred_eq, exists_prop]
      rw [hpre]
      refine isOpen_biUnion fun f _ ↦ ?_
      have hterm : LowerSemicontinuous (fun x : E ↦
          ((f x : ℝ) : EReal) -
            probAsymptoticUpperEntropy P X (BorelBotFun.ofContinuousMap f)) := by
        cases hc : probAsymptoticUpperEntropy P X (BorelBotFun.ofContinuousMap f) with
        | top =>
          have hfn : (fun x : E ↦ ((f x : ℝ) : EReal) - ⊤) = fun _ ↦ (⊥ : EReal) := by
            ext x; simp
          rw [hfn]; exact lowerSemicontinuous_const
        | bot =>
          have hfn : (fun x : E ↦ ((f x : ℝ) : EReal) - ⊥) = fun _ ↦ (⊤ : EReal) := by
            ext x; simp
          rw [hfn]; exact lowerSemicontinuous_const
        | coe c =>
          have hfn : (fun x : E ↦ ((f x : ℝ) : EReal) - (c : EReal)) =
              fun x : E ↦ (((f x - c : ℝ) : EReal)) := by
            ext x; simp [EReal.coe_sub]
          rw [hfn]
          exact (EReal.continuous_coe_iff.2 (f.continuous.sub continuous_const)).lowerSemicontinuous
      exact hterm.isOpen_preimage y
    have hLSC_I :
        LowerSemicontinuous
          (fun x ↦ (conjugateOn (probAsymptoticUpperEntropy P X) H x).toENNReal) := by
      rw [lowerSemicontinuous_iff_isOpen_preimage]
      intro a
      cases a with
      | top =>
        have hempty :
            (fun x ↦ (conjugateOn (probAsymptoticUpperEntropy P X) H x).toENNReal) ⁻¹'
              Set.Ioi ⊤ = ∅ := by
          ext x; simp
        rw [hempty]; exact isOpen_empty
      | coe r =>
        have hcoe' : ∀ x : E,
            ((conjugateOn (probAsymptoticUpperEntropy P X) H x).toENNReal : EReal) =
              conjugateOn (probAsymptoticUpperEntropy P X) H x := hcoe
        have hpre :
            (fun x ↦ (conjugateOn (probAsymptoticUpperEntropy P X) H x).toENNReal) ⁻¹'
              Set.Ioi (r : ℝ≥0∞) =
            conjugateOn (probAsymptoticUpperEntropy P X) H ⁻¹'
              Set.Ioi ((r : ℝ≥0∞) : EReal) := by
          ext x
          simp only [Set.mem_preimage, Set.mem_Ioi]
          conv_rhs => rw [← hcoe' x]
          rw [EReal.coe_ennreal_lt_coe_ennreal_iff]
        rw [hpre]
        exact hLSC_conj.isOpen_preimage ((r : ℝ≥0∞) : EReal)
    refine ⟨hLSC_I, fun G hG ↦ ?_, fun F hF ↦ ?_⟩
    · have h1 := hOpen G hG
      rw [riskConcentration_lowerAsymptoticEntropy _ hG.measurableSet] at h1
      have hEq :
          (fun n : ℕ ↦ (((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ENNReal.log (Measure.map (X n) P G)) =
            fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) *
              ENNReal.log (sublinearCapacity (probBorelExpectation P (X n)) G) := by
        ext n
        rw [Measure.map_apply (hX n) hG.measurableSet,
          sublinearCapacity_probBorelExpectation P (hX n) hG.measurableSet]
        simp
      have hlim_eq := congrArg (fun f ↦ liminf f atTop) hEq
      rw [hlim_eq]
      exact h1
    · have h2 := hClosed F hF
      rw [riskConcentration_upperAsymptoticEntropy _ hF.measurableSet] at h2
      have hEq :
          (fun n : ℕ ↦ (((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ENNReal.log (Measure.map (X n) P F)) =
            fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) *
              ENNReal.log (sublinearCapacity (probBorelExpectation P (X n)) F) := by
        ext n
        rw [Measure.map_apply (hX n) hF.measurableSet,
          sublinearCapacity_probBorelExpectation P (hX n) hF.measurableSet]
        simp
      have hlim_eq := congrArg (fun f ↦ limsup f atTop) hEq
      rw [hlim_eq]
      exact h2

end RandomVariables

/-! ### 4. Classical Centered Laplace($1/n$) Example (`Example 5.5`) -/

section ClassicalLaplaceExample

/-- **Example 5.5 (line 1051)**: the centered Laplace($1/n$) sequence `laplaceSublinearSeq` is
exponentially tight, witnessed by $K_{m+1} = [-(m+1), m+1]$ with
$\overline{J}_{K_{m+1}^c} = -(m+1) < -m$. -/
theorem isSublinearExpTight_laplaceSublinearSeq :
    IsSublinearExpTight laplaceSublinearSeq := by
  intro M
  refine ⟨Set.Icc (-((M + 1 : ℕ) : ℝ)) ((M + 1 : ℕ) : ℝ), isCompact_Icc, ?_⟩
  have hEq :
      (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (sublinearCapacity (laplaceSublinearSeq n)
          (Set.Icc (-((M + 1 : ℕ) : ℝ)) ((M + 1 : ℕ) : ℝ))ᶜ)) =
      fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (laplaceScaleMeasure n (Set.Icc (-((M + 1 : ℕ) : ℝ)) ((M + 1 : ℕ) : ℝ))ᶜ) := by
    ext n
    rw [sublinearCapacity_laplaceSublinearSeq n isCompact_Icc.isClosed.isOpen_compl.measurableSet]
  rw [hEq, limsup_inv_nat_mul_log_laplaceScaleMeasure_compl_Icc_nat (M + 1)]
  refine EReal.neg_lt_neg_iff.2 (EReal.coe_lt_coe_iff.2 ?_)
  exact_mod_cast Nat.lt_succ_self M

private lemma laplaceSublinearSeq_expScaleFun_continuous (n : ℕ) (f : C(ℝ, ℝ)) :
    laplaceSublinearSeq n (expScaleFun n (BorelBotFun.ofContinuousMap f)) =
      ∫⁻ x, ENNReal.ofReal (Real.exp ((n : ℝ) * f x)) ∂(laplaceScaleMeasure n) := by
  rw [laplaceSublinearSeq_apply]
  refine lintegral_congr fun x ↦ ?_
  simp only [expScaleFun, BorelNNRealFun.coe_ofERealExp_apply, BorelBotFun.ofContinuousMap_apply,
    ← EReal.coe_mul, EReal.exp_coe]

/-- **Example 5.5 (lines 1053–1056)**: on the linear dual `y : ℝ →L[ℝ] ℝ`, the lower and upper
asymptotic entropies of `laplaceSublinearSeq` equal `0` if `|y 1| < 1` and `⊤` if `1 ≤ |y 1|`. -/
theorem asymptoticEntropy_laplaceSublinearSeq_dualContinuousMap (y : ℝ →L[ℝ] ℝ) :
    (lowerAsymptoticEntropy laplaceSublinearSeq
        (BorelBotFun.ofContinuousMap (dualContinuousMap y)) =
      if |y 1| < 1 then 0 else ⊤) ∧
    (upperAsymptoticEntropy laplaceSublinearSeq
        (BorelBotFun.ofContinuousMap (dualContinuousMap y)) =
      if |y 1| < 1 then 0 else ⊤) := by
  have hy_eval : ∀ x : ℝ, dualContinuousMap y x = y 1 * x := fun x ↦ by
    rw [dualContinuousMap_apply]
    have hx : x = x • (1 : ℝ) := by simp
    calc
      y x = y (x • (1 : ℝ)) := congrArg y hx
      _ = x • y 1 := map_smul y x 1
      _ = y 1 * x := by simp [smul_eq_mul, mul_comm]
  have hEq :
      (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (laplaceSublinearSeq n
          (expScaleFun n (BorelBotFun.ofContinuousMap (dualContinuousMap y))))) =
      fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log
          (∫⁻ x, ENNReal.ofReal (Real.exp ((n : ℝ) * (y 1 * x))) ∂(laplaceScaleMeasure n)) := by
    ext n
    rw [laplaceSublinearSeq_expScaleFun_continuous n (dualContinuousMap y)]
    simp only [hy_eval]
  split_ifs with hy1
  · rw [lowerAsymptoticEntropy_def, upperAsymptoticEntropy_def, hEq]
    exact ⟨(tendsto_inv_nat_mul_log_lintegral_exp_mul_of_abs_lt_one hy1).liminf_eq,
      (tendsto_inv_nat_mul_log_lintegral_exp_mul_of_abs_lt_one hy1).limsup_eq⟩
  · push Not at hy1
    rw [lowerAsymptoticEntropy_def, upperAsymptoticEntropy_def, hEq]
    exact ⟨(tendsto_inv_nat_mul_log_lintegral_exp_mul_of_one_le_abs hy1).liminf_eq,
      (tendsto_inv_nat_mul_log_lintegral_exp_mul_of_one_le_abs hy1).limsup_eq⟩

/-- **Example 5.5 (lines 1057–1060)**: with $\mathcal{H}_1 = \mathbb{R}^*$, the conjugate rate
function is $\overline{\psi}_{\mathcal{H}_1}^*(x) = |x|$ for all $x \in \mathbb{R}$. -/
theorem conjugateOn_laplaceSublinearSeq_dualContinuousSet (x : ℝ) :
    conjugateOn (upperAsymptoticEntropy laplaceSublinearSeq) (dualContinuousSet ℝ) x =
      ((|x| : ℝ) : EReal) := by
  rw [conjugateOn_def]
  refine le_antisymm (iSup₂_le fun f hf ↦ ?_) ?_
  · obtain ⟨y, rfl⟩ := Set.mem_range.1 hf
    rw [(asymptoticEntropy_laplaceSublinearSeq_dualContinuousMap y).2, dualContinuousMap_apply]
    have hyx : y x = y 1 * x := by
      have hx : x = x • (1 : ℝ) := by simp
      calc
        y x = y (x • (1 : ℝ)) := congrArg y hx
        _ = x • y 1 := map_smul y x 1
        _ = y 1 * x := by simp [smul_eq_mul, mul_comm]
    split_ifs with hy1
    · rw [sub_zero, EReal.coe_le_coe_iff, hyx]
      calc
        y 1 * x ≤ |y 1 * x| := le_abs_self _
        _ = |y 1| * |x| := abs_mul _ _
        _ ≤ 1 * |x| := mul_le_mul_of_nonneg_right hy1.le (abs_nonneg x)
        _ = |x| := one_mul _
    · simp
  · refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
    obtain ⟨r₁, hrr₁, hr₁x⟩ := EReal.lt_iff_exists_real_btwn.1 hr
    rw [EReal.coe_lt_coe_iff] at hr₁x
    refine hrr₁.le.trans ?_
    by_cases hx0 : x = 0
    · subst hx0
      let y₀ : ℝ →L[ℝ] ℝ := 0
      refine (EReal.coe_le_coe_iff.2 (by linarith [abs_nonneg (0 : ℝ)])).trans ?_
      refine le_iSup₂_of_le (dualContinuousMap y₀)
        (dualContinuousMap_mem_dualContinuousSet y₀) ?_
      rw [(asymptoticEntropy_laplaceSublinearSeq_dualContinuousMap y₀).2]
      simp [y₀]
    · have hx_pos : 0 < |x| := abs_pos.2 hx0
      let t : ℝ := max 0 (r₁ / |x|)
      have ht0 : 0 ≤ t := le_max_left _ _
      have ht_lt1 : t < 1 :=
        max_lt zero_lt_one ((div_lt_one hx_pos).2 hr₁x)
      have hmul : r₁ ≤ t * |x| :=
        (div_le_iff₀ hx_pos).1 (le_max_right _ _)
      let sgn : ℝ := if 0 ≤ x then 1 else -1
      have hsgn_abs : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
      have hsgn_mul : sgn * x = |x| := by
        dsimp [sgn]; split_ifs with hxp
        · rw [one_mul, abs_of_nonneg hxp]
        · rw [abs_of_neg (not_le.1 hxp)]; ring
      let y : ℝ →L[ℝ] ℝ := (t * sgn) • ContinuousLinearMap.id ℝ ℝ
      have hy1_abs : |y 1| < 1 := by
        have hy1 : y 1 = t * sgn := by simp [y, smul_eq_mul]
        rw [hy1, abs_mul, abs_of_nonneg ht0, hsgn_abs, mul_one]
        exact ht_lt1
      have hyx_val : y x = t * |x| := by
        have : y x = t * (sgn * x) := by simp [y, smul_eq_mul, mul_assoc]
        rw [this, hsgn_mul]
      refine (EReal.coe_le_coe_iff.2 hmul).trans ?_
      refine le_iSup₂_of_le (dualContinuousMap y)
        (dualContinuousMap_mem_dualContinuousSet y) ?_
      rw [(asymptoticEntropy_laplaceSublinearSeq_dualContinuousMap y).2,
        ite_eq_left_of_eq_true _ _ (eq_true hy1_abs),
        sub_zero, dualContinuousMap_apply, hyx_val]

/-- **Example 5.5 (lines 1061–1063)**: with $\mathcal{H}_1 = \mathbb{R}^*$, the only exposed
point is `0` (`exposedLocus ... = {0}`), so for any open set `O` avoiding `0`, the Gärtner–Ellis
lower bound $-\inf_{y \in O \cap \mathscr{E}_1} \overline{\psi}_{\mathcal{H}_1}^*(y)$ equals
`⊥` (`-∞`). -/
theorem exposedLocus_laplaceSublinearSeq_dualContinuousSet :
    exposedLocus (lowerAsymptoticEntropy laplaceSublinearSeq)
      (upperAsymptoticEntropy laplaceSublinearSeq) (dualContinuousSet ℝ) = {0} := by
  ext x
  rw [mem_exposedLocus_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨f, hf_exp, -, -⟩
    obtain ⟨hfH, hstrict⟩ := (isHExposingFun_def _ _ _ _).1 hf_exp
    obtain ⟨y, rfl⟩ := Set.mem_range.1 hfH
    have hyx : ∀ z : ℝ, dualContinuousMap y z = y 1 * z := fun z ↦ by
      rw [dualContinuousMap_apply]
      have hz : z = z • (1 : ℝ) := by simp
      calc
        y z = y (z • (1 : ℝ)) := congrArg y hz
        _ = z • y 1 := map_smul y z 1
        _ = y 1 * z := by simp [smul_eq_mul, mul_comm]
    by_contra hx0
    have hlt_two := hstrict (2 * x) (fun h ↦ hx0 (by linarith))
    have hlt_zero := hstrict 0 (Ne.symm hx0)
    rw [conjugateOn_laplaceSublinearSeq_dualContinuousSet,
      conjugateOn_laplaceSublinearSeq_dualContinuousSet, hyx, hyx, ← EReal.coe_sub,
      ← EReal.coe_sub, EReal.coe_lt_coe_iff, abs_mul, abs_of_pos zero_lt_two] at hlt_two
    rw [conjugateOn_laplaceSublinearSeq_dualContinuousSet,
      conjugateOn_laplaceSublinearSeq_dualContinuousSet, hyx, hyx, abs_zero, mul_zero,
      ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_lt_coe_iff] at hlt_zero
    linarith
  · rintro rfl
    refine ⟨dualContinuousMap 0, ?_, ?_, ?_⟩
    · rw [isHExposingFun_def]
      refine ⟨dualContinuousMap_mem_dualContinuousSet 0, fun y hy0 ↦ ?_⟩
      rw [conjugateOn_laplaceSublinearSeq_dualContinuousSet,
        conjugateOn_laplaceSublinearSeq_dualContinuousSet, dualContinuousMap_apply,
        dualContinuousMap_apply]
      simp [abs_pos.2 hy0]
    · rw [(asymptoticEntropy_laplaceSublinearSeq_dualContinuousMap 0).1,
        (asymptoticEntropy_laplaceSublinearSeq_dualContinuousMap 0).2]
    · rw [inExpDomain_iff]
      refine ⟨2, one_lt_two, ?_⟩
      have h0 : (BorelBotFun.ofContinuousMap (dualContinuousMap (0 : ℝ →L[ℝ] ℝ))).posSMul 2
          zero_le_two = 0 := by
        ext z; simp [BorelBotFun.posSMul_apply, dualContinuousMap_apply]
      rw [h0, (isBorelMonetaryRiskMeasure_upperAsymptoticEntropy
        isBorelSublinearExpectation_laplaceSublinearSeq).map_zero]
      exact EReal.zero_lt_top

/-- **Example 5.5 (lines 1072–1091)**: the inverted-V family `(invertedVFun a)_{a ∈ ℝ}` is an
`IsExposingFamily` (`Examples 4.9(3)`) for `laplaceSublinearSeq`. -/
theorem isExposingFamily_laplaceSublinearSeq_invertedVFun :
    IsExposingFamily (lowerAsymptoticEntropy laplaceSublinearSeq)
      (upperAsymptoticEntropy laplaceSublinearSeq) invertedVFun := by
  rw [isExposingFamily_def]
  have h0_ent : ∀ a : ℝ,
      lowerAsymptoticEntropy laplaceSublinearSeq
          (BorelBotFun.ofContinuousMap (invertedVFun a)) = 0 ∧
        upperAsymptoticEntropy laplaceSublinearSeq
          (BorelBotFun.ofContinuousMap (invertedVFun a)) = 0 := by
    intro a
    have hEq :
        (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log (laplaceSublinearSeq n
            (expScaleFun n (BorelBotFun.ofContinuousMap (invertedVFun a))))) =
        fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log
            (∫⁻ x, ENNReal.ofReal (Real.exp ((n : ℝ) * invertedVFun a x))
              ∂(laplaceScaleMeasure n)) := by
      ext n
      exact congrArg (fun z ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log z)
        (laplaceSublinearSeq_expScaleFun_continuous n (invertedVFun a))
    rw [lowerAsymptoticEntropy_def, upperAsymptoticEntropy_def, hEq]
    exact ⟨(tendsto_inv_nat_mul_log_lintegral_exp_invertedVFun a).liminf_eq,
      (tendsto_inv_nat_mul_log_lintegral_exp_invertedVFun a).limsup_eq⟩
  refine ⟨fun a ↦ ?_, fun a x ↦ ?_, fun x y hyx ↦ ?_⟩
  · refine ⟨?_, (h0_ent a).2, (h0_ent a).1⟩
    rw [inExpDomain_iff]
    refine ⟨2, one_lt_two, ?_⟩
    have hle_const : (BorelBotFun.ofContinuousMap (invertedVFun a)).posSMul 2 zero_le_two ≤
        BorelBotFun.const ℝ (2 * |a|) := fun x ↦ by
      rw [BorelBotFun.posSMul_apply, BorelBotFun.ofContinuousMap_apply, BorelBotFun.const_apply,
        ← EReal.coe_mul, EReal.coe_le_coe_iff]
      have h1 : invertedVFun a x ≤ |a| := by
        rw [invertedVFun_apply]
        exact sub_le_self _ (mul_nonneg zero_le_two (abs_nonneg _))
      linarith
    have hmono := (isBorelMonetaryRiskMeasure_upperAsymptoticEntropy
      isBorelSublinearExpectation_laplaceSublinearSeq).mono hle_const
    rw [(isBorelMonetaryRiskMeasure_upperAsymptoticEntropy
      isBorelSublinearExpectation_laplaceSublinearSeq).map_const] at hmono
    exact lt_of_le_of_lt hmono (EReal.coe_lt_top _)
  · rw [invertedVFun_self]
    exact invertedVFun_le_abs a x
  · rw [invertedVFun_self]
    exact invertedVFun_lt_abs_of_ne hyx

/-- **Example 5.5 (lines 1098–1109)**: via `Examples 4.9(3)` (`IsExposingFamily`) and
`Theorem 5.4(iii)`, `laplaceSublinearSeq` satisfies both `HasSublinearLDP` and `HasSublinearLP`
with rate function $I(x) = |x|$ (`fun x : ℝ ↦ ENNReal.ofReal |x|`). -/
theorem laplaceSublinearSeq_hasSublinearLDP_and_LP :
    HasSublinearLDP laplaceSublinearSeq (fun x : ℝ ↦ ENNReal.ofReal |x|) ∧
      HasSublinearLP laplaceSublinearSeq (fun x : ℝ ↦ ENNReal.ofReal |x|) := by
  have hJM := satisfiesJointMaxitivity_asymptoticEntropy
    isBorelSublinearExpectation_laplaceSublinearSeq
  have htight' := (isSublinearExpTight_iff_isTightConcentration laplaceSublinearSeq).1
    isSublinearExpTight_laplaceSublinearSeq
  obtain ⟨hrate, hLDP, hLP⟩ :=
    isExposingFamily_laplaceSublinearSeq_invertedVFun.minRateFunction_and_LDP_LP hJM htight'
  have hI_eq :
      (fun x : ℝ ↦
          (conjugateOn (upperAsymptoticEntropy laplaceSublinearSeq)
            (Set.range invertedVFun) x).toENNReal) =
        fun x : ℝ ↦ ENNReal.ofReal |x| := by
    ext x
    have hc : conjugateOn (upperAsymptoticEntropy laplaceSublinearSeq)
        (Set.range invertedVFun) x = ((|x| : ℝ) : EReal) := by
      rw [(hrate x).2.2]
      have hsup : (⨆ a : ℝ, ((invertedVFun a x : ℝ) : EReal)) = ((|x| : ℝ) : EReal) := by
        refine le_antisymm (iSup_le fun a ↦ EReal.coe_le_coe_iff.2 (invertedVFun_le_abs a x)) ?_
        refine le_iSup_of_le x ?_
        rw [invertedVFun_self]
      exact hsup
    rw [hc]
    simp [EReal.toENNReal]
  rw [hI_eq] at hLDP hLP
  exact ⟨(hasSublinearLDP_iff_hasRiskPairLDP laplaceSublinearSeq _).2 hLDP,
    (hasSublinearLP_iff_hasRiskPairLP laplaceSublinearSeq _).2 hLP⟩

/-- **Example 5.5 (`TauCeti.Probability` LDP & good rate function)**: the centered Laplace($1/n$)
probability measures `laplaceScaleMeasure` satisfy `TauCeti.Probability.HasLDP` at speed
`(n : ℝ≥0)⁻¹` with good rate function `I(x) = ENNReal.ofReal |x|`. -/
theorem laplaceScaleMeasure_hasLDP_and_isGoodRateFunction :
    TauCeti.Probability.IsGoodRateFunction (fun x : ℝ ↦ ENNReal.ofReal |x|) ∧
      TauCeti.Probability.HasLDP atTop (fun n : ℕ ↦ (n : ℝ≥0)⁻¹) laplaceScaleMeasure
        (fun x : ℝ ↦ ENNReal.ofReal |x|) := by
  have hJM := satisfiesJointMaxitivity_asymptoticEntropy
    isBorelSublinearExpectation_laplaceSublinearSeq
  have htight' := (isSublinearExpTight_iff_isTightConcentration laplaceSublinearSeq).1
    isSublinearExpTight_laplaceSublinearSeq
  have hI_eq :
      (fun x : ℝ ↦ ENNReal.ofReal |x|) =
        minRateFunction (riskConcentration (upperAsymptoticEntropy laplaceSublinearSeq)) := by
    ext x
    have h1 := (isExposingFamily_laplaceSublinearSeq_invertedVFun.minRateFunction_and_LDP_LP
      hJM htight').1 x
    have hc : conjugateOn (upperAsymptoticEntropy laplaceSublinearSeq)
        (Set.range invertedVFun) x = ((|x| : ℝ) : EReal) := by
      rw [h1.2.2]
      refine le_antisymm (iSup_le fun a ↦ EReal.coe_le_coe_iff.2 (invertedVFun_le_abs a x)) ?_
      refine le_iSup_of_le x ?_
      rw [invertedVFun_self]
    have h2 :
        (minRateFunction
            (riskConcentration (upperAsymptoticEntropy laplaceSublinearSeq)) x : EReal) =
          ((|x| : ℝ) : EReal) :=
      h1.2.1.trans hc
    rw [← EReal.coe_ennreal_eq_coe_ennreal_iff, h2, EReal.coe_ennreal_ofReal,
      max_eq_left (abs_nonneg x)]
  have hConc_up :
      IsConcentration (riskConcentration (upperAsymptoticEntropy laplaceSublinearSeq)) :=
    (hJM.isWeaklyMaxitiveRiskMeasure_up.isWeaklyMaxitiveConcentration_riskConcentration
      ).toIsConcentration
  refine ⟨?_, ?_⟩
  · rw [hI_eq]
    exact isGoodRateFunction_minRateFunction hConc_up htight'
  · have hGood : TauCeti.Probability.IsGoodRateFunction (fun x : ℝ ↦ ENNReal.ofReal |x|) := by
      rw [hI_eq]
      exact isGoodRateFunction_minRateFunction hConc_up htight'
    obtain ⟨hLDP, -⟩ := laplaceSublinearSeq_hasSublinearLDP_and_LP
    refine ⟨hGood.lowerSemicontinuous, fun G hG ↦ ?_, fun F hF ↦ ?_⟩
    · have h1 := (hLDP G hG.measurableSet).1
      rw [hG.interior_eq] at h1
      have hEq :
          (fun n : ℕ ↦ (((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ENNReal.log (laplaceScaleMeasure n G)) =
            fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) *
              ENNReal.log (sublinearCapacity (laplaceSublinearSeq n) G) := by
        ext n; rw [sublinearCapacity_laplaceSublinearSeq n hG.measurableSet]; simp
      rw [hEq]
      exact h1
    · have h2 := (hLDP F hF.measurableSet).2
      rw [hF.closure_eq] at h2
      have hEq :
          (fun n : ℕ ↦ (((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ENNReal.log (laplaceScaleMeasure n F)) =
            fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) *
              ENNReal.log (sublinearCapacity (laplaceSublinearSeq n) F) := by
        ext n; rw [sublinearCapacity_laplaceSublinearSeq n hF.measurableSet]; simp
      rw [hEq]
      exact h2

/-- **Source Erratum Witness (Section 5, Example 5.5, line 1069 vs line 1088,
`arXiv:2207.05982v1`)**: restricting $\mathcal{H}_2$ to $\{f_a : a \ge 0\}$ gives
$\sup_{a \ge 0} f_a(-1) = -2 \ne |-1| = 1$, whereas indexing over all $a \in \mathbb{R}$ gives
$\sup_{a \in \mathbb{R}} f_a(-1) = 1$. -/
theorem example55_nonneg_index_erratum_witness :
    (⨆ (a : ℝ) (_ : 0 ≤ a), ((invertedVFun a (-1) : ℝ) : EReal)) = -2 ∧
      (⨆ a : ℝ, ((invertedVFun a (-1) : ℝ) : EReal)) = ((|-1| : ℝ) : EReal) ∧
      (⨆ (a : ℝ) (_ : 0 ≤ a), ((invertedVFun a (-1) : ℝ) : EReal)) ≠ ((|-1| : ℝ) : EReal) :=
  ⟨iSup_invertedVFun_nonneg_neg_one, by simpa using iSup_invertedVFun_real (-1), by
    intro h
    rw [iSup_invertedVFun_nonneg_neg_one] at h
    have h1 : ((-2 : ℝ) : EReal) = (-2 : EReal) := EReal.coe_neg 2
    have h2 : ((|-1| : ℝ) : EReal) = ((1 : ℝ) : EReal) := by norm_num
    have h' : ((-2 : ℝ) : EReal) = ((1 : ℝ) : EReal) := h1.trans (h.trans h2)
    have h'' := EReal.coe_eq_coe_iff.1 h'
    norm_num at h''⟩

/-- **Source Erratum Witness (Section 5, Example 5.5, line 1101 of `arXiv:2207.05982v1`)**:
on $A = [0, 1]$, $\limsup_{n \to \infty} \frac{1}{n} \log \mathbb{P}(X_n \in [0, 1]) = 0 =
-\inf_{y \in \mathrm{cl}([0, 1])} |y|$, violating the misprinted upper bound
$-\sup_{y \in \mathrm{cl}([0, 1])} |y| = -1$. -/
theorem example55_sup_vs_inf_upper_bound_erratum_witness :
    limsup (fun n : ℕ ↦
        (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (laplaceScaleMeasure n (Set.Icc 0 1))) atTop =
      -(⨅ y ∈ closure (Set.Icc (0 : ℝ) 1), ((|y| : ℝ) : EReal)) ∧
    -(⨆ y ∈ closure (Set.Icc (0 : ℝ) 1), ((|y| : ℝ) : EReal)) = (-1 : EReal) ∧
    ¬ (limsup (fun n : ℕ ↦
          (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (laplaceScaleMeasure n (Set.Icc 0 1))) atTop ≤
        -(⨆ y ∈ closure (Set.Icc (0 : ℝ) 1), ((|y| : ℝ) : EReal))) := by
  have hlim := limsup_inv_nat_mul_log_laplaceScaleMeasure_Icc_zero_one
  have hcl : closure (Set.Icc (0 : ℝ) 1) = Set.Icc 0 1 := isClosed_Icc.closure_eq
  have hinf : (⨅ y ∈ closure (Set.Icc (0 : ℝ) 1), ((|y| : ℝ) : EReal)) = 0 := by
    rw [hcl]
    refine le_antisymm ?_ (le_iInf₂ fun y hy ↦ EReal.coe_nonneg.2 (abs_nonneg y))
    exact (biInf_le (f := fun y : ℝ ↦ ((|y| : ℝ) : EReal)) (Set.left_mem_Icc.2 zero_le_one)).trans
      (by simp)
  have hsup : (⨆ y ∈ closure (Set.Icc (0 : ℝ) 1), ((|y| : ℝ) : EReal)) = (1 : EReal) := by
    rw [hcl]
    refine le_antisymm (iSup₂_le fun y hy ↦ EReal.coe_le_coe_iff.2 ?_) ?_
    · rw [abs_of_nonneg hy.1]; exact hy.2
    · exact (by simp : (1 : EReal) ≤ ((|(1 : ℝ)| : ℝ) : EReal)).trans
        (le_iSup₂ (f := fun (y : ℝ) (_ : y ∈ Set.Icc (0 : ℝ) 1) ↦ ((|y| : ℝ) : EReal)) 1
          (Set.right_mem_Icc.2 zero_le_one))
  refine ⟨?_, ?_, ?_⟩
  · rw [hlim, hinf, neg_zero]
  · rw [hsup]
  · rw [hlim, hsup]
    exact not_le_of_gt (EReal.coe_lt_coe_iff.2 (by norm_num))

end ClassicalLaplaceExample

end Papers.arxiv_2207_05982

end
