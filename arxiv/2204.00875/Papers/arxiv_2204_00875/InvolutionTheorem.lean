module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domingos S. P. Salazar, "Lower bound for
   entropy production rate in stochastic systems far from equilibrium", arXiv:2204.00875 (v2),
   https://arxiv.org/abs/2204.00875v2, DOI: https://doi.org/10.1103/PhysRevE.106.L032101. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Papers.arxiv_2204_00875.BoundFunction
public import Papers.arxiv_2204_00875.DiscreteTotalVariation

import PaperLib.Analysis.Convex.IntervalJensen.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# The Involution KL–TV Inequality (Discrete Pair-Partition Proof)

This module formalizes the discrete orbit-pair decomposition and the main involution KL–TV
inequality (Theorem, Eq. (5)) of Domingos S. P. Salazar, *Lower bound for entropy production rate
in stochastic systems far from equilibrium* (`arXiv:2204.00875v2`). General measurable-space
extensions, two-level saturation, optimality, comparisons, and bijection invariance live in
`Papers.arxiv_2204_00875.InvolutionProperties`.

## Main declarations

* `Papers.arxiv_2204_00875.entropyProdVar`, `Papers.arxiv_2204_00875.InvolutionOrbit`,
  `Papers.arxiv_2204_00875.pairProb`, `Papers.arxiv_2204_00875.pairEntropyProd`,
  `Papers.arxiv_2204_00875.pairTotalVar`: discrete orbit-pair decomposition of an involutive
  probability space `(S, P, m)`.
* `Papers.arxiv_2204_00875.tsum_pairProb_mul_pairTotalVar_eq_tvDistHalf`,
  `Papers.arxiv_2204_00875.tsum_pairProb_mul_pairEntropyProd_eq_toReal_klDiv`: orbit-sum
  identities for total variation and Kullback–Leibler divergence.
* `Papers.arxiv_2204_00875.involutionKLBound_tvDistHalf_le_toReal_klDiv_pmf` and
  `Papers.arxiv_2204_00875.eInvolutionKLBound_tvDistHalf_le_klDiv_pmf`: discrete involution
  KL–TV lower bound $D(P \mid P') \ge B(\Delta(P, P'))$.

## Source correspondence

`paper.tex` (`arXiv:2204.00875v2`):
* Eqs. (5)–(12): `entropyProdVar`, `InvolutionOrbit`, `pairProb`, `pairEntropyProd`,
  `pairTotalVar`, `involutionKLBound_tvDistHalf_le_toReal_klDiv_pmf`,
  `eInvolutionKLBound_tvDistHalf_le_klDiv_pmf`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2204_00875

open InformationTheory MeasureTheory Real Set
open scoped ENNReal NNReal

/-! ### Orbit-pair decomposition -/

section OrbitDecomposition

variable {S : Type*}

/-- Entropy production random variable $\pi(s) = \ln(P(s) / P(m(s)))$ (Eq. (6)), returning `0`
when `P s = 0` or `P (m s) = 0`. -/
noncomputable def entropyProdVar (P : PMF S) (m : S → S) (s : S) : ℝ := by
  classical
  exact if P s = 0 ∨ P (m s) = 0 then 0 else Real.log ((P s).toReal / (P (m s)).toReal)

/-- Antisymmetry of `entropyProdVar` under an involution: `π(m s) = -π(s)`. -/
theorem entropyProdVar_involutive (P : PMF S) {m : S → S} (hm : Function.Involutive m) (s : S) :
    entropyProdVar P m (m s) = -entropyProdVar P m s := by
  classical
  simp only [entropyProdVar, hm s]
  by_cases h : P (m s) = 0 ∨ P s = 0
  · have h' : P s = 0 ∨ P (m s) = 0 := Or.symm h
    rw [ite_eq_left_iff.mpr fun hn ↦ absurd h hn,
      ite_eq_left_iff.mpr fun hn ↦ absurd h' hn, neg_zero]
  · have h' : ¬ (P s = 0 ∨ P (m s) = 0) := fun hc ↦ h hc.symm
    rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h,
      ite_eq_right_iff.mpr fun hp ↦ absurd hp h', ← Real.log_inv, inv_div]

/-- Detailed fluctuation theorem (Eq. (8) text): `P(s) / P(m(s)) = exp(π(s))` on positive mass. -/
theorem detailed_fluctuation_theorem (P : PMF S) (m : S → S) {s : S}
    (hs : P s ≠ 0) (hms : P (m s) ≠ 0) :
    (P s).toReal / (P (m s)).toReal = Real.exp (entropyProdVar P m s) := by
  classical
  have hnot : ¬ (P s = 0 ∨ P (m s) = 0) := not_or.mpr ⟨hs, hms⟩
  rw [entropyProdVar, ite_eq_right_iff.mpr fun hp ↦ absurd hp hnot, Real.exp_log]
  exact div_pos (ENNReal.toReal_pos hs (P.apply_ne_top s))
    (ENNReal.toReal_pos hms (P.apply_ne_top (m s)))

/-- Equivalence relation identifying `s` and `m s` into involution orbits `E` (Eq. (8)). -/
def involutionSetoid (m : S → S) (hm : Function.Involutive m) : Setoid S where
  r a b := b = a ∨ b = m a
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by
        rintro a b (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (hm a).symm
      trans := by
        rintro a b c (rfl | rfl) (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr rfl
        · exact Or.inl (hm a) }

/-- The space of involution orbits `E = { {s, m(s)} | s ∈ S }`. -/
abbrev InvolutionOrbit {m : S → S} (hm : Function.Involutive m) : Type _ :=
  Quotient (involutionSetoid m hm)

/-- Induced probability distribution `p(e)` on the orbit set `E` (`P.map Quotient.mk`). -/
noncomputable def pairProb (P : PMF S) {m : S → S}
    (hm : Function.Involutive m) : PMF (InvolutionOrbit hm) :=
  P.map (Quotient.mk (involutionSetoid m hm))

/-- On a fixed point `m s = s`, `pairProb P hm ⟦s⟧ = P s`. -/
theorem pairProb_mk_self (P : PMF S) {m : S → S}
    (hm : Function.Involutive m) {s : S} (hfix : m s = s) :
    pairProb P hm ⟦s⟧ = P s := by
  classical
  rw [pairProb, PMF.map_apply]
  have hiff : ∀ a : S, (⟦s⟧ = Quotient.mk (involutionSetoid m hm) a) ↔ a = s := by
    intro a
    rw [eq_comm, Quotient.eq]
    change (s = a ∨ s = m a) ↔ a = s
    refine ⟨?_, fun h ↦ Or.inl h.symm⟩
    rintro (rfl | h)
    · rfl
    · have hma : s = a := by
        have h' := congrArg m h
        rw [hm a, hfix] at h'
        exact h'
      exact hma.symm
  simp_rw [hiff]
  exact tsum_ite_eq s (fun a ↦ P a)

/-- On a non-fixed point `m s ≠ s`, `pairProb P hm ⟦s⟧ = P s + P (m s)`. -/
theorem pairProb_mk_of_ne (P : PMF S) {m : S → S}
    (hm : Function.Involutive m) {s : S} (hne : m s ≠ s) :
    pairProb P hm ⟦s⟧ = P s + P (m s) := by
  classical
  rw [pairProb, PMF.map_apply]
  have hiff : ∀ a : S, (⟦s⟧ = Quotient.mk (involutionSetoid m hm) a) ↔ a = s ∨ a = m s := by
    intro a
    rw [eq_comm, Quotient.eq]
    change (s = a ∨ s = m a) ↔ a = s ∨ a = m s
    constructor
    · rintro (rfl | h)
      · exact Or.inl rfl
      · refine Or.inr ?_
        have h' := congrArg m h
        rw [hm a] at h'
        exact h'.symm
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (hm s).symm
  simp_rw [hiff]
  have hsplit : ∀ a : S,
      (if a = s ∨ a = m s then P a else 0) =
        (if a = s then P a else 0) + (if a = m s then P a else 0) := fun a ↦ by
    by_cases has : a = s
    · subst has; simp [Ne.symm hne]
    · by_cases hams : a = m s
      · subst hams; simp [has]
      · simp [has, hams]
  simp_rw [hsplit]
  rw [tsum_add, tsum_ite_eq s (fun a ↦ P a), tsum_ite_eq (m s) (fun a ↦ P a)]

/-- Closed form of `pairProb` matching Eq. (8): `P s` if `m s = s` and `P s + P (m s)` otherwise. -/
theorem pairProb_mk [DecidableEq S] (P : PMF S) {m : S → S}
    (hm : Function.Involutive m) (s : S) :
    pairProb P hm ⟦s⟧ = if m s = s then P s else P s + P (m s) := by
  by_cases hfix : m s = s
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hfix hn, pairProb_mk_self P hm hfix]
  · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hfix, pairProb_mk_of_ne P hm hfix]

/-- Normalization of `pairProb`: `∑' e, (pairProb P hm e).toReal = 1` (Eq. (8)). -/
theorem tsum_pairProb_eq_one (P : PMF S) {m : S → S}
    (hm : Function.Involutive m) : ∑' e : InvolutionOrbit hm, (pairProb P hm e).toReal = 1 := by
  have htsum : ∑' e : InvolutionOrbit hm, pairProb P hm e = 1 := (pairProb P hm).tsum_coe
  have hsum : Summable (fun e ↦ (pairProb P hm e).toReal) :=
    ENNReal.summable_toReal (pairProb P hm).tsum_coe_ne_top
  have h1 : ENNReal.ofReal (∑' e, (pairProb P hm e).toReal) = ∑' e, pairProb P hm e := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg) hsum]
    refine tsum_congr fun e ↦ ENNReal.ofReal_toReal ((pairProb P hm).apply_ne_top e)
  rw [htsum] at h1
  exact ENNReal.ofReal_eq_one.mp h1

private lemma pairEntropyExpr_symm (a b : ℝ) :
    (a - b) * Real.log (a / b) = (b - a) * Real.log (b / a) := by
  calc (a - b) * Real.log (a / b) = (b - a) * (-Real.log (a / b)) := by ring
    _ = (b - a) * Real.log (b / a) := by rw [← Real.log_inv, inv_div]

private lemma pairEntropyExpr_mk_eq (P : PMF S) {m : S → S} (hm : Function.Involutive m) :
    ∀ a b : S, (involutionSetoid m hm).r a b →
      (if P a = 0 ∨ P (m a) = 0 then (0 : ℝ) else
        ((P a).toReal - (P (m a)).toReal) * Real.log ((P a).toReal / (P (m a)).toReal) /
          (pairProb P hm ⟦a⟧).toReal) =
      (if P b = 0 ∨ P (m b) = 0 then (0 : ℝ) else
        ((P b).toReal - (P (m b)).toReal) * Real.log ((P b).toReal / (P (m b)).toReal) /
          (pairProb P hm ⟦b⟧).toReal) := by
  rintro a b (rfl | rfl)
  · rfl
  · have hq : ⟦a⟧ = (⟦m a⟧ : InvolutionOrbit hm) := Quotient.sound (Or.inr rfl)
    rw [hm a, ← hq]
    by_cases h : P a = 0 ∨ P (m a) = 0
    · have h' : P (m a) = 0 ∨ P a = 0 := Or.symm h
      simp [h, h']
    · have h' : ¬ (P (m a) = 0 ∨ P a = 0) := fun hc ↦ h hc.symm
      rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h,
        ite_eq_right_iff.mpr fun hp ↦ absurd hp h', pairEntropyExpr_symm]

/-- Pairwise entropy production `Π(e)` on orbit `e ∈ E` (Eq. (9)). -/
noncomputable def pairEntropyProd (P : PMF S) {m : S → S} (hm : Function.Involutive m)
    (e : InvolutionOrbit hm) : ℝ := by
  classical
  exact Quotient.liftOn e
    (fun s ↦ if P s = 0 ∨ P (m s) = 0 then 0 else
      ((P s).toReal - (P (m s)).toReal) * Real.log ((P s).toReal / (P (m s)).toReal) /
        (pairProb P hm ⟦s⟧).toReal)
    (pairEntropyExpr_mk_eq P hm)

private lemma pairTotalVarExpr_mk_eq (P : PMF S) {m : S → S} (hm : Function.Involutive m) :
    ∀ a b : S, (involutionSetoid m hm).r a b →
      |(P a).toReal - (P (m a)).toReal| / (pairProb P hm ⟦a⟧).toReal =
      |(P b).toReal - (P (m b)).toReal| / (pairProb P hm ⟦b⟧).toReal := by
  rintro a b (rfl | rfl)
  · rfl
  · have hq : ⟦a⟧ = (⟦m a⟧ : InvolutionOrbit hm) := Quotient.sound (Or.inr rfl)
    rw [hm a, ← hq, abs_sub_comm]

/-- Pairwise total variation `w(e)` on orbit `e ∈ E` (Eq. (10)). -/
noncomputable def pairTotalVar (P : PMF S) {m : S → S} (hm : Function.Involutive m)
    (e : InvolutionOrbit hm) : ℝ :=
  Quotient.liftOn e
    (fun s ↦ |(P s).toReal - (P (m s)).toReal| / (pairProb P hm ⟦s⟧).toReal)
    (pairTotalVarExpr_mk_eq P hm)

/-- On every orbit `⟦s⟧`, `pairTotalVar` unfolds to `|P(s) - P(m s)| / p(⟦s⟧)`. -/
@[simp]
theorem pairTotalVar_mk (P : PMF S) {m : S → S} (hm : Function.Involutive m) (s : S) :
    pairTotalVar P hm ⟦s⟧ =
      |(P s).toReal - (P (m s)).toReal| / (pairProb P hm ⟦s⟧).toReal := by rfl

/-- On every orbit `⟦s⟧`, `pairTotalVar P hm ⟦s⟧` lies in `[0, 1)` under absolute continuity. -/
theorem pairTotalVar_mem_Ico (P : PMF S) {m : S → S} (hm : Function.Involutive m)
    (h_ac : ∀ s : S, P s = 0 → P (m s) = 0) (e : InvolutionOrbit hm) :
    pairTotalVar P hm e ∈ Ico (0 : ℝ) 1 := by
  induction e using Quotient.inductionOn with
  | h s =>
    rw [pairTotalVar_mk]
    refine ⟨div_nonneg (abs_nonneg _) ENNReal.toReal_nonneg, ?_⟩
    by_cases hfix : m s = s
    · simp [hfix]
    · by_cases hPs : P s = 0
      · simp [hPs, h_ac s hPs]
      · have hPms : P (m s) ≠ 0 := fun h ↦ hPs ((hm s) ▸ h_ac (m s) h)
        have ha : 0 < (P s).toReal := ENNReal.toReal_pos hPs (P.apply_ne_top s)
        have hb : 0 < (P (m s)).toReal := ENNReal.toReal_pos hPms (P.apply_ne_top (m s))
        rw [pairProb_mk_of_ne P hm hfix,
          ENNReal.toReal_add (P.apply_ne_top s) (P.apply_ne_top (m s)),
          div_lt_one (add_pos ha hb)]
        rcases le_total (P s).toReal (P (m s)).toReal with hle | hle
        · rw [abs_of_nonpos (sub_nonpos.mpr hle)]; linarith
        · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; linarith

/-- Key two-level reduction on every orbit (Eqs. (11)–(12)): `Π(e) = B(w(e))` under absolute
continuity. -/
theorem pairEntropyProd_eq_involutionKLBound_pairTotalVar (P : PMF S) {m : S → S}
    (hm : Function.Involutive m) (h_ac : ∀ s : S, P s = 0 → P (m s) = 0)
    (e : InvolutionOrbit hm) :
    pairEntropyProd P hm e = involutionKLBound (pairTotalVar P hm e) := by
  classical
  induction e using Quotient.inductionOn with
  | h s =>
    rw [pairEntropyProd, Quotient.liftOn_mk, pairTotalVar_mk]
    by_cases hPs : P s = 0
    · simp [hPs, h_ac s hPs]
    · have hPms : P (m s) ≠ 0 := fun h ↦ hPs ((hm s) ▸ h_ac (m s) h)
      have hnot : ¬ (P s = 0 ∨ P (m s) = 0) := not_or.mpr ⟨hPs, hPms⟩
      rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hnot]
      by_cases hfix : m s = s
      · simp [hfix]
      · have ha : 0 < (P s).toReal := ENNReal.toReal_pos hPs (P.apply_ne_top s)
        have hb : 0 < (P (m s)).toReal := ENNReal.toReal_pos hPms (P.apply_ne_top (m s))
        have hpe : (pairProb P hm ⟦s⟧).toReal = (P s).toReal + (P (m s)).toReal := by
          rw [pairProb_mk_of_ne P hm hfix,
            ENNReal.toReal_add (P.apply_ne_top s) (P.apply_ne_top (m s))]
        rw [hpe]
        set d := (P s).toReal + (P (m s)).toReal
        have hd : 0 < d := add_pos ha hb
        let p : ℝ := (P s).toReal / d
        have hp_mem : p ∈ Ioo (0 : ℝ) 1 := ⟨div_pos ha hd, (div_lt_one hd).mpr (by linarith)⟩
        have h1p : 1 - p = (P (m s)).toReal / d := by
          dsimp [p]; field_simp [hd.ne']; ring
        have hsub : (P s).toReal - (P (m s)).toReal = d * (p - (1 - p)) := by
          rw [h1p]; dsimp [p]; field_simp [hd.ne']
        have hdiv : (P s).toReal / (P (m s)).toReal = p / (1 - p) := by
          rw [h1p]; dsimp [p]; field_simp [hd.ne', hb.ne']
        have hw : |(P s).toReal - (P (m s)).toReal| / d = |2 * p - 1| := by
          rw [hsub, abs_mul, abs_of_pos hd, mul_div_cancel_left₀ _ hd.ne']
          congr 1; ring
        rw [hw, hsub, hdiv, mul_assoc, mul_div_cancel_left₀ _ hd.ne']
        exact sub_mul_log_div_eq_involutionKLBound hp_mem

private lemma pairProb_mul_pairTotalVar_mk (P : PMF S) {m : S → S} (hm : Function.Involutive m)
    (s : S) :
    (pairProb P hm ⟦s⟧).toReal * pairTotalVar P hm ⟦s⟧ = |(P s).toReal - (P (m s)).toReal| := by
  rw [pairTotalVar_mk]
  by_cases hpe : (pairProb P hm ⟦s⟧).toReal = 0
  · have hPs0 : P s = 0 ∧ P (m s) = 0 := by
      have hp0 : pairProb P hm ⟦s⟧ = 0 :=
        (ENNReal.toReal_eq_zero_iff _).mp hpe |>.resolve_right ((pairProb P hm).apply_ne_top _)
      by_cases hfix : m s = s
      · rw [pairProb_mk_self P hm hfix] at hp0
        exact ⟨hp0, by rw [hfix]; exact hp0⟩
      · rw [pairProb_mk_of_ne P hm hfix] at hp0
        exact add_eq_zero.mp hp0
    simp [hpe, hPs0.1, hPs0.2]
  · exact mul_div_cancel₀ _ hpe

/-- Nonnegativity of `pairTotalVar` on every orbit. -/
theorem pairTotalVar_nonneg (P : PMF S) {m : S → S} (hm : Function.Involutive m)
    (e : InvolutionOrbit hm) : 0 ≤ pairTotalVar P hm e := by
  induction e using Quotient.inductionOn with
  | h s =>
    rw [pairTotalVar_mk]
    exact div_nonneg (abs_nonneg _) ENNReal.toReal_nonneg

/-- Upper bound `pairTotalVar P hm e ≤ 1` on every orbit. -/
theorem pairTotalVar_le_one (P : PMF S) {m : S → S} (hm : Function.Involutive m)
    (e : InvolutionOrbit hm) : pairTotalVar P hm e ≤ 1 := by
  induction e using Quotient.inductionOn with
  | h s =>
    rw [pairTotalVar_mk]
    by_cases hfix : m s = s
    · simp [hfix]
    · by_cases hpe : (pairProb P hm ⟦s⟧).toReal = 0
      · simp [hpe]
      · have hpe_pos : 0 < (pairProb P hm ⟦s⟧).toReal :=
          lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hpe)
        rw [div_le_one hpe_pos, pairProb_mk_of_ne P hm hfix,
          ENNReal.toReal_add (P.apply_ne_top s) (P.apply_ne_top (m s))]
        exact (abs_sub _ _).trans (by simp [abs_of_nonneg ENNReal.toReal_nonneg])

private lemma pairEntropyProd_mk_of_ne {P : PMF S} {m : S → S} (hm : Function.Involutive m)
    {s : S} (hs : P s ≠ 0) (hms : P (m s) ≠ 0) :
    pairEntropyProd P hm ⟦s⟧ =
      ((P s).toReal - (P (m s)).toReal) * Real.log ((P s).toReal / (P (m s)).toReal) /
        (pairProb P hm ⟦s⟧).toReal := by
  classical
  have hnot : ¬ (P s = 0 ∨ P (m s) = 0) := not_or.mpr ⟨hs, hms⟩
  rw [pairEntropyProd, Quotient.liftOn_mk, ite_eq_right_iff.mpr fun hp ↦ absurd hp hnot]

private lemma pairEntropyProd_nonneg (P : PMF S) {m : S → S} (hm : Function.Involutive m)
    (e : InvolutionOrbit hm) : 0 ≤ pairEntropyProd P hm e := by
  classical
  induction e using Quotient.inductionOn with
  | h s =>
    rw [pairEntropyProd, Quotient.liftOn_mk]
    split_ifs with h0
    · exact le_rfl
    · obtain ⟨hs, hms⟩ := not_or.mp h0
      have ha : 0 < (P s).toReal := ENNReal.toReal_pos hs (P.apply_ne_top s)
      have hb : 0 < (P (m s)).toReal := ENNReal.toReal_pos hms (P.apply_ne_top (m s))
      refine div_nonneg ?_ ENNReal.toReal_nonneg
      rcases le_total (P s).toReal (P (m s)).toReal with hle | hle
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle)
          (Real.log_nonpos (div_nonneg ha.le hb.le) ((div_le_one hb).mpr hle))
      · exact mul_nonneg (sub_nonneg.mpr hle) (Real.log_nonneg ((one_le_div hb).mpr hle))

private lemma pairEntropyProd_le_abs_entropyProdVar (P : PMF S) {m : S → S}
    (hm : Function.Involutive m) {s : S} (hs : P s ≠ 0) (hms : P (m s) ≠ 0) :
    pairEntropyProd P hm ⟦s⟧ ≤ |entropyProdVar P m s| := by
  classical
  have ha : 0 < (P s).toReal := ENNReal.toReal_pos hs (P.apply_ne_top s)
  have hb : 0 < (P (m s)).toReal := ENNReal.toReal_pos hms (P.apply_ne_top (m s))
  have hnot : ¬ (P s = 0 ∨ P (m s) = 0) := not_or.mpr ⟨hs, hms⟩
  rw [pairEntropyProd_mk_of_ne hm hs hms, entropyProdVar,
    ite_eq_right_iff.mpr fun hp ↦ absurd hp hnot]
  by_cases hfix : m s = s
  · simp [hfix]
  · have hp_eq : (pairProb P hm ⟦s⟧).toReal = (P s).toReal + (P (m s)).toReal := by
      rw [pairProb_mk_of_ne P hm hfix,
        ENNReal.toReal_add (P.apply_ne_top s) (P.apply_ne_top (m s))]
    rw [hp_eq]
    have hden : 0 < (P s).toReal + (P (m s)).toReal := add_pos ha hb
    rw [mul_div_right_comm, mul_comm]
    rcases le_total (P s).toReal (P (m s)).toReal with hle | hle
    · have hlog : Real.log ((P s).toReal / (P (m s)).toReal) ≤ 0 :=
        Real.log_nonpos (div_nonneg ha.le hb.le) ((div_le_one hb).mpr hle)
      rw [abs_of_nonpos hlog]
      have hfac : ((P (m s)).toReal - (P s).toReal) / ((P s).toReal + (P (m s)).toReal) ≤ 1 := by
        rw [div_le_one hden]; linarith
      calc Real.log ((P s).toReal / (P (m s)).toReal) *
            (((P s).toReal - (P (m s)).toReal) / ((P s).toReal + (P (m s)).toReal))
          = (-Real.log ((P s).toReal / (P (m s)).toReal)) *
              (((P (m s)).toReal - (P s).toReal) / ((P s).toReal + (P (m s)).toReal)) := by ring
        _ ≤ (-Real.log ((P s).toReal / (P (m s)).toReal)) * 1 :=
            mul_le_mul_of_nonneg_left hfac (neg_nonneg.mpr hlog)
        _ = -Real.log ((P s).toReal / (P (m s)).toReal) := mul_one _
    · have hlog : 0 ≤ Real.log ((P s).toReal / (P (m s)).toReal) :=
        Real.log_nonneg ((one_le_div hb).mpr hle)
      rw [abs_of_nonneg hlog]
      have hfac : ((P s).toReal - (P (m s)).toReal) / ((P s).toReal + (P (m s)).toReal) ≤ 1 := by
        rw [div_le_one hden]; linarith
      calc Real.log ((P s).toReal / (P (m s)).toReal) *
            (((P s).toReal - (P (m s)).toReal) / ((P s).toReal + (P (m s)).toReal))
          ≤ Real.log ((P s).toReal / (P (m s)).toReal) * 1 :=
            mul_le_mul_of_nonneg_left hfac hlog
        _ = Real.log ((P s).toReal / (P (m s)).toReal) := mul_one _

end OrbitDecomposition

/-! ### Orbit sums and discrete involution KL–TV theorem -/

section DiscreteProof

variable {S : Type*} [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]

omit [Countable S] in
private lemma ac_of_klDiv_map_ne_top (P : PMF S) {m : S → S} (hm : Function.Involutive m)
    (hfin : klDiv P.toMeasure (P.map m).toMeasure ≠ ∞) :
    (∀ s : S, P (m s) = 0 → P s = 0) ∧ (∀ s : S, P s = 0 → P (m s) = 0) := by
  obtain ⟨hac, _⟩ := klDiv_ne_top_iff.mp hfin
  have hsupp : ∀ s : S, P (m s) = 0 → P s = 0 := fun s hms ↦
    (pmf_toMeasure_ac_iff P (P.map m)).mp hac s (by simpa [pmf_map_involutive_apply P hm])
  exact ⟨hsupp, fun s hs ↦ by simpa [hm s] using hsupp (m s) (by simpa [hm s] using hs)⟩

/-- Average of `entropyProdVar` equals `klDiv P (P.map m)` when finite (Eq. (7)). -/
theorem tsum_entropyProdVar_mul_eq_toReal_klDiv (P : PMF S) {m : S → S}
    (hm : Function.Involutive m) (hfin : klDiv P.toMeasure (P.map m).toMeasure ≠ ∞) :
    ∑' s : S, (P s).toReal * entropyProdVar P m s =
      (klDiv P.toMeasure (P.map m).toMeasure).toReal := by
  classical
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.mp hfin
  obtain ⟨hsupp, _⟩ := ac_of_klDiv_map_ne_top P hm hfin
  rw [toReal_klDiv_of_measure_eq hac (by simp), PMF.integral_eq_tsum P _ hint]
  refine tsum_congr fun s ↦ ?_
  simp only [smul_eq_mul]
  by_cases hPs : P s = 0
  · simp [hPs]
  · have hPms : P (m s) ≠ 0 := fun h ↦ hPs (hsupp s h)
    have hQm : (P.map m) s ≠ 0 := by simpa [pmf_map_involutive_apply P hm] using hPms
    have hnot : ¬ (P s = 0 ∨ P (m s) = 0) := not_or.mpr ⟨hPs, hPms⟩
    rw [entropyProdVar, ite_eq_right_iff.mpr fun hp ↦ absurd hp hnot, llr_def]
    dsimp only
    rw [toReal_rnDeriv_pmf P (P.map m) hQm, pmf_map_involutive_apply P hm]

private lemma pmf_summable_of_integrable {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P : PMF α) {f : α → ℝ} (hf : Integrable f P.toMeasure) :
    Summable (fun a ↦ (P a).toReal * f a) := by
  have hsum : Measure.sum (fun a : α ↦ P.toMeasure {a} • Measure.dirac a) = P.toMeasure :=
    Measure.sum_smul_dirac P.toMeasure
  rw [← hsum, integrable_sum_dirac_iff (fun a ↦ measure_ne_top P.toMeasure {a})] at hf
  refine Summable.of_norm ?_
  simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
    P.toMeasure_apply_singleton _ (measurableSet_singleton _)] using hf

omit [Countable S] in
private lemma measurableSingletonClass_involutionOrbit {m : S → S} (hm : Function.Involutive m) :
    MeasurableSingletonClass (InvolutionOrbit hm) where
  measurableSet_singleton e := by
    induction e using Quotient.inductionOn with
    | h s =>
      change MeasurableSet (Quotient.mk (involutionSetoid m hm) ⁻¹' {⟦s⟧})
      have hpre : Quotient.mk (involutionSetoid m hm) ⁻¹' {⟦s⟧} = {s, m s} := by
        ext a
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Quotient.eq, Set.mem_insert_iff]
        change (s = a ∨ s = m a) ↔ a = s ∨ a = m s
        constructor
        · rintro (rfl | h)
          · exact Or.inl rfl
          · refine Or.inr ?_
            have h' := congrArg m h
            rw [hm a] at h'
            exact h'.symm
        · rintro (rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr (hm s).symm
      rw [hpre]
      exact (measurableSet_singleton (m s)).insert s

private lemma integrable_pairTotalVar_orbit (P : PMF S) {m : S → S}
    (hm : Function.Involutive m) :
    Integrable (pairTotalVar P hm) (pairProb P hm).toMeasure := by
  have _ : MeasurableSingletonClass (InvolutionOrbit hm) :=
    measurableSingletonClass_involutionOrbit hm
  refine (integrable_const (1 : ℝ)).mono' (measurable_of_countable_top _).aestronglyMeasurable ?_
  filter_upwards with e
  rw [Real.norm_of_nonneg (pairTotalVar_nonneg P hm e)]
  exact pairTotalVar_le_one P hm e

private lemma tsum_pairProb_mul_eq_half_tsum_add (P : PMF S) {m : S → S}
    (hm : Function.Involutive m) (G : InvolutionOrbit hm → ℝ)
    (hint_orbit : Integrable G (pairProb P hm).toMeasure)
    (hint_S : Integrable (fun s : S ↦ G ⟦s⟧) P.toMeasure) :
    ∑' e : InvolutionOrbit hm, (pairProb P hm e).toReal * G e =
      (1 / 2 : ℝ) * ∑' s : S, ((P s).toReal + (P (m s)).toReal) * G ⟦s⟧ := by
  have _ : MeasurableSingletonClass (InvolutionOrbit hm) :=
    measurableSingletonClass_involutionOrbit hm
  let q : S → InvolutionOrbit hm := Quotient.mk (involutionSetoid m hm)
  have hq : Measurable q := measurable_of_countable_top q
  have hmap : (pairProb P hm).toMeasure = P.toMeasure.map q := (PMF.toMeasure_map q P hq).symm
  have hint_eq : ∑' e : InvolutionOrbit hm, (pairProb P hm e).toReal * G e =
      ∑' s : S, (P s).toReal * G ⟦s⟧ := by
    have hL : ∫ e, G e ∂(pairProb P hm).toMeasure =
        ∑' e : InvolutionOrbit hm, (pairProb P hm e).toReal * G e := by
      simpa [smul_eq_mul] using PMF.integral_eq_tsum (pairProb P hm) G hint_orbit
    have hR : ∫ s, G ⟦s⟧ ∂P.toMeasure = ∑' s : S, (P s).toReal * G ⟦s⟧ := by
      simpa [smul_eq_mul] using PMF.integral_eq_tsum P (fun s ↦ G ⟦s⟧) hint_S
    rw [← hL, ← hR, hmap]
    exact integral_map hq.aemeasurable (measurable_of_countable_top _).aestronglyMeasurable
  have hsum_F : Summable (fun s : S ↦ (P s).toReal * G ⟦s⟧) :=
    pmf_summable_of_integrable P hint_S
  have hsum_Fm : Summable (fun s : S ↦ (P (m s)).toReal * G ⟦s⟧) := by
    refine (hm.toPerm.summable_iff.mpr hsum_F).congr fun s ↦ ?_
    have hq_eq : (⟦m s⟧ : InvolutionOrbit hm) = ⟦s⟧ := (Quotient.sound (Or.inr rfl)).symm
    change (P (m s)).toReal * G ⟦m s⟧ = (P (m s)).toReal * G ⟦s⟧
    rw [hq_eq]
  have htsum_Fm : ∑' s : S, (P (m s)).toReal * G ⟦s⟧ = ∑' s : S, (P s).toReal * G ⟦s⟧ := by
    refine (tsum_congr fun s ↦ ?_).trans (Equiv.tsum_eq hm.toPerm (fun s ↦ (P s).toReal * G ⟦s⟧))
    have hq_eq : (⟦m s⟧ : InvolutionOrbit hm) = ⟦s⟧ := (Quotient.sound (Or.inr rfl)).symm
    change (P (m s)).toReal * G ⟦s⟧ = (P (m s)).toReal * G ⟦m s⟧
    rw [hq_eq]
  have hdouble : 2 * ∑' e : InvolutionOrbit hm, (pairProb P hm e).toReal * G e =
      ∑' s : S, ((P s).toReal + (P (m s)).toReal) * G ⟦s⟧ := by
    calc 2 * ∑' e : InvolutionOrbit hm, (pairProb P hm e).toReal * G e
        = (∑' s : S, (P s).toReal * G ⟦s⟧) + ∑' s : S, (P (m s)).toReal * G ⟦s⟧ := by
          rw [hint_eq, htsum_Fm]; ring
      _ = ∑' s : S, ((P s).toReal * G ⟦s⟧ + (P (m s)).toReal * G ⟦s⟧) :=
          (hsum_F.tsum_add hsum_Fm).symm
      _ = ∑' s : S, ((P s).toReal + (P (m s)).toReal) * G ⟦s⟧ :=
          tsum_congr fun s ↦ (add_mul _ _ _).symm
  linarith

/-- Orbit-sum identity for total variation (Eq. (10)): `∑' e, p(e) * w(e) = Δ(P, P')`. -/
theorem tsum_pairProb_mul_pairTotalVar_eq_tvDistHalf (P : PMF S) {m : S → S}
    (hm : Function.Involutive m) :
    ∑' e : InvolutionOrbit hm, (pairProb P hm e).toReal * pairTotalVar P hm e =
      tvDistHalf P.toMeasure (P.map m).toMeasure := by
  have _ : MeasurableSingletonClass (InvolutionOrbit hm) :=
    measurableSingletonClass_involutionOrbit hm
  let q : S → InvolutionOrbit hm := Quotient.mk (involutionSetoid m hm)
  have hq : Measurable q := measurable_of_countable_top q
  have hmap : (pairProb P hm).toMeasure = P.toMeasure.map q := (PMF.toMeasure_map q P hq).symm
  have hint_orbit : Integrable (pairTotalVar P hm) (pairProb P hm).toMeasure :=
    integrable_pairTotalVar_orbit P hm
  have hint_S : Integrable (fun s : S ↦ pairTotalVar P hm ⟦s⟧) P.toMeasure := by
    rw [hmap] at hint_orbit
    exact (integrable_map_measure (measurable_of_countable_top _).aestronglyMeasurable
      hq.aemeasurable).mp hint_orbit
  rw [tsum_pairProb_mul_eq_half_tsum_add P hm (pairTotalVar P hm) hint_orbit hint_S,
    tvDistHalf_pmf_eq_half_tsum]
  congr 1
  refine tsum_congr fun s ↦ ?_
  rw [pmf_map_involutive_apply P hm s]
  by_cases hfix : m s = s
  · rw [hfix, sub_self, abs_zero, pairTotalVar_mk, hfix, sub_self, abs_zero, zero_div, mul_zero]
  · rw [← pairProb_mul_pairTotalVar_mk P hm s, pairProb_mk_of_ne P hm hfix,
      ENNReal.toReal_add (P.apply_ne_top s) (P.apply_ne_top (m s))]

private lemma integrable_entropyProdVar_of_ne_top (P : PMF S) {m : S → S}
    (hm : Function.Involutive m) (hfin : klDiv P.toMeasure (P.map m).toMeasure ≠ ∞) :
    Integrable (entropyProdVar P m) P.toMeasure := by
  obtain ⟨_, hint⟩ := klDiv_ne_top_iff.mp hfin
  obtain ⟨hsupp, _⟩ := ac_of_klDiv_map_ne_top P hm hfin
  refine hint.congr ?_
  rw [Filter.EventuallyEq, ae_iff,
    P.toMeasure_apply_eq_zero_iff (Set.to_countable _).measurableSet, Set.disjoint_left]
  intro s hs hne
  have hs' : P s ≠ 0 := hs
  have hms : P (m s) ≠ 0 := fun h ↦ hs' (hsupp s h)
  have hQm : (P.map m) s ≠ 0 := by simpa [pmf_map_involutive_apply P hm] using hms
  have hnot : ¬ (P s = 0 ∨ P (m s) = 0) := not_or.mpr ⟨hs', hms⟩
  classical
  apply hne
  rw [llr_def]
  dsimp only
  rw [toReal_rnDeriv_pmf P (P.map m) hQm, pmf_map_involutive_apply P hm,
    entropyProdVar, ite_eq_right_iff.mpr fun hp ↦ absurd hp hnot]

private lemma integrable_pairEntropyProd_of_ne_top (P : PMF S) {m : S → S}
    (hm : Function.Involutive m) (hfin : klDiv P.toMeasure (P.map m).toMeasure ≠ ∞) :
    Integrable (pairEntropyProd P hm) (pairProb P hm).toMeasure ∧
      Integrable (fun s : S ↦ pairEntropyProd P hm ⟦s⟧) P.toMeasure := by
  have _ : MeasurableSingletonClass (InvolutionOrbit hm) :=
    measurableSingletonClass_involutionOrbit hm
  obtain ⟨hsupp, _⟩ := ac_of_klDiv_map_ne_top P hm hfin
  have hae_supp : ∀ᵐ s ∂P.toMeasure, P s ≠ 0 := by
    rw [ae_iff, P.toMeasure_apply_eq_zero_iff (Set.to_countable _).measurableSet]
    exact Set.disjoint_iff_inter_eq_empty.mpr (by ext s; simp)
  have hint_S : Integrable (fun s : S ↦ pairEntropyProd P hm ⟦s⟧) P.toMeasure := by
    refine (integrable_entropyProdVar_of_ne_top P hm hfin).norm.mono'
      (measurable_of_countable_top _).aestronglyMeasurable ?_
    filter_upwards [hae_supp] with s hs
    have hms : P (m s) ≠ 0 := fun h ↦ hs (hsupp s h)
    rw [Real.norm_of_nonneg (pairEntropyProd_nonneg P hm _)]
    exact pairEntropyProd_le_abs_entropyProdVar P hm hs hms
  let q : S → InvolutionOrbit hm := Quotient.mk (involutionSetoid m hm)
  have hq : Measurable q := measurable_of_countable_top q
  have hmap : (pairProb P hm).toMeasure = P.toMeasure.map q := (PMF.toMeasure_map q P hq).symm
  have hint_orbit : Integrable (pairEntropyProd P hm) (pairProb P hm).toMeasure := by
    rw [hmap]
    exact (integrable_map_measure (measurable_of_countable_top _).aestronglyMeasurable
      hq.aemeasurable).mpr hint_S
  exact ⟨hint_orbit, hint_S⟩

/-- Orbit-sum identity for Kullback–Leibler divergence (Eq. (10)):
`∑' e, p(e) * Π(e) = D(P ‖ P')` when finite. -/
theorem tsum_pairProb_mul_pairEntropyProd_eq_toReal_klDiv (P : PMF S) {m : S → S}
    (hm : Function.Involutive m) (hfin : klDiv P.toMeasure (P.map m).toMeasure ≠ ∞) :
    ∑' e : InvolutionOrbit hm, (pairProb P hm e).toReal * pairEntropyProd P hm e =
      (klDiv P.toMeasure (P.map m).toMeasure).toReal := by
  obtain ⟨hsupp, h_ac⟩ := ac_of_klDiv_map_ne_top P hm hfin
  obtain ⟨hint_orbit, hint_S⟩ := integrable_pairEntropyProd_of_ne_top P hm hfin
  have hint_epv := integrable_entropyProdVar_of_ne_top P hm hfin
  have hsum_G : Summable (fun s : S ↦ (P s).toReal * entropyProdVar P m s) :=
    pmf_summable_of_integrable P hint_epv
  have hsum_Gm : Summable (fun s : S ↦ (P (m s)).toReal * entropyProdVar P m (m s)) :=
    hm.toPerm.summable_iff.mpr hsum_G
  have htsum_Gm : ∑' s : S, (P (m s)).toReal * entropyProdVar P m (m s) =
      ∑' s : S, (P s).toReal * entropyProdVar P m s :=
    Equiv.tsum_eq hm.toPerm (fun s ↦ (P s).toReal * entropyProdVar P m s)
  rw [tsum_pairProb_mul_eq_half_tsum_add P hm (pairEntropyProd P hm) hint_orbit hint_S]
  have htsum_eq : ∑' s : S, ((P s).toReal + (P (m s)).toReal) * pairEntropyProd P hm ⟦s⟧ =
      2 * (klDiv P.toMeasure (P.map m).toMeasure).toReal := by
    calc ∑' s : S, ((P s).toReal + (P (m s)).toReal) * pairEntropyProd P hm ⟦s⟧
        = ∑' s : S, ((P s).toReal * entropyProdVar P m s +
            (P (m s)).toReal * entropyProdVar P m (m s)) := by
          refine tsum_congr fun s ↦ ?_
          by_cases hs : P s = 0
          · simp [hs, h_ac s hs]
          · have hms : P (m s) ≠ 0 := fun h ↦ hs (hsupp s h)
            have hnot : ¬ (P s = 0 ∨ P (m s) = 0) := not_or.mpr ⟨hs, hms⟩
            by_cases hfix : m s = s
            · simp only [hfix]
              classical
              rw [pairEntropyProd, Quotient.liftOn_mk,
                ite_eq_right_iff.mpr fun hp ↦ absurd hp hnot,
                entropyProdVar, ite_eq_right_iff.mpr fun hp ↦ absurd hp hnot]
              simp [hfix]
            · have hp_eq : (pairProb P hm ⟦s⟧).toReal = (P s).toReal + (P (m s)).toReal := by
                rw [pairProb_mk_of_ne P hm hfix,
                  ENNReal.toReal_add (P.apply_ne_top s) (P.apply_ne_top (m s))]
              have hpe_pos : (pairProb P hm ⟦s⟧).toReal ≠ 0 := by
                rw [hp_eq]
                exact (add_pos (ENNReal.toReal_pos hs (P.apply_ne_top s))
                  (ENNReal.toReal_pos hms (P.apply_ne_top (m s)))).ne'
              rw [pairEntropyProd_mk_of_ne hm hs hms, ← hp_eq, mul_div_cancel₀ _ hpe_pos,
                entropyProdVar_involutive P hm s]
              classical
              rw [entropyProdVar, ite_eq_right_iff.mpr fun hp ↦ absurd hp hnot]
              ring
      _ = (∑' s : S, (P s).toReal * entropyProdVar P m s) +
            ∑' s : S, (P (m s)).toReal * entropyProdVar P m (m s) := hsum_G.tsum_add hsum_Gm
      _ = 2 * (klDiv P.toMeasure (P.map m).toMeasure).toReal := by
          rw [htsum_Gm, tsum_entropyProdVar_mul_eq_toReal_klDiv P hm hfin]; ring
  linarith

/-- Under absolute continuity `P s = 0 → P (m s) = 0`, normalized total variation satisfies
`Δ(P, P') < 1`. -/
theorem tvDistHalf_lt_one_of_ac (P : PMF S) {m : S → S} (hm : Function.Involutive m)
    (h_ac : ∀ s : S, P s = 0 → P (m s) = 0) :
    tvDistHalf P.toMeasure (P.map m).toMeasure < 1 := by
  have _ : MeasurableSingletonClass (InvolutionOrbit hm) :=
    measurableSingletonClass_involutionOrbit hm
  have hsum_L : Summable (fun e : InvolutionOrbit hm ↦
      (pairProb P hm e).toReal * pairTotalVar P hm e) :=
    pmf_summable_of_integrable (pairProb P hm) (integrable_pairTotalVar_orbit P hm)
  have hsum_R : Summable (fun e : InvolutionOrbit hm ↦ (pairProb P hm e).toReal) :=
    ENNReal.summable_toReal (pairProb P hm).tsum_coe_ne_top
  have hle : ∀ e : InvolutionOrbit hm,
      (pairProb P hm e).toReal * pairTotalVar P hm e ≤ (pairProb P hm e).toReal := fun e ↦
    mul_le_of_le_one_right ENNReal.toReal_nonneg (pairTotalVar_le_one P hm e)
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : InvolutionOrbit hm, (pairProb P hm e₀).toReal ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have h0 : ∑' e : InvolutionOrbit hm, (pairProb P hm e).toReal = 0 := by simp [hnone]
    linarith [tsum_pairProb_eq_one P hm]
  have he₀_pos : 0 < (pairProb P hm e₀).toReal :=
    lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm he₀)
  have hlt_e₀ : (pairProb P hm e₀).toReal * pairTotalVar P hm e₀ < (pairProb P hm e₀).toReal :=
    mul_lt_of_lt_one_right he₀_pos (pairTotalVar_mem_Ico P hm h_ac e₀).2
  rw [← tsum_pairProb_mul_pairTotalVar_eq_tvDistHalf, ← tsum_pairProb_eq_one P hm]
  exact hsum_L.tsum_lt_tsum hle hlt_e₀ hsum_R

/-- **Main Involution KL–TV Inequality (Theorem, Eq. (5)) — real finite-divergence form**:
For a countable set `S`, probability distribution `P`, and involution `m : S → S` with finite
KL divergence `klDiv P (P.map m) ≠ ∞`,
`B(Δ(P, P')) ≤ (klDiv P P').toReal`. -/
theorem involutionKLBound_tvDistHalf_le_toReal_klDiv_pmf (P : PMF S) {m : S → S}
    (hm : Function.Involutive m) (hfin : klDiv P.toMeasure (P.map m).toMeasure ≠ ∞) :
    involutionKLBound (tvDistHalf P.toMeasure (P.map m).toMeasure) ≤
      (klDiv P.toMeasure (P.map m).toMeasure).toReal := by
  have _ : MeasurableSingletonClass (InvolutionOrbit hm) :=
    measurableSingletonClass_involutionOrbit hm
  obtain ⟨_, h_ac⟩ := ac_of_klDiv_map_ne_top P hm hfin
  have hint_w : Integrable (pairTotalVar P hm) (pairProb P hm).toMeasure :=
    integrable_pairTotalVar_orbit P hm
  obtain ⟨hint_E, _⟩ := integrable_pairEntropyProd_of_ne_top P hm hfin
  have hmem : ∀ᵐ e ∂(pairProb P hm).toMeasure, pairTotalVar P hm e ∈ Ico (0 : ℝ) 1 :=
    ae_of_all _ (pairTotalVar_mem_Ico P hm h_ac)
  have h_eq : (fun e ↦ involutionKLBound (pairTotalVar P hm e)) = pairEntropyProd P hm := by
    ext e; exact (pairEntropyProd_eq_involutionKLBound_pairTotalVar P hm h_ac e).symm
  have hint_B : Integrable (fun e ↦ involutionKLBound (pairTotalVar P hm e))
      (pairProb P hm).toMeasure := by
    rwa [h_eq]
  have hjensen := PaperLib.ConvexOn.map_integral_le_real
    convexOn_involutionKLBound_Ico hmem hint_w hint_B
  have hL : ∫ e, pairTotalVar P hm e ∂(pairProb P hm).toMeasure =
      tvDistHalf P.toMeasure (P.map m).toMeasure := by
    rw [← tsum_pairProb_mul_pairTotalVar_eq_tvDistHalf P hm]
    simpa [smul_eq_mul] using PMF.integral_eq_tsum (pairProb P hm) (pairTotalVar P hm) hint_w
  have hR : ∫ e, involutionKLBound (pairTotalVar P hm e) ∂(pairProb P hm).toMeasure =
      (klDiv P.toMeasure (P.map m).toMeasure).toReal := by
    rw [h_eq, ← tsum_pairProb_mul_pairEntropyProd_eq_toReal_klDiv P hm hfin]
    simpa [smul_eq_mul] using PMF.integral_eq_tsum (pairProb P hm) (pairEntropyProd P hm) hint_E
  rwa [hL, hR] at hjensen

/-- **Main Involution KL–TV Inequality (Theorem, Eq. (5)) — unconditional `ℝ≥0∞` form**:
For any countable set `S`, probability distribution `P`, and involution `m : S → S`,
`eInvolutionKLBound (Δ(P, P')) ≤ klDiv P P'`. -/
theorem eInvolutionKLBound_tvDistHalf_le_klDiv_pmf (P : PMF S) {m : S → S}
    (hm : Function.Involutive m) :
    eInvolutionKLBound (tvDistHalf P.toMeasure (P.map m).toMeasure) ≤
      klDiv P.toMeasure (P.map m).toMeasure := by
  by_cases hfin : klDiv P.toMeasure (P.map m).toMeasure = ∞
  · rw [hfin]; exact le_top
  · obtain ⟨_, h_ac⟩ := ac_of_klDiv_map_ne_top P hm hfin
    rw [eInvolutionKLBound_of_lt_one (tvDistHalf_lt_one_of_ac P hm h_ac)]
    exact (ENNReal.ofReal_le_iff_le_toReal hfin).mpr
      (involutionKLBound_tvDistHalf_le_toReal_klDiv_pmf P hm hfin)

end DiscreteProof

end Papers.arxiv_2204_00875
