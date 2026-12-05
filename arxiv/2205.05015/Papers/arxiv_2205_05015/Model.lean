module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasper Goseling, Milan Lopuhaä-Zwakenberg,
   "Robust Optimization for Local Differential Privacy", arXiv:2205.05015 (v1),
   https://arxiv.org/abs/2205.05015. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.Basic
public import PaperLib.InformationTheory.FDivergence.Finite
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Intrinsic

import Mathlib.Basic.Real.Basic

/-!
# Problem Model for Robust Optimization in Local Differential Privacy

Formalization of the model from Goseling and Lopuhaä-Zwakenberg (`arXiv:2205.05015v1`,
Section `\ref{sec:model}`):

1. Joint distributions on `S × U` (`ProbabilityTheory.IsProbDist` and `PMF`), sensitive marginal
   `marginalS`, and conditional distribution `condU`.
2. Chi-squared uncertainty set `chiSqUncertaintySet`, bridged to `InformationTheory.pmfFDiv` and
   `InformationTheory.chiSqDiv`, with quadratic normalization, convexity, closedness, compactness,
   marginal positivity propagation, and nonempty intrinsic interior.
3. Release protocols (`InformationTheory.IsDiscreteMarkovKernel`), `inducedOutputKernel`,
   `IsRLDP` bridged to `InformationTheory.IsPureDP`, `privacyLoss`, `expectedDistortion`, and the
   four problems `NUNP`, `NURP`, `RUNP`, `RURP` with feasibility and optimal-value orderings.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2205_05015

open ProbabilityTheory InformationTheory

section MarginalAndConditional

variable {S U : Type*}

/-- Marginal probability of sensitive attribute `s : S` under `P : S × U → ℝ`. -/
noncomputable def marginalS [Fintype U] (P : S × U → ℝ) (s : S) : ℝ := ∑ u : U, P (s, u)

/-- Unfolding formula for `marginalS`. -/
theorem marginalS_def [Fintype U] (P : S × U → ℝ) :
    marginalS P = fun s ↦ ∑ u : U, P (s, u) := by rfl

/-- Pointwise evaluation of `marginalS`. -/
@[simp, grind =]
theorem marginalS_apply [Fintype U] (P : S × U → ℝ) (s : S) :
    marginalS P s = ∑ u : U, P (s, u) := by rfl

/-- Every sensitive marginal probability of a joint distribution is nonnegative. -/
theorem marginalS_nonneg [Fintype S] [Fintype U] {P : S × U → ℝ} (hP : IsProbDist P) (s : S) :
    0 ≤ marginalS P s :=
  Finset.sum_nonneg fun u _ ↦ hP.nonneg (s, u)

/-- Every sensitive marginal probability of a joint distribution is at most `1`. -/
theorem marginalS_le_one [Fintype S] [Fintype U] {P : S × U → ℝ} (hP : IsProbDist P) (s : S) :
    marginalS P s ≤ 1 := by
  rw [marginalS_apply, ← hP.sum_eq_one, Fintype.sum_prod_type]
  exact Finset.single_le_sum (fun s' _ ↦ Finset.sum_nonneg fun u _ ↦ hP.nonneg (s', u))
    (Finset.mem_univ s)

/-- The sensitive marginal of a joint probability distribution sums to `1`. -/
theorem sum_marginalS_eq_one [Fintype S] [Fintype U] {P : S × U → ℝ} (hP : IsProbDist P) :
    ∑ s : S, marginalS P s = 1 := by
  simp only [marginalS_apply, ← Fintype.sum_prod_type]; exact hP.sum_eq_one

/-- The sensitive marginal of a joint probability distribution is a probability distribution. -/
theorem isProbDist_marginalS [Fintype S] [Fintype U] {P : S × U → ℝ} (hP : IsProbDist P) :
    IsProbDist (marginalS P) :=
  isProbDist_iff.mpr ⟨marginalS_nonneg hP, sum_marginalS_eq_one hP⟩

/-- A sensitive marginal vanishes iff all joint entries in that fiber vanish. -/
theorem marginalS_eq_zero_iff [Fintype S] [Fintype U] {P : S × U → ℝ} (hP : IsProbDist P)
    (s : S) : marginalS P s = 0 ↔ ∀ u : U, P (s, u) = 0 := by
  rw [marginalS_apply, Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦ hP.nonneg (s, u)]; simp

/-- A sensitive marginal is positive iff some joint entry in that fiber is positive. -/
theorem marginalS_pos_iff [Fintype S] [Fintype U] {P : S × U → ℝ} (hP : IsProbDist P) (s : S) :
    0 < marginalS P s ↔ ∃ u : U, 0 < P (s, u) := by
  refine ⟨fun hs ↦ ?_, fun ⟨u, hu⟩ ↦ lt_of_lt_of_le hu
    (Finset.single_le_sum (fun u' _ ↦ hP.nonneg (s, u')) (Finset.mem_univ u))⟩
  by_contra! hle
  have hsum : marginalS P s = 0 :=
    (marginalS_eq_zero_iff hP s).mpr fun u ↦ le_antisymm (hle u) (hP.nonneg (s, u))
  linarith

/-- Conditional probability `P(u | s) = P(s, u) / marginalS P s`, guarded via
`0 < marginalS P s` in downstream theorems. -/
noncomputable def condU [Fintype U] (P : S × U → ℝ) (s : S) (u : U) : ℝ :=
  P (s, u) / marginalS P s

/-- Unfolding formula for `condU`. -/
theorem condU_def [Fintype U] (P : S × U → ℝ) :
    condU P = fun s u ↦ P (s, u) / marginalS P s := by rfl

/-- Pointwise evaluation of `condU`. -/
@[simp, grind =]
theorem condU_apply [Fintype U] (P : S × U → ℝ) (s : S) (u : U) :
    condU P s u = P (s, u) / marginalS P s := by rfl

/-- Every conditional probability entry of a joint probability distribution is nonnegative. -/
theorem condU_nonneg [Fintype S] [Fintype U] {P : S × U → ℝ} (hP : IsProbDist P) (s : S)
    (u : U) : 0 ≤ condU P s u :=
  div_nonneg (hP.nonneg (s, u)) (marginalS_nonneg hP s)

/-- Conditional probabilities sum to `1` whenever the sensitive marginal is nonzero. -/
theorem sum_condU_eq_one [Fintype U] {P : S × U → ℝ} {s : S} (hs : marginalS P s ≠ 0) :
    ∑ u : U, condU P s u = 1 := by
  simp only [condU_apply, ← Finset.sum_div, marginalS_apply]; exact div_self hs

/-- On any fiber with positive marginal, `condU P s` is a probability distribution. -/
theorem isProbDist_condU [Fintype S] [Fintype U] {P : S × U → ℝ} (hP : IsProbDist P) {s : S}
    (hs : 0 < marginalS P s) : IsProbDist (condU P s) :=
  isProbDist_iff.mpr ⟨condU_nonneg hP s, sum_condU_eq_one hs.ne'⟩

/-- Every conditional probability entry of a joint probability distribution is at most `1`. -/
theorem condU_le_one [Fintype S] [Fintype U] {P : S × U → ℝ} (hP : IsProbDist P) (s : S)
    (u : U) : condU P s u ≤ 1 := by
  rcases (marginalS_nonneg hP s).eq_or_lt with hs0 | hspos
  · rw [condU_apply, ← hs0, div_zero]; exact zero_le_one
  · exact (isProbDist_condU hP hspos).le_one u

/-- Factorization `marginalS P s * condU P s u = P (s, u)` for any joint distribution. -/
theorem marginalS_mul_condU_eq [Fintype S] [Fintype U] {P : S × U → ℝ} (hP : IsProbDist P)
    (s : S) (u : U) : marginalS P s * condU P s u = P (s, u) := by
  rcases (marginalS_nonneg hP s).eq_or_lt with hs0 | hspos
  · rw [← hs0, zero_mul, (marginalS_eq_zero_iff hP s).mp hs0.symm u]
  · rw [condU_apply, mul_div_cancel₀ _ hspos.ne']

/-- Factorization `marginalS P s * condU P s u = P (s, u)` under positive marginal. -/
theorem marginalS_mul_condU_eq_of_pos [Fintype U] {P : S × U → ℝ} {s : S}
    (hs : 0 < marginalS P s) (u : U) : marginalS P s * condU P s u = P (s, u) := by
  rw [condU_apply, mul_div_cancel₀ _ hs.ne']

end MarginalAndConditional

section ChiSqUncertaintySet

variable {S U : Type*} [Fintype S] [Fintype U]

/-- Chi-squared uncertainty set centered at `P_hat` with radius `B`, guarding `/ 0` via
`∀ p, P p = 0 → P_hat p = 0`. -/
noncomputable def chiSqUncertaintySet (P_hat : S × U → ℝ) (B : ℝ) : Set (S × U → ℝ) :=
  {P | IsProbDist P ∧ (∀ p, P p = 0 → P_hat p = 0) ∧
    ∑ p : S × U, (P_hat p - P p) ^ 2 / P p ≤ B}

/-- Unfolding formula for `chiSqUncertaintySet`. -/
theorem chiSqUncertaintySet_def (P_hat : S × U → ℝ) (B : ℝ) :
    chiSqUncertaintySet P_hat B = {P | IsProbDist P ∧ (∀ p, P p = 0 → P_hat p = 0) ∧
      ∑ p : S × U, (P_hat p - P p) ^ 2 / P p ≤ B} := by rfl

/-- Membership characterization for `chiSqUncertaintySet`. -/
@[simp, grind =]
theorem mem_chiSqUncertaintySet {P_hat : S × U → ℝ} {B : ℝ} {P : S × U → ℝ} :
    P ∈ chiSqUncertaintySet P_hat B ↔ IsProbDist P ∧ (∀ p, P p = 0 → P_hat p = 0) ∧
      ∑ p : S × U, (P_hat p - P p) ^ 2 / P p ≤ B := by exact Iff.rfl

private lemma pmfFDiv_sub_one_sq_eq_ofReal_sum {P_hat P : S × U → ℝ} (hP_hat : IsProbDist P_hat)
    (hP : IsProbDist P) (hsupp : ∀ p, P p = 0 → P_hat p = 0) :
    pmfFDiv (fun t : ℝ ↦ (t - 1) ^ 2) hP_hat.toPMF hP.toPMF =
      ENNReal.ofReal (∑ p : S × U, (P_hat p - P p) ^ 2 / P p) := by
  have hsub : hP_hat.toPMF.support ⊆ hP.toPMF.support := fun p hp ↦ by
    rw [PMF.mem_support_iff, hP_hat.toPMF_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le] at hp
    rw [PMF.mem_support_iff, hP.toPMF_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    by_contra hle; linarith [hsupp p (le_antisymm (not_lt.mp hle) (hP.nonneg p))]
  have hcvx : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ (t - 1) ^ 2) := by
    refine ⟨convex_Ioi (0 : ℝ), fun x _ y _ u v hu hv huv ↦ ?_⟩
    have h := (Even.convexOn_pow ⟨1, rfl⟩ : ConvexOn ℝ Set.univ (fun z : ℝ ↦ z ^ 2)).2
      (Set.mem_univ (x - 1)) (Set.mem_univ (y - 1)) hu hv huv
    simp only [smul_eq_mul] at h ⊢
    rwa [show u * (x - 1) + v * (y - 1) = u * x + v * y - 1 by linarith] at h
  have hcont0 : Filter.Tendsto (fun t : ℝ ↦ (t - 1) ^ 2) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (((0 : ℝ) - 1) ^ 2)) :=
    ((show Continuous (fun t : ℝ ↦ (t - 1) ^ 2) by fun_prop).continuousAt).tendsto.mono_left
      nhdsWithin_le_nhds
  rw [pmfFDiv_eq_ofReal_sum hcvx (by simp) hcont0 hsub]; congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [hP_hat.toReal_toPMF_apply, hP.toReal_toPMF_apply]
  by_cases hq : hP.toPMF p = 0
  · have hp0 : P p = 0 := le_antisymm (ENNReal.ofReal_eq_zero.mp
      (by simpa [hP.toPMF_apply] using hq)) (hP.nonneg p)
    simp [hq, hp0, hsupp p hp0]
  · have hp0 : P p ≠ 0 := fun hpz ↦ hq (by simp [hP.toPMF_apply, hpz])
    rw [ite_eq_right_iff.mpr (fun h ↦ (hq h).elim)]; field_simp

/-- Equivalence between `chiSqUncertaintySet P_hat B` and the `pmfFDiv` sublevel set. -/
theorem mem_chiSqUncertaintySet_iff_pmfFDiv_le {P_hat P : S × U → ℝ} (hP_hat : IsProbDist P_hat)
    {B : ℝ} (hB : 0 ≤ B) :
    P ∈ chiSqUncertaintySet P_hat B ↔
      ∃ hP : IsProbDist P, pmfFDiv (fun t : ℝ ↦ (t - 1) ^ 2) hP_hat.toPMF hP.toPMF ≤
        ENNReal.ofReal B := by
  refine ⟨fun ⟨hP, hsupp, hsum⟩ ↦ ⟨hP, ?_⟩, fun ⟨hP, hle⟩ ↦ ?_⟩
  · rw [pmfFDiv_sub_one_sq_eq_ofReal_sum hP_hat hP hsupp]; exact ENNReal.ofReal_le_ofReal hsum
  · have hsub : hP_hat.toPMF.support ⊆ hP.toPMF.support := by
      by_contra hnsub; rw [pmfFDiv_of_not_support_subset _ hnsub] at hle
      exact not_lt_of_ge hle ENNReal.ofReal_lt_top
    have hsupp : ∀ p, P p = 0 → P_hat p = 0 := fun p hp0 ↦ by
      by_contra hne
      have hm1 : p ∈ hP_hat.toPMF.support := by
        rw [PMF.mem_support_iff, hP_hat.toPMF_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le]
        exact lt_of_le_of_ne (hP_hat.nonneg p) (Ne.symm hne)
      have hm2 := hsub hm1
      rw [PMF.mem_support_iff, hP.toPMF_apply, hp0, ENNReal.ofReal_zero] at hm2; exact hm2 rfl
    rw [pmfFDiv_sub_one_sq_eq_ofReal_sum hP_hat hP hsupp, ENNReal.ofReal_le_ofReal_iff hB] at hle
    exact ⟨hP, hsupp, hle⟩

/-- Equivalence between `chiSqUncertaintySet P_hat B` and the `chiSqDiv` sublevel set. -/
theorem mem_chiSqUncertaintySet_iff_chiSqDiv_le
    [MeasurableSpace (S × U)] [MeasurableSingletonClass (S × U)]
    {P_hat P : S × U → ℝ} (hP_hat : IsProbDist P_hat) {B : ℝ} (hB : 0 ≤ B) :
    P ∈ chiSqUncertaintySet P_hat B ↔
      ∃ hP : IsProbDist P,
        chiSqDiv hP_hat.toPMF.toMeasure hP.toPMF.toMeasure ≤ ENNReal.ofReal B := by
  rw [mem_chiSqUncertaintySet_iff_pmfFDiv_le hP_hat hB]
  exact exists_congr fun hP ↦ by rw [pmfFDiv_eq_fDiv, fDiv_sub_one_sq]

/-- Quadratic expansion form `∑ p, P_hat p ^ 2 / P p ≤ B + 1` of `chiSqUncertaintySet`. -/
theorem mem_chiSqUncertaintySet_iff_sum_sq_div {P_hat P : S × U → ℝ} (hP_hat : IsProbDist P_hat)
    {B : ℝ} : P ∈ chiSqUncertaintySet P_hat B ↔ IsProbDist P ∧
      (∀ p, P p = 0 → P_hat p = 0) ∧ ∑ p : S × U, P_hat p ^ 2 / P p ≤ B + 1 := by
  rw [mem_chiSqUncertaintySet]
  refine and_congr_right fun hP ↦ and_congr_right fun hsupp ↦ ?_
  have hid : ∑ p : S × U, (P_hat p - P p) ^ 2 / P p =
      (∑ p : S × U, P_hat p ^ 2 / P p) - 1 := by
    have hpt : ∀ p : S × U, (P_hat p - P p) ^ 2 / P p =
        P_hat p ^ 2 / P p - 2 * P_hat p + P p := fun p ↦ by
      by_cases hp0 : P p = 0 <;> [simp [hp0, hsupp p hp0]; (field_simp; ring)]
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hP_hat.sum_eq_one, hP.sum_eq_one]; ring
  rw [hid]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- The empirical distribution `P_hat` lies in `chiSqUncertaintySet P_hat B` for `0 ≤ B`. -/
theorem self_mem_chiSqUncertaintySet {P_hat : S × U → ℝ} (hP_hat : IsProbDist P_hat) {B : ℝ}
    (hB : 0 ≤ B) : P_hat ∈ chiSqUncertaintySet P_hat B :=
  ⟨hP_hat, fun _ h ↦ h, by simpa using hB⟩

/-- Upward monotonicity of `chiSqUncertaintySet P_hat B` in the radius `B`. -/
theorem chiSqUncertaintySet_mono {P_hat : S × U → ℝ} {B₁ B₂ : ℝ} (hB : B₁ ≤ B₂) :
    chiSqUncertaintySet P_hat B₁ ⊆ chiSqUncertaintySet P_hat B₂ :=
  fun _ hP ↦ ⟨hP.1, hP.2.1, hP.2.2.trans hB⟩

/-- Convexity of the chi-squared uncertainty set `chiSqUncertaintySet P_hat B`. -/
theorem convex_chiSqUncertaintySet (P_hat : S × U → ℝ) (B : ℝ) :
    Convex ℝ (chiSqUncertaintySet P_hat B) := by
  rintro P₁ ⟨h1, hs1, hsum1⟩ P₂ ⟨h2, hs2, hsum2⟩ a b ha hb hab
  have hprob : IsProbDist (a • P₁ + b • P₂) := isProbDist_iff.mpr
    ⟨fun p ↦ add_nonneg (mul_nonneg ha (h1.nonneg p)) (mul_nonneg hb (h2.nonneg p)), by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, h1.sum_eq_one, h2.sum_eq_one, mul_one]; exact hab⟩
  have hsupp : ∀ p, (a • P₁ + b • P₂) p = 0 → P_hat p = 0 := fun p hp0 ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hp0
    rcases ha.eq_or_lt with rfl | ha_pos
    · rw [show b = 1 by linarith, zero_mul, zero_add, one_mul] at hp0; exact hs2 p hp0
    · have haP : a * P₁ p = 0 :=
        le_antisymm (by linarith [mul_nonneg hb (h2.nonneg p)]) (mul_nonneg ha (h1.nonneg p))
      exact hs1 p ((mul_eq_zero.mp haP).resolve_left ha_pos.ne')
  have hterm : ∀ p : S × U,
      (P_hat p - (a • P₁ + b • P₂) p) ^ 2 / (a • P₁ + b • P₂) p ≤
        a * ((P_hat p - P₁ p) ^ 2 / P₁ p) + b * ((P_hat p - P₂ p) ^ 2 / P₂ p) := by
    intro p; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hph : P_hat p = 0
    · have h0x : ∀ x : ℝ, 0 ≤ x → (0 - x) ^ 2 / x = x := fun x hx ↦ by
        rcases hx.eq_or_lt with rfl | hx_pos <;>
          [simp; (rw [zero_sub, neg_sq, sq, mul_div_cancel_right₀ _ hx_pos.ne'])]
      rw [hph, h0x _ (add_nonneg (mul_nonneg ha (h1.nonneg p)) (mul_nonneg hb (h2.nonneg p))),
        h0x _ (h1.nonneg p), h0x _ (h2.nonneg p)]
    · have hx1 : 0 < P₁ p := lt_of_le_of_ne (h1.nonneg p) (fun h ↦ hph (hs1 p h.symm))
      have hx2 : 0 < P₂ p := lt_of_le_of_ne (h2.nonneg p) (fun h ↦ hph (hs2 p h.symm))
      have hmix : 0 < a * P₁ p + b * P₂ p := by
        rcases ha.eq_or_lt with rfl | ha_pos
        · simpa [show b = 1 by linarith] using hx2
        · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hx1) (mul_nonneg hb hx2.le)
      have h1' : P_hat p - (a * P₁ p + b * P₂ p) =
          a * (P_hat p - P₁ p) + b * (P_hat p - P₂ p) := by
        calc P_hat p - (a * P₁ p + b * P₂ p)
            = (a + b) * P_hat p - (a * P₁ p + b * P₂ p) := by rw [hab, one_mul]
          _ = a * (P_hat p - P₁ p) + b * (P_hat p - P₂ p) := by ring
      have hdiff : a * ((P_hat p - P₁ p) ^ 2 / P₁ p) + b * ((P_hat p - P₂ p) ^ 2 / P₂ p) -
          (P_hat p - (a * P₁ p + b * P₂ p)) ^ 2 / (a * P₁ p + b * P₂ p) =
          a * b * (P_hat p * (P₂ p - P₁ p)) ^ 2 / (P₁ p * P₂ p * (a * P₁ p + b * P₂ p)) := by
        rw [h1']; field_simp [hx1.ne', hx2.ne', hmix.ne']; ring
      have hnn : 0 ≤ a * b * (P_hat p * (P₂ p - P₁ p)) ^ 2 /
          (P₁ p * P₂ p * (a * P₁ p + b * P₂ p)) := by positivity
      linarith
  refine ⟨hprob, hsupp, (Finset.sum_le_sum fun p _ ↦ hterm p).trans ?_⟩
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  calc a * ∑ p, (P_hat p - P₁ p) ^ 2 / P₁ p + b * ∑ p, (P_hat p - P₂ p) ^ 2 / P₂ p
      ≤ a * B + b * B :=
        add_le_add (mul_le_mul_of_nonneg_left hsum1 ha) (mul_le_mul_of_nonneg_left hsum2 hb)
    _ = B := by rw [← add_mul, hab, one_mul]

/-- Closedness of `chiSqUncertaintySet P_hat B` in `S × U → ℝ`. -/
theorem isClosed_chiSqUncertaintySet (P_hat : S × U → ℝ) (B : ℝ) :
    IsClosed (chiSqUncertaintySet P_hat B) := by
  refine IsSeqClosed.isClosed fun u P hu hlim ↦ ?_
  have hlim_pt : ∀ p, Filter.Tendsto (fun n ↦ u n p) Filter.atTop (nhds (P p)) :=
    fun p ↦ (continuous_apply p).continuousAt.tendsto.comp hlim
  have hprob : IsProbDist P := isProbDist_iff.mpr
    ⟨fun p ↦ ge_of_tendsto (hlim_pt p) (Filter.Eventually.of_forall fun n ↦ (hu n).1.nonneg p),
      tendsto_nhds_unique (tendsto_finsetSum Finset.univ fun p _ ↦ hlim_pt p)
        (tendsto_const_nhds.congr'
          (Filter.Eventually.of_forall fun n ↦ (hu n).1.sum_eq_one.symm))⟩
  have hsupp : ∀ p, P p = 0 → P_hat p = 0 := fun p hp0 ↦ by
    by_contra hne
    have hle_pt : ∀ n : ℕ, (P_hat p - u n p) ^ 2 ≤ B * u n p := fun n ↦ by
      have hpos : 0 < u n p :=
        lt_of_le_of_ne ((hu n).1.nonneg p) fun h ↦ hne ((hu n).2.1 p h.symm)
      exact (div_le_iff₀ hpos).mp ((Finset.single_le_sum
        (f := fun q ↦ (P_hat q - u n q) ^ 2 / u n q)
        (fun q _ ↦ div_nonneg (sq_nonneg _) ((hu n).1.nonneg q)) (Finset.mem_univ p)).trans
        (hu n).2.2)
    have hlim_ineq := le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub (hlim_pt p)).pow 2)
      (tendsto_const_nhds.mul (hlim_pt p)) (Filter.Eventually.of_forall hle_pt)
    rw [hp0, sub_zero, mul_zero] at hlim_ineq
    exact hne (sq_eq_zero_iff.mp (le_antisymm hlim_ineq (sq_nonneg _)))
  have hterm_tend : ∀ p, Filter.Tendsto (fun n ↦ (P_hat p - u n p) ^ 2 / u n p) Filter.atTop
      (nhds ((P_hat p - P p) ^ 2 / P p)) := fun p ↦ by
    by_cases hp0 : P p = 0
    · have hph0 : P_hat p = 0 := hsupp p hp0
      have heq : (fun n ↦ (P_hat p - u n p) ^ 2 / u n p) = fun n ↦ u n p := by
        ext n; rw [hph0, zero_sub, neg_sq]
        rcases ((hu n).1.nonneg p).eq_or_lt with h0 | hpos <;>
          [simp [← h0]; rw [sq, mul_div_cancel_right₀ _ hpos.ne']]
      rw [heq, hph0, hp0]; simpa [hp0] using hlim_pt p
    · exact ((tendsto_const_nhds.sub (hlim_pt p)).pow 2).div (hlim_pt p) hp0
  exact ⟨hprob, hsupp, le_of_tendsto (tendsto_finsetSum Finset.univ fun p _ ↦ hterm_tend p)
    (Filter.Eventually.of_forall fun n ↦ (hu n).2.2)⟩

/-- Compactness of `chiSqUncertaintySet P_hat B` in `S × U → ℝ`. -/
theorem isCompact_chiSqUncertaintySet (P_hat : S × U → ℝ) (B : ℝ) :
    IsCompact (chiSqUncertaintySet P_hat B) :=
  IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ ↦ isCompact_Icc)
    (isClosed_chiSqUncertaintySet P_hat B) fun _ hP p _ ↦ hP.1.mem_Icc p

/-- At zero radius, the chi-squared uncertainty set collapses to `{P_hat}`. -/
theorem chiSqUncertaintySet_zero_eq_singleton {P_hat : S × U → ℝ} (hP_hat : IsProbDist P_hat) :
    chiSqUncertaintySet P_hat 0 = {P_hat} := by
  ext P
  refine ⟨fun ⟨hP, hsupp, hsum⟩ ↦ ?_, fun h ↦ h ▸ self_mem_chiSqUncertaintySet hP_hat le_rfl⟩
  have hzero : ∀ p ∈ (Finset.univ : Finset (S × U)), (P_hat p - P p) ^ 2 / P p = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦ div_nonneg (sq_nonneg _) (hP.nonneg p)).mp <|
      le_antisymm hsum (Finset.sum_nonneg fun p _ ↦ div_nonneg (sq_nonneg _) (hP.nonneg p))
  ext p; rcases (hP.nonneg p).eq_or_lt with hp0 | hp_pos
  · rw [← hp0, hsupp p hp0.symm]
  · rcases div_eq_zero_iff.mp (hzero p (Finset.mem_univ p)) with hsq | hp0
    · exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)).symm
    · exact absurd hp0 hp_pos.ne'

/-- Positivity of a sensitive marginal propagates from `P_hat` to `chiSqUncertaintySet`. -/
theorem marginalS_pos_of_mem_chiSqUncertaintySet {P_hat P : S × U → ℝ} {B : ℝ}
    (hP : P ∈ chiSqUncertaintySet P_hat B) {s : S} (hs : 0 < marginalS P_hat s) :
    0 < marginalS P s := by
  have hex : ∃ u : U, 0 < P_hat (s, u) := by
    by_contra! hle
    have hsum : marginalS P_hat s ≤ 0 := Finset.sum_nonpos fun u _ ↦ hle u
    linarith
  obtain ⟨u, hu⟩ := hex
  have hP_pos : 0 < P (s, u) :=
    lt_of_le_of_ne (hP.1.nonneg (s, u)) fun h ↦ hu.ne' (hP.2.1 (s, u) h.symm)
  exact lt_of_lt_of_le hP_pos
    (Finset.single_le_sum (fun u' _ ↦ hP.1.nonneg (s, u')) (Finset.mem_univ u))

/-- Nonemptiness of the intrinsic interior of `chiSqUncertaintySet P_hat B` for `0 ≤ B`. -/
theorem intrinsicInterior_chiSqUncertaintySet_nonempty {P_hat : S × U → ℝ}
    (hP_hat : IsProbDist P_hat) {B : ℝ} (hB : 0 ≤ B) :
    (intrinsicInterior ℝ (chiSqUncertaintySet P_hat B)).Nonempty :=
  Set.Nonempty.intrinsicInterior (convex_chiSqUncertaintySet P_hat B)
    ⟨P_hat, self_mem_chiSqUncertaintySet hP_hat hB⟩

end ChiSqUncertaintySet

section RLDPAndProblems

variable {S U Y : Type*}

/-- Induced output distribution `P(Y = y | S = s) = ∑ u, P(u | s) P_Y(y | s, u)`. -/
noncomputable def inducedOutputKernel [Fintype U] (P : S × U → ℝ) (P_Y : S × U → Y → ℝ)
    (s : S) (y : Y) : ℝ := ∑ u : U, condU P s u * P_Y (s, u) y

/-- Unfolding formula for `inducedOutputKernel`. -/
theorem inducedOutputKernel_def [Fintype U] (P : S × U → ℝ) (P_Y : S × U → Y → ℝ) :
    inducedOutputKernel P P_Y = fun s y ↦ ∑ u : U, condU P s u * P_Y (s, u) y := by rfl

/-- Pointwise evaluation of `inducedOutputKernel`. -/
@[simp, grind =]
theorem inducedOutputKernel_apply [Fintype U] (P : S × U → ℝ) (P_Y : S × U → Y → ℝ)
    (s : S) (y : Y) : inducedOutputKernel P P_Y s y = ∑ u : U, condU P s u * P_Y (s, u) y := by
  rfl

/-- Nonnegativity of `inducedOutputKernel P P_Y` for distribution `P` and kernel `P_Y`. -/
theorem inducedOutputKernel_nonneg [Fintype S] [Fintype U] [Fintype Y] {P : S × U → ℝ}
    {P_Y : S × U → Y → ℝ} (hP : IsProbDist P) (hPY : IsDiscreteMarkovKernel P_Y) (s : S)
    (y : Y) : 0 ≤ inducedOutputKernel P P_Y s y :=
  Finset.sum_nonneg fun u _ ↦ mul_nonneg (condU_nonneg hP s u) (hPY.nonneg (s, u) y)

/-- Each row of `inducedOutputKernel P P_Y` sums to `1` when `marginalS P s > 0`. -/
theorem sum_inducedOutputKernel_eq_one [Fintype U] [Fintype Y] {P : S × U → ℝ}
    {P_Y : S × U → Y → ℝ} {s : S} (hs : 0 < marginalS P s) (hPY : IsDiscreteMarkovKernel P_Y) :
    ∑ y : Y, inducedOutputKernel P P_Y s y = 1 := by
  simp only [inducedOutputKernel_apply]; rw [Finset.sum_comm]
  calc ∑ u : U, ∑ y : Y, condU P s u * P_Y (s, u) y
      = ∑ u : U, condU P s u * ∑ y : Y, P_Y (s, u) y :=
        Finset.sum_congr rfl fun u _ ↦ (Finset.mul_sum Finset.univ (P_Y (s, u)) _).symm
    _ = ∑ u : U, condU P s u :=
        Finset.sum_congr rfl fun u _ ↦ by rw [hPY.sum_eq_one (s, u), mul_one]
    _ = 1 := sum_condU_eq_one hs.ne'

/-- When all sensitive marginals of `P` are positive and `P_Y` is a discrete Markov kernel,
`inducedOutputKernel P P_Y` is a discrete Markov kernel. -/
theorem isDiscreteMarkovKernel_inducedOutputKernel [Fintype S] [Fintype U] [Fintype Y]
    {P : S × U → ℝ} {P_Y : S × U → Y → ℝ} (hP : IsProbDist P) (hs : ∀ s : S, 0 < marginalS P s)
    (hPY : IsDiscreteMarkovKernel P_Y) : IsDiscreteMarkovKernel (inducedOutputKernel P P_Y) :=
  isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one.mpr
    ⟨inducedOutputKernel_nonneg hP hPY, fun s ↦ sum_inducedOutputKernel_eq_one (hs s) hPY⟩

/-- `(ε, F)`-Robust Local Differential Privacy (`RLDP`), guarding zero-marginal conditioning. -/
def IsRLDP [Fintype U] (F : Set (S × U → ℝ)) (P_Y : S × U → Y → ℝ) (ε : ℝ) : Prop :=
  ∀ P ∈ F, ∀ s₁ s₂ : S, 0 < marginalS P s₁ → 0 < marginalS P s₂ → ∀ y : Y,
    inducedOutputKernel P P_Y s₁ y ≤ Real.exp ε * inducedOutputKernel P P_Y s₂ y

/-- Unfolding formula for `IsRLDP`. -/
theorem isRLDP_def [Fintype U] (F : Set (S × U → ℝ)) (P_Y : S × U → Y → ℝ) (ε : ℝ) :
    IsRLDP F P_Y ε = (∀ P ∈ F, ∀ s₁ s₂ : S, 0 < marginalS P s₁ → 0 < marginalS P s₂ →
      ∀ y : Y, inducedOutputKernel P P_Y s₁ y ≤ Real.exp ε * inducedOutputKernel P P_Y s₂ y) := by
  rfl

/-- Characterization of `IsRLDP`. -/
@[simp, grind =]
theorem isRLDP_iff [Fintype U] {F : Set (S × U → ℝ)} {P_Y : S × U → Y → ℝ} {ε : ℝ} :
    IsRLDP F P_Y ε ↔ ∀ P ∈ F, ∀ s₁ s₂ : S, 0 < marginalS P s₁ → 0 < marginalS P s₂ →
      ∀ y : Y, inducedOutputKernel P P_Y s₁ y ≤ Real.exp ε * inducedOutputKernel P P_Y s₂ y := by
  exact Iff.rfl

/-- Antitonicity of `IsRLDP` in the uncertainty set `F`. -/
theorem IsRLDP.mono_set [Fintype U] {F₁ F₂ : Set (S × U → ℝ)} {P_Y : S × U → Y → ℝ} {ε : ℝ}
    (h : IsRLDP F₂ P_Y ε) (hsub : F₁ ⊆ F₂) : IsRLDP F₁ P_Y ε := fun P hP ↦ h P (hsub hP)

/-- Bridge between `IsRLDP` and `InformationTheory.IsPureDP` on induced output kernels. -/
theorem isRLDP_iff_forall_isPureDP [Fintype U] {F : Set (S × U → ℝ)} {P_Y : S × U → Y → ℝ}
    {ε : ℝ} (hpos : ∀ P ∈ F, ∀ s : S, 0 < marginalS P s) :
    IsRLDP F P_Y ε ↔ ∀ P ∈ F, IsPureDP (fun _ _ ↦ True) (inducedOutputKernel P P_Y) ε := by
  simp only [isRLDP_iff, isPureDP_iff_pointwise]
  exact ⟨fun h P hP s₁ s₂ _ y ↦ h P hP s₁ s₂ (hpos P hP s₁) (hpos P hP s₂) y,
    fun h P hP s₁ s₂ _ _ y ↦ h P hP trivial y⟩

/-- Privacy-loss linear functional
`∑ u, (P(u | s₁) P_Y(y | s₁, u) - e^ε P(u | s₂) P_Y(y | s₂, u))`. -/
noncomputable def privacyLoss [Fintype U] (P : S × U → ℝ) (P_Y : S × U → Y → ℝ) (ε : ℝ)
    (y : Y) (s₁ s₂ : S) : ℝ :=
  ∑ u : U, (condU P s₁ u * P_Y (s₁, u) y - Real.exp ε * condU P s₂ u * P_Y (s₂, u) y)

/-- Unfolding formula for `privacyLoss`. -/
theorem privacyLoss_def [Fintype U] (P : S × U → ℝ) (P_Y : S × U → Y → ℝ) (ε : ℝ) (y : Y)
    (s₁ s₂ : S) : privacyLoss P P_Y ε y s₁ s₂ =
      ∑ u : U, (condU P s₁ u * P_Y (s₁, u) y - Real.exp ε * condU P s₂ u * P_Y (s₂, u) y) := by
  rfl

/-- Pointwise evaluation of `privacyLoss`. -/
@[simp, grind =]
theorem privacyLoss_apply [Fintype U] (P : S × U → ℝ) (P_Y : S × U → Y → ℝ) (ε : ℝ) (y : Y)
    (s₁ s₂ : S) : privacyLoss P P_Y ε y s₁ s₂ =
      ∑ u : U, (condU P s₁ u * P_Y (s₁, u) y - Real.exp ε * condU P s₂ u * P_Y (s₂, u) y) := by
  rfl

/-- Expression of `privacyLoss` as the difference of induced output probabilities. -/
theorem privacyLoss_eq_inducedOutputKernel_sub [Fintype U] (P : S × U → ℝ) (P_Y : S × U → Y → ℝ)
    (ε : ℝ) (y : Y) (s₁ s₂ : S) : privacyLoss P P_Y ε y s₁ s₂ =
      inducedOutputKernel P P_Y s₁ y - Real.exp ε * inducedOutputKernel P P_Y s₂ y := by
  simp only [privacyLoss_apply, inducedOutputKernel_apply, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun u _ ↦ by ring

/-- Characterization of `IsRLDP` by nonpositivity of `privacyLoss`. -/
theorem isRLDP_iff_privacyLoss_nonpos [Fintype U] (F : Set (S × U → ℝ)) (P_Y : S × U → Y → ℝ)
    (ε : ℝ) : IsRLDP F P_Y ε ↔ ∀ P ∈ F, ∀ s₁ s₂ : S, 0 < marginalS P s₁ →
      0 < marginalS P s₂ → ∀ y : Y, privacyLoss P P_Y ε y s₁ s₂ ≤ 0 := by
  simp only [isRLDP_iff, privacyLoss_eq_inducedOutputKernel_sub, sub_nonpos]

/-- Expected distortion `E_{(S, U) ~ P}[d(U, Y)]` of a release protocol `P_Y` under `P`. -/
noncomputable def expectedDistortion [Fintype S] [Fintype U] [Fintype Y] (d : U → Y → ℝ)
    (P : S × U → ℝ) (P_Y : S × U → Y → ℝ) : ℝ :=
  ∑ s : S, ∑ u : U, ∑ y : Y, P (s, u) * P_Y (s, u) y * d u y

/-- Unfolding formula for `expectedDistortion`. -/
theorem expectedDistortion_def [Fintype S] [Fintype U] [Fintype Y] (d : U → Y → ℝ)
    (P : S × U → ℝ) (P_Y : S × U → Y → ℝ) :
    expectedDistortion d P P_Y = ∑ s : S, ∑ u : U, ∑ y : Y, P (s, u) * P_Y (s, u) y * d u y := by
  rfl

/-- Evaluation of `expectedDistortion`. -/
@[simp, grind =]
theorem expectedDistortion_apply [Fintype S] [Fintype U] [Fintype Y] (d : U → Y → ℝ)
    (P : S × U → ℝ) (P_Y : S × U → Y → ℝ) :
    expectedDistortion d P P_Y = ∑ s : S, ∑ u : U, ∑ y : Y, P (s, u) * P_Y (s, u) y * d u y := by
  rfl

/-- Product-indexed sum form of `expectedDistortion`. -/
theorem expectedDistortion_eq_sum_prod [Fintype S] [Fintype U] [Fintype Y] (d : U → Y → ℝ)
    (P : S × U → ℝ) (P_Y : S × U → Y → ℝ) :
    expectedDistortion d P P_Y = ∑ p : S × U, P p * ∑ y : Y, P_Y p y * d p.2 y := by
  rw [expectedDistortion_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring

/-- Nonnegativity of `expectedDistortion` for nonnegative distortion `d`. -/
theorem expectedDistortion_nonneg [Fintype S] [Fintype U] [Fintype Y] {d : U → Y → ℝ}
    (hd : ∀ u y, 0 ≤ d u y) {P : S × U → ℝ} (hP : IsProbDist P)
    {P_Y : S × U → Y → ℝ} (hPY : IsDiscreteMarkovKernel P_Y) :
    0 ≤ expectedDistortion d P P_Y :=
  Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun y _ ↦
    mul_nonneg (mul_nonneg (hP.nonneg (s, u)) (hPY.nonneg (s, u) y)) (hd u y)

/-- Uniform absolute bound on `expectedDistortion` across distributions and Markov kernels. -/
theorem abs_expectedDistortion_le [Fintype S] [Fintype U] [Fintype Y] (d : U → Y → ℝ)
    {P : S × U → ℝ} (hP : IsProbDist P) {P_Y : S × U → Y → ℝ} (hPY : IsDiscreteMarkovKernel P_Y) :
    |expectedDistortion d P P_Y| ≤ (Fintype.card S : ℝ) * ∑ u : U, ∑ y : Y, |d u y| := by
  rw [expectedDistortion_apply]
  calc |∑ s : S, ∑ u : U, ∑ y : Y, P (s, u) * P_Y (s, u) y * d u y|
      ≤ ∑ s : S, ∑ u : U, ∑ y : Y, |P (s, u) * P_Y (s, u) y * d u y| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
            Finset.abs_sum_le_sum_abs _ _))
    _ ≤ ∑ _ : S, ∑ u : U, ∑ y : Y, |d u y| := Finset.sum_le_sum fun s _ ↦
        Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun y _ ↦ by
          rw [abs_mul, abs_mul, abs_of_nonneg (hP.nonneg (s, u)),
            abs_of_nonneg (hPY.nonneg (s, u) y)]
          have hmul : P (s, u) * P_Y (s, u) y ≤ 1 := by
            nlinarith [hP.nonneg (s, u), hP.le_one (s, u), hPY.nonneg (s, u) y,
              hPY.le_one (s, u) y]
          simpa using mul_le_mul_of_nonneg_right hmul (abs_nonneg (d u y))
    _ = (Fintype.card S : ℝ) * ∑ u : U, ∑ y : Y, |d u y| := by simp

/-- Feasibility of `P_Y` for the non-robust utility, non-robust privacy (`NUNP`) problem. -/
def IsFeasibleNUNP [Fintype U] [Fintype Y] (P_hat : S × U → ℝ) (ε : ℝ)
    (P_Y : S × U → Y → ℝ) : Prop := IsDiscreteMarkovKernel P_Y ∧ IsRLDP {P_hat} P_Y ε

/-- Unfolding formula for `IsFeasibleNUNP`. -/
theorem isFeasibleNUNP_def [Fintype U] [Fintype Y] (P_hat : S × U → ℝ) (ε : ℝ)
    (P_Y : S × U → Y → ℝ) :
    IsFeasibleNUNP P_hat ε P_Y = (IsDiscreteMarkovKernel P_Y ∧ IsRLDP {P_hat} P_Y ε) := by rfl

/-- Characterization of `IsFeasibleNUNP`. -/
@[simp, grind =]
theorem isFeasibleNUNP_iff [Fintype U] [Fintype Y] {P_hat : S × U → ℝ} {ε : ℝ}
    {P_Y : S × U → Y → ℝ} :
    IsFeasibleNUNP P_hat ε P_Y ↔ IsDiscreteMarkovKernel P_Y ∧ IsRLDP {P_hat} P_Y ε := by
  exact Iff.rfl

/-- Feasibility of `P_Y` for the non-robust utility, robust privacy (`NURP`) problem. -/
def IsFeasibleNURP [Fintype U] [Fintype Y] (F : Set (S × U → ℝ)) (ε : ℝ)
    (P_Y : S × U → Y → ℝ) : Prop := IsDiscreteMarkovKernel P_Y ∧ IsRLDP F P_Y ε

/-- Unfolding formula for `IsFeasibleNURP`. -/
theorem isFeasibleNURP_def [Fintype U] [Fintype Y] (F : Set (S × U → ℝ)) (ε : ℝ)
    (P_Y : S × U → Y → ℝ) :
    IsFeasibleNURP F ε P_Y = (IsDiscreteMarkovKernel P_Y ∧ IsRLDP F P_Y ε) := by rfl

/-- Characterization of `IsFeasibleNURP`. -/
@[simp, grind =]
theorem isFeasibleNURP_iff [Fintype U] [Fintype Y] {F : Set (S × U → ℝ)} {ε : ℝ}
    {P_Y : S × U → Y → ℝ} :
    IsFeasibleNURP F ε P_Y ↔ IsDiscreteMarkovKernel P_Y ∧ IsRLDP F P_Y ε := by exact Iff.rfl

/-- Feasibility of `(P_Y, D)` for the robust utility, non-robust privacy (`RUNP`) problem. -/
def IsFeasibleRUNP [Fintype S] [Fintype U] [Fintype Y] (F : Set (S × U → ℝ))
    (P_hat : S × U → ℝ) (d : U → Y → ℝ) (ε : ℝ) (P_Y : S × U → Y → ℝ) (D : ℝ) : Prop :=
  IsDiscreteMarkovKernel P_Y ∧ IsRLDP {P_hat} P_Y ε ∧ ∀ P ∈ F, expectedDistortion d P P_Y ≤ D

/-- Unfolding formula for `IsFeasibleRUNP`. -/
theorem isFeasibleRUNP_def [Fintype S] [Fintype U] [Fintype Y] (F : Set (S × U → ℝ))
    (P_hat : S × U → ℝ) (d : U → Y → ℝ) (ε : ℝ) (P_Y : S × U → Y → ℝ) (D : ℝ) :
    IsFeasibleRUNP F P_hat d ε P_Y D = (IsDiscreteMarkovKernel P_Y ∧ IsRLDP {P_hat} P_Y ε ∧
      ∀ P ∈ F, expectedDistortion d P P_Y ≤ D) := by rfl

/-- Characterization of `IsFeasibleRUNP`. -/
@[simp, grind =]
theorem isFeasibleRUNP_iff [Fintype S] [Fintype U] [Fintype Y] {F : Set (S × U → ℝ)}
    {P_hat : S × U → ℝ} {d : U → Y → ℝ} {ε : ℝ} {P_Y : S × U → Y → ℝ} {D : ℝ} :
    IsFeasibleRUNP F P_hat d ε P_Y D ↔ IsDiscreteMarkovKernel P_Y ∧ IsRLDP {P_hat} P_Y ε ∧
      ∀ P ∈ F, expectedDistortion d P P_Y ≤ D := by exact Iff.rfl

/-- Feasibility of `(P_Y, D)` for the robust utility, robust privacy (`RURP`) problem. -/
def IsFeasibleRURP [Fintype S] [Fintype U] [Fintype Y] (F : Set (S × U → ℝ)) (d : U → Y → ℝ)
    (ε : ℝ) (P_Y : S × U → Y → ℝ) (D : ℝ) : Prop :=
  IsDiscreteMarkovKernel P_Y ∧ IsRLDP F P_Y ε ∧ ∀ P ∈ F, expectedDistortion d P P_Y ≤ D

/-- Unfolding formula for `IsFeasibleRURP`. -/
theorem isFeasibleRURP_def [Fintype S] [Fintype U] [Fintype Y] (F : Set (S × U → ℝ))
    (d : U → Y → ℝ) (ε : ℝ) (P_Y : S × U → Y → ℝ) (D : ℝ) :
    IsFeasibleRURP F d ε P_Y D = (IsDiscreteMarkovKernel P_Y ∧ IsRLDP F P_Y ε ∧
      ∀ P ∈ F, expectedDistortion d P P_Y ≤ D) := by rfl

/-- Characterization of `IsFeasibleRURP`. -/
@[simp, grind =]
theorem isFeasibleRURP_iff [Fintype S] [Fintype U] [Fintype Y] {F : Set (S × U → ℝ)}
    {d : U → Y → ℝ} {ε : ℝ} {P_Y : S × U → Y → ℝ} {D : ℝ} :
    IsFeasibleRURP F d ε P_Y D ↔ IsDiscreteMarkovKernel P_Y ∧ IsRLDP F P_Y ε ∧
      ∀ P ∈ F, expectedDistortion d P P_Y ≤ D := by exact Iff.rfl

/-- Every `RURP`-feasible pair `(P_Y, D)` induces an `NURP`-feasible protocol `P_Y`. -/
theorem IsFeasibleRURP.toNURP [Fintype S] [Fintype U] [Fintype Y] {F : Set (S × U → ℝ)}
    {d : U → Y → ℝ} {ε : ℝ} {P_Y : S × U → Y → ℝ} {D : ℝ}
    (h : IsFeasibleRURP F d ε P_Y D) : IsFeasibleNURP F ε P_Y := ⟨h.1, h.2.1⟩

/-- Every `RURP`-feasible pair `(P_Y, D)` is `RUNP`-feasible whenever `P_hat ∈ F`. -/
theorem IsFeasibleRURP.toRUNP [Fintype S] [Fintype U] [Fintype Y] {F : Set (S × U → ℝ)}
    {P_hat : S × U → ℝ} {d : U → Y → ℝ} {ε : ℝ} {P_Y : S × U → Y → ℝ} {D : ℝ}
    (hmem : P_hat ∈ F) (h : IsFeasibleRURP F d ε P_Y D) : IsFeasibleRUNP F P_hat d ε P_Y D :=
  ⟨h.1, h.2.1.mono_set (Set.singleton_subset_iff.mpr hmem), h.2.2⟩

/-- Every `NURP`-feasible protocol `P_Y` is `NUNP`-feasible whenever `P_hat ∈ F`. -/
theorem IsFeasibleNURP.toNUNP [Fintype U] [Fintype Y] {F : Set (S × U → ℝ)} {P_hat : S × U → ℝ}
    {ε : ℝ} {P_Y : S × U → Y → ℝ} (hmem : P_hat ∈ F) (h : IsFeasibleNURP F ε P_Y) :
    IsFeasibleNUNP P_hat ε P_Y := ⟨h.1, h.2.mono_set (Set.singleton_subset_iff.mpr hmem)⟩

/-- Every `RUNP`-feasible pair `(P_Y, D)` induces an `NUNP`-feasible protocol `P_Y`. -/
theorem IsFeasibleRUNP.toNUNP [Fintype S] [Fintype U] [Fintype Y] {F : Set (S × U → ℝ)}
    {P_hat : S × U → ℝ} {d : U → Y → ℝ} {ε : ℝ} {P_Y : S × U → Y → ℝ} {D : ℝ}
    (h : IsFeasibleRUNP F P_hat d ε P_Y D) : IsFeasibleNUNP P_hat ε P_Y := ⟨h.1, h.2.1⟩

/-- Optimal distortion value of the `NUNP` problem. -/
noncomputable def nunpOptVal [Fintype S] [Fintype U] [Fintype Y] (P_hat : S × U → ℝ)
    (d : U → Y → ℝ) (ε : ℝ) : ℝ :=
  sInf {v : ℝ | ∃ P_Y, IsFeasibleNUNP P_hat ε P_Y ∧ v = expectedDistortion d P_hat P_Y}

/-- Unfolding formula for `nunpOptVal`. -/
theorem nunpOptVal_def [Fintype S] [Fintype U] [Fintype Y] (P_hat : S × U → ℝ) (d : U → Y → ℝ)
    (ε : ℝ) : nunpOptVal P_hat d ε = sInf {v : ℝ | ∃ P_Y,
      IsFeasibleNUNP P_hat ε P_Y ∧ v = expectedDistortion d P_hat P_Y} := by rfl

/-- Optimal distortion value of the `NURP` problem. -/
noncomputable def nurpOptVal [Fintype S] [Fintype U] [Fintype Y] (F : Set (S × U → ℝ))
    (P_hat : S × U → ℝ) (d : U → Y → ℝ) (ε : ℝ) : ℝ :=
  sInf {v : ℝ | ∃ P_Y, IsFeasibleNURP F ε P_Y ∧ v = expectedDistortion d P_hat P_Y}

/-- Unfolding formula for `nurpOptVal`. -/
theorem nurpOptVal_def [Fintype S] [Fintype U] [Fintype Y] (F : Set (S × U → ℝ))
    (P_hat : S × U → ℝ) (d : U → Y → ℝ) (ε : ℝ) : nurpOptVal F P_hat d ε =
      sInf {v : ℝ | ∃ P_Y, IsFeasibleNURP F ε P_Y ∧ v = expectedDistortion d P_hat P_Y} := by rfl

/-- Optimal worst-case distortion value of the `RUNP` problem. -/
noncomputable def runpOptVal [Fintype S] [Fintype U] [Fintype Y] (F : Set (S × U → ℝ))
    (P_hat : S × U → ℝ) (d : U → Y → ℝ) (ε : ℝ) : ℝ :=
  sInf {D : ℝ | ∃ P_Y, IsFeasibleRUNP F P_hat d ε P_Y D}

/-- Unfolding formula for `runpOptVal`. -/
theorem runpOptVal_def [Fintype S] [Fintype U] [Fintype Y] (F : Set (S × U → ℝ))
    (P_hat : S × U → ℝ) (d : U → Y → ℝ) (ε : ℝ) :
    runpOptVal F P_hat d ε = sInf {D : ℝ | ∃ P_Y, IsFeasibleRUNP F P_hat d ε P_Y D} := by rfl

/-- Optimal worst-case distortion value of the `RURP` problem. -/
noncomputable def rurpOptVal [Fintype S] [Fintype U] [Fintype Y] (F : Set (S × U → ℝ))
    (d : U → Y → ℝ) (ε : ℝ) : ℝ :=
  sInf {D : ℝ | ∃ P_Y, IsFeasibleRURP F d ε P_Y D}

/-- Unfolding formula for `rurpOptVal`. -/
theorem rurpOptVal_def [Fintype S] [Fintype U] [Fintype Y] (F : Set (S × U → ℝ)) (d : U → Y → ℝ)
    (ε : ℝ) : rurpOptVal F d ε = sInf {D : ℝ | ∃ P_Y, IsFeasibleRURP F d ε P_Y D} := by rfl

/-- Any input-independent nonnegative kernel satisfies `(ε, F)`-RLDP for every `ε ≥ 0`. -/
theorem isRLDP_const_kernel [Fintype U] (F : Set (S × U → ℝ)) {q : Y → ℝ}
    (hq : ∀ y : Y, 0 ≤ q y) {ε : ℝ} (hε : 0 ≤ ε) : IsRLDP F (fun _ ↦ q) ε := by
  intro P _ s₁ s₂ hs₁ hs₂ y
  simp only [inducedOutputKernel_apply, ← Finset.sum_mul, sum_condU_eq_one hs₁.ne',
    sum_condU_eq_one hs₂.ne', one_mul]
  exact le_mul_of_one_le_left (hq y) (Real.one_le_exp hε)

private lemma exists_const_feasibleRURP [Fintype S] [Fintype U] [Fintype Y] [Nonempty Y]
    (F : Set (S × U → ℝ)) (hF : ∀ P ∈ F, IsProbDist P) (d : U → Y → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ (P_Y : S × U → Y → ℝ) (D : ℝ), IsFeasibleRURP F d ε P_Y D := by
  classical
  let y₀ : Y := Classical.arbitrary Y
  let P_Y : S × U → Y → ℝ := fun _ ↦ Pi.single y₀ 1
  have hPY : IsDiscreteMarkovKernel P_Y := fun _ ↦ isProbDist_pi_single y₀
  refine ⟨P_Y, (Fintype.card S : ℝ) * ∑ u : U, ∑ y : Y, |d u y|, hPY,
    isRLDP_const_kernel F (fun y ↦ (isProbDist_pi_single y₀).nonneg y) hε,
    fun P hP ↦ (le_abs_self _).trans (abs_expectedDistortion_le d (hF P hP) hPY)⟩

private lemma bddBelow_expectedDistortion [Fintype S] [Fintype U] [Fintype Y]
    {P_hat : S × U → ℝ} (hP_hat : IsProbDist P_hat) (d : U → Y → ℝ)
    {Q : (S × U → Y → ℝ) → Prop} (hQ : ∀ P_Y, Q P_Y → IsDiscreteMarkovKernel P_Y) :
    BddBelow {v : ℝ | ∃ P_Y : S × U → Y → ℝ, Q P_Y ∧ v = expectedDistortion d P_hat P_Y} :=
  ⟨-((Fintype.card S : ℝ) * ∑ u : U, ∑ y : Y, |d u y|), fun _ ⟨P_Y, hPY, hv⟩ ↦
    hv ▸ (abs_le.mp (abs_expectedDistortion_le d hP_hat (hQ P_Y hPY))).1⟩

/-- Ordering inequality `nunpOptVal ≤ nurpOptVal` when `P_hat ∈ F` and `0 ≤ ε`. -/
theorem nunpOptVal_le_nurpOptVal [Fintype S] [Fintype U] [Fintype Y] [Nonempty Y]
    {F : Set (S × U → ℝ)} {P_hat : S × U → ℝ} (hP_hat : IsProbDist P_hat) (hmem : P_hat ∈ F)
    (d : U → Y → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    nunpOptVal P_hat d ε ≤ nurpOptVal F P_hat d ε := by
  classical
  let y₀ : Y := Classical.arbitrary Y
  let P_Y : S × U → Y → ℝ := fun _ ↦ Pi.single y₀ 1
  have hPY : IsDiscreteMarkovKernel P_Y := fun _ ↦ isProbDist_pi_single y₀
  have hne : {v : ℝ | ∃ P_Y, IsFeasibleNURP F ε P_Y ∧
      v = expectedDistortion d P_hat P_Y}.Nonempty :=
    ⟨expectedDistortion d P_hat P_Y, P_Y, ⟨hPY, isRLDP_const_kernel F
      (fun y ↦ (isProbDist_pi_single y₀).nonneg y) hε⟩, rfl⟩
  rw [nunpOptVal_def, nurpOptVal_def]
  exact csInf_le_csInf (bddBelow_expectedDistortion hP_hat d fun _ h ↦ h.1) hne
    fun _ ⟨P_Y', hf, hv⟩ ↦ ⟨P_Y', hf.toNUNP hmem, hv⟩

/-- Ordering inequality `nunpOptVal ≤ runpOptVal` when `P_hat ∈ F` and `0 ≤ ε`. -/
theorem nunpOptVal_le_runpOptVal [Fintype S] [Fintype U] [Fintype Y] [Nonempty Y]
    {F : Set (S × U → ℝ)} (hF : ∀ P ∈ F, IsProbDist P) {P_hat : S × U → ℝ} (hmem : P_hat ∈ F)
    (d : U → Y → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    nunpOptVal P_hat d ε ≤ runpOptVal F P_hat d ε := by
  obtain ⟨P_Y₀, D₀, hRURP⟩ := exists_const_feasibleRURP F hF d hε
  rw [nunpOptVal_def, runpOptVal_def]
  exact le_csInf ⟨D₀, P_Y₀, hRURP.toRUNP hmem⟩ fun D ⟨P_Y, hfeas⟩ ↦
    (csInf_le (bddBelow_expectedDistortion (hF P_hat hmem) d fun _ h ↦ h.1)
      ⟨P_Y, hfeas.toNUNP, rfl⟩).trans (hfeas.2.2 P_hat hmem)

/-- Ordering inequality `nurpOptVal ≤ rurpOptVal` when `P_hat ∈ F` and `0 ≤ ε`. -/
theorem nurpOptVal_le_rurpOptVal [Fintype S] [Fintype U] [Fintype Y] [Nonempty Y]
    {F : Set (S × U → ℝ)} (hF : ∀ P ∈ F, IsProbDist P) {P_hat : S × U → ℝ} (hmem : P_hat ∈ F)
    (d : U → Y → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    nurpOptVal F P_hat d ε ≤ rurpOptVal F d ε := by
  obtain ⟨P_Y₀, D₀, hRURP⟩ := exists_const_feasibleRURP F hF d hε
  rw [nurpOptVal_def, rurpOptVal_def]
  exact le_csInf ⟨D₀, P_Y₀, hRURP⟩ fun D ⟨P_Y, hfeas⟩ ↦
    (csInf_le (bddBelow_expectedDistortion (hF P_hat hmem) d fun _ h ↦ h.1)
      ⟨P_Y, hfeas.toNURP, rfl⟩).trans (hfeas.2.2 P_hat hmem)

/-- Ordering inequality `runpOptVal ≤ rurpOptVal` when `P_hat ∈ F` and `0 ≤ ε`. -/
theorem runpOptVal_le_rurpOptVal [Fintype S] [Fintype U] [Fintype Y] [Nonempty Y]
    {F : Set (S × U → ℝ)} (hF : ∀ P ∈ F, IsProbDist P) {P_hat : S × U → ℝ} (hmem : P_hat ∈ F)
    (d : U → Y → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    runpOptVal F P_hat d ε ≤ rurpOptVal F d ε := by
  obtain ⟨P_Y₀, D₀, hRURP⟩ := exists_const_feasibleRURP F hF d hε
  have hbdd : BddBelow {D : ℝ | ∃ P_Y, IsFeasibleRUNP F P_hat d ε P_Y D} :=
    ⟨-((Fintype.card S : ℝ) * ∑ u : U, ∑ y : Y, |d u y|), fun _ ⟨_, hf⟩ ↦
      (abs_le.mp (abs_expectedDistortion_le d (hF P_hat hmem) hf.1)).1.trans (hf.2.2 P_hat hmem)⟩
  rw [runpOptVal_def, rurpOptVal_def]
  exact csInf_le_csInf hbdd ⟨D₀, P_Y₀, hRURP⟩ fun D ⟨P_Y, hfeas⟩ ↦ ⟨P_Y, hfeas.toRUNP hmem⟩

end RLDPAndProblems

section Witnesses

/-- Nontriviality witness on `Fin 2 × Fin 2` exhibiting distinct joint distributions in
`chiSqUncertaintySet P_hat (1 / 2)` with strictly positive sensitive marginals. -/
theorem chiSqUncertaintySet_nonempty_nontrivial :
    let P_hat : Fin 2 × Fin 2 → ℝ := fun _ ↦ 1 / 4
    let P : Fin 2 × Fin 2 → ℝ :=
      fun p ↦ if p = (0, 0) then 1 / 8 else if p = (0, 1) then 3 / 8 else 1 / 4
    IsProbDist P_hat ∧ IsProbDist P ∧ P ≠ P_hat ∧ P ∈ chiSqUncertaintySet P_hat (1 / 2) ∧
      (∀ s : Fin 2, 0 < marginalS P_hat s) ∧ (∀ s : Fin 2, 0 < marginalS P s) := by
  let P_hat : Fin 2 × Fin 2 → ℝ := fun _ ↦ 1 / 4
  let P : Fin 2 × Fin 2 → ℝ :=
    fun p ↦ if p = (0, 0) then 1 / 8 else if p = (0, 1) then 3 / 8 else 1 / 4
  have hP_hat : IsProbDist P_hat := isProbDist_iff.mpr ⟨fun _ ↦ by norm_num [P_hat], by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two]; norm_num [P_hat]⟩
  have hP : IsProbDist P := isProbDist_iff.mpr ⟨fun p ↦ by
    rcases p with ⟨s, u⟩; fin_cases s <;> fin_cases u <;> norm_num [P], by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two]; norm_num [P]⟩
  have hne : P ≠ P_hat := fun heq ↦ by
    have h0 := congr_fun heq (0, 0); norm_num [P, P_hat] at h0
  have hmem : P ∈ chiSqUncertaintySet P_hat (1 / 2) := by
    refine ⟨hP, fun p hp0 ↦ ?_, ?_⟩
    · rcases p with ⟨s, u⟩; fin_cases s <;> fin_cases u <;> norm_num [P] at hp0
    · rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two]; norm_num [P, P_hat]
  have hm_hat : ∀ s : Fin 2, 0 < marginalS P_hat s := fun s ↦ by
    fin_cases s <;> simp [marginalS_apply, P_hat]
  have hm_P : ∀ s : Fin 2, 0 < marginalS P s := fun s ↦ by
    fin_cases s <;> simp [marginalS_apply, P]; norm_num
  exact ⟨hP_hat, hP, hne, hmem, hm_hat, hm_P⟩

end Witnesses

end Papers.arxiv_2205_05015
