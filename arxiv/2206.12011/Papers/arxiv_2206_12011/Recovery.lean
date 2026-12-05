module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeynep K, Bobak Nazer, "Detecting
   Correlated Gaussian Databases", arXiv:2206.12011 (v1), https://arxiv.org/abs/2206.12011v1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2206_12011.CycleDeterminant
public import Papers.arxiv_2206_12011.CycleExpectation
public import Papers.arxiv_2206_12011.Model

import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
import PaperLib.Probability.Combinatorics.RandomPermutation.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Data.Finset.Max
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic
import Papers.arxiv_2206_12011.GaussianChaos
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Pi
import TauCeti.Probability.Distributions.Gaussian.QuadraticForm

/-!
# Permutation Recovery Achievability

This module formalizes the maximum-likelihood permutation decoder `mlDecoder` and the Hellinger
cycle affinity achievability bounds (`recovery_achievability_sum`, `recovery_achievability`,
`recovery_achievability_tendsto`, `minimax_recovery_achievability*`) in Lean under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2206_12011.mlDecoder`: canonical measurable maximum-likelihood decoder
  maximizing `likelihoodRatio d n ρ · p` over `Equiv.Perm (Fin n)`.
* `Papers.arxiv_2206_12011.integral_sqrt_cycleLikelihood_null_le` and
  `Papers.arxiv_2206_12011.integral_sqrt_likelihoodRatio_mul_id_null_le`: Hellinger affinity
  upper bounds `(1 - ρ ^ 2) ^ (d * (n - σ.fixedPointCount) / 4)` via circulant precision
  determinants and `hellinger_cycle_affinity_bound`.
* `Papers.arxiv_2206_12011.recovery_achievability_sum`,
  `Papers.arxiv_2206_12011.recovery_achievability`,
  `Papers.arxiv_2206_12011.recovery_achievability_tendsto`,
  `Papers.arxiv_2206_12011.minimax_recovery_achievability_sum`,
  `Papers.arxiv_2206_12011.minimax_recovery_achievability`, and
  `Papers.arxiv_2206_12011.minimax_recovery_achievability_tendsto`: finite geometric sum,
  closed-form quotient, and asymptotic vanishing recovery achievability bounds for `mlDecoder`
  and `minimaxRecoveryError` (`thm:recoveryachievable`).

## Source correspondence

* `2-Problem.tex`: minimax permutation recovery error `P^*_err`.
* `3-Results.tex`:
  - `thm:recoveryachievable`: `mlDecoder`, `recovery_achievability_sum`, `recovery_achievability`,
    `recovery_achievability_tendsto`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2206_12011

open scoped Papers.arxiv_2206_12011

/-! ### 1. Maximum-Likelihood Permutation Decoder -/

section MLDecoder

/-- First index `< m` maximizing `f : ℕ → ℝ` (breaking ties by smallest index). -/
def argmaxNat (f : ℕ → ℝ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    let best := argmaxNat f k
    if f best < f k then k else best

/-- Defining zero case for `argmaxNat`. -/
@[simp] theorem argmaxNat_zero (f : ℕ → ℝ) : argmaxNat f 0 = 0 := (rfl)

/-- Defining successor step for `argmaxNat`. -/
@[simp] theorem argmaxNat_succ (f : ℕ → ℝ) (k : ℕ) :
    argmaxNat f (k + 1) = if f (argmaxNat f k) < f k then k else argmaxNat f k := (rfl)

private lemma argmaxNat_spec (f : ℕ → ℝ) :
    ∀ k : ℕ, 1 ≤ k →
      argmaxNat f k < k ∧
        (∀ j, j < k → f j ≤ f (argmaxNat f k)) ∧
        (∀ j, j < argmaxNat f k → f j < f (argmaxNat f k)) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      rw [argmaxNat_succ, argmaxNat_zero, ite_eq_right (lt_irrefl _)]
      refine ⟨Nat.zero_lt_one, fun j hj => ?_, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
      obtain rfl : j = 0 := by omega
      exact le_rfl
    | succ k =>
      obtain ⟨hlt, hle, hstrict⟩ := ih (by omega)
      rw [argmaxNat_succ]
      split_ifs with hlt_k
      · refine ⟨Nat.lt_succ_self _, fun j hj => ?_, fun j hj => lt_of_le_of_lt (hle j hj) hlt_k⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
        · exact (hle j hj').trans hlt_k.le
        · exact le_rfl
      · refine ⟨Nat.lt_succ_of_lt hlt, fun j hj => ?_, hstrict⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
        · exact hle j hj'
        · exact not_lt.mp hlt_k

/-- Strict-index bound `argmaxNat f m < m` when `1 ≤ m`. -/
theorem argmaxNat_lt {f : ℕ → ℝ} {m : ℕ} (hm : 1 ≤ m) : argmaxNat f m < m :=
  (argmaxNat_spec f m hm).1

private lemma argmaxNat_eq_iff (f : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) {i : ℕ} (hi : i < m) :
    argmaxNat f m = i ↔ (∀ j, j < m → f j ≤ f i) ∧ (∀ j, j < i → f j < f i) := by
  obtain ⟨hidx_lt, hle, hlt⟩ := argmaxNat_spec f m hm
  refine ⟨by rintro rfl; exact ⟨hle, hlt⟩, fun ⟨hle', hlt'⟩ => ?_⟩
  rcases lt_trichotomy (argmaxNat f m) i with h1 | heq | h2
  · exact absurd (hle i hi) (not_le_of_gt (hlt' _ h1))
  · exact heq
  · exact absurd (hle' _ hidx_lt) (not_le_of_gt (hlt i h2))

/-- Canonical maximum-likelihood permutation decoder selecting the first permutation (with respect
to `Fintype.equivFin (Equiv.Perm (Fin n))`) maximizing `likelihoodRatio d n ρ · p`. -/
def mlDecoder (d n : ℕ) (ρ : ℝ) : PermDecoder d n := fun p =>
  let e := Fintype.equivFin (Equiv.Perm (Fin n))
  let m := Fintype.card (Equiv.Perm (Fin n))
  let f : ℕ → ℝ := fun i =>
    if hi : i < m then likelihoodRatio d n ρ (e.symm ⟨i, hi⟩) p else 0
  e.symm ⟨argmaxNat f m, argmaxNat_lt Fintype.card_pos⟩

/-- Defining formula for `mlDecoder`. -/
theorem mlDecoder_def (d n : ℕ) (ρ : ℝ) :
    mlDecoder d n ρ = fun p =>
      let e := Fintype.equivFin (Equiv.Perm (Fin n))
      let m := Fintype.card (Equiv.Perm (Fin n))
      let f : ℕ → ℝ := fun i =>
        if hi : i < m then likelihoodRatio d n ρ (e.symm ⟨i, hi⟩) p else 0
      e.symm ⟨argmaxNat f m, argmaxNat_lt Fintype.card_pos⟩ :=
  (rfl)

/-- Evaluation of `mlDecoder` at a database pair. -/
theorem mlDecoder_apply (d n : ℕ) (ρ : ℝ) (p : DatabasePair d n) :
    mlDecoder d n ρ p =
      let e := Fintype.equivFin (Equiv.Perm (Fin n))
      let m := Fintype.card (Equiv.Perm (Fin n))
      let f : ℕ → ℝ := fun i =>
        if hi : i < m then likelihoodRatio d n ρ (e.symm ⟨i, hi⟩) p else 0
      e.symm ⟨argmaxNat f m, argmaxNat_lt Fintype.card_pos⟩ :=
  (rfl)

/-- Every permutation `σ` has likelihood ratio at most that of `mlDecoder d n ρ p`. -/
theorem likelihoodRatio_le_mlDecoder (d n : ℕ) (ρ : ℝ) (σ : Equiv.Perm (Fin n))
    (p : DatabasePair d n) :
    likelihoodRatio d n ρ σ p ≤ likelihoodRatio d n ρ (mlDecoder d n ρ p) p := by
  rw [mlDecoder_apply]
  let e := Fintype.equivFin (Equiv.Perm (Fin n))
  let m := Fintype.card (Equiv.Perm (Fin n))
  let f : ℕ → ℝ := fun i =>
    if hi : i < m then likelihoodRatio d n ρ (e.symm ⟨i, hi⟩) p else 0
  have h1 := (argmaxNat_spec f m Fintype.card_pos).2.1 (e σ).1 (e σ).2
  have hl : f (e σ).1 = likelihoodRatio d n ρ σ p := by
    change (if hi : (e σ).1 < m then likelihoodRatio d n ρ (e.symm ⟨(e σ).1, hi⟩) p else 0) = _
    rw [dite_eq_left (e σ).2, Fin.eta, Equiv.symm_apply_apply]
  have hr : f (argmaxNat f m) =
      likelihoodRatio d n ρ (e.symm ⟨argmaxNat f m, argmaxNat_lt Fintype.card_pos⟩) p := by
    change (if hi : argmaxNat f m < m then
      likelihoodRatio d n ρ (e.symm ⟨argmaxNat f m, hi⟩) p else 0) = _
    exact dite_eq_left (argmaxNat_lt Fintype.card_pos)
  rwa [hl, hr] at h1

private lemma measurableSet_mlDecoder_eq (d n : ℕ) (ρ : ℝ) (σ : Equiv.Perm (Fin n)) :
    MeasurableSet {p : DatabasePair d n | mlDecoder d n ρ p = σ} := by
  let e := Fintype.equivFin (Equiv.Perm (Fin n))
  let m := Fintype.card (Equiv.Perm (Fin n))
  have hm : 1 ≤ m := Fintype.card_pos
  have heq : {p : DatabasePair d n | mlDecoder d n ρ p = σ} =
      (⋂ j : Fin m,
        {p : DatabasePair d n | likelihoodRatio d n ρ (e.symm j) p ≤
          likelihoodRatio d n ρ σ p}) ∩
      (⋂ j : {j : Fin m // j < e σ},
        {p : DatabasePair d n | likelihoodRatio d n ρ (e.symm j.1) p <
          likelihoodRatio d n ρ σ p}) := by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Subtype.forall]
    rw [mlDecoder_apply, Equiv.symm_apply_eq, Fin.ext_iff]
    let f : ℕ → ℝ := fun i =>
      if hi : i < m then likelihoodRatio d n ρ (e.symm ⟨i, hi⟩) p else 0
    have hf_val : ∀ j : Fin m, f j.1 = likelihoodRatio d n ρ (e.symm j) p := fun j => by
      change (if hi : j.1 < m then likelihoodRatio d n ρ (e.symm ⟨j.1, hi⟩) p else 0) = _
      rw [dite_eq_left j.2, Fin.eta]
    have hf_σ : f (e σ).1 = likelihoodRatio d n ρ σ p := by
      rw [hf_val (e σ), Equiv.symm_apply_apply]
    rw [argmaxNat_eq_iff f hm (e σ).2]
    refine ⟨fun ⟨hle, hlt⟩ => ⟨fun j => ?_, fun j hj => ?_⟩,
      fun ⟨hle, hlt⟩ => ⟨fun j hj => ?_, fun j hj => ?_⟩⟩
    · have := hle j.1 j.2; rwa [hf_val j, hf_σ] at this
    · have := hlt j.1 hj; rwa [hf_val j, hf_σ] at this
    · rw [hf_val ⟨j, hj⟩, hf_σ]; exact hle ⟨j, hj⟩
    · have hj' : j < m := lt_trans hj (e σ).2
      rw [hf_val ⟨j, hj'⟩, hf_σ]; exact hlt ⟨j, hj'⟩ hj
  rw [heq]
  exact MeasurableSet.inter
    (MeasurableSet.iInter fun j => measurableSet_le
      (measurable_likelihoodRatio d n ρ (e.symm j)) (measurable_likelihoodRatio d n ρ σ))
    (MeasurableSet.iInter fun j => measurableSet_lt
      (measurable_likelihoodRatio d n ρ (e.symm j.1)) (measurable_likelihoodRatio d n ρ σ))

/-- Measurability of the maximum-likelihood permutation decoder `mlDecoder`. -/
theorem measurable_mlDecoder (d n : ℕ) (ρ : ℝ) : Measurable (mlDecoder d n ρ) := by
  classical
  intro s _
  have hpre : mlDecoder d n ρ ⁻¹' s =
      ⋃ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ ∈ s),
        {p : DatabasePair d n | mlDecoder d n ρ p = σ} := by ext p; simp
  rw [hpre]
  exact Finset.measurableSet_biUnion _ fun σ _ => measurableSet_mlDecoder_eq d n ρ σ

end MLDecoder

/-! ### 2. Hellinger Cycle Affinity and Recovery Achievability (Theorem 3) -/

section RecoveryAchievability

private lemma sqrt_prod_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    Real.sqrt (∏ i ∈ s, f i) = ∏ i ∈ s, Real.sqrt (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has,
      Real.sqrt_mul (hf a (Finset.mem_insert_self a s)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private def piSplitEquiv' {ι : Type*} [DecidableEq ι] (E : Type*) [MeasurableSpace E]
    (C : Finset ι) : (C → E) × ({i : ι // i ∉ C} → E) ≃ᵐ (ι → E) where
  toFun p i := if hi : i ∈ C then p.1 ⟨i, hi⟩ else p.2 ⟨i, hi⟩
  invFun x := (fun i => x i.1, fun i => x i.1)
  left_inv p := by ext i <;> simp [i.2]
  right_inv x := by ext i; by_cases hi : i ∈ C <;> simp [hi]
  measurable_toFun := measurable_pi_iff.mpr fun i => by
    by_cases hi : i ∈ C
    · convert (measurable_pi_apply (⟨i, hi⟩ : C)).comp measurable_fst using 1
      funext p; exact dite_eq_left hi
    · convert (measurable_pi_apply (⟨i, hi⟩ : {i : ι // i ∉ C})).comp measurable_snd using 1
      funext p; exact dite_eq_right hi
  measurable_invFun := (measurable_pi_iff.mpr fun i => measurable_pi_apply i.1).prodMk
    (measurable_pi_iff.mpr fun i => measurable_pi_apply i.1)

private lemma measurePreserving_piSplitEquiv' {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : Type*) [MeasurableSpace E] (μ : Measure E) [SigmaFinite μ] (C : Finset ι) :
    MeasurePreserving (piSplitEquiv' E C)
      ((Measure.pi fun _ : C => μ).prod (Measure.pi fun _ : {i : ι // i ∉ C} => μ))
      (Measure.pi fun _ : ι => μ) where
  measurable := (piSplitEquiv' E C).measurable
  map_eq := by
    refine (Measure.pi_eq fun s _ => ?_).symm
    rw [(piSplitEquiv' E C).map_apply]
    have hpre : piSplitEquiv' E C ⁻¹' Set.univ.pi s =
        (Set.univ.pi fun i : C => s i.1) ×ˢ (Set.univ.pi fun i : {i : ι // i ∉ C} => s i.1) := by
      ext p; simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
      refine ⟨fun hp => ⟨fun i => by simpa [piSplitEquiv', i.2] using hp i.1,
        fun i => by simpa [piSplitEquiv', i.2] using hp i.1⟩, fun ⟨h1, h2⟩ i => ?_⟩
      change (if hi : i ∈ C then p.1 ⟨i, hi⟩ else p.2 ⟨i, hi⟩) ∈ s i
      split_ifs with hi
      · exact h1 ⟨i, hi⟩
      · exact h2 ⟨i, hi⟩
    rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
    convert Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ C) (fun i => μ (s i))

private lemma integrable_and_integral_prod_disjoint_pi' {ι E : Type*} [Fintype ι]
    [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
    (s : Finset (Finset ι)) (hdisj : (s : Set (Finset ι)).PairwiseDisjoint id)
    (F : Finset ι → (ι → E) → ℝ)
    (hlocal : ∀ C ∈ s, ∃ f : (C → E) → ℝ, ∀ x, F C x = f (fun i => x i.1))
    (hint : ∀ C ∈ s, Integrable (F C) (Measure.pi fun _ : ι => μ)) :
    Integrable (fun x => ∏ C ∈ s, F C x) (Measure.pi fun _ : ι => μ) ∧
      ∫ x, (∏ C ∈ s, F C x) ∂(Measure.pi fun _ : ι => μ) =
        ∏ C ∈ s, ∫ x, F C x ∂(Measure.pi fun _ : ι => μ) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert C s hCs ih =>
    have hlocal_s : ∀ D ∈ s, ∃ f : (D → E) → ℝ, ∀ x, F D x = f (fun i => x i.1) :=
      fun D hD => hlocal D (Finset.mem_insert_of_mem hD)
    obtain ⟨hprod_int, hprod_eq⟩ := ih (hdisj.subset (Finset.subset_insert C s)) hlocal_s
      (fun D hD => hint D (Finset.mem_insert_of_mem hD))
    obtain ⟨fC, hfC⟩ := hlocal C (Finset.mem_insert_self C s)
    have hC_int := hint C (Finset.mem_insert_self C s)
    have hdisj_union : Disjoint C (s.biUnion id) := by
      rw [Finset.disjoint_biUnion_right]
      exact fun D hD => hdisj (Finset.mem_insert_self C s) (Finset.mem_insert_of_mem hD)
        (fun h => hCs (h ▸ hD))
    let gs : ({i : ι // i ∉ C} → E) → ℝ := fun y => ∏ D : s, (hlocal_s D.1 D.2).choose
      (fun i : D.1 => y ⟨i.1, Finset.disjoint_right.mp hdisj_union
        (Finset.mem_biUnion.mpr ⟨D.1, D.2, i.2⟩)⟩)
    let e := piSplitEquiv' E C
    have hmp := measurePreserving_piSplitEquiv' E μ C
    have hfC_eq : ∀ p : (C → E) × ({i : ι // i ∉ C} → E), F C (e p) = fC p.1 := fun p => by
      rw [hfC]; exact congrArg fC (funext fun i => by simp [e, piSplitEquiv', i.2])
    have hgs_eq : ∀ p : (C → E) × ({i : ι // i ∉ C} → E), (∏ D ∈ s, F D (e p)) = gs p.2 :=
      fun p => by
        rw [← Finset.prod_coe_sort s fun D => F D (e p)]
        refine Finset.prod_congr rfl fun D _ => ?_
        rw [(hlocal_s D.1 D.2).choose_spec]
        exact congrArg _ (funext fun i => by
          have hiC : i.1 ∉ C := Finset.disjoint_right.mp hdisj_union
            (Finset.mem_biUnion.mpr ⟨D.1, D.2, i.2⟩)
          simp [e, piSplitEquiv', hiC])
    have hsplit : ∀ p, (∏ D ∈ insert C s, F D (e p)) = fC p.1 * gs p.2 := fun p => by
      rw [Finset.prod_insert hCs, hfC_eq p, hgs_eq p]
    have hfC_int : Integrable fC (Measure.pi fun _ : C => μ) := by
      refine (Integrable.comp_fst_iff
        (IsProbabilityMeasure.ne_zero (Measure.pi fun _ : {i : ι // i ∉ C} => μ))).mp ?_
      rw [show (fun p : (C → E) × ({i : ι // i ∉ C} → E) => fC p.1) = F C ∘ e from
        funext fun p => (hfC_eq p).symm]
      exact (hmp.integrable_comp_emb e.measurableEmbedding).mpr hC_int
    have hgs_int : Integrable gs (Measure.pi fun _ : {i : ι // i ∉ C} => μ) := by
      refine (Integrable.comp_snd_iff
        (IsProbabilityMeasure.ne_zero (Measure.pi fun _ : C => μ))).mp ?_
      rw [show (fun p : (C → E) × ({i : ι // i ∉ C} → E) => gs p.2) =
        (fun x => ∏ D ∈ s, F D x) ∘ e from funext fun p => (hgs_eq p).symm]
      exact (hmp.integrable_comp_emb e.measurableEmbedding).mpr hprod_int
    refine ⟨?_, ?_⟩
    · rw [show (fun x => ∏ D ∈ insert C s, F D x) = (fun p => fC p.1 * gs p.2) ∘ e.symm from
        funext fun x => by simpa [e.apply_symm_apply] using hsplit (e.symm x)]
      exact (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr (hfC_int.mul_prod hgs_int)
    have hintC : ∫ x, F C x ∂(Measure.pi fun _ : ι => μ) =
        ∫ y, fC y ∂(Measure.pi fun _ : C => μ) := by
      rw [← hmp.integral_comp' (F C),
        show (fun p => F C (e p)) = fun p => fC p.1 * (1 : ℝ) from funext fun p => by
          rw [hfC_eq p, mul_one],
        integral_prod_mul (f := fC) (g := fun _ : {i : ι // i ∉ C} → E => (1 : ℝ))]
      simp
    have hints : ∫ x, (∏ D ∈ s, F D x) ∂(Measure.pi fun _ : ι => μ) =
        ∫ y, gs y ∂(Measure.pi fun _ : {i : ι // i ∉ C} => μ) := by
      rw [← hmp.integral_comp' (fun x => ∏ D ∈ s, F D x),
        show (fun p => ∏ D ∈ s, F D (e p)) = fun p => (1 : ℝ) * gs p.2 from funext fun p => by
          rw [hgs_eq p, one_mul],
        integral_prod_mul (f := fun _ : C → E => (1 : ℝ)) (g := gs)]
      simp
    rw [← hmp.integral_comp' (fun x => ∏ D ∈ insert C s, F D x),
      show (fun p => ∏ D ∈ insert C s, F D (e p)) = fun p => fC p.1 * gs p.2 from funext hsplit,
      integral_prod_mul (f := fC) (g := gs), ← hintC, ← hints, hprod_eq, Finset.prod_insert hCs]

private def pairDatabaseEquiv' (d n : ℕ) :
    (Fin n → FeatureVec d × FeatureVec d) ≃ᵐ DatabasePair d n :=
  MeasurableEquiv.arrowProdEquivProdArrow (FeatureVec d) (FeatureVec d) (Fin n)

private lemma measurePreserving_pairDatabaseEquiv' (d n : ℕ) :
    MeasurePreserving (pairDatabaseEquiv' d n)
      (Measure.pi fun _ : Fin n => (stdGaussianRow d).prod (stdGaussianRow d))
      (nullMeasure d n) := by
  rw [nullMeasure_def, stdDatabaseMeasure_def]
  exact measurePreserving_arrowProdEquivProdArrow (FeatureVec d) (FeatureVec d) (Fin n)
    (fun _ => stdGaussianRow d) (fun _ => stdGaussianRow d)

private lemma integrable_and_integral_prod_disjoint_sqrt_null (d n : ℕ) (ρ : ℝ)
    (σ : Equiv.Perm (Fin n)) (s : Finset (Finset (Fin n)))
    (hdisj : (s : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hinv : ∀ C ∈ s, ∀ i ∈ C, σ i ∈ C)
    (hint : ∀ C ∈ s,
      Integrable (fun p => Real.sqrt (cycleLikelihoodProd ρ σ C p)) (nullMeasure d n)) :
    Integrable (fun p => ∏ C ∈ s, Real.sqrt (cycleLikelihoodProd ρ σ C p)) (nullMeasure d n) ∧
      ∫ p, (∏ C ∈ s, Real.sqrt (cycleLikelihoodProd ρ σ C p)) ∂(nullMeasure d n) =
        ∏ C ∈ s, ∫ p, Real.sqrt (cycleLikelihoodProd ρ σ C p) ∂(nullMeasure d n) := by
  let μpair : Measure (FeatureVec d × FeatureVec d) := (stdGaussianRow d).prod (stdGaussianRow d)
  let F : Finset (Fin n) → (Fin n → FeatureVec d × FeatureVec d) → ℝ :=
    fun C z => Real.sqrt (cycleLikelihoodProd ρ σ C (pairDatabaseEquiv' d n z))
  have hlocal : ∀ C ∈ s, ∃ f : (C → FeatureVec d × FeatureVec d) → ℝ,
      ∀ z, F C z = f (fun i => z i.1) := fun C hC =>
    ⟨fun w => Real.sqrt (∏ i : C, pairLikelihoodRatio ρ (w i).1 (w ⟨σ i.1, hinv C hC i.1 i.2⟩).2 *
        pairLikelihoodRatio ρ (w i).1 (w i).2), fun z => by
      simp only [F, cycleLikelihoodProd_apply, rowPairRatio_apply, pairDatabaseEquiv',
        MeasurableEquiv.arrowProdEquivProdArrow, MeasurableEquiv.coe_mk,
        Equiv.arrowProdEquivProdArrow_apply]
      congr 1
      exact (Finset.prod_coe_sort C fun i =>
        pairLikelihoodRatio ρ (z i).1 (z (σ i)).2 * pairLikelihoodRatio ρ (z i).1 (z i).2).symm⟩
  have hmp := measurePreserving_pairDatabaseEquiv' d n
  obtain ⟨hpi_int, hpi_eq⟩ := integrable_and_integral_prod_disjoint_pi' μpair s hdisj F hlocal
    (fun C hC => (hmp.integrable_comp_emb (pairDatabaseEquiv' d n).measurableEmbedding
      (g := fun p => Real.sqrt (cycleLikelihoodProd ρ σ C p))).mpr (hint C hC))
  refine ⟨(hmp.integrable_comp_emb (pairDatabaseEquiv' d n).measurableEmbedding
    (g := fun p => ∏ C ∈ s, Real.sqrt (cycleLikelihoodProd ρ σ C p))).mp hpi_int, ?_⟩
  rw [← hmp.integral_comp' (fun p => ∏ C ∈ s, Real.sqrt (cycleLikelihoodProd ρ σ C p))]
  change ∫ z, (∏ C ∈ s, F C z) ∂(Measure.pi fun _ : Fin n => μpair) = _
  rw [hpi_eq]
  exact Finset.prod_congr rfl fun C _ =>
    hmp.integral_comp' (fun p => Real.sqrt (cycleLikelihoodProd ρ σ C p))

private lemma gaussianPDFReal_mul_exp_quad' {a : ℝ} (ha : 0 ≤ a) (b u : ℝ) :
    gaussianPDFReal 0 1 u • Real.exp (-a * u ^ 2 + b * u) =
      ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (b ^ 2 / (2 * (1 + 2 * a)))) *
        Real.exp (-((1 + 2 * a) / 2) * (u - b / (1 + 2 * a)) ^ 2) := by
  have h1a : 1 + 2 * a ≠ 0 := by linarith
  rw [smul_eq_mul, TauCeti.Probability.gaussianPDFReal_zero_one,
    mul_assoc (Real.sqrt (2 * Real.pi))⁻¹, ← Real.exp_add,
    mul_assoc (Real.sqrt (2 * Real.pi))⁻¹, ← Real.exp_add]
  congr 2; field_simp; ring

private lemma integrable_exp_neg_mul_sq_add_gaussianReal' {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    Integrable (fun u : ℝ => Real.exp (-a * u ^ 2 + b * u)) (gaussianReal 0 1) := by
  rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero]
  simp_rw [gaussianPDFReal_mul_exp_quad' ha b]
  exact ((integrable_exp_neg_mul_sq (by linarith : 0 < (1 + 2 * a) / 2)).comp_sub_right
    (b / (1 + 2 * a))).const_mul _

private lemma integral_exp_neg_mul_sq_add_gaussianReal' {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    ∫ u : ℝ, Real.exp (-a * u ^ 2 + b * u) ∂(gaussianReal 0 1) =
      (1 + 2 * a) ^ (-1 / 2 : ℝ) * Real.exp (b ^ 2 / (2 * (1 + 2 * a))) := by
  have h1a_pos : 0 < 1 + 2 * a := by linarith
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [gaussianPDFReal_mul_exp_quad' ha b]
  rw [integral_const_mul,
    show (fun u : ℝ => Real.exp (-((1 + 2 * a) / 2) * (u - b / (1 + 2 * a)) ^ 2)) =
      fun u : ℝ => Real.exp (-((1 + 2 * a) / 2) * (u + -(b / (1 + 2 * a))) ^ 2) by
      ext u; ring_nf,
    integral_add_right_eq_self (fun u : ℝ => Real.exp (-((1 + 2 * a) / 2) * u ^ 2)) _,
    integral_gaussian ((1 + 2 * a) / 2)]
  have hdiv : Real.pi / ((1 + 2 * a) / 2) = (2 * Real.pi) / (1 + 2 * a) := by field_simp
  have hsqrt_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hfactor : (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (Real.pi / ((1 + 2 * a) / 2)) =
      (1 + 2 * a) ^ (-1 / 2 : ℝ) := by
    rw [hdiv, Real.sqrt_div (by positivity), show (-1 / 2 : ℝ) = -(1 / 2) from by norm_num,
      Real.rpow_neg h1a_pos.le, ← Real.sqrt_eq_rpow]; field_simp
  rw [mul_right_comm, hfactor]

private def sqrtCycleRow (ρ : ℝ) (m : ℕ) [NeZero m] : Fin m → ℝ := fun k =>
  (if k = 0 then 1 else 0) - (ρ ^ 2 / (4 * (1 - ρ ^ 2))) *
    (-2 * (if k = 0 then 1 else 0) + (if k = 1 then 1 else 0) + (if k = -1 then 1 else 0))

private def sqrtCycleDriftMatrix (ρ : ℝ) (m : ℕ) [NeZero m] : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => (ρ ^ 2 / (4 * (1 - ρ ^ 2))) *
    (-2 * (if i = j then 1 else 0) + (if j = i + 1 then 1 else 0) + (if i = j + 1 then 1 else 0))

private lemma isHermitian_sqrtCycleDriftMatrix (ρ : ℝ) (m : ℕ) [NeZero m] :
    (sqrtCycleDriftMatrix ρ m).IsHermitian := by
  ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, sqrtCycleDriftMatrix,
    eq_comm (a := j) (b := i)]; ring

private lemma quadForm_sqrtCycleDriftMatrix (ρ : ℝ) (m : ℕ) [NeZero m] (y : Fin m → ℝ) :
    (1 / 2 : ℝ) * (y ⬝ᵥ (sqrtCycleDriftMatrix ρ m).mulVec y) =
      -(ρ ^ 2 / (4 * (1 - ρ ^ 2))) * (∑ i : Fin m, y i ^ 2) +
        (ρ ^ 2 / (4 * (1 - ρ ^ 2))) * (∑ i : Fin m, y i * y (i + 1)) := by
  have hmat : sqrtCycleDriftMatrix ρ m = Matrix.of (fun i j : Fin m =>
      (-2 * (ρ ^ 2 / (4 * (1 - ρ ^ 2)))) * (if i = j then 1 else 0) +
        (ρ ^ 2 / (4 * (1 - ρ ^ 2))) *
          ((if j = i + 1 then 1 else 0) + (if i = j + 1 then 1 else 0))) := by
    ext i j; simp only [sqrtCycleDriftMatrix, Matrix.of_apply]; ring
  rw [hmat, dotProduct_mulVec_tridiagonal]; ring

private lemma posDef_one_sub_sqrtCycleDriftMatrix {ρ : ℝ} (hρ : |ρ| < 1) {m : ℕ} [NeZero m] :
    (1 - sqrtCycleDriftMatrix ρ m).PosDef := by
  have h1m2 : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.1 hρ]
  have hHerm : (1 - sqrtCycleDriftMatrix ρ m).IsHermitian := by
    ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.sub_apply,
      Matrix.one_apply, sqrtCycleDriftMatrix, eq_comm (a := j) (b := i)]; ring
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hHerm, fun y hy => ?_⟩
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
  have h1 : y ⬝ᵥ y = ∑ i : Fin m, y i ^ 2 := Finset.sum_congr rfl fun i _ => by ring
  have hshift : ∑ i : Fin m, y (i + 1) ^ 2 = ∑ i : Fin m, y i ^ 2 :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin m)) (fun i => y i ^ 2)
  have hdiff : ∑ i : Fin m, (y i - y (i + 1)) ^ 2 =
      2 * (∑ i : Fin m, y i ^ 2) - 2 * (∑ i : Fin m, y i * y (i + 1)) := by
    have hexp : ∀ i : Fin m, (y i - y (i + 1)) ^ 2 =
        y i ^ 2 + y (i + 1) ^ 2 - 2 * (y i * y (i + 1)) := fun i => by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hshift]; ring
  have hquad : y ⬝ᵥ y - y ⬝ᵥ (sqrtCycleDriftMatrix ρ m).mulVec y =
      (∑ i : Fin m, y i ^ 2) +
        (ρ ^ 2 / (4 * (1 - ρ ^ 2))) * (∑ i : Fin m, (y i - y (i + 1)) ^ 2) := by
    have h2 := quadForm_sqrtCycleDriftMatrix ρ m y; rw [h1, hdiff]; linarith
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  have hsum_pos : 0 < ∑ i : Fin m, y i ^ 2 :=
    Finset.sum_pos' (fun j _ => sq_nonneg (y j)) ⟨i, Finset.mem_univ i, sq_pos_iff.mpr hi⟩
  have hdiff_nn : 0 ≤ (ρ ^ 2 / (4 * (1 - ρ ^ 2))) * (∑ i : Fin m, (y i - y (i + 1)) ^ 2) :=
    mul_nonneg (div_nonneg (sq_nonneg ρ) (by positivity)) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  linarith

private lemma det_one_sub_sqrtCycleDriftMatrix_eq {ρ : ℝ} (hρ : |ρ| < 1) {m : ℕ}
    [NeZero m] (hm : 2 ≤ m) :
    let u := Real.sqrt (1 - ρ ^ 2)
    let a := (1 - u) / (1 + u)
    (1 - sqrtCycleDriftMatrix ρ m).det =
      ((1 + u) ^ (2 * m) / (4 ^ m * (1 - ρ ^ 2) ^ m)) * (1 - a ^ m) ^ 2 := by
  intro u a
  have hm0 : m ≠ 0 := by omega
  have h1m2 : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.1 hρ]
  have hu_pos : 0 < u := Real.sqrt_pos.mpr h1m2
  have hu_sq : u ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt h1m2.le
  let ε : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)
  have hε : IsPrimitiveRoot ε m := Complex.isPrimitiveRoot_exp m hm0
  have hcirc : 1 - sqrtCycleDriftMatrix ρ m = Matrix.rowCirculant (sqrtCycleRow ρ m) := by
    ext i j; simp only [Matrix.sub_apply, Matrix.one_apply, sqrtCycleDriftMatrix,
      Matrix.rowCirculant_apply, sqrtCycleRow]
    have h0 : (j - i = 0) ↔ (i = j) := sub_eq_zero.trans eq_comm
    have h1 : (j - i = 1) ↔ (j = i + 1) := by rw [sub_eq_iff_eq_add, add_comm]
    have h2 : (j - i = -1) ↔ (i = j + 1) := by
      rw [sub_eq_iff_eq_add, eq_neg_add_iff_add_eq, add_comm 1 j, eq_comm]
    simp only [h0, h1, h2]
  have heig : ∀ k : Fin m,
      Polynomial.aeval (ε ^ (k : ℕ)) (Matrix.circulantPoly (sqrtCycleRow ρ m)) =
        (((1 + u) ^ 2 / (4 * (1 - ρ ^ 2)) *
          (1 + a ^ 2 - 2 * a * Real.cos (2 * Real.pi * (k : ℝ) / m)) : ℝ) : ℂ) := by
    intro k; rw [Matrix.aeval_circulantPoly]
    set z : ℂ := ε ^ (k : ℕ)
    have hzm : z ^ m = 1 := by
      dsimp [z]; rw [← pow_mul, mul_comm (k : ℕ) m, pow_mul, hε.pow_eq_one, one_pow]
    have hsum_ite : ∀ c : Fin m,
        (∑ j : Fin m, (if j = c then (1 : ℂ) else 0) * z ^ (j : ℕ)) = z ^ (c : ℕ) := fun c => by
      rw [Finset.sum_eq_single c] <;> simp_all
    have hexpand : (∑ j : Fin m, (algebraMap ℝ ℂ (sqrtCycleRow ρ m j)) * z ^ (j : ℕ)) =
        1 - ((ρ ^ 2 / (4 * (1 - ρ ^ 2)) : ℝ) : ℂ) *
          (-2 + z ^ ((1 : Fin m) : ℕ) + z ^ (((-1 : Fin m) : ℕ))) := by
      have hterm : ∀ j : Fin m, (algebraMap ℝ ℂ (sqrtCycleRow ρ m j)) * z ^ (j : ℕ) =
          (if j = 0 then (1 : ℂ) else 0) * z ^ (j : ℕ) -
            ((ρ ^ 2 / (4 * (1 - ρ ^ 2)) : ℝ) : ℂ) *
              (-2 * ((if j = 0 then (1 : ℂ) else 0) * z ^ (j : ℕ)) +
                (if j = 1 then (1 : ℂ) else 0) * z ^ (j : ℕ) +
                (if j = -1 then (1 : ℂ) else 0) * z ^ (j : ℕ)) := fun j => by
        dsimp [sqrtCycleRow]
        split_ifs <;> push_cast <;> ring
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_ite]
      simp
    have hz1 : z ^ ((1 : Fin m) : ℕ) = z := by simp [Nat.mod_eq_of_lt (by omega : 1 < m)]
    have hzm1 : z ^ (((-1 : Fin m) : ℕ)) = z⁻¹ := by
      refine (inv_eq_of_mul_eq_one_left ?_).symm
      have hval : ((-1 : Fin m) : ℕ) + 1 = m := by
        rw [Fin.val_neg]; split_ifs with h
        · exact absurd (Fin.ext_iff.mp h) (by simp [Nat.mod_eq_of_lt (by omega : 1 < m)])
        · simp [Nat.mod_eq_of_lt (by omega : 1 < m)]; omega
      rw [← pow_succ, hval, hzm]
    have hzk : z = Complex.exp (((2 * Real.pi * (k : ℝ) / m : ℝ) : ℂ) * Complex.I) := by
      dsimp [z, ε]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hz_inv : z + z⁻¹ = 2 * (Real.cos (2 * Real.pi * (k : ℝ) / m) : ℂ) := by
      rw [hzk, ← Complex.exp_neg, Complex.ofReal_cos, Complex.cos, ← neg_mul]; ring
    rw [hexpand, hz1, hzm1, add_assoc, hz_inv]
    have h1m2_ne : 1 - ρ ^ 2 ≠ 0 := h1m2.ne'
    have h1pu_ne : 1 + u ≠ 0 := by positivity
    exact_mod_cast (by
      dsimp [a]; field_simp; rw [show ρ ^ 2 = 1 - u ^ 2 from by linarith [hu_sq]]; ring :
      1 - (ρ ^ 2 / (4 * (1 - ρ ^ 2))) * (-2 + 2 * Real.cos (2 * Real.pi * (k : ℝ) / m)) =
        (1 + u) ^ 2 / (4 * (1 - ρ ^ 2)) *
          (1 + a ^ 2 - 2 * a * Real.cos (2 * Real.pi * (k : ℝ) / m)))
  have hdet_c : ((1 - sqrtCycleDriftMatrix ρ m).det : ℂ) =
      ((((1 + u) ^ (2 * m) / (4 ^ m * (1 - ρ ^ 2) ^ m)) * (1 - a ^ m) ^ 2 : ℝ) : ℂ) := by
    rw [hcirc]
    have halg := Matrix.algebraMap_det_rowCirculant_eq_prod_aeval (K := ℝ) (L := ℂ) hε
      (sqrtCycleRow ρ m)
    change ((Matrix.rowCirculant (sqrtCycleRow ρ m)).det : ℂ) = _ at halg
    rw [halg]; simp_rw [heig]
    have hprod_r : (∏ k : Fin m, ((1 + u) ^ 2 / (4 * (1 - ρ ^ 2)) *
        (1 + a ^ 2 - 2 * a * Real.cos (2 * Real.pi * (k : ℝ) / m)))) =
        ((1 + u) ^ (2 * m) / (4 ^ m * (1 - ρ ^ 2) ^ m)) * (1 - a ^ m) ^ 2 := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        prod_one_add_sq_sub_two_mul_cos_eq (by omega : 1 ≤ m) a, div_pow, ← pow_mul, mul_pow]
    rw [← Complex.ofReal_prod, hprod_r]
  exact Complex.ofReal_injective hdet_c

private def sqrtCycleProd1D (ρ : ℝ) (m : ℕ) [NeZero m] (x y : Fin m → ℝ) : ℝ :=
  (1 - ρ ^ 2) ^ (-(m : ℝ) / 2) * Real.exp (-((∑ j : Fin m,
    (ρ ^ 2 * x j ^ 2 + ρ ^ 2 * y j ^ 2 - ρ * x j * (y j + y (j + 1)))) / (2 * (1 - ρ ^ 2))))

private lemma integrable_and_integral_sqrtCycleProd1D_le {ρ : ℝ} (hρ : |ρ| < 1) {m : ℕ}
    [NeZero m] (hm : 2 ≤ m) :
    Integrable (fun p : (Fin m → ℝ) × (Fin m → ℝ) => sqrtCycleProd1D ρ m p.1 p.2)
      ((Measure.pi fun _ : Fin m => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin m => gaussianReal 0 1)) ∧
      ∫ p : (Fin m → ℝ) × (Fin m → ℝ), sqrtCycleProd1D ρ m p.1 p.2
          ∂((Measure.pi fun _ : Fin m => gaussianReal 0 1).prod
            (Measure.pi fun _ : Fin m => gaussianReal 0 1)) ≤
        (1 - ρ ^ 2) ^ ((m : ℝ) / 4) := by
  let γm : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m => gaussianReal 0 1
  have h1m2 : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.1 hρ]
  have ha_nn : 0 ≤ ρ ^ 2 / (2 * (1 - ρ ^ 2)) := div_nonneg (sq_nonneg ρ) (by positivity)
  have hsplit_x : ∀ x y : Fin m → ℝ, sqrtCycleProd1D ρ m x y =
      ((1 - ρ ^ 2) ^ (-(m : ℝ) / 2) *
        Real.exp (-(ρ ^ 2 / (2 * (1 - ρ ^ 2))) * ∑ j : Fin m, y j ^ 2)) *
        ∏ j : Fin m, Real.exp (-(ρ ^ 2 / (2 * (1 - ρ ^ 2))) * x j ^ 2 +
          (ρ / (2 * (1 - ρ ^ 2))) * (y j + y (j + 1)) * x j) := fun x y => by
    dsimp [sqrtCycleProd1D]; rw [← Real.exp_sum, mul_assoc, ← Real.exp_add]; congr 2
    rw [← neg_div, ← Finset.sum_neg_distrib, Finset.sum_div, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hint_x : ∀ y : Fin m → ℝ, Integrable (fun x : Fin m → ℝ => sqrtCycleProd1D ρ m x y) γm :=
    fun y => by simp_rw [hsplit_x _ y]; exact (Integrable.fintype_prod fun j =>
      integrable_exp_neg_mul_sq_add_gaussianReal' ha_nn _).const_mul _
  have hintegral_x : ∀ y : Fin m → ℝ, (∫ x : Fin m → ℝ, sqrtCycleProd1D ρ m x y ∂γm) =
      Real.exp ((1 / 2 : ℝ) * (y ⬝ᵥ (sqrtCycleDriftMatrix ρ m).mulVec y)) := fun y => by
    simp_rw [hsplit_x _ y]
    rw [integral_const_mul, integral_fintype_prod_eq_prod (fun j (u : ℝ) =>
      Real.exp (-(ρ ^ 2 / (2 * (1 - ρ ^ 2))) * u ^ 2 +
        (ρ / (2 * (1 - ρ ^ 2))) * (y j + y (j + 1)) * u))]
    simp_rw [integral_exp_neg_mul_sq_add_gaussianReal' ha_nn]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum]
    have h1m2_ne : 1 - ρ ^ 2 ≠ 0 := h1m2.ne'
    have hconst : (1 - ρ ^ 2) ^ (-(m : ℝ) / 2) *
        ((1 + 2 * (ρ ^ 2 / (2 * (1 - ρ ^ 2)))) ^ (-1 / 2 : ℝ)) ^ m = 1 := by
      have h1a : 1 + 2 * (ρ ^ 2 / (2 * (1 - ρ ^ 2))) = (1 - ρ ^ 2)⁻¹ := by field_simp; ring
      rw [h1a, Real.inv_rpow h1m2.le, ← Real.rpow_neg h1m2.le,
        show -(-1 / 2 : ℝ) = (1 / 2 : ℝ) from by ring, ← Real.rpow_natCast _ m,
        ← Real.rpow_mul h1m2.le, ← Real.rpow_add h1m2,
        show -(m : ℝ) / 2 + 1 / 2 * (m : ℝ) = 0 from by ring, Real.rpow_zero]
    have hexp : -(ρ ^ 2 / (2 * (1 - ρ ^ 2))) * ∑ j : Fin m, y j ^ 2 +
        ∑ j : Fin m, ((ρ / (2 * (1 - ρ ^ 2))) * (y j + y (j + 1))) ^ 2 /
          (2 * (1 + 2 * (ρ ^ 2 / (2 * (1 - ρ ^ 2))))) =
        (1 / 2 : ℝ) * (y ⬝ᵥ (sqrtCycleDriftMatrix ρ m).mulVec y) := by
      have hshift : ∑ j : Fin m, y (j + 1) ^ 2 = ∑ j : Fin m, y j ^ 2 :=
        Equiv.sum_comp (Equiv.addRight (1 : Fin m)) (fun j => y j ^ 2)
      have hpt2 : ∀ j : Fin m, ((ρ / (2 * (1 - ρ ^ 2))) * (y j + y (j + 1))) ^ 2 /
          (2 * (1 + 2 * (ρ ^ 2 / (2 * (1 - ρ ^ 2))))) =
          (ρ ^ 2 / (8 * (1 - ρ ^ 2))) * y j ^ 2 + (ρ ^ 2 / (8 * (1 - ρ ^ 2))) * y (j + 1) ^ 2 +
            (ρ ^ 2 / (4 * (1 - ρ ^ 2))) * (y j * y (j + 1)) := fun j => by field_simp; ring
      simp_rw [hpt2, Finset.sum_add_distrib, ← Finset.mul_sum, hshift]
      rw [quadForm_sqrtCycleDriftMatrix ρ m y]; field_simp; ring
    rw [mul_mul_mul_comm, hconst, one_mul, ← Real.exp_add, hexp]
  let R : Matrix (Fin m) (Fin m) ℝ := sqrtCycleDriftMatrix ρ m
  have hR : R.IsHermitian := isHermitian_sqrtCycleDriftMatrix ρ m
  have hpos : (1 - R).PosDef := posDef_one_sub_sqrtCycleDriftMatrix hρ
  have hinner_eq : ∀ y : Fin m → ℝ,
      ⟪WithLp.toLp (2 : ℝ≥0∞) y, R.toEuclideanLin (WithLp.toLp (2 : ℝ≥0∞) y)⟫ =
        y ⬝ᵥ R.mulVec y := fun y => by
    simp [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      dotProduct_comm]
  have hmap_std : γm.map (WithLp.toLp (2 : ℝ≥0∞) : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) =
      stdGaussian (EuclideanSpace ℝ (Fin m)) := map_pi_eq_stdGaussian
  have hy_int : Integrable (fun y : Fin m → ℝ =>
      Real.exp ((1 / 2 : ℝ) * (y ⬝ᵥ R.mulVec y))) γm := by
    have h1 := integrable_exp_half_inner_add_inner_stdGaussian hR hpos 0
    rw [← hmap_std, integrable_map_measure (by fun_prop) (by fun_prop)] at h1
    simpa [Function.comp_def, hinner_eq] using h1
  have hy_eq : (∫ y : Fin m → ℝ, Real.exp ((1 / 2 : ℝ) * (y ⬝ᵥ R.mulVec y)) ∂γm) =
      (1 - R).det ^ (-(1 / 2 : ℝ)) := by
    have h1 := gaussian_mgf hR hpos 0
    simp only [inner_zero_right, inner_zero_left, add_zero, mul_zero, Real.exp_zero, one_mul] at h1
    rw [← hmap_std, integral_map (by fun_prop) (by fun_prop)] at h1
    refine Eq.trans (integral_congr_ae (.of_forall fun y => ?_)) h1
    dsimp only [Function.comp_apply]; rw [hinner_eq y]
  have hnn : ∀ x y : Fin m → ℝ, 0 ≤ sqrtCycleProd1D ρ m x y := fun x y =>
    mul_nonneg (Real.rpow_nonneg h1m2.le _) (Real.exp_pos _).le
  have hmeas : Measurable (fun p : (Fin m → ℝ) × (Fin m → ℝ) => sqrtCycleProd1D ρ m p.1 p.2) := by
    dsimp [sqrtCycleProd1D]; fun_prop
  have hjoint_int : Integrable (fun p : (Fin m → ℝ) × (Fin m → ℝ) => sqrtCycleProd1D ρ m p.1 p.2)
      (γm.prod γm) := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩; rw [hasFiniteIntegral_iff_eNorm]
    rw [show (fun p : (Fin m → ℝ) × (Fin m → ℝ) => ‖sqrtCycleProd1D ρ m p.1 p.2‖ₑ) =
      fun p => ENNReal.ofReal (sqrtCycleProd1D ρ m p.1 p.2) from
        funext fun p => Real.eNorm_eq_ofReal (hnn p.1 p.2),
      lintegral_prod_symm _ hmeas.ennreal_ofReal.aemeasurable]
    simp_rw [fun y => show (∫⁻ x : Fin m → ℝ, ENNReal.ofReal (sqrtCycleProd1D ρ m x y) ∂γm) =
        ENNReal.ofReal (Real.exp ((1 / 2 : ℝ) * (y ⬝ᵥ R.mulVec y))) from by
      rw [← ofReal_integral_eq_lintegral_ofReal (hint_x y) (.of_forall fun x => hnn x y),
        hintegral_x y]]
    rw [← ofReal_integral_eq_lintegral_ofReal hy_int (.of_forall fun y => by positivity)]
    exact ENNReal.ofReal_lt_top
  refine ⟨hjoint_int, ?_⟩
  rw [integral_prod_symm _ hjoint_int]; simp_rw [hintegral_x]
  rw [hy_eq, det_one_sub_sqrtCycleDriftMatrix_eq hρ hm]
  have hbound := hellinger_cycle_affinity_bound hρ hm
  dsimp only at hbound
  refine (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos h1m2 _) hbound
    (by norm_num)).trans_eq ?_
  rw [← Real.rpow_mul h1m2.le]; congr 1; ring

private def piCommMeasurableEquiv' (α β E : Type*) [MeasurableSpace E] :
    (α → β → E) ≃ᵐ (β → α → E) where
  toEquiv := Equiv.piComm (fun _ _ => E)
  measurable_toFun := measurable_pi_iff.mpr fun b =>
    measurable_pi_iff.mpr fun a => (measurable_pi_apply b).comp (measurable_pi_apply a)
  measurable_invFun := measurable_pi_iff.mpr fun a =>
    measurable_pi_iff.mpr fun b => (measurable_pi_apply a).comp (measurable_pi_apply b)

private lemma measurePreserving_piComm' (α β E : Type*) [Fintype α] [Fintype β]
    [MeasurableSpace E] (μ : Measure E) [SigmaFinite μ] :
    MeasurePreserving (piCommMeasurableEquiv' α β E)
      (Measure.pi fun _ : α => Measure.pi fun _ : β => μ)
      (Measure.pi fun _ : β => Measure.pi fun _ : α => μ) where
  measurable := (piCommMeasurableEquiv' α β E).measurable
  map_eq := by
    refine (Measure.pi_eq_generateFrom (fun _ => generateFrom_pi) (fun _ => isPiSystem_pi)
      (fun _ => Measure.FiniteSpanningSetsIn.pi fun _ => μ.toFiniteSpanningSetsIn)
      fun s hs => ?_).symm
    have hmem : ∀ b : β, ∃ t : α → Set E, (∀ a, MeasurableSet (t a)) ∧ Set.univ.pi t = s b :=
      fun b => ⟨(hs b).choose, fun a => (hs b).choose_spec.1 a (Set.mem_univ a),
        (hs b).choose_spec.2⟩
    choose t _ ht_eq using hmem
    rw [(piCommMeasurableEquiv' α β E).map_apply]
    have hpre : piCommMeasurableEquiv' α β E ⁻¹' Set.univ.pi s =
        Set.univ.pi fun a => Set.univ.pi fun b => t b a := by
      ext f; simp only [Set.mem_preimage, Set.mem_univ_pi, ← ht_eq, piCommMeasurableEquiv',
        MeasurableEquiv.coe_mk, Equiv.piComm_apply]; exact forall_comm
    rw [hpre, Measure.pi_pi]; simp_rw [Measure.pi_pi]; rw [Finset.prod_comm]
    exact Finset.prod_congr rfl fun b _ => by rw [← ht_eq b, Measure.pi_pi]

private lemma measurePreserving_pi_comp_injective' {ι ι' E : Type*} [Fintype ι] [Fintype ι']
    [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
    (f : ι' → ι) (hf : Function.Injective f) :
    MeasurePreserving (fun (x : ι → E) (j : ι') => x (f j))
      (Measure.pi fun _ : ι => μ) (Measure.pi fun _ : ι' => μ) where
  measurable := by fun_prop
  map_eq := by
    classical
    refine (Measure.pi_eq fun s _ => ?_).symm
    rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi ‹_›)]
    let t : ι → Set E := fun i => if h : ∃ j : ι', f j = i then s h.choose else Set.univ
    have hpre : (fun (x : ι → E) (j : ι') => x (f j)) ⁻¹' Set.univ.pi s = Set.univ.pi t := by
      ext x; simp only [Set.mem_preimage, Set.mem_univ_pi, t]
      refine ⟨fun hx i => ?_, fun hx j => ?_⟩
      · split_ifs with h
        · convert hx h.choose using 2; exact h.choose_spec.symm
        · exact Set.mem_univ _
      · have h : ∃ j' : ι', f j' = f j := ⟨j, rfl⟩
        have hxj := hx (f j)
        change x (f j) ∈ (if h' : ∃ j' : ι', f j' = f j then s h'.choose else Set.univ) at hxj
        rw [dite_eq_left h, hf h.choose_spec] at hxj; exact hxj
    rw [hpre, Measure.pi_pi, ← Finset.prod_mul_prod_compl (Finset.univ.image f)]
    have hcompl : (∏ i ∈ (Finset.univ.image f)ᶜ, μ (t i)) = 1 := Finset.prod_eq_one fun i hi => by
      rw [Finset.mem_compl, Finset.mem_image] at hi; push Not at hi
      simp [t, show ¬ ∃ j : ι', f j = i from fun ⟨j, hj⟩ => hi j (Finset.mem_univ j) hj]
    rw [hcompl, mul_one, Finset.prod_image (fun j₁ _ j₂ _ h => hf h)]
    exact Finset.prod_congr rfl fun j _ => by
      have h : ∃ j' : ι', f j' = f j := ⟨j, rfl⟩
      change μ (if h' : ∃ j' : ι', f j' = f j then s h'.choose else Set.univ) = _
      rw [dite_eq_left h, hf h.choose_spec]

private lemma measurePreserving_proj_null' (d n m : ℕ) (f : Fin m → Fin n)
    (hf : Function.Injective f) :
    MeasurePreserving (fun p : DatabasePair d n => (fun j => p.1 (f j), fun j => p.2 (f j)))
      (nullMeasure d n) (nullMeasure d m) := by
  rw [nullMeasure_def, nullMeasure_def, stdDatabaseMeasure_def, stdDatabaseMeasure_def]
  exact (measurePreserving_pi_comp_injective' (stdGaussianRow d) f hf).prod
    (measurePreserving_pi_comp_injective' (stdGaussianRow d) f hf)

private def cycleOrbitEquiv' {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    Fin (σ.cycleLength x) ≃ σ.cycleOrbit x :=
  Equiv.ofBijective
    (fun j => ⟨(σ ^ (j : ℕ)) x, Equiv.Perm.mem_cycleOrbit_iff.mpr ⟨(j : ℕ), rfl⟩⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j hij => by
      dsimp only at hij
      have hval : (σ ^ (i : ℕ)) x = (σ ^ (j : ℕ)) x := congrArg Subtype.val hij
      wlog hle : (i : ℕ) ≤ (j : ℕ) generalizing i j
      · exact (this j i hij.symm hval.symm (le_of_not_ge hle)).symm
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact Fin.ext heq
      · have hdiff : (σ ^ ((j : ℕ) - (i : ℕ))) x = x := (σ ^ (i : ℕ)).injective <| by
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hle, hval]
        have hge := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt)
          ((Equiv.Perm.pow_apply_eq_self_iff_cycleLength_dvd σ x _).mp hdiff)
        omega,
      by rw [Fintype.card_fin, Fintype.card_coe, Equiv.Perm.card_cycleOrbit]⟩)

private lemma sum_cycleOrbit_eq_sum_fin' {d n : ℕ} (ρ : ℝ) (σ : Equiv.Perm (Fin n)) (x : Fin n)
    [NeZero (σ.cycleLength x)] (p : DatabasePair d n) :
    ∑ i ∈ σ.cycleOrbit x, (ρ ^ 2 * vecNormSq (p.1 i) + ρ ^ 2 * vecNormSq (p.2 i) -
      ρ * (vecInner (p.1 i) (p.2 i) + vecInner (p.1 i) (p.2 (σ i)))) =
      ∑ k : Fin d, ∑ j : Fin (σ.cycleLength x),
        (ρ ^ 2 * p.1 (cycleOrbitEquiv' σ x j).1 k ^ 2 +
          ρ ^ 2 * p.2 (cycleOrbitEquiv' σ x j).1 k ^ 2 -
          ρ * p.1 (cycleOrbitEquiv' σ x j).1 k *
            (p.2 (cycleOrbitEquiv' σ x j).1 k + p.2 (cycleOrbitEquiv' σ x (j + 1)).1 k)) := by
  let eC := cycleOrbitEquiv' σ x
  have hnext : ∀ j : Fin (σ.cycleLength x), σ (eC j).1 = (eC (j + 1)).1 := fun j => by
    change σ ((σ ^ (j : ℕ)) x) = (σ ^ ((j + 1 : Fin (σ.cycleLength x)) : ℕ)) x
    rw [val_add_one_fin]
    by_cases hj : (j : ℕ) + 1 < σ.cycleLength x
    · rw [Nat.mod_eq_of_lt hj, pow_succ', Equiv.Perm.mul_apply]
    · have hj_eq : (j : ℕ) + 1 = σ.cycleLength x := by omega
      rw [hj_eq, Nat.mod_self, pow_zero, Equiv.Perm.coe_one, id_eq, ← Equiv.Perm.mul_apply,
        ← pow_succ', hj_eq, Equiv.Perm.pow_cycleLength_apply]
  have h1 :
      ∑ i ∈ σ.cycleOrbit x, (ρ ^ 2 * vecNormSq (p.1 i) + ρ ^ 2 * vecNormSq (p.2 i) -
        ρ * (vecInner (p.1 i) (p.2 i) + vecInner (p.1 i) (p.2 (σ i)))) =
        ∑ j : Fin (σ.cycleLength x),
          (ρ ^ 2 * vecNormSq (p.1 (eC j).1) + ρ ^ 2 * vecNormSq (p.2 (eC j).1) -
            ρ * (vecInner (p.1 (eC j).1) (p.2 (eC j).1) +
              vecInner (p.1 (eC j).1) (p.2 (eC (j + 1)).1))) := by
    rw [← Finset.sum_coe_sort (σ.cycleOrbit x)]
    refine Fintype.sum_equiv eC.symm _ _ fun y => ?_
    have hj : eC (eC.symm y) = y := eC.apply_symm_apply y
    have hy : σ y.1 = (eC (eC.symm y + 1)).1 := by conv_lhs => rw [← hj, hnext]
    rw [hj, hy]
  rw [h1]; simp only [vecNormSq_apply, vecInner_apply]
  have hterm : ∀ j : Fin (σ.cycleLength x),
      ρ ^ 2 * (∑ k : Fin d, p.1 (eC j).1 k ^ 2) + ρ ^ 2 * (∑ k : Fin d, p.2 (eC j).1 k ^ 2) -
        ρ * ((∑ k : Fin d, p.1 (eC j).1 k * p.2 (eC j).1 k) +
          (∑ k : Fin d, p.1 (eC j).1 k * p.2 (eC (j + 1)).1 k)) =
        ∑ k : Fin d, (ρ ^ 2 * p.1 (eC j).1 k ^ 2 + ρ ^ 2 * p.2 (eC j).1 k ^ 2 -
          ρ * p.1 (eC j).1 k * (p.2 (eC j).1 k + p.2 (eC (j + 1)).1 k)) := fun j => by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp_rw [hterm]; exact Finset.sum_comm

private lemma integral_sqrtCycleProdFin_null_le (d m : ℕ) [NeZero m] (hm : 2 ≤ m) {ρ : ℝ}
    (hρ : |ρ| < 1) :
    let sqrtCycleProdFin : DatabasePair d m → ℝ := fun q =>
      ∏ k : Fin d, sqrtCycleProd1D ρ m (fun j => q.1 j k) (fun j => q.2 j k)
    Integrable sqrtCycleProdFin (nullMeasure d m) ∧
      ∫ q, sqrtCycleProdFin q ∂(nullMeasure d m) ≤ (1 - ρ ^ 2) ^ (((d * m : ℕ) : ℝ) / 4) := by
  intro sqrtCycleProdFin
  have h1m2 : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.1 hρ]
  let γm : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m => gaussianReal 0 1
  let eComm := piCommMeasurableEquiv' (Fin m) (Fin d) ℝ
  have hmp_comm : MeasurePreserving eComm (stdDatabaseMeasure d m)
      (Measure.pi fun _ : Fin d => γm) := by
    rw [stdDatabaseMeasure_def]; simp_rw [stdGaussianRow_eq]
    exact measurePreserving_piComm' (Fin m) (Fin d) ℝ (gaussianReal 0 1)
  let ePair := (MeasurableEquiv.arrowProdEquivProdArrow (Fin m → ℝ) (Fin m → ℝ) (Fin d)).symm
  have hmp_pair : MeasurePreserving ePair
      ((Measure.pi fun _ : Fin d => γm).prod (Measure.pi fun _ : Fin d => γm))
      (Measure.pi fun _ : Fin d => γm.prod γm) :=
    (measurePreserving_arrowProdEquivProdArrow (Fin m → ℝ) (Fin m → ℝ) (Fin d)
      (fun _ => γm) (fun _ => γm)).symm
  let eFull := (eComm.prodCongr eComm).trans ePair
  have hmp_full : MeasurePreserving eFull (nullMeasure d m)
      (Measure.pi fun _ : Fin d => γm.prod γm) := by
    rw [nullMeasure_def]; exact hmp_pair.comp (hmp_comm.prod hmp_comm)
  let gFull : (Fin d → (Fin m → ℝ) × (Fin m → ℝ)) → ℝ :=
    fun z => ∏ k : Fin d, sqrtCycleProd1D ρ m (z k).1 (z k).2
  have heq : sqrtCycleProdFin = gFull ∘ eFull := rfl
  obtain ⟨h1d_int, h1d_le⟩ := integrable_and_integral_sqrtCycleProd1D_le hρ hm
  refine ⟨?_, ?_⟩
  · rw [heq]; exact (hmp_full.integrable_comp_emb eFull.measurableEmbedding).mpr
      (Integrable.fintype_prod fun _ : Fin d => h1d_int)
  rw [heq]; simp only [Function.comp_apply]; rw [hmp_full.integral_comp' gFull]; dsimp [gFull]
  rw [integral_fintype_prod_eq_pow
    (fun p : (Fin m → ℝ) × (Fin m → ℝ) => sqrtCycleProd1D ρ m p.1 p.2), Fintype.card_fin]
  have hnn : 0 ≤ ∫ p : (Fin m → ℝ) × (Fin m → ℝ), sqrtCycleProd1D ρ m p.1 p.2 ∂(γm.prod γm) :=
    integral_nonneg fun p => mul_nonneg (Real.rpow_nonneg h1m2.le _) (Real.exp_pos _).le
  refine (pow_le_pow_left₀ hnn h1d_le d).trans_eq ?_
  rw [← Real.rpow_natCast ((1 - ρ ^ 2) ^ ((m : ℝ) / 4)) d, ← Real.rpow_mul h1m2.le]
  congr 1; push_cast; ring

/-- Hellinger cycle affinity upper bound for a single cycle orbit under `nullMeasure d n`. -/
theorem integral_sqrt_cycleLikelihood_null_le (d n : ℕ) {ρ : ℝ} (hρ : |ρ| < 1)
    (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    Integrable (fun p => Real.sqrt (cycleLikelihoodProd ρ σ (σ.cycleOrbit x) p))
        (nullMeasure d n) ∧
      ∫ p, Real.sqrt (cycleLikelihoodProd ρ σ (σ.cycleOrbit x) p) ∂(nullMeasure d n) ≤
        (1 - ρ ^ 2) ^ (((d * (if 2 ≤ σ.cycleLength x then σ.cycleLength x else 0) : ℕ) : ℝ) /
          4) := by
  have hint_sqrt : Integrable (fun p => Real.sqrt (cycleLikelihoodProd ρ σ (σ.cycleOrbit x) p))
      (nullMeasure d n) := by
    refine ((integrable_const (1 : ℝ)).add (integrable_cycleLikelihood_null d n hρ σ x)).mono'
      ((measurable_cycleLikelihoodProd d n ρ σ (σ.cycleOrbit x)).sqrt).aestronglyMeasurable
      (.of_forall fun p => ?_)
    have h0 := cycleLikelihoodProd_nonneg ρ σ (σ.cycleOrbit x) p
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]; dsimp only [Pi.add_apply]
    nlinarith [Real.sqrt_nonneg (cycleLikelihoodProd ρ σ (σ.cycleOrbit x) p), Real.sq_sqrt h0,
      sq_nonneg (Real.sqrt (cycleLikelihoodProd ρ σ (σ.cycleOrbit x) p) - 1)]
  refine ⟨hint_sqrt, ?_⟩
  rcases Nat.lt_or_ge (σ.cycleLength x) 2 with hm_lt | hm_ge
  · have hm1 : σ.cycleLength x = 1 := by have := σ.one_le_cycleLength x; omega
    have hfix : σ x = x := (Equiv.Perm.cycleLength_eq_one_iff σ x).mp hm1
    have horb : σ.cycleOrbit x = {x} := by
      ext y; simp only [Equiv.Perm.mem_cycleOrbit_iff, Finset.mem_singleton]
      exact ⟨fun ⟨k, hk⟩ => hk ▸ (Function.IsFixedPt.perm_zpow hfix k).eq,
        fun hy => ⟨0, by simp [hy]⟩⟩
    have hnot : ¬ (2 ≤ σ.cycleLength x) := by omega
    rw [ite_eq_right_iff.mpr (fun h => absurd h hnot), mul_zero, Nat.cast_zero, zero_div,
      Real.rpow_zero]
    have hmp_proj1 := measurePreserving_proj_null' d n 1 (fun _ => x)
      (fun i j _ => Subsingleton.elim i j)
    have hL1 : ∀ p : DatabasePair d n,
        Real.sqrt (cycleLikelihoodProd ρ σ (σ.cycleOrbit x) p) =
          likelihoodRatio d 1 ρ 1 (fun _ => p.1 x, fun _ => p.2 x) := fun p => by
      rw [horb, cycleLikelihoodProd_apply, Finset.prod_singleton, rowPairRatio_apply, hfix,
        ← sq, Real.sqrt_sq (pairLikelihoodRatio_nonneg ρ (p.1 x) (p.2 x)), likelihoodRatio_apply]
      simp
    simp_rw [hL1]
    have hcomp : ∫ p, likelihoodRatio d 1 ρ 1 (fun _ => p.1 x, fun _ => p.2 x) ∂(nullMeasure d n) =
        ∫ q, likelihoodRatio d 1 ρ 1 q ∂(nullMeasure d 1) := by
      rw [← hmp_proj1.map_eq, integral_map hmp_proj1.measurable.aemeasurable
        (measurable_likelihoodRatio d 1 ρ 1).aestronglyMeasurable]
    rw [hcomp, integral_likelihoodRatio_null d 1 hρ 1]
  · rw [ite_eq_left_iff.mpr (fun h => absurd hm_ge h)]
    let m : ℕ := σ.cycleLength x
    have : NeZero m := ⟨by omega⟩
    have h1m2 : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.1 hρ]
    let fC : Fin m → Fin n := fun j => (cycleOrbitEquiv' σ x j).1
    have hmp_proj := measurePreserving_proj_null' d n m fC
      (fun j₁ j₂ h => (cycleOrbitEquiv' σ x).injective (Subtype.ext h))
    let sqrtCycleProdFin : DatabasePair d m → ℝ := fun q =>
      ∏ k : Fin d, sqrtCycleProd1D ρ m (fun j => q.1 j k) (fun j => q.2 j k)
    have hmeas_fin : Measurable sqrtCycleProdFin := by
      dsimp [sqrtCycleProdFin, sqrtCycleProd1D]; fun_prop
    have hcycle_eq : ∀ p : DatabasePair d n,
        Real.sqrt (cycleLikelihoodProd ρ σ (σ.cycleOrbit x) p) =
          sqrtCycleProdFin (fun j => p.1 (fC j), fun j => p.2 (fC j)) := fun p => by
      rw [cycleLikelihoodProd_cycleOrbit_eq_exp hρ σ x p,
        Real.sqrt_mul (Real.rpow_nonneg h1m2.le _), Real.sqrt_eq_rpow,
        ← Real.rpow_mul h1m2.le, Real.sqrt_eq_rpow, ← Real.exp_mul]
      dsimp [sqrtCycleProdFin, sqrtCycleProd1D]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.exp_sum, ← Real.rpow_natCast ((1 - ρ ^ 2) ^ (-(m : ℝ) / 2)) d,
        ← Real.rpow_mul h1m2.le, Finset.sum_neg_distrib, ← Finset.sum_div,
        ← sum_cycleOrbit_eq_sum_fin' ρ σ x p]
      congr 1
      · congr 1; push_cast; ring
      · congr 1
        have h1m2_ne : 1 - ρ ^ 2 ≠ 0 := h1m2.ne'
        simp only [vecNormSq_apply, vecInner_apply]
        field_simp
    simp_rw [hcycle_eq]
    have hcomp :
        ∫ p, sqrtCycleProdFin (fun j => p.1 (fC j), fun j => p.2 (fC j)) ∂(nullMeasure d n) =
          ∫ q, sqrtCycleProdFin q ∂(nullMeasure d m) := by
      rw [← hmp_proj.map_eq,
        integral_map hmp_proj.measurable.aemeasurable hmeas_fin.aestronglyMeasurable]
    rw [hcomp]
    exact (integral_sqrtCycleProdFin_null_le d m hm_ge hρ).2

/-- Hellinger affinity upper bound
`\mathbb{E}_0[\sqrt{L_\tau L_1}] \le (1-\rho^2)^{d(n - N_1^\tau)/4}` for `|ρ| < 1`. -/
theorem integral_sqrt_likelihoodRatio_mul_id_null_le (d n : ℕ) {ρ : ℝ} (hρ : |ρ| < 1)
    (τ : Equiv.Perm (Fin n)) :
    Integrable (fun p => Real.sqrt (likelihoodRatio d n ρ τ p * likelihoodRatio d n ρ 1 p))
        (nullMeasure d n) ∧
      ∫ p, Real.sqrt (likelihoodRatio d n ρ τ p * likelihoodRatio d n ρ 1 p) ∂(nullMeasure d n) ≤
        (1 - ρ ^ 2) ^ ((d : ℝ) * ((n - τ.fixedPointCount : ℕ) : ℝ) / 4) := by
  have h1m2 : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.1 hρ]
  have hpt : ∀ p : DatabasePair d n,
      Real.sqrt (likelihoodRatio d n ρ τ p * likelihoodRatio d n ρ 1 p) =
        ∏ C ∈ Finset.univ.image τ.cycleOrbit, Real.sqrt (cycleLikelihoodProd ρ τ C p) :=
    fun p => by
      rw [likelihoodRatio_mul_id_eq_prod_orbits]
      exact sqrt_prod_nonneg _ _ fun C _ => cycleLikelihoodProd_nonneg ρ τ C p
  have hint_C : ∀ C ∈ Finset.univ.image τ.cycleOrbit,
      Integrable (fun p => Real.sqrt (cycleLikelihoodProd ρ τ C p)) (nullMeasure d n) := by
    intro C hC; obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hC
    exact (integral_sqrt_cycleLikelihood_null_le d n hρ τ x).1
  obtain ⟨hint_prod, hprod_eq⟩ := integrable_and_integral_prod_disjoint_sqrt_null d n ρ τ
    (Finset.univ.image τ.cycleOrbit) (pairwiseDisjoint_image_cycleOrbit τ)
    (fun C hC i hi => invariant_of_mem_image_cycleOrbit τ hC hi) hint_C
  simp_rw [hpt]; refine ⟨hint_prod, ?_⟩; rw [hprod_eq]
  let O := Finset.univ.image τ.cycleOrbit
  have hle_each : ∀ C ∈ O, (∫ p, Real.sqrt (cycleLikelihoodProd ρ τ C p) ∂(nullMeasure d n)) ≤
      (1 - ρ ^ 2) ^ (((d * (if 2 ≤ C.card then C.card else 0) : ℕ) : ℝ) / 4) := by
    intro C hC; obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hC
    rw [Equiv.Perm.card_cycleOrbit]; exact (integral_sqrt_cycleLikelihood_null_le d n hρ τ x).2
  refine (Finset.prod_le_prod₀ (fun C _ => integral_nonneg fun p => Real.sqrt_nonneg _)
    hle_each).trans_eq ?_
  have hrew : (∏ C ∈ O, (1 - ρ ^ 2) ^ (((d * (if 2 ≤ C.card then C.card else 0) : ℕ) : ℝ) / 4)) =
      ∏ C ∈ O, ((1 - ρ ^ 2) ^ ((d : ℝ) / 4)) ^ (if 2 ≤ C.card then C.card else 0) :=
    Finset.prod_congr rfl fun C _ => by
      rw [← Real.rpow_natCast ((1 - ρ ^ 2) ^ ((d : ℝ) / 4)), ← Real.rpow_mul h1m2.le]
      congr 1; push_cast; ring
  rw [hrew, Finset.prod_pow_eq_pow_sum]
  have hsum_nonfix : ∑ C ∈ O, (if 2 ≤ C.card then C.card else 0) = n - τ.fixedPointCount := by
    have hsum_total : ∑ C ∈ O, C.card = n := by
      have h := Finset.card_biUnion (pairwiseDisjoint_image_cycleOrbit τ); simp only [id_eq] at h
      rw [biUnion_image_cycleOrbit, Finset.card_univ, Fintype.card_fin] at h; exact h.symm
    have hsplit_sum : ∑ C ∈ O, C.card =
        (∑ C ∈ O, (if 2 ≤ C.card then C.card else 0)) +
          (∑ C ∈ O, (if C.card = 1 then C.card else 0)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun C hC => ?_
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hC
      have h1 : 1 ≤ (τ.cycleOrbit x).card := by
        rw [Equiv.Perm.card_cycleOrbit]; exact τ.one_le_cycleLength x
      split_ifs <;> omega
    have hfix_sum : ∑ C ∈ O, (if C.card = 1 then C.card else 0) = τ.fixedPointCount := by
      rw [← Finset.sum_filter, Finset.sum_congr rfl (fun C hC => (Finset.mem_filter.mp hC).2),
        Finset.sum_const, nsmul_eq_mul, mul_one, Equiv.Perm.fixedPointCount_def]
      refine Finset.card_bij (fun C hC => (Finset.mem_image.mp (Finset.mem_filter.mp hC).1).choose)
        (fun C hC => ?_) (fun C₁ hC₁ C₂ hC₂ h => ?_) (fun i hi => ?_)
      · obtain ⟨hCO, hC1⟩ := Finset.mem_filter.mp hC
        have hl1 : τ.cycleLength (Finset.mem_image.mp hCO).choose = 1 := by
          rw [← Equiv.Perm.card_cycleOrbit, (Finset.mem_image.mp hCO).choose_spec.2, hC1]
        exact Equiv.Perm.mem_fixedPointFinset_iff.mpr
          ((Equiv.Perm.cycleLength_eq_one_iff τ _).mp hl1)
      · obtain ⟨hCO₁, _⟩ := Finset.mem_filter.mp hC₁
        obtain ⟨hCO₂, _⟩ := Finset.mem_filter.mp hC₂
        rw [← (Finset.mem_image.mp hCO₁).choose_spec.2,
          ← (Finset.mem_image.mp hCO₂).choose_spec.2, h]
      · refine ⟨τ.cycleOrbit i, Finset.mem_filter.mpr
          ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), ?_⟩, ?_⟩
        · rw [Equiv.Perm.card_cycleOrbit, Equiv.Perm.cycleLength_eq_one_iff]
          exact Equiv.Perm.mem_fixedPointFinset_iff.mp hi
        · have himg := Finset.mem_image_of_mem τ.cycleOrbit (Finset.mem_univ i)
          exact ((Equiv.Perm.cycleOrbit_eq_iff_sameCycle.mp
            (Finset.mem_image.mp himg).choose_spec.2.symm).eq_of_left
            (Equiv.Perm.mem_fixedPointFinset_iff.mp hi)).symm
    omega
  rw [hsum_nonfix, ← Real.rpow_natCast ((1 - ρ ^ 2) ^ ((d : ℝ) / 4)) (n - τ.fixedPointCount),
    ← Real.rpow_mul h1m2.le]
  congr 1; ring

private lemma pairwise_error_le_hellinger {d n : ℕ} {ρ : ℝ} (hρ : |ρ| < 1)
    (σ τ : Equiv.Perm (Fin n)) :
    (altMeasure d n ρ σ).real {p | likelihoodRatio d n ρ σ p ≤ likelihoodRatio d n ρ τ p} ≤
      ∫ p, Real.sqrt (likelihoodRatio d n ρ (σ⁻¹ * τ) p * likelihoodRatio d n ρ 1 p)
        ∂(nullMeasure d n) := by
  let E : Set (DatabasePair d n) := {p | likelihoodRatio d n ρ σ p ≤ likelihoodRatio d n ρ τ p}
  have hE_meas : MeasurableSet E :=
    measurableSet_le (measurable_likelihoodRatio d n ρ σ) (measurable_likelihoodRatio d n ρ τ)
  have hmeas_prod :
      Measurable (fun p => Real.sqrt (likelihoodRatio d n ρ τ p * likelihoodRatio d n ρ σ p)) :=
    ((measurable_likelihoodRatio d n ρ τ).mul (measurable_likelihoodRatio d n ρ σ)).sqrt
  have hint :
      Integrable (fun p => Real.sqrt (likelihoodRatio d n ρ τ p * likelihoodRatio d n ρ σ p))
        (nullMeasure d n) := by
    refine (((integrable_likelihoodRatio_null d n hρ τ).add
      (integrable_likelihoodRatio_null d n hρ σ)).div_const 2).mono'
      hmeas_prod.aestronglyMeasurable (.of_forall fun p => ?_)
    have hτ := likelihoodRatio_nonneg d n ρ τ p; have hσ := likelihoodRatio_nonneg d n ρ σ p
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]; dsimp only [Pi.div_apply, Pi.add_apply]
    nlinarith [Real.sqrt_nonneg (likelihoodRatio d n ρ τ p * likelihoodRatio d n ρ σ p),
      Real.sq_sqrt (mul_nonneg hτ hσ), Real.sq_sqrt hτ, Real.sq_sqrt hσ,
      sq_nonneg (Real.sqrt (likelihoodRatio d n ρ τ p) - Real.sqrt (likelihoodRatio d n ρ σ p)),
      Real.sqrt_mul hτ (likelihoodRatio d n ρ σ p)]
  have hint_ind :
      Integrable (fun p => likelihoodRatio d n ρ σ p * E.indicator (fun _ => (1 : ℝ)) p)
        (nullMeasure d n) := by
    refine (integrable_likelihoodRatio_null d n hρ σ).mono'
      ((measurable_likelihoodRatio d n ρ σ).mul
        (measurable_const.indicator hE_meas)).aestronglyMeasurable (.of_forall fun p => ?_)
    have hσ := likelihoodRatio_nonneg d n ρ σ p
    rw [Real.norm_of_nonneg (mul_nonneg hσ (Set.indicator_nonneg (fun _ _ => zero_le_one) p))]
    by_cases hp : p ∈ E
    · simp only [Set.indicator_of_mem hp, mul_one, le_rfl]
    · simp only [Set.indicator_of_notMem hp, mul_zero, hσ]
  have hmono :
      ∫ p, likelihoodRatio d n ρ σ p * E.indicator (fun _ => (1 : ℝ)) p ∂(nullMeasure d n) ≤
        ∫ p, Real.sqrt (likelihoodRatio d n ρ τ p * likelihoodRatio d n ρ σ p)
          ∂(nullMeasure d n) := by
    refine integral_mono hint_ind hint fun p => ?_
    by_cases hp : p ∈ E
    · simp only [Set.indicator_of_mem hp, mul_one]
      have hσ := likelihoodRatio_nonneg d n ρ σ p
      have hp' : likelihoodRatio d n ρ σ p ≤ likelihoodRatio d n ρ τ p := hp
      exact (Real.sqrt_sq hσ).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith))
    · simp only [Set.indicator_of_notMem hp, mul_zero]; exact Real.sqrt_nonneg _
  rw [← setIntegral_one_eq_measureReal, ← integral_indicator hE_meas,
    integral_mul_likelihoodRatio_eq_altMeasure hρ σ (E.indicator (fun _ => (1 : ℝ)))]
  refine hmono.trans_eq ?_
  have hmp := measurePreserving_permPairMap_null d n 1 σ⁻¹
  have hcomp : ∀ p, Real.sqrt (likelihoodRatio d n ρ (σ⁻¹ * τ) p * likelihoodRatio d n ρ 1 p) =
      Real.sqrt (likelihoodRatio d n ρ τ (permPairMap 1 σ⁻¹ p) *
        likelihoodRatio d n ρ σ (permPairMap 1 σ⁻¹ p)) := fun p => by
    simp only [likelihoodRatio_permPair, inv_mul_cancel]
  conv_lhs => rw [← hmp.map_eq]
  rw [integral_map hmp.measurable.aemeasurable hmeas_prod.aestronglyMeasurable]
  exact integral_congr_ae (.of_forall fun p => (hcomp p).symm)

private lemma card_filter_sub_fixedPointCount_le (n k : ℕ) (hkn : k ≤ n) :
    ((Finset.univ.erase (1 : Equiv.Perm (Fin n))).filter
      (fun τ => n - τ.fixedPointCount = k)).card ≤ n ^ k := by
  classical
  have hsub : ((Finset.univ.erase (1 : Equiv.Perm (Fin n))).filter
      (fun τ => n - τ.fixedPointCount = k)).card ≤
      (Equiv.Perm.rencontres (Fin n) (n - k)).card := by
    refine Finset.card_le_card fun τ hτ => ?_
    rw [Finset.mem_filter] at hτ; rw [Equiv.Perm.mem_rencontres_iff]
    have hle : τ.fixedPointCount ≤ n := by simpa using Equiv.Perm.fixedPointCount_le_card τ
    omega
  refine hsub.trans ?_
  rw [Equiv.Perm.card_rencontres_eq_choose_mul_numDerangements, Fintype.card_fin,
    Nat.sub_sub_self hkn, Nat.choose_symm hkn]
  have hder : numDerangements k ≤ k.factorial := by
    rw [← Equiv.Perm.card_toFinset_derangements_fin]
    exact (Finset.card_le_univ _).trans_eq (by simp [Fintype.card_perm])
  calc n.choose k * numDerangements k ≤ n.choose k * k.factorial := Nat.mul_le_mul_left _ hder
    _ = k.factorial * n.choose k := mul_comm _ _
    _ = n.descFactorial k := (Nat.descFactorial_eq_factorial_mul_choose n k).symm
    _ ≤ n ^ k := Nat.descFactorial_le_pow n k

/-- Recovery achievability bound in finite geometric sum form (unconditional on `n` and `d`). -/
theorem recovery_achievability_sum (d n : ℕ) {ρ : ℝ} (hρ : |ρ| < 1) :
    recoveryError ρ (mlDecoder d n ρ) ≤
      ∑ k ∈ Finset.Icc 1 n, ((n : ℝ) * (1 - ρ ^ 2) ^ ((d : ℝ) / 4)) ^ k := by
  classical
  have h1m2 : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.1 hρ]
  rw [recoveryError_def]
  refine ciSup_le fun σ => ?_
  have hcover : {p : DatabasePair d n | mlDecoder d n ρ p ≠ σ} ⊆
      ⋃ τ ∈ Finset.univ.erase σ,
        {p : DatabasePair d n | likelihoodRatio d n ρ σ p ≤ likelihoodRatio d n ρ τ p} := by
    intro p hp; simp only [Set.mem_iUnion, Finset.mem_erase, ne_eq, Finset.mem_univ, and_true,
      Set.mem_ofPred_eq] at hp ⊢
    exact ⟨mlDecoder d n ρ p, hp, likelihoodRatio_le_mlDecoder d n ρ σ p⟩
  have hunion : (altMeasure d n ρ σ).real {p | mlDecoder d n ρ p ≠ σ} ≤
      ∑ τ ∈ Finset.univ.erase σ,
        (altMeasure d n ρ σ).real {p | likelihoodRatio d n ρ σ p ≤ likelihoodRatio d n ρ τ p} :=
    (measureReal_mono hcover (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
  have hpair : ∑ τ ∈ Finset.univ.erase σ,
      (altMeasure d n ρ σ).real {p | likelihoodRatio d n ρ σ p ≤ likelihoodRatio d n ρ τ p} ≤
      ∑ χ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
        (1 - ρ ^ 2) ^ ((d : ℝ) * ((n - χ.fixedPointCount : ℕ) : ℝ) / 4) := by
    have h1 := Finset.sum_le_sum fun τ (_ : τ ∈ Finset.univ.erase σ) =>
      (pairwise_error_le_hellinger hρ σ τ).trans
        (integral_sqrt_likelihoodRatio_mul_id_null_le d n hρ (σ⁻¹ * τ)).2
    refine h1.trans_eq (Finset.sum_bij (fun τ _ => σ⁻¹ * τ) (fun τ hτ => ?_) (fun _ _ _ _ h =>
      mul_left_cancel h) (fun χ hχ => ?_) (fun _ _ => rfl))
    · rw [Finset.mem_erase] at hτ ⊢
      exact ⟨fun h => hτ.1 (inv_mul_eq_one.mp h).symm, Finset.mem_univ _⟩
    · refine ⟨σ * χ, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, by simp⟩
      intro h; rw [Finset.mem_erase] at hχ; exact hχ.1 (by simpa using congrArg (σ⁻¹ * ·) h)
  refine hunion.trans (hpair.trans ?_)
  let A : ℝ := (1 - ρ ^ 2) ^ ((d : ℝ) / 4)
  have hA_nn : 0 ≤ A := Real.rpow_nonneg h1m2.le _
  have hrew : ∀ χ : Equiv.Perm (Fin n),
      (1 - ρ ^ 2) ^ ((d : ℝ) * ((n - χ.fixedPointCount : ℕ) : ℝ) / 4) =
        A ^ (n - χ.fixedPointCount) := fun χ => by
    dsimp [A]; rw [← Real.rpow_natCast _ (n - χ.fixedPointCount), ← Real.rpow_mul h1m2.le]
    congr 1; ring
  simp_rw [hrew]
  have hmaps : Set.MapsTo (fun χ : Equiv.Perm (Fin n) => n - χ.fixedPointCount)
      (Finset.univ.erase (1 : Equiv.Perm (Fin n)) : Set (Equiv.Perm (Fin n)))
      (Finset.Icc 1 n : Set ℕ) := by
    intro χ hχ; rw [Finset.mem_coe, Finset.mem_erase] at hχ
    have hlt : χ.fixedPointCount < n := by
      have hle := Equiv.Perm.fixedPointCount_le_card χ; rw [Fintype.card_fin] at hle
      exact lt_of_le_of_ne hle fun heq => hχ.1
        (Equiv.Perm.fixedPointCount_eq_card_iff.mp (by simpa using heq))
    rw [Finset.mem_coe, Finset.mem_Icc]; exact ⟨Nat.sub_pos_of_lt hlt, Nat.sub_le n _⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [Finset.mem_Icc] at hk
  have hconst : ∑ χ ∈ (Finset.univ.erase (1 : Equiv.Perm (Fin n))).filter
      (fun χ => n - χ.fixedPointCount = k), A ^ (n - χ.fixedPointCount) =
      (((Finset.univ.erase (1 : Equiv.Perm (Fin n))).filter
        (fun χ => n - χ.fixedPointCount = k)).card : ℝ) * A ^ k := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun χ hχ => by rw [(Finset.mem_filter.mp hχ).2]
  rw [hconst, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast card_filter_sub_fixedPointCount_le n k hk.2) (pow_nonneg hA_nn k)

/-- Minimax recovery achievability bound in finite geometric sum form. -/
theorem minimax_recovery_achievability_sum (d n : ℕ) {ρ : ℝ} (hρ : |ρ| < 1) :
    minimaxRecoveryError d n ρ ≤
      ∑ k ∈ Finset.Icc 1 n, ((n : ℝ) * (1 - ρ ^ 2) ^ ((d : ℝ) / 4)) ^ k :=
  (minimaxRecoveryError_le ρ (measurable_mlDecoder d n ρ)).trans (recovery_achievability_sum d n hρ)

private lemma sum_Icc_one_pow_eq (n : ℕ) {x : ℝ} (hx : x ≠ 1) :
    ∑ k ∈ Finset.Icc 1 n, x ^ k = x * (1 - x ^ n) / (1 - x) := by
  have hIcc : Finset.Icc 1 n = (Finset.range n).image (· + 1) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun h => ⟨k - 1, by omega, by omega⟩, fun ⟨a, ha, hk⟩ => by omega⟩
  rw [hIcc, Finset.sum_image (fun a _ b _ h => by omega)]
  simp_rw [pow_succ']
  rw [← Finset.mul_sum, geom_sum_eq hx]
  have hx1 : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  have hx' : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  field_simp; ring

/-- Recovery achievability for `mlDecoder`: closed-form geometric bound guarded by `x ≠ 1` where
`x = n * (1 - ρ ^ 2) ^ (d / 4)`. -/
theorem recovery_achievability (d n : ℕ) {ρ : ℝ} (hρ : |ρ| < 1)
    (hx : (n : ℝ) * (1 - ρ ^ 2) ^ ((d : ℝ) / 4) ≠ 1) :
    recoveryError ρ (mlDecoder d n ρ) ≤
      ((n : ℝ) * (1 - ρ ^ 2) ^ ((d : ℝ) / 4)) *
          (1 - ((n : ℝ) * (1 - ρ ^ 2) ^ ((d : ℝ) / 4)) ^ n) /
        (1 - (n : ℝ) * (1 - ρ ^ 2) ^ ((d : ℝ) / 4)) := by
  rw [← sum_Icc_one_pow_eq n hx]; exact recovery_achievability_sum d n hρ

/-- Minimax recovery achievability: closed-form geometric bound guarded by `x ≠ 1`. -/
theorem minimax_recovery_achievability (d n : ℕ) {ρ : ℝ} (hρ : |ρ| < 1)
    (hx : (n : ℝ) * (1 - ρ ^ 2) ^ ((d : ℝ) / 4) ≠ 1) :
    minimaxRecoveryError d n ρ ≤
      ((n : ℝ) * (1 - ρ ^ 2) ^ ((d : ℝ) / 4)) *
          (1 - ((n : ℝ) * (1 - ρ ^ 2) ^ ((d : ℝ) / 4)) ^ n) /
        (1 - (n : ℝ) * (1 - ρ ^ 2) ^ ((d : ℝ) / 4)) :=
  (minimaxRecoveryError_le ρ (measurable_mlDecoder d n ρ)).trans (recovery_achievability d n hρ hx)

/-- Asymptotic vanishing of `mlDecoder` recovery error when `n * (1 - ρ ^ 2) ^ (d / 4) → 0`. -/
theorem recovery_achievability_tendsto {d n : ℕ → ℕ} {ρ : ℕ → ℝ}
    (hρ : ∀ k, |ρ k| < 1)
    (htend : Tendsto (fun k => (n k : ℝ) * (1 - ρ k ^ 2) ^ ((d k : ℝ) / 4)) atTop (nhds 0)) :
    Tendsto (fun k => recoveryError (ρ k) (mlDecoder (d k) (n k) (ρ k))) atTop (nhds 0) := by
  set x : ℕ → ℝ := fun k => (n k : ℝ) * (1 - ρ k ^ 2) ^ ((d k : ℝ) / 4)
  have hx_nn : ∀ k, 0 ≤ x k := fun k => mul_nonneg (Nat.cast_nonneg _)
    (Real.rpow_nonneg (by nlinarith [abs_lt.1 (hρ k)]) _)
  have hquot : Tendsto (fun k => x k / (1 - x k)) atTop (nhds 0) := by
    have h1 : Tendsto (fun k => x k / (1 - x k)) atTop (nhds (0 / (1 - 0))) :=
      htend.div (tendsto_const_nhds.sub htend) (by norm_num)
    simpa only [sub_zero, div_one] using h1
  have hle_ev : ∀ᶠ k in atTop, recoveryError (ρ k) (mlDecoder (d k) (n k) (ρ k)) ≤
      x k / (1 - x k) := by
    filter_upwards [htend (Iio_mem_nhds one_pos)] with k hlt
    have hach := recovery_achievability (d k) (n k) (hρ k) (ne_of_lt hlt)
    have h1mx : 0 < 1 - x k := sub_pos.mpr hlt
    have hnum : x k * (1 - x k ^ n k) ≤ x k := by
      nlinarith [hx_nn k, pow_nonneg (hx_nn k) (n k)]
    exact hach.trans (div_le_div_of_nonneg_right hnum h1mx.le)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hquot
    (Eventually.of_forall fun k => recoveryError_nonneg (ρ k) (mlDecoder (d k) (n k) (ρ k))) hle_ev

/-- Asymptotic vanishing of `minimaxRecoveryError` when `n * (1 - ρ ^ 2) ^ (d / 4) → 0`. -/
theorem minimax_recovery_achievability_tendsto {d n : ℕ → ℕ} {ρ : ℕ → ℝ}
    (hρ : ∀ k, |ρ k| < 1)
    (htend : Tendsto (fun k => (n k : ℝ) * (1 - ρ k ^ 2) ^ ((d k : ℝ) / 4)) atTop (nhds 0)) :
    Tendsto (fun k => minimaxRecoveryError (d k) (n k) (ρ k)) atTop (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (recovery_achievability_tendsto hρ htend)
    (fun k => minimaxRecoveryError_nonneg (d k) (n k) (ρ k))
    (fun k => minimaxRecoveryError_le (ρ k) (measurable_mlDecoder (d k) (n k) (ρ k)))

end RecoveryAchievability

end Papers.arxiv_2206_12011

end
