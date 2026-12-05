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
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2206_12011.CycleExpectation
public import Papers.arxiv_2206_12011.Model
public import Papers.arxiv_2206_12011.TruncatedFirstMoment
public import Papers.arxiv_2206_12011.UnconditionalConverse

import PaperLib.Probability.Combinatorics.RandomPermutation.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# Truncated Second-Moment Bound and Asymptotic Detection Converse

This module formalizes the cycle-product fixed-point splitting, the truncated second-moment
exponent `psiSecondTerm` and bound `truncated_second_moment_le` (`lemma: truncated-second`), its
asymptotic second-moment limit `truncated_second_moment_tendsto`, and the minimax detection
converse `detection_converse` (`thm:detectionconverse`) showing `R^* \to 1` whenever
`\rho^2 = o(1 / (d \sqrt{n}))`, in Lean under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2206_12011.integral_likelihoodRatio_mul_id_cycle_bound` and
  `Papers.arxiv_2206_12011.integral_likelihoodRatio_mul_id_fixedPointEvent_le`: cycle-separated
  and fixed-point-truncated expectations of `L_\sigma L_1` under `nullMeasure d n`.
* `Papers.arxiv_2206_12011.psiSecondTerm`,
  `Papers.arxiv_2206_12011.truncated_second_moment_le`, and
  `Papers.arxiv_2206_12011.truncated_second_moment_tendsto`: exact per-`k` exponent `\psi`
  (`5-Converse.tex`, line 73), non-asymptotic truncated second-moment bound, and asymptotic
  convergence `\mathbb{E}_0[\tilde{L}^2] \to 1` (`lemma: truncated-second`).
* `Papers.arxiv_2206_12011.detection_converse`: asymptotic minimax converse `R^* \to 1` in the
  regime `\rho^2 = o(1 / (d \sqrt{n}))` (`thm:detectionconverse`).

## Source correspondence

* `5-Converse.tex`:
  - `lemma: truncated-second`: `psiSecondTerm`, `truncated_second_moment_le`,
    `truncated_second_moment_tendsto`.
* `app-Converse.tex` (Section A.5):
  - `app: truncated-second`: `integral_likelihoodRatio_mul_id_cycle_bound`,
    `integral_likelihoodRatio_mul_id_fixedPointEvent_le`.
* `3-Results.tex`:
  - `thm:detectionconverse`: `detection_converse`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2206_12011

open scoped Papers.arxiv_2206_12011

/-! ### 1. Cycle-Product Fixed-Point Splitting and Truncated Second-Order Moment -/

section TruncatedSecondMoment

private lemma cycleOrbit_eq_singleton_of_fixed {n : ℕ} (σ : Equiv.Perm (Fin n)) {x : Fin n}
    (hx : σ x = x) : σ.cycleOrbit x = {x} := by
  have hcard : (σ.cycleOrbit x).card = 1 := by
    rw [Equiv.Perm.card_cycleOrbit, (Equiv.Perm.cycleLength_eq_one_iff σ x).mpr hx]
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard
  have hx_mem : x ∈ σ.cycleOrbit x := Equiv.Perm.self_mem_cycleOrbit σ x
  rw [hy, Finset.mem_singleton] at hx_mem
  rwa [← hx_mem] at hy

private lemma card_filter_card_eq_one_image_cycleOrbit {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ((Finset.univ.image σ.cycleOrbit).filter (fun C => C.card = 1)).card = σ.fixedPointCount := by
  rw [σ.fixedPointCount_def]; symm
  refine Finset.card_bij (fun x _ => σ.cycleOrbit x) ?_ ?_ ?_
  · intro x hx
    rw [σ.fixedPointFinset_def, Finset.mem_filter] at hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ x),
      by rw [cycleOrbit_eq_singleton_of_fixed σ hx.2, Finset.card_singleton]⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    rw [σ.fixedPointFinset_def, Finset.mem_filter] at hx₁ hx₂
    rw [cycleOrbit_eq_singleton_of_fixed σ hx₁.2, cycleOrbit_eq_singleton_of_fixed σ hx₂.2] at heq
    exact Finset.singleton_injective heq
  · intro C hC
    obtain ⟨hC_img, hC_card⟩ := Finset.mem_filter.mp hC
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hC_img
    have hfix : σ x = x := (Equiv.Perm.cycleLength_eq_one_iff σ x).mp
      (by rwa [← Equiv.Perm.card_cycleOrbit])
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hfix⟩, rfl⟩

private lemma rpow_fixedPoint_factor (d k : ℕ) {ρ : ℝ} (hρ : |ρ| < 1) :
    (1 - ρ ^ 2) ^ (-((d * k : ℕ) : ℝ)) * (1 - ρ ^ 4) ^ (((d * k : ℕ) : ℝ) / 2) =
      ((1 + ρ ^ 2) / (1 - ρ ^ 2)) ^ (((d * k : ℕ) : ℝ) / 2) := by
  have h1m2 : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.1 hρ]
  have h1p2 : 0 < 1 + ρ ^ 2 := by positivity
  rw [show 1 - ρ ^ 4 = (1 - ρ ^ 2) * (1 + ρ ^ 2) by ring,
    Real.mul_rpow h1m2.le h1p2.le, Real.div_rpow h1p2.le h1m2.le]
  set A : ℝ := ((d * k : ℕ) : ℝ) / 2
  rw [show -((d * k : ℕ) : ℝ) = -A + -A by dsimp [A]; ring,
    Real.rpow_add h1m2, Real.rpow_neg h1m2.le]
  have hne_A : (1 - ρ ^ 2) ^ A ≠ 0 := (Real.rpow_pos_of_pos h1m2 A).ne'
  field_simp

private lemma prod_nonfixed_cycleOrbits_le (d n : ℕ) {ρ : ℝ} (hρ : |ρ| < 1)
    (σ : Equiv.Perm (Fin n)) :
    (∏ C ∈ (Finset.univ.image σ.cycleOrbit).filter (fun C => ¬ C.card = 1),
        (1 - ρ ^ (2 * C.card)) ^ (-(d : ℝ))) ≤
      (1 - ρ ^ 4) ^ (-((d * (n - σ.fixedPointCount) : ℕ) : ℝ) / 2) := by
  have h1m2 : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.1 hρ]
  have h1p2 : 0 < 1 + ρ ^ 2 := by positivity
  have h1m4 : 0 < 1 - ρ ^ 4 := by
    rw [show 1 - ρ ^ 4 = (1 - ρ ^ 2) * (1 + ρ ^ 2) by ring]; positivity
  set S := Finset.univ.image σ.cycleOrbit
  set S₁ := S.filter (fun C => C.card = 1)
  set S₂ := S.filter (fun C => ¬ C.card = 1)
  have hsum_all : ∑ C ∈ S, C.card = n := by
    have h := Finset.card_biUnion (pairwiseDisjoint_image_cycleOrbit σ)
    simp only [id_eq] at h
    rw [biUnion_image_cycleOrbit, Finset.card_univ, Fintype.card_fin] at h
    exact h.symm
  have hsum_S₁ : ∑ C ∈ S₁, C.card = σ.fixedPointCount := by
    rw [Finset.sum_congr rfl (fun C hC => (Finset.mem_filter.mp hC).2), Finset.sum_const,
      card_filter_card_eq_one_image_cycleOrbit, smul_eq_mul, mul_one]
  have hsum_S₂ : ∑ C ∈ S₂, C.card = n - σ.fixedPointCount := by
    have hsplit : ∑ C ∈ S₁, C.card + ∑ C ∈ S₂, C.card = ∑ C ∈ S, C.card :=
      Finset.sum_filter_add_sum_filter_not S (fun C => C.card = 1) (fun C => C.card)
    have hfp_le : σ.fixedPointCount ≤ n := by
      simpa [Fintype.card_fin] using σ.fixedPointCount_le_card
    omega
  have hterm : ∀ C ∈ S₂,
      (1 - ρ ^ (2 * C.card)) ^ (-(d : ℝ)) ≤
        ((1 - ρ ^ 4) ^ (-(d : ℝ) / 2)) ^ C.card := by
    intro C hC
    obtain ⟨hC_img, hC_ne1⟩ := Finset.mem_filter.mp hC
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hC_img
    rw [Equiv.Perm.card_cycleOrbit] at hC_ne1 ⊢
    have hm1 : 1 ≤ σ.cycleLength x := σ.one_le_cycleLength x
    have hm2 : 2 ≤ σ.cycleLength x := by omega
    have hpow4 : ρ ^ (2 * σ.cycleLength x) ≤ ρ ^ 4 := by
      have heq : 2 * σ.cycleLength x = 4 + 2 * (σ.cycleLength x - 2) := by omega
      rw [heq, pow_add, pow_mul]
      have hpow_le : (ρ ^ 2) ^ (σ.cycleLength x - 2) ≤ 1 :=
        pow_le_one₀ (sq_nonneg ρ) (by nlinarith [abs_lt.1 hρ])
      nlinarith [sq_nonneg (ρ ^ 2)]
    refine (Real.rpow_le_rpow_of_nonpos h1m4 (by linarith) (by simp)).trans ?_
    rw [← Real.rpow_natCast ((1 - ρ ^ 4) ^ (-(d : ℝ) / 2)), ← Real.rpow_mul h1m4.le]
    refine Real.rpow_le_rpow_of_exponent_ge h1m4 (by linarith [pow_nonneg (sq_nonneg ρ) 2]) ?_
    have hm2_r : (2 : ℝ) ≤ σ.cycleLength x := by exact_mod_cast hm2
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hprod_nn : ∀ C ∈ S₂, 0 ≤ (1 - ρ ^ (2 * C.card)) ^ (-(d : ℝ)) := by
    intro C hC
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hC).1
    rw [Equiv.Perm.card_cycleOrbit, pow_mul]
    have hpow : (ρ ^ 2) ^ σ.cycleLength x ≤ 1 :=
      pow_le_one₀ (sq_nonneg ρ) (by nlinarith [abs_lt.1 hρ])
    exact Real.rpow_nonneg (by linarith) _
  refine (Finset.prod_le_prod₀ hprod_nn hterm).trans_eq ?_
  rw [Finset.prod_pow_eq_pow_sum, hsum_S₂, ← Real.rpow_natCast, ← Real.rpow_mul h1m4.le]
  congr 1; push_cast; ring

/-- Fixed-point cycle-separated upper bound on `\mathbb{E}_0[L_\sigma L_1]` (`app-Converse.tex`,
Equation `eq: converse-truncated-second-product1` and line 290): for `|\rho| < 1`,
`\mathbb{E}_0[L_\sigma L_1] \le (1 - \rho^4)^{-d n / 2}`
`((1 + \rho^2) / (1 - \rho^2))^{d N_1^\sigma / 2}`. -/
theorem integral_likelihoodRatio_mul_id_cycle_bound (d n : ℕ) {ρ : ℝ} (hρ : |ρ| < 1)
    (σ : Equiv.Perm (Fin n)) :
    ∫ p, likelihoodRatio d n ρ σ p * likelihoodRatio d n ρ 1 p ∂(nullMeasure d n) ≤
      (1 - ρ ^ 4) ^ (-((d * n : ℕ) : ℝ) / 2) *
        ((1 + ρ ^ 2) / (1 - ρ ^ 2)) ^ (((d * σ.fixedPointCount : ℕ) : ℝ) / 2) := by
  have h1m2 : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.1 hρ]
  have h1p2 : 0 < 1 + ρ ^ 2 := by positivity
  have h1m4 : 0 < 1 - ρ ^ 4 := by
    rw [show 1 - ρ ^ 4 = (1 - ρ ^ 2) * (1 + ρ ^ 2) by ring]; positivity
  rw [integral_likelihoodRatio_mul_id_null d n hρ σ,
    ← Finset.prod_filter_mul_prod_filter_not
      (Finset.univ.image σ.cycleOrbit) (fun C => C.card = 1)]
  have hS₁ :
      (∏ C ∈ (Finset.univ.image σ.cycleOrbit).filter (fun C => C.card = 1),
        (1 - ρ ^ (2 * C.card)) ^ (-(d : ℝ))) =
      (1 - ρ ^ 2) ^ (-((d * σ.fixedPointCount : ℕ) : ℝ)) := by
    have hterm : ∀ C ∈ (Finset.univ.image σ.cycleOrbit).filter (fun C => C.card = 1),
        (1 - ρ ^ (2 * C.card)) ^ (-(d : ℝ)) = (1 - ρ ^ 2) ^ (-(d : ℝ)) := fun C hC => by
      rw [(Finset.mem_filter.mp hC).2, mul_one]
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, card_filter_card_eq_one_image_cycleOrbit,
      ← Real.rpow_natCast, ← Real.rpow_mul h1m2.le]
    congr 1; push_cast; ring
  rw [hS₁]
  refine (mul_le_mul_of_nonneg_left (prod_nonfixed_cycleOrbits_le d n hρ σ)
    (Real.rpow_nonneg h1m2.le _)).trans_eq ?_
  have hfp_le_n : σ.fixedPointCount ≤ n := by
    simpa [Fintype.card_fin] using σ.fixedPointCount_le_card
  have hexp_eq : -((d * (n - σ.fixedPointCount) : ℕ) : ℝ) / 2 =
      -((d * n : ℕ) : ℝ) / 2 + ((d * σ.fixedPointCount : ℕ) : ℝ) / 2 := by
    rw [Nat.mul_sub, Nat.cast_sub (Nat.mul_le_mul_left d hfp_le_n)]; ring
  rw [hexp_eq, Real.rpow_add h1m4]
  calc (1 - ρ ^ 2) ^ (-((d * σ.fixedPointCount : ℕ) : ℝ)) *
          ((1 - ρ ^ 4) ^ (-((d * n : ℕ) : ℝ) / 2) *
            (1 - ρ ^ 4) ^ (((d * σ.fixedPointCount : ℕ) : ℝ) / 2))
      = (1 - ρ ^ 4) ^ (-((d * n : ℕ) : ℝ) / 2) *
          ((1 - ρ ^ 2) ^ (-((d * σ.fixedPointCount : ℕ) : ℝ)) *
            (1 - ρ ^ 4) ^ (((d * σ.fixedPointCount : ℕ) : ℝ) / 2)) := by ring
    _ = (1 - ρ ^ 4) ^ (-((d * n : ℕ) : ℝ) / 2) *
          ((1 + ρ ^ 2) / (1 - ρ ^ 2)) ^ (((d * σ.fixedPointCount : ℕ) : ℝ) / 2) := by
        rw [rpow_fixedPoint_factor d _ hρ]

/-- Single-permutation fixed-point truncation bound (`app-Converse.tex`, Equations
`eq: converse-truncated-second-product2` and line 326): for `|\rho| < 1`, on the fixed-point
event `E_{F_\sigma} = \{ \|X_{F_\sigma}\|^2 > w, \|Y_{F_\sigma}\|^2 > w,`
`\mathrm{sign}(\rho) \langle X_{F_\sigma}, Y_{F_\sigma} \rangle < v \}`,
`\mathbb{E}_0[L_\sigma L_1 \mathbbm{1}_{E_{F_\sigma}}] \le (1 - \rho^4)^{-d n / 2}`
`((1 + \rho^2) / (1 - \rho^2))^{d N_1^\sigma / 2} \exp(-2 \frac{\rho^2}{1-\rho^2} w +`
`2 \frac{|\rho|}{1-\rho^2} v)`. -/
theorem integral_likelihoodRatio_mul_id_fixedPointEvent_le (d n : ℕ) {ρ : ℝ} (hρ : |ρ| < 1)
    (σ : Equiv.Perm (Fin n)) (w v : ℝ) :
    let F := σ.fixedPointFinset
    let E : Set (DatabasePair d n) :=
      {p | w < ∑ i ∈ F, vecNormSq (p.1 i) ∧
           w < ∑ i ∈ F, vecNormSq (p.2 i) ∧
           Real.sign ρ * ∑ i ∈ F, vecInner (p.1 i) (p.2 i) < v}
    ∫ p, E.indicator (fun q => likelihoodRatio d n ρ σ q * likelihoodRatio d n ρ 1 q) p
        ∂(nullMeasure d n) ≤
      (1 - ρ ^ 4) ^ (-((d * n : ℕ) : ℝ) / 2) *
        ((1 + ρ ^ 2) / (1 - ρ ^ 2)) ^ (((d * σ.fixedPointCount : ℕ) : ℝ) / 2) *
        Real.exp (-2 * (ρ ^ 2 / (1 - ρ ^ 2)) * w + 2 * (|ρ| / (1 - ρ ^ 2)) * v) := by
  intro F E
  have h1m2 : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.1 hρ]
  have h1p2 : 0 < 1 + ρ ^ 2 := by positivity
  have h1m4 : 0 < 1 - ρ ^ 4 := by
    rw [show 1 - ρ ^ 4 = (1 - ρ ^ 2) * (1 + ρ ^ 2) by ring]; positivity
  have hmeasE : MeasurableSet E := by
    have h1 : ∀ i : Fin n, Measurable fun p : DatabasePair d n => vecNormSq (p.1 i) :=
      fun i => by fun_prop
    have h2 : ∀ i : Fin n, Measurable fun p : DatabasePair d n => vecNormSq (p.2 i) :=
      fun i => by fun_prop
    have h3 : ∀ i : Fin n, Measurable fun p : DatabasePair d n => vecInner (p.1 i) (p.2 i) :=
      fun i => by fun_prop
    exact (measurableSet_lt measurable_const (Finset.measurable_sum F fun i _ => h1 i)).inter
      ((measurableSet_lt measurable_const (Finset.measurable_sum F fun i _ => h2 i)).inter
        (measurableSet_lt (measurable_const.mul
          (Finset.measurable_sum F fun i _ => h3 i)) measurable_const))
  set C_exp := Real.exp (-2 * (ρ ^ 2 / (1 - ρ ^ 2)) * w + 2 * (|ρ| / (1 - ρ ^ 2)) * v)
  have hcyc_E : ∀ p : DatabasePair d n,
      E.indicator (fun q => likelihoodRatio d n ρ σ q * likelihoodRatio d n ρ 1 q) p ≤
        ((1 - ρ ^ 2) ^ (-((d * σ.fixedPointCount : ℕ) : ℝ)) * C_exp) *
          ∏ C ∈ (Finset.univ.image σ.cycleOrbit).filter (fun C => ¬ C.card = 1),
            cycleLikelihoodProd ρ σ C p := by
    intro p
    have hnonfixed_nn : 0 ≤
        ∏ C ∈ (Finset.univ.image σ.cycleOrbit).filter (fun C => ¬ C.card = 1),
          cycleLikelihoodProd ρ σ C p :=
      Finset.prod_nonneg fun C _ => cycleLikelihoodProd_nonneg ρ σ C p
    by_cases hp : p ∈ E
    · rw [Set.indicator_of_mem hp, likelihoodRatio_mul_id_eq_prod_orbits d n ρ σ p,
        ← Finset.prod_filter_mul_prod_filter_not (Finset.univ.image σ.cycleOrbit)
          (fun C => C.card = 1)]
      refine mul_le_mul_of_nonneg_right ?_ hnonfixed_nn
      have hfix_val : ∀ i ∈ F, σ i = i := fun i hi => Equiv.Perm.mem_fixedPointFinset_iff.mp hi
      have hinvF : ∀ i ∈ F, σ i ∈ F := fun i hi => (hfix_val i hi).symm ▸ hi
      have hF_eq : (∏ C ∈ (Finset.univ.image σ.cycleOrbit).filter (fun C => C.card = 1),
          cycleLikelihoodProd ρ σ C p) = cycleLikelihoodProd ρ σ F p := by
        have hbi :
            ((Finset.univ.image σ.cycleOrbit).filter (fun C => C.card = 1)).biUnion id = F := by
          ext i
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
            true_and, id_eq, F, Equiv.Perm.mem_fixedPointFinset_iff]
          refine ⟨?_, fun hi => ⟨σ.cycleOrbit i,
            ⟨⟨i, rfl⟩, by rw [cycleOrbit_eq_singleton_of_fixed σ hi, Finset.card_singleton]⟩,
            Equiv.Perm.self_mem_cycleOrbit σ i⟩⟩
          rintro ⟨C, ⟨⟨x, rfl⟩, hcard⟩, hi⟩
          obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard
          have hx_mem : x ∈ σ.cycleOrbit x := Equiv.Perm.self_mem_cycleOrbit σ x
          rw [hy, Finset.mem_singleton] at hx_mem hi
          rw [hi, ← hx_mem]
          exact (Equiv.Perm.cycleLength_eq_one_iff σ x).mp
            (by rw [← Equiv.Perm.card_cycleOrbit, hy, Finset.card_singleton])
        conv_rhs => rw [← hbi, cycleLikelihoodProd_apply]
        rw [Finset.prod_biUnion ((pairwiseDisjoint_image_cycleOrbit σ).subset
          (Finset.filter_subset _ _))]
        simp_rw [← cycleLikelihoodProd_apply, id_eq]
      rw [hF_eq, cycleLikelihoodProd_eq_exp_of_invariant hρ σ F hinvF p, ← σ.fixedPointCount_def]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg h1m2.le _)
      rcases hp with ⟨hX, hY, hXY⟩
      have hsum_eq :
          -((∑ i ∈ F, (ρ ^ 2 * vecNormSq (p.1 i) + ρ ^ 2 * vecNormSq (p.2 i) -
              ρ * (vecInner (p.1 i) (p.2 i) + vecInner (p.1 i) (p.2 (σ i))))) / (1 - ρ ^ 2)) =
            -(ρ ^ 2 / (1 - ρ ^ 2)) * (∑ i ∈ F, vecNormSq (p.1 i)) +
              -(ρ ^ 2 / (1 - ρ ^ 2)) * (∑ i ∈ F, vecNormSq (p.2 i)) +
              2 * (|ρ| / (1 - ρ ^ 2)) *
                (Real.sign ρ * ∑ i ∈ F, vecInner (p.1 i) (p.2 i)) := by
        have hinner_sum : ∑ i ∈ F, (vecInner (p.1 i) (p.2 i) + vecInner (p.1 i) (p.2 (σ i))) =
            2 * ∑ i ∈ F, vecInner (p.1 i) (p.2 i) := by
          rw [two_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i hi => by rw [hfix_val i hi]
        have hsign_mul : |ρ| * (Real.sign ρ * ∑ i ∈ F, vecInner (p.1 i) (p.2 i)) =
            ρ * ∑ i ∈ F, vecInner (p.1 i) (p.2 i) := by
          rcases lt_trichotomy ρ 0 with h | rfl | h
          · rw [Real.sign_of_neg h, abs_of_neg h]; ring
          · simp
          · rw [Real.sign_of_pos h, abs_of_pos h]; ring
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hinner_sum]
        have h1ne : 1 - ρ ^ 2 ≠ 0 := h1m2.ne'
        calc
          -((ρ ^ 2 * ∑ i ∈ F, vecNormSq (p.1 i) + ρ ^ 2 * ∑ i ∈ F, vecNormSq (p.2 i) -
              ρ * (2 * ∑ i ∈ F, vecInner (p.1 i) (p.2 i))) / (1 - ρ ^ 2))
            = -(ρ ^ 2 / (1 - ρ ^ 2)) * (∑ i ∈ F, vecNormSq (p.1 i)) +
                -(ρ ^ 2 / (1 - ρ ^ 2)) * (∑ i ∈ F, vecNormSq (p.2 i)) +
                2 * ((ρ * ∑ i ∈ F, vecInner (p.1 i) (p.2 i)) / (1 - ρ ^ 2)) := by
              field_simp; ring
          _ = -(ρ ^ 2 / (1 - ρ ^ 2)) * (∑ i ∈ F, vecNormSq (p.1 i)) +
                -(ρ ^ 2 / (1 - ρ ^ 2)) * (∑ i ∈ F, vecNormSq (p.2 i)) +
                2 * (|ρ| / (1 - ρ ^ 2)) *
                  (Real.sign ρ * ∑ i ∈ F, vecInner (p.1 i) (p.2 i)) := by
              rw [← hsign_mul]; ring
      rw [hsum_eq]
      have hρ2_nn : 0 ≤ ρ ^ 2 / (1 - ρ ^ 2) := div_nonneg (sq_nonneg ρ) h1m2.le
      have habsρ_nn : 0 ≤ |ρ| / (1 - ρ ^ 2) := div_nonneg (abs_nonneg ρ) h1m2.le
      nlinarith
    · rw [Set.indicator_of_notMem hp]
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg h1m2.le _) (Real.exp_nonneg _)) hnonfixed_nn
  set S₂ := (Finset.univ.image σ.cycleOrbit).filter (fun C => ¬ C.card = 1)
  have hS₂_fact := integral_prod_disjoint_cycleOrbits_null d n hρ σ S₂
    ((pairwiseDisjoint_image_cycleOrbit σ).subset (Finset.filter_subset _ _))
    (fun _ hC _ hi => invariant_of_mem_image_cycleOrbit σ (Finset.filter_subset _ _ hC) hi)
  refine (integral_mono ((integrable_likelihoodRatio_mul_id_null d n hρ σ).indicator hmeasE)
    (hS₂_fact.1.const_mul _) hcyc_E).trans ?_
  rw [integral_const_mul, hS₂_fact.2]
  have hS₂_bound : (∏ C ∈ S₂, ∫ p, cycleLikelihoodProd ρ σ C p ∂(nullMeasure d n)) ≤
      (1 - ρ ^ 4) ^ (-((d * (n - σ.fixedPointCount) : ℕ) : ℝ) / 2) := by
    have heq : (∏ C ∈ S₂, ∫ p, cycleLikelihoodProd ρ σ C p ∂(nullMeasure d n)) =
        ∏ C ∈ S₂, (1 - ρ ^ (2 * C.card)) ^ (-(d : ℝ)) := by
      refine Finset.prod_congr rfl fun C hC => ?_
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hC).1
      rw [integral_cycleLikelihood_null_eq d n hρ σ x, Equiv.Perm.card_cycleOrbit]
    rw [heq]; exact prod_nonfixed_cycleOrbits_le d n hρ σ
  refine (mul_le_mul_of_nonneg_left hS₂_bound
    (mul_nonneg (Real.rpow_nonneg h1m2.le _) (Real.exp_nonneg _))).trans_eq ?_
  have hfp_le_n : σ.fixedPointCount ≤ n := by
    simpa [Fintype.card_fin] using σ.fixedPointCount_le_card
  have hexp_eq : -((d * (n - σ.fixedPointCount) : ℕ) : ℝ) / 2 =
      -((d * n : ℕ) : ℝ) / 2 + ((d * σ.fixedPointCount : ℕ) : ℝ) / 2 := by
    rw [Nat.mul_sub, Nat.cast_sub (Nat.mul_le_mul_left d hfp_le_n)]; ring
  rw [hexp_eq, Real.rpow_add h1m4]
  calc (1 - ρ ^ 2) ^ (-((d * σ.fixedPointCount : ℕ) : ℝ)) * C_exp *
          ((1 - ρ ^ 4) ^ (-((d * n : ℕ) : ℝ) / 2) *
            (1 - ρ ^ 4) ^ (((d * σ.fixedPointCount : ℕ) : ℝ) / 2))
      = (1 - ρ ^ 4) ^ (-((d * n : ℕ) : ℝ) / 2) *
          ((1 - ρ ^ 2) ^ (-((d * σ.fixedPointCount : ℕ) : ℝ)) *
            (1 - ρ ^ 4) ^ (((d * σ.fixedPointCount : ℕ) : ℝ) / 2)) * C_exp := by ring
    _ = (1 - ρ ^ 4) ^ (-((d * n : ℕ) : ℝ) / 2) *
          ((1 + ρ ^ 2) / (1 - ρ ^ 2)) ^ (((d * σ.fixedPointCount : ℕ) : ℝ) / 2) * C_exp := by
        rw [rpow_fixedPoint_factor d _ hρ]

/-- Per-`k` exponent in `\psi` of the truncated second-order moment bound (`5-Converse.tex`,
line 73; `app-Converse.tex`, Equation `eq: converse-truncated-second-min`). -/
def psiSecondTerm (d n : ℕ) (ρ : ℝ) (w v : ℕ → ℝ) (k : ℕ) : ℝ :=
  -(((d * n : ℕ) : ℝ) / (2 * k)) * (ρ ^ 4 / (1 - ρ ^ 4)) -
    (d : ℝ) * (ρ ^ 2 / (1 - ρ ^ 2)) +
    (2 * ρ ^ 2 / (1 - ρ ^ 2)) * (w k / k - v k / (k * |ρ|)) +
    Real.log ((k : ℝ) / Real.exp 1)

/-- Defining formula for `psiSecondTerm`. -/
theorem psiSecondTerm_def (d n : ℕ) (ρ : ℝ) (w v : ℕ → ℝ) (k : ℕ) :
    psiSecondTerm d n ρ w v k =
      -(((d * n : ℕ) : ℝ) / (2 * k)) * (ρ ^ 4 / (1 - ρ ^ 4)) -
        (d : ℝ) * (ρ ^ 2 / (1 - ρ ^ 2)) +
        (2 * ρ ^ 2 / (1 - ρ ^ 2)) * (w k / k - v k / (k * |ρ|)) +
        Real.log ((k : ℝ) / Real.exp 1) := by
  rw [psiSecondTerm]

/-- Evaluation of `psiSecondTerm`. -/
@[simp, grind =]
theorem psiSecondTerm_apply (d n : ℕ) (ρ : ℝ) (w v : ℕ → ℝ) (k : ℕ) :
    psiSecondTerm d n ρ w v k =
      -(((d * n : ℕ) : ℝ) / (2 * k)) * (ρ ^ 4 / (1 - ρ ^ 4)) -
        (d : ℝ) * (ρ ^ 2 / (1 - ρ ^ 2)) +
        (2 * ρ ^ 2 / (1 - ρ ^ 2)) * (w k / k - v k / (k * |ρ|)) +
        Real.log ((k : ℝ) / Real.exp 1) := by
  rw [psiSecondTerm]

private lemma cycle_bound_le_exp_rho4 (d n k : ℕ) {ρ : ℝ} (hρ : |ρ| < 1) :
    (1 - ρ ^ 4) ^ (-((d * n : ℕ) : ℝ) / 2) *
        ((1 + ρ ^ 2) / (1 - ρ ^ 2)) ^ (((d * k : ℕ) : ℝ) / 2) ≤
      Real.exp (((d * n : ℕ) : ℝ) / 2 * (ρ ^ 4 / (1 - ρ ^ 4)) +
        ((d * k : ℕ) : ℝ) * (ρ ^ 2 / (1 - ρ ^ 2))) := by
  have h1m2 : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.1 hρ]
  have h1p2 : 0 < 1 + ρ ^ 2 := by positivity
  have h1m4 : 0 < 1 - ρ ^ 4 := by
    rw [show 1 - ρ ^ 4 = (1 - ρ ^ 2) * (1 + ρ ^ 2) by ring]; positivity
  have hquot_pos : 0 < (1 + ρ ^ 2) / (1 - ρ ^ 2) := div_pos h1p2 h1m2
  have hpart1 : (1 - ρ ^ 4) ^ (-((d * n : ℕ) : ℝ) / 2) ≤
      Real.exp (((d * n : ℕ) : ℝ) / 2 * (ρ ^ 4 / (1 - ρ ^ 4))) := by
    have heq : (1 - ρ ^ 4) ^ (-((d * n : ℕ) : ℝ) / 2) =
        Real.exp (((d * n : ℕ) : ℝ) / 2 * Real.log (1 - ρ ^ 4)⁻¹) := by
      rw [Real.rpow_def_of_pos h1m4, Real.log_inv]; congr 1; ring
    rw [heq, Real.exp_le_exp]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr h1m4)
    have hsub_eq : (1 - ρ ^ 4)⁻¹ - 1 = ρ ^ 4 / (1 - ρ ^ 4) := by
      have hne : 1 - ρ ^ 4 ≠ 0 := h1m4.ne'; field_simp; ring
    linarith
  have hpart2 : ((1 + ρ ^ 2) / (1 - ρ ^ 2)) ^ (((d * k : ℕ) : ℝ) / 2) ≤
      Real.exp (((d * k : ℕ) : ℝ) * (ρ ^ 2 / (1 - ρ ^ 2))) := by
    rw [Real.rpow_def_of_pos hquot_pos, Real.exp_le_exp]
    have hlog := Real.log_le_sub_one_of_pos hquot_pos
    have hsub_eq : (1 + ρ ^ 2) / (1 - ρ ^ 2) - 1 = 2 * (ρ ^ 2 / (1 - ρ ^ 2)) := by
      have hne : 1 - ρ ^ 2 ≠ 0 := h1m2.ne'; field_simp; ring
    have hnn : 0 ≤ ((d * k : ℕ) : ℝ) / 2 := by positivity
    calc Real.log ((1 + ρ ^ 2) / (1 - ρ ^ 2)) * (((d * k : ℕ) : ℝ) / 2)
        ≤ (2 * (ρ ^ 2 / (1 - ρ ^ 2))) * (((d * k : ℕ) : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right (by linarith) hnn
      _ = ((d * k : ℕ) : ℝ) * (ρ ^ 2 / (1 - ρ ^ 2)) := by ring
  calc (1 - ρ ^ 4) ^ (-((d * n : ℕ) : ℝ) / 2) *
          ((1 + ρ ^ 2) / (1 - ρ ^ 2)) ^ (((d * k : ℕ) : ℝ) / 2)
      ≤ Real.exp (((d * n : ℕ) : ℝ) / 2 * (ρ ^ 4 / (1 - ρ ^ 4))) *
          Real.exp (((d * k : ℕ) : ℝ) * (ρ ^ 2 / (1 - ρ ^ 2))) :=
        mul_le_mul hpart1 hpart2 (Real.rpow_nonneg hquot_pos.le _) (Real.exp_nonneg _)
    _ = Real.exp (((d * n : ℕ) : ℝ) / 2 * (ρ ^ 4 / (1 - ρ ^ 4)) +
          ((d * k : ℕ) : ℝ) * (ρ ^ 2 / (1 - ρ ^ 2))) := (Real.exp_add _ _).symm

private lemma cycle_bound_le_exp_of_lt_one (d n k : ℕ) {ρ : ℝ} (hρ : |ρ| < 1) :
    (1 - ρ ^ 4) ^ (-((d * n : ℕ) : ℝ) / 2) *
        ((1 + ρ ^ 2) / (1 - ρ ^ 2)) ^ (((d * k : ℕ) : ℝ) / 2) ≤
      Real.exp (((d * n : ℕ) : ℝ) / 2 * (ρ ^ 2 / (1 - ρ ^ 2)) ^ 2 +
        ((d * k : ℕ) : ℝ) * (ρ ^ 2 / (1 - ρ ^ 2))) := by
  have h1m2 : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.1 hρ]
  have hfrac_le : ρ ^ 4 / (1 - ρ ^ 4) ≤ (ρ ^ 2 / (1 - ρ ^ 2)) ^ 2 := by
    rw [div_pow, ← pow_mul]
    refine div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos h1m2) ?_
    have : (1 - ρ ^ 4) - (1 - ρ ^ 2) ^ 2 = 2 * ρ ^ 2 * (1 - ρ ^ 2) := by ring
    have : 0 ≤ 2 * ρ ^ 2 * (1 - ρ ^ 2) := by positivity
    linarith
  refine (cycle_bound_le_exp_rho4 d n k hρ).trans (Real.exp_le_exp.mpr ?_)
  nlinarith [mul_le_mul_of_nonneg_left hfrac_le
    (div_nonneg (Nat.cast_nonneg (d * n)) zero_le_two)]

private lemma wTrunc_sub_vTrunc_term_nonpos (d : ℕ) {k : ℕ} (hk : 1 ≤ k)
    {ρ : ℝ} (hρ : |ρ| < 1) {r s : ℕ → ℝ} (hr : 0 ≤ r k) (hs : 0 ≤ s k) :
    (2 * ρ ^ 2 / (1 - ρ ^ 2)) *
      (wTrunc d r k / k - vTrunc d ρ s k / (k * |ρ|)) ≤ 0 := by
  by_cases hρ0 : ρ = 0
  · subst hρ0; simp
  · have h1m2 : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.1 hρ]
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hρ_pos : 0 < |ρ| := abs_pos.mpr hρ0
    have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
    have hρ_ne : |ρ| ≠ 0 := hρ_pos.ne'
    have hdiff : wTrunc d r k / k - vTrunc d ρ s k / (k * |ρ|) =
        -2 * Real.sqrt d * (r k + 2 * s k) := by
      rw [wTrunc_apply, vTrunc_apply]; field_simp; ring
    rw [hdiff]
    have hcoef_nn : 0 ≤ 2 * ρ ^ 2 / (1 - ρ ^ 2) := div_nonneg (by positivity) h1m2.le
    have hfac_np : -2 * Real.sqrt d * (r k + 2 * s k) ≤ 0 := by
      have : 0 ≤ 2 * Real.sqrt d * (r k + 2 * s k) := by positivity
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos hcoef_nn hfac_np

/-- **Truncated second-order moment bound** (`lemma: truncated-second`, `5-Converse.tex`,
lines 69–73): under the uniform prior `\pi = \mathrm{Unif}(S_n)`, for `1 \le k^*`, `|\rho| < 1`,
nonnegative threshold sequences `r_k, s_k` on `[k^*, n]`, and `\psi > 0` satisfying
`\psi \le \mathrm{psiSecondTerm}(k)` for all `k \in [k^*, n]`,
`\mathbb{E}_0[\tilde{L}^2] \le \exp(\frac{dn}{2}(\frac{\rho^2}{1-\rho^2})^2 +`
`d k^* \frac{\rho^2}{1-\rho^2}) + \frac{e^{-k^* \psi}}{1 - e^{-\psi}}`. -/
theorem truncated_second_moment_le {d n kStar : ℕ} (hkStar : 1 ≤ kStar)
    {ρ : ℝ} (hρ : |ρ| < 1) (r s : ℕ → ℝ)
    (hr : ∀ k ∈ Finset.Icc kStar n, 0 ≤ r k)
    (hs : ∀ k ∈ Finset.Icc kStar n, 0 ≤ s k)
    {ψ : ℝ} (hψ_pos : 0 < ψ)
    (hψ : ∀ k ∈ Finset.Icc kStar n,
      ψ ≤ psiSecondTerm d n ρ (wTrunc d r) (vTrunc d ρ s) k) :
    ∫ p, truncatedLikelihoodRatio d n ρ (uniformPermPMF n) kStar
        (wTrunc d r) (vTrunc d ρ s) p ^ 2 ∂(nullMeasure d n) ≤
      Real.exp (((d * n : ℕ) : ℝ) / 2 * (ρ ^ 2 / (1 - ρ ^ 2)) ^ 2 +
          ((d * kStar : ℕ) : ℝ) * (ρ ^ 2 / (1 - ρ ^ 2))) +
        Real.exp (-(kStar : ℝ) * ψ) / (1 - Real.exp (-ψ)) := by
  have h1m2 : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.1 hρ]
  have hle_bayes :
      ∫ p, truncatedLikelihoodRatio d n ρ (uniformPermPMF n) kStar
          (wTrunc d r) (vTrunc d ρ s) p ^ 2 ∂(nullMeasure d n) ≤
        ∫ p, bayesLikelihoodRatio d n ρ (uniformPermPMF n) p ^ 2 ∂(nullMeasure d n) := by
    refine integral_mono
      (integrable_sq_truncatedLikelihoodRatio_null d n hρ _ kStar
        (wTrunc d r) (vTrunc d ρ s))
      (integrable_bayesLikelihoodRatio_sq_null d n hρ _) fun p => ?_
    exact sq_le_sq.mpr (by
      rw [abs_of_nonneg (truncatedLikelihoodRatio_nonneg d n ρ _ kStar
          (wTrunc d r) (vTrunc d ρ s) p),
        abs_of_nonneg (bayesLikelihoodRatio_nonneg d n ρ _ p)]
      exact truncatedLikelihoodRatio_le_bayesLikelihoodRatio d n ρ _ kStar
        (wTrunc d r) (vTrunc d ρ s) p)
  rw [integral_bayesLikelihoodRatio_sq_uniform_eq d n hρ] at hle_bayes
  refine hle_bayes.trans ?_
  let f : Equiv.Perm (Fin n) → ℝ := fun σ =>
    ∫ p, likelihoodRatio d n ρ σ p * likelihoodRatio d n ρ 1 p ∂(nullMeasure d n)
  let A₁ : Set (Equiv.Perm (Fin n)) := {σ | σ.fixedPointCount ≤ kStar}
  let A₂ : Set (Equiv.Perm (Fin n)) := {σ | kStar < σ.fixedPointCount}
  have hA₁_meas : MeasurableSet A₁ := MeasurableSet.of_discrete
  have hA₂_compl : A₂ = A₁ᶜ := by ext σ; simp [A₁, A₂]
  rw [← integral_add_compl hA₁_meas (Equiv.Perm.integrable_uniformMeasure f), ← hA₂_compl]
  have hpartI :
      ∫ σ in A₁, f σ ∂(Equiv.Perm.uniformMeasure (Fin n)) ≤
        Real.exp (((d * n : ℕ) : ℝ) / 2 * (ρ ^ 2 / (1 - ρ ^ 2)) ^ 2 +
          ((d * kStar : ℕ) : ℝ) * (ρ ^ 2 / (1 - ρ ^ 2))) := by
    set M₁ := Real.exp (((d * n : ℕ) : ℝ) / 2 * (ρ ^ 2 / (1 - ρ ^ 2)) ^ 2 +
      ((d * kStar : ℕ) : ℝ) * (ρ ^ 2 / (1 - ρ ^ 2)))
    have hbound_I : ∀ σ ∈ A₁, f σ ≤ M₁ := by
      intro σ hσ
      refine (integral_likelihoodRatio_mul_id_cycle_bound d n hρ σ).trans
        ((cycle_bound_le_exp_of_lt_one d n σ.fixedPointCount hρ).trans (Real.exp_le_exp.mpr ?_))
      have hdk_le : ((d * σ.fixedPointCount : ℕ) : ℝ) ≤ ((d * kStar : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_le_mul_left d hσ
      have hρ_nn : 0 ≤ ρ ^ 2 / (1 - ρ ^ 2) := div_nonneg (sq_nonneg ρ) h1m2.le
      nlinarith
    calc ∫ σ in A₁, f σ ∂(Equiv.Perm.uniformMeasure (Fin n))
        ≤ ∫ _ in A₁, M₁ ∂(Equiv.Perm.uniformMeasure (Fin n)) :=
          setIntegral_mono_on (Equiv.Perm.integrable_uniformMeasure f).integrableOn
            (integrable_const M₁).integrableOn hA₁_meas hbound_I
      _ = (Equiv.Perm.uniformMeasure (Fin n)).real A₁ * M₁ := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ 1 * M₁ := mul_le_mul_of_nonneg_right measureReal_le_one (Real.exp_nonneg _)
      _ = M₁ := one_mul M₁
  have hpartII :
      ∫ σ in A₂, f σ ∂(Equiv.Perm.uniformMeasure (Fin n)) ≤
        Real.exp (-(kStar : ℝ) * ψ) / (1 - Real.exp (-ψ)) := by
    rw [integral_fintype (Equiv.Perm.integrable_uniformMeasure f).integrableOn]
    have hterm_eq : ∀ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.uniformMeasure (Fin n)).restrict A₂).real {σ} • f σ =
          if σ ∈ A₂ then (Equiv.Perm.uniformMeasure (Fin n)).real {σ} * f σ else 0 := by
      intro σ
      rw [smul_eq_mul, Measure.real, Measure.restrict_apply MeasurableSet.of_discrete]
      by_cases hσ : σ ∈ A₂ <;> simp [hσ, Measure.real, Set.singleton_inter_of_notMem]
    simp_rw [hterm_eq, ← Finset.sum_filter]
    have hmaps : ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ ∈ A₂),
        σ.fixedPointCount ∈ Finset.Icc (kStar + 1) n := by
      intro σ hσ
      have hgt : kStar < σ.fixedPointCount := (Finset.mem_filter.mp hσ).2
      have hfp_le : σ.fixedPointCount ≤ n := by
        simpa [Fintype.card_fin] using σ.fixedPointCount_le_card
      rw [Finset.mem_Icc]; omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hk_bound : ∀ k ∈ Finset.Icc (kStar + 1) n,
        ∑ σ ∈ (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ ∈ A₂)).filter
            (fun σ => σ.fixedPointCount = k),
          (Equiv.Perm.uniformMeasure (Fin n)).real {σ} * f σ ≤
          Real.exp (-(k : ℝ) * ψ) := by
      intro k hk
      obtain ⟨hk_ge, hk_le⟩ := Finset.mem_Icc.mp hk
      have hk_mem : k ∈ Finset.Icc kStar n := Finset.mem_Icc.mpr ⟨by omega, hk_le⟩
      have hk1 : 1 ≤ k := by omega
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
      have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
      set Mk := Real.exp (((d * n : ℕ) : ℝ) / 2 * (ρ ^ 4 / (1 - ρ ^ 4)) +
        ((d * k : ℕ) : ℝ) * (ρ ^ 2 / (1 - ρ ^ 2)))
      have hfib_le :
          ∑ σ ∈ (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ ∈ A₂)).filter
              (fun σ => σ.fixedPointCount = k),
            (Equiv.Perm.uniformMeasure (Fin n)).real {σ} * f σ ≤
          (Equiv.Perm.uniformMeasure (Fin n)).real {σ | σ.fixedPointCount = k} * Mk := by
        have hsub_fib :
            (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ ∈ A₂)).filter
              (fun σ => σ.fixedPointCount = k) ⊆
            Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.fixedPointCount = k) :=
          Finset.filter_subset_filter _ (Finset.filter_subset _ _)
        calc ∑ σ ∈ (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ ∈ A₂)).filter
                (fun σ => σ.fixedPointCount = k),
              (Equiv.Perm.uniformMeasure (Fin n)).real {σ} * f σ
            ≤ ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.fixedPointCount = k),
                (Equiv.Perm.uniformMeasure (Fin n)).real {σ} * f σ := by
              refine Finset.sum_le_sum_of_subset_of_nonneg hsub_fib ?_
              intro σ _ _
              exact mul_nonneg ENNReal.toReal_nonneg (integral_nonneg fun p =>
                mul_nonneg (likelihoodRatio_nonneg d n ρ σ p) (likelihoodRatio_nonneg d n ρ 1 p))
          _ ≤ ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.fixedPointCount = k),
                (Equiv.Perm.uniformMeasure (Fin n)).real {σ} * Mk := by
              refine Finset.sum_le_sum fun σ hσ =>
                mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
              have hfp : σ.fixedPointCount = k := (Finset.mem_filter.mp hσ).2
              dsimp [Mk]; rw [← hfp]
              exact (integral_likelihoodRatio_mul_id_cycle_bound d n hρ σ).trans
                (cycle_bound_le_exp_rho4 d n σ.fixedPointCount hρ)
          _ = (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.fixedPointCount = k),
                (Equiv.Perm.uniformMeasure (Fin n)).real {σ}) * Mk := by
              rw [Finset.sum_mul (s := Finset.univ.filter _)]
          _ = (Equiv.Perm.uniformMeasure (Fin n)).real {σ | σ.fixedPointCount = k} * Mk := by
              congr 1
              rw [← MeasureTheory.measureReal_biUnion_finset
                (fun _ _ _ _ hne => Set.disjoint_singleton.mpr hne)
                (fun _ _ => MeasurableSet.of_discrete)]
              congr 1; ext σ; simp
      have hprob := uniformPerm_fixedPointCount_le_exp_div_pow hk1 hk_le
      have hpow_exp :
          (Real.exp 1 / k) ^ k = Real.exp (-(k : ℝ) * Real.log ((k : ℝ) / Real.exp 1)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity), ← inv_div, Real.log_inv]
        congr 1; ring
      have hwv_np := wTrunc_sub_vTrunc_term_nonpos d hk1 hρ (hr k hk_mem) (hs k hk_mem)
      have hψk := hψ k hk_mem
      rw [psiSecondTerm_apply] at hψk
      have hpsi_le :
          ψ ≤ -(((d * n : ℕ) : ℝ) / (2 * k)) * (ρ ^ 4 / (1 - ρ ^ 4)) -
            (d : ℝ) * (ρ ^ 2 / (1 - ρ ^ 2)) + Real.log ((k : ℝ) / Real.exp 1) := by
        linarith
      calc _ ≤ (Equiv.Perm.uniformMeasure (Fin n)).real {σ | σ.fixedPointCount = k} * Mk :=
            hfib_le
        _ ≤ Real.exp (-(k : ℝ) * Real.log ((k : ℝ) / Real.exp 1)) * Mk :=
            mul_le_mul_of_nonneg_right (hprob.trans_eq hpow_exp) (Real.exp_nonneg _)
        _ = Real.exp (-(k : ℝ) *
              (-(((d * n : ℕ) : ℝ) / (2 * k)) * (ρ ^ 4 / (1 - ρ ^ 4)) -
                (d : ℝ) * (ρ ^ 2 / (1 - ρ ^ 2)) + Real.log ((k : ℝ) / Real.exp 1))) := by
            dsimp [Mk]; rw [← Real.exp_add]; congr 1
            push_cast; field_simp; ring
        _ ≤ Real.exp (-(k : ℝ) * ψ) :=
            Real.exp_le_exp.mpr
              (mul_le_mul_of_nonpos_left hpsi_le (neg_nonpos.mpr (Nat.cast_nonneg k)))
    refine (Finset.sum_le_sum hk_bound).trans ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_left (Nat.le_succ kStar))
      fun _ _ _ => Real.exp_nonneg _).trans ?_
    exact sum_Icc_exp_neg_mul_le kStar n hψ_pos
  linarith

end TruncatedSecondMoment

/-! ### 2. Asymptotic Second-Moment Limit and Detection Converse (`thm:detectionconverse`) -/

section AsymptoticConverse

private lemma minimaxDetectionRisk_zero (d n : ℕ) :
    minimaxDetectionRisk d n 0 = 1 := by
  refine le_antisymm (minimaxDetectionRisk_le_one d n 0) ?_
  rw [minimaxDetectionRisk_def]
  refine le_csInf ⟨detectionRisk 0 (fun _ => false), fun _ => false, measurable_const, rfl⟩ ?_
  rintro r ⟨φ, hφ, rfl⟩
  rw [detectionRisk_def, falseAlarmProb_def]
  have hmd1 : missedDetectionProb 0 (1 : Equiv.Perm (Fin n)) φ ≤
      ⨆ σ : Equiv.Perm (Fin n), missedDetectionProb 0 σ φ := missedDetectionProb_le_ciSup 0 1 φ
  rw [missedDetectionProb_def, altMeasure_zero_eq_nullMeasure] at hmd1
  have hcompl : {p : DatabasePair d n | φ p = false} = {p : DatabasePair d n | φ p = true}ᶜ := by
    ext p; cases φ p <;> simp
  have hmeas_true : MeasurableSet {p : DatabasePair d n | φ p = true} :=
    hφ (measurableSet_singleton true)
  rw [hcompl, MeasureTheory.probReal_compl_eq_one_sub hmeas_true] at hmd1
  linarith

private lemma tendsto_squeeze_zero {f g : ℕ → ℝ}
    (h0 : ∀ᶠ m in Filter.atTop, 0 ≤ f m) (hle : ∀ᶠ m in Filter.atTop, f m ≤ g m)
    (hg : Filter.Tendsto g Filter.atTop (nhds 0)) :
    Filter.Tendsto f Filter.atTop (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg h0 hle

private lemma eventually_kStar_bounds {n : ℕ → ℕ}
    (hn : ∀ᶠ m in Filter.atTop, 169 ≤ n m) :
    ∀ᶠ m in Filter.atTop,
      let k := Nat.floor (13 * Real.sqrt (n m))
      1 ≤ k ∧ k ≤ n m ∧ 12 * Real.sqrt (n m) ≤ (k : ℝ) ∧ (k : ℝ) ≤ 13 * Real.sqrt (n m) := by
  filter_upwards [hn] with m hnm
  have hn_r : (169 : ℝ) ≤ (n m : ℝ) := by exact_mod_cast hnm
  have hsqrt_ge13 : (13 : ℝ) ≤ Real.sqrt (n m) := by
    rw [show (13 : ℝ) = Real.sqrt (13 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have h13_le_n : 13 * Real.sqrt (n m) ≤ (n m : ℝ) := by
    have hsq : (13 * Real.sqrt (n m)) ^ 2 ≤ (n m : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith
    nlinarith [Real.sqrt_nonneg (n m)]
  have hk_gt : 13 * Real.sqrt (n m) - 1 < (Nat.floor (13 * Real.sqrt (n m)) : ℝ) :=
    Nat.sub_one_lt_floor _
  exact ⟨Nat.le_floor (by norm_num; linarith), Nat.floor_le_of_le h13_le_n, by linarith,
    Nat.floor_le (by positivity)⟩

private lemma truncated_first_moment_tendsto_of_params
    {d n : ℕ → ℕ} {ρ : ℕ → ℝ}
    (hd : ∀ᶠ m in Filter.atTop, 1 ≤ d m)
    (hn : ∀ᶠ m in Filter.atTop, 169 ≤ n m)
    (hρ : ∀ᶠ m in Filter.atTop, |ρ m| < 1)
    (hρ_ne : ∀ᶠ m in Filter.atTop, ρ m ≠ 0)
    (hn_tend : Filter.Tendsto n Filter.atTop Filter.atTop) :
    let kStar : ℕ → ℕ := fun m => Nat.floor (13 * Real.sqrt (n m))
    let r : ℕ → ℕ → ℝ := fun m k => Real.sqrt (Real.log (Real.exp 1 * n m / k) + 1)
    let s : ℕ → ℕ → ℝ := fun m k =>
      4 * (Real.log (Real.exp 1 * n m / k) + 1) * max 2 (Real.sqrt (1 - ρ m ^ 2) / |ρ m|)
    Filter.Tendsto
      (fun m => ∫ p : DatabasePair (d m) (n m),
        truncatedLikelihoodRatio (d m) (n m) (ρ m) (uniformPermPMF (n m))
          (kStar m) (wTrunc (d m) (r m)) (vTrunc (d m) (ρ m) (s m)) p
          ∂(nullMeasure (d m) (n m)))
      Filter.atTop (nhds 1) := by
  intro kStar r s
  have hk_bounds := eventually_kStar_bounds hn
  have hk_tend_r : Filter.Tendsto (fun m => (kStar m : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_atTop_mono' Filter.atTop (Filter.Eventually.mono hk_bounds fun _ h => h.2.2.1)
      (Filter.Tendsto.const_mul_atTop (by norm_num)
        (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn_tend)))
  have hk_tend : Filter.Tendsto kStar Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_iff.mp hk_tend_r
  have hL_ev : ∀ᶠ m in Filter.atTop, ∀ k ∈ Finset.Icc (kStar m) (n m),
      0 ≤ Real.log (Real.exp 1 * (n m : ℝ) / (k : ℝ)) := by
    filter_upwards [hk_bounds] with m ⟨hk1, _, _, _⟩ k hk
    obtain ⟨hk_ge, hk_le⟩ := Finset.mem_Icc.mp hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (hk1.trans hk_ge)
    have hk_le_r : (k : ℝ) ≤ (n m : ℝ) := by exact_mod_cast hk_le
    refine Real.log_nonneg ?_; rw [le_div_iff₀ hk_pos, one_mul]
    nlinarith [Real.add_one_le_exp (1 : ℝ)]
  refine truncated_first_moment_tendsto (fun m => uniformPermPMF (n m)) r s zero_lt_one
    hd hρ hρ_ne hk_tend ?_ ?_ ?_
  · filter_upwards [hL_ev] with m hL k hk
    exact Real.sqrt_pos.mpr (by linarith [hL k hk])
  · filter_upwards [hL_ev] with m hL k hk
    have := hL k hk
    have : 0 < max 2 (Real.sqrt (1 - ρ m ^ 2) / |ρ m|) :=
      lt_of_lt_of_le zero_lt_two (le_max_left _ _)
    dsimp [s]; positivity
  · filter_upwards [hd, hρ, hρ_ne, hL_ev] with m hdm hρm hρm_ne hLm k hk
    set L := Real.log (Real.exp 1 * (n m : ℝ) / (k : ℝ))
    have hL : 0 ≤ L := hLm k hk
    refine ⟨?_, ?_⟩
    · rw [psi1Term_apply]; dsimp [r, L]; rw [Real.sq_sqrt (by linarith)]; linarith
    · rw [psi2Term_apply]
      have hd_ge1 : (1 : ℝ) ≤ Real.sqrt (d m) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hdm)
      have habsρ_pos : 0 < |ρ m| := abs_pos.mpr hρm_ne
      have h1mρ_pos : 0 < 1 - ρ m ^ 2 := by nlinarith [abs_lt.1 hρm]
      have hsqrtρ_pos : 0 < Real.sqrt (1 - ρ m ^ 2) := Real.sqrt_pos.mpr h1mρ_pos
      set M := max 2 (Real.sqrt (1 - ρ m ^ 2) / |ρ m|)
      have hM_ge2 : 2 ≤ M := le_max_left _ _
      have h1le : 1 ≤ |ρ m| * M / Real.sqrt (1 - ρ m ^ 2) := by
        rw [le_div_iff₀ hsqrtρ_pos, one_mul, mul_comm]
        exact (div_le_iff₀ habsρ_pos).mp (le_max_right _ _)
      have hs_eq : s m k = 4 * (L + 1) * M := rfl
      have hcoef_pos : 0 < |ρ m| * Real.sqrt (d m) * s m k / 4 := by positivity
      have hL1 : 1 ≤ L + 1 := by linarith
      have hb1 : 2 * L + 1 ≤ (|ρ m| * Real.sqrt (d m) * s m k / 4) * (1 / |ρ m|) := by
        rw [hs_eq, show (|ρ m| * Real.sqrt (d m) * (4 * (L + 1) * M) / 4) * (1 / |ρ m|) =
          Real.sqrt (d m) * (L + 1) * M by field_simp]
        calc 2 * L + 1 ≤ 1 * (L + 1) * 2 := by linarith
          _ ≤ Real.sqrt (d m) * (L + 1) * M := by gcongr
      have hb2 : 2 * L + 1 ≤
          (|ρ m| * Real.sqrt (d m) * s m k / 4) * (2 / Real.sqrt (1 - ρ m ^ 2)) := by
        rw [hs_eq, show (|ρ m| * Real.sqrt (d m) * (4 * (L + 1) * M) / 4) *
            (2 / Real.sqrt (1 - ρ m ^ 2)) =
          2 * Real.sqrt (d m) * (L + 1) * (|ρ m| * M / Real.sqrt (1 - ρ m ^ 2)) by field_simp]
        calc 2 * L + 1 ≤ 2 * 1 * (L + 1) * 1 := by linarith
          _ ≤ 2 * Real.sqrt (d m) * (L + 1) * (|ρ m| * M / Real.sqrt (1 - ρ m ^ 2)) := by gcongr
      have hb3 : 2 * L + 1 ≤
          (|ρ m| * Real.sqrt (d m) * s m k / 4) * (s m k / (|ρ m| * Real.sqrt (d m))) := by
        rw [hs_eq, show (|ρ m| * Real.sqrt (d m) * (4 * (L + 1) * M) / 4) *
            (4 * (L + 1) * M / (|ρ m| * Real.sqrt (d m))) =
          4 * (L + 1) ^ 2 * M ^ 2 by field_simp]
        have hMsq : 4 ≤ M ^ 2 := by nlinarith
        nlinarith [sq_nonneg L]
      have hb4 : 2 * L + 1 ≤
          (|ρ m| * Real.sqrt (d m) * s m k / 4) *
            (4 * |ρ m| * s m k / ((1 - ρ m ^ 2) * Real.sqrt (d m))) := by
        rw [hs_eq]
        have hsq_r : Real.sqrt (1 - ρ m ^ 2) ^ 2 = 1 - ρ m ^ 2 := Real.sq_sqrt h1mρ_pos.le
        have hcalc : (|ρ m| * Real.sqrt (d m) * (4 * (L + 1) * M) / 4) *
            (4 * |ρ m| * (4 * (L + 1) * M) / ((1 - ρ m ^ 2) * Real.sqrt (d m))) =
          16 * (L + 1) ^ 2 * (|ρ m| * M / Real.sqrt (1 - ρ m ^ 2)) ^ 2 := by
          field_simp; rw [hsq_r]; ring
        rw [hcalc]
        have h1sq : 1 ≤ (|ρ m| * M / Real.sqrt (1 - ρ m ^ 2)) ^ 2 := by nlinarith
        nlinarith [sq_nonneg L]
      have hmin_ge : 2 * L + 1 ≤
          (|ρ m| * Real.sqrt (d m) * s m k / 4) *
            min (1 / |ρ m|) (min (2 / Real.sqrt (1 - ρ m ^ 2))
              (min (s m k / (|ρ m| * Real.sqrt (d m)))
                (4 * |ρ m| * s m k / ((1 - ρ m ^ 2) * Real.sqrt (d m))))) := by
        simp only [mul_min_of_nonneg _ _ hcoef_pos.le]
        exact le_min hb1 (le_min hb2 (le_min hb3 hb4))
      linarith

private lemma psiSecondTerm_ge_one_pointwise
    {d n k : ℕ} {ρ : ℝ} (r s : ℕ → ℝ)
    (hd : 1 ≤ d) (hn : 169 ≤ n) (hk1 : 1 ≤ k)
    (hk_ge : 12 * Real.sqrt n ≤ (k : ℝ))
    (hsm : (d : ℝ) * Real.sqrt n * ρ ^ 2 < (1 / 1200 : ℝ) ^ 2)
    (hr_nn : 0 ≤ r k) (hs_nn : 0 ≤ s k)
    (hrs_le : ρ ≠ 0 → r k + 2 * s k ≤ 34 * Real.sqrt (Real.sqrt n) / |ρ|) :
    1 ≤ psiSecondTerm d n ρ (wTrunc d r) (vTrunc d ρ s) k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hn_r : (169 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqrt_ge13 : (13 : ℝ) ≤ Real.sqrt n := by
    rw [show (13 : ℝ) = Real.sqrt (13 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hlog_ge2 : 2 ≤ Real.log ((k : ℝ) / Real.exp 1) := by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ (Real.exp_pos 1), ← Real.exp_add]
    have hexp3 : Real.exp ((2 : ℝ) + 1) = Real.exp 1 ^ 3 := by
      rw [show (2 : ℝ) + 1 = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have hsq : Real.exp 1 ^ 2 < 9 := by nlinarith [Real.exp_pos 1]
    have hcube : Real.exp 1 ^ 3 < 27 := by nlinarith [Real.exp_pos 1]
    linarith
  by_cases hρ0 : ρ = 0
  · rw [psiSecondTerm_apply, hρ0]; simp; linarith
  · have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hρsq_le : ρ ^ 2 ≤ (d : ℝ) * Real.sqrt n * ρ ^ 2 := by
      calc ρ ^ 2 = 1 * 1 * ρ ^ 2 := by ring
        _ ≤ (d : ℝ) * Real.sqrt n * ρ ^ 2 := by
          have : (1 : ℝ) ≤ Real.sqrt n := by linarith
          gcongr
    have hρsq_half : ρ ^ 2 ≤ 1 / 2 := by linarith [show (1 / 1200 : ℝ) ^ 2 < 1 / 2 by norm_num]
    have h1m2_ge : 1 / 2 ≤ 1 - ρ ^ 2 := by linarith
    have h1m4_ge : 1 / 2 ≤ 1 - ρ ^ 4 := by
      have : ρ ^ 4 ≤ ρ ^ 2 := by nlinarith [sq_nonneg ρ]
      linarith
    have hterm1 : (((d * n : ℕ) : ℝ) / (2 * k)) * (ρ ^ 4 / (1 - ρ ^ 4)) ≤ 1 / 4 := by
      have h1 : ρ ^ 4 / (1 - ρ ^ 4) ≤ 2 * ρ ^ 4 := by
        rw [div_le_iff₀ (by linarith)]
        calc ρ ^ 4 = 2 * ρ ^ 4 * (1 / 2) := by ring
          _ ≤ 2 * ρ ^ 4 * (1 - ρ ^ 4) := mul_le_mul_of_nonneg_left h1m4_ge (by positivity)
      have h2 : ((d * n : ℕ) : ℝ) / (2 * k) ≤ (d : ℝ) * Real.sqrt n := by
        rw [Nat.cast_mul, div_le_iff₀ (by positivity)]
        have hnk : (n : ℝ) ≤ 2 * (k : ℝ) * Real.sqrt n := by
          calc (n : ℝ) = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt (by positivity)).symm
            _ ≤ (2 * (k : ℝ)) * Real.sqrt n :=
                mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
        calc (d : ℝ) * (n : ℝ) ≤ (d : ℝ) * (2 * (k : ℝ) * Real.sqrt n) :=
              mul_le_mul_of_nonneg_left hnk (Nat.cast_nonneg _)
          _ = (d : ℝ) * Real.sqrt n * (2 * (k : ℝ)) := by ring
      calc (((d * n : ℕ) : ℝ) / (2 * k)) * (ρ ^ 4 / (1 - ρ ^ 4))
          ≤ ((d : ℝ) * Real.sqrt n) * (2 * ρ ^ 4) :=
            mul_le_mul h2 h1 (div_nonneg (by positivity) (by linarith)) (by positivity)
        _ = 2 * ((d : ℝ) * Real.sqrt n * ρ ^ 2) * ρ ^ 2 := by ring
        _ ≤ 2 * (1 / 1200 : ℝ) ^ 2 * (1 / 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsm.le zero_le_two) hρsq_half
              (sq_nonneg ρ) (by norm_num)
        _ ≤ 1 / 4 := by norm_num
    have hterm2 : (d : ℝ) * (ρ ^ 2 / (1 - ρ ^ 2)) ≤ 1 / 4 := by
      have h1 : ρ ^ 2 / (1 - ρ ^ 2) ≤ 2 * ρ ^ 2 := by
        rw [div_le_iff₀ (by linarith)]
        calc ρ ^ 2 = 2 * ρ ^ 2 * (1 / 2) := by ring
          _ ≤ 2 * ρ ^ 2 * (1 - ρ ^ 2) := mul_le_mul_of_nonneg_left h1m2_ge (by positivity)
      have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) d)
      have h3 : (d : ℝ) * ρ ^ 2 ≤ (d : ℝ) * Real.sqrt n * ρ ^ 2 := by
        calc (d : ℝ) * ρ ^ 2 = (d : ℝ) * 1 * ρ ^ 2 := by ring
          _ ≤ (d : ℝ) * Real.sqrt n * ρ ^ 2 := by
            have : (1 : ℝ) ≤ Real.sqrt n := by linarith
            gcongr
      linarith [show (1 / 1200 : ℝ) ^ 2 < 1 / 8 by norm_num]
    set u := Real.sqrt (Real.sqrt n)
    have hu_sq : u ^ 2 = Real.sqrt n := Real.sq_sqrt (by positivity)
    have habsρ_pos : 0 < |ρ| := abs_pos.mpr hρ0
    have hdiff_eq :
        wTrunc d r k / k - vTrunc d ρ s k / (k * |ρ|) =
          -2 * Real.sqrt d * (r k + 2 * s k) := by
      have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
      have hρ_ne : |ρ| ≠ 0 := habsρ_pos.ne'
      rw [wTrunc_apply, vTrunc_apply]; field_simp; ring
    have hprod_small : |ρ| * Real.sqrt d * u ≤ 1 / 1200 := by
      have hsq : (|ρ| * Real.sqrt d * u) ^ 2 ≤ (1 / 1200 : ℝ) ^ 2 := by
        calc (|ρ| * Real.sqrt d * u) ^ 2
            = (d : ℝ) * u ^ 2 * |ρ| ^ 2 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; ring
          _ = (d : ℝ) * Real.sqrt n * ρ ^ 2 := by rw [hu_sq, sq_abs]
          _ ≤ (1 / 1200 : ℝ) ^ 2 := hsm.le
      exact (abs_le_of_sq_le_sq' hsq (by norm_num)).2
    have hterm3 :
        -(1 / 2 : ℝ) ≤
          (2 * ρ ^ 2 / (1 - ρ ^ 2)) *
            (wTrunc d r k / k - vTrunc d ρ s k / (k * |ρ|)) := by
      rw [hdiff_eq]
      have hcoef_le : 2 * ρ ^ 2 / (1 - ρ ^ 2) ≤ 4 * |ρ| ^ 2 := by
        rw [sq_abs, div_le_iff₀ (by linarith)]
        calc 2 * ρ ^ 2 = 4 * ρ ^ 2 * (1 / 2) := by ring
          _ ≤ 4 * ρ ^ 2 * (1 - ρ ^ 2) := mul_le_mul_of_nonneg_left h1m2_ge (by positivity)
      have hub :
          (2 * ρ ^ 2 / (1 - ρ ^ 2)) * (2 * Real.sqrt d * (r k + 2 * s k)) ≤ 1 / 2 := by
        calc (2 * ρ ^ 2 / (1 - ρ ^ 2)) * (2 * Real.sqrt d * (r k + 2 * s k))
            ≤ (4 * |ρ| ^ 2) * (2 * Real.sqrt d * (34 * u / |ρ|)) :=
              mul_le_mul hcoef_le
                (mul_le_mul_of_nonneg_left (hrs_le hρ0) (by positivity))
                (by positivity) (by positivity)
          _ = 272 * (|ρ| * Real.sqrt d * u) := by
              have hρ_ne : |ρ| ≠ 0 := habsρ_pos.ne'; field_simp; ring
          _ ≤ 272 * (1 / 1200) := mul_le_mul_of_nonneg_left hprod_small (by norm_num)
          _ ≤ 1 / 2 := by norm_num
      rw [show (2 * ρ ^ 2 / (1 - ρ ^ 2)) * (-2 * Real.sqrt d * (r k + 2 * s k)) =
            -((2 * ρ ^ 2 / (1 - ρ ^ 2)) * (2 * Real.sqrt d * (r k + 2 * s k))) by ring]
      exact neg_le_neg hub
    rw [psiSecondTerm_apply]
    calc (1 : ℝ) = -(1 / 4) - (1 / 4) + -(1 / 2) + 2 := by norm_num
      _ ≤ -((((d * n : ℕ) : ℝ) / (2 * k)) * (ρ ^ 4 / (1 - ρ ^ 4))) -
            (d : ℝ) * (ρ ^ 2 / (1 - ρ ^ 2)) +
            (2 * ρ ^ 2 / (1 - ρ ^ 2)) *
              (wTrunc d r k / k - vTrunc d ρ s k / (k * |ρ|)) +
            Real.log ((k : ℝ) / Real.exp 1) :=
          add_le_add (add_le_add (sub_le_sub (neg_le_neg hterm1) hterm2) hterm3) hlog_ge2
      _ = -(((d * n : ℕ) : ℝ) / (2 * k)) * (ρ ^ 4 / (1 - ρ ^ 4)) -
            (d : ℝ) * (ρ ^ 2 / (1 - ρ ^ 2)) +
            (2 * ρ ^ 2 / (1 - ρ ^ 2)) *
              (wTrunc d r k / k - vTrunc d ρ s k / (k * |ρ|)) +
            Real.log ((k : ℝ) / Real.exp 1) := by ring

private lemma psiSecondTerm_eventually_ge_one
    {d n : ℕ → ℕ} {ρ : ℕ → ℝ}
    (hd : ∀ᶠ m in Filter.atTop, 1 ≤ d m)
    (hn : ∀ᶠ m in Filter.atTop, 169 ≤ n m)
    (hρ : ∀ᶠ m in Filter.atTop, |ρ m| < 1)
    (htend : Filter.Tendsto (fun m => (d m : ℝ) * Real.sqrt (n m) * ρ m ^ 2)
      Filter.atTop (nhds 0)) :
    let kStar : ℕ → ℕ := fun m => Nat.floor (13 * Real.sqrt (n m))
    let r : ℕ → ℕ → ℝ := fun m k => Real.sqrt (Real.log (Real.exp 1 * n m / k) + 1)
    let s : ℕ → ℕ → ℝ := fun m k =>
      4 * (Real.log (Real.exp 1 * n m / k) + 1) * max 2 (Real.sqrt (1 - ρ m ^ 2) / |ρ m|)
    ∀ᶠ m in Filter.atTop, ∀ k ∈ Finset.Icc (kStar m) (n m),
      1 ≤ psiSecondTerm (d m) (n m) (ρ m) (wTrunc (d m) (r m)) (vTrunc (d m) (ρ m) (s m)) k := by
  intro kStar r s
  have hk_bounds := eventually_kStar_bounds hn
  have hsmall : ∀ᶠ m in Filter.atTop,
      (d m : ℝ) * Real.sqrt (n m) * ρ m ^ 2 < (1 / 1200 : ℝ) ^ 2 :=
    htend.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hd, hn, hρ, hk_bounds, hsmall] with m hdm hnm hρm ⟨hk1, _, hk_ge12, _⟩ hsm
  intro k hk
  obtain ⟨hk_ge, hk_le⟩ := Finset.mem_Icc.mp hk
  have hk1' : 1 ≤ k := hk1.trans hk_ge
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1'
  have hk_ge_r : 12 * Real.sqrt (n m) ≤ (k : ℝ) := hk_ge12.trans (by exact_mod_cast hk_ge)
  have hn_pos : (0 : ℝ) < n m := by exact_mod_cast (by omega : 0 < n m)
  set u := Real.sqrt (Real.sqrt (n m))
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hn_pos)
  have hu_sq : u ^ 2 = Real.sqrt (n m) := Real.sq_sqrt (Real.sqrt_nonneg _)
  set L := Real.log (Real.exp 1 * (n m : ℝ) / (k : ℝ))
  have hL_nn : 0 ≤ L := by
    have hk_le_r : (k : ℝ) ≤ (n m : ℝ) := by exact_mod_cast hk_le
    refine Real.log_nonneg ?_; rw [le_div_iff₀ hk_pos, one_mul]
    nlinarith [Real.add_one_le_exp (1 : ℝ)]
  have hs_nn : 0 ≤ s m k := by
    have : 0 < max 2 (Real.sqrt (1 - ρ m ^ 2) / |ρ m|) :=
      lt_of_lt_of_le zero_lt_two (le_max_left _ _)
    dsimp [s]; positivity
  refine psiSecondTerm_ge_one_pointwise (r m) (s m) hdm hnm hk1' hk_ge_r hsm
    (Real.sqrt_nonneg _) hs_nn fun hρ0 => ?_
  have hL1_le : L + 1 ≤ 2 * u := by
    have hquot_le : Real.exp 1 * (n m : ℝ) / (k : ℝ) ≤ u ^ 2 := by
      rw [hu_sq, div_le_iff₀ hk_pos]
      have he3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have hnsq : (n m : ℝ) = Real.sqrt (n m) ^ 2 := (Real.sq_sqrt hn_pos.le).symm
      nlinarith [Real.sqrt_nonneg (n m)]
    have h1 : L ≤ Real.log (u ^ 2) :=
      Real.log_le_log (div_pos (by positivity) hk_pos) hquot_le
    rw [Real.log_pow, Nat.cast_ofNat] at h1
    linarith [Real.log_le_sub_one_of_pos hu_pos]
  have habsρ_pos : 0 < |ρ m| := abs_pos.mpr hρ0
  have habsρ_le1 : |ρ m| ≤ 1 := hρm.le
  have hM_le : max 2 (Real.sqrt (1 - ρ m ^ 2) / |ρ m|) ≤ 2 / |ρ m| := by
    refine max_le ?_ ?_
    · rw [le_div_iff₀ habsρ_pos]; linarith
    · refine div_le_div_of_nonneg_right ?_ habsρ_pos.le
      have : Real.sqrt (1 - ρ m ^ 2) ≤ Real.sqrt 1 :=
        Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (ρ m)])
      linarith [Real.sqrt_one]
  have hr_le : r m k ≤ (L + 1) / |ρ m| := by
    have hr_sq : r m k ≤ L + 1 := by
      dsimp [r, L]
      nlinarith [Real.sq_sqrt (by linarith : 0 ≤ L + 1), Real.sqrt_nonneg (L + 1),
        sq_nonneg (Real.sqrt (L + 1) - 1)]
    refine hr_sq.trans ?_
    rw [le_div_iff₀ habsρ_pos]; nlinarith
  have hs_le : s m k ≤ 8 * (L + 1) / |ρ m| := by
    dsimp [s]
    calc 4 * (L + 1) * max 2 (Real.sqrt (1 - ρ m ^ 2) / |ρ m|)
        ≤ 4 * (L + 1) * (2 / |ρ m|) := mul_le_mul_of_nonneg_left hM_le (by linarith)
      _ = 8 * (L + 1) / |ρ m| := by ring
  calc r m k + 2 * s m k
      ≤ (L + 1) / |ρ m| + 2 * (8 * (L + 1) / |ρ m|) :=
        add_le_add hr_le (mul_le_mul_of_nonneg_left hs_le zero_le_two)
    _ = 17 * (L + 1) / |ρ m| := by ring
    _ ≤ 17 * (2 * u) / |ρ m| :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL1_le (by norm_num)) habsρ_pos.le
    _ = 34 * u / |ρ m| := by ring

private lemma truncated_second_moment_eventually_le_one_tendsto
    {d n : ℕ → ℕ} {ρ : ℕ → ℝ}
    (hd : ∀ᶠ m in Filter.atTop, 1 ≤ d m)
    (hn : ∀ᶠ m in Filter.atTop, 169 ≤ n m)
    (hρ : ∀ᶠ m in Filter.atTop, |ρ m| < 1)
    (hn_tend : Filter.Tendsto n Filter.atTop Filter.atTop)
    (htend : Filter.Tendsto (fun m => (d m : ℝ) * Real.sqrt (n m) * ρ m ^ 2)
      Filter.atTop (nhds 0)) :
    let kStar : ℕ → ℕ := fun m => Nat.floor (13 * Real.sqrt (n m))
    let r : ℕ → ℕ → ℝ := fun m k => Real.sqrt (Real.log (Real.exp 1 * n m / k) + 1)
    let s : ℕ → ℕ → ℝ := fun m k =>
      4 * (Real.log (Real.exp 1 * n m / k) + 1) * max 2 (Real.sqrt (1 - ρ m ^ 2) / |ρ m|)
    ∃ U : ℕ → ℝ,
      (∀ᶠ m in Filter.atTop,
        (∫ p : DatabasePair (d m) (n m),
          truncatedLikelihoodRatio (d m) (n m) (ρ m) (uniformPermPMF (n m))
            (kStar m) (wTrunc (d m) (r m)) (vTrunc (d m) (ρ m) (s m)) p ^ 2
            ∂(nullMeasure (d m) (n m))) ≤ U m) ∧
      Filter.Tendsto U Filter.atTop (nhds 1) := by
  intro kStar r s
  have hk_bounds := eventually_kStar_bounds hn
  have hψ_ge1 := psiSecondTerm_eventually_ge_one hd hn hρ htend
  have hsmall : ∀ᶠ m in Filter.atTop, (d m : ℝ) * Real.sqrt (n m) * ρ m ^ 2 < 1 / 4 :=
    htend.eventually (gt_mem_nhds (by norm_num))
  have hρsq_half : ∀ᶠ m in Filter.atTop, ρ m ^ 2 ≤ 1 / 2 := by
    filter_upwards [hd, hn, hsmall] with m hdm hnm hsm
    have hdm1 : (1 : ℝ) ≤ (d m : ℝ) := by exact_mod_cast hdm
    have hnm1 : (1 : ℝ) ≤ Real.sqrt (n m) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ n m))
    have h1 : ρ m ^ 2 ≤ (d m : ℝ) * Real.sqrt (n m) * ρ m ^ 2 := by
      calc ρ m ^ 2 = 1 * 1 * ρ m ^ 2 := by ring
        _ ≤ (d m : ℝ) * Real.sqrt (n m) * ρ m ^ 2 := by gcongr
    linarith
  have hdiv_two : ∀ᶠ m in Filter.atTop, ρ m ^ 2 / (1 - ρ m ^ 2) ≤ 2 * ρ m ^ 2 := by
    filter_upwards [hρsq_half] with m hhalf
    rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg (ρ m)]
  refine ⟨fun m =>
    Real.exp (((d m * n m : ℕ) : ℝ) / 2 * (ρ m ^ 2 / (1 - ρ m ^ 2)) ^ 2 +
        ((d m * kStar m : ℕ) : ℝ) * (ρ m ^ 2 / (1 - ρ m ^ 2))) +
      Real.exp (-(kStar m : ℝ) * 1) / (1 - Real.exp (-1)), ?_, ?_⟩
  · filter_upwards [hk_bounds, hρ, hψ_ge1] with m ⟨hk1, _, _, _⟩ hρm hψm
    have hL_nn : ∀ k ∈ Finset.Icc (kStar m) (n m),
        0 ≤ Real.log (Real.exp 1 * (n m : ℝ) / (k : ℝ)) := by
      intro k hk
      obtain ⟨hk_ge, hk_le⟩ := Finset.mem_Icc.mp hk
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (hk1.trans hk_ge)
      have hk_le_r : (k : ℝ) ≤ (n m : ℝ) := by exact_mod_cast hk_le
      refine Real.log_nonneg ?_; rw [le_div_iff₀ hk_pos, one_mul]
      nlinarith [Real.add_one_le_exp (1 : ℝ)]
    have hs_nn : ∀ k ∈ Finset.Icc (kStar m) (n m), 0 ≤ s m k := fun k hk => by
      have := hL_nn k hk
      have : 0 < max 2 (Real.sqrt (1 - ρ m ^ 2) / |ρ m|) :=
        lt_of_lt_of_le zero_lt_two (le_max_left _ _)
      dsimp [s]; positivity
    exact truncated_second_moment_le hk1 hρm (r m) (s m)
      (fun _ _ => Real.sqrt_nonneg _) hs_nn zero_lt_one hψm
  · have htermA_tend : Filter.Tendsto
        (fun m => ((d m * n m : ℕ) : ℝ) / 2 * (ρ m ^ 2 / (1 - ρ m ^ 2)) ^ 2)
        Filter.atTop (nhds 0) := by
      refine tendsto_squeeze_zero ?_ ?_ (by simpa using (htend.pow 2).const_mul 2)
      · filter_upwards [hρsq_half] with m hhalf
        have : 0 ≤ ρ m ^ 2 / (1 - ρ m ^ 2) := div_nonneg (sq_nonneg _) (by linarith)
        positivity
      · filter_upwards [hd, hρsq_half, hdiv_two] with m hdm hhalf hdiv
        have hdm1 : (1 : ℝ) ≤ (d m : ℝ) := by exact_mod_cast hdm
        have hdiv_nn : 0 ≤ ρ m ^ 2 / (1 - ρ m ^ 2) := div_nonneg (sq_nonneg _) (by linarith)
        have hsq_le : (ρ m ^ 2 / (1 - ρ m ^ 2)) ^ 2 ≤ 4 * ρ m ^ 4 := by nlinarith
        have hnsq : (n m : ℝ) = Real.sqrt (n m) ^ 2 :=
          (Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (n m))).symm
        calc ((d m * n m : ℕ) : ℝ) / 2 * (ρ m ^ 2 / (1 - ρ m ^ 2)) ^ 2
            = ((d m : ℝ) * Real.sqrt (n m) ^ 2 / 2) * (ρ m ^ 2 / (1 - ρ m ^ 2)) ^ 2 := by
              rw [Nat.cast_mul]; conv_lhs => rw [hnsq]
          _ ≤ ((d m : ℝ) * Real.sqrt (n m) ^ 2 / 2) * (4 * ρ m ^ 4) :=
              mul_le_mul_of_nonneg_left hsq_le (by positivity)
          _ = 2 * ((d m : ℝ) * Real.sqrt (n m) ^ 2 * ρ m ^ 4) := by ring
          _ ≤ 2 * ((d m : ℝ) * Real.sqrt (n m) * ρ m ^ 2) ^ 2 := by
              have hdiff : ((d m : ℝ) * Real.sqrt (n m) * ρ m ^ 2) ^ 2 -
                  (d m : ℝ) * Real.sqrt (n m) ^ 2 * ρ m ^ 4 =
                  (d m : ℝ) * ((d m : ℝ) - 1) * Real.sqrt (n m) ^ 2 * ρ m ^ 4 := by ring
              have hnn : 0 ≤ (d m : ℝ) * ((d m : ℝ) - 1) * Real.sqrt (n m) ^ 2 * ρ m ^ 4 := by
                have : 0 ≤ (d m : ℝ) - 1 := by linarith
                positivity
              linarith
    have htermB_tend : Filter.Tendsto
        (fun m => ((d m * kStar m : ℕ) : ℝ) * (ρ m ^ 2 / (1 - ρ m ^ 2)))
        Filter.atTop (nhds 0) := by
      refine tendsto_squeeze_zero ?_ ?_ (by simpa using htend.const_mul 26)
      · filter_upwards [hρsq_half] with m hhalf
        have : 0 ≤ ρ m ^ 2 / (1 - ρ m ^ 2) := div_nonneg (sq_nonneg _) (by linarith)
        positivity
      · filter_upwards [hk_bounds, hρsq_half, hdiv_two] with m ⟨_, _, _, hk_le⟩ hhalf hdiv
        have hdiv_nn : 0 ≤ ρ m ^ 2 / (1 - ρ m ^ 2) := div_nonneg (sq_nonneg _) (by linarith)
        rw [Nat.cast_mul]
        calc (d m : ℝ) * (kStar m : ℝ) * (ρ m ^ 2 / (1 - ρ m ^ 2))
            ≤ (d m : ℝ) * (13 * Real.sqrt (n m)) * (2 * ρ m ^ 2) := by gcongr
          _ = 26 * ((d m : ℝ) * Real.sqrt (n m) * ρ m ^ 2) := by ring
    have hk_tend : Filter.Tendsto (fun m => (kStar m : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_atTop_mono' Filter.atTop (Filter.Eventually.mono hk_bounds fun _ h => h.2.2.1)
        (Filter.Tendsto.const_mul_atTop (by norm_num)
          (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn_tend)))
    have htail_tend : Filter.Tendsto
        (fun m => Real.exp (-(kStar m : ℝ) * 1) / (1 - Real.exp (-1)))
        Filter.atTop (nhds 0) := by
      have hneg : Filter.Tendsto (fun m => -(kStar m : ℝ) * 1) Filter.atTop Filter.atBot := by
        simpa [Function.comp_def] using tendsto_neg_atTop_atBot.comp hk_tend
      simpa using (Real.tendsto_exp_atBot.comp hneg).div_const (1 - Real.exp (-1))
    have he1 : Filter.Tendsto
        (fun m => Real.exp (((d m * n m : ℕ) : ℝ) / 2 * (ρ m ^ 2 / (1 - ρ m ^ 2)) ^ 2 +
          ((d m * kStar m : ℕ) : ℝ) * (ρ m ^ 2 / (1 - ρ m ^ 2))))
        Filter.atTop (nhds 1) := by
      simpa [Function.comp_def] using
        Real.continuous_exp.continuousAt.tendsto.comp (htermA_tend.add htermB_tend)
    simpa using he1.add htail_tend

/-- **Asymptotic truncated second-order moment convergence** (`lemma: truncated-second`,
`5-Converse.tex`, lines 74–76): choosing `k^*_m = \lfloor 13 \sqrt{n_m} \rfloor`, if
`d_m \ge 1`, `0 < |\rho_m| < 1`, `n_m \to \infty`, and `d_m \sqrt{n_m} \rho_m^2 \to 0`, then
`\mathbb{E}_0[\tilde{L}^2] \to 1`. -/
theorem truncated_second_moment_tendsto
    {d n : ℕ → ℕ} {ρ : ℕ → ℝ}
    (hd : ∀ᶠ m in Filter.atTop, 1 ≤ d m)
    (hρ : ∀ᶠ m in Filter.atTop, |ρ m| < 1)
    (hρ_ne : ∀ᶠ m in Filter.atTop, ρ m ≠ 0)
    (hn_tend : Filter.Tendsto n Filter.atTop Filter.atTop)
    (htend : Filter.Tendsto (fun m => (d m : ℝ) * Real.sqrt (n m) * ρ m ^ 2)
      Filter.atTop (nhds 0)) :
    let kStar : ℕ → ℕ := fun m => Nat.floor (13 * Real.sqrt (n m))
    let r : ℕ → ℕ → ℝ := fun m k => Real.sqrt (Real.log (Real.exp 1 * n m / k) + 1)
    let s : ℕ → ℕ → ℝ := fun m k =>
      4 * (Real.log (Real.exp 1 * n m / k) + 1) * max 2 (Real.sqrt (1 - ρ m ^ 2) / |ρ m|)
    Filter.Tendsto
      (fun m => ∫ p : DatabasePair (d m) (n m),
        truncatedLikelihoodRatio (d m) (n m) (ρ m) (uniformPermPMF (n m))
          (kStar m) (wTrunc (d m) (r m)) (vTrunc (d m) (ρ m) (s m)) p ^ 2
          ∂(nullMeasure (d m) (n m)))
      Filter.atTop (nhds 1) := by
  intro kStar r s
  have hn169 : ∀ᶠ m in Filter.atTop, 169 ≤ n m :=
    hn_tend.eventually (Filter.eventually_ge_atTop 169)
  have hm1 := truncated_first_moment_tendsto_of_params hd hn169 hρ hρ_ne hn_tend
  obtain ⟨U, hU_ge, hU_tend⟩ :=
    truncated_second_moment_eventually_le_one_tendsto hd hn169 hρ hn_tend htend
  have hsq_ge : ∀ᶠ m in Filter.atTop,
      (∫ p : DatabasePair (d m) (n m),
        truncatedLikelihoodRatio (d m) (n m) (ρ m) (uniformPermPMF (n m))
          (kStar m) (wTrunc (d m) (r m)) (vTrunc (d m) (ρ m) (s m)) p
          ∂(nullMeasure (d m) (n m))) ^ 2 ≤
      ∫ p : DatabasePair (d m) (n m),
        truncatedLikelihoodRatio (d m) (n m) (ρ m) (uniformPermPMF (n m))
          (kStar m) (wTrunc (d m) (r m)) (vTrunc (d m) (ρ m) (s m)) p ^ 2
          ∂(nullMeasure (d m) (n m)) := by
    filter_upwards [hρ] with m hρm
    set f := truncatedLikelihoodRatio (d m) (n m) (ρ m) (uniformPermPMF (n m))
      (kStar m) (wTrunc (d m) (r m)) (vTrunc (d m) (ρ m) (s m))
    have hf : Integrable f (nullMeasure (d m) (n m)) :=
      integrable_truncatedLikelihoodRatio_null (d m) (n m) hρm (uniformPermPMF (n m))
        (kStar m) (wTrunc (d m) (r m)) (vTrunc (d m) (ρ m) (s m))
    have hf2 : Integrable (fun p => f p ^ 2) (nullMeasure (d m) (n m)) :=
      integrable_sq_truncatedLikelihoodRatio_null (d m) (n m) hρm (uniformPermPMF (n m))
        (kStar m) (wTrunc (d m) (r m)) (vTrunc (d m) (ρ m) (s m))
    set c : ℝ := ∫ p, f p ∂(nullMeasure (d m) (n m))
    have hsub : Integrable (fun p => f p ^ 2 - 2 * c * f p) (nullMeasure (d m) (n m)) :=
      hf2.sub (hf.const_mul (2 * c))
    have h_nn : 0 ≤ ∫ p, (f p - c) ^ 2 ∂(nullMeasure (d m) (n m)) :=
      integral_nonneg fun _ => sq_nonneg _
    have heq : (fun p => (f p - c) ^ 2) = fun p => f p ^ 2 - 2 * c * f p + c ^ 2 := by
      ext p; ring
    rw [heq, integral_add hsub (integrable_const (c ^ 2)),
      integral_sub hf2 (hf.const_mul (2 * c)), integral_const_mul, integral_const,
      probReal_univ, smul_eq_mul, one_mul] at h_nn
    change 0 ≤ ∫ p, f p ^ 2 ∂(nullMeasure (d m) (n m)) - 2 * c * c + c ^ 2 at h_nn
    linarith
  have hm1_sq : Filter.Tendsto
      (fun m => (∫ p : DatabasePair (d m) (n m),
        truncatedLikelihoodRatio (d m) (n m) (ρ m) (uniformPermPMF (n m))
          (kStar m) (wTrunc (d m) (r m)) (vTrunc (d m) (ρ m) (s m)) p
          ∂(nullMeasure (d m) (n m))) ^ 2)
      Filter.atTop (nhds 1) := by
    simpa using hm1.pow 2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hm1_sq hU_tend hsq_ge hU_ge

/-- **Main Detection Converse (`thm:detectionconverse`, `3-Results.tex`, lines 27–29)**:
for `d_m \ge 1`, `|\rho_m| < 1`, `n_m \to \infty`, and `d_m \sqrt{n_m} \rho_m^2 \to 0`
(i.e., `\rho^2 = o(1 / (d \sqrt{n}))`), the minimax detection risk converges to `1`:
`R^* \to 1`. -/
theorem detection_converse
    {d n : ℕ → ℕ} {ρ : ℕ → ℝ}
    (hd : ∀ᶠ m in Filter.atTop, 1 ≤ d m)
    (hρ : ∀ᶠ m in Filter.atTop, |ρ m| < 1)
    (hn_tend : Filter.Tendsto n Filter.atTop Filter.atTop)
    (htend : Filter.Tendsto (fun m => (d m : ℝ) * Real.sqrt (n m) * ρ m ^ 2)
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun m => minimaxDetectionRisk (d m) (n m) (ρ m))
      Filter.atTop (nhds 1) := by
  have hn169 : ∀ᶠ m in Filter.atTop, 169 ≤ n m :=
    hn_tend.eventually (Filter.eventually_ge_atTop 169)
  let kStar : ℕ → ℕ := fun m => Nat.floor (13 * Real.sqrt (n m))
  let r : ℕ → ℕ → ℝ := fun m k => Real.sqrt (Real.log (Real.exp 1 * n m / k) + 1)
  let ρ' : ℕ → ℝ := fun m => if ρ m = 0 then 1 / ((d m : ℝ) * (n m : ℝ) + 2) else ρ m
  have hρ'_lt : ∀ᶠ m in Filter.atTop, |ρ' m| < 1 := by
    filter_upwards [hρ] with m hρm
    dsimp [ρ']; split_ifs with h0
    · have hpos : (0 : ℝ) < (d m : ℝ) * (n m : ℝ) + 2 := by positivity
      have hdn_nn : (0 : ℝ) ≤ (d m : ℝ) * (n m : ℝ) := by positivity
      rw [abs_of_pos (div_pos zero_lt_one hpos), div_lt_one hpos]; linarith
    · exact hρm
  have hρ'_ne : ∀ m, ρ' m ≠ 0 := fun m => by dsimp [ρ']; split_ifs <;> positivity
  have hρ'_tend : Filter.Tendsto (fun m => (d m : ℝ) * Real.sqrt (n m) * ρ' m ^ 2)
      Filter.atTop (nhds 0) := by
    have hinv_sqrt : Filter.Tendsto (fun m => (1 : ℝ) / Real.sqrt (n m)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn_tend))
    have hrhs := htend.add hinv_sqrt
    rw [add_zero] at hrhs
    refine tendsto_squeeze_zero ?_ ?_ hrhs
    · exact .of_forall fun m => by positivity
    · filter_upwards [hn169] with m hnm
      have hn_pos : (0 : ℝ) < n m := by exact_mod_cast (by omega : 0 < n m)
      have hsqrt_pos : 0 < Real.sqrt (n m) := Real.sqrt_pos.mpr hn_pos
      dsimp [ρ']; split_ifs with h0
      · simp only [h0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
          zero_add]
        have hden_pos : (0 : ℝ) < (d m : ℝ) * (n m : ℝ) + 2 := by positivity
        have hdn_nn : (0 : ℝ) ≤ (d m : ℝ) * (n m : ℝ) := by positivity
        have h1 :
            (1 / ((d m : ℝ) * (n m : ℝ) + 2)) ^ 2 ≤ 1 / ((d m : ℝ) * (n m : ℝ) + 2) := by
          have hle1 : 1 / ((d m : ℝ) * (n m : ℝ) + 2) ≤ 1 := by
            rw [div_le_one hden_pos]; linarith
          nlinarith [div_nonneg zero_le_one hden_pos.le]
        by_cases hdm0 : d m = 0
        · simp [hdm0]
        · have hdm_pos : (0 : ℝ) < d m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hdm0)
          have hmul_eq : (d m : ℝ) * Real.sqrt (n m) * (1 / ((d m : ℝ) * (n m : ℝ))) =
              1 / Real.sqrt (n m) := by
            rw [one_div, ← div_eq_mul_inv, div_eq_div_iff (by positivity) hsqrt_pos.ne',
              one_mul, mul_assoc, Real.mul_self_sqrt hn_pos.le]
          calc (d m : ℝ) * Real.sqrt (n m) * (1 / ((d m : ℝ) * (n m : ℝ) + 2)) ^ 2
              ≤ (d m : ℝ) * Real.sqrt (n m) * (1 / ((d m : ℝ) * (n m : ℝ) + 2)) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ ≤ (d m : ℝ) * Real.sqrt (n m) * (1 / ((d m : ℝ) * (n m : ℝ))) := by
                gcongr; linarith
            _ = 1 / Real.sqrt (n m) := hmul_eq
      · linarith [div_nonneg zero_le_one hsqrt_pos.le]
  let s' : ℕ → ℕ → ℝ := fun m k =>
    4 * (Real.log (Real.exp 1 * n m / k) + 1) * max 2 (Real.sqrt (1 - ρ' m ^ 2) / |ρ' m|)
  let firstMom : ℕ → ℝ := fun m =>
    ∫ p : DatabasePair (d m) (n m),
      truncatedLikelihoodRatio (d m) (n m) (ρ' m) (uniformPermPMF (n m))
        (kStar m) (wTrunc (d m) (r m)) (vTrunc (d m) (ρ' m) (s' m)) p ∂(nullMeasure (d m) (n m))
  let secondMom : ℕ → ℝ := fun m =>
    ∫ p : DatabasePair (d m) (n m),
      truncatedLikelihoodRatio (d m) (n m) (ρ' m) (uniformPermPMF (n m))
        (kStar m) (wTrunc (d m) (r m)) (vTrunc (d m) (ρ' m) (s' m)) p ^ 2
        ∂(nullMeasure (d m) (n m))
  have hm1 : Filter.Tendsto firstMom Filter.atTop (nhds 1) :=
    truncated_first_moment_tendsto_of_params hd hn169 hρ'_lt (.of_forall hρ'_ne) hn_tend
  obtain ⟨U, hU_ge, hU_tend⟩ :=
    truncated_second_moment_eventually_le_one_tendsto hd hn169 hρ'_lt hn_tend hρ'_tend
  let ubRad : ℕ → ℝ := fun m => max 0 (U m - 1 + 2 * (1 - firstMom m))
  have hubRad_tend : Filter.Tendsto ubRad Filter.atTop (nhds 0) := by
    have hinner : Filter.Tendsto (fun m => U m - 1 + 2 * (1 - firstMom m))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun m => U m - 1) Filter.atTop (nhds 0) := by
        simpa using hU_tend.sub_const 1
      have h2 : Filter.Tendsto (fun m => 2 * (1 - firstMom m)) Filter.atTop (nhds 0) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hm1).const_mul 2
      simpa using h1.add h2
    simpa [ubRad] using (tendsto_const_nhds (x := (0 : ℝ))).max hinner
  let lb : ℕ → ℝ := fun m => 1 - (Real.sqrt (ubRad m) + (1 - firstMom m))
  have hlb_tend : Filter.Tendsto lb Filter.atTop (nhds 1) := by
    have hsqrt : Filter.Tendsto (fun m => Real.sqrt (ubRad m)) Filter.atTop (nhds 0) := by
      simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hubRad_tend
    have hsub := hsqrt.add (tendsto_const_nhds (x := (1 : ℝ)).sub hm1)
    simp only [sub_self, add_zero] at hsub
    simpa [lb] using tendsto_const_nhds.sub hsub
  have hrisk_lb : ∀ᶠ m in Filter.atTop, lb m ≤ minimaxDetectionRisk (d m) (n m) (ρ m) := by
    filter_upwards [hρ'_lt, hU_ge] with m hρ'm hUm
    by_cases h0 : ρ m = 0
    · rw [h0, minimaxDetectionRisk_zero]
      have hle : firstMom m ≤ 1 := by
        rw [← integral_bayesLikelihoodRatio_null (d m) (n m) hρ'm (uniformPermPMF (n m))]
        exact integral_mono
          (integrable_truncatedLikelihoodRatio_null (d m) (n m) hρ'm (uniformPermPMF (n m))
            (kStar m) (wTrunc (d m) (r m)) (vTrunc (d m) (ρ' m) (s' m)))
          (integrable_bayesLikelihoodRatio_null (d m) (n m) hρ'm (uniformPermPMF (n m)))
          (truncatedLikelihoodRatio_le_bayesLikelihoodRatio (d m) (n m) (ρ' m)
            (uniformPermPMF (n m)) (kStar m) (wTrunc (d m) (r m)) (vTrunc (d m) (ρ' m) (s' m)))
      change 1 - (Real.sqrt (ubRad m) + (1 - firstMom m)) ≤ 1
      linarith [Real.sqrt_nonneg (ubRad m)]
    · have hρeq : ρ' m = ρ m := by simp [ρ', h0]
      rw [← hρeq]
      have hbase :
          1 - (Real.sqrt (secondMom m - 1 + 2 * (1 - firstMom m)) + (1 - firstMom m)) ≤
            minimaxDetectionRisk (d m) (n m) (ρ' m) :=
        minimaxDetectionRisk_ge_one_sub_truncatedLikelihoodRatio (d m) (n m) hρ'm
          (uniformPermPMF (n m)) (kStar m) (wTrunc (d m) (r m)) (vTrunc (d m) (ρ' m) (s' m))
      change secondMom m ≤ U m at hUm
      have hrad_le : secondMom m - 1 + 2 * (1 - firstMom m) ≤ ubRad m :=
        (by linarith :
          secondMom m - 1 + 2 * (1 - firstMom m) ≤ U m - 1 + 2 * (1 - firstMom m)).trans
          (le_max_right _ _)
      have hsqrt_le :
          Real.sqrt (secondMom m - 1 + 2 * (1 - firstMom m)) ≤ Real.sqrt (ubRad m) :=
        Real.sqrt_le_sqrt hrad_le
      change 1 - (Real.sqrt (ubRad m) + (1 - firstMom m)) ≤
        minimaxDetectionRisk (d m) (n m) (ρ' m)
      linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlb_tend tendsto_const_nhds hrisk_lb
    (.of_forall fun m => minimaxDetectionRisk_le_one (d m) (n m) (ρ m))

end AsymptoticConverse

end Papers.arxiv_2206_12011

end
