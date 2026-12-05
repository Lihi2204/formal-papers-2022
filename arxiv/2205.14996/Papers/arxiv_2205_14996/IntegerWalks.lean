module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyaki Bhattacharya, Stanislav Volkov,
   "Recurrence and transience of Rademacher series", arXiv:2205.14996,
   https://arxiv.org/abs/2205.14996. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Independence.BorelCantelli
public import Papers.arxiv_2205_14996.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Fourier Criteria and Transience of Integer-Valued $\mathbf{a}$-Walks

This module establishes the Fourier criteria and transience theorems of Section 2 of Bhattacharya
and Volkov (`arXiv:2205.14996`) for integer-valued $\mathbf{a}$-walks
$S(n) = \sum_{k=0}^{n-1} a_k X_k$:

1. **Fourier inversion and summability criterion** (Section 2, Proposition `prop:fourier`;
   `prob_aWalk_eq_int_integral_cos`, `ae_eventually_aWalk_ne_of_summable_integral_cos`): for any
   integer sequence $a : \mathbb{N} \to \mathbb{Z}$ and $z \in \mathbb{Z}$,
   $$\mathbb{P}(S(n) = z) = \frac{1}{\pi} \int_0^\pi \cos(tz) \prod_{k=0}^{n-1} \cos(t a_k)\,dt,$$
   and summability of these integrals implies that $\{S(n) = z\}$ occurs only finitely often
   almost surely.
2. **Absolute cosine-product summability criterion** (Section 2, Corollary 1;
   `ae_isTransientAt_of_summable_integral_abs_prod_cos`): if
   $\sum_n \int_0^\pi |\prod_{k=0}^{n-1} \cos(t a_k)|\,dt < \infty$, then the $\mathbf{a}$-walk is
   transient almost surely.
3. **Sárközi–Szemerédi / Halász cosine-product decay and transience for distinct integers**
   (Section 2, Theorem `thm:SAR` and Remark 2; `integral_abs_prod_cos_le_of_injOn`,
   `ae_isTransientAt_of_injective_int`, `ae_isTransientAt_of_eventually_injective_int`): via
   Halász's autocorrelation and sumset method, $\int_0^\pi \prod_{k=0}^{n-1} |\cos(t a_k)|\,dt \le
   C n^{-3/2}$ whenever $a_0, \dots, a_{n-1}$ are distinct integers, yielding almost-sure
   transience whenever $a_k$ are pairwise distinct (eventually).
4. **Linear weights $a_k = k + 1$** (Section 2, Theorem `thm:puzzle`;
   `ae_isTransientAt_nat_succ`): the walk with weights $(1, 2, 3, \dots)$ is transient almost
   surely.

## Main declarations

- `Papers.arxiv_2205_14996.prob_aWalk_eq_int_integral_cos`: exact Fourier integral identity for
  $\mathbb{P}(S(n) = z)$ on integer weights.
- `Papers.arxiv_2205_14996.ae_eventually_aWalk_ne_of_summable_integral_cos`: almost-sure finite
  visits to $z$ under Fourier integral summability (Proposition `prop:fourier`).
- `Papers.arxiv_2205_14996.ae_isTransientAt_of_summable_integral_abs_prod_cos`: almost-sure
  transience under absolute cosine-product integral summability (Corollary 1).
- `Papers.arxiv_2205_14996.integral_abs_prod_cos_le_of_injOn`: $O(n^{-3/2})$ uniform bound on
  $\int_0^\pi \prod_{k=0}^{n-1} |\cos(t a_k)|\,dt$ for $n$ distinct integers.
- `Papers.arxiv_2205_14996.ae_isTransientAt_of_injective_int`,
  `Papers.arxiv_2205_14996.ae_isTransientAt_of_eventually_injective_int`: almost-sure
  transience for distinct (or eventually distinct) integer weights (Theorem `thm:SAR`, Remark 2).
- `Papers.arxiv_2205_14996.ae_isTransientAt_nat_succ`: almost-sure transience for
  $\mathbf{a} = (1, 2, 3, \dots)$ (Theorem `thm:puzzle`).

## Source correspondence

- `main.tex` (`arXiv:2205.14996`, Section 2):
  - Proposition `prop:fourier`: `prob_aWalk_eq_int_integral_cos`,
    `ae_eventually_aWalk_ne_of_summable_integral_cos`.
  - Corollary 1 (lines 319–334): `ae_isTransientAt_of_summable_integral_abs_prod_cos`.
  - Theorem `thm:puzzle`: `ae_isTransientAt_nat_succ`.
  - Theorem `thm:SAR` and Remark 2: `integral_abs_prod_cos_le_of_injOn`,
    `ae_isTransientAt_of_injective_int`, `ae_isTransientAt_of_eventually_injective_int`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2205_14996

private lemma continuous_sum_finset {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_prod_finset {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun a ↦ ∏ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).mul
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integrableOn_finset_sum' {ι : Type*} {s : Set ℝ} (t : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ t, IntegrableOn (f i) s volume) :
    IntegrableOn (fun x ↦ ∑ i ∈ t, f i x) s volume := by
  induction t using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih =>
    simp only [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self _ _)).add
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma setIntegral_finset_sum' {ι : Type*} {s : Set ℝ} (t : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ t, IntegrableOn (f i) s volume) :
    ∫ x in s, ∑ i ∈ t, f i x = ∑ i ∈ t, ∫ x in s, f i x := by
  induction t using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih =>
    simp only [Finset.sum_cons]
    rw [integral_add (hf a (Finset.mem_cons_self _ _))
      (integrableOn_finset_sum' t fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

section FourierCriterion

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma integral_rademacherMeasure_cexp (θ : ℝ) :
    ∫ x : ℝ, Complex.exp ((θ * x : ℝ) * Complex.I) ∂TauCeti.Probability.rademacherMeasure =
      (Real.cos θ : ℂ) := by
  rw [TauCeti.Probability.integral_rademacherMeasure]
  simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
    Complex.ofReal_neg, mul_one, mul_neg]
  rw [show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I (-θ), Complex.exp_ofReal_mul_I θ, Real.cos_neg, Real.sin_neg]
  push_cast; ring

private lemma expectation_cexp_aWalk_rademacherSeq (a : ℕ → ℤ) (n : ℕ) (t : ℝ) :
    ∫ ξ : RademacherSeq ℕ,
      Complex.exp ((t * aWalk (fun k ↦ (a k : ℝ)) (fun k ξ ↦ ξ k) n ξ : ℝ) * Complex.I)
      ∂(rademacherSeqMeasure ℕ) =
      ∏ k ∈ Finset.range n, (Real.cos (t * (a k : ℝ)) : ℂ) := by
  let g : Fin n → RademacherSeq ℕ → ℂ := fun j ξ ↦
    Complex.exp ((t * ((a j : ℝ) * ξ j) : ℝ) * Complex.I)
  have heq_prod : ∀ ξ : RademacherSeq ℕ,
      Complex.exp ((t * aWalk (fun k ↦ (a k : ℝ)) (fun k ξ ↦ ξ k) n ξ : ℝ) * Complex.I) =
        (∏ j : Fin n, g j) ξ := fun ξ ↦ by
    simp only [g, aWalk_def, Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul,
      Complex.exp_sum, Finset.prod_apply, Finset.prod_range]
  simp_rw [heq_prod]
  have hindep_g : iIndepFun g (rademacherSeqMeasure ℕ) := by
    refine ((iIndepFun_rademacherSeq ℕ).precomp Fin.val_injective).comp
      (fun j x ↦ Complex.exp ((t * ((a j : ℝ) * x) : ℝ) * Complex.I)) fun j ↦ ?_
    exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_const.mul continuous_id))).mul continuous_const)).measurable
  have hmeas_g : ∀ j : Fin n, AEStronglyMeasurable (g j) (rademacherSeqMeasure ℕ) := fun j ↦
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul
      (continuous_const.mul (continuous_pi_iff.mp continuous_id (j : ℕ))))).mul
      continuous_const)).aestronglyMeasurable
  have hcoord : ∀ k : ℕ,
      ∫ ξ : RademacherSeq ℕ, Complex.exp ((t * ((a k : ℝ) * ξ k) : ℝ) * Complex.I)
        ∂(rademacherSeqMeasure ℕ) = (Real.cos (t * (a k : ℝ)) : ℂ) := by
    intro k
    have hcont_f : Continuous (fun x : ℝ ↦ Complex.exp ((t * ((a k : ℝ) * x) : ℝ) * Complex.I)) :=
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_const.mul continuous_id))).mul continuous_const)
    rw [← integral_map (μ := rademacherSeqMeasure ℕ) (φ := fun ξ : RademacherSeq ℕ ↦ ξ k)
      (f := fun x : ℝ ↦ Complex.exp ((t * ((a k : ℝ) * x) : ℝ) * Complex.I))
      (measurable_pi_apply k).aemeasurable hcont_f.aestronglyMeasurable,
      measure_map_eval_rademacherSeq ℕ k]
    simp_rw [show ∀ x : ℝ, (t * ((a k : ℝ) * x) : ℝ) = ((t * (a k : ℝ)) * x : ℝ) from
      fun x ↦ by ring]
    exact integral_rademacherMeasure_cexp (t * (a k : ℝ))
  rw [hindep_g.integral_prod_eq_prod_integral hmeas_g]
  simp_rw [g, hcoord]
  exact (Finset.prod_range fun k ↦ (Real.cos (t * (a k : ℝ)) : ℂ)).symm

private lemma expectation_cos_aWalk_sub_int (a : ℕ → ℤ) (n : ℕ) (z : ℤ) (t : ℝ) :
    ∫ ξ : RademacherSeq ℕ,
      Real.cos (t * (aWalk (fun k ↦ (a k : ℝ)) (fun k ξ ↦ ξ k) n ξ - (z : ℝ)))
      ∂(rademacherSeqMeasure ℕ) =
      Real.cos (t * (z : ℝ)) * ∏ k ∈ Finset.range n, Real.cos (t * (a k : ℝ)) := by
  let X₀ : ℕ → RademacherSeq ℕ → ℝ := fun k ξ ↦ ξ k
  have hint_cexp : Integrable
      (fun ξ : RademacherSeq ℕ ↦
        Complex.exp ((t * aWalk (fun k ↦ (a k : ℝ)) X₀ n ξ : ℝ) * Complex.I))
      (rademacherSeqMeasure ℕ) := by
    refine Integrable.of_bound ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_sum_finset _ _ fun k _ ↦
        continuous_const.mul (continuous_pi_iff.mp continuous_id k)))).mul
      continuous_const)).aestronglyMeasurable) 1 ?_
    filter_upwards with ξ; simp [Complex.norm_exp]
  have hre : (∫ ξ : RademacherSeq ℕ,
      Complex.exp ((-(t * (z : ℝ)) : ℝ) * Complex.I) *
        Complex.exp ((t * aWalk (fun k ↦ (a k : ℝ)) X₀ n ξ : ℝ) * Complex.I)
      ∂(rademacherSeqMeasure ℕ)).re =
      (Complex.exp ((-(t * (z : ℝ)) : ℝ) * Complex.I) *
        ∏ k ∈ Finset.range n, (Real.cos (t * (a k : ℝ)) : ℂ)).re := by
    rw [integral_const_mul, expectation_cexp_aWalk_rademacherSeq]
  have h_lhs_eq : (∫ ξ : RademacherSeq ℕ,
      Complex.exp ((-(t * (z : ℝ)) : ℝ) * Complex.I) *
        Complex.exp ((t * aWalk (fun k ↦ (a k : ℝ)) X₀ n ξ : ℝ) * Complex.I)
      ∂(rademacherSeqMeasure ℕ)).re =
      ∫ ξ : RademacherSeq ℕ,
        Real.cos (t * (aWalk (fun k ↦ (a k : ℝ)) X₀ n ξ - (z : ℝ)))
        ∂(rademacherSeqMeasure ℕ) := by
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm (hint_cexp.const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    simp only [Complex.reCLM_apply, ← Complex.exp_add]
    have harg : ((-(t * (z : ℝ)) : ℝ) : ℂ) * Complex.I +
        ((t * aWalk (fun k ↦ (a k : ℝ)) X₀ n ξ : ℝ) : ℂ) * Complex.I =
        ((t * (aWalk (fun k ↦ (a k : ℝ)) X₀ n ξ - (z : ℝ)) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I_re]
  rw [h_lhs_eq] at hre
  rw [hre, ← Complex.ofReal_prod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

/-- **Fourier inversion formula for integer-valued $\mathbf{a}$-walks** (Section 2,
Proposition `prop:fourier`): for any integer sequence `a : ℕ → ℤ`, step `n : ℕ`, and target
`z : ℤ`, `P.real {ω | aWalk (fun k ↦ a k) X n ω = z}` equals
`(1 / π) * ∫ t in 0..π, cos (t * z) * ∏ k < n, cos (t * a k)`. -/
theorem prob_aWalk_eq_int_integral_cos {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : IsRademacherSeq X P) (a : ℕ → ℤ) (n : ℕ) (z : ℤ) :
    P.real {ω | aWalk (fun k ↦ (a k : ℝ)) X n ω = (z : ℝ)} =
      (1 / Real.pi) *
        ∫ t in (0 : ℝ)..Real.pi,
          Real.cos (t * (z : ℝ)) * ∏ k ∈ Finset.range n, Real.cos (t * (a k : ℝ)) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let X₀ : ℕ → RademacherSeq ℕ → ℝ := fun k ξ ↦ ξ k
  let E₀ : Set (RademacherSeq ℕ) :=
    {ξ | aWalk (fun k ↦ (a k : ℝ)) X₀ n ξ = (z : ℝ)}
  have hE₀_meas : MeasurableSet E₀ :=
    measurableSet_eq_fun (measurable_aWalk _ (fun k ↦ measurable_pi_apply k) n) measurable_const
  rw [show {ω | aWalk (fun k ↦ (a k : ℝ)) X n ω = (z : ℝ)} =
      {ω | aWalk (fun k ↦ (a k : ℝ)) X₀ n (fun k ↦ X k ω) = (z : ℝ)} from rfl,
    hX.hasLaw_rademacherSeq.measureReal_eq hE₀_meas]
  let B : ℤ := ∑ k ∈ Finset.range n, |(a k : ℤ)|
  let I : Finset ℤ := Finset.Icc (-B) B
  let cell : ℤ → Set (RademacherSeq ℕ) :=
    fun m ↦ {ξ | aWalk (fun k ↦ (a k : ℝ)) X₀ n ξ = (m : ℝ)}
  have hcell_meas : ∀ m : ℤ, MeasurableSet (cell m) := fun m ↦
    measurableSet_eq_fun (measurable_aWalk _ (fun k ↦ measurable_pi_apply k) n) measurable_const
  have h_ae_in_I : ∀ᵐ ξ ∂(rademacherSeqMeasure ℕ), ξ ∈ ⋃ m ∈ I, cell m := by
    have h_all : ∀ᵐ ξ ∂(rademacherSeqMeasure ℕ), ∀ k ∈ Finset.range n, ξ k = 1 ∨ ξ k = -1 :=
      (ae_ball_iff (Finset.range n).countable_toSet).mpr fun k _ ↦
        isRademacherSeq_eval.ae_eq_one_or_neg_one k
    filter_upwards [h_all] with ξ hξ
    let m : ℤ := ∑ k ∈ Finset.range n, a k * (if ξ k = 1 then 1 else -1)
    have hm_eq : aWalk (fun k ↦ (a k : ℝ)) X₀ n ξ = (m : ℝ) := by
      simp only [aWalk_def, X₀, m, Int.cast_sum, Int.cast_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rcases hξ k hk with h1 | hm1
      · simp [h1]
      · rw [hm1]; norm_num
    have hm_bound : |m| ≤ B := by
      calc |m| ≤ ∑ k ∈ Finset.range n, |a k * (if ξ k = 1 then 1 else -1)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = B := by
            simp only [B, abs_mul]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            split_ifs <;> simp
    rw [Set.mem_iUnion₂]
    refine ⟨m, Finset.mem_Icc.mpr (abs_le.mp hm_bound), hm_eq⟩
  have h_disj : (I : Set ℤ).PairwiseDisjoint cell := fun m₁ _ m₂ _ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]
    exact fun ξ h1 h2 ↦ hne (Int.cast_injective (h1.symm.trans h2))
  have h_char_expand : ∀ t : ℝ,
      Real.cos (t * (z : ℝ)) * ∏ k ∈ Finset.range n, Real.cos (t * (a k : ℝ)) =
        ∑ m ∈ I, (rademacherSeqMeasure ℕ).real (cell m) * Real.cos (((m - z : ℤ) : ℝ) * t) := by
    intro t
    rw [← expectation_cos_aWalk_sub_int a n z t]
    have h_int_union : ∫ ξ : RademacherSeq ℕ,
        Real.cos (t * (aWalk (fun k ↦ (a k : ℝ)) X₀ n ξ - (z : ℝ)))
        ∂(rademacherSeqMeasure ℕ) =
        ∫ ξ in (⋃ m ∈ I, cell m),
          Real.cos (t * (aWalk (fun k ↦ (a k : ℝ)) X₀ n ξ - (z : ℝ)))
          ∂(rademacherSeqMeasure ℕ) := by
      rw [← setIntegral_univ]
      refine setIntegral_congr_set ?_
      rw [Filter.eventuallyEqSet_iff]
      filter_upwards [h_ae_in_I] with ξ hξ; simp [hξ]
    rw [h_int_union, integral_biUnion_finset I (fun m _ ↦ hcell_meas m) h_disj]
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hcongr : ∫ ξ in cell m,
          Real.cos (t * (aWalk (fun k ↦ (a k : ℝ)) X₀ n ξ - (z : ℝ)))
          ∂(rademacherSeqMeasure ℕ) =
          ∫ _ in cell m, Real.cos (((m - z : ℤ) : ℝ) * t)
          ∂(rademacherSeqMeasure ℕ) := by
        refine setIntegral_congr_fun (hcell_meas m) fun ξ hξ ↦ ?_
        simp only [cell, Set.mem_ofPred_eq] at hξ
        rw [hξ]; congr 1; push_cast; ring
      rw [hcongr, setIntegral_const, smul_eq_mul]
    · intro m _
      refine IntegrableOn.of_bound (measure_lt_top (rademacherSeqMeasure ℕ) (cell m))
        ((Real.continuous_cos.comp (continuous_const.mul
          ((continuous_sum_finset _ _ fun k _ ↦
            continuous_const.mul (continuous_pi_iff.mp continuous_id k)).sub
            continuous_const))).aestronglyMeasurable) 1 ?_
      filter_upwards with _; exact Real.abs_cos_le_one _
  simp_rw [h_char_expand]
  rw [intervalIntegral.integral_of_le Real.pi_pos.le,
    setIntegral_finset_sum' I
      (f := fun m x ↦ (rademacherSeqMeasure ℕ).real (cell m) * Real.cos (((m - z : ℤ) : ℝ) * x))
      fun m _ ↦ (continuous_const.mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).integrableOn_Ioc]
  simp_rw [← intervalIntegral.integral_of_le Real.pi_pos.le,
    intervalIntegral.integral_const_mul, TauCeti.integral_cos_int_mul]
  by_cases hzI : z ∈ I
  · rw [Finset.sum_eq_single z]
    · simp only [sub_self, ↓reduceIte, one_div]
      rw [mul_comm _ Real.pi, ← mul_assoc, inv_mul_cancel₀ Real.pi_ne_zero, one_mul]
    · intro m _ hmz
      have hsub_ne : m - z ≠ 0 := sub_ne_zero.mpr hmz
      simp [hsub_ne]
    · intro hnot; exact absurd hzI hnot
  · have h_zero_sum : ∑ m ∈ I,
        (rademacherSeqMeasure ℕ).real (cell m) * (if m - z = 0 then Real.pi else 0) = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hmz : m - z ≠ 0 := fun h ↦ hzI (sub_eq_zero.mp h ▸ hm)
      simp [hmz]
    rw [h_zero_sum, mul_zero]
    change (rademacherSeqMeasure ℕ).real E₀ = 0
    have hsub_compl : E₀ ⊆ (⋃ m ∈ I, cell m)ᶜ := by
      intro ξ hξE hξU
      rw [Set.mem_iUnion₂] at hξU
      obtain ⟨m, hmI, hm_eq⟩ := hξU
      exact hzI ((Int.cast_injective (hξE.symm.trans hm_eq)) ▸ hmI)
    rw [ae_iff] at h_ae_in_I
    simp [Measure.real, measure_mono_null hsub_compl h_ae_in_I]

/-- **Proposition 2 (`prop:fourier`)** (Section 2): for an integer sequence `a : ℕ → ℤ` and
target `z : ℤ`, if `∫ t in 0..π, cos (t * z) * ∏ k < n, cos (t * a k)` is summable over `n`,
then almost surely `aWalk (fun k ↦ a k) X n ω ≠ z` for all sufficiently large `n`. -/
theorem ae_eventually_aWalk_ne_of_summable_integral_cos {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : IsRademacherSeq X P) (a : ℕ → ℤ) (z : ℤ)
    (hsum : Summable fun n : ℕ ↦
      ∫ t in (0 : ℝ)..Real.pi,
        Real.cos (t * (z : ℝ)) * ∏ k ∈ Finset.range n, Real.cos (t * (a k : ℝ))) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, aWalk (fun k ↦ (a k : ℝ)) X n ω ≠ (z : ℝ) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let E : ℕ → Set Ω := fun n ↦ {ω | aWalk (fun k ↦ (a k : ℝ)) X n ω = (z : ℝ)}
  have hsum_prob : Summable fun n : ℕ ↦ P.real (E n) := by
    have heq : (fun n : ℕ ↦ P.real (E n)) =
        fun n : ℕ ↦ (1 / Real.pi) *
          ∫ t in (0 : ℝ)..Real.pi,
            Real.cos (t * (z : ℝ)) * ∏ k ∈ Finset.range n, Real.cos (t * (a k : ℝ)) := by
      ext n; exact prob_aWalk_eq_int_integral_cos hX a n z
    rw [heq]; exact hsum.mul_left (1 / Real.pi)
  have hlim : P (limsup E atTop) = 0 :=
    ProbabilityTheory.measure_limsup_eq_zero_of_summable_measureReal hsum_prob
  rw [Filter.limsup_eq_iInf_iSup_of_nat'] at hlim
  rw [ae_iff]
  convert hlim using 2
  ext ω
  simp only [not_eventually, not_not, Filter.frequently_atTop, iInf_eq_iInter, iSup_eq_iUnion,
    Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq, E]
  constructor
  · intro h n; obtain ⟨b, hnb, hb⟩ := h n; exact ⟨b - n, by rwa [Nat.sub_add_cancel hnb]⟩
  · intro h n; obtain ⟨i, hi⟩ := h n; exact ⟨i + n, Nat.le_add_left n i, hi⟩

/-- **Corollary 1** (Section 2): for an integer sequence `a : ℕ → ℤ`, if
`∫ t in 0..π, |∏ k < n, cos (t * a k)|` is summable in `n`, then the $\mathbf{a}$-walk is
transient almost surely. -/
theorem ae_isTransientAt_of_summable_integral_abs_prod_cos {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : IsRademacherSeq X P) (a : ℕ → ℤ)
    (hsum : Summable fun n : ℕ ↦
      ∫ t in (0 : ℝ)..Real.pi, |∏ k ∈ Finset.range n, Real.cos (t * (a k : ℝ))|) :
    ∀ᵐ ω ∂P, IsTransientAt (fun k ↦ (a k : ℝ)) X ω := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have h_ae_int : ∀ᵐ ω ∂P, ∀ n : ℕ, ∃ m : ℤ, aWalk (fun k ↦ (a k : ℝ)) X n ω = (m : ℝ) := by
    have h_all : ∀ᵐ ω ∂P, ∀ k : ℕ, X k ω = 1 ∨ X k ω = -1 :=
      ae_all_iff.mpr fun k ↦ hX.ae_eq_one_or_neg_one k
    filter_upwards [h_all] with ω hω n
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ihn =>
        obtain ⟨m, hm⟩ := ihn
        rcases hω n with h1 | hm1
        · exact ⟨m + a n, by simp [hm, h1]⟩
        · exact ⟨m - a n, by simp [hm, hm1]; ring⟩
  have h_ae_ne : ∀ᵐ ω ∂P, ∀ z : ℤ, ∀ᶠ n in atTop,
      aWalk (fun k ↦ (a k : ℝ)) X n ω ≠ (z : ℝ) := by
    refine ae_all_iff.mpr fun z ↦ ?_
    refine ae_eventually_aWalk_ne_of_summable_integral_cos hX a z ?_
    refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hsum
    · have hprob := prob_aWalk_eq_int_integral_cos hX a n z
      have hnonneg : 0 ≤ (1 / Real.pi) *
          ∫ t in (0 : ℝ)..Real.pi,
            Real.cos (t * (z : ℝ)) * ∏ k ∈ Finset.range n, Real.cos (t * (a k : ℝ)) := by
        rw [← hprob]; exact measureReal_nonneg
      exact nonneg_of_mul_nonneg_right hnonneg (one_div_pos.mpr Real.pi_pos)
    · have hprod_cont : Continuous fun t : ℝ ↦ ∏ k ∈ Finset.range n, Real.cos (t * (a k : ℝ)) :=
        continuous_prod_finset (Finset.range n) (fun k t ↦ Real.cos (t * (a k : ℝ))) fun k _ ↦
          Real.continuous_cos.comp (continuous_id.mul continuous_const)
      refine intervalIntegral.integral_mono_on Real.pi_pos.le
        (((Real.continuous_cos.comp (continuous_id.mul continuous_const)).mul
          hprod_cont).intervalIntegrable 0 Real.pi)
        (hprod_cont.abs.intervalIntegrable 0 Real.pi)
        fun t _ ↦ ?_
      calc Real.cos (t * (z : ℝ)) * ∏ k ∈ Finset.range n, Real.cos (t * (a k : ℝ))
          ≤ |Real.cos (t * (z : ℝ)) * ∏ k ∈ Finset.range n, Real.cos (t * (a k : ℝ))| :=
            le_abs_self _
        _ = |Real.cos (t * (z : ℝ))| * |∏ k ∈ Finset.range n, Real.cos (t * (a k : ℝ))| :=
            abs_mul _ _
        _ ≤ 1 * |∏ k ∈ Finset.range n, Real.cos (t * (a k : ℝ))| :=
            mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)
        _ = |∏ k ∈ Finset.range n, Real.cos (t * (a k : ℝ))| := one_mul _
  filter_upwards [h_ae_int, h_ae_ne] with ω hint hne C hC hrec
  let M : ℤ := Int.ceil C
  have h_ev_all : ∀ᶠ n in atTop, ∀ z ∈ Finset.Icc (-M) M,
      aWalk (fun k ↦ (a k : ℝ)) X n ω ≠ (z : ℝ) :=
    (eventually_all_finset (Finset.Icc (-M) M)).mpr fun z _ ↦ hne z
  rw [Filter.eventually_atTop] at h_ev_all
  obtain ⟨N, hN⟩ := h_ev_all
  rw [isCRecurrentAt_def, Filter.frequently_atTop] at hrec
  obtain ⟨n, hnN, hn_le⟩ := hrec N
  obtain ⟨m, hm⟩ := hint n
  rw [hm] at hn_le
  have hm_abs : |(m : ℝ)| ≤ (M : ℝ) := hn_le.trans (Int.le_ceil C)
  have hm_mem : m ∈ Finset.Icc (-M) M := by
    rw [Finset.mem_Icc]
    rcases abs_le.mp hm_abs with ⟨h1, h2⟩
    exact ⟨Int.cast_le.mp (by push_cast; exact h1), Int.cast_le.mp h2⟩
  exact hN n hnN m hm_mem hm

end FourierCriterion

section DistinctIntegers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma abs_cos_le_exp_neg_sin_sq_div_two (θ : ℝ) :
    |Real.cos θ| ≤ Real.exp (-Real.sin θ ^ 2 / 2) := by
  have hsq : Real.cos θ ^ 2 ≤ (Real.exp (-Real.sin θ ^ 2 / 2)) ^ 2 := by
    rw [Real.cos_sq' θ, ← Real.exp_nat_mul]
    have h1 : 1 - Real.sin θ ^ 2 ≤ Real.exp (-Real.sin θ ^ 2) := by
      linarith [Real.add_one_le_exp (-Real.sin θ ^ 2)]
    convert h1 using 2; ring
  nlinarith [abs_nonneg (Real.cos θ), sq_abs (Real.cos θ), Real.exp_pos (-Real.sin θ ^ 2 / 2)]

private lemma periodic_unit_autocorrelation_sq {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_bdd : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hf_per : Function.Periodic f 1) :
    ∫ v in (0 : ℝ)..1, (∫ u in (0 : ℝ)..1, f u * f (u + v)) =
      (∫ u in (0 : ℝ)..1, f u) ^ 2 := by
  let μ₀ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hfin : IsFiniteMeasure μ₀ := ⟨by simp [μ₀, Real.volume_Ioc]⟩
  have h_int_prod :
      Integrable (Function.uncurry fun u v : ℝ ↦ f u * f (u + v)) (μ₀.prod μ₀) := by
    refine Integrable.of_bound ((hf_meas.comp measurable_fst).mul
      (hf_meas.comp (measurable_fst.add measurable_snd))).aestronglyMeasurable 1 ?_
    filter_upwards with p
    rw [Function.uncurry_apply_pair, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (hf_bdd p.1).1 (hf_bdd (p.1 + p.2)).1)]
    nlinarith [(hf_bdd p.1).2, (hf_bdd (p.1 + p.2)).2, (hf_bdd p.1).1, (hf_bdd (p.1 + p.2)).1]
  have hswap := MeasureTheory.integral_integral_swap h_int_prod
  simp only [μ₀, ← intervalIntegral.integral_of_le zero_le_one] at hswap
  rw [← hswap]
  have h_inner : ∀ u : ℝ, ∫ v in (0 : ℝ)..1, f u * f (u + v) =
      f u * ∫ w in (0 : ℝ)..1, f w := fun u ↦ by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    rw [intervalIntegral.integral_comp_add_left (fun x ↦ f x) u, add_zero]
    simpa using (hf_per.intervalIntegral_add_eq 0 u).symm
  simp_rw [h_inner, intervalIntegral.integral_mul_const]; ring

private lemma abs_sin_sq_sub_le (x y : ℝ) :
    |Real.sin x ^ 2 - Real.sin y ^ 2| ≤ 2 * |x - y| := by
  have hdiff : Real.sin x ^ 2 - Real.sin y ^ 2 =
      (Real.sin x - Real.sin y) * (Real.sin x + Real.sin y) := by ring
  rw [hdiff, abs_mul]
  have hsum_le : |Real.sin x + Real.sin y| ≤ 2 := by
    linarith [abs_add_le (Real.sin x) (Real.sin y), Real.abs_sin_le_one x, Real.abs_sin_le_one y]
  have hlip : |Real.sin x - Real.sin y| ≤ |x - y| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul x y
  nlinarith [abs_nonneg (Real.sin x - Real.sin y), abs_nonneg (x - y)]

private lemma abs_sin_add_le (α β : ℝ) :
    |Real.sin (α + β)| ≤ |Real.sin α| + |Real.sin β| := by
  rw [Real.sin_add]
  calc |Real.sin α * Real.cos β + Real.cos α * Real.sin β|
      ≤ |Real.sin α| * |Real.cos β| + |Real.cos α| * |Real.sin β| := by
          simpa [abs_mul] using abs_add_le (Real.sin α * Real.cos β) (Real.cos α * Real.sin β)
    _ ≤ |Real.sin α| * 1 + 1 * |Real.sin β| :=
          add_le_add (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one β) (abs_nonneg _))
            (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one α) (abs_nonneg _))
    _ = |Real.sin α| + |Real.sin β| := by ring

private lemma sin_sq_sub_le_two_mul_add (α β : ℝ) :
    Real.sin (α - β) ^ 2 ≤ 2 * (Real.sin α ^ 2 + Real.sin β ^ 2) := by
  have hsin : |Real.sin (α - β)| ≤ |Real.sin α| + |Real.sin β| := by
    simpa [sub_eq_add_neg, Real.sin_neg, abs_neg] using abs_sin_add_le α (-β)
  have hsq : Real.sin (α - β) ^ 2 ≤ (|Real.sin α| + |Real.sin β|) ^ 2 := by
    rw [← sq_abs (Real.sin (α - β))]; exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
  nlinarith [sq_nonneg (|Real.sin α| - |Real.sin β|), sq_abs (Real.sin α), sq_abs (Real.sin β)]

private lemma zmod_sum_cexp_eq_zero {p : ℕ} [Fact p.Prime] {d : ZMod p} (hd : d ≠ 0) :
    ∑ a : ZMod p,
      Complex.exp (2 * Real.pi * Complex.I * ((a * d).val : ℂ) / (p : ℂ)) = 0 := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : 0 < p := hp_prime.pos
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
  have hd_val_pos : 0 < d.val := Nat.pos_of_ne_zero fun hz ↦
    hd (by rw [← ZMod.natCast_zmod_val d, hz, Nat.cast_zero])
  have hnot_dvd : ¬ p ∣ d.val := Nat.not_dvd_of_pos_of_lt hd_val_pos (ZMod.val_lt d)
  have hcop : Nat.Coprime d.val p := (hp_prime.coprime_iff_not_dvd.mpr hnot_dvd).symm
  let u : (ZMod p)ˣ := ZMod.unitOfCoprime d.val hcop
  have hu : (u : ZMod p) = d := by rw [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))
  have hζ_pow : ζ ^ p = 1 := by
    dsimp [ζ]
    rw [← Complex.exp_nat_mul]
    have harg : (p : ℂ) * (2 * Real.pi * Complex.I / (p : ℂ)) = 2 * Real.pi * Complex.I := by
      field_simp [hp_ne]
    rw [harg, Complex.exp_two_pi_mul_I]
  have hζ_ne : ζ ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨k, hk⟩ := h1
    have hmul : 2 * Real.pi * Complex.I = k * (2 * Real.pi * Complex.I) * (p : ℂ) := by
      calc 2 * Real.pi * Complex.I = (2 * Real.pi * Complex.I / (p : ℂ)) * (p : ℂ) := by
            field_simp [hp_ne]
        _ = (k * (2 * Real.pi * Complex.I)) * (p : ℂ) := by rw [hk]
    have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hkp : (1 : ℂ) = (k : ℂ) * (p : ℂ) := by
      apply mul_right_cancel₀ h2pi_ne
      calc (1 : ℂ) * (2 * Real.pi * Complex.I) = 2 * Real.pi * Complex.I := one_mul _
        _ = (k : ℂ) * (p : ℂ) * (2 * Real.pi * Complex.I) := by linear_combination hmul
    have hkp_int : (1 : ℤ) = k * (p : ℤ) := by exact_mod_cast hkp
    have hp_ge2 : 2 ≤ p := hp_prime.two_le
    have hp1 : (p : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one ⟨k, by linarith⟩
    omega
  have hbij : ∑ a : ZMod p,
      Complex.exp (2 * Real.pi * Complex.I * ((a * d).val : ℂ) / (p : ℂ)) =
      ∑ j ∈ Finset.range p, ζ ^ j := by
    refine Finset.sum_bij (fun a _ ↦ (a * d).val)
      (fun a _ ↦ Finset.mem_range.mpr (ZMod.val_lt (a * d)))
      (fun a₁ _ a₂ _ hval ↦ by
        have heq := ZMod.val_injective p hval
        rw [← hu] at heq
        exact (Units.mul_left_inj u).mp heq)
      (fun j hj ↦ ⟨(j : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p), Finset.mem_univ _, by
        rw [← hu, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one,
          ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)]⟩)
      (fun a _ ↦ by dsimp [ζ]; rw [← Complex.exp_nat_mul]; congr 1; ring)
  rw [hbij]
  have hgeom := geom_sum_mul ζ p
  rw [hζ_pow, sub_self, mul_eq_zero] at hgeom
  exact hgeom.resolve_right (sub_ne_zero.mpr hζ_ne)

private lemma zmod_parseval_finset {p : ℕ} [Fact p.Prime] (K : Finset (ZMod p)) :
    (∑ b : ZMod p,
      ‖∑ y ∈ K, Complex.exp (2 * Real.pi * Complex.I * ((b * y).val : ℂ) / (p : ℂ))‖ ^ 2 : ℝ) =
      (p : ℝ) * (K.card : ℝ) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
  have h4c : ((∑ b : ZMod p,
      ‖∑ y ∈ K, Complex.exp (2 * Real.pi * Complex.I * ((b * y).val : ℂ) / (p : ℂ))‖ ^ 2 : ℝ) : ℂ) =
      (p : ℂ) * (K.card : ℂ) := by
    simp only [Complex.ofReal_sum]
    have hnorm_conj : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := fun z ↦ by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hnorm_conj, map_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.univ)]
    have hpair : ∀ y₁ y₂ : ZMod p,
        ∑ b : ZMod p,
          Complex.exp (2 * Real.pi * Complex.I * ((b * y₁).val : ℂ) / (p : ℂ)) *
            starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * ((b * y₂).val : ℂ) / (p : ℂ))) =
          if y₁ = y₂ then (p : ℂ) else 0 := by
      intro y₁ y₂
      by_cases hy : y₁ = y₂
      · subst hy
        have hone : ∀ b : ZMod p,
            Complex.exp (2 * Real.pi * Complex.I * ((b * y₁).val : ℂ) / (p : ℂ)) *
              starRingEnd ℂ
                (Complex.exp (2 * Real.pi * Complex.I * ((b * y₁).val : ℂ) / (p : ℂ))) = 1 := by
          intro b
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
          have harg : 2 * Real.pi * Complex.I * ((b * y₁).val : ℂ) / (p : ℂ) =
              ((2 * Real.pi * ((b * y₁).val : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [harg, Complex.norm_exp_ofReal_mul_I]
          norm_num
        simp_rw [hone]
        simp
      · have hd : y₁ - y₂ ≠ 0 := sub_ne_zero.mpr hy
        have hexp_diff : ∀ b : ZMod p,
            Complex.exp (2 * Real.pi * Complex.I * ((b * y₁).val : ℂ) / (p : ℂ)) *
              starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * ((b * y₂).val : ℂ) / (p : ℂ))) =
            Complex.exp (2 * Real.pi * Complex.I * ((b * (y₁ - y₂)).val : ℂ) / (p : ℂ)) := by
          intro b
          rw [← Complex.exp_conj, ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
          have hval_diff : ((b * y₁).val : ℤ) - ((b * y₂).val : ℤ) ≡
              ((b * (y₁ - y₂)).val : ℤ) [ZMOD p] := by
            rw [← ZMod.intCast_eq_intCast_iff]
            push_cast
            rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
            ring
          obtain ⟨m, hm⟩ := Int.ModEq.dvd hval_diff.symm
          refine ⟨m, ?_⟩
          have hm_c : ((b * y₁).val : ℂ) - ((b * y₂).val : ℂ) - ((b * (y₁ - y₂)).val : ℂ) =
              (p : ℂ) * (m : ℂ) := by exact_mod_cast hm
          have hconj : starRingEnd ℂ (2 * Real.pi * Complex.I * ((b * y₂).val : ℂ) / (p : ℂ)) =
              -(2 * Real.pi * Complex.I * ((b * y₂).val : ℂ) / (p : ℂ)) := by
            simp only [map_div₀, map_mul, map_ofNat, map_natCast, Complex.conj_ofReal,
              Complex.conj_I]
            ring
          rw [hconj]
          calc 2 * Real.pi * Complex.I * ((b * y₁).val : ℂ) / (p : ℂ) +
                -(2 * Real.pi * Complex.I * ((b * y₂).val : ℂ) / (p : ℂ))
              = 2 * Real.pi * Complex.I *
                  (((b * y₁).val : ℂ) - ((b * y₂).val : ℂ)) / (p : ℂ) := by ring
            _ = 2 * Real.pi * Complex.I *
                  (((b * (y₁ - y₂)).val : ℂ) + (p : ℂ) * (m : ℂ)) / (p : ℂ) := by
                  rw [show ((b * y₁).val : ℂ) - ((b * y₂).val : ℂ) =
                    ((b * (y₁ - y₂)).val : ℂ) + (p : ℂ) * (m : ℂ) by linear_combination hm_c]
            _ = 2 * Real.pi * Complex.I * ((b * (y₁ - y₂)).val : ℂ) / (p : ℂ) +
                  (m : ℂ) * (2 * Real.pi * Complex.I) := by
                  field_simp [hp_ne]
        simp_rw [hexp_diff]
        rw [zmod_sum_cexp_eq_zero hd, ite_eq_right_iff.mpr fun h ↦ absurd h hy]
    simp_rw [hpair]
    have hdiag : ∀ y₁ ∈ K, (∑ y₂ ∈ K, if y₁ = y₂ then (p : ℂ) else 0) = (p : ℂ) := by
      intro y₁ hy₁
      simp [Finset.sum_ite_eq, hy₁]
    rw [Finset.sum_congr rfl hdiag, Finset.sum_const, nsmul_eq_mul, mul_comm]
  exact Complex.ofReal_injective (by simpa [Complex.ofReal_mul] using h4c)

section PointwiseSumset

open scoped Pointwise

private def zmodMSumset {p : ℕ} : ℕ → Finset (ZMod p) → Finset (ZMod p)
  | 0, _ => {0}
  | m + 1, T => zmodMSumset m T + T

private lemma zmodMSumset_nonempty {p : ℕ} {T : Finset (ZMod p)} (hT : T.Nonempty) (m : ℕ) :
    (zmodMSumset m T).Nonempty := by
  induction m with
  | zero => exact ⟨0, Finset.mem_singleton_self 0⟩
  | succ m ih => exact ih.add hT

private lemma card_zmodMSumset_ge {p : ℕ} (hp : p.Prime) {T : Finset (ZMod p)} (hT : T.Nonempty)
    (m : ℕ) (hm : 1 ≤ m) :
    min p (m * (T.card - 1) + 1) ≤ (zmodMSumset m T).card := by
  induction m, hm using Nat.le_induction with
  | base =>
      have heq : zmodMSumset 1 T = T := by
        rw [zmodMSumset, zmodMSumset, Finset.singleton_add]
        simp
      rw [heq]
      have hpos : 1 ≤ T.card := Finset.Nonempty.card_pos hT
      have h1 : 1 * (T.card - 1) + 1 = T.card := by omega
      rw [h1]
      exact min_le_right _ _
  | succ m hm ih =>
      have hcd := ZMod.cauchy_davenport hp (zmodMSumset_nonempty hT m) hT
      have hpos : 1 ≤ T.card := Finset.Nonempty.card_pos hT
      have hmul : (m + 1) * (T.card - 1) = m * (T.card - 1) + (T.card - 1) := by ring
      rcases le_total p (m * (T.card - 1) + 1) with hp_le | h_le_p
      · have hp_le_card : p ≤ (zmodMSumset m T).card := by
          have h1 := ih
          rw [min_eq_left hp_le] at h1
          exact h1
        have hp_le_succ : p ≤ (m + 1) * (T.card - 1) + 1 := by rw [hmul]; omega
        rw [min_eq_left hp_le_succ]
        exact (le_min le_rfl (by omega)).trans hcd
      · have h_le_card : m * (T.card - 1) + 1 ≤ (zmodMSumset m T).card := by
          have h1 := ih
          rw [min_eq_right h_le_p] at h1
          exact h1
        rw [hmul]
        exact (min_le_min le_rfl (by omega)).trans hcd

private lemma injOn_zmod_of_two_mul_sum_natAbs_lt {A : Finset ℤ} {p : ℕ}
    (hp : 2 * (∑ x ∈ A, x.natAbs) + 2 ≤ p) :
    Set.InjOn (fun x : ℤ ↦ (x : ZMod p)) A := by
  intro x₁ hx₁ x₂ hx₂ heq
  by_contra hne
  have hmod : x₁ ≡ x₂ [ZMOD (p : ℤ)] := (ZMod.intCast_eq_intCast_iff x₁ x₂ p).mp heq
  have hp_le_nat : p ≤ (x₁ - x₂).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr hne))
      (Int.ofNat_dvd_left.mp (Int.ModEq.dvd hmod.symm))
  have hx1_le := Finset.single_le_sum (f := Int.natAbs) (fun _ _ ↦ Nat.zero_le _) hx₁
  have hx2_le := Finset.single_le_sum (f := Int.natAbs) (fun _ _ ↦ Nat.zero_le _) hx₂
  have hsub_le := Int.natAbs_sub_le x₁ x₂
  omega

private lemma zmod_abs_sin_add_le {p : ℕ} [Fact p.Prime] (a b : ZMod p) (x : ℤ) :
    |Real.sin (Real.pi * ((a + b).val : ℝ) * (x : ℝ) / (p : ℝ))| ≤
      |Real.sin (Real.pi * (a.val : ℝ) * (x : ℝ) / (p : ℝ))| +
        |Real.sin (Real.pi * (b.val : ℝ) * (x : ℝ) / (p : ℝ))| := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hdiv : a.val + b.val = p * ((a.val + b.val) / p) + (a + b).val := by
    rw [ZMod.val_add]
    exact (Nat.div_add_mod (a.val + b.val) p).symm
  have hdiv_r : (a.val : ℝ) + (b.val : ℝ) =
      (p : ℝ) * (((a.val + b.val) / p : ℕ) : ℝ) + ((a + b).val : ℝ) := by
    exact_mod_cast hdiv
  have harg : Real.pi * (a.val : ℝ) * (x : ℝ) / (p : ℝ) +
      Real.pi * (b.val : ℝ) * (x : ℝ) / (p : ℝ) =
      Real.pi * ((a + b).val : ℝ) * (x : ℝ) / (p : ℝ) +
        ((((a.val + b.val) / p : ℕ) : ℤ) * x : ℤ) * Real.pi := by
    have hmul : (Real.pi * (a.val : ℝ) * (x : ℝ) / (p : ℝ) +
        Real.pi * (b.val : ℝ) * (x : ℝ) / (p : ℝ)) * (p : ℝ) =
        (Real.pi * ((a + b).val : ℝ) * (x : ℝ) / (p : ℝ) +
          ((((a.val + b.val) / p : ℕ) : ℤ) * x : ℤ) * Real.pi) * (p : ℝ) := by
      rw [add_mul, div_mul_cancel₀ _ hp_pos.ne', div_mul_cancel₀ _ hp_pos.ne',
        add_mul, div_mul_cancel₀ _ hp_pos.ne', Int.cast_mul, Int.cast_natCast]
      linear_combination (Real.pi * (x : ℝ)) * hdiv_r
    exact mul_right_cancel₀ hp_pos.ne' hmul
  have habs_sin : |Real.sin (Real.pi * ((a + b).val : ℝ) * (x : ℝ) / (p : ℝ))| =
      |Real.sin (Real.pi * (a.val : ℝ) * (x : ℝ) / (p : ℝ) +
        Real.pi * (b.val : ℝ) * (x : ℝ) / (p : ℝ))| := by
    rw [harg, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  rw [habs_sin]
  exact abs_sin_add_le _ _

private lemma halasz_level_set_vol_le_card_div {A : Finset ℤ} (r p : ℕ) [Fact p.Prime]
    (hp_lip : 2 * Real.pi * ((∑ x ∈ A, x.natAbs : ℕ) : ℝ) ≤ (p : ℝ)) :
    volume.real {v ∈ Set.Ioc (0 : ℝ) 1 |
      ∑ x ∈ A, Real.sin (Real.pi * v * (x : ℝ)) ^ 2 ≤ 8 * ((r + 1 : ℕ) : ℝ)} ≤
      ((Finset.univ.filter fun a : ZMod p ↦
        (∑ x ∈ A, Real.sin (Real.pi * ((a.val : ℝ) / (p : ℝ)) * (x : ℝ)) ^ 2) ≤
          9 * ((r + 1 : ℕ) : ℝ)).card : ℝ) / (p : ℝ) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  let B_abs : ℕ := ∑ x ∈ A, x.natAbs
  let F_r : Set ℝ := {v ∈ Set.Ioc (0 : ℝ) 1 |
    ∑ x ∈ A, Real.sin (Real.pi * v * (x : ℝ)) ^ 2 ≤ 8 * ((r + 1 : ℕ) : ℝ)}
  let S_fn : ℝ → ℝ := fun v ↦ ∑ x ∈ A, Real.sin (Real.pi * v * (x : ℝ)) ^ 2
  let T : Finset (ZMod p) := Finset.univ.filter fun a : ZMod p ↦
    S_fn ((a.val : ℝ) / (p : ℝ)) ≤ 9 * ((r + 1 : ℕ) : ℝ)
  have hFr_sub : F_r ∩ Set.Ico (0 : ℝ) 1 ⊆
      ⋃ a ∈ T, Set.Icc ((a.val : ℝ) / (p : ℝ)) (((a.val + 1 : ℕ) : ℝ) / (p : ℝ)) := by
    intro v ⟨⟨_, hvS⟩, ⟨hv0, hv1⟩⟩
    let j : ℕ := Nat.floor (v * (p : ℝ))
    have hj_lt : j < p := Nat.floor_lt (by positivity) |>.mpr (by nlinarith)
    let a : ZMod p := (j : ZMod p)
    have ha_val : a.val = j := ZMod.val_natCast_of_lt hj_lt
    have hv_mem : v ∈ Set.Icc ((a.val : ℝ) / (p : ℝ)) (((a.val + 1 : ℕ) : ℝ) / (p : ℝ)) := by
      rw [ha_val, Set.mem_Icc, div_le_iff₀ hp_pos, le_div_iff₀ hp_pos]
      push_cast
      exact ⟨Nat.floor_le (by positivity), (Nat.lt_floor_add_one _).le⟩
    have ha_mem : a ∈ T := by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      have hdist : |v - (a.val : ℝ) / (p : ℝ)| ≤ 1 / (p : ℝ) := by
        rw [Set.mem_Icc] at hv_mem
        rw [abs_le]
        push_cast at hv_mem
        have : ((a.val : ℝ) + 1) / (p : ℝ) = (a.val : ℝ) / (p : ℝ) + 1 / (p : ℝ) := add_div _ _ _
        exact ⟨by linarith, by linarith⟩
      have hdiff_S : S_fn ((a.val : ℝ) / (p : ℝ)) - S_fn v ≤
          2 * Real.pi * (B_abs : ℝ) / (p : ℝ) := by
        calc S_fn ((a.val : ℝ) / (p : ℝ)) - S_fn v
            = ∑ x ∈ A, (Real.sin (Real.pi * ((a.val : ℝ) / (p : ℝ)) * (x : ℝ)) ^ 2 -
                Real.sin (Real.pi * v * (x : ℝ)) ^ 2) := (Finset.sum_sub_distrib _ _).symm
          _ ≤ ∑ x ∈ A, |Real.sin (Real.pi * ((a.val : ℝ) / (p : ℝ)) * (x : ℝ)) ^ 2 -
                Real.sin (Real.pi * v * (x : ℝ)) ^ 2| :=
              Finset.sum_le_sum fun _ _ ↦ le_abs_self _
          _ ≤ ∑ x ∈ A, 2 * |Real.pi * ((a.val : ℝ) / (p : ℝ)) * (x : ℝ) -
                Real.pi * v * (x : ℝ)| :=
              Finset.sum_le_sum fun x _ ↦ abs_sin_sq_sub_le _ _
          _ = ∑ x ∈ A, 2 * Real.pi * |(x : ℝ)| * |v - (a.val : ℝ) / (p : ℝ)| := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              have hfac : Real.pi * ((a.val : ℝ) / (p : ℝ)) * (x : ℝ) - Real.pi * v * (x : ℝ) =
                  Real.pi * (x : ℝ) * ((a.val : ℝ) / (p : ℝ) - v) := by ring
              rw [hfac, abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_sub_comm]; ring
          _ ≤ ∑ x ∈ A, 2 * Real.pi * (x.natAbs : ℝ) * (1 / (p : ℝ)) := by
              refine Finset.sum_le_sum fun x _ ↦ ?_
              have hcast : |(x : ℝ)| = (x.natAbs : ℝ) := by
                rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
              rw [hcast]
              exact mul_le_mul_of_nonneg_left hdist (by positivity)
          _ = 2 * Real.pi * (B_abs : ℝ) / (p : ℝ) := by
              simp only [B_abs, Nat.cast_sum, ← Finset.sum_mul, ← Finset.mul_sum]; ring
      have hlip_le1 : 2 * Real.pi * (B_abs : ℝ) / (p : ℝ) ≤ 1 := (div_le_one hp_pos).mpr hp_lip
      have hr1 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r
      dsimp only [S_fn] at hvS ⊢
      linarith
    exact Set.mem_iUnion₂.mpr ⟨a, ha_mem, hv_mem⟩
  have hvol_eq : volume.real F_r = volume.real (F_r ∩ Set.Ico (0 : ℝ) 1) := by
    refine measureReal_congr ?_
    rw [Filter.eventuallyEqSet_iff, ae_iff]
    refine measure_mono_null (fun v hv ↦ ?_) (measure_singleton (1 : ℝ))
    simp only [Set.mem_ofPred_eq] at hv
    by_cases hv_mem : v ∈ F_r
    · have hnot : v ∉ F_r ∩ Set.Ico (0 : ℝ) 1 := fun h ↦ hv (iff_of_true hv_mem h)
      rcases hv_mem with ⟨⟨hv0, hv1⟩, hS⟩
      have hlt1 : ¬ v < 1 := fun hlt ↦ hnot ⟨⟨⟨hv0, hv1⟩, hS⟩, ⟨hv0.le, hlt⟩⟩
      exact Set.mem_singleton_iff.mpr (le_antisymm hv1 (not_lt.mp hlt1))
    · exact False.elim (hv (iff_of_false hv_mem (fun h ↦ hv_mem h.1)))
  rw [hvol_eq]
  calc volume.real (F_r ∩ Set.Ico (0 : ℝ) 1)
      ≤ volume.real (⋃ a ∈ T, Set.Icc ((a.val : ℝ) / (p : ℝ)) (((a.val + 1 : ℕ) : ℝ) / (p : ℝ))) :=
        measureReal_mono hFr_sub
          ((measure_biUnion_finset_le T _).trans_lt
            (ENNReal.sum_lt_top.mpr fun _ _ ↦ by simp)).ne
    _ ≤ ∑ a ∈ T, volume.real (Set.Icc ((a.val : ℝ) / (p : ℝ)) (((a.val + 1 : ℕ) : ℝ) / (p : ℝ))) :=
        measureReal_biUnion_finset_le T _
    _ = ∑ _ ∈ T, 1 / (p : ℝ) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        simp only [Measure.real, Real.volume_Icc]
        have hle : (a.val : ℝ) / (p : ℝ) ≤ ((a.val + 1 : ℕ) : ℝ) / (p : ℝ) := by gcongr; omega
        rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hle)]
        push_cast; ring
    _ = (T.card : ℝ) / (p : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]

private lemma halasz_zmod_sumset_real_part_ge {A : Finset ℤ} {p : ℕ} [Fact p.Prime] {m r : ℕ}
    {T : Finset (ZMod p)}
    (hT_sin : ∀ a ∈ T,
      (∑ x ∈ A, Real.sin (Real.pi * ((a.val : ℝ) / (p : ℝ)) * (x : ℝ)) ^ 2) ≤
        9 * ((r + 1 : ℕ) : ℝ))
    (hm_bound : 9 * ((m : ℝ) ^ 2) * ((r + 1 : ℕ) : ℝ) ≤ (A.card : ℝ) / 4)
    (hp_inj_A : 2 * (∑ x ∈ A, x.natAbs) + 2 ≤ p) :
    ∀ b ∈ zmodMSumset m T, ((A.card : ℝ) / 2) ^ 2 ≤
      ‖∑ y ∈ A.image (fun x : ℤ ↦ (x : ZMod p)),
        Complex.exp (2 * Real.pi * Complex.I * ((b * y).val : ℂ) / (p : ℂ))‖ ^ 2 := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  let K_A : Finset (ZMod p) := A.image fun x : ℤ ↦ (x : ZMod p)
  have h_ind : ∀ l : ℕ, ∀ b ∈ zmodMSumset l T,
      ∃ g : Fin l → ZMod p, (∀ j, g j ∈ T) ∧
        ∀ x ∈ A, |Real.sin (Real.pi * (b.val : ℝ) * (x : ℝ) / (p : ℝ))| ≤
          ∑ j : Fin l, |Real.sin (Real.pi * ((g j).val : ℝ) * (x : ℝ) / (p : ℝ))| := by
    intro l
    induction l with
    | zero =>
        intro b hb
        simp only [zmodMSumset, Finset.mem_singleton] at hb
        subst hb
        exact ⟨Fin.elim0, fun j ↦ j.elim0, fun x _ ↦ by simp⟩
    | succ l ih =>
        intro b hb
        obtain ⟨b₁, hb₁, a₁, ha₁, rfl⟩ := Finset.mem_add.mp hb
        obtain ⟨g, hgT, hg_bound⟩ := ih b₁ hb₁
        refine ⟨Fin.cons a₁ g, fun j ↦ Fin.cases ha₁ hgT j, fun x hx ↦ ?_⟩
        rw [Fin.sum_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ]
        exact (zmod_abs_sin_add_le b₁ a₁ x).trans (by linarith [hg_bound x hx])
  have h_inj := injOn_zmod_of_two_mul_sum_natAbs_lt hp_inj_A
  intro b hb
  obtain ⟨g, hgT, hg_bound⟩ := h_ind m b hb
  have hS_b : (∑ x ∈ A, Real.sin (Real.pi * ((b.val : ℝ) / (p : ℝ)) * (x : ℝ)) ^ 2) ≤
      (A.card : ℝ) / 4 := by
    have hrew : ∀ y : ZMod p, ∀ x : ℤ,
        Real.sin (Real.pi * ((y.val : ℝ) / (p : ℝ)) * (x : ℝ)) =
          Real.sin (Real.pi * (y.val : ℝ) * (x : ℝ) / (p : ℝ)) := fun y x ↦ by congr 1; ring
    calc ∑ x ∈ A, Real.sin (Real.pi * ((b.val : ℝ) / (p : ℝ)) * (x : ℝ)) ^ 2
        = ∑ x ∈ A, |Real.sin (Real.pi * (b.val : ℝ) * (x : ℝ) / (p : ℝ))| ^ 2 :=
            Finset.sum_congr rfl fun x _ ↦ by rw [hrew, sq_abs]
      _ ≤ ∑ x ∈ A, (∑ j : Fin m, |Real.sin (Real.pi * ((g j).val : ℝ) * (x : ℝ) / (p : ℝ))|) ^ 2 :=
            Finset.sum_le_sum fun x hx ↦ pow_le_pow_left₀ (abs_nonneg _) (hg_bound x hx) 2
      _ ≤ ∑ x ∈ A, (m : ℝ) *
            ∑ j : Fin m, |Real.sin (Real.pi * ((g j).val : ℝ) * (x : ℝ) / (p : ℝ))| ^ 2 := by
            refine Finset.sum_le_sum fun x _ ↦ ?_
            have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
              (fun _ ↦ (1 : ℝ))
              (fun j ↦ |Real.sin (Real.pi * ((g j).val : ℝ) * (x : ℝ) / (p : ℝ))|)
            simpa using hcs
      _ = (m : ℝ) * ∑ j : Fin m,
            ∑ x ∈ A, Real.sin (Real.pi * (((g j).val : ℝ) / (p : ℝ)) * (x : ℝ)) ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_comm]
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
            rw [hrew, sq_abs]
      _ ≤ (m : ℝ) * ∑ _ ∈ (Finset.univ : Finset (Fin m)), (9 * ((r + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hT_sin (g j) (hgT j))
              (Nat.cast_nonneg m)
      _ = 9 * ((m : ℝ) ^ 2) * ((r + 1 : ℕ) : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ (A.card : ℝ) / 4 := hm_bound
  have hre_eq : (∑ y ∈ K_A,
      Complex.exp (2 * Real.pi * Complex.I * ((b * y).val : ℂ) / (p : ℂ))).re =
      (A.card : ℝ) -
        2 * ∑ x ∈ A, Real.sin (Real.pi * ((b.val : ℝ) / (p : ℝ)) * (x : ℝ)) ^ 2 := by
    rw [Complex.re_sum]
    have hsum_img : ∑ y ∈ K_A,
        (Complex.exp (2 * Real.pi * Complex.I * ((b * y).val : ℂ) / (p : ℂ))).re =
        ∑ x ∈ A, (1 - 2 * Real.sin (Real.pi * ((b.val : ℝ) / (p : ℝ)) * (x : ℝ)) ^ 2) := by
      dsimp only [K_A]
      rw [Finset.sum_image h_inj]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hexp_arg : 2 * Real.pi * Complex.I * (((b * (x : ZMod p)).val : ℂ)) / (p : ℂ) =
          ((2 * Real.pi * (((b * (x : ZMod p)).val : ℝ)) / (p : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hexp_arg, Complex.exp_ofReal_mul_I_re]
      have hcos_id : 1 - 2 * Real.sin (Real.pi * ((b.val : ℝ) / (p : ℝ)) * (x : ℝ)) ^ 2 =
          Real.cos (2 * Real.pi * (b.val : ℝ) * (x : ℝ) / (p : ℝ)) := by
        have h1 : Real.pi * ((b.val : ℝ) / (p : ℝ)) * (x : ℝ) =
            Real.pi * (b.val : ℝ) * (x : ℝ) / (p : ℝ) := by ring
        have h2 : 2 * Real.pi * (b.val : ℝ) * (x : ℝ) / (p : ℝ) =
            2 * (Real.pi * (b.val : ℝ) * (x : ℝ) / (p : ℝ)) := by ring
        rw [h1, h2, Real.cos_two_mul, Real.cos_sq']; ring
      rw [hcos_id]
      have hmod : (((b.val : ℤ) * x : ℤ) : ZMod p) = b * (x : ZMod p) := by push_cast; simp
      have hcong : ((b.val : ℤ) * x) ≡ ((b * (x : ZMod p)).val : ℤ) [ZMOD (p : ℤ)] := by
        rw [← ZMod.intCast_eq_intCast_iff, hmod, Int.cast_natCast, ZMod.natCast_zmod_val]
      obtain ⟨q, hq⟩ := Int.ModEq.dvd hcong.symm
      have hq_r : (b.val : ℝ) * (x : ℝ) = ((b * (x : ZMod p)).val : ℝ) + (p : ℝ) * (q : ℝ) := by
        have : (b.val : ℤ) * x = ((b * (x : ZMod p)).val : ℤ) + (p : ℤ) * q := by linarith
        exact_mod_cast this
      have harg_eq : 2 * Real.pi * (b.val : ℝ) * (x : ℝ) / (p : ℝ) =
          2 * Real.pi * ((b * (x : ZMod p)).val : ℝ) / (p : ℝ) + ((2 * q : ℤ) : ℝ) * Real.pi := by
        have hmul : (2 * Real.pi * (b.val : ℝ) * (x : ℝ) / (p : ℝ)) * (p : ℝ) =
            (2 * Real.pi * ((b * (x : ZMod p)).val : ℝ) / (p : ℝ) +
              ((2 * q : ℤ) : ℝ) * Real.pi) * (p : ℝ) := by
          rw [div_mul_cancel₀ _ hp_pos.ne', add_mul, div_mul_cancel₀ _ hp_pos.ne']
          push_cast; linear_combination (2 * Real.pi) * hq_r
        exact mul_right_cancel₀ hp_pos.ne' hmul
      rw [harg_eq, Real.cos_add_int_mul_pi, zpow_mul]; norm_num
    rw [hsum_img, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
  have hre_ge : (A.card : ℝ) / 2 ≤
      (∑ y ∈ K_A, Complex.exp (2 * Real.pi * Complex.I * ((b * y).val : ℂ) / (p : ℂ))).re := by
    linarith
  have hre_le :
      (∑ y ∈ K_A, Complex.exp (2 * Real.pi * Complex.I * ((b * y).val : ℂ) / (p : ℂ))).re ≤
      ‖∑ y ∈ K_A, Complex.exp (2 * Real.pi * Complex.I * ((b * y).val : ℂ) / (p : ℂ))‖ :=
    Complex.re_le_norm _
  exact (pow_le_pow_left₀ (by positivity) hre_ge 2).trans
    (pow_le_pow_left₀ (by linarith) hre_le 2)

private lemma halasz_good_residues_card_div_le {A : Finset ℤ} (hA : 64 ≤ A.card) (r p : ℕ)
    [Fact p.Prime] (hr : 36 * (r + 1) ≤ A.card)
    (hp_inj_A : 2 * (∑ x ∈ A, x.natAbs) + 2 ≤ p) (hp_ge_n2 : A.card ^ 2 + 1 ≤ p) :
    ((Finset.univ.filter fun a : ZMod p ↦
      (∑ x ∈ A, Real.sin (Real.pi * ((a.val : ℝ) / (p : ℝ)) * (x : ℝ)) ^ 2) ≤
        9 * ((r + 1 : ℕ) : ℝ)).card : ℝ) / (p : ℝ) ≤
      36000 * ((r + 1 : ℕ) : ℝ) ^ 2 / (A.card : ℝ) ^ (3 / 2 : ℝ) := by
  let n : ℕ := A.card
  have hn_pos : (0 : ℝ) < n := by positivity
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  let T : Finset (ZMod p) := Finset.univ.filter fun a : ZMod p ↦
    (∑ x ∈ A, Real.sin (Real.pi * ((a.val : ℝ) / (p : ℝ)) * (x : ℝ)) ^ 2) ≤
      9 * ((r + 1 : ℕ) : ℝ)
  change (T.card : ℝ) / (p : ℝ) ≤ 36000 * ((r + 1 : ℕ) : ℝ) ^ 2 / (n : ℝ) ^ (3 / 2 : ℝ)
  have hp_ge_r : (n : ℝ) ^ 2 ≤ (p : ℝ) := by exact_mod_cast (by change A.card ^ 2 ≤ p; omega)
  have hrpow_le : (n : ℝ) ^ (3 / 2 : ℝ) ≤ (n : ℝ) ^ 2 := by
    simpa [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num : (3 / 2 : ℝ) ≤ 2)
  have hr1 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r
  by_cases hT1 : T.card ≤ 1
  · have hT_r : (T.card : ℝ) ≤ 1 := by exact_mod_cast hT1
    calc (T.card : ℝ) / (p : ℝ)
        ≤ 1 / (n : ℝ) ^ 2 := div_le_div₀ zero_le_one hT_r (by positivity) hp_ge_r
      _ ≤ 36000 * ((r + 1 : ℕ) : ℝ) ^ 2 / (n : ℝ) ^ (3 / 2 : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hn_pos _)]
          nlinarith [sq_nonneg (((r + 1 : ℕ) : ℝ) - 1)]
  push Not at hT1
  have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
  let m : ℕ := Nat.floor (Real.sqrt ((n : ℝ) / (36 * ((r + 1 : ℕ) : ℝ))))
  have hm_ge1 : 1 ≤ m := by
    refine Nat.le_floor ?_
    rw [Nat.cast_one, Real.le_sqrt (by norm_num) (by positivity), one_pow,
      le_div_iff₀ (by positivity)]
    have h2 : ((36 * (r + 1) : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hr
    push_cast at h2 ⊢; linarith
  have hm_sq_le : 36 * ((m : ℝ) ^ 2) * ((r + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
    have h1 : (m : ℝ) ≤ Real.sqrt ((n : ℝ) / (36 * ((r + 1 : ℕ) : ℝ))) :=
      Nat.floor_le (Real.sqrt_nonneg _)
    have h2 : (m : ℝ) ^ 2 ≤ (n : ℝ) / (36 * ((r + 1 : ℕ) : ℝ)) :=
      (pow_le_pow_left₀ (Nat.cast_nonneg m) h1 2).trans_eq (Real.sq_sqrt (by positivity))
    rw [le_div_iff₀ (by positivity)] at h2; linarith
  have hn_le_m_sq : (n : ℝ) ≤ 144 * ((m : ℝ) ^ 2) * ((r + 1 : ℕ) : ℝ) := by
    have h1 : Real.sqrt ((n : ℝ) / (36 * ((r + 1 : ℕ) : ℝ))) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hm1_le : (m : ℝ) + 1 ≤ 2 * (m : ℝ) := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge1
      linarith
    have h2 : (n : ℝ) / (36 * ((r + 1 : ℕ) : ℝ)) ≤ (2 * (m : ℝ)) ^ 2 :=
      (Real.sq_sqrt (by positivity)).symm.trans_le
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) (h1.le.trans hm1_le) 2)
    rw [div_le_iff₀ (by positivity)] at h2; linarith
  let K_A : Finset (ZMod p) := A.image fun x : ℤ ↦ (x : ZMod p)
  have hKA_card : K_A.card = n :=
    Finset.card_image_of_injOn (injOn_zmod_of_two_mul_sum_natAbs_lt hp_inj_A)
  have hparseval := zmod_parseval_finset K_A
  rw [hKA_card] at hparseval
  have hM_norm_sq := halasz_zmod_sumset_real_part_ge (T := T) (m := m)
    (fun a ha ↦ (Finset.mem_filter.mp ha).2) (by linarith) hp_inj_A
  let M_set : Finset (ZMod p) := zmodMSumset m T
  have hM_card_le : (M_set.card : ℝ) * ((n : ℝ) ^ 2 / 4) ≤ (p : ℝ) * (n : ℝ) := by
    calc (M_set.card : ℝ) * ((n : ℝ) ^ 2 / 4)
        = ∑ _ ∈ M_set, ((n : ℝ) / 2) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ b ∈ M_set,
            ‖∑ y ∈ K_A, Complex.exp (2 * Real.pi * Complex.I * ((b * y).val : ℂ) / (p : ℂ))‖ ^ 2 :=
            Finset.sum_le_sum hM_norm_sq
      _ ≤ ∑ b : ZMod p,
            ‖∑ y ∈ K_A, Complex.exp (2 * Real.pi * Complex.I * ((b * y).val : ℂ) / (p : ℂ))‖ ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      _ = (p : ℝ) * (n : ℝ) := hparseval
  have hM_lt_p : M_set.card < p := by
    have h1 : (M_set.card : ℝ) * (n : ℝ) ≤ 4 * (p : ℝ) := by nlinarith
    have h2 : (M_set.card : ℝ) < (p : ℝ) := by
      nlinarith [show (64 : ℝ) ≤ (n : ℝ) by exact_mod_cast hA]
    exact Nat.cast_lt.mp h2
  have hcd := card_zmodMSumset_ge (Fact.out : p.Prime) hT_ne m hm_ge1
  have hcd_nat : m * (T.card - 1) + 1 ≤ M_set.card := by
    have h1 : min p (m * (T.card - 1) + 1) ≤ M_set.card := hcd
    omega
  have hT_m_le : (m : ℝ) * ((T.card : ℝ) - 1) ≤ (M_set.card : ℝ) := by
    have h2 : ((m * (T.card - 1) : ℕ) : ℝ) ≤ (M_set.card : ℝ) := Nat.cast_le.mpr (by omega)
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ T.card), Nat.cast_one] at h2; exact h2
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_ge1
  have hT_div : (T.card : ℝ) / (p : ℝ) ≤ 4 / ((m : ℝ) * (n : ℝ)) + 1 / (p : ℝ) := by
    rw [div_le_iff₀ hp_pos]
    have h2 : (T.card : ℝ) - 1 ≤ 4 * (p : ℝ) / ((m : ℝ) * (n : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      calc ((T.card : ℝ) - 1) * ((m : ℝ) * (n : ℝ))
          = ((m : ℝ) * ((T.card : ℝ) - 1)) * (n : ℝ) := by ring
        _ ≤ (M_set.card : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right hT_m_le hn_pos.le
        _ ≤ 4 * (p : ℝ) := by nlinarith
    have h3 : (4 / ((m : ℝ) * (n : ℝ)) + 1 / (p : ℝ)) * (p : ℝ) =
        4 * (p : ℝ) / ((m : ℝ) * (n : ℝ)) + 1 := by field_simp [hp_pos.ne']
    linarith
  have h_step1 :
      4 / ((m : ℝ) * (n : ℝ)) ≤ 48 * Real.sqrt ((r + 1 : ℕ) : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) := by
    have h_sqrt_m :
        (n : ℝ) ≤ 12 * Real.sqrt ((r + 1 : ℕ) : ℝ) * (m : ℝ) * Real.sqrt (n : ℝ) := by
      have hsq : (n : ℝ) ^ 2 ≤
          (12 * Real.sqrt ((r + 1 : ℕ) : ℝ) * (m : ℝ) * Real.sqrt (n : ℝ)) ^ 2 := by
        calc (n : ℝ) ^ 2 = (n : ℝ) * (n : ℝ) := sq (n : ℝ)
          _ ≤ (144 * ((m : ℝ) ^ 2) * ((r + 1 : ℕ) : ℝ)) * (n : ℝ) :=
              mul_le_mul_of_nonneg_right hn_le_m_sq hn_pos.le
          _ = 144 * ((m : ℝ) ^ 2) * (Real.sqrt ((r + 1 : ℕ) : ℝ) ^ 2 * Real.sqrt (n : ℝ) ^ 2) := by
              rw [Real.sq_sqrt (by positivity), Real.sq_sqrt hn_pos.le]; ring
          _ = (12 * Real.sqrt ((r + 1 : ℕ) : ℝ) * (m : ℝ) * Real.sqrt (n : ℝ)) ^ 2 := by ring
      nlinarith [show 0 < (n : ℝ) +
        12 * Real.sqrt ((r + 1 : ℕ) : ℝ) * (m : ℝ) * Real.sqrt (n : ℝ) by positivity]
    have hrpow_eq : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * Real.sqrt (n : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hn_pos, Real.rpow_one,
        Real.sqrt_eq_rpow]
    rw [hrpow_eq, div_le_div_iff₀ (by positivity) (by positivity)]
    calc 4 * ((n : ℝ) * Real.sqrt (n : ℝ)) = 4 * (n : ℝ) * Real.sqrt (n : ℝ) := by ring
      _ ≤ 4 * (12 * Real.sqrt ((r + 1 : ℕ) : ℝ) * (m : ℝ) * Real.sqrt (n : ℝ)) *
            Real.sqrt (n : ℝ) := by gcongr
      _ = 48 * Real.sqrt ((r + 1 : ℕ) : ℝ) * ((m : ℝ) * (n : ℝ)) := by
            have hsq := Real.mul_self_sqrt hn_pos.le
            linear_combination 48 * Real.sqrt ((r + 1 : ℕ) : ℝ) * (m : ℝ) * hsq
  have h_step2 : 1 / (p : ℝ) ≤ ((r + 1 : ℕ) : ℝ) ^ 2 / (n : ℝ) ^ (3 / 2 : ℝ) := by
    calc 1 / (p : ℝ) ≤ 1 / (n : ℝ) ^ 2 := div_le_div₀ zero_le_one le_rfl (by positivity) hp_ge_r
      _ ≤ ((r + 1 : ℕ) : ℝ) ^ 2 / (n : ℝ) ^ (3 / 2 : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hn_pos _)]
          nlinarith [sq_nonneg (((r + 1 : ℕ) : ℝ) - 1)]
  have h_sqrt_le_sq : Real.sqrt ((r + 1 : ℕ) : ℝ) ≤ ((r + 1 : ℕ) : ℝ) ^ 2 := by
    have h1 : Real.sqrt ((r + 1 : ℕ) : ℝ) ≤ ((r + 1 : ℕ) : ℝ) :=
      (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq (by positivity))
    nlinarith
  calc (T.card : ℝ) / (p : ℝ) ≤ 4 / ((m : ℝ) * (n : ℝ)) + 1 / (p : ℝ) := hT_div
    _ ≤ 48 * Real.sqrt ((r + 1 : ℕ) : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) +
          ((r + 1 : ℕ) : ℝ) ^ 2 / (n : ℝ) ^ (3 / 2 : ℝ) := add_le_add h_step1 h_step2
    _ ≤ 36000 * ((r + 1 : ℕ) : ℝ) ^ 2 / (n : ℝ) ^ (3 / 2 : ℝ) := by
          rw [← add_div, div_le_div_iff₀ (Real.rpow_pos_of_pos hn_pos _)
            (Real.rpow_pos_of_pos hn_pos _)]
          nlinarith [Real.rpow_pos_of_pos hn_pos (3 / 2 : ℝ)]

private lemma halasz_level_set_bound {A : Finset ℤ} (hA : 64 ≤ A.card) (r : ℕ) :
    volume.real {v ∈ Set.Ioc (0 : ℝ) 1 |
      ∑ x ∈ A, Real.sin (Real.pi * v * (x : ℝ)) ^ 2 ≤ 8 * ((r + 1 : ℕ) : ℝ)} ≤
      36000 * ((r + 1 : ℕ) : ℝ) ^ 2 / (A.card : ℝ) ^ (3 / 2 : ℝ) := by
  let n : ℕ := A.card
  have hn_pos : (0 : ℝ) < n := by positivity
  by_cases hnr : n < 36 * (r + 1)
  · have hvol_le : volume.real {v ∈ Set.Ioc (0 : ℝ) 1 |
        ∑ x ∈ A, Real.sin (Real.pi * v * (x : ℝ)) ^ 2 ≤ 8 * ((r + 1 : ℕ) : ℝ)} ≤ 1 := by
      have hsub : volume.real {v ∈ Set.Ioc (0 : ℝ) 1 |
          ∑ x ∈ A, Real.sin (Real.pi * v * (x : ℝ)) ^ 2 ≤ 8 * ((r + 1 : ℕ) : ℝ)} ≤
          volume.real (Set.Ioc (0 : ℝ) 1) := measureReal_mono (fun _ hv ↦ hv.1) (by simp)
      simpa [Measure.real] using hsub
    have hnr_r : (n : ℝ) ≤ 36 * ((r + 1 : ℕ) : ℝ) := by exact_mod_cast hnr.le
    have hrpow_le : (n : ℝ) ^ (3 / 2 : ℝ) ≤ (n : ℝ) ^ 2 := by
      simpa [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num : (3 / 2 : ℝ) ≤ 2)
    have hr1 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hn_pos _)]
    nlinarith [Real.rpow_pos_of_pos hn_pos (3 / 2 : ℝ), sq_nonneg (((r + 1 : ℕ) : ℝ) - 1)]
  push Not at hnr
  let B_abs : ℕ := ∑ x ∈ A, x.natAbs
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes
    (max (Nat.ceil (2 * Real.pi * (B_abs : ℝ)) + 1) (max (2 * B_abs + 2) (n ^ 2 + 1)))
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_lip : 2 * Real.pi * (B_abs : ℝ) ≤ (p : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (by omega) ((le_max_left _ _).trans hp_ge)))
  have hp_inj_A : 2 * B_abs + 2 ≤ p := (le_max_left _ _).trans ((le_max_right _ _).trans hp_ge)
  have hp_ge_n2 : n ^ 2 + 1 ≤ p := (le_max_right _ _).trans ((le_max_right _ _).trans hp_ge)
  exact (halasz_level_set_vol_le_card_div r p hp_lip).trans
    (halasz_good_residues_card_div_le hA r p hnr hp_inj_A hp_ge_n2)

end PointwiseSumset

private lemma periodic_sublevel_doubling {S : ℝ → ℝ} (hS_cont : Continuous S)
    (hS_per : Function.Periodic S 1) {c₁ c₂ : ℝ}
    (h_tri : ∀ u v : ℝ, S u ≤ c₁ → S (u + v) ≤ c₁ → S v ≤ c₂) :
    volume.real {v ∈ Set.Ioc (0 : ℝ) 1 | S v ≤ c₁} ≤
      volume.real {v ∈ Set.Ioc (0 : ℝ) 1 | S v ≤ c₂} := by
  let E₁ : Set ℝ := {v ∈ Set.Ioc (0 : ℝ) 1 | S v ≤ c₁}
  let E₂ : Set ℝ := {v ∈ Set.Ioc (0 : ℝ) 1 | S v ≤ c₂}
  let φ : ℝ → ℝ := {v : ℝ | S v ≤ c₁}.indicator 1
  have hφ_per : Function.Periodic φ 1 := fun v ↦ by
    simp only [φ, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, hS_per v]
  have hφ_meas : Measurable φ :=
    Measurable.indicator measurable_const (measurableSet_le hS_cont.measurable measurable_const)
  have hφ_bdd : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1 := fun x ↦ by
    simp only [φ, Set.indicator_apply, Pi.one_apply]; split_ifs <;> norm_num
  have h_intOn : ∀ {g : ℝ → ℝ}, Measurable g → (∀ u, 0 ≤ g u ∧ g u ≤ 1) →
      IntervalIntegrable g volume 0 1 := fun hg hb ↦ by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine IntegrableOn.of_bound (by simp [Real.volume_Ioc]) hg.aestronglyMeasurable 1 ?_
    filter_upwards with u
    rw [Real.norm_eq_abs, abs_of_nonneg (hb u).1]; exact (hb u).2
  have hφ_int : ∫ u in (0 : ℝ)..1, φ u = volume.real E₁ := by
    have hE_meas : MeasurableSet E₁ :=
      measurableSet_Ioc.inter (measurableSet_le hS_cont.measurable measurable_const)
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_indicator measurableSet_Ioc]
    have h_ind_eq : (Set.Ioc (0 : ℝ) 1).indicator φ = E₁.indicator 1 := by
      ext u; simp only [φ, E₁, Set.indicator_apply, Set.mem_ofPred_eq]
      by_cases hu : u ∈ Set.Ioc (0 : ℝ) 1 <;> simp [hu]
    rw [h_ind_eq, integral_indicator hE_meas]
    simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]
  have hauto := periodic_unit_autocorrelation_sq hφ_meas hφ_bdd hφ_per
  rw [hφ_int] at hauto
  have h_inner_le : ∀ v ∈ Set.Ioc (0 : ℝ) 1,
      ∫ u in (0 : ℝ)..1, φ u * φ (u + v) ≤ E₂.indicator (fun _ ↦ volume.real E₁) v := by
    intro v hv
    by_cases hvF : v ∈ E₂
    · simp only [Set.indicator_of_mem hvF]
      rw [← hφ_int]
      refine intervalIntegral.integral_mono_on zero_le_one
        (h_intOn (hφ_meas.mul (hφ_meas.comp (measurable_id.add_const v))) fun u ↦
          ⟨mul_nonneg (hφ_bdd u).1 (hφ_bdd (u + v)).1, by
            nlinarith [(hφ_bdd u).1, (hφ_bdd u).2, (hφ_bdd (u + v)).1, (hφ_bdd (u + v)).2]⟩)
        (h_intOn hφ_meas hφ_bdd) fun u _ ↦ by
          nlinarith [(hφ_bdd u).1, (hφ_bdd (u + v)).1, (hφ_bdd (u + v)).2]
    · simp only [Set.indicator_of_notMem hvF]
      have hzero : ∀ u : ℝ, φ u * φ (u + v) = 0 := fun u ↦ by
        by_cases hu : S u ≤ c₁
        · by_cases huv : S (u + v) ≤ c₁
          · exact False.elim (hvF ⟨hv, h_tri u v hu huv⟩)
          · simp only [φ, Set.indicator_apply, Set.mem_ofPred_eq, huv, ↓reduceIte, mul_zero]
        · simp only [φ, Set.indicator_apply, Set.mem_ofPred_eq, hu, ↓reduceIte, zero_mul]
      simp [hzero]
  have h_outer : ∫ v in (0 : ℝ)..1, (∫ u in (0 : ℝ)..1, φ u * φ (u + v)) ≤
      volume.real E₁ * volume.real E₂ := by
    have hF_meas : MeasurableSet E₂ :=
      measurableSet_Ioc.inter (measurableSet_le hS_cont.measurable measurable_const)
    have hint_lhs : IntegrableOn (fun v ↦ ∫ u in (0 : ℝ)..1, φ u * φ (u + v)) (Set.Ioc 0 1) := by
      simp_rw [intervalIntegral.integral_of_le zero_le_one]
      have hmeas_2d : Measurable fun p : ℝ × ℝ ↦ φ p.2 * φ (p.2 + p.1) :=
        (hφ_meas.comp measurable_snd).mul (hφ_meas.comp (measurable_snd.add measurable_fst))
      refine IntegrableOn.of_bound (by simp [Real.volume_Ioc])
        hmeas_2d.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable 1 ?_
      filter_upwards with v
      rw [Real.norm_eq_abs, ← intervalIntegral.integral_of_le zero_le_one,
        abs_of_nonneg (intervalIntegral.integral_nonneg zero_le_one fun u _ ↦
          mul_nonneg (hφ_bdd u).1 (hφ_bdd (u + v)).1)]
      calc ∫ u in (0 : ℝ)..1, φ u * φ (u + v)
          ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) :=
            intervalIntegral.integral_mono_on zero_le_one
              (h_intOn (hφ_meas.mul (hφ_meas.comp (measurable_id.add_const v))) fun u ↦
                ⟨mul_nonneg (hφ_bdd u).1 (hφ_bdd (u + v)).1, by
                  nlinarith [(hφ_bdd u).1, (hφ_bdd u).2, (hφ_bdd (u + v)).1, (hφ_bdd (u + v)).2]⟩)
              (continuous_const.intervalIntegrable 0 1) fun u _ ↦ by
                nlinarith [(hφ_bdd u).1, (hφ_bdd u).2, (hφ_bdd (u + v)).1, (hφ_bdd (u + v)).2]
        _ = 1 := by simp
    have hint_rhs : IntegrableOn (E₂.indicator fun _ ↦ volume.real E₁) (Set.Ioc 0 1) :=
      (integrableOn_const (by simp [Real.volume_Ioc])).indicator hF_meas
    calc ∫ v in (0 : ℝ)..1, (∫ u in (0 : ℝ)..1, φ u * φ (u + v))
        = ∫ v in Set.Ioc (0 : ℝ) 1, (∫ u in (0 : ℝ)..1, φ u * φ (u + v)) :=
          intervalIntegral.integral_of_le zero_le_one
      _ ≤ ∫ v in Set.Ioc (0 : ℝ) 1, E₂.indicator (fun _ ↦ volume.real E₁) v :=
          setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioc h_inner_le
      _ = volume.real E₁ * volume.real E₂ := by
          rw [integral_indicator hF_meas, setIntegral_const, smul_eq_mul, mul_comm]
          congr 1
          simp only [Measure.real, Measure.restrict_apply hF_meas,
            Set.inter_eq_left.mpr (fun x (hx : x ∈ E₂) ↦ hx.1)]
  have h_sq_le : volume.real E₁ ^ 2 ≤ volume.real E₁ * volume.real E₂ := hauto.symm.trans_le h_outer
  have hE1_nn : 0 ≤ volume.real E₁ := measureReal_nonneg
  have hE2_nn : 0 ≤ volume.real E₂ := measureReal_nonneg
  change volume.real E₁ ≤ volume.real E₂
  clear_value E₁ E₂
  clear hauto h_outer h_inner_le hφ_int h_intOn hφ_bdd hφ_meas hφ_per φ
  nlinarith

private lemma halasz_level_doubling (A : Finset ℤ) (r : ℕ) :
    volume.real {v ∈ Set.Ioc (0 : ℝ) 1 |
      (∑ x ∈ A, Real.sin (Real.pi * v * (x : ℝ)) ^ 2) ≤ 2 * ((r + 1 : ℕ) : ℝ)} ≤
    volume.real {v ∈ Set.Ioc (0 : ℝ) 1 |
      (∑ x ∈ A, Real.sin (Real.pi * v * (x : ℝ)) ^ 2) ≤ 8 * ((r + 1 : ℕ) : ℝ)} := by
  let S_v : ℝ → ℝ := fun v ↦ ∑ x ∈ A, Real.sin (Real.pi * v * (x : ℝ)) ^ 2
  have hS_cont : Continuous S_v := continuous_sum_finset A _ fun x _ ↦
    (Real.continuous_sin.comp ((continuous_const.mul continuous_id).mul continuous_const)).pow 2
  have hS_per : Function.Periodic S_v 1 := fun v ↦ by
    dsimp [S_v]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    have : Real.pi * (v + 1) * (x : ℝ) = Real.pi * v * (x : ℝ) + (x : ℝ) * Real.pi := by ring
    rw [this, Real.sin_add_int_mul_pi, mul_pow]
    have : ((-1 : ℝ) ^ x) ^ 2 = ((-1 : ℝ) ^ (2 : ℕ)) ^ x := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
    rw [this]; norm_num
  refine periodic_sublevel_doubling hS_cont hS_per fun u v hu huv ↦ ?_
  have htri : S_v v ≤ 2 * (S_v (u + v) + S_v u) := by
    calc S_v v = ∑ x ∈ A, Real.sin (Real.pi * (u + v) * (x : ℝ) -
          Real.pi * u * (x : ℝ)) ^ 2 := Finset.sum_congr rfl fun x _ ↦ by congr 1; ring_nf
      _ ≤ ∑ x ∈ A, 2 * (Real.sin (Real.pi * (u + v) * (x : ℝ)) ^ 2 +
            Real.sin (Real.pi * u * (x : ℝ)) ^ 2) :=
            Finset.sum_le_sum fun x _ ↦ sin_sq_sub_le_two_mul_add _ _
      _ = 2 * (S_v (u + v) + S_v u) := by
            simp only [S_v, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

private lemma summable_exp_neg_mul_quad :
    Summable fun r : ℕ ↦ Real.exp (-(r : ℝ)) * (36000 * ((r + 1 : ℕ) : ℝ) ^ 2) := by
  have hexp_lt : ‖Real.exp (-1)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_lt_one_iff]; exact neg_one_lt_zero
  have hbase : Summable fun n : ℕ ↦ (n : ℝ) ^ 2 * Real.exp (-1) ^ n :=
    summable_pow_mul_geometric_of_norm_lt_one 2 hexp_lt
  have hpoly : Summable fun r : ℕ ↦ ((r + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-((r + 1 : ℕ) : ℝ)) := by
    refine ((summable_nat_add_iff 1).mpr hbase).congr fun r ↦ ?_
    rw [← Real.exp_nat_mul]; congr 2; push_cast; ring
  refine (hpoly.mul_left (36000 * Real.exp 1)).congr fun r ↦ ?_
  have hexp_eq : Real.exp (-(r : ℝ)) = Real.exp 1 * Real.exp (-((r + 1 : ℕ) : ℝ)) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  rw [hexp_eq]; ring

private lemma pointwise_prod_abs_cos_le_sum_exp (A : Finset ℤ) {v : ℝ}
    (hv : v ∈ Set.Ioc (0 : ℝ) 1) :
    (∏ x ∈ A, |Real.cos (Real.pi * v * (x : ℝ))|) ≤
      ∑ r ∈ Finset.range (A.card + 1), Real.exp (-(r : ℝ)) *
        ({w ∈ Set.Ioc (0 : ℝ) 1 |
          ∑ x ∈ A, Real.sin (Real.pi * w * (x : ℝ)) ^ 2 ≤
            2 * ((r + 1 : ℕ) : ℝ)}.indicator 1 v) := by
  have hprod_le : (∏ x ∈ A, |Real.cos (Real.pi * v * (x : ℝ))|) ≤
      ∏ x ∈ A, Real.exp (-Real.sin (Real.pi * v * (x : ℝ)) ^ 2 / 2) := by
    classical
    induction A using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
      rw [Finset.prod_insert hx, Finset.prod_insert hx]
      exact mul_le_mul (abs_cos_le_exp_neg_sin_sq_div_two _) ih
        (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (Real.exp_nonneg _)
  let S_v : ℝ := ∑ x ∈ A, Real.sin (Real.pi * v * (x : ℝ)) ^ 2
  have hS_nonneg : 0 ≤ S_v := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hS_le : S_v ≤ (A.card : ℝ) :=
    (Finset.sum_le_sum fun _ _ ↦ Real.sin_sq_le_one _).trans_eq (by simp)
  let r₀ : ℕ := Nat.floor (S_v / 2)
  have hr₀_le : r₀ ≤ A.card := Nat.floor_le_of_le (by linarith)
  have hvEr₀ : v ∈ {w ∈ Set.Ioc (0 : ℝ) 1 |
      ∑ x ∈ A, Real.sin (Real.pi * w * (x : ℝ)) ^ 2 ≤ 2 * ((r₀ + 1 : ℕ) : ℝ)} := by
    refine ⟨hv, ?_⟩
    have hlt := (Nat.lt_floor_add_one (S_v / 2)).le
    dsimp only [S_v, r₀] at hlt ⊢; push_cast at hlt ⊢; linarith
  have hf_le_exp : (∏ x ∈ A, |Real.cos (Real.pi * v * (x : ℝ))|) ≤ Real.exp (-(r₀ : ℝ)) := by
    calc (∏ x ∈ A, |Real.cos (Real.pi * v * (x : ℝ))|)
        ≤ ∏ x ∈ A, Real.exp (-Real.sin (Real.pi * v * (x : ℝ)) ^ 2 / 2) := hprod_le
      _ = Real.exp (-S_v / 2) := by
          rw [← Real.exp_sum]; congr 1
          simp only [S_v, div_eq_mul_inv, ← Finset.sum_mul, ← Finset.sum_neg_distrib]
      _ ≤ Real.exp (-(r₀ : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          have hfl : (r₀ : ℝ) ≤ S_v / 2 := Nat.floor_le (by positivity); linarith
  calc (∏ x ∈ A, |Real.cos (Real.pi * v * (x : ℝ))|)
      ≤ Real.exp (-(r₀ : ℝ)) * ({w ∈ Set.Ioc (0 : ℝ) 1 |
          ∑ x ∈ A, Real.sin (Real.pi * w * (x : ℝ)) ^ 2 ≤
            2 * ((r₀ + 1 : ℕ) : ℝ)}.indicator 1 v) := by
        rw [Set.indicator_of_mem hvEr₀, Pi.one_apply, mul_one]; exact hf_le_exp
    _ ≤ ∑ r ∈ Finset.range (A.card + 1), Real.exp (-(r : ℝ)) *
          ({w ∈ Set.Ioc (0 : ℝ) 1 |
            ∑ x ∈ A, Real.sin (Real.pi * w * (x : ℝ)) ^ 2 ≤
              2 * ((r + 1 : ℕ) : ℝ)}.indicator 1 v) :=
        Finset.single_le_sum
          (f := fun r : ℕ ↦ Real.exp (-(r : ℝ)) * ({w ∈ Set.Ioc (0 : ℝ) 1 |
            ∑ x ∈ A, Real.sin (Real.pi * w * (x : ℝ)) ^ 2 ≤
              2 * ((r + 1 : ℕ) : ℝ)}.indicator 1 v))
          (fun _ _ ↦ mul_nonneg (Real.exp_nonneg _)
            (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hr₀_le))

private lemma integral_abs_prod_cos_le_of_injOn_ge_64 {n : ℕ} {a : ℕ → ℤ}
    (hinj : Set.InjOn a (Finset.range n)) (hn64 : 64 ≤ n) :
    ∫ t in (0 : ℝ)..Real.pi, ∏ k ∈ Finset.range n, |Real.cos (t * (a k : ℝ))| ≤
      (Real.pi * ∑' r : ℕ, Real.exp (-(r : ℝ)) * (36000 * ((r + 1 : ℕ) : ℝ) ^ 2)) /
        (n : ℝ) ^ (3 / 2 : ℝ) := by
  let A : Finset ℤ := (Finset.range n).image a
  have hA_card : A.card = n := by dsimp [A]; rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hA_ge64 : 64 ≤ A.card := hA_card ▸ hn64
  let S_v : ℝ → ℝ := fun v ↦ ∑ x ∈ A, Real.sin (Real.pi * v * (x : ℝ)) ^ 2
  let f_v : ℝ → ℝ := fun v ↦ ∏ x ∈ A, |Real.cos (Real.pi * v * (x : ℝ))|
  have hS_cont : Continuous S_v := continuous_sum_finset A _ fun x _ ↦
    (Real.continuous_sin.comp ((continuous_const.mul continuous_id).mul continuous_const)).pow 2
  have hf_cont : Continuous f_v := continuous_prod_finset A _ fun x _ ↦
    (Real.continuous_cos.comp ((continuous_const.mul continuous_id).mul continuous_const)).abs
  have h_subst : ∫ t in (0 : ℝ)..Real.pi, ∏ k ∈ Finset.range n, |Real.cos (t * (a k : ℝ))| =
      Real.pi * ∫ v in (0 : ℝ)..1, f_v v := by
    have hprod_eq : ∀ v : ℝ, (∏ k ∈ Finset.range n, |Real.cos ((Real.pi * v) * (a k : ℝ))|) =
        f_v v := fun v ↦ by dsimp [f_v, A]; rw [Finset.prod_image hinj]
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun t ↦ ∏ k ∈ Finset.range n, |Real.cos (t * (a k : ℝ))|) Real.pi_ne_zero (a := 0) (b := 1)
    simp only [mul_zero, mul_one, smul_eq_mul, hprod_eq] at hcomp
    rw [hcomp, ← mul_assoc, mul_inv_cancel₀ Real.pi_ne_zero, one_mul]
  let E : ℕ → Set ℝ := fun r ↦ {v ∈ Set.Ioc (0 : ℝ) 1 | S_v v ≤ 2 * ((r + 1 : ℕ) : ℝ)}
  have hE_meas : ∀ r : ℕ, MeasurableSet (E r) := fun r ↦
    measurableSet_Ioc.inter (measurableSet_le hS_cont.measurable measurable_const)
  have h_int_v : ∫ v in (0 : ℝ)..1, f_v v ≤
      ∑ r ∈ Finset.range (n + 1), Real.exp (-(r : ℝ)) * volume.real (E r) := by
    have hint_term : ∀ r : ℕ,
        IntegrableOn (fun v ↦ Real.exp (-(r : ℝ)) * (E r).indicator 1 v) (Set.Ioc 0 1) :=
      fun r ↦ ((integrableOn_const (by simp [Real.volume_Ioc])).indicator (hE_meas r)).const_mul _
    calc ∫ v in (0 : ℝ)..1, f_v v
        = ∫ v in Set.Ioc (0 : ℝ) 1, f_v v := intervalIntegral.integral_of_le zero_le_one
      _ ≤ ∫ v in Set.Ioc (0 : ℝ) 1,
            ∑ r ∈ Finset.range (n + 1), Real.exp (-(r : ℝ)) * (E r).indicator 1 v :=
          setIntegral_mono_on hf_cont.integrableOn_Ioc
            (integrableOn_finset_sum' (Finset.range (n + 1)) fun r _ ↦ hint_term r)
            measurableSet_Ioc fun v hv ↦ by
              simpa [f_v, E, hA_card] using pointwise_prod_abs_cos_le_sum_exp A hv
      _ = ∑ r ∈ Finset.range (n + 1),
            ∫ v in Set.Ioc (0 : ℝ) 1, Real.exp (-(r : ℝ)) * (E r).indicator 1 v :=
          setIntegral_finset_sum' (Finset.range (n + 1)) fun r _ ↦ hint_term r
      _ = ∑ r ∈ Finset.range (n + 1), Real.exp (-(r : ℝ)) * volume.real (E r) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [integral_const_mul, ← integral_indicator measurableSet_Ioc, Set.indicator_indicator,
            Set.inter_eq_right.mpr (fun x (hx : x ∈ E r) ↦ hx.1), integral_indicator (hE_meas r)]
          simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]
  have h_sum_bound : ∑ r ∈ Finset.range (n + 1), Real.exp (-(r : ℝ)) * volume.real (E r) ≤
      (∑' r : ℕ, Real.exp (-(r : ℝ)) * (36000 * ((r + 1 : ℕ) : ℝ) ^ 2)) /
        (n : ℝ) ^ (3 / 2 : ℝ) := by
    calc ∑ r ∈ Finset.range (n + 1), Real.exp (-(r : ℝ)) * volume.real (E r)
        ≤ ∑ r ∈ Finset.range (n + 1),
            Real.exp (-(r : ℝ)) * (36000 * ((r + 1 : ℕ) : ℝ) ^ 2 / (n : ℝ) ^ (3 / 2 : ℝ)) := by
          refine Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
          have hF_eq : volume.real {v ∈ Set.Ioc (0 : ℝ) 1 | S_v v ≤ 8 * ((r + 1 : ℕ) : ℝ)} ≤
              36000 * ((r + 1 : ℕ) : ℝ) ^ 2 / (n : ℝ) ^ (3 / 2 : ℝ) := by
            simpa [S_v, hA_card] using halasz_level_set_bound hA_ge64 r
          exact (halasz_level_doubling A r).trans hF_eq
      _ = (∑ r ∈ Finset.range (n + 1), Real.exp (-(r : ℝ)) * (36000 * ((r + 1 : ℕ) : ℝ) ^ 2)) /
            (n : ℝ) ^ (3 / 2 : ℝ) := by simp_rw [← mul_div_assoc, ← Finset.sum_div]
      _ ≤ (∑' r : ℕ, Real.exp (-(r : ℝ)) * (36000 * ((r + 1 : ℕ) : ℝ) ^ 2)) /
            (n : ℝ) ^ (3 / 2 : ℝ) :=
          div_le_div_of_nonneg_right
            (summable_exp_neg_mul_quad.sum_le_tsum (Finset.range (n + 1)) fun r _ ↦ by positivity)
            (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  calc ∫ t in (0 : ℝ)..Real.pi, ∏ k ∈ Finset.range n, |Real.cos (t * (a k : ℝ))|
      = Real.pi * ∫ v in (0 : ℝ)..1, f_v v := h_subst
    _ ≤ Real.pi * ((∑' r : ℕ, Real.exp (-(r : ℝ)) * (36000 * ((r + 1 : ℕ) : ℝ) ^ 2)) /
          (n : ℝ) ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (h_int_v.trans h_sum_bound) Real.pi_pos.le
    _ = (Real.pi * ∑' r : ℕ, Real.exp (-(r : ℝ)) * (36000 * ((r + 1 : ℕ) : ℝ) ^ 2)) /
          (n : ℝ) ^ (3 / 2 : ℝ) := by ring

/-- **Sárközi–Szemerédi / Halász cosine-product decay** (Section 2, Theorem `thm:SAR`):
there exists a universal constant `C > 0` such that for any `n ≥ 1` and any sequence of integers
`a : ℕ → ℤ` that is injective on `Finset.range n`,
`∫ t in 0..π, ∏ k < n, |cos (t * a k)| ≤ C / n ^ (3 / 2)`. -/
theorem integral_abs_prod_cos_le_of_injOn :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} {a : ℕ → ℤ},
      Set.InjOn a (Finset.range n) → 1 ≤ n →
      ∫ t in (0 : ℝ)..Real.pi, ∏ k ∈ Finset.range n, |Real.cos (t * (a k : ℝ))| ≤
        C / (n : ℝ) ^ (3 / 2 : ℝ) := by
  let S_exp : ℝ := ∑' r : ℕ, Real.exp (-(r : ℝ)) * (36000 * ((r + 1 : ℕ) : ℝ) ^ 2)
  have hS_pos : 0 < S_exp :=
    Summable.tsum_pos summable_exp_neg_mul_quad (fun r ↦ by positivity) 0 (by positivity)
  refine ⟨max (64 ^ 2 * Real.pi) (Real.pi * S_exp), by positivity, ?_⟩
  intro n a hinj hn1
  by_cases hn64 : n < 64
  · have h_int_le_pi :
        ∫ t in (0 : ℝ)..Real.pi, ∏ k ∈ Finset.range n, |Real.cos (t * (a k : ℝ))| ≤ Real.pi := by
      have hcont_p : Continuous fun t : ℝ ↦ ∏ k ∈ Finset.range n, |Real.cos (t * (a k : ℝ))| :=
        continuous_prod_finset (Finset.range n) _ fun k _ ↦
          (Real.continuous_cos.comp (continuous_id.mul continuous_const)).abs
      exact (intervalIntegral.integral_mono_on Real.pi_pos.le (hcont_p.intervalIntegrable 0 Real.pi)
        (continuous_const.intervalIntegrable 0 Real.pi) fun t _ ↦
          Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ Real.abs_cos_le_one _)).trans_eq
        (by simp)
    have hrpow_le : (n : ℝ) ^ (3 / 2 : ℝ) ≤ (64 : ℝ) ^ 2 := by
      calc (n : ℝ) ^ (3 / 2 : ℝ) ≤ (64 : ℝ) ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hn64.le) (by norm_num)
        _ ≤ (64 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = (64 : ℝ) ^ 2 := Real.rpow_two 64
    calc ∫ t in (0 : ℝ)..Real.pi, ∏ k ∈ Finset.range n, |Real.cos (t * (a k : ℝ))|
        ≤ Real.pi := h_int_le_pi
      _ ≤ (64 ^ 2 * Real.pi) / (n : ℝ) ^ (3 / 2 : ℝ) := by
          rw [le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) _)]; nlinarith [Real.pi_pos]
      _ ≤ max (64 ^ 2 * Real.pi) (Real.pi * S_exp) / (n : ℝ) ^ (3 / 2 : ℝ) :=
          div_le_div_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  push Not at hn64
  exact (integral_abs_prod_cos_le_of_injOn_ge_64 hinj hn64).trans
    (div_le_div_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (Nat.cast_nonneg n) _))

/-- **Theorem 4 (`thm:SAR`)** (Section 2): if `a : ℕ → ℤ` is injective (all step sizes are
distinct integers), then the $\mathbf{a}$-walk is transient almost surely. -/
theorem ae_isTransientAt_of_injective_int {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : IsRademacherSeq X P) {a : ℕ → ℤ} (ha_inj : Function.Injective a) :
    ∀ᵐ ω ∂P, IsTransientAt (fun k ↦ (a k : ℝ)) X ω := by
  obtain ⟨C, _, hC⟩ := integral_abs_prod_cos_le_of_injOn
  refine ae_isTransientAt_of_summable_integral_abs_prod_cos hX a ?_
  rw [← summable_nat_add_iff 1]
  have hp : Summable fun n : ℕ ↦ C * ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
    (((summable_nat_add_iff 1).mpr
      (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2))).mul_left C).congr
      fun n ↦ by rw [Real.rpow_neg (Nat.cast_nonneg (n + 1))]
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hp
  · refine intervalIntegral.integral_nonneg Real.pi_pos.le fun t _ ↦ abs_nonneg _
  · simp_rw [Finset.abs_prod]
    calc ∫ t in (0 : ℝ)..Real.pi, ∏ k ∈ Finset.range (n + 1), |Real.cos (t * (a k : ℝ))|
        ≤ C / ((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) := hC ha_inj.injOn (by omega)
      _ = C * ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
          rw [div_eq_mul_inv, Real.rpow_neg (Nat.cast_nonneg (n + 1))]

/-- **Remark 2(a)** (Section 2): if `a : ℕ → ℤ` has pairwise distinct values starting from some
index `k₀ : ℕ`, then the $\mathbf{a}$-walk is transient almost surely. -/
theorem ae_isTransientAt_of_eventually_injective_int {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : IsRademacherSeq X P) {a : ℕ → ℤ} {k₀ : ℕ}
    (ha_inj : ∀ i j, k₀ ≤ i → k₀ ≤ j → a i = a j → i = j) :
    ∀ᵐ ω ∂P, IsTransientAt (fun k ↦ (a k : ℝ)) X ω := by
  obtain ⟨C, _, hC⟩ := integral_abs_prod_cos_le_of_injOn
  refine ae_isTransientAt_of_summable_integral_abs_prod_cos hX a ?_
  rw [← summable_nat_add_iff (k₀ + 1)]
  have hp : Summable fun m : ℕ ↦ C * ((m + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
    (((summable_nat_add_iff 1).mpr
      (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2))).mul_left C).congr
      fun m ↦ by rw [Real.rpow_neg (Nat.cast_nonneg (m + 1))]
  refine Summable.of_nonneg_of_le (fun m ↦ ?_) (fun m ↦ ?_) hp
  · refine intervalIntegral.integral_nonneg Real.pi_pos.le fun t _ ↦ abs_nonneg _
  · let a' : ℕ → ℤ := fun j ↦ a (k₀ + j)
    have ha'_inj : Function.Injective a' := fun i j h ↦ by
      have := ha_inj (k₀ + i) (k₀ + j) (Nat.le_add_right k₀ i) (Nat.le_add_right k₀ j) h; omega
    have hcont1 :
        Continuous fun t : ℝ ↦ |∏ k ∈ Finset.range (m + (k₀ + 1)), Real.cos (t * (a k : ℝ))| :=
      (continuous_prod_finset (Finset.range (m + (k₀ + 1))) _ fun k _ ↦
        Real.continuous_cos.comp (continuous_id.mul continuous_const)).abs
    have hcont2 : Continuous fun t : ℝ ↦ ∏ j ∈ Finset.range (m + 1), |Real.cos (t * (a' j : ℝ))| :=
      continuous_prod_finset (Finset.range (m + 1)) _ fun j _ ↦
        (Real.continuous_cos.comp (continuous_id.mul continuous_const)).abs
    have h_int_le :
        ∫ t in (0 : ℝ)..Real.pi,
          |∏ k ∈ Finset.range (m + (k₀ + 1)), Real.cos (t * (a k : ℝ))| ≤
        ∫ t in (0 : ℝ)..Real.pi,
          ∏ j ∈ Finset.range (m + 1), |Real.cos (t * (a' j : ℝ))| := by
      refine intervalIntegral.integral_mono_on Real.pi_pos.le
        (hcont1.intervalIntegrable 0 Real.pi) (hcont2.intervalIntegrable 0 Real.pi) fun t _ ↦ ?_
      rw [Finset.abs_prod, ← Finset.prod_range_mul_prod_Ico _ (by omega : k₀ ≤ m + (k₀ + 1))]
      have hpref_le : ∏ k ∈ Finset.range k₀, |Real.cos (t * (a k : ℝ))| ≤ 1 :=
        Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ Real.abs_cos_le_one _)
      have hsuff_eq : ∏ k ∈ Finset.Ico k₀ (m + (k₀ + 1)), |Real.cos (t * (a k : ℝ))| =
          ∏ j ∈ Finset.range (m + 1), |Real.cos (t * (a' j : ℝ))| := by
        refine Finset.prod_bij (fun k _ ↦ k - k₀)
          (fun k hk ↦ by simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega)
          (fun k₁ hk₁ k₂ hk₂ h ↦ by simp only [Finset.mem_Ico] at hk₁ hk₂; omega)
          (fun j hj ↦ ⟨k₀ + j, by
            simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; exact ⟨by omega, by omega⟩,
            by omega⟩)
          (fun k hk ↦ by
            simp only [Finset.mem_Ico] at hk; dsimp [a']
            exact congrArg (fun idx ↦ |Real.cos (t * (a idx : ℝ))|) (by omega : k = k₀ + (k - k₀)))
      rw [hsuff_eq]
      nlinarith [Finset.prod_nonneg (s := Finset.range (m + 1))
        (f := fun j ↦ |Real.cos (t * (a' j : ℝ))|) fun _ _ ↦ abs_nonneg _]
    calc ∫ t in (0 : ℝ)..Real.pi,
          |∏ k ∈ Finset.range (m + (k₀ + 1)), Real.cos (t * (a k : ℝ))|
        ≤ ∫ t in (0 : ℝ)..Real.pi,
            ∏ j ∈ Finset.range (m + 1), |Real.cos (t * (a' j : ℝ))| := h_int_le
      _ ≤ C / ((m + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) := hC ha'_inj.injOn (by omega)
      _ = C * ((m + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
          rw [div_eq_mul_inv, Real.rpow_neg (Nat.cast_nonneg (m + 1))]

/-- **Theorem 3 (`thm:puzzle`)** (Section 2): the $\mathbf{a}$-walk with linear weights
$a_k = k + 1$ ($\mathbf{a} = (1, 2, 3, \dots)$) is transient almost surely. -/
theorem ae_isTransientAt_nat_succ {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : IsRademacherSeq X P) :
    ∀ᵐ ω ∂P, IsTransientAt (fun k ↦ ((k + 1 : ℕ) : ℝ)) X ω := by
  have heq : (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)) = fun k : ℕ ↦ (((k + 1 : ℕ) : ℤ) : ℝ) := by ext k; simp
  rw [heq]; exact ae_isTransientAt_of_injective_int hX fun i j h ↦ by omega

end DistinctIntegers

end Papers.arxiv_2205_14996
