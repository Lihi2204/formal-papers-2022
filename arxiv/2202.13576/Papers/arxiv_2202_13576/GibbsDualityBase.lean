module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
   formalization) from: Parikshit Gopalan, Nina Narodytska, Omer Reingold,
   Vatsal Sharan, and Udi Wieder, "KL Divergence Estimation with Multi-group
   Attribution", arXiv:2202.13576 (v1), https://arxiv.org/abs/2202.13576.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied.
   See README.md. -/

public import PaperLib.InformationTheory.KullbackLeibler.ExponentialWeights
public import Papers.arxiv_2202_13576.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.InformationTheory.KullbackLeibler.Basic

/-!
# Gibbs Distributions and Positive-Regularization Convex Duality

This module defines Gibbs distributions (Eq. `(26)`, `multiacc.tex`, lines 7–15) and
proves primal–dual convex equivalence of MaxEnt and `ℓ₁`-regularized LL-KLIEP for `a > 0`
(Lemma 5.2, `multiacc.tex`, lines 29–37), supporting `Papers.arxiv_2202_13576.MultiaccuracyGap`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Function Filter Topology InformationTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2202_13576

section GibbsAndDuality

variable {α : Type*}

/-- Log-potential `∑_{C ∈ Cfin} λ_C 1_C(x)` of a Gibbs parameter vector `lam : Cfin → ℝ`
(Eq. `(26)`, `multiacc.tex`, line 10). -/
noncomputable def gibbsLogPotential (Cfin : Finset (Set α)) (lam : Cfin → ℝ) (x : α) : ℝ :=
  ∑ C : Cfin, (C.1).indicator (fun _ ↦ lam C) x

/-- Definitional unfolding of `gibbsLogPotential`. -/
theorem gibbsLogPotential_def (Cfin : Finset (Set α)) (lam : Cfin → ℝ) (x : α) :
    gibbsLogPotential Cfin lam x = ∑ C : Cfin, (C.1).indicator (fun _ ↦ lam C) x := by rfl

/-- Gibbs distribution `Q(x) = P(x) exp(∑_{C ∈ Cfin} λ_C 1_C(x) - λ_0)` (Eq. `(26)`),
realized via `InformationTheory.expWeightsUpdate`. -/
noncomputable def gibbsTilt [MeasurableSpace α] (P : Measure α) (Cfin : Finset (Set α))
    (lam : Cfin → ℝ) : Measure α :=
  expWeightsUpdate P (-1) (gibbsLogPotential Cfin lam)

/-- Definitional unfolding of `gibbsTilt`. -/
theorem gibbsTilt_def [MeasurableSpace α] (P : Measure α) (Cfin : Finset (Set α))
    (lam : Cfin → ℝ) :
    gibbsTilt P Cfin lam = expWeightsUpdate P (-1) (gibbsLogPotential Cfin lam) := by rfl

/-- The Gibbs family `G(P, Cfin)` of all Gibbs distributions over `(P, Cfin)` (`multiacc.tex`,
line 8). -/
noncomputable def gibbsFamily [MeasurableSpace α] (P : Measure α) (Cfin : Finset (Set α)) :
    Set (Measure α) :=
  Set.range (gibbsTilt P Cfin)

/-- Membership characterization for `gibbsFamily`. -/
theorem mem_gibbsFamily_iff [MeasurableSpace α] (P : Measure α) (Cfin : Finset (Set α))
    (Q : Measure α) :
    Q ∈ gibbsFamily P Cfin ↔ ∃ lam : Cfin → ℝ, gibbsTilt P Cfin lam = Q := by rfl

/-- The `ℓ₁` parameter norm `‖λ‖₁ = ∑_{C ∈ Cfin} |λ_C|` (`multiacc.tex`, line 14). -/
def gibbsL1Norm {Cfin : Finset (Set α)} (lam : Cfin → ℝ) : ℝ :=
  ∑ C : Cfin, |lam C|

/-- Definitional unfolding of `gibbsL1Norm`. -/
theorem gibbsL1Norm_def {Cfin : Finset (Set α)} (lam : Cfin → ℝ) :
    gibbsL1Norm lam = ∑ C : Cfin, |lam C| := by rfl

/-- `gibbsL1Norm` is always nonnegative. -/
theorem gibbsL1Norm_nonneg {Cfin : Finset (Set α)} (lam : Cfin → ℝ) :
    0 ≤ gibbsL1Norm lam :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

private lemma abs_gibbsLogPotential_le (Cfin : Finset (Set α)) (lam : Cfin → ℝ) (x : α) :
    |gibbsLogPotential Cfin lam x| ≤ gibbsL1Norm lam := by
  rw [gibbsLogPotential_def, gibbsL1Norm_def]
  calc |∑ C : Cfin, (C.1).indicator (fun _ ↦ lam C) x|
      ≤ ∑ C : Cfin, |(C.1).indicator (fun _ ↦ lam C) x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ C : Cfin, |lam C| := by
        refine Finset.sum_le_sum fun C _ ↦ ?_
        by_cases hx : x ∈ C.1 <;> simp [hx]

variable [MeasurableSpace α]

private lemma measurable_gibbsLogPotential [Finite α] [MeasurableSingletonClass α]
    (Cfin : Finset (Set α)) (lam : Cfin → ℝ) :
    Measurable (gibbsLogPotential Cfin lam) :=
  Finset.measurable_sum _ fun C _ ↦ measurable_const.indicator C.1.toFinite.measurableSet

/-- Every Gibbs distribution `gibbsTilt P Cfin lam` over a probability measure `P` on a finite
discrete space is a probability measure. -/
theorem isProbabilityMeasure_gibbsTilt [Finite α] [MeasurableSingletonClass α]
    (P : Measure α) [IsProbabilityMeasure P] (Cfin : Finset (Set α)) (lam : Cfin → ℝ) :
    IsProbabilityMeasure (gibbsTilt P Cfin lam) := by
  rw [gibbsTilt_def]
  exact isProbabilityMeasure_expWeightsUpdate_of_ae_abs_le
    (measurable_gibbsLogPotential Cfin lam).aemeasurable
    (ae_of_all _ (abs_gibbsLogPotential_le Cfin lam)) (-1)

/-- Partition function `Z(lam) = ∑_x P.real {x} * exp(gibbsLogPotential Cfin lam x)`. -/
private noncomputable def gibbsPartitionFn [Fintype α]
    (P : Measure α) (Cfin : Finset (Set α)) (lam : Cfin → ℝ) : ℝ :=
  ∑ x : α, P.real {x} * Real.exp (gibbsLogPotential Cfin lam x)

private lemma integral_exp_gibbsLogPotential_eq [Fintype α] [MeasurableSingletonClass α]
    (P : Measure α) [IsFiniteMeasure P] (Cfin : Finset (Set α)) (lam : Cfin → ℝ) :
    ∫ x, Real.exp (-(-1 : ℝ) * gibbsLogPotential Cfin lam x) ∂P =
      gibbsPartitionFn P Cfin lam := by
  rw [integral_fintype (f := fun x ↦ Real.exp (-(-1 : ℝ) * gibbsLogPotential Cfin lam x))
    (μ := P) Integrable.of_finite]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp [smul_eq_mul]

private lemma gibbsPartitionFn_pos [Fintype α] [MeasurableSingletonClass α]
    (P : Measure α) [IsProbabilityMeasure P] (Cfin : Finset (Set α)) (lam : Cfin → ℝ) :
    0 < gibbsPartitionFn P Cfin lam := by
  have hex : ∃ x : α, 0 < P.real {x} := by
    by_contra! hle
    have hsum : ∑ x : α, P.real {x} = 0 :=
      Finset.sum_eq_zero fun x _ ↦ le_antisymm (hle x) measureReal_nonneg
    have huniv : ∑ x : α, P.real {x} = 1 := by
      rw [← measureReal_biUnion_finset (μ := P) (s := (Finset.univ : Finset α))
        (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy) (fun x _ ↦ measurableSet_singleton x)]
      simp [Set.iUnion_of_singleton, probReal_univ]
    linarith
  obtain ⟨x₀, hx₀⟩ := hex
  refine lt_of_lt_of_le (mul_pos hx₀ (Real.exp_pos (gibbsLogPotential Cfin lam x₀))) ?_
  exact Finset.single_le_sum (f := fun x : α ↦ P.real {x} * Real.exp (gibbsLogPotential Cfin lam x))
    (fun x _ ↦ mul_nonneg measureReal_nonneg (Real.exp_pos _).le) (Finset.mem_univ x₀)

/-- Pointwise singleton probability of `gibbsTilt P Cfin lam` on a finite discrete space. -/
theorem gibbsTilt_real_singleton [Fintype α] [MeasurableSingletonClass α]
    (P : Measure α) [IsProbabilityMeasure P] (Cfin : Finset (Set α)) (lam : Cfin → ℝ) (x : α) :
    (gibbsTilt P Cfin lam).real {x} =
      P.real {x} * Real.exp (gibbsLogPotential Cfin lam x) /
        ∑ y : α, P.real {y} * Real.exp (gibbsLogPotential Cfin lam y) := by
  have hexp_int : Integrable (fun y ↦ Real.exp (-(-1 : ℝ) * gibbsLogPotential Cfin lam y)) P :=
    Integrable.of_finite
  have hx_int : Integrable (({x} : Set α).indicator (fun _ : α ↦ (1 : ℝ)))
      (gibbsTilt P Cfin lam) := by
    have : IsProbabilityMeasure (gibbsTilt P Cfin lam) :=
      isProbabilityMeasure_gibbsTilt P Cfin lam
    exact Integrable.of_finite
  have h1 := integral_indicator_const (μ := gibbsTilt P Cfin lam) (1 : ℝ)
    (measurableSet_singleton x)
  rw [smul_eq_mul, mul_one] at h1
  rw [← h1, gibbsTilt_def, integral_expWeightsUpdate,
    integral_fintype (μ := P) Integrable.of_finite]
  rw [Finset.sum_eq_single x]
  · simp only [Set.indicator_of_mem (Set.mem_singleton x), smul_eq_mul, mul_one, neg_neg, one_mul]
    have hZ : (∫ y : α, Real.exp (gibbsLogPotential Cfin lam y) ∂P) =
        ∑ y : α, P.real {y} * Real.exp (gibbsLogPotential Cfin lam y) := by
      rw [integral_fintype (μ := P) Integrable.of_finite]
      simp [smul_eq_mul]
    rw [hZ]
    ring
  · intro y _ hyx
    simp [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hyx)]
  · intro hx; exact (hx (Finset.mem_univ x)).elim

/-- If `P` charges every singleton positively, then `gibbsTilt P Cfin lam` also charges every
singleton positively. -/
theorem gibbsTilt_pos_of_pos [Finite α] [MeasurableSingletonClass α]
    (P : Measure α) [IsProbabilityMeasure P] (hP : ∀ x : α, 0 < P.real {x})
    (Cfin : Finset (Set α)) (lam : Cfin → ℝ) (x : α) :
    0 < (gibbsTilt P Cfin lam).real {x} := by
  cases nonempty_fintype α
  rw [gibbsTilt_real_singleton]
  exact div_pos (mul_pos (hP x) (Real.exp_pos _)) (gibbsPartitionFn_pos P Cfin lam)

private lemma integral_gibbsLogPotential_eq_sum [Finite α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsFiniteMeasure μ] (Cfin : Finset (Set α)) (lam : Cfin → ℝ) :
    ∫ x, gibbsLogPotential Cfin lam x ∂μ = ∑ C : Cfin, lam C * μ.real C.1 := by
  cases nonempty_fintype α
  rw [integral_fintype (f := gibbsLogPotential Cfin lam) (μ := μ) Integrable.of_finite]
  simp_rw [smul_eq_mul, gibbsLogPotential_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  have hterm : ∀ x : α, μ.real {x} * (C.1).indicator (fun _ ↦ lam C) x =
      lam C * (C.1).indicator (fun y ↦ μ.real {y}) x := fun x ↦ by
    by_cases hx : x ∈ C.1 <;> simp [hx, mul_comm]
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  have hunion : (⋃ x ∈ C.1.toFinite.toFinset, ({x} : Set α)) = C.1 := by ext x; simp
  have hsum_ind : ∑ x : α, (C.1).indicator (fun y ↦ μ.real {y}) x =
      ∑ x ∈ C.1.toFinite.toFinset, μ.real {x} := by
    rw [← Finset.sum_subset (Finset.subset_univ C.1.toFinite.toFinset)]
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      simp [C.1.toFinite.mem_toFinset.mp hx]
    · intro x _ hx
      have hx_not : x ∉ C.1 := fun hxC ↦ hx (C.1.toFinite.mem_toFinset.mpr hxC)
      simp [hx_not]
  rw [hsum_ind]
  conv_rhs => rw [← hunion]
  exact (measureReal_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
    (fun x _ ↦ measurableSet_singleton x)).symm

/-- Variational identity for `klDivReal R (gibbsTilt P Cfin lam)` on a finite discrete space with
full-support `P`. -/
theorem klDivReal_gibbsTilt_right_eq [Fintype α] [MeasurableSingletonClass α]
    (P R : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    (hP : ∀ x : α, 0 < P.real {x}) (Cfin : Finset (Set α)) (lam : Cfin → ℝ) :
    klDivReal R (gibbsTilt P Cfin lam) =
      klDivReal R P - ∑ C : Cfin, lam C * R.real C.1 +
        Real.log (∑ x : α, P.real {x} * Real.exp (gibbsLogPotential Cfin lam x)) := by
  have hPne : ∀ x : α, P {x} ≠ 0 := fun x h0 ↦ by
    have := hP x; simp [Measure.real, h0] at this
  have hkl : klDiv R P ≠ ∞ := klDiv_ne_top_of_forall_singleton_ne_zero R P hPne
  have hm := mirror_descent_variational_eq (P := P) (R := R)
    (measurable_gibbsLogPotential Cfin lam).aemeasurable
    (ae_of_all _ (abs_gibbsLogPotential_le Cfin lam)) hkl (-1)
  rw [← gibbsTilt_def, ← klDivReal_def, ← klDivReal_def,
    integral_gibbsLogPotential_eq_sum R Cfin lam,
    integral_exp_gibbsLogPotential_eq P Cfin lam] at hm
  dsimp [gibbsPartitionFn] at hm
  simp only [Finset.univ_eq_attach] at hm ⊢
  linarith

/-- **Exact primal–dual identity** (Lemma 5.2, `multiacc.tex`, lines 29–37): for any
probability measure `Q`, any Gibbs parameter vector `lam : Cfin → ℝ`, and any `a : ℝ`,
`klDivReal Q P + (klDivReal R (gibbsTilt P Cfin lam) + a * gibbsL1Norm lam) =`
`  klDivReal R P + klDivReal Q (gibbsTilt P Cfin lam) +`
`    ∑ C, (lam C * (Q.real C - R.real C) + a * |lam C|)`. -/
theorem gibbs_primal_dual_identity [Finite α] [MeasurableSingletonClass α]
    (P R Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure R] [IsProbabilityMeasure Q]
    (hP : ∀ x : α, 0 < P.real {x}) (Cfin : Finset (Set α)) (lam : Cfin → ℝ) (a : ℝ) :
    klDivReal Q P + (klDivReal R (gibbsTilt P Cfin lam) + a * gibbsL1Norm lam) =
      klDivReal R P + klDivReal Q (gibbsTilt P Cfin lam) +
        ∑ C : Cfin, (lam C * (Q.real C.1 - R.real C.1) + a * |lam C|) := by
  cases nonempty_fintype α
  have hR := klDivReal_gibbsTilt_right_eq P R hP Cfin lam
  have hQ := klDivReal_gibbsTilt_right_eq P Q hP Cfin lam
  have hsum : ∑ C : Cfin, (lam C * (Q.real C.1 - R.real C.1) + a * |lam C|) =
      (∑ C : Cfin, lam C * Q.real C.1) - (∑ C : Cfin, lam C * R.real C.1) +
        a * gibbsL1Norm lam := by
    rw [gibbsL1Norm_def, Finset.mul_sum]
    simp_rw [mul_sub]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hR, hQ, hsum]
  ring

/-- **Weak duality between MaxEnt and `ℓ₁`-regularized LL-KLIEP** (Lemma 5.2):
for every `Q ∈ multiaccuracyPolytope a R (Cfin : Set (Set α))` and every `lam : Cfin → ℝ`,
`klDivReal R P ≤ klDivReal Q P + (klDivReal R (gibbsTilt P Cfin lam) + a * gibbsL1Norm lam)`. -/
theorem gibbs_weak_duality [Finite α] [MeasurableSingletonClass α]
    (P R : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    (hP : ∀ x : α, 0 < P.real {x}) (Cfin : Finset (Set α)) (a : ℝ)
    {Q : ProbabilityMeasure α} (hQ : Q ∈ multiaccuracyPolytope a R (Cfin : Set (Set α)))
    (lam : Cfin → ℝ) :
    klDivReal R P ≤
      klDivReal (Q : Measure α) P +
        (klDivReal R (gibbsTilt P Cfin lam) + a * gibbsL1Norm lam) := by
  cases nonempty_fintype α
  have hid := gibbs_primal_dual_identity P R (Q : Measure α) hP Cfin lam a
  have hkl_nn : 0 ≤ klDivReal (Q : Measure α) (gibbsTilt P Cfin lam) := klDivReal_nonneg _ _
  have hcs_nn :
      0 ≤ ∑ C : Cfin, (lam C * ((Q : Measure α).real C.1 - R.real C.1) + a * |lam C|) := by
    refine Finset.sum_nonneg fun C _ ↦ ?_
    have hacc : |(Q : Measure α).real C.1 - R.real C.1| ≤ a :=
      (mem_multiaccuracyPolytope_iff a R (Cfin : Set (Set α)) Q).mp hQ C.1
        (Finset.mem_coe.mpr C.2)
    have h1 : -(|lam C| * |(Q : Measure α).real C.1 - R.real C.1|) ≤
        lam C * ((Q : Measure α).real C.1 - R.real C.1) := by
      have := neg_abs_le (lam C * ((Q : Measure α).real C.1 - R.real C.1))
      rwa [abs_mul] at this
    have h2 : |lam C| * |(Q : Measure α).real C.1 - R.real C.1| ≤ |lam C| * a :=
      mul_le_mul_of_nonneg_left hacc (abs_nonneg _)
    linarith
  linarith

/-- **Primal–dual optimality from primal feasibility and complementary slackness**
(Lemma 5.2, `multiacc.tex`, lines 29–37):
if `Q_lam = gibbsTilt P Cfin lam` lies in `multiaccuracyPolytope a R (Cfin : Set (Set α))` and
satisfies `∀ C : Cfin, lam C * (Q_lam.real C.1 - R.real C.1) + a * |lam C| = 0` (which holds
automatically when `a = 0`), then:
1. `Q_lam` minimizes `klDivReal Q P` over `multiaccuracyPolytope a R (Cfin : Set (Set α))`
   (and is its unique minimizer),
2. `lam` minimizes `klDivReal R (gibbsTilt P Cfin lam') + a * gibbsL1Norm lam'` over all `lam'`,
3. `klDivReal R P = klDivReal R Q_lam + klDivReal Q_lam P + a * gibbsL1Norm lam`. -/
theorem gibbs_optimality_of_complementary_slackness [Finite α] [MeasurableSingletonClass α]
    (P R : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    (hP : ∀ x : α, 0 < P.real {x}) (Cfin : Finset (Set α)) (a : ℝ) (lam : Cfin → ℝ)
    (hfeas : (⟨gibbsTilt P Cfin lam, isProbabilityMeasure_gibbsTilt P Cfin lam⟩ :
      ProbabilityMeasure α) ∈ multiaccuracyPolytope a R (Cfin : Set (Set α)))
    (hcs : ∀ C : Cfin, lam C * ((gibbsTilt P Cfin lam).real C.1 - R.real C.1) + a * |lam C| = 0) :
    (∀ Q ∈ multiaccuracyPolytope a R (Cfin : Set (Set α)),
      klDivReal (gibbsTilt P Cfin lam) P ≤ klDivReal (Q : Measure α) P) ∧
    (∀ Q ∈ multiaccuracyPolytope a R (Cfin : Set (Set α)),
      klDivReal (Q : Measure α) P = klDivReal (gibbsTilt P Cfin lam) P →
        (Q : Measure α) = gibbsTilt P Cfin lam) ∧
    (∀ lam' : Cfin → ℝ,
      klDivReal R (gibbsTilt P Cfin lam) + a * gibbsL1Norm lam ≤
        klDivReal R (gibbsTilt P Cfin lam') + a * gibbsL1Norm lam') ∧
    (klDivReal R P =
      klDivReal R (gibbsTilt P Cfin lam) + klDivReal (gibbsTilt P Cfin lam) P +
        a * gibbsL1Norm lam) := by
  cases nonempty_fintype α
  let Q₀ := gibbsTilt P Cfin lam
  have : IsProbabilityMeasure Q₀ := isProbabilityMeasure_gibbsTilt P Cfin lam
  have hid0 := gibbs_primal_dual_identity P R Q₀ hP Cfin lam a
  have hsum0 : ∑ C : Cfin, (lam C * (Q₀.real C.1 - R.real C.1) + a * |lam C|) = 0 :=
    Finset.sum_eq_zero fun C _ ↦ hcs C
  rw [klDivReal_self, hsum0, add_zero, add_zero] at hid0
  have hprimal : ∀ Q ∈ multiaccuracyPolytope a R (Cfin : Set (Set α)),
      klDivReal Q₀ P ≤ klDivReal (Q : Measure α) P := fun Q hQ ↦ by
    have hw := gibbs_weak_duality P R hP Cfin a hQ lam
    dsimp [Q₀] at hid0 ⊢
    linarith
  have hunique : ∀ Q ∈ multiaccuracyPolytope a R (Cfin : Set (Set α)),
      klDivReal (Q : Measure α) P = klDivReal Q₀ P → (Q : Measure α) = Q₀ := fun Q hQ heq ↦ by
    have hidQ := gibbs_primal_dual_identity P R (Q : Measure α) hP Cfin lam a
    have hcs_nn :
        0 ≤ ∑ C : Cfin, (lam C * ((Q : Measure α).real C.1 - R.real C.1) + a * |lam C|) := by
      refine Finset.sum_nonneg fun C _ ↦ ?_
      have hacc : |(Q : Measure α).real C.1 - R.real C.1| ≤ a :=
        (mem_multiaccuracyPolytope_iff a R (Cfin : Set (Set α)) Q).mp hQ C.1
          (Finset.mem_coe.mpr C.2)
      have h1 : -(|lam C| * |(Q : Measure α).real C.1 - R.real C.1|) ≤
          lam C * ((Q : Measure α).real C.1 - R.real C.1) := by
        have := neg_abs_le (lam C * ((Q : Measure α).real C.1 - R.real C.1))
        rwa [abs_mul] at this
      have h2 : |lam C| * |(Q : Measure α).real C.1 - R.real C.1| ≤ |lam C| * a :=
        mul_le_mul_of_nonneg_left hacc (abs_nonneg _)
      linarith
    have hkl_le : klDivReal (Q : Measure α) Q₀ ≤ 0 := by
      simp only [Q₀, Finset.univ_eq_attach] at hid0 hidQ heq hcs_nn ⊢
      linarith
    have hkl_zero : klDivReal (Q : Measure α) Q₀ = 0 :=
      le_antisymm hkl_le (klDivReal_nonneg _ _)
    have hQ₀_pos : ∀ x : α, 0 < Q₀.real {x} := gibbsTilt_pos_of_pos P hP Cfin lam
    have hQ₀_ne : ∀ x : α, Q₀ {x} ≠ 0 := fun x h0 ↦ by
      have := hQ₀_pos x; simp [Measure.real, h0] at this
    exact (klDivReal_eq_zero_iff (klDiv_ne_top_of_forall_singleton_ne_zero _ _ hQ₀_ne)).mp hkl_zero
  have hdual : ∀ lam' : Cfin → ℝ,
      klDivReal R Q₀ + a * gibbsL1Norm lam ≤
        klDivReal R (gibbsTilt P Cfin lam') + a * gibbsL1Norm lam' := fun lam' ↦ by
    have hw := gibbs_weak_duality P R hP Cfin a hfeas lam'
    dsimp [Q₀] at hid0 hw ⊢
    linarith
  exact ⟨hprimal, hunique, hdual, by dsimp [Q₀] at hid0 ⊢; linarith⟩

private lemma hasDerivAt_gibbsPartitionFn_coord [Fintype α]
    (P : Measure α) (Cfin : Finset (Set α)) (lam : Cfin → ℝ)
    (C₀ : Cfin) :
    HasDerivAt (fun t : ℝ ↦ gibbsPartitionFn P Cfin (Function.update lam C₀ (lam C₀ + t)))
      (∑ x ∈ C₀.1.toFinite.toFinset, P.real {x} * Real.exp (gibbsLogPotential Cfin lam x)) 0 := by
  classical
  have hterm : ∀ x : α,
      HasDerivAt (fun t : ℝ ↦ P.real {x} * Real.exp (gibbsLogPotential Cfin
        (Function.update lam C₀ (lam C₀ + t)) x))
        (if x ∈ C₀.1 then P.real {x} * Real.exp (gibbsLogPotential Cfin lam x) else 0) 0 := by
    intro x
    have hpot : ∀ t : ℝ, gibbsLogPotential Cfin (Function.update lam C₀ (lam C₀ + t)) x =
        gibbsLogPotential Cfin lam x + (if x ∈ C₀.1 then t else 0) := by
      intro t
      dsimp only [gibbsLogPotential]
      rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single C₀]
      · by_cases hx : x ∈ C₀.1 <;> simp [hx]
      · intro C _ hC
        by_cases hx : x ∈ C.1 <;> simp [hx, hC]
      · intro hC₀; exact (hC₀ (Finset.mem_univ C₀)).elim
    simp_rw [hpot]
    by_cases hx : x ∈ C₀.1
    · simp only [hx, ↓reduceIte]
      have hd1 : HasDerivAt (fun t : ℝ ↦ gibbsLogPotential Cfin lam x + t) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (gibbsLogPotential Cfin lam x)
      have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (gibbsLogPotential Cfin lam x + t))
          (Real.exp (gibbsLogPotential Cfin lam x + 0) * 1) 0 :=
        Real.hasDerivAt_exp _ |>.comp 0 hd1
      simpa [mul_assoc] using hd2.const_mul (P.real {x})
    · simp only [hx, ↓reduceIte, add_zero]
      exact hasDerivAt_const 0 _
  have hsum := HasDerivAt.sum fun x (_ : x ∈ Finset.univ) ↦ hterm x
  have hsum_val : (∑ x : α,
      (if x ∈ C₀.1 then P.real {x} * Real.exp (gibbsLogPotential Cfin lam x) else 0)) =
      ∑ x ∈ C₀.1.toFinite.toFinset, P.real {x} * Real.exp (gibbsLogPotential Cfin lam x) := by
    rw [← Finset.sum_subset (Finset.subset_univ C₀.1.toFinite.toFinset)]
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      simp [C₀.1.toFinite.mem_toFinset.mp hx]
    · intro x _ hx
      have hx_not : x ∉ C₀.1 := fun hxC ↦ hx (C₀.1.toFinite.mem_toFinset.mpr hxC)
      simp [hx_not]
  have hsum_fn : (∑ x : α, fun t : ℝ ↦ P.real {x} *
      Real.exp (gibbsLogPotential Cfin (Function.update lam C₀ (lam C₀ + t)) x)) =
      fun t : ℝ ↦ gibbsPartitionFn P Cfin (Function.update lam C₀ (lam C₀ + t)) := by
    ext t
    simp [gibbsPartitionFn]
  rw [hsum_val, hsum_fn] at hsum
  exact hsum

private lemma gibbsTilt_real_set_eq [Fintype α] [MeasurableSingletonClass α]
    (P : Measure α) [IsProbabilityMeasure P] (Cfin : Finset (Set α)) (lam : Cfin → ℝ)
    (S : Set α) :
    (gibbsTilt P Cfin lam).real S =
      (∑ x ∈ S.toFinite.toFinset, P.real {x} * Real.exp (gibbsLogPotential Cfin lam x)) /
        gibbsPartitionFn P Cfin lam := by
  have : IsProbabilityMeasure (gibbsTilt P Cfin lam) :=
    isProbabilityMeasure_gibbsTilt P Cfin lam
  have hunion : (⋃ x ∈ S.toFinite.toFinset, ({x} : Set α)) = S := by ext x; simp
  conv_lhs => rw [← hunion]
  rw [measureReal_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
    (fun x _ ↦ measurableSet_singleton x)]
  simp_rw [gibbsTilt_real_singleton P Cfin lam]
  rw [← Finset.sum_div]
  rfl

private lemma hasDerivAt_dualSmoothObj_coord [Finite α] [MeasurableSingletonClass α]
    (P R : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    (hP : ∀ x : α, 0 < P.real {x}) (Cfin : Finset (Set α)) (lam : Cfin → ℝ) (C₀ : Cfin) :
    HasDerivAt (fun t : ℝ ↦ klDivReal R (gibbsTilt P Cfin (Function.update lam C₀ (lam C₀ + t))))
      ((gibbsTilt P Cfin lam).real C₀.1 - R.real C₀.1) 0 := by
  cases nonempty_fintype α
  classical
  have hfn : (fun t : ℝ ↦ klDivReal R (gibbsTilt P Cfin (Function.update lam C₀ (lam C₀ + t)))) =
      fun t : ℝ ↦ klDivReal R P - (∑ C : Cfin, lam C * R.real C.1) - t * R.real C₀.1 +
        Real.log (gibbsPartitionFn P Cfin (Function.update lam C₀ (lam C₀ + t))) := by
    ext t
    rw [klDivReal_gibbsTilt_right_eq P R hP Cfin]
    have hsum : ∑ C : Cfin, Function.update lam C₀ (lam C₀ + t) C * R.real C.1 =
        (∑ C : Cfin, lam C * R.real C.1) + t * R.real C₀.1 := by
      rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Finset.sum_eq_single C₀]
      · simp; ring
      · intro C _ hC; simp [hC]
      · intro hC₀; exact (hC₀ (Finset.mem_univ C₀)).elim
    rw [hsum]
    dsimp [gibbsPartitionFn]
    ring
  rw [hfn]
  have hd_lin : HasDerivAt (fun t : ℝ ↦
      klDivReal R P - (∑ C : Cfin, lam C * R.real C.1) - t * R.real C₀.1) (-R.real C₀.1) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t * R.real C₀.1) (1 * R.real C₀.1) 0 :=
      (hasDerivAt_id (0 : ℝ)).mul_const (R.real C₀.1)
    convert (hasDerivAt_const (0 : ℝ)
      (klDivReal R P - ∑ C : Cfin, lam C * R.real C.1)).sub h1 using 1
    ring
  have hZ_pos : 0 < gibbsPartitionFn P Cfin (Function.update lam C₀ (lam C₀ + 0)) := by
    simpa using gibbsPartitionFn_pos P Cfin lam
  have hd_Z := hasDerivAt_gibbsPartitionFn_coord P Cfin lam C₀
  have hd_log : HasDerivAt
      (fun t : ℝ ↦ Real.log (gibbsPartitionFn P Cfin (Function.update lam C₀ (lam C₀ + t))))
      ((∑ x ∈ C₀.1.toFinite.toFinset, P.real {x} * Real.exp (gibbsLogPotential Cfin lam x)) /
        gibbsPartitionFn P Cfin (Function.update lam C₀ (lam C₀ + 0))) 0 :=
    HasDerivAt.log hd_Z hZ_pos.ne'
  have hZ0 : gibbsPartitionFn P Cfin (Function.update lam C₀ (lam C₀ + 0)) =
      gibbsPartitionFn P Cfin lam := by simp
  rw [hZ0, ← gibbsTilt_real_set_eq P Cfin lam C₀.1] at hd_log
  convert hd_lin.add hd_log using 1
  ring

private lemma continuous_sum_finset {ι X M : Type*} [TopologicalSpace X] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset ι) (f : ι → X → M)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
      have h1 : Continuous (f a) := hf a (Finset.mem_insert_self a s)
      have h2 : Continuous (fun x ↦ ∑ i ∈ s, f i x) :=
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      simpa [Finset.sum_insert ha] using
        (by convert h1.add h2 using 1 : Continuous fun x ↦ f a x + ∑ i ∈ s, f i x)

private lemma continuous_dualObj [Finite α] [MeasurableSingletonClass α]
    (P R : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    (hP : ∀ x : α, 0 < P.real {x}) (Cfin : Finset (Set α)) (a : ℝ) :
    Continuous (fun lam : Cfin → ℝ ↦ klDivReal R (gibbsTilt P Cfin lam) + a * gibbsL1Norm lam) := by
  cases nonempty_fintype α
  have hkl_eq : (fun lam : Cfin → ℝ ↦ klDivReal R (gibbsTilt P Cfin lam) + a * gibbsL1Norm lam) =
      fun lam : Cfin → ℝ ↦ klDivReal R P - (∑ C : Cfin, lam C * R.real C.1) +
        Real.log (gibbsPartitionFn P Cfin lam) + a * gibbsL1Norm lam := by
    ext lam
    rw [klDivReal_gibbsTilt_right_eq P R hP Cfin lam]
    rfl
  rw [hkl_eq]
  have hpot_cont : ∀ x : α, Continuous (fun lam : Cfin → ℝ ↦ gibbsLogPotential Cfin lam x) := by
    intro x
    simp_rw [gibbsLogPotential_def]
    refine continuous_sum_finset _ _ fun C _ ↦ ?_
    by_cases hx : x ∈ C.1
    · simp only [hx, Set.indicator_of_mem]
      exact continuous_apply C
    · simp only [hx, not_false_eq_true, Set.indicator_of_notMem]
      exact continuous_const
  have hZ_cont : Continuous (fun lam : Cfin → ℝ ↦ gibbsPartitionFn P Cfin lam) :=
    continuous_sum_finset _ _ fun x _ ↦
      continuous_const.mul (Real.continuous_exp.comp (hpot_cont x))
  have hl1_cont : Continuous (fun lam : Cfin → ℝ ↦ gibbsL1Norm lam) :=
    continuous_sum_finset _ _ fun C _ ↦ continuous_abs.comp (continuous_apply C)
  exact ((continuous_const.sub (continuous_sum_finset _ _ fun C _ ↦
    (continuous_apply C).mul continuous_const)).add
    (hZ_cont.log fun lam ↦ (gibbsPartitionFn_pos P Cfin lam).ne')).add
    (continuous_const.mul hl1_cont)

/-- **Existence of the primal–dual MaxEnt / `ℓ₁`-regularized LL-KLIEP solution**
(Lemma 5.2, `multiacc.tex`, lines 29–37): for every `a > 0` and full-support `P`,
there exists a Gibbs parameter vector `lam : Cfin → ℝ` whose Gibbs distribution
`Q_lam = gibbsTilt P Cfin lam` lies in `multiaccuracyPolytope a R (Cfin : Set (Set α))` and
simultaneously minimizes `klDivReal Q P` over `multiaccuracyPolytope a R (Cfin : Set (Set α))`
and `klDivReal R (gibbsTilt P Cfin lam') + a * gibbsL1Norm lam'` over all `lam' : Cfin → ℝ`. -/
theorem exists_gibbs_primal_dual_minimizer [Finite α] [MeasurableSingletonClass α]
    (P R : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    (hP : ∀ x : α, 0 < P.real {x}) (Cfin : Finset (Set α)) {a : ℝ} (ha : 0 < a) :
    ∃ lam : Cfin → ℝ,
      (⟨gibbsTilt P Cfin lam, isProbabilityMeasure_gibbsTilt P Cfin lam⟩ :
        ProbabilityMeasure α) ∈ multiaccuracyPolytope a R (Cfin : Set (Set α)) ∧
      (∀ Q ∈ multiaccuracyPolytope a R (Cfin : Set (Set α)),
        klDivReal (gibbsTilt P Cfin lam) P ≤ klDivReal (Q : Measure α) P) ∧
      (∀ lam' : Cfin → ℝ,
        klDivReal R (gibbsTilt P Cfin lam) + a * gibbsL1Norm lam ≤
          klDivReal R (gibbsTilt P Cfin lam') + a * gibbsL1Norm lam') ∧
      (klDivReal R P =
        klDivReal R (gibbsTilt P Cfin lam) + klDivReal (gibbsTilt P Cfin lam) P +
          a * gibbsL1Norm lam) := by
  cases nonempty_fintype α
  let L : (Cfin → ℝ) → ℝ := fun lam ↦ klDivReal R (gibbsTilt P Cfin lam) + a * gibbsL1Norm lam
  let M : ℝ := klDivReal R P / a
  have hcomp : IsCompact (Metric.closedBall (0 : Cfin → ℝ) M) := isCompact_closedBall 0 M
  have h0_mem : (0 : Cfin → ℝ) ∈ Metric.closedBall (0 : Cfin → ℝ) M := by
    simp [M, div_nonneg (klDivReal_nonneg R P) ha.le]
  obtain ⟨lam, _, hmin_ball⟩ :=
    hcomp.exists_isMinOn ⟨0, h0_mem⟩ (continuous_dualObj P R hP Cfin a).continuousOn
  have hL0 : L 0 = klDivReal R P := by
    have hgibbs0 : gibbsTilt P Cfin 0 = P := by
      have hpot0 : gibbsLogPotential Cfin 0 = 0 := by
        ext x; simp [gibbsLogPotential_def]
      rw [gibbsTilt_def, hpot0, expWeightsUpdate_zero_loss]
    have hl1_0 : gibbsL1Norm (0 : Cfin → ℝ) = 0 := by simp [gibbsL1Norm_def]
    simp [L, hgibbs0, hl1_0]
  have hglobal : ∀ lam' : Cfin → ℝ, L lam ≤ L lam' := fun lam' ↦ by
    by_cases hmem : lam' ∈ Metric.closedBall (0 : Cfin → ℝ) M
    · exact hmin_ball hmem
    · rw [Metric.mem_closedBall, dist_zero_right] at hmem
      push Not at hmem
      have hnorm_le : ‖lam'‖ ≤ gibbsL1Norm lam' := by
        rw [pi_norm_le_iff_of_nonneg (gibbsL1Norm_nonneg lam')]
        intro C
        rw [Real.norm_eq_abs, gibbsL1Norm_def]
        exact Finset.single_le_sum (f := fun C : Cfin ↦ |lam' C|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ C)
      have hkl_nn : 0 ≤ klDivReal R (gibbsTilt P Cfin lam') := klDivReal_nonneg _ _
      have hL_gt : klDivReal R P < L lam' := by
        have h1 : klDivReal R P < a * ‖lam'‖ := by
          rw [mul_comm]
          exact (div_lt_iff₀ ha).mp hmem
        have h2 : a * ‖lam'‖ ≤ a * gibbsL1Norm lam' := mul_le_mul_of_nonneg_left hnorm_le ha.le
        dsimp [L]
        linarith
      exact (hmin_ball h0_mem).trans (hL0.trans_le hL_gt.le)
  have hopt_coord : ∀ C₀ : Cfin,
      |(gibbsTilt P Cfin lam).real C₀.1 - R.real C₀.1| ≤ a ∧
        lam C₀ * ((gibbsTilt P Cfin lam).real C₀.1 - R.real C₀.1) + a * |lam C₀| = 0 := by
    intro C₀
    let f : ℝ → ℝ := fun t ↦ klDivReal R (gibbsTilt P Cfin (Function.update lam C₀ (lam C₀ + t)))
    set d : ℝ := (gibbsTilt P Cfin lam).real C₀.1 - R.real C₀.1
    have hdf : HasDerivAt f d 0 := hasDerivAt_dualSmoothObj_coord P R hP Cfin lam C₀
    have hdiff_L : ∀ t : ℝ, f 0 ≤ f t + a * (|lam C₀ + t| - |lam C₀|) := fun t ↦ by
      have h := hglobal (Function.update lam C₀ (lam C₀ + t))
      have hl1_diff : gibbsL1Norm (Function.update lam C₀ (lam C₀ + t)) - gibbsL1Norm lam =
          |lam C₀ + t| - |lam C₀| := by
        simp only [gibbsL1Norm_def, ← Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single C₀]
        · simp
        · intro C _ hC; simp [hC]
        · intro hC₀; exact (hC₀ (Finset.mem_univ C₀)).elim
      have ha_diff : a * gibbsL1Norm (Function.update lam C₀ (lam C₀ + t)) - a * gibbsL1Norm lam =
          a * (|lam C₀ + t| - |lam C₀|) := by
        rw [← mul_sub, hl1_diff]
      have hf0 : f 0 = klDivReal R (gibbsTilt P Cfin lam) := by simp [f]
      rw [hf0]
      dsimp [L, f] at h ⊢
      linarith
    let hp : ℝ → ℝ := fun t ↦ f t + a * t
    have hdhp : HasDerivAt hp (d + a) 0 := by
      convert hdf.add ((hasDerivAt_id' (0 : ℝ)).const_mul a) using 1
      ring
    let hm : ℝ → ℝ := fun t ↦ f t - a * t
    have hdhm : HasDerivAt hm (d - a) 0 := by
      convert hdf.sub ((hasDerivAt_id' (0 : ℝ)).const_mul a) using 1
      ring
    have hd_ge : -a ≤ d := by
      have hpos : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ t⁻¹ * (hp (0 + t) - hp 0) := fun t ht ↦ by
        have ht0 : 0 < t := ht
        have htri : |lam C₀ + t| - |lam C₀| ≤ t := by
          have := abs_add_le (lam C₀) t
          rw [abs_of_pos ht0] at this
          linarith
        have h1 := hdiff_L t
        have h2 : hp 0 ≤ hp t := by
          dsimp [hp]
          nlinarith [ha]
        rw [zero_add]
        exact mul_nonneg (inv_nonneg.mpr ht0.le) (sub_nonneg.mpr h2)
      have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ * (hp (0 + t) - hp 0)) (𝓝[>] 0) (𝓝 (d + a)) := by
        simpa only [smul_eq_mul] using hdhp.tendsto_slope_zero_right
      have hge0 : 0 ≤ d + a :=
        ge_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin hpos)
      linarith
    have hd_le : d ≤ a := by
      have hneg : ∀ t ∈ Iio (0 : ℝ), t⁻¹ * (hm (0 + t) - hm 0) ≤ 0 := fun t ht ↦ by
        have ht0 : t < 0 := ht
        have htri : |lam C₀ + t| - |lam C₀| ≤ -t := by
          have := abs_add_le (lam C₀) t
          rw [abs_of_neg ht0] at this
          linarith
        have h1 := hdiff_L t
        have h2 : hm 0 ≤ hm t := by
          dsimp [hm]
          nlinarith [ha]
        rw [zero_add]
        exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr ht0.le) (sub_nonneg.mpr h2)
      have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ * (hm (0 + t) - hm 0)) (𝓝[<] 0) (𝓝 (d - a)) := by
        simpa only [smul_eq_mul] using hdhm.tendsto_slope_zero_left
      have hle0 : d - a ≤ 0 :=
        le_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin hneg)
      linarith
    have hcs_coord : lam C₀ * d + a * |lam C₀| = 0 := by
      rcases lt_trichotomy (lam C₀) 0 with hneg_lam | h0_lam | hpos_lam
      · have hnhds : Ioo (lam C₀) (-lam C₀) ∈ 𝓝 (0 : ℝ) :=
          Ioo_mem_nhds hneg_lam (neg_pos.mpr hneg_lam)
        have hloc : IsLocalMin hm 0 := by
          refine Filter.Eventually.mono hnhds fun t ht ↦ ?_
          have hsum_neg : lam C₀ + t < 0 := by linarith [ht.2]
          have habs_eq : |lam C₀ + t| - |lam C₀| = -t := by
            rw [abs_of_neg hsum_neg, abs_of_neg hneg_lam]
            ring
          have h1 := hdiff_L t
          rw [habs_eq] at h1
          dsimp [hm]
          linarith
        have hd0 : d - a = 0 := IsLocalMin.hasDerivAt_eq_zero hloc hdhm
        rw [abs_of_neg hneg_lam]
        linear_combination lam C₀ * hd0
      · simp [h0_lam]
      · have hnhds : Ioo (-lam C₀) (lam C₀) ∈ 𝓝 (0 : ℝ) :=
          Ioo_mem_nhds (neg_lt_zero.mpr hpos_lam) hpos_lam
        have hloc : IsLocalMin hp 0 := by
          refine Filter.Eventually.mono hnhds fun t ht ↦ ?_
          have hsum_pos : 0 < lam C₀ + t := by linarith [ht.1]
          have habs_eq : |lam C₀ + t| - |lam C₀| = t := by
            rw [abs_of_pos hsum_pos, abs_of_pos hpos_lam]
            ring
          have h1 := hdiff_L t
          rw [habs_eq] at h1
          dsimp [hp]
          linarith
        have hd0 : d + a = 0 := IsLocalMin.hasDerivAt_eq_zero hloc hdhp
        rw [abs_of_pos hpos_lam]
        linear_combination lam C₀ * hd0
    exact ⟨abs_le.mpr ⟨hd_ge, hd_le⟩, hcs_coord⟩
  have hfeas : (⟨gibbsTilt P Cfin lam, isProbabilityMeasure_gibbsTilt P Cfin lam⟩ :
      ProbabilityMeasure α) ∈ multiaccuracyPolytope a R (Cfin : Set (Set α)) :=
    (mem_multiaccuracyPolytope_iff a R (Cfin : Set (Set α))
      ⟨gibbsTilt P Cfin lam, isProbabilityMeasure_gibbsTilt P Cfin lam⟩).mpr fun C hC ↦
        (hopt_coord ⟨C, Finset.mem_coe.mp hC⟩).1
  obtain ⟨hprimal, _, hdual, hpyth⟩ :=
    gibbs_optimality_of_complementary_slackness P R hP Cfin a lam hfeas
      fun C ↦ (hopt_coord C).2
  exact ⟨lam, hfeas, hprimal, hdual, hpyth⟩

end GibbsAndDuality

end Papers.arxiv_2202_13576
