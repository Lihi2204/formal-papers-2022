module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye Zhang, Chuchu Chen, "Stochastic
   asymptotical regularization for linear inverse problems", arXiv:2201.09411 (v1),
   https://arxiv.org/abs/2201.09411, DOI: https://doi.org/10.1088/1361-6420/aca70f. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_09411.GaussianWienerSeries
public import Papers.arxiv_2201_09411.GreenBenchmark
public import Papers.arxiv_2201_09411.GreenOperator
public import Papers.arxiv_2201_09411.HilbertSarFlow
public import Papers.arxiv_2201_09411.SingularShowalter
public import Papers.arxiv_2201_09411.StochasticFlow

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Process.TimeMeasure

/-!
# Explicit Euler and Exponential Euler Discretizations of SAR

Formalizes Section 3 (`ChenZhang.tex`, lines 834–937) of Ye Zhang and Chuchu Chen,
*Stochastic asymptotical regularization for linear inverse problems* (`arXiv:2201.09411v1`),
under standard Lean axioms:
1. Schemes: `eulerSarStep` (`0 < Δt < 2 / ‖A‖²`),
   `expEulerSarStep` (`0 < Δt`), `eulerDetStep` / `expEulerDetStep`, and Wiener unrollings.
2. Scalar and functional-calculus bounds (`exp_neg_sub_one_sub_le`,
   `abs_exp_neg_mul_sub_one_sub_pow_le`, `abs_exp_neg_sub_exp_neg_le`, `opNorm_*`).
3. Order-one mean-square convergence: `eulerSarStep_mse_le`,
   `expEulerSarStep_mse_le`, `eulerErrorConst`, `expEulerErrorConst`, and
   `nonvacuity_numericalSchemes_greenOp`.

Proof-constant notes: line 860 omits `‖x₀‖` and `‖f‖_{Lip}`, line 900 prints `t_k ‖A‖² Δt` for
`(t_k ‖A‖⁴ / 2) Δt`, line 913 prints `1 + t_k`, and line 920 omits `‖A‖²` and prints `t_{k-1-j}`
for `t_{k-1-j}²`.
-/

public section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2201_09411

/-! ### 1. Explicit Euler and Exponential Euler Schemes -/

section SchemeDefinitions

variable {Ω X Y : Type*} [MeasurableSpace Ω] {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

section StepDefs

variable (A : X →L[ℝ] Y) (x₀ : X) (yδ : Y) (hβ : IsIndepBrownianFamily β P)
  (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) (q : ℕ → ℝ) (f : ℝ → ℝ) (Δt : ℝ≥0)

/-- Explicit Euler discretization `x_k^δ` of linear SAR. -/
noncomputable def eulerSarStep : ℕ → Lp X 2 P :=
  Nat.rec (let _ := hβ.isProbabilityMeasure; Lp.const 2 P x₀) fun k prev ↦
    (ContinuousLinearMap.id ℝ X - (Δt : ℝ) • A.gramOp).compLpL 2 P prev +
      (let _ := hβ.isProbabilityMeasure; Lp.const 2 P ((Δt : ℝ) • A.adjoint yδ)) +
      f ((k : ℝ) * (Δt : ℝ)) • qWienerIncrementL2 hβ u q (k • Δt) ((k + 1) • Δt)
theorem eulerSarStep_def : eulerSarStep A x₀ yδ hβ u q f Δt =
    Nat.rec (let _ := hβ.isProbabilityMeasure; Lp.const 2 P x₀) fun k prev ↦
      (ContinuousLinearMap.id ℝ X - (Δt : ℝ) • A.gramOp).compLpL 2 P prev +
        (let _ := hβ.isProbabilityMeasure; Lp.const 2 P ((Δt : ℝ) • A.adjoint yδ)) +
        f ((k : ℝ) * (Δt : ℝ)) • qWienerIncrementL2 hβ u q (k • Δt) ((k + 1) • Δt) := by rfl
@[simp] theorem eulerSarStep_zero : eulerSarStep A x₀ yδ hβ u q f Δt 0 =
    (let _ := hβ.isProbabilityMeasure; Lp.const 2 P x₀) := by rfl
@[simp] theorem eulerSarStep_succ (k : ℕ) : eulerSarStep A x₀ yδ hβ u q f Δt (k + 1) =
    (ContinuousLinearMap.id ℝ X - (Δt : ℝ) • A.gramOp).compLpL 2 P
        (eulerSarStep A x₀ yδ hβ u q f Δt k) +
      (let _ := hβ.isProbabilityMeasure; Lp.const 2 P ((Δt : ℝ) • A.adjoint yδ)) +
      f ((k : ℝ) * (Δt : ℝ)) • qWienerIncrementL2 hβ u q (k • Δt) ((k + 1) • Δt) := by rfl

/-- Equivalence `(I - Δt A* A) x + Δt A* y^δ = x + Δt A* (y^δ - A x)`. -/
theorem eulerSarStep_succ_eq_adjoint (k : ℕ) :
    eulerSarStep A x₀ yδ hβ u q f Δt (k + 1) =
      eulerSarStep A x₀ yδ hβ u q f Δt k +
        ((Δt : ℝ) • A.adjoint).compLpL 2 P
          ((let _ := hβ.isProbabilityMeasure; Lp.const 2 P yδ) -
            A.compLpL 2 P (eulerSarStep A x₀ yδ hβ u q f Δt k)) +
        f ((k : ℝ) * (Δt : ℝ)) • qWienerIncrementL2 hβ u q (k • Δt) ((k + 1) • Δt) := by
  have := hβ.isProbabilityMeasure; rw [eulerSarStep_succ]; congr 1; apply Lp.ext
  let z := eulerSarStep A x₀ yδ hβ u q f Δt k
  let S : X →L[ℝ] X := ContinuousLinearMap.id ℝ X - (Δt : ℝ) • A.gramOp
  let d := Lp.const 2 P yδ - A.compLpL 2 P z
  filter_upwards [Lp.coeFn_add (S.compLpL 2 P z) (Lp.const 2 P ((Δt : ℝ) • A.adjoint yδ)),
    S.coeFn_compLpL z, Lp.coeFn_const 2 P ((Δt : ℝ) • A.adjoint yδ),
    Lp.coeFn_add z (((Δt : ℝ) • A.adjoint).compLpL 2 P d), ((Δt : ℝ) • A.adjoint).coeFn_compLpL d,
    Lp.coeFn_sub (Lp.const 2 P yδ) (A.compLpL 2 P z), Lp.coeFn_const 2 P yδ, A.coeFn_compLpL z]
    with ω h1 h2 h3 h4 h5 h6 h7 h8
  rw [h1, Pi.add_apply, h2, h3, h4, Pi.add_apply, h5, h6, Pi.sub_apply, h7, h8]
  simp only [S, sub_apply, ContinuousLinearMap.id_apply, smul_apply,
    ContinuousLinearMap.gramOp_apply, map_sub]; abel

/-- Exponential Euler discretization `x_k^δ` of linear SAR. -/
noncomputable def expEulerSarStep : ℕ → Lp X 2 P :=
  Nat.rec (let _ := hβ.isProbabilityMeasure; Lp.const 2 P x₀) fun k prev ↦
    (NormedSpace.exp (-(Δt : ℝ) • A.gramOp)).compLpL 2 P
      (prev + (let _ := hβ.isProbabilityMeasure; Lp.const 2 P ((Δt : ℝ) • A.adjoint yδ)) +
        f ((k : ℝ) * (Δt : ℝ)) • qWienerIncrementL2 hβ u q (k • Δt) ((k + 1) • Δt))
theorem expEulerSarStep_def : expEulerSarStep A x₀ yδ hβ u q f Δt =
    Nat.rec (let _ := hβ.isProbabilityMeasure; Lp.const 2 P x₀) fun k prev ↦
      (NormedSpace.exp (-(Δt : ℝ) • A.gramOp)).compLpL 2 P
        (prev + (let _ := hβ.isProbabilityMeasure; Lp.const 2 P ((Δt : ℝ) • A.adjoint yδ)) +
          f ((k : ℝ) * (Δt : ℝ)) • qWienerIncrementL2 hβ u q (k • Δt) ((k + 1) • Δt)) := by rfl
@[simp] theorem expEulerSarStep_zero : expEulerSarStep A x₀ yδ hβ u q f Δt 0 =
    (let _ := hβ.isProbabilityMeasure; Lp.const 2 P x₀) := by rfl
@[simp] theorem expEulerSarStep_succ (k : ℕ) : expEulerSarStep A x₀ yδ hβ u q f Δt (k + 1) =
    (NormedSpace.exp (-(Δt : ℝ) • A.gramOp)).compLpL 2 P
      (expEulerSarStep A x₀ yδ hβ u q f Δt k +
        (let _ := hβ.isProbabilityMeasure; Lp.const 2 P ((Δt : ℝ) • A.adjoint yδ)) +
        f ((k : ℝ) * (Δt : ℝ)) • qWienerIncrementL2 hβ u q (k • Δt) ((k + 1) • Δt)) := by rfl

/-- Deterministic explicit Euler recursion `x_k^{det} = 𝔼[x_k^δ]` in `X`. -/
noncomputable def eulerDetStep : ℕ → X := Nat.rec x₀ fun _ prev ↦
  (ContinuousLinearMap.id ℝ X - (Δt : ℝ) • A.gramOp) prev + (Δt : ℝ) • A.adjoint yδ
theorem eulerDetStep_def : eulerDetStep A x₀ yδ Δt = Nat.rec x₀ fun _ prev ↦
    (ContinuousLinearMap.id ℝ X - (Δt : ℝ) • A.gramOp) prev + (Δt : ℝ) • A.adjoint yδ := by rfl
@[simp] theorem eulerDetStep_zero : eulerDetStep A x₀ yδ Δt 0 = x₀ := by rfl
@[simp] theorem eulerDetStep_succ (k : ℕ) : eulerDetStep A x₀ yδ Δt (k + 1) =
    (ContinuousLinearMap.id ℝ X - (Δt : ℝ) • A.gramOp) (eulerDetStep A x₀ yδ Δt k) +
      (Δt : ℝ) • A.adjoint yδ := by rfl

/-- Closed-form unrolling of `eulerDetStep` (line 866). -/
theorem eulerDetStep_eq (k : ℕ) :
    eulerDetStep A x₀ yδ Δt k =
      ((ContinuousLinearMap.id ℝ X - (Δt : ℝ) • A.gramOp) ^ k) x₀ +
        ∑ j ∈ Finset.range k,
          ((ContinuousLinearMap.id ℝ X - (Δt : ℝ) • A.gramOp) ^ (k - 1 - j))
            ((Δt : ℝ) • A.adjoint yδ) := by
  let S : X →L[ℝ] X := ContinuousLinearMap.id ℝ X - (Δt : ℝ) • A.gramOp
  induction k with
  | zero => simp
  | succ k ih =>
    have hsum : (∑ j ∈ Finset.range k, S ((S ^ (k - 1 - j)) ((Δt : ℝ) • A.adjoint yδ))) =
        ∑ j ∈ Finset.range k, (S ^ (k + 1 - 1 - j)) ((Δt : ℝ) • A.adjoint yδ) :=
      Finset.sum_congr rfl fun j hj ↦ by
        have := Finset.mem_range.mp hj; rw [← show k - 1 - j + 1 = k + 1 - 1 - j by omega,
          pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    rw [eulerDetStep_succ, ih, map_add, map_sum, Finset.sum_range_succ, hsum,
      show S ((S ^ k) x₀) = (S ^ (k + 1)) x₀ by
        rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply],
      show k + 1 - 1 - k = 0 by omega, pow_zero, one_apply_eq_self]
    abel

/-- Deterministic exponential Euler recursion `x_k^{det} = 𝔼[x_k^δ]` in `X`. -/
noncomputable def expEulerDetStep : ℕ → X := Nat.rec x₀ fun _ prev ↦
  NormedSpace.exp (-(Δt : ℝ) • A.gramOp) (prev + (Δt : ℝ) • A.adjoint yδ)
theorem expEulerDetStep_def : expEulerDetStep A x₀ yδ Δt = Nat.rec x₀ fun _ prev ↦
    NormedSpace.exp (-(Δt : ℝ) • A.gramOp) (prev + (Δt : ℝ) • A.adjoint yδ) := by rfl
@[simp] theorem expEulerDetStep_zero : expEulerDetStep A x₀ yδ Δt 0 = x₀ := by rfl
@[simp] theorem expEulerDetStep_succ (k : ℕ) : expEulerDetStep A x₀ yδ Δt (k + 1) =
    NormedSpace.exp (-(Δt : ℝ) • A.gramOp)
      (expEulerDetStep A x₀ yδ Δt k + (Δt : ℝ) • A.adjoint yδ) := by rfl

end StepDefs

private lemma exp_add_smul_gramOp (A : X →L[ℝ] Y) (a b : ℝ) :
    NormedSpace.exp (a • A.gramOp) * NormedSpace.exp (b • A.gramOp) =
      NormedSpace.exp ((a + b) • A.gramOp) := by
  have hexp := (NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ)
    (((Commute.refl A.gramOp).smul_left a).smul_right b)
    ((NormedSpace.expSeries_radius_eq_top ℝ (X →L[ℝ] X)).symm ▸ edist_lt_top _ _)
    ((NormedSpace.expSeries_radius_eq_top ℝ (X →L[ℝ] X)).symm ▸ edist_lt_top _ _)).symm
  rwa [← add_smul] at hexp

/-- Closed-form unrolling of `expEulerDetStep` (line 870). -/
theorem expEulerDetStep_eq (A : X →L[ℝ] Y) (x₀ : X) (yδ : Y) (Δt : ℝ≥0) (k : ℕ) :
    expEulerDetStep A x₀ yδ Δt k =
      NormedSpace.exp (-((k : ℝ) * (Δt : ℝ)) • A.gramOp) x₀ +
        ∑ j ∈ Finset.range k,
          NormedSpace.exp (-(((k : ℝ) - (j : ℝ)) * (Δt : ℝ)) • A.gramOp)
            ((Δt : ℝ) • A.adjoint yδ) := by
  have hmul (a b : ℝ) (x : X) : NormedSpace.exp (a • A.gramOp)
      (NormedSpace.exp (b • A.gramOp) x) = NormedSpace.exp ((a + b) • A.gramOp) x := by
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, exp_add_smul_gramOp]
  induction k with
  | zero => simp
  | succ k ih =>
    have hsum : (∑ j ∈ Finset.range k, NormedSpace.exp (-(Δt : ℝ) • A.gramOp)
        (NormedSpace.exp (-(((k : ℝ) - (j : ℝ)) * (Δt : ℝ)) • A.gramOp)
          ((Δt : ℝ) • A.adjoint yδ))) =
      ∑ j ∈ Finset.range k, NormedSpace.exp
        (-((((k + 1 : ℕ) : ℝ) - (j : ℝ)) * (Δt : ℝ)) • A.gramOp) ((Δt : ℝ) • A.adjoint yδ) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hmul]; congr 3; push_cast; ring
    rw [expEulerDetStep_succ, ih, map_add, map_add, map_sum, Finset.sum_range_succ, hmul, hsum,
      show -(Δt : ℝ) + -((k : ℝ) * (Δt : ℝ)) = -(((k + 1 : ℕ) : ℝ) * (Δt : ℝ)) by
        push_cast; ring,
      show -(Δt : ℝ) = -((((k + 1 : ℕ) : ℝ) - (k : ℝ)) * (Δt : ℝ)) by push_cast; ring]
    abel_nf

/-- Modal stochastic integrand in `Lp ℝ 2 (timeMeasure (k • Δt))` for explicit Euler. -/
noncomputable def eulerNoiseIntegrand (lam q : ℕ → ℝ) (f : ℝ → ℝ) (Δt : ℝ≥0) (k m : ℕ) :
    Lp ℝ 2 (timeMeasure (k • Δt)) :=
  ∑ j ∈ Finset.range k,
    (f ((j : ℝ) * (Δt : ℝ)) * (1 - (Δt : ℝ) * (lam m) ^ 2) ^ (k - 1 - j)) •
      indicatorConstLp 2 (s := Set.Ioc (j • Δt) ((j + 1) • Δt)) measurableSet_Ioc
        (measure_ne_top _ _) (Real.sqrt (q m))
theorem eulerNoiseIntegrand_def (lam q : ℕ → ℝ) (f : ℝ → ℝ) (Δt : ℝ≥0) (k m : ℕ) :
    eulerNoiseIntegrand lam q f Δt k m =
      ∑ j ∈ Finset.range k,
        (f ((j : ℝ) * (Δt : ℝ)) * (1 - (Δt : ℝ) * (lam m) ^ 2) ^ (k - 1 - j)) •
          indicatorConstLp 2 (s := Set.Ioc (j • Δt) ((j + 1) • Δt)) measurableSet_Ioc
            (measure_ne_top _ _) (Real.sqrt (q m)) := by rfl
@[simp] theorem eulerNoiseIntegrand_zero (lam q : ℕ → ℝ) (f : ℝ → ℝ) (Δt : ℝ≥0) (m : ℕ) :
    eulerNoiseIntegrand lam q f Δt 0 m = 0 := by simp [eulerNoiseIntegrand_def]

/-- Modal stochastic integrand in `Lp ℝ 2 (timeMeasure (k • Δt))` for exponential Euler. -/
noncomputable def expEulerNoiseIntegrand (lam q : ℕ → ℝ) (f : ℝ → ℝ) (Δt : ℝ≥0) (k m : ℕ) :
    Lp ℝ 2 (timeMeasure (k • Δt)) :=
  ∑ j ∈ Finset.range k,
    (f ((j : ℝ) * (Δt : ℝ)) * Real.exp (-(((k : ℝ) - (j : ℝ)) * (Δt : ℝ)) * (lam m) ^ 2)) •
      indicatorConstLp 2 (s := Set.Ioc (j • Δt) ((j + 1) • Δt)) measurableSet_Ioc
        (measure_ne_top _ _) (Real.sqrt (q m))
theorem expEulerNoiseIntegrand_def (lam q : ℕ → ℝ) (f : ℝ → ℝ) (Δt : ℝ≥0) (k m : ℕ) :
    expEulerNoiseIntegrand lam q f Δt k m =
      ∑ j ∈ Finset.range k,
        (f ((j : ℝ) * (Δt : ℝ)) *
            Real.exp (-(((k : ℝ) - (j : ℝ)) * (Δt : ℝ)) * (lam m) ^ 2)) •
          indicatorConstLp 2 (s := Set.Ioc (j • Δt) ((j + 1) • Δt)) measurableSet_Ioc
            (measure_ne_top _ _) (Real.sqrt (q m)) := by rfl
@[simp] theorem expEulerNoiseIntegrand_zero (lam q : ℕ → ℝ) (f : ℝ → ℝ) (Δt : ℝ≥0) (m : ℕ) :
    expEulerNoiseIntegrand lam q f Δt 0 m = 0 := by simp [expEulerNoiseIntegrand_def]

private noncomputable def stepNoiseIntegrand (q : ℕ → ℝ) (f : ℝ → ℝ) (Δt : ℝ≥0) (k : ℕ)
    (coeff : ℕ → ℕ → ℝ) (m : ℕ) : Lp ℝ 2 (timeMeasure (k • Δt)) :=
  ∑ j ∈ Finset.range k, (f ((j : ℝ) * (Δt : ℝ)) * coeff j m) •
    indicatorConstLp 2 (s := Set.Ioc (j • Δt) ((j + 1) • Δt)) measurableSet_Ioc
      (measure_ne_top _ _) (Real.sqrt (q m))

private lemma coeFn_stepNoiseIntegrand (q : ℕ → ℝ) (f : ℝ → ℝ) (Δt : ℝ≥0) (k : ℕ)
    (coeff : ℕ → ℕ → ℝ) (m : ℕ) :
    ⇑(stepNoiseIntegrand q f Δt k coeff m) =ᵐ[timeMeasure (k • Δt)]
      fun s : ℝ≥0 ↦ ∑ j ∈ Finset.range k, (Set.Ioc (j • Δt) ((j + 1) • Δt)).indicator
        (fun _ ↦ f ((j : ℝ) * (Δt : ℝ)) * coeff j m * Real.sqrt (q m)) s := by
  let ind (j : ℕ) : Lp ℝ 2 (timeMeasure (k • Δt)) := indicatorConstLp 2
    (s := Set.Ioc (j • Δt) ((j + 1) • Δt)) measurableSet_Ioc (measure_ne_top _ _) (Real.sqrt (q m))
  let term (j : ℕ) := (f ((j : ℝ) * (Δt : ℝ)) * coeff j m) • ind j
  have hterm (j : ℕ) : ⇑(term j) =ᵐ[timeMeasure (k • Δt)] fun s : ℝ≥0 ↦
      (Set.Ioc (j • Δt) ((j + 1) • Δt)).indicator
        (fun _ ↦ f ((j : ℝ) * (Δt : ℝ)) * coeff j m * Real.sqrt (q m)) s := by
    filter_upwards [Lp.coeFn_smul (f ((j : ℝ) * (Δt : ℝ)) * coeff j m) (ind j),
      indicatorConstLp_coeFn (μ := timeMeasure (k • Δt)) (p := 2)
        (s := Set.Ioc (j • Δt) ((j + 1) • Δt)) (hs := measurableSet_Ioc)
        (hμs := measure_ne_top _ _) (c := Real.sqrt (q m))] with s hs hind
    rw [hs, Pi.smul_apply, smul_eq_mul, hind]
    by_cases hm : s ∈ Set.Ioc (j • Δt) ((j + 1) • Δt)
    · simp only [indicator_of_mem hm]
    · simp only [indicator_of_notMem hm, mul_zero]
  filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range k) term,
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun j _ ↦ hterm j] with s hsum hs
  rw [stepNoiseIntegrand, hsum]; exact Finset.sum_congr rfl hs

theorem coeFn_eulerNoiseIntegrand (lam q : ℕ → ℝ) (f : ℝ → ℝ) (Δt : ℝ≥0) (k m : ℕ) :
    ⇑(eulerNoiseIntegrand lam q f Δt k m) =ᵐ[timeMeasure (k • Δt)]
      fun s : ℝ≥0 ↦ ∑ j ∈ Finset.range k, (Set.Ioc (j • Δt) ((j + 1) • Δt)).indicator
        (fun _ ↦ f ((j : ℝ) * (Δt : ℝ)) *
          (1 - (Δt : ℝ) * (lam m) ^ 2) ^ (k - 1 - j) * Real.sqrt (q m)) s :=
  coeFn_stepNoiseIntegrand q f Δt k (fun j m ↦ (1 - (Δt : ℝ) * (lam m) ^ 2) ^ (k - 1 - j)) m

theorem coeFn_expEulerNoiseIntegrand (lam q : ℕ → ℝ) (f : ℝ → ℝ) (Δt : ℝ≥0) (k m : ℕ) :
    ⇑(expEulerNoiseIntegrand lam q f Δt k m) =ᵐ[timeMeasure (k • Δt)]
      fun s : ℝ≥0 ↦ ∑ j ∈ Finset.range k, (Set.Ioc (j • Δt) ((j + 1) • Δt)).indicator
        (fun _ ↦ f ((j : ℝ) * (Δt : ℝ)) *
          Real.exp (-(((k : ℝ) - (j : ℝ)) * (Δt : ℝ)) * (lam m) ^ 2) * Real.sqrt (q m)) s :=
  coeFn_stepNoiseIntegrand q f Δt k
    (fun j m ↦ Real.exp (-(((k : ℝ) - (j : ℝ)) * (Δt : ℝ)) * (lam m) ^ 2)) m

omit [CompleteSpace X] [CompleteSpace Y] in
private lemma nsmul_le_step {a b : ℕ} (hab : a ≤ b) (Δt : ℝ≥0) : a • Δt ≤ b • Δt :=
  nsmul_le_nsmul_left (by positivity : (0 : ℝ≥0) ≤ Δt) hab

omit [CompleteSpace X] [CompleteSpace Y] in
private lemma orthonormal_coe_u {A : X →L[ℝ] Y}
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) :
    Orthonormal ℝ (fun m : ℕ ↦ (u m : X)) :=
  (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ.subtypeₗᵢ.orthonormal_comp_iff.mpr u.orthonormal

omit [CompleteSpace X] [CompleteSpace Y] in
private lemma norm_indicatorConstLp_Ioc_sq {a b T : ℝ≥0} (hab : a ≤ b) (hbT : b ≤ T) (c : ℝ) :
    ‖indicatorConstLp (μ := timeMeasure T) 2 (s := Set.Ioc a b) measurableSet_Ioc
      (measure_ne_top _ _) c‖ ^ 2 = ((b : ℝ) - (a : ℝ)) * c ^ 2 := by
  have hsq : ((timeMeasure T).real (Set.Ioc a b) ^ (2 : ℝ)⁻¹) ^ (2 : ℕ) =
      (timeMeasure T).real (Set.Ioc a b) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul measureReal_nonneg]; norm_num
  rw [norm_indicatorConstLp (by norm_num) (by norm_num), one_div, ENNReal.toReal_ofNat,
    Real.norm_eq_abs, mul_pow, hsq, sq_abs, measureReal_def, timeMeasure_Ioc, min_eq_left hbT,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (by exact_mod_cast hab)), mul_comm]

omit [CompleteSpace X] [CompleteSpace Y] in
private lemma clm_compLpL_const [IsProbabilityMeasure P] (M : X →L[ℝ] X) (c : X) :
    M.compLpL 2 P (Lp.const 2 P c) = Lp.const 2 P (M c) := Lp.ext <| by
  filter_upwards [M.coeFn_compLpL (Lp.const 2 P c), Lp.coeFn_const 2 P c,
    Lp.coeFn_const 2 P (M c)] with ω h1 h2 h3; rw [h1, h2, h3]; rfl

omit [CompleteSpace X] [CompleteSpace Y] in
private lemma lp_rec_unroll (hβ : IsIndepBrownianFamily β P) (step : ℕ → Lp X 2 P)
    (det : ℕ → X) (M : X →L[ℝ] X) (b : X) (K : ℕ → ℕ → X →L[ℝ] X) (z : ℕ → Lp X 2 P)
    (h0 : step 0 = (let _ := hβ.isProbabilityMeasure; Lp.const 2 P (det 0)))
    (hstep : ∀ k, step (k + 1) = M.compLpL 2 P (step k) +
      (let _ := hβ.isProbabilityMeasure; Lp.const 2 P b) + (K (k + 1) k).compLpL 2 P (z k))
    (hdet : ∀ k, det (k + 1) = M (det k) + b)
    (hcomp : ∀ k j, j < k → M ∘L K k j = K (k + 1) j) (k : ℕ) :
    step k = (let _ := hβ.isProbabilityMeasure; Lp.const 2 P (det k)) +
      ∑ j ∈ Finset.range k, (K k j).compLpL 2 P (z j) := by
  have := hβ.isProbabilityMeasure
  have hcompLp (L₁ L₂ : X →L[ℝ] X) (w : Lp X 2 P) :
      L₁.compLpL 2 P (L₂.compLpL 2 P w) = (L₁ ∘L L₂).compLpL 2 P w := Lp.ext <| by
    filter_upwards [L₁.coeFn_compLpL (L₂.compLpL 2 P w), L₂.coeFn_compLpL w,
      (L₁ ∘L L₂).coeFn_compLpL w] with ω h1 h2 h3; rw [h1, h2, h3]; rfl
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    have hc : Lp.const 2 P (M (det k)) + Lp.const 2 P b = Lp.const 2 P (det (k + 1)) := Lp.ext <| by
      filter_upwards [Lp.coeFn_add (Lp.const 2 P (M (det k))) (Lp.const 2 P b),
        Lp.coeFn_const 2 P (M (det k)), Lp.coeFn_const 2 P b,
        Lp.coeFn_const 2 P (det (k + 1))] with ω ha h1 h2 h3
      rw [ha, Pi.add_apply, h1, h2, h3, hdet]; rfl
    have hsum : (∑ j ∈ Finset.range k, M.compLpL 2 P ((K k j).compLpL 2 P (z j))) =
        ∑ j ∈ Finset.range k, (K (k + 1) j).compLpL 2 P (z j) :=
      Finset.sum_congr rfl fun j hj ↦ by rw [hcompLp, hcomp k j (Finset.mem_range.mp hj)]
    rw [hstep, ih, map_add, clm_compLpL_const, map_sum, Finset.sum_range_succ, hsum, ← hc]; abel

omit [CompleteSpace Y] in
private lemma step_wiener_sum_eq {A : X →L[ℝ] Y}
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) {q : ℕ → ℝ}
    (hq_nn : ∀ m, 0 ≤ q m) (hq : Summable q) (hβ : IsIndepBrownianFamily β P) (f : ℝ → ℝ)
    (Δt : ℝ≥0) (k : ℕ) (T_op : ℕ → X →L[ℝ] X) (coeff : ℕ → ℕ → ℝ)
    (hact : ∀ j < k, ∀ m, T_op j (u m : X) = coeff j m • (u m : X))
    (hbound : ∀ j < k, ∃ M : ℝ, ∀ m, |coeff j m| ≤ M) :
    ∑ j ∈ Finset.range k, (T_op j).compLpL 2 P
        (f ((j : ℝ) * (Δt : ℝ)) • qWienerIncrementL2 hβ u q (j • Δt) ((j + 1) • Δt)) =
      hilbertWienerSeriesL2 hβ (fun m ↦ (u m : X)) (k • Δt)
        (stepNoiseIntegrand q f Δt k coeff) := by
  have := hβ.isProbabilityMeasure
  let ind (j m : ℕ) : Lp ℝ 2 (timeMeasure (k • Δt)) := indicatorConstLp 2
    (s := Set.Ioc (j • Δt) ((j + 1) • Δt)) measurableSet_Ioc (measure_ne_top _ _) (Real.sqrt (q m))
  let G (j m : ℕ) := (f ((j : ℝ) * (Δt : ℝ)) * coeff j m) • ind j m
  have hsmul_basis (α : ℕ → ℝ) (g : ℕ → Lp ℝ 2 (timeMeasure (k • Δt))) :
      hilbertWienerSeriesL2 hβ (fun m ↦ α m • (u m : X)) (k • Δt) g =
        hilbertWienerSeriesL2 hβ (fun m ↦ (u m : X)) (k • Δt) (fun m ↦ α m • g m) := by
    rw [hilbertWienerSeriesL2_def, hilbertWienerSeriesL2_def]; refine tsum_congr fun m ↦ Lp.ext ?_
    let w := (hβ.isBrownian m).toIsPreBrownianReal.wienerIntegralL2 (k • Δt) (g m)
    filter_upwards [coeFn_hilbertWienerTermL2 hβ (fun r ↦ α r • (u r : X)) (k • Δt) g m,
      coeFn_hilbertWienerTermL2 hβ (fun r ↦ (u r : X)) (k • Δt) (fun r ↦ α r • g r) m,
      Lp.coeFn_smul (α m) w] with ω h1 h2 h3
    rw [h1, h2, show (hβ.isBrownian m).toIsPreBrownianReal.wienerIntegralL2 (k • Δt)
      (α m • g m) = α m • w from map_smul _ _ _, h3, Pi.smul_apply, smul_eq_mul, smul_smul,
      mul_comm]
  have hG_sum : ∀ j ∈ Finset.range k, Summable fun m : ℕ ↦ ‖G j m‖ ^ 2 := fun j hj ↦ by
    have hj_lt := Finset.mem_range.mp hj; obtain ⟨M, hM⟩ := hbound j hj_lt
    let len : ℝ := (((j + 1) • Δt : ℝ≥0) : ℝ) - ((j • Δt : ℝ≥0) : ℝ)
    have hlen : 0 ≤ len := sub_nonneg.mpr (by exact_mod_cast nsmul_le_step (Nat.le_succ j) Δt)
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun m ↦ ?_)
      (hq.mul_left ((|f ((j : ℝ) * (Δt : ℝ))| * max M 0) ^ 2 * len))
    rw [show ‖G j m‖ ^ 2 = (f ((j : ℝ) * (Δt : ℝ)) * coeff j m) ^ 2 * len * q m by
      dsimp only [G, ind]
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_indicatorConstLp_Ioc_sq
        (nsmul_le_step (Nat.le_succ j) Δt) (nsmul_le_step hj_lt Δt), Real.sq_sqrt (hq_nn m)]
      ring, ← sq_abs (f _ * _), abs_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left ((hM m).trans (le_max_left M 0)) (abs_nonneg _)) 2) hlen)
      (hq_nn m)
  have heach : ∀ j ∈ Finset.range k, (T_op j).compLpL 2 P
      (f ((j : ℝ) * (Δt : ℝ)) • qWienerIncrementL2 hβ u q (j • Δt) ((j + 1) • Δt)) =
      hilbertWienerSeriesL2 hβ (fun m ↦ (u m : X)) (k • Δt) (G j) := fun j hj ↦ by
    have hj_lt := Finset.mem_range.mp hj
    have hab := nsmul_le_step (Nat.le_succ j) Δt; have hbT := nsmul_le_step hj_lt Δt
    have hind_sum : Summable fun m : ℕ ↦ ‖ind j m‖ ^ 2 := (hq.mul_left _).congr fun m ↦ by
      dsimp only [ind]; rw [norm_indicatorConstLp_Ioc_sq hab hbT, Real.sq_sqrt (hq_nn m)]
    have hind_smul : Summable fun m : ℕ ↦ ‖(f ((j : ℝ) * (Δt : ℝ)) • ind j) m‖ ^ 2 :=
      (hind_sum.mul_left (f ((j : ℝ) * (Δt : ℝ)) ^ 2)).congr fun m ↦ by
        simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [qWienerIncrementL2_eq_hilbertWienerSeriesL2 hβ u hq_nn hq hab hbT,
      ← hilbertWienerSeriesL2_smul hβ (orthonormal_coe_u u) (k • Δt) _ hind_sum,
      compLpL_hilbertWienerSeriesL2 hβ (orthonormal_coe_u u) (k • Δt) hind_smul,
      show (fun m : ℕ ↦ T_op j (u m : X)) = fun m ↦ coeff j m • (u m : X) from
        funext (hact j hj_lt), hsmul_basis]
    congr 1; ext1 m; simp only [G, ind, Pi.smul_apply, smul_smul, mul_comm]
  rw [Finset.sum_congr rfl heach,
    ← hilbertWienerSeriesL2_finsetSum hβ (orthonormal_coe_u u) (k • Δt) (Finset.range k) hG_sum]
  congr 1; ext1 m; simp only [stepNoiseIntegrand, G, ind, Finset.sum_apply]

private lemma lam_sq_le_opNorm_sq {A : X →L[ℝ] Y}
    {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y} {lam : ℕ → ℝ}
    (hA : IsSingularBasis A u v lam) (m : ℕ) : (lam m) ^ 2 ≤ ‖A‖ ^ 2 :=
  pow_le_pow_left₀ (hA.lam_pos m).le
    ((hA.lam_antitone (Nat.zero_le m)).trans_eq (lam_zero_eq_opNorm hA)) 2

/-- Closed-form decomposition of `eulerSarStep` on `timeMeasure (k • Δt)` (line 866). -/
theorem eulerSarStep_eq {A : X →L[ℝ] Y}
    {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y} {lam q : ℕ → ℝ}
    (hA : IsSingularBasis A u v lam) (hq_nn : ∀ j, 0 ≤ q j) (hq : Summable q)
    (x₀ : X) (yδ : Y) (hβ : IsIndepBrownianFamily β P) (f : ℝ → ℝ) (Δt : ℝ≥0) (k : ℕ) :
    eulerSarStep A x₀ yδ hβ u q f Δt k =
      (let _ := hβ.isProbabilityMeasure; Lp.const 2 P (eulerDetStep A x₀ yδ Δt k)) +
        hilbertWienerSeriesL2 hβ (fun m ↦ (u m : X)) (k • Δt)
          (eulerNoiseIntegrand lam q f Δt k) := by
  have := hβ.isProbabilityMeasure
  let S : X →L[ℝ] X := ContinuousLinearMap.id ℝ X - (Δt : ℝ) • A.gramOp
  have hid (z : Lp X 2 P) : (1 : X →L[ℝ] X).compLpL 2 P z = z := Lp.ext <| by
    filter_upwards [(1 : X →L[ℝ] X).coeFn_compLpL z] with ω h; rw [h]; rfl
  have hact (r m : ℕ) : (S ^ r) (u m : X) = (1 - (Δt : ℝ) * (lam m) ^ 2) ^ r • (u m : X) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih, map_smul,
        sub_apply, ContinuousLinearMap.id_apply, smul_apply, gramOp_apply_u hA m, smul_smul,
        show (u m : X) - ((Δt : ℝ) * (lam m) ^ 2) • (u m : X) =
          (1 - (Δt : ℝ) * (lam m) ^ 2) • (u m : X) by rw [sub_smul, one_smul],
        smul_smul, ← pow_succ]
  rw [lp_rec_unroll hβ (eulerSarStep A x₀ yδ hβ u q f Δt) (eulerDetStep A x₀ yδ Δt) S
    ((Δt : ℝ) • A.adjoint yδ) (fun r j ↦ S ^ (r - 1 - j))
    (fun j ↦ f ((j : ℝ) * (Δt : ℝ)) • qWienerIncrementL2 hβ u q (j • Δt) ((j + 1) • Δt))
    (by simp) (fun r ↦ by rw [eulerSarStep_succ, show r + 1 - 1 - r = 0 by omega, pow_zero, hid])
    (fun r ↦ eulerDetStep_succ A x₀ yδ Δt r) (fun r j _ ↦ by
      rw [← ContinuousLinearMap.mul_def, ← pow_succ', show r - 1 - j + 1 = r + 1 - 1 - j by omega])
    k]
  congr 1; refine step_wiener_sum_eq u hq_nn hq hβ f Δt k (fun j ↦ S ^ (k - 1 - j))
    (fun j m ↦ (1 - (Δt : ℝ) * (lam m) ^ 2) ^ (k - 1 - j)) (fun j _ m ↦ hact (k - 1 - j) m)
    fun j _ ↦ ⟨(1 + (Δt : ℝ) * ‖A‖ ^ 2) ^ (k - 1 - j), fun m ↦ ?_⟩
  rw [abs_pow]; refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub 1 ((Δt : ℝ) * (lam m) ^ 2)).trans
    (by rw [abs_one, abs_of_nonneg (mul_nonneg Δt.coe_nonneg (sq_nonneg _))]
        exact add_le_add_right (mul_le_mul_of_nonneg_left (lam_sq_le_opNorm_sq hA m)
          Δt.coe_nonneg) 1)) _

/-- Closed-form decomposition of `expEulerSarStep` on `timeMeasure (k • Δt)` (line 870). -/
theorem expEulerSarStep_eq {A : X →L[ℝ] Y}
    {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y} {lam q : ℕ → ℝ}
    (hA : IsSingularBasis A u v lam) (hq_nn : ∀ j, 0 ≤ q j) (hq : Summable q)
    (x₀ : X) (yδ : Y) (hβ : IsIndepBrownianFamily β P) (f : ℝ → ℝ) (Δt : ℝ≥0) (k : ℕ) :
    expEulerSarStep A x₀ yδ hβ u q f Δt k =
      (let _ := hβ.isProbabilityMeasure; Lp.const 2 P (expEulerDetStep A x₀ yδ Δt k)) +
        hilbertWienerSeriesL2 hβ (fun m ↦ (u m : X)) (k • Δt)
          (expEulerNoiseIntegrand lam q f Δt k) := by
  have := hβ.isProbabilityMeasure; let E : X →L[ℝ] X := NormedSpace.exp (-(Δt : ℝ) • A.gramOp)
  rw [lp_rec_unroll hβ (expEulerSarStep A x₀ yδ hβ u q f Δt) (expEulerDetStep A x₀ yδ Δt) E
    (E ((Δt : ℝ) • A.adjoint yδ))
    (fun r j ↦ NormedSpace.exp (-(((r : ℝ) - (j : ℝ)) * (Δt : ℝ)) • A.gramOp))
    (fun j ↦ f ((j : ℝ) * (Δt : ℝ)) • qWienerIncrementL2 hβ u q (j • Δt) ((j + 1) • Δt))
    (by simp) (fun r ↦ by
      rw [expEulerSarStep_succ, map_add, map_add, clm_compLpL_const,
        show NormedSpace.exp (-((((r + 1 : ℕ) : ℝ) - (r : ℝ)) * (Δt : ℝ)) • A.gramOp) = E by
          dsimp only [E]; congr 2; push_cast; ring])
    (fun r ↦ by rw [expEulerDetStep_succ, map_add])
    (fun r j _ ↦ by
      dsimp only [E]; rw [← ContinuousLinearMap.mul_def, exp_add_smul_gramOp]
      congr 2; push_cast; ring) k]
  congr 1; refine step_wiener_sum_eq u hq_nn hq hβ f Δt k
    (fun j ↦ NormedSpace.exp (-(((k : ℝ) - (j : ℝ)) * (Δt : ℝ)) • A.gramOp))
    (fun j m ↦ Real.exp (-(((k : ℝ) - (j : ℝ)) * (Δt : ℝ)) * (lam m) ^ 2))
    (fun j _ m ↦ by rw [exp_neg_smul_gramOp_apply_u hA]; congr 2; ring)
    fun j hj ↦ ⟨1, fun m ↦ ?_⟩
  rw [abs_of_pos (Real.exp_pos _), neg_mul]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg
    (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hj.le)) Δt.coe_nonneg) (sq_nonneg _)))

end SchemeDefinitions

/-! ### 2. Scalar Remainder and Functional-Calculus Operator Estimates -/

section ErrorEstimates

/-- Elementary second-order remainder `|exp(-u) - (1 - u)| ≤ u² / 2` for `u ≥ 0`. -/
theorem exp_neg_sub_one_sub_le {u : ℝ} (hu : 0 ≤ u) :
    |Real.exp (-u) - (1 - u)| ≤ u ^ 2 / 2 := by
  have hanti : Antitone (fun t : ℝ ↦ Real.exp (-t) - (1 - t) - t ^ 2 / 2) :=
    antitone_of_hasDerivAt_nonpos
      (fun t ↦ (((hasDerivAt_neg t).exp.sub ((hasDerivAt_id t).const_sub 1)).sub
        ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv (by ring))
      fun t ↦ (by linarith [Real.add_one_le_exp (-t)] : -Real.exp (-t) + 1 - t ≤ 0)
  have hupp := hanti hu; simp only [neg_zero, Real.exp_zero, sub_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_self] at hupp
  rw [abs_of_nonneg (sub_nonneg.mpr (by linarith [Real.add_one_le_exp (-u)]))]; linarith

/-- Telescoping bound `|exp(-r u) - (1 - u)^r| ≤ r u² / 2` for `0 ≤ u ≤ 2`. -/
theorem abs_exp_neg_mul_sub_one_sub_pow_le {u : ℝ} (hu0 : 0 ≤ u) (hu2 : u ≤ 2) (r : ℕ) :
    |Real.exp (-(r : ℝ) * u) - (1 - u) ^ r| ≤ (r : ℝ) * (u ^ 2 / 2) := by
  have h1u : |1 - u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  induction r with
  | zero => simp
  | succ r ih =>
    have hexp : Real.exp (-((r + 1 : ℕ) : ℝ) * u) = Real.exp (-u) * Real.exp (-(r : ℝ) * u) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have hexp_le : Real.exp (-(r : ℝ) * u) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) r])
    rw [show Real.exp (-((r + 1 : ℕ) : ℝ) * u) - (1 - u) ^ (r + 1) =
      (Real.exp (-u) - (1 - u)) * Real.exp (-(r : ℝ) * u) +
        (1 - u) * (Real.exp (-(r : ℝ) * u) - (1 - u) ^ r) by rw [hexp, pow_succ']; ring]
    refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (add_le_add
      (mul_le_mul (exp_neg_sub_one_sub_le hu0) hexp_le (Real.exp_pos _).le (by positivity))
      (mul_le_mul h1u ih (abs_nonneg _) zero_le_one)).trans_eq (by push_cast; ring)

/-- Lipschitz bound `|exp(-s a) - exp(-s b)| ≤ s (b - a)` for `0 ≤ a ≤ b` and `s ≥ 0`. -/
theorem abs_exp_neg_sub_exp_neg_le {s a b : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) (hab : a ≤ b) :
    |Real.exp (-s * a) - Real.exp (-s * b)| ≤ s * (b - a) := by
  have h1 : 0 ≤ 1 - Real.exp (-s * (b - a)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
  rw [show Real.exp (-s * a) - Real.exp (-s * b) =
      Real.exp (-s * a) * (1 - Real.exp (-s * (b - a))) by
      rw [show Real.exp (-s * b) = Real.exp (-s * a) * Real.exp (-s * (b - a)) by
        rw [← Real.exp_add]; congr 1; ring]; ring,
    abs_of_nonneg (mul_nonneg (Real.exp_pos _).le h1)]
  exact (mul_le_mul (Real.exp_le_one_iff.mpr (by nlinarith))
    (by linarith [Real.add_one_le_exp (-s * (b - a))]) h1 zero_le_one).trans_eq (one_mul _)

section OperatorNorms

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

private lemma mem_spectrum_gramOp_Icc (A : X →L[ℝ] Y) {s : ℝ}
    (hs : s ∈ spectrum ℝ A.gramOp) : s ∈ Set.Icc 0 (‖A‖ ^ 2) := by
  refine ⟨spectrum_nonneg_of_nonneg A.nonneg_gramOp hs, ?_⟩
  rcases subsingleton_or_nontrivial (X →L[ℝ] X) with _ | _
  · exact absurd hs fun h ↦
      h ⟨⟨0, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, Subsingleton.elim _ _⟩
  · simpa [A.opNorm_gramOp] using (Real.le_norm_self s).trans (spectrum.norm_le_norm_of_mem hs)

private lemma exp_neg_smul_gramOp_eq_cfc (A : X →L[ℝ] Y) (c : ℝ) :
    NormedSpace.exp (-c • A.gramOp) = cfc (fun s : ℝ ↦ Real.exp (-c * s)) A.gramOp := by
  have hsa : IsSelfAdjoint (-c • A.gramOp) := by
    simpa [IsSelfAdjoint, StarModule.star_smul] using congrArg ((-c) • ·) A.isSelfAdjoint_gramOp
  rw [← CFC.real_exp_eq_normedSpace_exp hsa, ← cfc_comp_smul (-c) Real.exp A.gramOp
    Real.continuous_exp.continuousOn A.isSelfAdjoint_gramOp]; rfl

private lemma id_sub_smul_gramOp_pow_eq_cfc (A : X →L[ℝ] Y) (c : ℝ) (r : ℕ) :
    (ContinuousLinearMap.id ℝ X - c • A.gramOp) ^ r =
      cfc (fun s : ℝ ↦ (1 - c * s) ^ r) A.gramOp := by
  have hid : cfc (fun s : ℝ ↦ c * s) A.gramOp = c • A.gramOp := by
    simpa only [smul_eq_mul, cfc_id' ℝ (a := A.gramOp) (ha := A.isSelfAdjoint_gramOp)] using
      cfc_smul (S := ℝ) (R := ℝ) (A := X →L[ℝ] X) c (fun s : ℝ ↦ s) A.gramOp (by fun_prop)
  have h1 : ContinuousLinearMap.id ℝ X - c • A.gramOp = cfc (fun s : ℝ ↦ 1 - c * s) A.gramOp := by
    rw [cfc_sub (fun _ : ℝ ↦ (1 : ℝ)) (fun s : ℝ ↦ c * s) A.gramOp continuousOn_const
      (by fun_prop), cfc_const_one ℝ (a := A.gramOp) (ha := A.isSelfAdjoint_gramOp), hid]; rfl
  rw [h1, ← cfc_pow (fun s : ℝ ↦ 1 - c * s) r A.gramOp (by fun_prop) A.isSelfAdjoint_gramOp]

/-- Contraction bound `‖exp(-t A* A)‖ ≤ 1` for `t ≥ 0`. -/
theorem opNorm_exp_neg_smul_gramOp_le_one (A : X →L[ℝ] Y) {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp (-t • A.gramOp)‖ ≤ 1 := by
  rw [exp_neg_smul_gramOp_eq_cfc]; refine norm_cfc_le zero_le_one fun s hs ↦ ?_
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (by nlinarith [(mem_spectrum_gramOp_Icc A hs).1])

/-- Stability bound `‖(I - Δt A* A)^r‖ ≤ 1` whenever `Δt ‖A‖² ≤ 2`. -/
theorem opNorm_id_sub_smul_gramOp_pow_le_one (A : X →L[ℝ] Y) {Δt : ℝ≥0}
    (hΔt : (Δt : ℝ) * ‖A‖ ^ 2 ≤ 2) (r : ℕ) :
    ‖(ContinuousLinearMap.id ℝ X - (Δt : ℝ) • A.gramOp) ^ r‖ ≤ 1 := by
  rw [id_sub_smul_gramOp_pow_eq_cfc]; refine norm_cfc_le zero_le_one fun s hs ↦ ?_
  obtain ⟨hs0, hs_le⟩ := mem_spectrum_gramOp_Icc A hs
  have hu2 : (Δt : ℝ) * s ≤ 2 := (mul_le_mul_of_nonneg_left hs_le Δt.coe_nonneg).trans hΔt
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_one₀ (abs_nonneg _)
    (abs_le.mpr ⟨by linarith, by linarith [mul_nonneg Δt.coe_nonneg hs0]⟩)

/-- Semigroup-vs-Euler-power bound `‖exp(-r Δt A* A) - (I - Δt A* A)^r‖ ≤ (r Δt) ‖A‖⁴ Δt / 2`
for `Δt ‖A‖² ≤ 2`. -/
theorem opNorm_exp_neg_smul_gramOp_sub_pow_le (A : X →L[ℝ] Y) {Δt : ℝ≥0}
    (hΔt : (Δt : ℝ) * ‖A‖ ^ 2 ≤ 2) (r : ℕ) :
    ‖NormedSpace.exp (-((r : ℝ) * (Δt : ℝ)) • A.gramOp) -
        (ContinuousLinearMap.id ℝ X - (Δt : ℝ) • A.gramOp) ^ r‖ ≤
      ((r : ℝ) * (Δt : ℝ)) * ‖A‖ ^ 4 * (Δt : ℝ) / 2 := by
  rw [exp_neg_smul_gramOp_eq_cfc, id_sub_smul_gramOp_pow_eq_cfc,
    ← cfc_sub (fun s : ℝ ↦ Real.exp (-((r : ℝ) * (Δt : ℝ)) * s))
      (fun s : ℝ ↦ (1 - (Δt : ℝ) * s) ^ r) A.gramOp (by fun_prop) (by fun_prop)]
  refine norm_cfc_le (by positivity) fun s hs ↦ ?_
  obtain ⟨hs0, hs_le⟩ := mem_spectrum_gramOp_Icc A hs
  have hu0 : 0 ≤ (Δt : ℝ) * s := mul_nonneg Δt.coe_nonneg hs0
  have hu2 : (Δt : ℝ) * s ≤ 2 := (mul_le_mul_of_nonneg_left hs_le Δt.coe_nonneg).trans hΔt
  rw [Real.norm_eq_abs, show -((r : ℝ) * (Δt : ℝ)) * s = -(r : ℝ) * ((Δt : ℝ) * s) by ring]
  refine (abs_exp_neg_mul_sub_one_sub_pow_le hu0 hu2 r).trans ?_
  calc (r : ℝ) * (((Δt : ℝ) * s) ^ 2 / 2)
      ≤ (r : ℝ) * (((Δt : ℝ) * ‖A‖ ^ 2) ^ 2 / 2) := by gcongr
    _ = ((r : ℝ) * (Δt : ℝ)) * ‖A‖ ^ 4 * (Δt : ℝ) / 2 := by ring

/-- Semigroup continuity bound `‖exp(-a A* A) - exp(-b A* A)‖ ≤ ‖A‖² (b - a)` for `0 ≤ a ≤ b`
(line 904). -/
theorem opNorm_exp_neg_smul_gramOp_sub_le (A : X →L[ℝ] Y) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) :
    ‖NormedSpace.exp (-a • A.gramOp) - NormedSpace.exp (-b • A.gramOp)‖ ≤
      ‖A‖ ^ 2 * (b - a) := by
  rw [exp_neg_smul_gramOp_eq_cfc, exp_neg_smul_gramOp_eq_cfc,
    ← cfc_sub (fun s : ℝ ↦ Real.exp (-a * s)) (fun s : ℝ ↦ Real.exp (-b * s))
      A.gramOp (by fun_prop) (by fun_prop)]
  refine norm_cfc_le (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hab)) fun s hs ↦ ?_
  obtain ⟨hs0, hs_le⟩ := mem_spectrum_gramOp_Icc A hs
  rw [Real.norm_eq_abs, show -a * s = -s * a by ring, show -b * s = -s * b by ring]
  exact (abs_exp_neg_sub_exp_neg_le hs0 ha hab).trans
    (mul_le_mul_of_nonneg_right hs_le (sub_nonneg.mpr hab))

end OperatorNorms

end ErrorEstimates

/-! ### 3. Order-One Mean-Square Convergence and Non-Vacuity -/

section MeanSquareConvergence

/-- Explicit constant in the order-one Euler–Maruyama mean-square bound. -/
noncomputable def eulerErrorConst (t_k norm_x₀ norm_A norm_Ay f_sup L_f tr_inv : ℝ) : ℝ :=
  2 * (t_k * norm_A ^ 4 * norm_x₀ / 2) ^ 2 +
    2 * (t_k * (norm_A ^ 2 + t_k * norm_A ^ 4 / 2) * norm_Ay) ^ 2 +
    2 * norm_A ^ 2 * tr_inv * t_k * (((norm_A ^ 2 + t_k * norm_A ^ 4 / 2) * f_sup) ^ 2 + L_f ^ 2)
theorem eulerErrorConst_def (t_k norm_x₀ norm_A norm_Ay f_sup L_f tr_inv : ℝ) :
    eulerErrorConst t_k norm_x₀ norm_A norm_Ay f_sup L_f tr_inv =
      2 * (t_k * norm_A ^ 4 * norm_x₀ / 2) ^ 2 +
        2 * (t_k * (norm_A ^ 2 + t_k * norm_A ^ 4 / 2) * norm_Ay) ^ 2 +
        2 * norm_A ^ 2 * tr_inv * t_k *
          (((norm_A ^ 2 + t_k * norm_A ^ 4 / 2) * f_sup) ^ 2 + L_f ^ 2) := by rfl
@[simp] theorem eulerErrorConst_apply (t_k norm_x₀ norm_A norm_Ay f_sup L_f tr_inv : ℝ) :
    eulerErrorConst t_k norm_x₀ norm_A norm_Ay f_sup L_f tr_inv =
      2 * (t_k * norm_A ^ 4 * norm_x₀ / 2) ^ 2 +
        2 * (t_k * (norm_A ^ 2 + t_k * norm_A ^ 4 / 2) * norm_Ay) ^ 2 +
        2 * norm_A ^ 2 * tr_inv * t_k *
          (((norm_A ^ 2 + t_k * norm_A ^ 4 / 2) * f_sup) ^ 2 + L_f ^ 2) := by rfl
theorem eulerErrorConst_nonneg {t_k norm_x₀ norm_A norm_Ay f_sup L_f tr_inv : ℝ}
    (ht : 0 ≤ t_k) (htr : 0 ≤ tr_inv) :
    0 ≤ eulerErrorConst t_k norm_x₀ norm_A norm_Ay f_sup L_f tr_inv := by
  rw [eulerErrorConst_apply]; positivity

/-- Explicit constant in the order-one exponential Euler mean-square bound. -/
noncomputable def expEulerErrorConst (t_k norm_A norm_Ay f_sup L_f tr_inv : ℝ) : ℝ :=
  (t_k * norm_A ^ 2 * norm_Ay) ^ 2 +
    2 * norm_A ^ 2 * tr_inv * t_k * ((norm_A ^ 2 * f_sup) ^ 2 + L_f ^ 2)
theorem expEulerErrorConst_def (t_k norm_A norm_Ay f_sup L_f tr_inv : ℝ) :
    expEulerErrorConst t_k norm_A norm_Ay f_sup L_f tr_inv =
      (t_k * norm_A ^ 2 * norm_Ay) ^ 2 +
        2 * norm_A ^ 2 * tr_inv * t_k * ((norm_A ^ 2 * f_sup) ^ 2 + L_f ^ 2) := by rfl
@[simp] theorem expEulerErrorConst_apply (t_k norm_A norm_Ay f_sup L_f tr_inv : ℝ) :
    expEulerErrorConst t_k norm_A norm_Ay f_sup L_f tr_inv =
      (t_k * norm_A ^ 2 * norm_Ay) ^ 2 +
        2 * norm_A ^ 2 * tr_inv * t_k * ((norm_A ^ 2 * f_sup) ^ 2 + L_f ^ 2) := by rfl
theorem expEulerErrorConst_nonneg {t_k norm_A norm_Ay f_sup L_f tr_inv : ℝ}
    (ht : 0 ≤ t_k) (htr : 0 ≤ tr_inv) :
    0 ≤ expEulerErrorConst t_k norm_A norm_Ay f_sup L_f tr_inv := by
  rw [expEulerErrorConst_apply]; positivity

section MeanSquareHelpers

private lemma exists_mem_Ioc_step {Δt : ℝ≥0} :
    ∀ k : ℕ, ∀ s ∈ Set.Ioc 0 (k • Δt),
      ∃ j ∈ Finset.range k, s ∈ Set.Ioc (j • Δt) ((j + 1) • Δt)
  | 0, _, hs => by simp at hs
  | k + 1, s, hs => by
    by_cases hle : s ≤ k • Δt
    · obtain ⟨j, hj, hmem⟩ := exists_mem_Ioc_step k s ⟨hs.1, hle⟩
      exact ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)), hmem⟩
    · exact ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), not_le.mp hle, hs.2⟩

private lemma eq_of_mem_Ioc_step {Δt : ℝ≥0} {s : ℝ≥0} {j j' : ℕ}
    (hj : s ∈ Set.Ioc (j • Δt) ((j + 1) • Δt))
    (hj' : s ∈ Set.Ioc (j' • Δt) ((j' + 1) • Δt)) : j' = j := by
  rcases lt_trichotomy j' j with hlt | rfl | hgt
  · exact absurd (hj'.2.trans (nsmul_le_step hlt Δt)) (not_le.mpr hj.1)
  · rfl
  · exact absurd (hj.2.trans (nsmul_le_step hgt Δt)) (not_le.mpr hj'.1)

private lemma sum_indicator_eq_of_mem_Ioc {Δt : ℝ≥0} {k j : ℕ} {s : ℝ≥0}
    (hj : j ∈ Finset.range k) (hsj : s ∈ Set.Ioc (j • Δt) ((j + 1) • Δt)) (g : ℕ → ℝ) :
    ∑ j' ∈ Finset.range k,
        (Set.Ioc (j' • Δt) ((j' + 1) • Δt)).indicator (fun _ ↦ g j') s = g j :=
  (Finset.sum_eq_single j (fun _ _ hne ↦ indicator_of_notMem
    (fun hm ↦ hne (eq_of_mem_Ioc_step hsj hm)) _) (fun hnot ↦ absurd hj hnot)).trans
    (indicator_of_mem hsj _)

private lemma sub_step_rem_bounds {k j : ℕ} {Δt : ℝ≥0} {s : ℝ} (hj : j < k)
    (hs_ge : (j : ℝ) * (Δt : ℝ) ≤ s) (hs_le : s ≤ ((j + 1 : ℕ) : ℝ) * (Δt : ℝ)) :
    0 ≤ (((k - 1 - j : ℕ) : ℝ) * (Δt : ℝ)) ∧
      (((k - 1 - j : ℕ) : ℝ) * (Δt : ℝ)) ≤ (k : ℝ) * (Δt : ℝ) - s ∧
      ((k : ℝ) * (Δt : ℝ) - s) - (((k - 1 - j : ℕ) : ℝ) * (Δt : ℝ)) ≤ (Δt : ℝ) := by
  have hsub : (k - 1 - j : ℕ) = k - (j + 1) := by omega
  refine ⟨by positivity, ?_, ?_⟩ <;>
    · rw [hsub, Nat.cast_sub hj]; push_cast at hs_ge hs_le ⊢; linarith

private lemma sub_step_exp_bounds {k j : ℕ} {Δt : ℝ≥0} {s : ℝ} (hj : j < k)
    (hs_ge : (j : ℝ) * (Δt : ℝ) ≤ s) (hs_le : s ≤ ((j + 1 : ℕ) : ℝ) * (Δt : ℝ)) :
    0 ≤ (k : ℝ) * (Δt : ℝ) - s ∧ (k : ℝ) * (Δt : ℝ) - s ≤ ((k : ℝ) - (j : ℝ)) * (Δt : ℝ) ∧
      ((k : ℝ) - (j : ℝ)) * (Δt : ℝ) - ((k : ℝ) * (Δt : ℝ) - s) ≤ (Δt : ℝ) := by
  have hk_ge : ((j + 1 : ℕ) : ℝ) * (Δt : ℝ) ≤ (k : ℝ) * (Δt : ℝ) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hj) Δt.coe_nonneg
  push_cast at hk_ge hs_le; exact ⟨by linarith, by linarith, by linarith⟩

private lemma sq_add_le_two_mul (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

private lemma det_drift_sum_norm_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (E : ℝ → X →L[ℝ] X) (hE : Continuous E) (T : ℕ → X →L[ℝ] X)
    (y : X) (Δt : ℝ≥0) (k : ℕ) {M_op : ℝ}
    (hbound : ∀ j < k, ∀ s : ℝ, (j : ℝ) * (Δt : ℝ) ≤ s →
      s ≤ ((j + 1 : ℕ) : ℝ) * (Δt : ℝ) → ‖E s - T j‖ ≤ M_op * (Δt : ℝ)) :
    ‖(∑ j ∈ Finset.range k,
        ∫ s in ((j : ℝ) * (Δt : ℝ))..(((j + 1 : ℕ) : ℝ) * (Δt : ℝ)), E s y) -
      (∑ j ∈ Finset.range k, T j ((Δt : ℝ) • y))‖ ≤
      ((k : ℝ) * (Δt : ℝ)) * M_op * ‖y‖ * (Δt : ℝ) := by
  have hterm : ∀ j ∈ Finset.range k,
      ‖(∫ s in ((j : ℝ) * (Δt : ℝ))..(((j + 1 : ℕ) : ℝ) * (Δt : ℝ)), E s y) -
        T j ((Δt : ℝ) • y)‖ ≤ M_op * ‖y‖ * (Δt : ℝ) ^ 2 := fun j hj ↦ by
    have hab : (j : ℝ) * (Δt : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * (Δt : ℝ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ j) Δt.coe_nonneg
    have hconst : T j ((Δt : ℝ) • y) =
        ∫ _ in ((j : ℝ) * (Δt : ℝ))..(((j + 1 : ℕ) : ℝ) * (Δt : ℝ)), T j y := by
      rw [map_smul, intervalIntegral.integral_const,
        show (((j + 1 : ℕ) : ℝ) * (Δt : ℝ) - (j : ℝ) * (Δt : ℝ)) = (Δt : ℝ) by push_cast; ring]
    rw [hconst, ← intervalIntegral.integral_sub
      ((hE.clm_apply continuous_const).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M_op * ‖y‖ * (Δt : ℝ))
      fun s hs ↦ ?_).trans_eq (by rw [abs_of_nonneg (sub_nonneg.mpr hab)]; push_cast; ring)
    rw [Set.uIoc_of_le hab] at hs
    exact ((E s - T j).le_opNorm y).trans (by
      linarith [mul_le_mul_of_nonneg_right (hbound j (Finset.mem_range.mp hj) s hs.1.le hs.2)
        (norm_nonneg y)])
  rw [← Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans_eq
    (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring))

variable {Ω X Y : Type*} [MeasurableSpace Ω] {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

omit [MeasurableSpace Ω] [CompleteSpace X] [CompleteSpace Y] in
private lemma dt_mul_opNorm_sq_le_two {A : X →L[ℝ] Y} {Δt : ℝ≥0}
    (hΔt_lt : (Δt : ℝ) < 2 / ‖A‖ ^ 2) : (Δt : ℝ) * ‖A‖ ^ 2 ≤ 2 := by
  by_cases hA0 : ‖A‖ = 0
  · rw [hA0, zero_pow two_ne_zero, div_zero] at hΔt_lt
    exact absurd hΔt_lt (not_lt.mpr Δt.coe_nonneg)
  · exact ((lt_div_iff₀ (sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg A) (Ne.symm hA0)))).mp
      hΔt_lt).le

omit [MeasurableSpace Ω] in
private lemma continuous_exp_sub_gramOp (A : X →L[ℝ] Y) (T : ℝ) :
    Continuous fun s : ℝ ↦ NormedSpace.exp (-(T - s) • A.gramOp) :=
  (differentiable_exp_smul_const (𝕂 := ℝ) A.gramOp).continuous.comp (by fun_prop)

omit [MeasurableSpace Ω] in
private lemma showalterMean_split_step (A : X →L[ℝ] Y) (x₀ : X) (yδ : Y) (Δt : ℝ≥0) (k : ℕ) :
    showalterMean A x₀ yδ (k • Δt) =
      NormedSpace.exp (-((k : ℝ) * (Δt : ℝ)) • A.gramOp) x₀ +
        ∑ j ∈ Finset.range k,
          ∫ s in ((j : ℝ) * (Δt : ℝ))..(((j + 1 : ℕ) : ℝ) * (Δt : ℝ)),
            NormedSpace.exp (-(((k : ℝ) * (Δt : ℝ)) - s) • A.gramOp) (A.adjoint yδ) := by
  have hint : ∀ j < k, IntervalIntegrable
      (fun s : ℝ ↦ NormedSpace.exp (-(((k : ℝ) * (Δt : ℝ)) - s) • A.gramOp) (A.adjoint yδ))
      volume ((j : ℝ) * (Δt : ℝ)) (((j + 1 : ℕ) : ℝ) * (Δt : ℝ)) := fun _ _ ↦
    ((continuous_exp_sub_gramOp A _).clm_apply continuous_const).intervalIntegrable _ _
  rw [showalterMean_def]; simp only [nsmul_eq_mul]; congr 1
  simpa using (intervalIntegral.sum_integral_adjacent_intervals hint).symm

private lemma sarStep_mse_le_aux {A : X →L[ℝ] Y}
    {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y} {lam q : ℕ → ℝ}
    (hA : IsSingularBasis A u v lam) (hq : ∀ j, 0 ≤ q j) (htr : SummableInvGramTrace lam q)
    (x₀ : X) (yδ : Y) (hβ : IsIndepBrownianFamily β P) {f : ℝ → ℝ} (hf : IsBoundedAuxFun f)
    {L : ℝ≥0} (hLip : LipschitzWith L f) (Δt : ℝ≥0) (k : ℕ) (step : Lp X 2 P) (det : X)
    (coeff : ℕ → ℕ → ℝ) {M_op C_det : ℝ} (hM_op : 0 ≤ M_op)
    (hcoeff_one : ∀ j < k, ∀ m, |coeff j m| ≤ 1)
    (hcoeff_err : ∀ j < k, ∀ m, ∀ s : ℝ, (j : ℝ) * (Δt : ℝ) ≤ s →
      s ≤ ((j + 1 : ℕ) : ℝ) * (Δt : ℝ) →
      |Real.exp (-(lam m) ^ 2 * ((k : ℝ) * (Δt : ℝ) - s)) - coeff j m| ≤ M_op * (Δt : ℝ))
    (hstep_eq : step = (let _ := hβ.isProbabilityMeasure; Lp.const 2 P det) +
      hilbertWienerSeriesL2 hβ (fun m ↦ (u m : X)) (k • Δt) (stepNoiseIntegrand q f Δt k coeff))
    (hdet_sq : ‖showalterMean A x₀ yδ (k • Δt) - det‖ ^ 2 ≤ C_det * (Δt : ℝ) ^ 2) :
    ∫ ω, ‖(sarMildSolutionL2 A x₀ yδ hβ u lam q f (k • Δt)) ω - step ω‖ ^ 2 ∂P ≤
      (C_det + ‖A‖ ^ 2 * invGramTrace lam q * ((k : ℝ) * (Δt : ℝ)) *
        (2 * ((M_op * auxSupNorm f) ^ 2 + (L : ℝ) ^ 2))) * (Δt : ℝ) ^ 2 := by
  have := hβ.isProbabilityMeasure
  have hq_sum := summable_q_of_summableInvGramTrace hA.lam_pos hA.lam_antitone hq htr
  let g₁ : ℕ → Lp ℝ 2 (timeMeasure (k • Δt)) := fun m ↦ modalSarIntegrand (lam m) (q m) f (k • Δt)
  let g₂ : ℕ → Lp ℝ 2 (timeMeasure (k • Δt)) := stepNoiseIntegrand q f Δt k coeff
  have hg₁ := summable_norm_modalSarIntegrand_sq hA.lam_pos hq htr hf (k • Δt)
  have hg₂ : Summable fun m : ℕ ↦ ‖g₂ m‖ ^ 2 := by
    let B : ℝ := ∑ j ∈ Finset.range k, |f ((j : ℝ) * (Δt : ℝ))| * Real.sqrt (Δt : ℝ)
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun m ↦ ?_) (hq_sum.mul_left (B ^ 2))
    have htri : ‖g₂ m‖ ≤ B * Real.sqrt (q m) := by
      dsimp only [g₂]; rw [stepNoiseIntegrand]; refine (norm_sum_le _ _).trans ?_
      dsimp only [B]; rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj_lt := Finset.mem_range.mp hj
      have hsq := norm_indicatorConstLp_Ioc_sq (nsmul_le_step (Nat.le_succ j) Δt)
        (nsmul_le_step hj_lt Δt) (Real.sqrt (q m))
      rw [show (((j + 1) • Δt : ℝ≥0) : ℝ) - ((j • Δt : ℝ≥0) : ℝ) = (Δt : ℝ) by
        push_cast [nsmul_eq_mul]; ring, ← Real.sq_sqrt Δt.coe_nonneg, ← mul_pow] at hsq
      rw [norm_smul, Real.norm_eq_abs, abs_mul, (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hcoeff_one j hj_lt m)
        (abs_nonneg _)) (by positivity)).trans_eq (by ring)
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans_eq
      (by rw [mul_pow, Real.sq_sqrt (hq m)])
  have hg_sub : Summable fun m : ℕ ↦ ‖(g₁ - g₂) m‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun m ↦
      (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans (sq_add_le_two_mul _ _))
      ((hg₁.mul_left 2).add (hg₂.mul_left 2))
  have hae : (fun ω ↦ ‖(sarMildSolutionL2 A x₀ yδ hβ u lam q f (k • Δt)) ω - step ω‖ ^ 2) =ᵐ[P]
      fun ω ↦ ‖((showalterMean A x₀ yδ (k • Δt) - det) +
        (hilbertWienerSeriesL2 hβ (fun m ↦ (u m : X)) (k • Δt) (g₁ - g₂)) ω) - 0‖ ^ 2 := by
    filter_upwards [coeFn_sarMildSolutionL2 A x₀ yδ hβ u lam q f (k • Δt),
      Lp.coeFn_add (Lp.const 2 P det) (hilbertWienerSeriesL2 hβ (fun m ↦ (u m : X)) (k • Δt) g₂),
      Lp.coeFn_const 2 P det, Lp.coeFn_sub (hilbertWienerSeriesL2 hβ (fun m ↦ (u m : X))
        (k • Δt) g₁) (hilbertWienerSeriesL2 hβ (fun m ↦ (u m : X)) (k • Δt) g₂)]
      with ω hsar hst hconst hsub
    rw [hilbertWienerSeriesL2_sub hβ (orthonormal_coe_u u) (k • Δt) hg₁ hg₂, hsub, Pi.sub_apply,
      hsar, hstep_eq, hst, Pi.add_apply, hconst, sarNoiseL2_def,
      show ((k • Δt : ℝ≥0) : ℝ) = k • (Δt : ℝ) by simp [nsmul_eq_mul], sub_zero]
    dsimp only [Function.const_apply, g₁]; congr 1; abel_nf
  rw [integral_congr_ae hae, integral_norm_const_add_sub_sq hβ _ (0 : X) (orthonormal_coe_u u)
    (k • Δt) hg_sub, sub_zero]
  simp only [Pi.sub_apply]
  let C_n : ℝ := 2 * ((M_op * auxSupNorm f) ^ 2 + (L : ℝ) ^ 2)
  let M_noise : ℝ := ((k : ℝ) * (Δt : ℝ)) * C_n * (Δt : ℝ) ^ 2
  have hmode_sq : ∀ m : ℕ, ‖g₁ m - g₂ m‖ ^ 2 ≤ q m * M_noise := fun m ↦ by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    let maj : ℝ≥0 → ℝ := fun s ↦ ∑ j ∈ Finset.range k,
      (Set.Ioc (j • Δt) ((j + 1) • Δt)).indicator (fun _ ↦ q m * C_n * (Δt : ℝ) ^ 2) s
    have hIoc : ∀ᵐ s ∂timeMeasure (k • Δt), s ∈ Set.Ioc 0 (k • Δt) := by
      rw [timeMeasure_def]; exact ae_restrict_mem measurableSet_Ioc
    have hae_m : (fun s ↦ ‖(g₁ m - g₂ m) s‖ ^ 2) ≤ᵐ[timeMeasure (k • Δt)] maj := by
      filter_upwards [Lp.coeFn_sub (g₁ m) (g₂ m), coeFn_modalSarIntegrand (lam m) (q m) hf
        (k • Δt), coeFn_stepNoiseIntegrand q f Δt k coeff m,
        ae_abs_le_auxSupNorm_timeMeasure hf (k • Δt), hIoc] with s hsub hmod hst hfs hsIoc
      obtain ⟨j, hj, hsj⟩ := exists_mem_Ioc_step k s hsIoc; have hj_lt := Finset.mem_range.mp hj
      have hs_ge : (j : ℝ) * (Δt : ℝ) ≤ (s : ℝ) := by
        simpa [nsmul_eq_mul] using NNReal.coe_le_coe.mpr hsj.1.le
      have hs_le : (s : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * (Δt : ℝ) := by
        simpa [nsmul_eq_mul] using NNReal.coe_le_coe.mpr hsj.2
      have hlip_s : |f (s : ℝ) - f ((j : ℝ) * (Δt : ℝ))| ≤ (L : ℝ) * (Δt : ℝ) := by
        have hd := hLip.dist_le_mul (s : ℝ) ((j : ℝ) * (Δt : ℝ))
        rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs_ge)] at hd
        exact hd.trans (mul_le_mul_of_nonneg_left (by push_cast at hs_le; linarith) L.coe_nonneg)
      have hp1_sq : ((Real.exp (-(lam m) ^ 2 * ((k : ℝ) * (Δt : ℝ) - s)) - coeff j m) *
          f s) ^ 2 ≤ (M_op * auxSupNorm f * (Δt : ℝ)) ^ 2 := by
        rw [← sq_abs (_ * f s), abs_mul]
        exact pow_le_pow_left₀ (by positivity) ((mul_le_mul (hcoeff_err j hj_lt m (s : ℝ)
          hs_ge hs_le) hfs (abs_nonneg _) (mul_nonneg hM_op Δt.coe_nonneg)).trans_eq (by ring)) 2
      have hp2_sq : (coeff j m * (f (s : ℝ) - f ((j : ℝ) * (Δt : ℝ)))) ^ 2 ≤
          ((L : ℝ) * (Δt : ℝ)) ^ 2 := by
        rw [← sq_abs (_ * _), abs_mul]
        exact pow_le_pow_left₀ (by positivity) ((mul_le_mul (hcoeff_one j hj_lt m) hlip_s
          (abs_nonneg _) zero_le_one).trans_eq (one_mul _)) 2
      dsimp only [maj]
      rw [hsub, Pi.sub_apply, hmod, hst,
        sum_indicator_eq_of_mem_Ioc hj hsj
          (fun j' ↦ f ((j' : ℝ) * (Δt : ℝ)) * coeff j' m * Real.sqrt (q m)),
        sum_indicator_eq_of_mem_Ioc hj hsj (fun _ ↦ q m * C_n * (Δt : ℝ) ^ 2),
        Real.norm_eq_abs, sq_abs,
        show Real.sqrt (q m) * Real.exp (-(lam m) ^ 2 * (((k • Δt : ℝ≥0) : ℝ) - s)) * f s -
            f ((j : ℝ) * (Δt : ℝ)) * coeff j m * Real.sqrt (q m) =
          Real.sqrt (q m) *
            ((Real.exp (-(lam m) ^ 2 * ((k : ℝ) * (Δt : ℝ) - s)) - coeff j m) * f s +
              coeff j m * (f s - f ((j : ℝ) * (Δt : ℝ)))) by push_cast [nsmul_eq_mul]; ring,
        mul_pow, Real.sq_sqrt (hq m), mul_assoc (q m)]
      exact mul_le_mul_of_nonneg_left ((sq_add_le_two_mul _ _).trans ((add_le_add
        (mul_le_mul_of_nonneg_left hp1_sq zero_le_two)
        (mul_le_mul_of_nonneg_left hp2_sq zero_le_two)).trans_eq
        (by dsimp only [C_n]; ring))) (hq m)
    have hterm_int : ∀ j ∈ Finset.range k,
        (∫ s, (Set.Ioc (j • Δt) ((j + 1) • Δt)).indicator
          (fun _ ↦ q m * C_n * (Δt : ℝ) ^ 2) s ∂timeMeasure (k • Δt)) =
          (Δt : ℝ) * (q m * C_n * (Δt : ℝ) ^ 2) := fun j hj ↦ by
      rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, measureReal_def,
        timeMeasure_Ioc, min_eq_left (nsmul_le_step (Finset.mem_range.mp hj) Δt),
        show (((j + 1) • Δt : ℝ≥0) : ℝ) - ((j • Δt : ℝ≥0) : ℝ) = (Δt : ℝ) by
          push_cast [nsmul_eq_mul]; ring, ENNReal.toReal_ofReal Δt.coe_nonneg]
    refine (integral_mono_ae ((Lp.memLp _).integrable_norm_pow (by norm_num))
      (integrable_finsetSum _ fun _ _ ↦ (integrable_const _).indicator measurableSet_Ioc)
      hae_m).trans_eq ?_
    rw [integral_finsetSum _ fun _ _ ↦ (integrable_const _).indicator measurableSet_Ioc,
      Finset.sum_congr rfl hterm_int, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    dsimp only [M_noise, C_n]; ring
  have hnoise_sum : Summable fun m : ℕ ↦ ‖g₁ m - g₂ m‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hmode_sq (hq_sum.mul_right M_noise)
  have htsum : ∑' m : ℕ, ‖g₁ m - g₂ m‖ ^ 2 ≤ ‖A‖ ^ 2 * invGramTrace lam q * M_noise := by
    refine (hnoise_sum.tsum_le_tsum hmode_sq (hq_sum.mul_right M_noise)).trans ?_
    rw [tsum_mul_right, ← lam_zero_eq_opNorm hA]
    exact mul_le_mul_of_nonneg_right (tsum_q_le_mul_invGramTrace hA.lam_pos hA.lam_antitone hq htr)
      (by dsimp only [M_noise, C_n]; positivity)
  refine (add_le_add hdet_sq htsum).trans_eq ?_; dsimp only [M_noise, C_n]; ring

end MeanSquareHelpers

private lemma euler_scalar_rem_le {lam_m normA : ℝ} (hlam_sq : lam_m ^ 2 ≤ normA ^ 2)
    {Δt : ℝ≥0} (hΔt_le : (Δt : ℝ) * normA ^ 2 ≤ 2) {k j : ℕ} (hj : j < k) {s : ℝ}
    (hs_ge : (j : ℝ) * (Δt : ℝ) ≤ s) (hs_le : s ≤ ((j + 1 : ℕ) : ℝ) * (Δt : ℝ)) :
    |Real.exp (-lam_m ^ 2 * ((k : ℝ) * (Δt : ℝ) - s)) -
        (1 - (Δt : ℝ) * lam_m ^ 2) ^ (k - 1 - j)| ≤
      (normA ^ 2 + (k : ℝ) * (Δt : ℝ) * normA ^ 4 / 2) * (Δt : ℝ) := by
  obtain ⟨hrem_nn, hrem_le, hgap⟩ := sub_step_rem_bounds hj hs_ge hs_le
  have h1 : |Real.exp (-lam_m ^ 2 * ((k : ℝ) * (Δt : ℝ) - s)) -
      Real.exp (-lam_m ^ 2 * (((k - 1 - j : ℕ) : ℝ) * (Δt : ℝ)))| ≤ normA ^ 2 * (Δt : ℝ) := by
    rw [abs_sub_comm]; exact (abs_exp_neg_sub_exp_neg_le (sq_nonneg _) hrem_nn hrem_le).trans
      (mul_le_mul hlam_sq hgap (sub_nonneg.mpr hrem_le) (by positivity))
  have hu0 : 0 ≤ (Δt : ℝ) * lam_m ^ 2 := mul_nonneg Δt.coe_nonneg (sq_nonneg _)
  have hk_ge : ((k - 1 - j : ℕ) : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (Nat.sub_le (k - 1) j).trans (Nat.pred_le k)
  have h2 : |Real.exp (-lam_m ^ 2 * (((k - 1 - j : ℕ) : ℝ) * (Δt : ℝ))) -
      (1 - (Δt : ℝ) * lam_m ^ 2) ^ (k - 1 - j)| ≤
      (k : ℝ) * (Δt : ℝ) * normA ^ 4 * (Δt : ℝ) / 2 := by
    rw [show -lam_m ^ 2 * (((k - 1 - j : ℕ) : ℝ) * (Δt : ℝ)) =
      -((k - 1 - j : ℕ) : ℝ) * ((Δt : ℝ) * lam_m ^ 2) by ring]
    have h4 := pow_le_pow_left₀ hu0 (mul_le_mul_of_nonneg_left hlam_sq Δt.coe_nonneg) 2
    exact (abs_exp_neg_mul_sub_one_sub_pow_le hu0
      ((mul_le_mul_of_nonneg_left hlam_sq Δt.coe_nonneg).trans hΔt_le) (k - 1 - j)).trans
      ((mul_le_mul hk_ge (div_le_div_of_nonneg_right h4 zero_le_two) (by positivity)
        (Nat.cast_nonneg k)).trans_eq (by ring))
  exact (abs_sub_le _ _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- **Proposition 5 for Explicit Euler (Eqs. (68), (70), lines 852–922)**:
for `f` with `IsBoundedAuxFun f` and `LipschitzWith L f`, `0 < Δt < 2 / ‖A‖²`, and
`SummableInvGramTrace lam q`, explicit Euler satisfies `𝔼‖x^δ(t_k) - x_k^δ‖² ≤ C Δt²`. -/
theorem eulerSarStep_mse_le {Ω X Y : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {β : ℕ → ℝ≥0 → Ω → ℝ} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {A : X →L[ℝ] Y} {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ}
    {v : ℕ → Y} {lam q : ℕ → ℝ} (hA : IsSingularBasis A u v lam)
    (hq : ∀ j, 0 ≤ q j) (htr : SummableInvGramTrace lam q)
    (x₀ : X) (yδ : Y) (hβ : IsIndepBrownianFamily β P) {f : ℝ → ℝ}
    (hf : IsBoundedAuxFun f) {L : ℝ≥0} (hLip : LipschitzWith L f)
    {Δt : ℝ≥0} (hΔt_pos : 0 < Δt) (hΔt_lt : (Δt : ℝ) < 2 / ‖A‖ ^ 2) (k : ℕ) :
    ∫ ω, ‖(sarMildSolutionL2 A x₀ yδ hβ u lam q f (k • Δt)) ω -
        (eulerSarStep A x₀ yδ hβ u q f Δt k) ω‖ ^ 2 ∂P ≤
      eulerErrorConst ((k : ℝ) * (Δt : ℝ)) ‖x₀‖ ‖A‖ ‖A.adjoint yδ‖ (auxSupNorm f) (L : ℝ)
        (invGramTrace lam q) * (Δt : ℝ) ^ 2 := by
  have hΔt_le := dt_mul_opNorm_sq_le_two hΔt_lt
  have hq_sum := summable_q_of_summableInvGramTrace hA.lam_pos hA.lam_antitone hq htr
  let coeff (j m : ℕ) : ℝ := (1 - (Δt : ℝ) * (lam m) ^ 2) ^ (k - 1 - j)
  have hcoeff_one : ∀ j < k, ∀ m, |coeff j m| ≤ 1 := fun j _ m ↦ by
    have h0 : 0 ≤ (Δt : ℝ) * (lam m) ^ 2 := mul_nonneg hΔt_pos.le (sq_nonneg _)
    have h2 : (Δt : ℝ) * (lam m) ^ 2 ≤ 2 :=
      (mul_le_mul_of_nonneg_left (lam_sq_le_opNorm_sq hA m) hΔt_pos.le).trans hΔt_le
    dsimp only [coeff]; rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩)
  let S : X →L[ℝ] X := ContinuousLinearMap.id ℝ X - (Δt : ℝ) • A.gramOp
  have hdrift : ‖(∑ j ∈ Finset.range k, ∫ s in ((j : ℝ) * (Δt : ℝ))..(((j + 1 : ℕ) : ℝ) *
        (Δt : ℝ)), NormedSpace.exp (-(((k : ℝ) * (Δt : ℝ)) - s) • A.gramOp) (A.adjoint yδ)) -
      (∑ j ∈ Finset.range k, (S ^ (k - 1 - j)) ((Δt : ℝ) • A.adjoint yδ))‖ ≤
      ((k : ℝ) * (Δt : ℝ)) * (‖A‖ ^ 2 + (k : ℝ) * (Δt : ℝ) * ‖A‖ ^ 4 / 2) *
        ‖A.adjoint yδ‖ * (Δt : ℝ) := by
    refine det_drift_sum_norm_le _ (continuous_exp_sub_gramOp A _) (fun j ↦ S ^ (k - 1 - j))
      (A.adjoint yδ) Δt k fun j hj_lt s hs_ge hs_le ↦ ?_
    obtain ⟨hrem_nn, hrem_le, hgap⟩ := sub_step_rem_bounds hj_lt hs_ge hs_le
    have hop1 : ‖NormedSpace.exp (-((k : ℝ) * (Δt : ℝ) - s) • A.gramOp) - NormedSpace.exp
        (-(((k - 1 - j : ℕ) : ℝ) * (Δt : ℝ)) • A.gramOp)‖ ≤ ‖A‖ ^ 2 * (Δt : ℝ) := by
      rw [norm_sub_rev]; exact (opNorm_exp_neg_smul_gramOp_sub_le A hrem_nn hrem_le).trans
        (mul_le_mul_of_nonneg_left hgap (sq_nonneg _))
    have hk_ge : ((k - 1 - j : ℕ) : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (Nat.sub_le (k - 1) j).trans (Nat.pred_le k)
    have hop2 : ‖NormedSpace.exp (-(((k - 1 - j : ℕ) : ℝ) * (Δt : ℝ)) • A.gramOp) -
        S ^ (k - 1 - j)‖ ≤ (k : ℝ) * (Δt : ℝ) * ‖A‖ ^ 4 * (Δt : ℝ) / 2 :=
      (opNorm_exp_neg_smul_gramOp_sub_pow_le A hΔt_le (k - 1 - j)).trans (by gcongr)
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add hop1 hop2).trans_eq (by ring))
  have hinit : ‖(NormedSpace.exp (-((k : ℝ) * (Δt : ℝ)) • A.gramOp) - S ^ k) x₀‖ ≤
      ((k : ℝ) * (Δt : ℝ)) * ‖A‖ ^ 4 * ‖x₀‖ / 2 * (Δt : ℝ) :=
    (ContinuousLinearMap.le_opNorm _ x₀).trans ((mul_le_mul_of_nonneg_right
      (opNorm_exp_neg_smul_gramOp_sub_pow_le A hΔt_le k) (norm_nonneg x₀)).trans_eq (by ring))
  have hdet_sq : ‖showalterMean A x₀ yδ (k • Δt) - eulerDetStep A x₀ yδ Δt k‖ ^ 2 ≤
      (2 * (((k : ℝ) * (Δt : ℝ)) * ‖A‖ ^ 4 * ‖x₀‖ / 2) ^ 2 + 2 * (((k : ℝ) * (Δt : ℝ)) *
        (‖A‖ ^ 2 + (k : ℝ) * (Δt : ℝ) * ‖A‖ ^ 4 / 2) * ‖A.adjoint yδ‖) ^ 2) * (Δt : ℝ) ^ 2 := by
    rw [showalterMean_split_step, eulerDetStep_eq, add_sub_add_comm, ← sub_apply]
    exact (pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add hinit
      hdrift)) 2).trans ((sq_add_le_two_mul _ _).trans_eq (by ring))
  refine (sarStep_mse_le_aux hA hq htr x₀ yδ hβ hf hLip Δt k _ _ coeff (by positivity)
    hcoeff_one (fun j hj m _ hs_ge hs_le ↦ euler_scalar_rem_le (lam_sq_le_opNorm_sq hA m)
      hΔt_le hj hs_ge hs_le) (eulerSarStep_eq hA hq hq_sum x₀ yδ hβ f Δt k) hdet_sq).trans_eq ?_
  rw [eulerErrorConst_apply]; ring

/-- **Proposition 5 for Exponential Euler (Eqs. (69), (70), lines 852–936)**:
for `f` with `IsBoundedAuxFun f` and `LipschitzWith L f`, arbitrary `0 < Δt`, and
`SummableInvGramTrace lam q`, exponential Euler satisfies `𝔼‖x^δ(t_k) - x_k^δ‖² ≤ C Δt²`. -/
theorem expEulerSarStep_mse_le {Ω X Y : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {β : ℕ → ℝ≥0 → Ω → ℝ} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {A : X →L[ℝ] Y} {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ}
    {v : ℕ → Y} {lam q : ℕ → ℝ} (hA : IsSingularBasis A u v lam)
    (hq : ∀ j, 0 ≤ q j) (htr : SummableInvGramTrace lam q)
    (x₀ : X) (yδ : Y) (hβ : IsIndepBrownianFamily β P) {f : ℝ → ℝ}
    (hf : IsBoundedAuxFun f) {L : ℝ≥0} (hLip : LipschitzWith L f)
    {Δt : ℝ≥0} (hΔt_pos : 0 < Δt) (k : ℕ) :
    ∫ ω, ‖(sarMildSolutionL2 A x₀ yδ hβ u lam q f (k • Δt)) ω -
        (expEulerSarStep A x₀ yδ hβ u q f Δt k) ω‖ ^ 2 ∂P ≤
      expEulerErrorConst ((k : ℝ) * (Δt : ℝ)) ‖A‖ ‖A.adjoint yδ‖ (auxSupNorm f) (L : ℝ)
        (invGramTrace lam q) * (Δt : ℝ) ^ 2 := by
  have hq_sum := summable_q_of_summableInvGramTrace hA.lam_pos hA.lam_antitone hq htr
  let coeff (j m : ℕ) : ℝ := Real.exp (-(((k : ℝ) - (j : ℝ)) * (Δt : ℝ)) * (lam m) ^ 2)
  have hcoeff_one : ∀ j < k, ∀ m, |coeff j m| ≤ 1 := fun j hj_lt m ↦ by
    dsimp only [coeff]; rw [abs_of_pos (Real.exp_pos _), neg_mul]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (mul_nonneg (sub_nonneg.mpr
      (by exact_mod_cast hj_lt.le)) hΔt_pos.le) (sq_nonneg _)))
  have hdrift : ‖showalterMean A x₀ yδ (k • Δt) - expEulerDetStep A x₀ yδ Δt k‖ ≤
      ((k : ℝ) * (Δt : ℝ)) * ‖A‖ ^ 2 * ‖A.adjoint yδ‖ * (Δt : ℝ) := by
    rw [showalterMean_split_step, expEulerDetStep_eq, add_sub_add_left_eq_sub]
    refine det_drift_sum_norm_le _ (continuous_exp_sub_gramOp A _) (fun j ↦ NormedSpace.exp
      (-(((k : ℝ) - (j : ℝ)) * (Δt : ℝ)) • A.gramOp)) (A.adjoint yδ) Δt k fun j hj _ hg hl ↦ ?_
    obtain ⟨ha, hb, hg⟩ := sub_step_exp_bounds hj hg hl
    exact (opNorm_exp_neg_smul_gramOp_sub_le A ha hb).trans
      (mul_le_mul_of_nonneg_left hg (sq_nonneg _))
  have hdet_sq : ‖showalterMean A x₀ yδ (k • Δt) - expEulerDetStep A x₀ yδ Δt k‖ ^ 2 ≤
      (((k : ℝ) * (Δt : ℝ)) * ‖A‖ ^ 2 * ‖A.adjoint yδ‖) ^ 2 * (Δt : ℝ) ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) hdrift 2).trans_eq (by ring)
  refine (sarStep_mse_le_aux hA hq htr x₀ yδ hβ hf hLip Δt k _ _ coeff (sq_nonneg _)
    hcoeff_one (fun j hj m s hs_ge hs_le ↦ by
      dsimp only [coeff]; obtain ⟨ha, hb, hgap⟩ := sub_step_exp_bounds hj hs_ge hs_le
      rw [show -(((k : ℝ) - (j : ℝ)) * (Δt : ℝ)) * (lam m) ^ 2 =
        -(lam m) ^ 2 * (((k : ℝ) - (j : ℝ)) * (Δt : ℝ)) by ring]
      exact (abs_exp_neg_sub_exp_neg_le (sq_nonneg _) ha hb).trans
        (mul_le_mul (lam_sq_le_opNorm_sq hA m) hgap (sub_nonneg.mpr hb) (sq_nonneg _)))
    (expEulerSarStep_eq hA hq hq_sum x₀ yδ hβ f Δt k) hdet_sq).trans_eq ?_
  rw [expEulerErrorConst_apply]; ring

/-- Non-vacuity witness instantiating `eulerSarStep_mse_le` and `expEulerSarStep_mse_le` on
`greenOp` and `greenCovOp` with `f t = (1 + max t 0)⁻¹` and `Δt = 1`. -/
theorem nonvacuity_numericalSchemes_greenOp :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (β : ℕ → ℝ≥0 → Ω → ℝ)
      (hβ : @IsIndepBrownianFamily Ω mΩ β P),
      IsDiagonalizedOn greenCovOp greenOp greenKerPerpBasis greenCovEigenval ∧
      greenBenchX ≠ 0 ∧ greenBenchY ≠ 0 ∧ 0 < invGramTrace greenSingularVal greenCovEigenval ∧
      (1 : ℝ) < 2 / ‖greenOp‖ ^ 2 ∧ IsBoundedAuxFun (fun t : ℝ ↦ (1 + max t 0)⁻¹) ∧
      LipschitzWith 1 (fun t : ℝ ↦ (1 + max t 0)⁻¹) ∧ ∀ k : ℕ,
        (∫ ω, ‖(sarMildSolutionL2 greenOp greenBenchX greenBenchY hβ greenKerPerpBasis
            greenSingularVal greenCovEigenval (fun t : ℝ ↦ (1 + max t 0)⁻¹)
            (k • (1 : ℝ≥0))) ω -
          (eulerSarStep greenOp greenBenchX greenBenchY hβ greenKerPerpBasis
            greenCovEigenval (fun t : ℝ ↦ (1 + max t 0)⁻¹) (1 : ℝ≥0) k) ω‖ ^ 2 ∂P ≤
          eulerErrorConst ((k : ℝ) * ((1 : ℝ≥0) : ℝ)) ‖greenBenchX‖ ‖greenOp‖
            ‖greenOp.adjoint greenBenchY‖ (auxSupNorm (fun t : ℝ ↦ (1 + max t 0)⁻¹)) 1
            (invGramTrace greenSingularVal greenCovEigenval) * ((1 : ℝ≥0) : ℝ) ^ 2) ∧
        (∫ ω, ‖(sarMildSolutionL2 greenOp greenBenchX greenBenchY hβ greenKerPerpBasis
            greenSingularVal greenCovEigenval (fun t : ℝ ↦ (1 + max t 0)⁻¹)
            (k • (1 : ℝ≥0))) ω -
          (expEulerSarStep greenOp greenBenchX greenBenchY hβ greenKerPerpBasis
            greenCovEigenval (fun t : ℝ ↦ (1 + max t 0)⁻¹) (1 : ℝ≥0) k) ω‖ ^ 2 ∂P ≤
          expEulerErrorConst ((k : ℝ) * ((1 : ℝ≥0) : ℝ)) ‖greenOp‖
            ‖greenOp.adjoint greenBenchY‖ (auxSupNorm (fun t : ℝ ↦ (1 + max t 0)⁻¹)) 1
            (invGramTrace greenSingularVal greenCovEigenval) * ((1 : ℝ≥0) : ℝ) ^ 2) := by
  obtain ⟨Ω, mΩ, P, hP, β, hβ⟩ := exists_isIndepBrownianFamily
  let _ := hP; let f : ℝ → ℝ := fun t ↦ (1 + max t 0)⁻¹
  have hf_bdd : IsBoundedAuxFun f := IsBoundedAuxFun.of_bound (Continuous.inv₀ (by fun_prop)
    fun t ↦ by linarith [le_max_right t 0]).aestronglyMeasurable (M := 1) fun s _ ↦ by
    have h1 : 1 ≤ 1 + max s 0 := by linarith [le_max_right s 0]
    rw [abs_of_pos (inv_pos.mpr (by linarith))]; exact inv_le_one_of_one_le₀ h1
  have hf_lip : LipschitzWith 1 f := lipschitzWith_iff_dist_le_mul.mpr fun s t ↦ by
    have hs1 : 1 ≤ 1 + max s 0 := by linarith [le_max_right s 0]
    have ht1 : 1 ≤ 1 + max t 0 := by linarith [le_max_right t 0]
    have hs0 : 1 + max s 0 ≠ 0 := by linarith
    have ht0 : 1 + max t 0 ≠ 0 := by linarith
    have hmax : |max t 0 - max s 0| ≤ |s - t| := abs_sub_le_iff.mpr ⟨by
      simp only [max_def]; split_ifs <;> linarith [le_abs_self (s - t), neg_le_abs (s - t)],
      by simp only [max_def]; split_ifs <;> linarith [le_abs_self (s - t), neg_le_abs (s - t)]⟩
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, f]
    rw [show (1 + max s 0)⁻¹ - (1 + max t 0)⁻¹ =
      (max t 0 - max s 0) / ((1 + max s 0) * (1 + max t 0)) by field_simp [hs0, ht0]; ring,
      abs_div, abs_of_pos (mul_pos (zero_lt_one.trans_le hs1) (zero_lt_one.trans_le ht1))]
    exact (div_le_self (abs_nonneg _) (by nlinarith)).trans hmax
  have hdt_lt : ((1 : ℝ≥0) : ℝ) < 2 / ‖greenOp‖ ^ 2 := by
    rw [opNorm_greenOp, NNReal.coe_one, one_div, inv_pow, div_inv_eq_mul]
    nlinarith [show (9 : ℝ) < Real.pi ^ 2 by nlinarith [Real.pi_gt_three]]
  have htr_pos : 0 < invGramTrace greenSingularVal greenCovEigenval := by
    rw [invGramTrace_def]; exact lt_of_lt_of_le (div_pos (greenCovEigenval_pos 0)
      (sq_pos_of_pos (greenSingularVal_pos 0))) (Summable.le_tsum (by
        rw [← summableInvGramTrace_iff]; exact summableInvGramTrace_greenCovEigenval) 0 fun j _ ↦
      div_nonneg (greenCovEigenval_nonneg j) (sq_nonneg _))
  refine ⟨Ω, mΩ, P, hP, β, hβ, isDiagonalizedOn_greenCovOp, greenBenchX_ne_zero,
    greenBenchY_ne_zero, htr_pos, hdt_lt, hf_bdd, hf_lip, fun k ↦
    ⟨eulerSarStep_mse_le isSingularBasis_greenOp greenCovEigenval_nonneg
        summableInvGramTrace_greenCovEigenval greenBenchX greenBenchY hβ hf_bdd hf_lip
        one_pos hdt_lt k,
     expEulerSarStep_mse_le isSingularBasis_greenOp greenCovEigenval_nonneg
        summableInvGramTrace_greenCovEigenval greenBenchX greenBenchY hβ hf_bdd hf_lip one_pos k⟩⟩

end MeanSquareConvergence

end Papers.arxiv_2201_09411
