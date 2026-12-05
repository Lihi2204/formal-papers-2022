module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liwei Lu, Zhijun Zeng, Yan Jiang, Yi Zhu,
   Pipi Hu, "Weak Collocation Regression method: fast reveal hidden stochastic dynamics from
   high-dimensional aggregate data", arXiv:2209.02628, https://arxiv.org/abs/2209.02628, DOI:
   https://doi.org/10.1016/j.jcp.2024.112799. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02628.ItoTaylorBridge
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Taylor.Integral

/-!
# Second-Order Multivariate Taylor Remainder and Itô-Taylor Vanishing

Second-order multivariate Taylor remainder `taylorRem2`, its integral representation and quadratic
bound via `iteratedFDeriv`, and the vanishing theorem `tendsto_taylorRem2_zero` along refining
time partitions of a $d$-dimensional Itô SDE using fourth-moment Brownian tail bounds and uniform
continuity of second partial derivatives, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2209_02628.taylorRem2`: second-order multivariate Taylor remainder around `x`
  evaluated at `y`.
- `Papers.arxiv_2209_02628.tendsto_taylorRem2_zero`: convergence to `0` of the expected sum of
  second-order Taylor remainders along uniform refining partitions.
-/

public section

namespace Papers.arxiv_2209_02628

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability Filter Set
open scoped BigOperators NNReal ENNReal Matrix Topology

/-! ### 1. Second-Order Multivariate Taylor Expansion and Remainder Bounds -/

private lemma fderiv_coordPartial_single {d : ℕ} {ψ : (Fin d → ℝ) → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (i j : Fin d) (z : Fin d → ℝ) :
    fderiv ℝ (fderiv ℝ ψ) z (Pi.single i 1) (Pi.single j 1) =
      coordPartial i (coordPartial j ψ) z := by
  have hdiff1 : Differentiable ℝ ψ := (hψ.of_le (by norm_num)).differentiable one_ne_zero
  have hdiff2 : DifferentiableAt ℝ (fderiv ℝ ψ) z :=
    ((hψ.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero) z
  have hdiff_cp : Differentiable ℝ (coordPartial j ψ) :=
    (contDiff_coordPartial_of_le (m := 1) j hψ (by norm_num)).differentiable one_ne_zero
  let L : ((Fin d → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))
  have hcp_eq : coordPartial j ψ = fun y ↦ L (fderiv ℝ ψ y) := funext fun y ↦
    congrFun (coordPartial_eq_fderiv_single j hdiff1) y
  have hcomp : fderiv ℝ (fun y ↦ L (fderiv ℝ ψ y)) z = L.comp (fderiv ℝ (fderiv ℝ ψ) z) :=
    (L.hasFDerivAt.comp z hdiff2.hasFDerivAt).fderiv
  rw [coordPartial_eq_fderiv_single i hdiff_cp, hcp_eq]
  dsimp only
  rw [hcomp]
  rfl

private lemma fderiv_sub_eq_sum_coordPartial {d : ℕ} {ψ : (Fin d → ℝ) → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (x y : Fin d → ℝ) :
    fderiv ℝ ψ x (y - x) = ∑ i : Fin d, coordPartial i ψ x * (y i - x i) := by
  have hdiff : Differentiable ℝ ψ := (hψ.of_le (by norm_num)).differentiable one_ne_zero
  have hvec : y - x = ∑ i : Fin d, (y i - x i) • Pi.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [hvec, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, coordPartial_eq_fderiv_single i hdiff, mul_comm]

private lemma iteratedFDeriv_two_sub_eq_sum_coordPartial {d : ℕ} {ψ : (Fin d → ℝ) → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (z Δ : Fin d → ℝ) :
    iteratedFDeriv ℝ 2 ψ z (fun _ ↦ Δ) =
      ∑ i : Fin d, ∑ j : Fin d, coordPartial i (coordPartial j ψ) z * (Δ i * Δ j) := by
  have hvec : Δ = ∑ i : Fin d, Δ i • Pi.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [iteratedFDeriv_two_apply]
  have hfirst : fderiv ℝ (fderiv ℝ ψ) z Δ =
      ∑ i : Fin d, Δ i • fderiv ℝ (fderiv ℝ ψ) z (Pi.single i (1 : ℝ)) := by
    nth_rw 1 [hvec]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]
  rw [hfirst, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hsecond : fderiv ℝ (fderiv ℝ ψ) z (Pi.single i 1) Δ =
      ∑ j : Fin d, Δ j * coordPartial i (coordPartial j ψ) z := by
    nth_rw 1 [hvec]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, fderiv_coordPartial_single hψ i j z]
  rw [hsecond, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Second-order multivariate Taylor remainder of $\psi$ expanded at $x$ and evaluated at $y$. -/
noncomputable def taylorRem2 {d : ℕ} (ψ : (Fin d → ℝ) → ℝ) (x y : Fin d → ℝ) : ℝ :=
  ψ y - ψ x - (∑ i : Fin d, coordPartial i ψ x * (y i - x i)) -
    (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
      coordPartial i (coordPartial j ψ) x * ((y i - x i) * (y j - x j))

lemma taylorRem2_def {d : ℕ} (ψ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    taylorRem2 ψ x = fun y ↦
      ψ y - ψ x - (∑ i : Fin d, coordPartial i ψ x * (y i - x i)) -
        (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
          coordPartial i (coordPartial j ψ) x * ((y i - x i) * (y j - x j)) := by
  rfl

@[simp]
lemma taylorRem2_apply {d : ℕ} (ψ : (Fin d → ℝ) → ℝ) (x y : Fin d → ℝ) :
    taylorRem2 ψ x y =
      ψ y - ψ x - (∑ i : Fin d, coordPartial i ψ x * (y i - x i)) -
        (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
          coordPartial i (coordPartial j ψ) x * ((y i - x i) * (y j - x j)) := by
  rfl

private lemma taylorRem2_eq_integral {d : ℕ} {ψ : (Fin d → ℝ) → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (x y : Fin d → ℝ) :
    taylorRem2 ψ x y = ∫ θ in (0 : ℝ)..1, (1 - θ) *
      ∑ i : Fin d, ∑ j : Fin d,
        (coordPartial i (coordPartial j ψ) (x + θ • (y - x)) -
          coordPartial i (coordPartial j ψ) x) * ((y i - x i) * (y j - x j)) := by
  let Δ : Fin d → ℝ := y - x
  have htay := map_add_eq_sum_add_integral_iteratedFDeriv (f := ψ) (x := x) (y := Δ) (n := 1)
    fun θ _ ↦ (hψ.contDiffAt : ContDiffAt ℝ (1 + 1) ψ (x + θ • Δ))
  have h01 : x + Δ = y := add_sub_cancel x y
  rw [h01, Finset.sum_range_succ, Finset.sum_range_one] at htay
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, iteratedFDeriv_zero_apply,
    Nat.factorial_one, iteratedFDeriv_one_apply, pow_one, smul_eq_mul] at htay
  have h1 : fderiv ℝ ψ x Δ = ∑ i : Fin d, coordPartial i ψ x * Δ i :=
    fderiv_sub_eq_sum_coordPartial hψ x y
  have hint_half : ∫ θ in (0 : ℝ)..1, (1 - θ) = (1 / 2 : ℝ) := by
    rw [intervalIntegral.integral_comp_sub_left (fun θ ↦ θ), sub_zero, integral_id]
    norm_num
  have hcont : ContinuousOn (fun θ : ℝ ↦ (1 - θ) *
      iteratedFDeriv ℝ 2 ψ (x + θ • Δ) (fun _ ↦ Δ)) (Set.uIcc 0 1) := by
    refine (continuous_const.sub continuous_id).continuousOn.mul ?_
    exact ((continuous_eval_const (fun _ ↦ Δ)).comp
      ((hψ.continuous_iteratedFDeriv (by norm_num)).comp
        (continuous_const.add (continuous_id.smul continuous_const)))).continuousOn
  have hI1 : IntervalIntegrable (fun θ : ℝ ↦ (1 - θ) *
      iteratedFDeriv ℝ 2 ψ (x + θ • Δ) (fun _ ↦ Δ)) volume 0 1 := hcont.intervalIntegrable
  have hI0 : IntervalIntegrable (fun θ : ℝ ↦ (1 - θ) *
      iteratedFDeriv ℝ 2 ψ x (fun _ ↦ Δ)) volume 0 1 :=
    ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1
  have hrem_eq : taylorRem2 ψ x y =
      (∫ θ in (0 : ℝ)..1, (1 - θ) * iteratedFDeriv ℝ 2 ψ (x + θ • Δ) (fun _ ↦ Δ)) -
      ∫ θ in (0 : ℝ)..1, (1 - θ) * iteratedFDeriv ℝ 2 ψ x (fun _ ↦ Δ) := by
    rw [intervalIntegral.integral_mul_const, hint_half]
    simp only [taylorRem2]
    change ψ y - ψ x - (∑ i : Fin d, coordPartial i ψ x * Δ i) -
      (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
        coordPartial i (coordPartial j ψ) x * (Δ i * Δ j) = _
    rw [← iteratedFDeriv_two_sub_eq_sum_coordPartial hψ x Δ, ← h1]
    linarith
  rw [hrem_eq, ← intervalIntegral.integral_sub hI1 hI0]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [iteratedFDeriv_two_sub_eq_sum_coordPartial hψ (x + θ • Δ) Δ,
    iteratedFDeriv_two_sub_eq_sum_coordPartial hψ x Δ, ← mul_sub]
  congr 1
  simp_rw [← Finset.sum_sub_distrib, ← sub_mul]
  rfl

private lemma abs_taylorRem2_le_of_bound {d : ℕ} {ψ : (Fin d → ℝ) → ℝ} (hψ : ContDiff ℝ 2 ψ)
    {x y : Fin d → ℝ} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ i j : Fin d,
      |coordPartial i (coordPartial j ψ) (x + θ • (y - x)) -
        coordPartial i (coordPartial j ψ) x| ≤ M) :
    |taylorRem2 ψ x y| ≤ (1 / 2 : ℝ) * M * (d : ℝ) * ∑ i : Fin d, (y i - x i) ^ 2 := by
  rw [taylorRem2_eq_integral hψ x y, ← Real.norm_eq_abs]
  have hint_half : ∫ θ in (0 : ℝ)..1, (1 - θ) * (M * ((d : ℝ) * ∑ i : Fin d, (y i - x i) ^ 2)) =
      (1 / 2 : ℝ) * M * (d : ℝ) * ∑ i : Fin d, (y i - x i) ^ 2 := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_comp_sub_left (fun θ ↦ θ),
      sub_zero, integral_id]
    norm_num; ring
  refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_
    (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1)).trans_eq
    hint_half
  filter_upwards with θ hθ
  have hθ' : θ ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hθ
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ'.2
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1θ]
  refine mul_le_mul_of_nonneg_left ?_ h1θ
  calc |∑ i : Fin d, ∑ j : Fin d,
        (coordPartial i (coordPartial j ψ) (x + θ • (y - x)) -
          coordPartial i (coordPartial j ψ) x) * ((y i - x i) * (y j - x j))|
      ≤ ∑ i : Fin d, ∑ j : Fin d,
          |coordPartial i (coordPartial j ψ) (x + θ • (y - x)) -
            coordPartial i (coordPartial j ψ) x| * |y i - x i| * |y j - x j| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [abs_mul, abs_mul, mul_assoc]
    _ ≤ ∑ i : Fin d, ∑ j : Fin d, M * |y i - x i| * |y j - x j| := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hM θ hθ' i j) (abs_nonneg _)) (abs_nonneg _)
    _ = M * (∑ i : Fin d, |y i - x i|) ^ 2 := by
          simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, sq]
    _ ≤ M * ((d : ℝ) * ∑ i : Fin d, (y i - x i) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hM0
          simpa only [Finset.card_univ, Fintype.card_fin, sq_abs] using
            (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin d ↦ |y i - x i|))

/-! ### 2. Convergence of Second-Order Itô-Taylor Remainder Sums -/

section ItoHelpers

variable {d w : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} [IsProbabilityMeasure P] {W : Fin w → ℝ≥0 → Ω → ℝ}
  {X : Fin d → ℝ≥0 → Ω → ℝ} {μ : (Fin d → ℝ) → ℝ → Fin d → ℝ}
  {σ : (Fin d → ℝ) → ℝ → Matrix (Fin d) (Fin w) ℝ} {ψ : (Fin d → ℝ) → ℝ}

/-- Expected sum of second-order multivariate Taylor remainders along uniform refining partitions
converges to `0` for any $C^2$ observable with bounded, uniformly continuous second partials. -/
theorem tendsto_taylorRem2_zero
    (hW : ∀ k : Fin w, IsFilteredPreBrownianReal ℱ (W k) P)
    (hX_adapt : ∀ i : Fin d, Adapted ℱ (X i))
    (hX_cont : ∀ i : Fin d, ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ X i t ω))
    (hμ_l2 : ∀ u : ℝ≥0, ∀ i : Fin d,
      MemLp (Function.uncurry fun (s : ℝ) (ω : Ω) ↦ μ (fun r ↦ X r s.toNNReal ω) s i) 2
        ((volume.restrict (Set.Ioc (0 : ℝ) (u : ℝ))).prod P))
    (hσ_int : ∀ i : Fin d, ∀ k : Fin w,
      BrownianIntegrable ℱ P (fun s ω ↦ σ (fun r ↦ X r s ω) (s : ℝ) i k))
    (hX_sde : ∀ u : ℝ≥0, ∀ i : Fin d, ∀ᵐ ω ∂P,
      X i u ω - X i 0 ω =
        (∫ s in (0 : ℝ)..(u : ℝ), μ (fun r ↦ X r s.toNNReal ω) s i) +
        ∑ k : Fin w, ((hW k).l2Integral u (itoIntegrandLp (hσ_int i k) u)) ω)
    (hψ : ContDiff ℝ 2 ψ)
    (hψ2_bdd : ∀ i j : Fin d, ∃ C₂, ∀ x, |coordPartial i (coordPartial j ψ) x| ≤ C₂)
    (hψ2_uc : ∀ i j : Fin d, UniformContinuous (coordPartial i (coordPartial j ψ)))
    {u : ℝ≥0} (τ : ℕ → ℕ → ℝ≥0) (hτ0 : ∀ N, τ N 0 = 0)
    (hτ_mono : ∀ N, Monotone (τ N)) (hτN : ∀ N ≥ 1, τ N N = u)
    (hτ_step : ∀ N ≥ 1, ∀ m < N, (τ N (m + 1) : ℝ) - (τ N m : ℝ) = (u : ℝ) / (N : ℝ)) :
    Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N,
      ∫ ω, taylorRem2 ψ (fun i ↦ X i (τ N m) ω) (fun i ↦ X i (τ N (m + 1)) ω) ∂P)
      atTop (𝓝 0) := by
  let ν := (volume.restrict (Set.Ioc (0 : ℝ) (u : ℝ))).prod P
  choose C₂ hC₂ using hψ2_bdd
  let M₂ : ℝ := ∑ i : Fin d, ∑ j : Fin d, max (C₂ i j) 0
  have hM₂0 : 0 ≤ M₂ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hC₂_le : ∀ i j x, |coordPartial i (coordPartial j ψ) x| ≤ M₂ := fun i j x ↦
    (hC₂ i j x).trans ((le_max_left _ _).trans
      ((Finset.single_le_sum (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)
          (Finset.mem_univ i))))
  let Eμ : ℝ := ∑ i : Fin d, ∫ q, (μ (fun a ↦ X a q.1.toNNReal q.2) q.1 i) ^ 2 ∂ν
  let Eσ : ℝ := ∑ i : Fin d, ∑ k : Fin w, ‖itoIntegrandLp (hσ_int i k) u‖ ^ 2
  have hEμ0 : 0 ≤ Eμ := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hEσ0 : 0 ≤ Eσ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  let Xvec : ℝ≥0 → Ω → Fin d → ℝ := fun t ω i ↦ X i t ω
  let D : ℕ → ℕ → Fin d → Ω → ℝ := fun N m i ω ↦
    ∫ r in (τ N m : ℝ)..(τ N (m + 1) : ℝ), μ (fun a ↦ X a r.toNNReal ω) r i
  let I : ℕ → ℕ → Fin d → Fin w → Ω → ℝ := fun N m i k ω ↦
    ((hW k).l2Integral u (itoIocPred (hσ_int i k) (τ N m) (τ N (m + 1)) u)) ω
  have hψ2_c : ∀ i j : Fin d, Continuous (coordPartial i (coordPartial j ψ)) := fun i j ↦
    (contDiff_coordPartial_of_le (m := 0) i
      (contDiff_coordPartial_of_le (m := 1) j hψ (by norm_num)) (by simp)).continuous
  have hψ1_c : ∀ i : Fin d, Continuous (coordPartial i ψ) := fun i ↦
    (contDiff_coordPartial_of_le (m := 1) i hψ (by norm_num)).continuous
  rw [Metric.tendsto_atTop]
  intro ε hε
  let K : ℝ := 2 * (d : ℝ) * (1 + (u : ℝ) * Eμ + (w : ℝ) * Eσ) + 1
  have hK : 0 < K := by positivity
  let ε' : ℝ := ε / K
  have hε' : 0 < ε' := div_pos hε hK
  have hδ_ex : ∃ δ > 0, ∀ i j : Fin d, ∀ x y : Fin d → ℝ,
      dist x y < δ → |coordPartial i (coordPartial j ψ) x -
        coordPartial i (coordPartial j ψ) y| < ε' := by
    by_cases hd : 0 < d
    · have hne : (Finset.univ : Finset (Fin d × Fin d)).Nonempty := by
        have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩; exact Finset.univ_nonempty
      choose δ₀ hδ₀_pos hδ₀ using fun p : Fin d × Fin d ↦
        Metric.uniformContinuous_iff.mp (hψ2_uc p.1 p.2) ε' hε'
      refine ⟨Finset.univ.inf' hne δ₀,
        (Finset.lt_inf'_iff hne).mpr fun p _ ↦ hδ₀_pos p, fun i j x y hxy ↦ ?_⟩
      exact Real.dist_eq _ _ ▸
        hδ₀ (i, j) (hxy.trans_le (Finset.inf'_le _ (Finset.mem_univ (i, j))))
    · exact ⟨1, one_pos, fun i ↦ Fin.elim0 (Nat.eq_zero_of_not_pos hd ▸ i)⟩
  obtain ⟨δ, hδ, huc⟩ := hδ_ex
  let B : ℕ → Set Ω := fun N ↦
    ⋃ m ∈ Finset.range N, {ω | δ ≤ dist (Xvec (τ N (m + 1)) ω) (Xvec (τ N m) ω)}
  have hB_m : ∀ N, MeasurableSet (B N) := fun N ↦
    Finset.measurableSet_biUnion _ fun m _ ↦ measurableSet_Ici.preimage
      (continuous_dist.measurable.comp ((measurable_coord hX_adapt (τ N (m + 1))).prodMk
        (measurable_coord hX_adapt (τ N m))))
  have hB_ae : ∀ᵐ ω ∂P, ∀ᶠ N in atTop, ω ∉ B N := by
    refine (ae_all_iff.mpr hX_cont).mono fun ω hc ↦ ?_
    obtain ⟨η, hη, huc_ω⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous (continuous_pi hc).continuousOn) δ hδ
    have hev := (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
      Tendsto (fun N : ℕ ↦ (u : ℝ) / (N : ℝ)) atTop (𝓝 0)).eventually (Iio_mem_nhds hη)
    filter_upwards [eventually_ge_atTop 1, hev] with N hN hηN
    simp only [B, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le]
    intro m hm
    have hm_lt := Finset.mem_range.mp hm
    have hm1_le : τ N (m + 1) ≤ u := by
      rw [← hτN N hN]; exact hτ_mono N (Nat.succ_le_of_lt hm_lt)
    have hdist : dist (τ N (m + 1)) (τ N m) < η := by
      rw [NNReal.dist_eq, hτ_step N hN m hm_lt, abs_of_nonneg (by positivity)]
      exact hηN
    exact huc_ω (τ N (m + 1)) ⟨zero_le, hm1_le⟩ (τ N m)
      ⟨zero_le, (hτ_mono N (Nat.le_succ m)).trans hm1_le⟩ hdist
  have htail : Tendsto (fun N : ℕ ↦ M₂ * (d : ℝ) *
      (2 * ((u : ℝ) / (N : ℝ)) * Eμ +
        2 * (w : ℝ) * ∑ i : Fin d, ∑ k : Fin w,
          ∫ ω in B N, ∑ m ∈ Finset.range N, I N m i k ω ^ 2 ∂P)) atTop (𝓝 0) := by
    have ht1 : Tendsto (fun N : ℕ ↦ ((u : ℝ) / (N : ℝ)) * Eμ) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        ((tendsto_const_nhds (x := (u : ℝ))).div_atTop tendsto_natCast_atTop_atTop).mul_const Eμ
    have ht2 : Tendsto (fun N : ℕ ↦ ∑ i : Fin d, ∑ k : Fin w,
        ∫ ω in B N, ∑ m ∈ Finset.range N, I N m i k ω ^ 2 ∂P) atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ fun i _ ↦
        tendsto_finsetSum Finset.univ fun k _ ↦ tendsto_integral_indicator_sum_sq_l2Integral_zero
          (hW k) (hσ_int i k) u τ hτ0 hτ_mono (fun N ↦ by
            by_cases hN : 1 ≤ N
            · exact (hτN N hN).le
            · have h0 : N = 0 := by omega
              subst h0; rw [hτ0 0]; exact zero_le) B hB_m hB_ae
    simpa only [mul_assoc, mul_zero, add_zero] using
      (tendsto_const_nhds (x := M₂ * (d : ℝ))).mul
        (((tendsto_const_nhds (x := (2 : ℝ))).mul ht1).add
          ((tendsto_const_nhds (x := 2 * (w : ℝ))).mul ht2))
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp htail (ε / 2) (half_pos hε)
  refine ⟨max N₁ 1, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_right N₁ 1).trans hN
  have hN1' : N₁ ≤ N := (le_max_left N₁ 1).trans hN
  have hdiff_ae : ∀ m ∈ Finset.range N, ∀ᵐ ω ∂P, ∀ i : Fin d,
      (X i (τ N (m + 1)) ω - X i (τ N m) ω) ^ 2 ≤
        2 * D N m i ω ^ 2 + 2 * (∑ k : Fin w, I N m i k ω) ^ 2 := fun m hm ↦ by
    have hae : ∀ i : Fin d, ∀ᵐ ω ∂P, X i (τ N (m + 1)) ω - X i (τ N m) ω =
        D N m i ω + ∑ k : Fin w, I N m i k ω := fun i ↦
      ae_sub_eq_drift_add_stoch hW hμ_l2 hσ_int hX_sde (hτ_mono N (Nat.le_succ m))
        (by rw [← hτN N hN1]; exact hτ_mono N (Nat.succ_le_of_lt (Finset.mem_range.mp hm))) i
    exact (ae_all_iff.mpr hae).mono fun ω hω i ↦ by
      rw [hω i]; nlinarith [sq_nonneg (D N m i ω - ∑ k : Fin w, I N m i k ω)]
  have hD_mem : ∀ m ∈ Finset.range N, ∀ i : Fin d, MemLp (D N m i) 2 P := fun m hm i ↦
    (memLp_driftIncrement (hτ_mono N (Nat.le_succ m))
      (by rw [← hτN N hN1]; exact hτ_mono N (Nat.succ_le_of_lt (Finset.mem_range.mp hm)))
      (hμ_l2 u i)).1
  have hS_mem : ∀ m ∈ Finset.range N, ∀ i : Fin d,
      MemLp (fun ω ↦ ∑ k : Fin w, I N m i k ω) 2 P := fun m _ i ↦
    memLp_finsetSum Finset.univ fun k _ ↦ Lp.memLp _
  let sqUp : Ω → ℝ := fun ω ↦ ∑ m ∈ Finset.range N, ∑ i : Fin d,
    (2 * D N m i ω ^ 2 + 2 * (∑ k : Fin w, I N m i k ω) ^ 2)
  have hsqUp_int : Integrable sqUp P := integrable_finsetSum _ fun m hm ↦
    integrable_finsetSum _ fun i _ ↦
      ((hD_mem m hm i).integrable_sq.const_mul 2).add ((hS_mem m hm i).integrable_sq.const_mul 2)
  have hrem_meas :
      ∀ m, Measurable (fun ω ↦ taylorRem2 ψ (Xvec (τ N m) ω) (Xvec (τ N (m + 1)) ω)) :=
    fun m ↦ by
      simp only [taylorRem2]
      refine ((hψ.continuous.measurable.comp (measurable_coord hX_adapt (τ N (m + 1)))).sub
        (hψ.continuous.measurable.comp (measurable_coord hX_adapt (τ N m)))).sub ?_ |>.sub ?_
      · exact Finset.measurable_sum _ fun i _ ↦
          ((hψ1_c i).measurable.comp (measurable_coord hX_adapt (τ N m))).mul
            (((measurable_pi_apply i).comp (measurable_coord hX_adapt (τ N (m + 1)))).sub
              ((measurable_pi_apply i).comp (measurable_coord hX_adapt (τ N m))))
      · exact measurable_const.mul
          (Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
            ((hψ2_c i j).measurable.comp (measurable_coord hX_adapt (τ N m))).mul
              ((((measurable_pi_apply i).comp (measurable_coord hX_adapt (τ N (m + 1)))).sub
                ((measurable_pi_apply i).comp (measurable_coord hX_adapt (τ N m)))).mul
                (((measurable_pi_apply j).comp (measurable_coord hX_adapt (τ N (m + 1)))).sub
                  ((measurable_pi_apply j).comp (measurable_coord hX_adapt (τ N m))))))
  have hrem_le_all : ∀ m ω, |taylorRem2 ψ (Xvec (τ N m) ω) (Xvec (τ N (m + 1)) ω)| ≤
      M₂ * (d : ℝ) * ∑ i : Fin d, (X i (τ N (m + 1)) ω - X i (τ N m) ω) ^ 2 := fun m ω ↦ by
    have h := abs_taylorRem2_le_of_bound hψ (M := 2 * M₂) (by positivity)
      (fun θ _ i j ↦ (abs_sub _ _).trans (by
        linarith [hC₂_le i j (Xvec (τ N m) ω + θ • (Xvec (τ N (m + 1)) ω - Xvec (τ N m) ω)),
          hC₂_le i j (Xvec (τ N m) ω)]))
    linarith
  have hrem_int : ∀ m ∈ Finset.range N, Integrable
      (fun ω ↦ taylorRem2 ψ (Xvec (τ N m) ω) (Xvec (τ N (m + 1)) ω)) P := fun m hm ↦ by
    have hbd : Integrable (fun ω ↦ M₂ * (d : ℝ) * ∑ i : Fin d,
        (2 * D N m i ω ^ 2 + 2 * (∑ k : Fin w, I N m i k ω) ^ 2)) P :=
      (integrable_finsetSum _ fun i _ ↦
        ((hD_mem m hm i).integrable_sq.const_mul 2).add
          ((hS_mem m hm i).integrable_sq.const_mul 2)).const_mul _
    exact hbd.mono' (hrem_meas m).aestronglyMeasurable ((hdiff_ae m hm).mono fun ω hω ↦ by
      rw [Real.norm_eq_abs]
      exact (hrem_le_all m ω).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hω i)
        (by positivity)))
  have hpt : ∀ᵐ ω ∂P,
      (∑ m ∈ Finset.range N, |taylorRem2 ψ (Xvec (τ N m) ω) (Xvec (τ N (m + 1)) ω)|) ≤
        ((1 / 2 : ℝ) * ε' * (d : ℝ)) * sqUp ω +
          (B N).indicator (fun ω ↦ M₂ * (d : ℝ) * sqUp ω) ω := by
    have hae := (Filter.eventually_all_finset (Finset.range N)).mpr hdiff_ae
    refine hae.mono fun ω hω ↦ ?_
    have hsq_le : (∑ m ∈ Finset.range N, ∑ i : Fin d, (X i (τ N (m + 1)) ω - X i (τ N m) ω) ^ 2) ≤
        sqUp ω := Finset.sum_le_sum fun m hm ↦ Finset.sum_le_sum fun i _ ↦ hω m hm i
    by_cases hωB : ω ∈ B N
    · rw [Set.indicator_of_mem hωB]
      have h1 : (∑ m ∈ Finset.range N, |taylorRem2 ψ (Xvec (τ N m) ω) (Xvec (τ N (m + 1)) ω)|) ≤
          M₂ * (d : ℝ) * sqUp ω :=
        (Finset.sum_le_sum fun m _ ↦ hrem_le_all m ω).trans (by
          rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hsq_le (by positivity))
      have h0 : 0 ≤ ((1 / 2 : ℝ) * ε' * (d : ℝ)) * sqUp ω :=
        mul_nonneg (by positivity)
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
      linarith
    · rw [Set.indicator_of_notMem hωB, add_zero]
      simp only [B, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hωB
      have hgood : ∀ m ∈ Finset.range N,
          |taylorRem2 ψ (Xvec (τ N m) ω) (Xvec (τ N (m + 1)) ω)| ≤
            (1 / 2 : ℝ) * ε' * (d : ℝ) * ∑ i : Fin d, (X i (τ N (m + 1)) ω - X i (τ N m) ω) ^ 2 :=
        fun m hm ↦ abs_taylorRem2_le_of_bound hψ hε'.le fun θ hθ i j ↦ by
          have hd_le : dist (Xvec (τ N m) ω + θ • (Xvec (τ N (m + 1)) ω - Xvec (τ N m) ω))
              (Xvec (τ N m) ω) < δ := by
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ.1]
            calc θ * ‖Xvec (τ N (m + 1)) ω - Xvec (τ N m) ω‖
                ≤ 1 * ‖Xvec (τ N (m + 1)) ω - Xvec (τ N m) ω‖ :=
                  mul_le_mul_of_nonneg_right hθ.2 (norm_nonneg _)
              _ = dist (Xvec (τ N (m + 1)) ω) (Xvec (τ N m) ω) := by rw [one_mul, dist_eq_norm]
              _ < δ := hωB m hm
          exact (huc i j _ _ hd_le).le
      exact (Finset.sum_le_sum hgood).trans (by
        rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hsq_le (by positivity))
  have hsqUp_eq : ∫ ω, sqUp ω ∂P ≤ 2 * ((u : ℝ) / (N : ℝ)) * Eμ + 2 * (w : ℝ) * Eσ := by
    have hD_sum : ∑ m ∈ Finset.range N, ∑ i : Fin d, ∫ ω, D N m i ω ^ 2 ∂P ≤
        ((u : ℝ) / (N : ℝ)) * Eμ := by
      rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦
        sum_integral_sq_driftIncrement_le hμ_l2 τ hτ0 hτ_mono hτN hτ_step i hN1
    have hS_sum : ∑ m ∈ Finset.range N, ∑ i : Fin d, ∫ ω, (∑ k : Fin w, I N m i k ω) ^ 2 ∂P ≤
        (w : ℝ) * Eσ := by
      rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦
        sum_integral_sq_stochIncrement_le hW hσ_int u N (hτ_mono N) i
    have hint_m : ∀ m ∈ Finset.range N, Integrable
        (fun ω ↦ ∑ i : Fin d, (2 * D N m i ω ^ 2 + 2 * (∑ k : Fin w, I N m i k ω) ^ 2)) P :=
      fun m hm ↦ integrable_finsetSum _ fun i _ ↦
        ((hD_mem m hm i).integrable_sq.const_mul 2).add ((hS_mem m hm i).integrable_sq.const_mul 2)
    have hsplit_int : ∫ ω, sqUp ω ∂P =
        2 * (∑ m ∈ Finset.range N, ∑ i : Fin d, ∫ ω, D N m i ω ^ 2 ∂P) +
        2 * (∑ m ∈ Finset.range N, ∑ i : Fin d, ∫ ω, (∑ k : Fin w, I N m i k ω) ^ 2 ∂P) := by
      simp only [sqUp]
      rw [integral_finsetSum _ hint_m]
      have hm_eq : ∀ m ∈ Finset.range N,
          (∫ ω, ∑ i : Fin d, (2 * D N m i ω ^ 2 + 2 * (∑ k : Fin w, I N m i k ω) ^ 2) ∂P) =
          2 * (∑ i : Fin d, ∫ ω, D N m i ω ^ 2 ∂P) +
          2 * (∑ i : Fin d, ∫ ω, (∑ k : Fin w, I N m i k ω) ^ 2 ∂P) := fun m hm ↦ by
        have hterm_i : ∀ i : Fin d, Integrable
            (fun ω ↦ 2 * D N m i ω ^ 2 + 2 * (∑ k : Fin w, I N m i k ω) ^ 2) P := fun i ↦
          ((hD_mem m hm i).integrable_sq.const_mul 2).add
            ((hS_mem m hm i).integrable_sq.const_mul 2)
        rw [integral_finsetSum _ fun i _ ↦ hterm_i i]
        simp_rw [integral_add ((hD_mem m hm _).integrable_sq.const_mul 2)
            ((hS_mem m hm _).integrable_sq.const_mul 2), integral_const_mul,
          Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [Finset.sum_congr rfl hm_eq, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    linarith
  have hsqUp_B : ∫ ω in B N, sqUp ω ∂P ≤ 2 * ((u : ℝ) / (N : ℝ)) * Eμ +
      2 * (w : ℝ) * ∑ i : Fin d, ∑ k : Fin w,
        ∫ ω in B N, ∑ m ∈ Finset.range N, I N m i k ω ^ 2 ∂P := by
    let Dsq : Ω → ℝ := fun ω ↦ ∑ m ∈ Finset.range N, ∑ i : Fin d, D N m i ω ^ 2
    let Ssq : Ω → ℝ := fun ω ↦ ∑ i : Fin d, ∑ k : Fin w,
      ∑ m ∈ Finset.range N, (w : ℝ) * I N m i k ω ^ 2
    have hDsq_int : Integrable Dsq P := integrable_finsetSum _ fun m hm ↦
      integrable_finsetSum _ fun i _ ↦ (hD_mem m hm i).integrable_sq
    have hSsq_int : Integrable Ssq P := integrable_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun m _ ↦
        ((Lp.memLp _).integrable_sq.const_mul (w : ℝ))
    have hle_pt : ∀ ω, sqUp ω ≤ 2 * Dsq ω + 2 * Ssq ω := fun ω ↦ by
      simp only [sqUp, Dsq, Ssq, Finset.mul_sum, Finset.sum_add_distrib]
      refine add_le_add (Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun i _ ↦ le_rfl) ?_
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hcomm : (∑ k : Fin w, ∑ m ∈ Finset.range N, 2 * ((w : ℝ) * I N m i k ω ^ 2)) =
          ∑ m ∈ Finset.range N, 2 * ((w : ℝ) * ∑ k : Fin w, I N m i k ω ^ 2) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp_rw [← Finset.mul_sum]
      rw [hcomm]
      refine Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left ?_ zero_le_two
      simpa only [Finset.card_univ, Fintype.card_fin] using
        sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun k : Fin w ↦ I N m i k ω)
    have h1 : ∫ ω in B N, sqUp ω ∂P ≤
        2 * ∫ ω in B N, Dsq ω ∂P + 2 * ∫ ω in B N, Ssq ω ∂P := by
      have hle : ∫ ω in B N, sqUp ω ∂P ≤ ∫ ω in B N, 2 * Dsq ω + 2 * Ssq ω ∂P :=
        setIntegral_mono (hsqUp_int.integrableOn (s := B N))
          ((hDsq_int.const_mul 2).add (hSsq_int.const_mul 2)).integrableOn hle_pt
      rwa [integral_add (hDsq_int.const_mul 2).integrableOn (hSsq_int.const_mul 2).integrableOn,
        integral_const_mul, integral_const_mul] at hle
    have hB_D : ∫ ω in B N, Dsq ω ∂P ≤ ((u : ℝ) / (N : ℝ)) * Eμ := by
      refine (setIntegral_le_integral hDsq_int (ae_of_all P fun _ ↦
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans ?_
      have hD_eq : ∫ ω, Dsq ω ∂P =
          ∑ i : Fin d, ∑ m ∈ Finset.range N, ∫ ω, D N m i ω ^ 2 ∂P := by
        simp only [Dsq]
        rw [integral_finsetSum _ fun m hm ↦
          integrable_finsetSum _ fun i _ ↦ (hD_mem m hm i).integrable_sq]
        rw [Finset.sum_congr rfl fun m hm ↦
          integral_finsetSum _ fun i _ ↦ (hD_mem m hm i).integrable_sq]
        exact Finset.sum_comm
      rw [hD_eq, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦
        sum_integral_sq_driftIncrement_le hμ_l2 τ hτ0 hτ_mono hτN hτ_step i hN1
    have hB_S : ∫ ω in B N, Ssq ω ∂P = (w : ℝ) * ∑ i : Fin d, ∑ k : Fin w,
        ∫ ω in B N, ∑ m ∈ Finset.range N, I N m i k ω ^ 2 ∂P := by
      simp only [Ssq]
      rw [integral_finsetSum _ fun i _ ↦
        (integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun m _ ↦
          ((Lp.memLp _).integrable_sq.const_mul (w : ℝ))).integrableOn]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ fun k _ ↦
        (integrable_finsetSum _ fun m _ ↦
          ((Lp.memLp _).integrable_sq.const_mul (w : ℝ))).integrableOn]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hEq : (fun ω ↦ ∑ m ∈ Finset.range N, (w : ℝ) * I N m i k ω ^ 2) =
          fun ω ↦ (w : ℝ) * ∑ m ∈ Finset.range N, I N m i k ω ^ 2 := funext fun ω ↦ by
        rw [← Finset.mul_sum]
      rw [hEq, integral_const_mul]
    linarith
  have hsum_abs : |∑ m ∈ Finset.range N,
      ∫ ω, taylorRem2 ψ (Xvec (τ N m) ω) (Xvec (τ N (m + 1)) ω) ∂P| ≤
      ((1 / 2 : ℝ) * ε' * (d : ℝ)) * ∫ ω, sqUp ω ∂P +
        M₂ * (d : ℝ) * ∫ ω in B N, sqUp ω ∂P := by
    have hint_B : Integrable (fun ω ↦ (B N).indicator (fun ω ↦ M₂ * (d : ℝ) * sqUp ω) ω) P :=
      (hsqUp_int.const_mul (M₂ * (d : ℝ))).indicator (hB_m N)
    calc |∑ m ∈ Finset.range N,
            ∫ ω, taylorRem2 ψ (Xvec (τ N m) ω) (Xvec (τ N (m + 1)) ω) ∂P|
        ≤ ∑ m ∈ Finset.range N,
            |∫ ω, taylorRem2 ψ (Xvec (τ N m) ω) (Xvec (τ N (m + 1)) ω) ∂P| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.range N,
            ∫ ω, |taylorRem2 ψ (Xvec (τ N m) ω) (Xvec (τ N (m + 1)) ω)| ∂P :=
          Finset.sum_le_sum fun _ _ ↦ abs_integral_le_integral_abs
      _ = ∫ ω, ∑ m ∈ Finset.range N,
            |taylorRem2 ψ (Xvec (τ N m) ω) (Xvec (τ N (m + 1)) ω)| ∂P :=
          (integral_finsetSum _ fun m hm ↦ (hrem_int m hm).abs).symm
      _ ≤ ∫ ω, ((1 / 2 : ℝ) * ε' * (d : ℝ)) * sqUp ω +
            (B N).indicator (fun ω ↦ M₂ * (d : ℝ) * sqUp ω) ω ∂P :=
          integral_mono_ae (integrable_finsetSum _ fun m hm ↦ (hrem_int m hm).abs)
            ((hsqUp_int.const_mul _).add hint_B) hpt
      _ = ((1 / 2 : ℝ) * ε' * (d : ℝ)) * ∫ ω, sqUp ω ∂P +
            M₂ * (d : ℝ) * ∫ ω in B N, sqUp ω ∂P := by
          rw [integral_add (hsqUp_int.const_mul _) hint_B, integral_const_mul,
            integral_indicator (hB_m N), integral_const_mul]
  have hu_le : (u : ℝ) / (N : ℝ) ≤ (u : ℝ) :=
    div_le_self u.coe_nonneg (by exact_mod_cast hN1)
  have hgood_bound : ((1 / 2 : ℝ) * ε' * (d : ℝ)) * ∫ ω, sqUp ω ∂P < ε / 2 := by
    have h1 : ((1 / 2 : ℝ) * ε' * (d : ℝ)) * ∫ ω, sqUp ω ∂P ≤
        ε' * (d : ℝ) * ((u : ℝ) * Eμ + (w : ℝ) * Eσ) := by
      have hsq_le' : ∫ ω, sqUp ω ∂P ≤ 2 * ((u : ℝ) * Eμ + (w : ℝ) * Eσ) := by
        nlinarith [mul_le_mul_of_nonneg_right hu_le hEμ0]
      nlinarith [mul_le_mul_of_nonneg_left hsq_le' (by positivity : 0 ≤ (1 / 2 : ℝ) * ε' * (d : ℝ))]
    have h2 : ε' * (d : ℝ) * ((u : ℝ) * Eμ + (w : ℝ) * Eσ) < ε / 2 := by
      dsimp only [ε', K]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d)
        (add_nonneg (mul_nonneg u.coe_nonneg hEμ0) (mul_nonneg (Nat.cast_nonneg w) hEσ0))]
    exact h1.trans_lt h2
  have hI_nn : 0 ≤ ∑ i : Fin d, ∑ k : Fin w,
      ∫ ω in B N, ∑ m ∈ Finset.range N, I N m i k ω ^ 2 ∂P :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      setIntegral_nonneg (hB_m N) fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have htail_N := hN₁ N hN1'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at htail_N
  have hbad_bound : M₂ * (d : ℝ) * ∫ ω in B N, sqUp ω ∂P < ε / 2 := by
    calc M₂ * (d : ℝ) * ∫ ω in B N, sqUp ω ∂P
        ≤ M₂ * (d : ℝ) * (2 * ((u : ℝ) / (N : ℝ)) * Eμ +
            2 * (w : ℝ) * ∑ i : Fin d, ∑ k : Fin w,
              ∫ ω in B N, ∑ m ∈ Finset.range N, I N m i k ω ^ 2 ∂P) :=
          mul_le_mul_of_nonneg_left hsqUp_B (by positivity)
      _ < ε / 2 := htail_N
  rw [Real.dist_eq, sub_zero]
  exact (hsum_abs.trans_lt (add_lt_add hgood_bound hbad_bound)).trans_eq (add_halves ε)

end ItoHelpers

end Papers.arxiv_2209_02628
